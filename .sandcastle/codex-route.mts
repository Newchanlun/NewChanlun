/** #1617：受管执行面；每阶段独立 Codex home，同阶段可续跑，不切换 provider。 */
import { EXTERNAL_REVIEW_ONLY_MODELS, useScheduler } from "./scheduler-config.mts";
import { codex, type AgentProvider } from "@ai-hero/sandcastle";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { installCargoGuard } from "./cargo-guard.mts";
import { MAIN_MODEL } from "./main-model.mts";
import { providerOverrides, providerEnvironment, type KeyLookup, type ChildModel, assertRoute } from "./codex-child.ts";
import { DOCKER_INNER_SANDBOX } from "./docker-isolation.mts";

const scheduler = useScheduler("codex-route", ["workerEffort"]);
const CONTAINER_INSTRUCTIONS_PATH = /^\/tmp\/[A-Za-z0-9._-]+$/;

const quote = (value: string) => "'" + value.replaceAll("'", "'\\''") + "'";
export function codexRouteEnv(lookup?: KeyLookup): Record<string, string> {
  const env = providerEnvironment(process.env.CLIPROXY_LOCAL_KEY ? { CLIPROXY_LOCAL_KEY: process.env.CLIPROXY_LOCAL_KEY } : {}, lookup);
  return { CLIPROXY_LOCAL_KEY: env.CLIPROXY_LOCAL_KEY };
}

function buildCodexWorker(options: {
  docker?: boolean;
  model: ChildModel;
  effort?: "low" | "medium" | "high" | "xhigh";
  externalReview?: boolean;
  baseInstructionsFile?: string;
}): AgentProvider {
  const docker = options.docker;
  const model = options.model;
  assertRoute(model, undefined, { externalReview: options.externalReview });
  const home = mkdtempSync(join(tmpdir(), "sandcastle-codex-"));
  const workerHome = docker ? `/tmp/${home.split("/").at(-1)}` : home;
  const sessions = join(home, "sessions");
  if (!docker) {
    const guard = installCargoGuard();
    // zsh -lc 会在 /etc/zprofile 重排 PATH；.zlogin 在其后重新前置垫片。
    for (const file of [".zshenv", ".zlogin"]) writeFileSync(join(home, file), `source ${quote(guard.envFile)}\n`);
  }
  const provider = codex(model, {
    effort: options.effort ?? scheduler.workerEffort,
    sessionStorage: { hostSessionsDir: sessions, sandboxSessionsDir: `${workerHome}/sessions` },
  });
  const overrides = providerOverrides(model, { externalReview: options.externalReview }).map((entry) => docker
    ? entry.replace("http://127.0.0.1:8318/v1", "http://host.docker.internal:8318/v1") : entry);
  const instructionsFlag = options.baseInstructionsFile
    ? ` -c ${quote(`model_instructions_file=${JSON.stringify(options.baseInstructionsFile)}`)}` : "";
  return {
    ...provider,
    buildPrintCommand(cmdOptions) {
      const built = provider.buildPrintCommand(cmdOptions);
      const bypass = " --dangerously-bypass-approvals-and-sandbox";
      if (!built.command.startsWith("codex exec") || built.command.split(bypass).length !== 2 || built.stdin !== cmdOptions.prompt) {
        throw new Error("Sandcastle Codex 命令契约已变，拒绝猜测权限替换");
      }
      // Docker：容器与只读挂载承担文件隔离（#1742 方案B），内层不再起 bwrap；宿主路径保持 workspace-write。
      const innerSandbox = docker ? DOCKER_INNER_SANDBOX : "workspace-write";
      const command = built.command.replace(bypass, "")
        .replace("codex exec", `codex -a never -s ${innerSandbox} exec --ignore-user-config`)
        + overrides.map((value) => ` -c ${quote(value)}`).join("")
        + instructionsFlag
        + (docker ? "" : ` -c ${quote(`shell_environment_policy.set.ZDOTDIR=${JSON.stringify(home)}`)}`)
        + (docker ? "" : ` -c 'sandbox_workspace_write.network_access=true'`) + " --disable multi_agent";
      // CODEX_HOME 只含隔离路径；密钥由 sandbox env 注入，不进命令和会话记录。
      return { command: `mkdir -p ${quote(workerHome)} && env CODEX_HOME=${quote(workerHome)} ${command}`, stdin: built.stdin };
    },
  };
}

/** 通用工蜂工厂：始终拒绝仅限正式独审的模型（如 gemini-4-neon-xhigh）。 */
export function codexWorker(options: { docker?: boolean; model?: ChildModel; effort?: "low" | "medium" | "high" | "xhigh" } = {}): AgentProvider {
  return buildCodexWorker({
    docker: options.docker,
    model: options.model ?? MAIN_MODEL,
    effort: options.effort,
    externalReview: false,
  });
}

/** 正式独审专用工厂：强制 Docker 容器隔离，并为仅限独审的模型绑定容器内专属基础指令文件。 */
export function externalReviewCodexWorker(options: {
  model: ChildModel;
  effort?: "low" | "medium" | "high" | "xhigh";
  baseInstructionsFile?: string;
}): AgentProvider {
  const needsInstructions = EXTERNAL_REVIEW_ONLY_MODELS.has(options.model);
  if (needsInstructions) {
    if (!options.baseInstructionsFile || !CONTAINER_INSTRUCTIONS_PATH.test(options.baseInstructionsFile)) {
      throw new Error(`模型 ${options.model} 必须在 Docker 正式独审中提供 /tmp 下的专属基础指令文件`);
    }
  } else if (options.baseInstructionsFile !== undefined) {
    throw new Error(`非自定义基础指令模型 ${options.model} 不得携带 baseInstructionsFile`);
  }
  return buildCodexWorker({
    docker: true,
    model: options.model,
    effort: options.effort,
    externalReview: true,
    baseInstructionsFile: options.baseInstructionsFile,
  });
}
