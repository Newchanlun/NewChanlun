import { after, describe, test } from 'node:test';
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, rmSync } from 'node:fs';
import { createServer, type AddressInfo } from 'node:net';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { specBodyDigest, specRulingBody, splitTicketBody } from './wayfinder_engine.mts';

const LOOPBACK = "127.0.0.1"; // DevSkim: ignore DS162092 有意使用本机回环（本地服务/测试），非调试残留

function handleFakeGh(root: string, a: string[]): { rc: number; stdout: string; stderr: string } {
  const p = join(root, 'state.json');
  const s = JSON.parse(readFileSync(p, 'utf8'));
  const cmd = a.join(' ');
  const val = (k: string) => a[a.indexOf(k) + 1];
  const save = () => writeFileSync(p, JSON.stringify(s));
  const spec = { number: 2, title: 'SPEC: fixture', body: s.body, state: 'OPEN', labels: [] };
  const raw = (i: any) => ({
    ...i,
    id: i.number,
    user: { login: i.author ?? 'fixture' },
    ...(i.pr ? { pull_request: { url: 'x' } } : {}),
    labels: i.labels.map((name: string) => ({ name })),
    assignees: (i.assignees ?? []).map((login: string) => ({ login })),
    state: 'OPEN',
    issue_dependencies_summary: { blocked_by: s.edges.filter((e: number[]) => e[0] === i.number).length },
    blockedBy: { nodes: s.edges.filter((e: number[]) => e[0] === i.number).map(() => ({ state: 'OPEN' })) },
  });
  const check = () => {
    for (const i of s.issues)
      if (
        i.labels.some((l: string) => ['sandcastle', 'deepagents:queue', 'ready-for-agent'].includes(l)) &&
        !s.edges.some((e: number[]) => e[0] === 102 && e[1] === 101)
      )
        s.violations.push(cmd);
  };
  const cut = (k: string): { rc: number; stdout: string; stderr: string } | null => {
    if (s.fault === k && !s.used) {
      s.used = true;
      save();
      return { rc: 73, stdout: '', stderr: '' };
    }
    return null;
  };
  const out = (x: unknown) => {
    save();
    return { rc: 0, stdout: `${JSON.stringify(x)}\n`, stderr: '' };
  };
  if (a[0] === 'issue' && a[1] === 'list') {
    return out(
      cmd.includes('wayfinder:map')
        ? [{ number: 1, title: 'map', body: '', state: 'OPEN', labels: [] }]
        : s.issues.filter((i: any) => i.labels.includes(val('--label'))).map(raw),
    );
  }
  if (a[0] === 'issue' && a[1] === 'view') {
    const res = out(a[2] === '2' ? spec : raw(s.issues.find((i: any) => i.number === +a[2])));
    if (s.race && !s.raced && a[2] === '101' && cmd.includes('assignees,body')) {
      const i = s.issues.find((x: any) => x.number === 101);
      i.labels = i.labels.filter((l: string) => l !== 'sandcastle');
      i.assignees = ['legacy-worker'];
      s.raced = true;
      save();
    }
    return res;
  }
  if (a[0] === 'issue' && a[1] === 'create') {
    const i = {
      number: 101 + s.issues.length,
      title: val('--title'),
      body: readFileSync(val('--body-file'), 'utf8'),
      labels: a.flatMap((x, k) => (x === '--label' ? [a[k + 1]] : [])),
    };
    s.issues.push(i);
    check();
    const cutRes = cut('create');
    if (cutRes) return cutRes;
    save();
    return { rc: 0, stdout: `https://github.com/fixture/repo/issues/${i.number}\n`, stderr: '' };
  }
  if (a[0] === 'issue' && a[1] === 'edit') {
    const i = s.issues.find((x: any) => x.number === +a[2]);
    if (a.includes('--body')) i.body = val('--body');
    if (a.includes('--body-file')) i.body = readFileSync(val('--body-file'), 'utf8');
    for (let k = 0; k < a.length; k++) {
      if (a[k] === '--add-label') i.labels = [...new Set([...i.labels, ...a[k + 1].split(',')])];
      if (a[k] === '--remove-label') i.labels = i.labels.filter((l: string) => !a[k + 1].split(',').includes(l));
    }
    check();
    if (a.includes('--body') && i.body.includes('wayfinder-published:')) {
      const cutRes = cut('receipt');
      if (cutRes) return cutRes;
    }
    if (a.includes('--add-label')) {
      const cutRes = cut('publish');
      if (cutRes) return cutRes;
    }
    return out({});
  }
  if (a[0] === 'api') {
    const ep = a.find((x) => x.startsWith('repos/')) ?? '';
    if (cmd.includes('--method POST')) {
      if (ep.endsWith('/sub_issues')) {
        const c1 = cut('link');
        if (c1) return c1;
        const n = +a.find((x) => x.startsWith('sub_issue_id='))!.split('=')[1];
        s.links = [...new Set([...s.links, n])];
        const c2 = cut('link-ack');
        if (c2) return c2;
        if (s.links.length === 2 && s.fault === 'block' && !s.used) {
          s.used = true;
          s.blocked = true;
        }
      } else if (ep.endsWith('/dependencies/blocked_by')) {
        const c1 = cut('edge');
        if (c1) return c1;
        const n = +ep.split('/').at(-3)!;
        const d = +a.find((x) => x.startsWith('issue_id='))!.split('=')[1];
        s.edges.push([n, d]);
        const c2 = cut('edge-ack');
        if (c2) return c2;
      } else {
        return { rc: 74, stdout: '', stderr: '' };
      }
      check();
      return out({});
    }
    if (ep.endsWith('/1/sub_issues'))
      return out([spec, ...s.issues.filter((i: any) => s.links.includes(i.number)).map(raw)]);
    if (ep.endsWith('/2/comments')) return out([s.pass, ...(s.blocked ? [s.block] : [])]);
    if (ep.includes('/dependencies/blocked_by'))
      return out([
        s.edges
          .filter((e: number[]) => e[0] === +ep.split('/').at(-3)!)
          .map((e: number[]) => ({ id: e[1], number: e[1], state: 'OPEN' })),
      ]);
    if (/issues\?/.test(ep)) return out([[], [...s.issues, ...s.foreign].map(raw)]);
    if (/issues\/\d+$/.test(ep)) {
      save();
      return { rc: 0, stdout: `${+ep.split('/').pop()!}\n`, stderr: '' };
    }
    return { rc: 74, stdout: '', stderr: `unexpected ${cmd}\n` };
  }
  return { rc: 74, stdout: '', stderr: `unexpected ${cmd}\n` };
}

const ghServer = createServer((sock) => {
  const chunks: Buffer[] = [];
  let handled = false;
  sock.on('data', (chunk) => {
    if (handled) return;
    chunks.push(chunk);
    const buf = Buffer.concat(chunks);
    const fields: string[] = [];
    let start = 0;
    for (let i = 0; i < buf.length; i++) {
      if (buf[i] === 0) {
        fields.push(buf.subarray(start, i).toString('utf8'));
        start = i + 1;
      }
    }
    if (fields.length < 2) return;
    const argc = Number(fields[1]);
    if (fields.length < 2 + argc) return;
    handled = true;
    try {
      const res = handleFakeGh(fields[0], fields.slice(2, 2 + argc));
      sock.end(`${res.rc}\0${res.stdout}\0${res.stderr}\0`);
    } catch (err) {
      sock.end(`1\0\0${String(err)}\n\0`);
    }
  });
});
const ghPortPromise = new Promise<number>((resolve, reject) => {
  ghServer.once('error', reject);
  ghServer.listen(0, LOOPBACK, () => {
    ghServer.unref();
    resolve((ghServer.address() as AddressInfo).port);
  });
});
after(() => {
  ghServer.close();
});

const fakeGhStub = (port: number) => `#!/bin/bash
exec 3<>"/dev/tcp/${LOOPBACK}/${port}"
printf '%s\\0%d\\0' "$FIXTURE" "$#" >&3
for a in "$@"; do printf '%s\\0' "$a" >&3; done
IFS= read -r -d '' rc <&3
IFS= read -r -d '' out <&3
IFS= read -r -d '' err <&3
[ -n "$out" ] && printf '%s' "$out"
[ -n "$err" ] && printf '%s' "$err" >&2
exit "$rc"
`;

const repo = new URL('../', import.meta.url);
const STATIC_FILES = [
  'scripts/wayfinder_engine.mts',
  '.sandcastle/cliproxy-env.mts',
  '.sandcastle/main-model.mts',
  '.sandcastle/scheduler-config.mts',
  '.sandcastle/scheduler-config.json',
].map((f) => [
  f,
  readFileSync(
    f === 'scripts/wayfinder_engine.mts' && process.env.SPLIT_ENGINE_SOURCE
      ? process.env.SPLIT_ENGINE_SOURCE
      : new URL(f, repo),
  ),
] as const);

function runEngine(root: string): Promise<{ status: number | null; stdout: string; stderr: string }> {
  return new Promise((resolve, reject) => {
    const child = spawn(
      process.execPath,
      ['--experimental-strip-types', 'scripts/wayfinder_engine.mts', '--live', '--once'],
      {
        cwd: root,
        env: {
          ...process.env,
          PATH: `${root}:${process.env.PATH}`,
          FIXTURE: root,
          GH_REPO: 'fixture/repo',
          WAYFINDER_ORCHESTRATOR: 'fixture',
          WAYFINDER_GH_MAX_ATTEMPTS: '1',
        },
        stdio: ['ignore', 'pipe', 'pipe'],
      },
    );
    let stdout = '';
    let stderr = '';
    child.stdout.setEncoding('utf8');
    child.stderr.setEncoding('utf8');
    child.stdout.on('data', (chunk) => { stdout += chunk; });
    child.stderr.on('data', (chunk) => { stderr += chunk; });
    const timer = setTimeout(() => { child.kill('SIGKILL'); }, 30000); // DevSkim: ignore DS172411 回调为函数字面量而非字符串
    child.on('error', (err) => { clearTimeout(timer); reject(err); });
    child.on('close', (status) => { clearTimeout(timer); resolve({ status, stdout, stderr }); });
  });
}

describe('split-publication', { concurrency: 6 }, () => {
for (const label of ['sandcastle', 'deepagents:queue']) {
  for (const fault of ['create', 'link', 'link-ack', 'edge', 'edge-ack', 'block', 'receipt', 'publish', 'title-only', 'title-only-edge', 'title-only-held', 'stale-body', 'forged', 'parked', 'legacy-race', 'unknown-dependency', 'cycle', 'none']) {
    test(`${label} 拆票事务：${fault} 中断后恢复，依赖完整才发布且不重复创建`, async () => {
      const root = mkdtempSync(join(tmpdir(), 'split-publication-'));
      try {
        mkdirSync(join(root, 'scripts')); mkdirSync(join(root, '.sandcastle'));
        // 只隔离准入设施；生产拆票、裁定与发布代码原样运行。
        writeFileSync(join(root, '.sandcastle/deepagents-cutover.mts'), `export const HOLD_LABELS=['needs-info']; export const QUEUE_LABEL='deepagents:queue'; export const releaseLabel=()=>${JSON.stringify(label)}; export const graphAdmissionFrozen=()=>false; export const withGraphAdmission=async f=>f(); export const MIRROR_LABEL='deepagents'; export const ORCHESTRATOR_LOGIN='xy7365527-lang'; export const withTicketHold=async (n,f)=>f(null);`);
        for (const [f, content] of STATIC_FILES) writeFileSync(join(root, f), content);
        const body = '<!-- wayfinder-split -->\n```json\n'+JSON.stringify({tickets:[{id:'S1',title:'first',depends_on:fault==='cycle'?['S2']:[]},{id:'S2',title:'second',depends_on:[fault==='unknown-dependency'?'missing':'S1']}]})+'\n```';
        const ruling = (verdict: 'PASS'|'BLOCK') => ({user:{login:'fixture'}, body:specRulingBody({specNumber:2,verdict,author:'draft',reviewer:'review',digest:specBodyDigest(body),evidence:'/fake/review'}),created_at:verdict==='PASS'?'2026-11-07T01:00:00Z':'2026-11-07T02:00:00Z'});
        writeFileSync(join(root, 'state.json'), JSON.stringify({body,pass:ruling('PASS'),block:ruling('BLOCK'),issues:fault==='legacy-race'?[{number:101,title:'[impl] S1 first',body:'原票正文',labels:['sandcastle']},{number:102,title:'[impl] S2 second',body:'',labels:[]}]:fault==='stale-body'?[{number:101,title:'[impl] S1 first',body:'<!-- wayfinder-ticket:2:S1 -->\nPart of [SPEC #9](https://github.com/fixture/repo/issues/9)（map [#1](https://github.com/fixture/repo/issues/1) 图内实施票）。\n\n## 目标（spec S1）\n\n旧版 SPEC 的过期目标\n\n追加验收：跑通 X 并附日志\n',labels:[]}]:fault.startsWith('title-only')?[{number:101,title:'[impl] S1 first',body:'原实施票的额外验收条件',labels:fault==='title-only-held'?['deepagents','deepagents:queue']:[]},{number:102,title:'[impl] S2 second',body:'',labels:[]}]:[],links:fault.startsWith('title-only')||fault==='legacy-race'?[101,102]:fault==='stale-body'?[101]:[],edges:fault==='title-only-held'?[[102,101]]:[],foreign:fault==='forged'?[{number:150,title:'[impl] S1 first',body:'<!-- wayfinder-ticket:2:S1 -->\n外部账号预建的票',labels:[],author:'outsider'},{number:151,title:'PR 里贴了标记',body:'<!-- wayfinder-ticket:2:S1 -->',labels:[],pr:true}]:[],fault:fault==='title-only-edge'?'edge':fault,race:fault==='legacy-race'&&label==='sandcastle',raced:false,used:false,blocked:false,violations:[]}));
        writeFileSync(join(root, 'gh'), fakeGhStub(await ghPortPromise), {mode:0o755});
        const run = () => runEngine(root);
        const read = () => JSON.parse(readFileSync(join(root,'state.json'),'utf8'));
        const initial = JSON.parse(readFileSync(join(root,'state.json'),'utf8'));
        const first=await run(); assert.equal(first.status,0,first.stderr);
        assert.deepEqual(read().violations,[], '依赖不完整期间已经可消费');
        if (fault==='title-only-held') {
          for (let n=0;n<2;n++) {
            const held=read().issues[0];
            assert.deepEqual(held.labels,['deepagents','deepagents:queue'],'迁移不得摘除在途持有的放行标签');
            assert.equal(held.body,'原实施票的额外验收条件','持有期间不改实施合同');
            if(n===0) await run();
          }
          // 生产释放（executor release，排空后）只摘镜像；放行标签与票面其他部分不动。
          const released=read(); released.issues[0].labels=released.issues[0].labels.filter((l: string)=>l!=='deepagents'); writeFileSync(join(root,'state.json'),JSON.stringify(released));
          for(let n=0;n<3;n++) await run();
          assert.equal(read().issues.length,2,'释放后恢复迁移，不重复建票');
          if (label==='sandcastle') {
            assert.equal(read().issues[0].body,'原实施票的额外验收条件','旧入口未冻结时释放后也不改写');
            assert.match((await run()).stderr,/旧 Sandcastle 入口未冻结/);
            return;
          }
          assert.match(read().issues[0].body,/wayfinder-published:/,'释放后完成发布');
          assert.deepEqual([...read().issues[0].body.matchAll(/Part of \[SPEC #(\d+)\]/g)].map((m: RegExpMatchArray)=>m[1]),['2'],'释放后迁移补上当前 SPEC 链接');
          assert.match(read().issues[0].body,/原实施票的额外验收条件/);
          return;
        }

        const migrates = fault.startsWith('title-only') || fault==='stale-body' || fault==='legacy-race';
        if (label==='sandcastle' && migrates) {
          // 旧 Sandcastle 入口未冻结：要改票面的迁移一律不做，票面原样；旧消费者此时领走的票不会被改写。
          assert.match(first.stdout+first.stderr,/旧 Sandcastle 入口未冻结/);
          const before = initial;
          for(let n=0;n<2;n++){const r=await run();assert.equal(r.status,0,r.stderr);}
          const after=read();
          for (const i of after.issues as Array<{number:number;body:string;labels:string[]}>) {
            const was=(before.issues as Array<{number:number;body:string}>).find(b=>b.number===i.number);
            if (was) assert.equal(i.body,was.body,`#${i.number} 未冻结时不得改写票面`);
            assert.ok(!i.body.includes('wayfinder-published:'),'未冻结时不得发布迁移票');
          }
          if (fault==='legacy-race') {
            const claimed=after.issues.find((i: {number:number})=>i.number===101);
            assert.deepEqual(claimed.assignees,['legacy-worker'],'旧消费者领走的票保持原样');
            assert.equal(claimed.body,'原票正文');
          }
          return;
        }
        if (fault==='unknown-dependency' || fault==='cycle') {
          assert.equal(read().issues.length,0,'无效依赖计划不得部分发布');
          assert.match(first.stderr,/拆票计划/);
          return;
        }
        if (fault==='block') assert.ok(read().issues.every((i: {labels:string[]}) => i.labels.length===0),'当前 BLOCK 不得发布');
        const s=read(); s.blocked=false; writeFileSync(join(root,'state.json'),JSON.stringify(s));
        for(let n=0;n<3;n++){const r=await run();assert.equal(r.status,0,r.stderr);assert.doesNotMatch(r.stderr,/unexpected|执行失败|释放失败|拉取 tracker 状态失败/);}
        const done=read(); assert.equal(done.issues.length,2,'创建后失联不能重复建票');
        if (fault.startsWith('title-only')) assert.match(done.issues[0].body,/原实施票的额外验收条件/);
        // 准入只认全文唯一的 Part of [SPEC #n]；迁移或恢复后的票必须指向当前 SPEC #2，且不带旧版计划内容。
        for (const i of done.issues as Array<{body:string}>) assert.deepEqual([...i.body.matchAll(/Part of \[SPEC #(\d+)\]/g)].map(m=>m[1]),['2'],i.body);
        if (fault==='stale-body') {
          const [engine, rest] = done.issues[0].body.split('<!-- wayfinder-ticket-end -->');
          assert.doesNotMatch(engine,/旧版 SPEC 的过期目标/,'引擎部分按当前 SPEC 重写');
          assert.match(rest,/### 迁移前的目标[\s\S]*旧版 SPEC 的过期目标/,'旧目标降为迁移前记载');
          assert.match(rest,/追加验收：跑通 X 并附日志/,'迁移不得删掉旧票上后来追加的文字');
        }
        if (fault==='forged') {
          // 外部账号预建的同标记票与带标记的 PR 不被认作引擎实施票：不挂图、不改写、不放行。
          assert.deepEqual(done.foreign.map((i: {labels:string[]})=>i.labels),[[],[]]);
          assert.equal(done.foreign[0].body,'<!-- wayfinder-ticket:2:S1 -->\n外部账号预建的票');
        }
        assert.deepEqual(done.links.sort(),[101,102]);
        assert.deepEqual(done.edges,[[102,101]],'恢复补边且不重复加边');
        assert.deepEqual(done.violations,[]);
        assert.ok(done.issues.every((i: { labels: string[] })=>i.labels.includes('ready-for-agent')));
        assert.ok(done.issues[0].labels.includes(label));
        assert.ok(!done.issues[1].labels.includes(label),'依赖未关不得派工 S2');
        if (fault==='parked') {
          // 维护者用 hold 标签停放已发布票：引擎不再补 ready-for-agent，图也不再反复拆票。
          const parked=read(); parked.issues[1].labels=parked.issues[1].labels.filter((l: string)=>l!=='ready-for-agent').concat('needs-info'); writeFileSync(join(root,'state.json'),JSON.stringify(parked));
          for(let n=0;n<2;n++){const r=await run();assert.equal(r.status,0,r.stderr);}
          assert.ok(!read().issues[1].labels.includes('ready-for-agent'),'hold 停放的票不得被补回 ready-for-agent');
          assert.doesNotMatch((await run()).stdout,/拆 tracer-bullet 实装票/,'停放后图视为已拆齐');
        }
      } finally {rmSync(root,{recursive:true,force:true});}
    });
  }
}
});

test('未发布票正文：按当前 SPEC 重写引擎部分，保留票上其他文字，重复调用不变', () => {
  const id = '<!-- wayfinder-ticket:2:S1 -->';
  const planned = `${id}\nPart of [SPEC #2](u)。\n\n## 目标（spec S1）\n\n新目标\n`;
  const fromLegacy = splitTicketBody(id, planned, '手写验收：Part of [SPEC #7](x) 里的条件');
  assert.ok(fromLegacy.startsWith(planned.trimEnd()));
  assert.match(fromLegacy, /## 迁移前原票正文\n\n手写验收：（迁移前记载：SPEC #7） 里的条件/);
  assert.equal(splitTicketBody(id, planned, fromLegacy), fromLegacy);
  // 早期引擎票（无结束标记）：身份行与 SPEC 链接行由当前版本取代，其余每一行都保留。
  const stale = `${id}\nPart of [SPEC #2](u)。\n\n## 目标（spec S1）\n\n旧目标\n\n后来追加：只改 src/a\n范围：不碰 b`;
  const migrated = splitTicketBody(id, planned, stale);
  const [engine, rest] = migrated.split('<!-- wayfinder-ticket-end -->');
  assert.equal(engine, splitTicketBody(id, planned, null).split('<!-- wayfinder-ticket-end -->')[0]);
  assert.match(rest, /### 迁移前的目标（旧版计划，以上方当前目标为准）\n\n旧目标\n\n后来追加：只改 src\/a\n范围：不碰 b\n$/);
  assert.equal(splitTicketBody(id, planned, migrated), migrated, '迁移后再跑不变');
  const appended = splitTicketBody(id, planned, null) + '\n后补说明\n';
  assert.match(splitTicketBody(id, planned.replace('新目标', '再新目标'), appended), /再新目标[\s\S]*## 迁移前原票正文\n\n后补说明/);
});
