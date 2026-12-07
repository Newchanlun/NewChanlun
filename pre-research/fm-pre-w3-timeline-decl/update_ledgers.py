#!/usr/bin/env python3
"""Update B-7 and B-27 in formal_math/HISTORY.md and formal_math/formalization.yaml."""
import sys
from pathlib import Path

B27_INSERT = (
    "整段走势上的阶段读取落为 Chan.Defs.Signal.RhythmPolicy、"
    "Chan.Defs.Signal.RhythmPolicy.latestActive、"
    "Chan.Defs.Signal.Decomposition.reorigin?、"
    "Chan.Defs.Signal.firstPointAt、"
    "Chan.Defs.Signal.rhythmAnchor? 与 Chan.Defs.Signal.rhythmTimeline?："
    "沿切点把观察起点换到某个第一类买卖点上再读 Chan.Defs.Signal.rhythmAt?；"
    "不止一个第一类买卖点与观察切点有关时由哪一个决定阶段，原文未定，"
    "由显式的策略参数给出（最近点策略，或带调用方传入选择函数的活动策略）。"
)

B7_APPEND = (
    "依 #2596 与 PR #2617，补充登记主干 Chan.Defs.Base.penOnlineState 在追加一根 K 线时的状态转移"
    "（对应 091:34 的连接表；以下否定的都是相对主干声明的字面读法，不否定原文）："
    "其一，「追加一根合并 K 线后，前后状态落在 091:34 的连接表内」有内核反例 "
    "ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending、"
    "ChanTest.PenStateMachineWitnesses.down_extending_to_up_extending 与 "
    "ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending_without_break"
    "（延伸状态追加一根后直接到反向的延伸状态）；"
    "加上结构前提 Chan.Proofs.PenStateMachine.oneEvent091 后连接表成立"
    "（Chan.Proofs.PenStateMachine.transition_allowed091），"
    "连接表里的每一种连接都有实例（Chan.Proofs.PenStateMachine.transition_realized）。"
    "其二，「追加一根后不落到反向的构造状态」的四条全称命题，"
    "在自然数价格上对任意无包含的合并 K 线列被内核反例否定"
    "（ChanTest.PenTransitionCounterexamples.disproof_transition_from_up_forming、"
    "ChanTest.PenTransitionCounterexamples.disproof_transition_from_down_forming、"
    "ChanTest.PenTransitionCounterexamples.disproof_transition_from_up_extending_not_down_forming 与 "
    "ChanTest.PenTransitionCounterexamples.disproof_transition_from_down_extending_not_up_forming），"
    "在整列是 Chan.Defs.Base.klineNormalize 的输出时成立"
    "（Chan.Proofs.PenStateMachine.transition_from_up_forming_normalized、"
    "Chan.Proofs.PenStateMachine.transition_from_down_forming_normalized、"
    "Chan.Proofs.PenStateMachine.transition_from_up_extending_not_down_forming_normalized 与 "
    "Chan.Proofs.PenStateMachine.transition_from_down_extending_not_up_forming_normalized）。"
    "其三，把时钟换成追加一根原始 K 线，从延伸状态出发的两条不成立："
    "ChanTest.PenTransitionCounterexamples.tick_up_extending_cex 与 "
    "ChanTest.PenTransitionCounterexamples.tick_down_extending_cex"
    "（分型区间不重合的新笔规则、取早破平，状态由延伸直接变为反向的构造）。"
)


def replace_once(text: str, old: str, new: str, label: str) -> str:
    cnt = text.count(old)
    if cnt != 1:
        raise SystemExit(f"ERROR [{label}]: expected 1 occurrence, found {cnt}")
    return text.replace(old, new, 1)


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit("Usage: update_ledgers.py <repo>")
    repo = Path(sys.argv[1])

    hist_path = repo / "formal_math" / "HISTORY.md"
    yaml_path = repo / "formal_math" / "formalization.yaml"

    hist = hist_path.read_text(encoding="utf-8")
    # HISTORY B-7 header
    hist = replace_once(
        hist,
        "- **B-7**（#2323，#2559、#2558、#2560、#2557 修订）：",
        "- **B-7**（#2323，#2559、#2558、#2560、#2557、#2596 修订）：",
        "HISTORY B-7 header",
    )
    # HISTORY B-7 tail
    hist = replace_once(
        hist,
        "与 Chan.Defs.Base.PenTiePolicy.preferLater（取晚）。\n",
        f"与 Chan.Defs.Base.PenTiePolicy.preferLater（取晚）。{B7_APPEND}\n",
        "HISTORY B-7 tail",
    )
    # HISTORY B-27 insert
    hist = replace_once(
        hist,
        "三个函数只读取以分解的观察起点为第一类买卖点的那一次构造。分型版（`108:18`）的区间与边沿在",
        f"三个函数只读取以分解的观察起点为第一类买卖点的那一次构造。{B27_INSERT}分型版（`108:18`）的区间与边沿在",
        "HISTORY B-27 insert",
    )

    yml = yaml_path.read_text(encoding="utf-8")
    # YAML B-7 history_revision tail
    yml = replace_once(
        yml,
        '与 Chan.Defs.Base.PenTiePolicy.preferLater（取晚）。"\n',
        f'与 Chan.Defs.Base.PenTiePolicy.preferLater（取晚）。{B7_APPEND}"\n',
        "YAML B-7 history_revision",
    )
    # YAML B-27 target_modules
    yml = replace_once(
        yml,
        '    - "Chan.Defs.Signal.Rhythm"\n    - "#2323"\n',
        '    - "Chan.Defs.Signal.Rhythm"\n    - "Chan.Defs.Signal.RhythmTimeline"\n    - "#2323"\n',
        "YAML B-27 target_modules",
    )
    # YAML B-27 history_revision insert
    yml = replace_once(
        yml,
        "三个函数只读取以分解的观察起点为第一类买卖点的那一次构造。分型版（108:18）的区间与边沿在",
        f"三个函数只读取以分解的观察起点为第一类买卖点的那一次构造。{B27_INSERT}分型版（108:18）的区间与边沿在",
        "YAML B-27 history_revision",
    )

    hist_path.write_text(hist, encoding="utf-8")
    yaml_path.write_text(yml, encoding="utf-8")

    # Verify HISTORY vs YAML correspondence for B-7 and B-27
    h_lines = hist.splitlines()
    y_lines = yml.splitlines()

    def get_hist(tag: str) -> str:
        for l in h_lines:
            if l.startswith(f"- **{tag}**"):
                return l
        raise RuntimeError(tag)

    def get_yaml_hr(tag: str) -> str:
        in_tag = False
        for l in y_lines:
            if l.strip() == f'- id: "{tag}"':
                in_tag = True
            elif in_tag and l.startswith("- id: "):
                break
            elif in_tag and l.strip().startswith("history_revision: "):
                return l
        raise RuntimeError(tag)

    for tag in ("B-7", "B-27"):
        h_body = get_hist(tag).split("：", 1)[1]
        y_line = get_yaml_hr(tag).strip()[len("history_revision: "):]
        assert y_line.startswith('"') and y_line.endswith('"')
        y_body = y_line[1:-1]
        assert h_body.replace("`", "") == y_body, f"mismatch between HISTORY and YAML for {tag}"
        print(f"CORRESPONDENCE_OK {tag} len_hist={len(h_body)} len_yaml={len(y_body)}")

    print("LEDGER_UPDATE_OK")


if __name__ == "__main__":
    main()
