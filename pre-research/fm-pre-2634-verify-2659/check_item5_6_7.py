#!/usr/bin/env python3
"""独立核对阻断项 5（挖掘结果零反例）、阻断项 6（约简不丢规则）与阻断项 7（三条校准规律）。

完全独立实现，不导入或调用仓库中的 sm.py / sm_mine.py。
"""

from collections import defaultdict
import json
from pathlib import Path
import sys


def opposite(lit: str) -> str:
    return lit[1:] if lit.startswith("!") else "!" + lit


def split_offset(lit: str):
    neg = lit.startswith("!")
    base = lit[1:] if neg else lit
    root, sep, off = base.rpartition("+")
    if sep and off.isdecimal():
        return neg, root, int(off)
    return neg, base, 0


def load_objects(objects_path: Path, local_cols: list):
    width = len(local_cols)
    with objects_path.open(encoding="utf-8") as f:
        header_line = f.readline().strip()
        backing_flags = json.loads(header_line)
        if not isinstance(backing_flags, list) or len(backing_flags) != width:
            raise AssertionError(f"objects.tsv 首行背书数组长度不符：{len(backing_flags)} != {width}")
        objects = []  # list of (n, key_str, i, mask)
        shapes_by_len = defaultdict(int)
        for line_no, raw in enumerate(f, start=2):
            parts = raw.rstrip("\n").split("\t")
            if len(parts) != 3:
                raise AssertionError(f"objects.tsv 第 {line_no} 行列数不是 3")
            n = int(parts[0])
            key_str = parts[1]
            masks = [int(x) for x in parts[2].split()]
            if len(masks) != n:
                raise AssertionError(f"objects.tsv 第 {line_no} 行位图数 {len(masks)} != {n}")
            shapes_by_len[n] += 1
            for i, mask in enumerate(masks):
                if not (0 <= mask < (1 << width)):
                    raise AssertionError(f"objects.tsv 第 {line_no} 行位图越界：{mask}")
                objects.append((n, key_str, i, mask))
    return backing_flags, objects, dict(shapes_by_len)


class IndependentEvaluator:
    def __init__(self, local_cols: list, objects: list):
        self.cols = local_cols
        self.width = len(local_cols)
        self.col_idx = {c["id"]: idx for idx, c in enumerate(local_cols)}
        self.col_hi = {c["id"]: c["span"][1] for c in local_cols}
        self.dual_map = {}
        for c in local_cols:
            cid = c["id"]
            d = c.get("dual", cid)
            self.dual_map[cid] = d
            self.dual_map["!" + cid] = opposite(d)
        self.by_root_off = {}
        self.offsets = sorted({split_offset(c["id"])[2] for c in local_cols})
        for c in local_cols:
            _, root, off = split_offset(c["id"])
            self.by_root_off[(root, off)] = c["id"]
        self.objects = objects
        self._eval_cache = {}

    def guard(self, premises, conclusion) -> int:
        return max(self.col_hi[lit.lstrip("!")] for lit in (*premises, conclusion))

    def eval_lit(self, lit: str, n: int, i: int, mask: int):
        neg = lit.startswith("!")
        cid = lit[1:] if neg else lit
        if i + self.col_hi[cid] > n:
            return None
        bit_pos = self.width - 1 - self.col_idx[cid]
        val = bool((mask >> bit_pos) & 1)
        return (not val) if neg else val

    def check_implication(self, premises, conclusion):
        key = (tuple(sorted(premises)), conclusion)
        if key in self._eval_cache:
            return self._eval_cache[key]
        req_guard = self.guard(premises, conclusion)
        # 预编译位掩码加速独立校验
        pos_mask = 0
        neg_mask = 0
        for p in premises:
            neg = p.startswith("!")
            cid = p[1:] if neg else p
            bit = 1 << (self.width - 1 - self.col_idx[cid])
            if neg:
                neg_mask |= bit
            else:
                pos_mask |= bit
        c_neg = conclusion.startswith("!")
        c_cid = conclusion[1:] if c_neg else conclusion
        c_bit = 1 << (self.width - 1 - self.col_idx[c_cid])

        counterexamples = []
        applicable_count = 0
        support_by_len = defaultdict(int)
        for n, key_str, i, mask in self.objects:
            if i + req_guard > n:
                continue
            applicable_count += 1
            if (mask & pos_mask) == pos_mask and (mask & neg_mask) == 0:
                c_val = bool(mask & c_bit)
                if c_neg:
                    c_val = not c_val
                if not c_val:
                    if len(counterexamples) < 5:
                        counterexamples.append((n, key_str, i))
                else:
                    support_by_len[n] += 1
        res = (counterexamples, sum(support_by_len.values()), dict(support_by_len), applicable_count)
        self._eval_cache[key] = res
        return res

    def shift_rule(self, premises, conclusion, delta: int):
        out = []
        for lit in (*premises, conclusion):
            neg, root, off = split_offset(lit)
            target = self.by_root_off.get((root, off + delta))
            if target is None:
                return None
            out.append(("!" + target) if neg else target)
        return tuple(sorted(out[:-1])), out[-1]

    def dual_rule(self, premises, conclusion):
        return tuple(sorted(self.dual_map[p] for p in premises)), self.dual_map[conclusion]

    def contrapositives(self, premises, conclusion):
        # 析取式 ¬p_1 ∨ ... ∨ ¬p_k ∨ c 的所有定向
        res = {(tuple(sorted(premises)), conclusion)}
        plist = list(premises)
        for idx, lit in enumerate(plist):
            new_p = tuple(sorted(plist[:idx] + plist[idx + 1 :] + [opposite(conclusion)]))
            res.add((new_p, opposite(lit)))
        return res

    def all_valid_instances(self, premises, conclusion):
        """生成平移、对偶、逆否的全部合法且在对象表上无反例且有支持的实例。"""
        base_min = min(split_offset(lit)[2] for lit in (*premises, conclusion))
        instances = set()
        for off in self.offsets:
            shifted = self.shift_rule(premises, conclusion, off - base_min)
            if shifted is None:
                continue
            for form in (shifted, self.dual_rule(*shifted)):
                for ps, c in self.contrapositives(*form):
                    # 排除同文字与否定同在前件或结论重复
                    if len(set(ps)) != len(ps):
                        continue
                    if any(opposite(x) in ps for x in ps) or c in ps or opposite(c) in ps:
                        continue
                    cex, sup, _, _ = self.check_implication(ps, c)
                    if not cex and sup > 0:
                        instances.add((ps, c))
        return instances


def forward_derive(target_premises, target_conclusion, target_guard, inference_rules):
    """独立前向推理：只用 guard <= target_guard 的规则。"""
    facts = {p: () for p in target_premises}
    changed = True
    while changed:
        changed = False
        for x in list(facts.keys()):
            if opposite(x) in facts:
                return True, sorted(set(facts[x]) | set(facts[opposite(x)])), True
        if target_conclusion in facts:
            return True, sorted(set(facts[target_conclusion])), False
        for (ps, c), (need, src_id) in inference_rules.items():
            if need <= target_guard and c not in facts and all(p in facts for p in ps):
                used = {src_id}
                for p in ps:
                    used.update(facts[p])
                facts[c] = tuple(sorted(used))
                changed = True
    if target_conclusion in facts:
        return True, sorted(set(facts[target_conclusion])), False
    return False, None, False


def main():
    if len(sys.argv) != 4:
        print("用法：check_item5_6_7.py <local.json> <mine_out_dir> <report_json_out>")
        sys.exit(2)
    local_path = Path(sys.argv[1])
    mine_dir = Path(sys.argv[2])
    report_path = Path(sys.argv[3])

    local_cols = json.loads(local_path.read_text(encoding="utf-8"))
    backing_flags, objects, shapes_by_len = load_objects(mine_dir / "objects.tsv", local_cols)
    ev = IndependentEvaluator(local_cols, objects)

    basis = [json.loads(line) for line in (mine_dir / "basis.jsonl").read_text(encoding="utf-8").splitlines() if line.strip()]
    candidates = [json.loads(line) for line in (mine_dir / "candidates.jsonl").read_text(encoding="utf-8").splitlines() if line.strip()]
    classes_doc = json.loads((mine_dir / "classes.json").read_text(encoding="utf-8"))

    print(f"对象表加载完成：长度分布（序型数）={shapes_by_len}，总对象数={len(objects)}，属性数={len(local_cols)}")
    print(f"basis.jsonl 条数={len(basis)}，candidates.jsonl 条数={len(candidates)}")

    # === 阻断项 5：检查 basis.jsonl 每条规则（等价式按双向）零反例 ===
    item5_failures = []
    item5_details = []
    for row in basis:
        kind = row["kind"]
        ps = tuple(row["premises"])
        c = row["conclusion"]
        if kind == "implication":
            cex, sup, sup_by_len, app = ev.check_implication(ps, c)
            rec = {
                "id": row["id"],
                "kind": kind,
                "direction": f"{list(ps)} -> {c}",
                "counterexamples": cex,
                "recomputed_support": sup,
                "basis_support": row["support"],
                "applicable": app,
            }
            item5_details.append(rec)
            if cex:
                item5_failures.append(rec)
        elif kind == "equivalence":
            assert len(ps) == 1
            for dir_label, (dps, dc) in (("fwd", (ps, c)), ("bwd", ((c,), ps[0]))):
                cex, sup, sup_by_len, app = ev.check_implication(dps, dc)
                rec = {
                    "id": row["id"],
                    "kind": f"equivalence({dir_label})",
                    "direction": f"{list(dps)} -> {dc}",
                    "counterexamples": cex,
                    "recomputed_support": sup,
                    "basis_support": row["support"],
                    "applicable": app,
                }
                item5_details.append(rec)
                if cex:
                    item5_failures.append(rec)
        else:
            raise AssertionError(f"未知 basis kind: {kind}")

    print(f"\n=== 阻断项 5 结果：检查 {len(item5_details)} 个方向（覆盖 {len(basis)} 条基规则），反例数={len(item5_failures)} ===")
    for f in item5_failures:
        print("  FAIL:", f)

    # === 构建独立推理库（仅来自 basis.jsonl 与 classes.json） ===
    inference_rules = {}  # (ps, c) -> (need_guard, src_id)
    basis_canonical_instances = defaultdict(set)  # (ps, c) -> set of basis ids

    def add_seed(ps, c, src_id):
        for ips, ic in ev.all_valid_instances(ps, c):
            need = ev.guard(ips, ic)
            prev = inference_rules.get((ips, ic))
            if prev is None or need < prev[0]:
                inference_rules[(ips, ic)] = (need, src_id)
            basis_canonical_instances[(ips, ic)].add(src_id)

    for row in basis:
        ps = tuple(row["premises"])
        c = row["conclusion"]
        if row["kind"] == "implication":
            add_seed(ps, c, row["id"])
        else:
            add_seed(ps, c, row["id"])
            add_seed((c,), ps[0], row["id"])

    # classes.json 里的等价类与方向交替
    for idx, cls in enumerate(classes_doc.get("classes", [])):
        rep = cls["representative"]
        for m in cls["members"]:
            if m != rep:
                add_seed((rep,), m, f"class[{idx}]:{rep}={m}")
                add_seed((m,), rep, f"class[{idx}]:{rep}={m}")
    da = classes_doc.get("direction_alternation", {})
    if da.get("relation"):
        rel = da["relation"]
        a, b = rel["premises"][0], rel["conclusion"]
        add_seed((a,), b, rel["id"])
        add_seed((b,), a, rel["id"])
    for idx, cls in enumerate(da.get("classes", [])):
        rep = cls["representative"]
        for m in cls["members"]:
            if m != rep:
                add_seed((rep,), m, f"dir_class[{idx}]:{rep}={m}")
                add_seed((m,), rep, f"dir_class[{idx}]:{rep}={m}")

    print(f"独立推理库共实例化有效规则：{len(inference_rules)} 条")

    # === 阻断项 6：从 candidates.jsonl 筛选未进基规则，既全量检查，又按固定间隔取 10 条详报 ===
    basis_direct_keys = set()
    for row in basis:
        ps = tuple(sorted(row["premises"]))
        c = row["conclusion"]
        if row["kind"] == "implication":
            basis_direct_keys.add(("implication", ps, c))
        else:
            basis_direct_keys.add(("equivalence", frozenset((ps[0], c))))
            basis_direct_keys.add(("equivalence", frozenset((opposite(ps[0]), opposite(c)))))

    non_basis = []
    for line_idx, row in enumerate(candidates, start=1):
        ps = tuple(sorted(row["premises"]))
        c = row["conclusion"]
        if row["type"] == "implication":
            in_basis = ("implication", ps, c) in basis_direct_keys
        else:
            in_basis = ("equivalence", frozenset((ps[0], c))) in basis_direct_keys
        if not in_basis:
            non_basis.append((line_idx, row))

    print(f"\n=== 阻断项 6：未直接进基的候选共 {len(non_basis)} 条（总候选 {len(candidates)} 条） ===")

    def verify_candidate(line_idx, row):
        ps = tuple(sorted(row["premises"]))
        c = row["conclusion"]
        dirs = [(ps, c)] if row["type"] == "implication" else [(ps, c), ((c,), ps[0])]
        dir_results = []
        all_ok = True
        for dps, dc in dirs:
            g = ev.guard(dps, dc)
            ok, used, contra = forward_derive(dps, dc, g, inference_rules)
            direct_match = sorted(basis_canonical_instances.get((dps, dc), set()))
            if not ok and not direct_match:
                all_ok = False
            dir_results.append({
                "premises": list(dps),
                "conclusion": dc,
                "guard": g,
                "derived": ok,
                "contradiction": contra,
                "used_rules": used,
                "canonical_basis_match": direct_match,
            })
        return {
            "line_no": line_idx,
            "id": row["id"],
            "type": row["type"],
            "premises": list(ps),
            "conclusion": c,
            "ok": all_ok,
            "directions": dir_results,
            "tool_canonical_id": row.get("canonical_id"),
            "tool_derived_from": row.get("derived_from"),
        }

    all_non_basis_results = [verify_candidate(ln, r) for ln, r in non_basis]
    item6_all_failures = [x for x in all_non_basis_results if not x["ok"]]

    # 按行序固定间隔取 10 条：索引 [k * len(non_basis) // 10 for k in range(10)]
    m = len(non_basis)
    sample_indices = [k * m // 10 for k in range(10)]
    sample_10 = [all_non_basis_results[idx] for idx in sample_indices]

    print(f"全量未进基候选检查：{len(all_non_basis_results)} 条，失败数={len(item6_all_failures)}")
    print(f"固定间隔抽样（索引 {sample_indices}，对应 candidates.jsonl 行号 {[x['line_no'] for x in sample_10]}）：")
    for x in sample_10:
        d0 = x["directions"][0]
        print(f"  行 {x['line_no']:3d} | {x['id']} | ok={x['ok']} | derived={d0['derived']} | used={d0['used_rules']} | canon={d0['canonical_basis_match']}")

    # === 阻断项 7：三条校准规律核对 ===
    print("\n=== 阻断项 7：三条校准规律核对 ===")
    all_classes = classes_doc.get("classes", []) + classes_doc.get("direction_alternation", {}).get("classes", [])

    def check_equiv_present(a, b):
        in_class = [c for c in all_classes if a in c["members"] and b in c["members"]]
        in_basis = [
            r["id"]
            for r in basis
            if r["kind"] == "equivalence"
            and (
                frozenset((r["premises"][0], r["conclusion"])) == frozenset((a, b))
                or frozenset((r["premises"][0], r["conclusion"])) == frozenset((opposite(a), opposite(b)))
            )
        ]
        return {"pair": [a, b], "in_classes": in_class, "in_basis": in_basis, "found": bool(in_class or in_basis)}

    cal1 = check_equiv_present("Triple+0", "EndOverlap+0")
    cal2 = check_equiv_present("Window3+0", "Seed+0")

    # 第三条：位置 i 不成核则位置 i+1 成核：!Seed+0 -> Seed+1（或逆否 !Seed+1 -> Seed+0）
    cal3_in_basis = [
        r["id"]
        for r in basis
        if r["kind"] == "implication"
        and (
            (tuple(r["premises"]) == ("!Seed+0",) and r["conclusion"] == "Seed+1")
            or (tuple(r["premises"]) == ("!Seed+1",) and r["conclusion"] == "Seed+0")
        )
    ]
    cal3_guard = ev.guard(("!Seed+0",), "Seed+1")
    cal3_ok, cal3_used, cal3_contra = forward_derive(("!Seed+0",), "Seed+1", cal3_guard, inference_rules)
    cal3 = {
        "rule": "!Seed+0 -> Seed+1",
        "in_basis": cal3_in_basis,
        "derived": cal3_ok,
        "used_rules": cal3_used,
        "contradiction": cal3_contra,
        "found": bool(cal3_in_basis or cal3_ok),
    }

    print(f"  校准1 (Triple+0 <-> EndOverlap+0): found={cal1['found']}, in_basis={cal1['in_basis']}, classes={len(cal1['in_classes'])}")
    print(f"  校准2 (Window3+0 <-> Seed+0): found={cal2['found']}, in_basis={cal2['in_basis']}, classes={len(cal2['in_classes'])}")
    print(f"  校准3 (!Seed+0 -> Seed+1): found={cal3['found']}, in_basis={cal3['in_basis']}, derived={cal3['derived']}, used={cal3['used_rules']}")

    summary = {
        "objects_total": len(objects),
        "shapes_by_len": shapes_by_len,
        "backing_flags_all_true_count": sum(backing_flags),
        "item5": {
            "basis_count": len(basis),
            "directions_checked": len(item5_details),
            "failures_count": len(item5_failures),
            "failures": item5_failures,
            "details": item5_details,
        },
        "item6": {
            "candidates_total": len(candidates),
            "non_basis_total": len(non_basis),
            "all_failures_count": len(item6_all_failures),
            "all_failures": item6_all_failures[:20],
            "sample_indices": sample_indices,
            "sample_10": sample_10,
        },
        "item7": {
            "cal1_triple_endoverlap": cal1,
            "cal2_window3_seed": cal2,
            "cal3_notseed0_seed1": cal3,
        },
    }
    report_path.write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    ok_all = (
        len(item5_failures) == 0
        and len(item6_all_failures) == 0
        and cal1["found"]
        and cal2["found"]
        and cal3["found"]
    )
    print(f"\n综合结论（项 5/6/7）：{'ALL PASS' if ok_all else 'FAILED'}")
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()
