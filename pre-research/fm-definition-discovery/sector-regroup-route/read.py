"""Read two exact quotes, construct a witness tree and check every edge on its named path."""
import json
import sys
from fractions import Fraction as F
from operator import lt, le
from pathlib import Path


def load(path):
    obj = json.loads(Path(path).read_text(encoding="utf-8"))
    data = {}
    for i, q, p0, p1 in obj["quotes"]:
        if not isinstance(i, str) or i in data:
            raise ValueError("叶名须为互异字符串")
        if not all(type(x) in (str, int) for x in (q, p0, p1)):
            raise ValueError("价格和系数使用整数或有理数字符串")
        q, p0, p1 = map(F, (q, p0, p1))
        if min(q, p0, p1) <= 0:
            raise ValueError("两拍价格和有效数量均须严格为正")
        data[i] = (q*p0, q*p1)
    target = obj["target"]
    if target not in data:
        raise ValueError("点名叶必须在非空根内")
    return data, target, obj.get("trees", {})


def grouping(names):
    return names[0] if len(names) == 1 else names


def evaluate(data, target, tree):
    def walk(node):
        if isinstance(node, str):
            if node not in data:
                raise ValueError(f"不在原成分中：{node}")
            p0, p1 = data[node]
            return {node}, p0, p1, [p1/p0] if node == target else []
        if not isinstance(node, list) or len(node) < 2:
            raise ValueError("分组必须至少有两个孩子")
        members, a, b, path = set(), F(0), F(0), []
        for child in node:
            cs, ca, cb, route = walk(child)
            if not members.isdisjoint(cs):
                raise ValueError("同一叶被重复计入")
            members.update(cs)
            a, b = a+ca, b+cb
            if route:
                path = route
        return members, a, b, [b/a, *path] if path else []
    members, a, b, path = walk(tree)
    if members != set(data):
        raise ValueError("分组没有覆盖原来的全部股票")
    return a, b, path


def run(file):
    data, i, given = load(file)
    gross = {j: b/a for j, (a, b) in data.items()}
    remaining = [j for j in data if j != i]
    possible_tree = [i, grouping(remaining)] if remaining else i
    a, b, _ = evaluate(data, i, possible_tree)
    root = b/a
    print(f"点名={i}；根原始汇总={a}→{b}；根倍率={root}；叶倍率=" +
          ",".join(f"{j}:{v}" for j,v in gross.items()))
    for name, cmp in (("严格", lt), ("不弱", le)):
        rival = next((j for j in remaining if not cmp(gross[j], root)), None)
        exists = not remaining or cmp(root, gross[i])
        print(f"{name}：每棵={rival is None}，存在={exists}")
        trials = []
        if exists:
            trials.append(("可达证人", possible_tree, True))
        if rival is not None:
            trials.append(("反证树", [rival, grouping([j for j in data if j != rival])], False))
        trials.extend((k, v, None) for k, v in given.items())
        for role, tr, want in trials:
            x, y, rates = evaluate(data, i, tr)
            ok = all(cmp(s,t) for s,t in zip(rates, rates[1:]))
            if (x,y) != (a,b) or (want is not None and ok != want):
                raise AssertionError("证人实算与判据不合")
            print(f"  {role} {json.dumps(tr, ensure_ascii=False, separators=(',',':'))}：" +
                  " → ".join(map(str, rates)) + f"；通过={ok}")


if __name__ == "__main__":
    run(sys.argv[1])
