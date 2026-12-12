# -*- coding: utf-8 -*-
"""从 Lean 源里取定理陈述并按顶层 `∧` 拆合取项、按顶层 ` = ` 拆左右两边（make_expect_v2 与 check_expect 共用）。

只做括号配对的文本切分，不解析 Lean。括号：() [] {} ⟨⟩。
"""
import re

OPEN = "([{⟨"
CLOSE = ")]}⟩"


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def theorem_statement(src, name):
    """返回 `theorem name ... :` 之后、`:=` 之前的陈述文本（含参数时只取冒号后的结论）。"""
    m = re.search(r"^theorem " + re.escape(name) + r"\b", src, re.M)
    if m is None:
        raise KeyError(name)
    rest = src[m.end():]
    end = rest.index(":=")
    head = rest[:end]
    # 结论从顶层第一个独立的 " :" 之后开始（参数里的冒号都在括号内）
    depth = 0
    for i, ch in enumerate(head):
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        elif ch == ":" and depth == 0:
            return norm(head[i + 1:])
    raise ValueError(name)


def split_top(s, sep):
    parts, depth, buf, i = [], 0, "", 0
    while i < len(s):
        ch = s[i]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        if depth == 0 and s.startswith(sep, i):
            parts.append(buf)
            buf = ""
            i += len(sep)
            continue
        buf += ch
        i += 1
    parts.append(buf)
    return [norm(p) for p in parts]


def conjuncts(stmt):
    return split_top(stmt, " ∧ ")


def lhs_rhs(conj):
    """顶层第一个 ` = ` 处拆开；没有则返回 (conj, None)。"""
    ps = split_top(conj, " = ")
    if len(ps) == 1:
        return conj, None
    return ps[0], " = ".join(ps[1:])
