"""从行情 JSON 回放公共入口；在 formal_lab 下运行 python3 tools/regroup/check.py。"""
import json
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
LAB = HERE.parent.parent


def query(command, case):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "case.json"
        path.write_text(json.dumps(case), encoding="utf-8")
        proc = subprocess.run(
            ["lake", "env", "lean", "--run", str(HERE / "Read.lean"), command, str(path)],
            cwd=LAB, capture_output=True, text=True, check=True,
        )
    return json.loads(proc.stdout)


def unit(prices, tree, target="A"):
    return {"quotes": [[chr(65 + i), 1, 1, p] for i, p in enumerate(prices)],
            "tree": tree, "target": target}


def check():
    case = json.loads((HERE / "example.json").read_text())
    actual = query("select", case)
    assert actual["strictAll"] == ["A"]
    amounts = [[k, str(Fraction(n)*Fraction(p)), p, f] for k, n, p, f in case["quotes"]]
    assert query("select", {"amounts": amounts, "tree": case["tree"]}) == actual
    bound = query("named", case)
    assert bound["edges"] == actual["strictEdges"]
    assert [(e["atStart"], e["atFinish"]) for e in bound["edges"]] == [
        ("25/33", "75/79"), ("2/5", "61/150"), ("3/5", "49/61")]
    failed = query("guarantee", case)
    assert not failed["guaranteed"]
    assert {frozenset(failed[g]) for g in ("A", "B")} == {frozenset("AD"), frozenset("BC")}
    replay = query("select", {**case, "tree": failed["actual"]["tree"]})
    assert replay == failed["actual"] and replay["strictWinner"] is None
    assert replay["weakAll"] == ["A", "C"]
    case["quotes"][2][3], case["quotes"][3][3] = "29/3", 30
    other = query("select", case)
    assert other["strictWinner"] == "A" and other["strictEdges"] == actual["strictEdges"]
    assert query("guarantee", case)["guaranteed"]

    # 所有编制能选到某股，但没有任何一股能预先点名。
    case = unit([6, 5, 1], ["B", ["A", "C"]])
    assert query("guarantee", case)["guaranteed"]
    for target in "ABC":
        assert not query("named", {**case, "target": target})["strict"]["everyTree"]
    named = query("named", case)
    assert named["strict"] == {"fixed": False, "someTree": True, "everyTree": False}
    assert not named["weak"]["fixed"]

    # 三种等叶数配对都让 A 通过；自由二叉允许根作 1+3 分割。
    case = unit([10, 8, 2, 1], None)
    for mate in "BCD":
        case["tree"] = [["A", mate], [j for j in "BCD" if j != mate]]
        assert query("named", case)["strict"]["fixed"]
    case["tree"] = ["B", ["A", ["C", "D"]]]
    assert not query("named", case)["strict"]["fixed"]

    # 等号停在本模式；优先最强的子组 AB 会错过 C。
    case = unit([6, 6, 5, 1], [["A", "B"], "C", "D"])
    grid = query("select", case)
    assert grid["strictAll"] == ["C"] and grid["weakAll"] == ["A", "B", "C"]
    solo = {"quotes": [["Z", "7/4", 9, 3]], "tree": "Z", "target": "Z"}
    answer = query("named", solo)
    assert answer["edges"] == [] and all(all(answer[k].values()) for k in ("strict", "weak"))

    # 竞争叶和根触等：A 的存在条件仍成立，全称只在弱模式成立。
    tie = unit([5, 3, 1], ["B", ["A", "C"]])
    answer = query("named", tie)
    assert not answer["strict"]["everyTree"] and answer["weak"]["everyTree"]
    assert answer["strict"]["someTree"] and not answer["strict"]["fixed"]
    assert Fraction(answer["edges"][0]["atStart"]) == Fraction(answer["edges"][0]["atFinish"])
    print("通过：同路径异全称、实际失败树回投、定名量词、自由二叉、严格与不弱、多叉及单叶。")


if __name__ == "__main__":
    check()
