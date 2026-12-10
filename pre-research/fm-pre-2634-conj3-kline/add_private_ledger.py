import json

LEDGER = "/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-2634-conj3-kline/repo/formal_lab/ledger.jsonl"
ADMIT_OUT = "/Users/silencehan/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/1c42aa26-e618-4add-b206-3ab1662a4333/.system_generated/steps/484/output.txt"

with open(ADMIT_OUT) as f:
    missing = []
    for l in f:
        if l.startswith("LAB RED LEDGER_MISSING "):
            name = l.split()[3]
            missing.append(name)

print("Found missing private theorems:", len(missing))

with open(LEDGER) as f:
    existing_lines = [l.rstrip("\n") for l in f if l.strip()]

existing_names = {json.loads(l)["name"] for l in existing_lines}
tagged = [(json.loads(l)["name"], l) for l in existing_lines]

added = 0
for name in missing:
    if name in existing_names:
        continue
    if ".Proved.Base." in name:
        topic = "Base"
        note = "K 线基底保序与对偶不变性内部辅助引理。"
    elif ".AmericanCRR." in name:
        topic = "Signal"
        note = "美式 CRR 二叉树性质内部辅助引理。"
    elif ".OptionGreeksModel." in name:
        topic = "Signal"
        note = "模型无关希腊值中值定理内部辅助引理。"
    else:
        topic = "Signal"
        note = "信号与下单位置保序与对偶不变性内部辅助引理。"
    entry = {
        "name": name,
        "topic": topic,
        "source": "#2634 猜想第三批",
        "search_bound": "",
        "note": note,
    }
    tagged.append((name, json.dumps(entry, ensure_ascii=False, separators=(",", ":"))))
    added += 1

tagged.sort(key=lambda x: x[0])

with open(LEDGER, "w") as f:
    for _, line in tagged:
        f.write(line + "\n")

print(f"Added {added} private helper entries; new total: {len(tagged)}")
