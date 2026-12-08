import json
import re
import subprocess
from pathlib import Path

root = Path('/var/tmp/fm-pre-w4-closeout-proof')
repo = 'https://github.com/Newchanlun/NewChanlun'
head = '285b25acc9be0e057989f286ebf264c93dfa3ba5'
here = Path(__file__).resolve().parent
aliases = dict(
    CB='Chan.Proofs.CenterBasics', CW='ChanTest.CenterBasicsWitnesses',
    CD='Chan.Defs', CS='Chan.Proofs.CleanSplit', IL='Chan.Proofs.InterfaceLaws',
    KB='Chan.Proofs.KlineBasics', KW='ChanTest.KlineBasicsWitnesses',
    KD='Chan.Proofs.PenInvariantsDual', HP='Chan.Defs.Path',
    PK='Chan.Proofs.ProxyKernel', PE='Chan.Proxy', PW='ChanTest.ProxyKernelWitnesses',
    PM='ChanTest.ProxyKernelWitnesses', DC='Chan.Proofs.DivergenceCloseout',
    DR='ChanTest.Closeout2322Regressions',
    SI='Chan.Proofs.StructImpulseBasics', SW='ChanTest.StructImpulseWitnesses',
)

def read(name):
    return json.loads(cmd('orb','cat',str(root / name)))

def cmd(*args):
    return subprocess.check_output(args, text=True)

def code(s):
    return chr(96) + s + chr(96)

issues = {n: read(f'{n}.json') for n in range(2622,2626)}
pr_bodies = {2635: read('2635-body.json'), 2643: read('2643.json')}
reviews = {
    2635: [{**c, 'url': c['html_url']} for page in read('2635-comments.json') for c in page],
    2643: read('2643.json')['comments'],
}
index = json.loads(cmd('orb','python3',str(here/'inventory.py'),'index'))
counts = (here/'counts.log').read_text().splitlines()
assert counts.pop(0) == head

original_readouts={
    2622: (73,67,6,7502492093), 2623: (27,27,0,7502530981),
    2624: (62,54,8,7502532111), 2625: (60,52,8,None),
}
supplement_readouts = {
    2622: [('中枢两条',2,2,0,0)],
    2623: [('四种基础读数',4,4,0,4),('落定读数',4,4,0,4)],
    2624: [('柱组、核与匀速暂态',5,0,5,2)],
}

def issue_comment(n, i):
    return next(c for c in issues[n]['comments'] if c['url'].endswith(f'-{i}'))

def review_id(i):
    return next(c for cs in reviews.values() for c in cs if c['url'].endswith(f'-{i}'))

def binding(c):
    lines = c['body'].splitlines()
    match = [line for line in lines if re.match(r'^(head_sha|base_sha|base_branch|patch-id)[ =]+(main|[0-9a-f]{40})$',line)]
    assert len(match) == 4, match
    return '\n'.join(match)

def pr_section(n, nrs, merge, squash, rebound):
    body = pr_bodies[n]
    assert body[merge] == squash
    cs = [review_id(i) for i in nrs]
    rb = review_id(rebound)
    binds = binding(cs[-1])
    new_bind = []
    for line in rb['body'].splitlines():
        if re.match(r'^\| [\x60](verified_head|verified_base|base_branch|patch_id)[\x60]',line):
            new_bind.append(line)
    assert len(new_bind) == 4
    fence = chr(96) * 3
    quotes = '\n'.join(f'* {c["url"]}\n  > {c["body"].splitlines()[0]}' for c in cs)
    return f'''#### [PR #{n}]({repo}/pull/{n})

Squash 提交：{code(squash)}。独审各轮原评及结论首段：

{quotes}

最终独审绑定，照录末轮原评：

{fence}text
{binds}
{fence}

机械重绑定原评：{rb['url']}。照录头、基线和补丁标识：

| 项 | 值 |
|---|---|
{chr(10).join(new_bind)}
'''

pr1 = pr_section(2635,[7505009624,7505800463,7505982674,7506877486,7506975931],
    'merge_commit_sha','f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d',7507508432)
pr_bodies[2643]['merge_commit_sha'] = pr_bodies[2643]['mergeCommit']['oid']
pr2 = pr_section(2643,[7508701453,7509883246],
    'merge_commit_sha',head,7510632725)

for n in issues:
    draft = cmd('orb','cat',str(root/f'{n}.txt'))
    draft = re.sub(r'@I(\d+)',lambda m:issue_comment(n,m[1])['url'],draft)
    draft = re.sub(r'@P(\d+)',lambda m:review_id(m[1])['url'],draft)
    names = []
    def resolve(m):
        symbol = aliases[m[1]] + '.' + m[2]
        loc = index.get(symbol)
        assert loc is not None and len(loc)==1, (symbol,loc)
        if symbol not in names:
            names.append(symbol)
        return code(symbol)
    draft = re.sub(r'@([A-Z]{2})\.([a-zA-Z0-9_.?\x27]+)',resolve,draft)
    assert '@' not in draft
    main, rest = draft.split('\n### 待主控定\n')
    pending, sources = rest.split('\n### 数字与读数来源补记\n')
    witness_files = [line.split() for line in counts if line.startswith(f'{n} ') and '/ChanTest/' in line]
    witness_total = sum(int(row[2]) for row in witness_files)
    witness_count = '本票新增公开判例共 ' + str(witness_total) + ' 条（' + '；'.join(
        f'{code(path)}：{count} 条' for _,path,count in witness_files) + '）。'
    main = main.replace('### 判例与反例\n',f'### 判例与反例\n\n{witness_count}\n',1)
    t, r1, r2, issue_id = original_readouts[n]
    assert r1+r2 == t
    proof = f'''### 证明阶梯读数

第一批按冻结陈述计条，同一级重试不重复计。第一级 Mac 请求模型 {code('gemini-4-neon')}，{code('thought_level')} 为 {code('high')}，提供方回报实际运行 {code('gemini-4-neon-high')}。尝试 {t} 条，证出 {t} 条，其中第一轮 {r1} 条，第二轮才证出 {r2} 条。第二级与第三级各尝试 0 条、通过 0 条；没有不可证报告。来源：[PR #2635 正文]({repo}/pull/2635)「证明的作者与阶梯读数」'''
    if issue_id:
        proof += f'与[本票的阶梯读数评论]({issue_comment(n,issue_id)["url"]})'
    proof += '。'
    if n == 2625:
        proof += f'本票的 {witness_total} 条判例证明随冻结件入库，不计入阶梯。'
    if n in supplement_readouts:
        proof += f'\n\n补充陈述，另计：[PR #2643 正文]({repo}/pull/2643)「来源」记本批全部在第一级证出，第二轮才证出的都是 MACD 文件的 5 条。'
        for label,t,a,b,w in supplement_readouts[n]:
            assert a+b==t
            proof += f'\n\n* {label}：第一级尝试 {t} 条、证出 {t} 条，其中第一轮 {a} 条、第二轮才证出 {b} 条。'
            if w:
                proof += f'本组 {w} 条判例随冻结件入库，不计入阶梯。'
        proof += '\n\n由第一级读数，补充陈述第二级、第三级各尝试 0 条、通过 0 条；正文记录没有不可证报告。'
    paths = [line.split()[1:] for line in counts if line.startswith(f'{n} ')]
    table = ''.join(f'| {code(path)} | {k} |\n' for path,k in paths)
    mapped = ''.join(f'| {code(sym)} | {code(index[sym][0][0])}:{index[sym][0][1]} |\n' for sym in names)
    final = f'''{main.strip()}

### 入库与核验记录

{pr1.strip()}

{pr2.strip() if n in supplement_readouts else f'[PR #2643]({repo}/pull/2643) 的补充陈述不含本票文件，本票不计该 PR 的入库或证明读数。其 squash 提交 {code(head)} 是本稿源码复核基线。'}

{proof}

### 数字一览

源码基线：{code(head)}。逐文件按行首 {code('^theorem[[:space:]]')} 计，只有公开定理或判例，不计私有引理、辅助定义及引用的旧定理。

| 入库路径 | 公开 theorem 数 |
|---|---:|
{table}
### 待主控定

{pending.strip()}

### 自查表

以下是本稿逐个读源码确认的声明。行号从 1 起，指声明首行。

| 全限定名 | 文件与行号 |
|---|---|
{mapped}
数字出处：

* 票号、题目编号及待证清单顺序见[本票票面]({repo}/issues/{n})；两张 PR 的 squash 提交取 PR 记录；独审轮次、结论、绑定及重绑定取上列原评。
* 各公开定理与判例文件的数字，以及本稿判例总数，取本工位 {code('orb python3 "$PWD/inventory.py" counts')} 输出 {code('counts.log')}；总数为对应判例文件的计数和。自查表行号由同脚本 {code('index')} 模式读取指定检出的源码生成。
* 各轮证出数与升档读数出处见「证明阶梯读数」所链评论与 PR 正文。未升档的尝试及通过数均按 0 记。
{sources.strip()}
'''
    assert all(c not in final for c in ('—', '–', '🤖'))
    (here/f'closeout-{n}.md').write_text(final)
    print(f'{n}: {len(names)} 个全限定名，{witness_total} 条公开判例，{len(paths)} 个入库文件')
