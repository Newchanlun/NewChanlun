"""穷举交替方向与合法几何切点；三折条件由局部列坐标计算。"""
from itertools import combinations, pairwise
from collections import Counter

def rows(raw):
    for length in range(1, len(raw)):
        for tail in combinations(raw[1:], length):
            yield (0, *tail)

def run():
    c = Counter()
    for n in range(11):
        def visit(raw, path, all_three):
            h = len(path)
            for parity in range(2):
                starts = [(j + parity) % 2 for j in raw[:-1]]
                end = [(j - 1 + parity) % 2 for j in raw[1:]]
                assert all(a != b for a, b in zip(end, starts[1:]))
                assert all(a != b for a, b in pairwise(starts)) == all(
                    (y-x) % 2 == 1 for x,y in pairwise(raw[:-1]))
                if all_three and h:
                    assert 3**h * (len(raw) - 1) <= n
                c['带方向路径'] += 1
            if h == 3:
                return
            for row in rows(raw):
                positions = [raw.index(j) for j in row]
                three = all(j-i >= 3 for i,j in pairwise(positions))
                visit(row,path+(row,),all_three and three)
            if h and all_three:
                c['三折路径'] += 1
        visit(tuple(range(n+1)), (), True)
    print(dict(c))

if __name__ == '__main__':
    run()
