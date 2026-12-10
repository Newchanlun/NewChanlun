"""将树的输入与每个分叉展开。CSV 中 *approx 只是展示值，Lean 用符号实数。"""
from csv import writer
from decimal import Decimal as D, localcontext
from pathlib import Path

def export(out: Path) -> None:
    with localcontext() as ctx:
        ctx.prec = 75
        e = D(1)/200
        def phi(x):
            # x 在 505..806；使用 log(1+exp(-x)) 避免 exp(+x) 过大。
            return x/2 + (x+(1+(-x).exp()).ln())/100
        def bary(s, c):
            return (1-(s-c)/900, (s-6000*c/5100)/900, c/5100)
        path = []
        for t in range(82):
            tau = D(81-t)
            s = D(1000+220*(t%2)+6*t)
            q = s-900+5*tau
            c = 806-phi(D(806))+phi(q)
            path.append((s,tau,q,c,bary(s,c)))
        with (out/'path.csv').open('w',newline='') as f:
            w=writer(f)
            w.writerow(('t','S','tau','sigma','q','C_exact','C_approx','P_live','next_live','next_exit_0_approx','next_exit_900_approx','next_exit_6000_approx'))
            for t,(s,tau,q,c,b) in enumerate(path):
                tail=['','','','']
                if t<81:
                    ns,_,_,nc,nb=path[t+1]
                    ps=[a-e*x for a,x in zip(b,nb)]
                    assert min(ps)>0 and abs(e+sum(ps)-1)<D('1e-70')
                    assert abs(e*ns+900*ps[1]+6000*ps[2]-s)<D('1e-60')
                    assert abs(e*nc+5100*ps[2]-c)<D('1e-60')
                    tail=['1/200']+[format(x,'.14f') for x in ps]
                w.writerow((t,s,tau,1,q,f'806-phi(806)+phi({q})',format(c,'.14f'),f'200^(-{t})',*tail))
        with (out/'leaves.csv').open('w',newline='') as f:
            w=writer(f); w.writerow(('leaf','terminal_stock','terminal_call','mass_exact','mass_approx'))
            w.writerow(('never_exit',1706,806,'200^(-81)',format(e**81,'.12E')))
            for t,(*_,b) in enumerate(path[:-1]):
                nb=path[t+1][-1]
                for z,(s,c) in enumerate(((0,0),(900,0),(6000,5100))):
                    p=e**t*(b[z]-e*nb[z])
                    w.writerow((f'exit_after_{t}_to_{s}',s,c,f'200^(-{t})*(b({t},{z})-b({t+1},{z})/200)',format(p,'.12E')))
if __name__=='__main__':
    export(Path(__file__).resolve().parent)
