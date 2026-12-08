from pathlib import Path
import re,subprocess
def git(*a): return subprocess.check_output(["git",*a])
def txt(*a): return git(*a).decode().strip()
def raw(a,b): return git("diff","--raw","-z","--no-renames","--no-abbrev",a,b)
def pid(a,b): return subprocess.run(["git","patch-id","--stable"],input=git("diff",a,b),stdout=subprocess.PIPE,check=True).stdout.decode().split()[0]
a0="37cb70ab3d02c490e6c244e5d694de530c5bad6b"; h0="9dcefb30090d8a74deb5080ed10b0608dbe068fe"
a="d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d"; p="25f7bebb53895d491a4618eede89bb391db47676"
f="25cb738581a74b2e8cc7c443454f3480bb09ec59"; b="6ee0c9cdf6ba31283d94883f2830aa833cde8109"; h="9b1e4a171d8c430438e5b320117855f481cb56a3"
def obj(rev,path):return txt("rev-parse",rev+":"+path)
for label,base,hd in [("初始",a0,h0),("第一轮",a,p),("返修",a,f),("第二轮",b,h)]:
 print(label,base,hd,pid(base,hd),"formal_math",obj(hd,"formal_math"))
for v in [(a0,h0,a,p),(a,f,b,h)]:
 x,y=raw(*v[:2]),raw(*v[2:]);print("完整 raw（字节数、相同）",len(x),len(y),x==y)
assert raw(a,f)==raw(b,h)
print("追平前后父提交",txt("show","-s","--format=%H %P",p,f,h))
print("两次基线的路径与状态",txt("diff","--name-status",a0,a),txt("diff","--name-status",a,b),sep="\n")
print("本轮差分",txt("diff","--name-status",b,h),txt("diff","--numstat",b,h),sep="\n")
print("返修差分",txt("diff","--numstat",p,f),sep="\n")
d="d395dc1a1beaafa2acd56bb5c6edc16a023a3963"
mapping={"CenterBasics":("Fm20","130bb38e6ed8d9d2e506a44f45c12b4ce156a8f5"),"KlineBasics":("Fm30","6f8fc4e49a3e7c6f7fbe2ec6d66be443786643f8"),"ProxyKernel":("Fm40a","745259cd300ec6a11c1107604278fb275f2c00fb"),"StructImpulseBasics":("Fm40b","013da325dde307d95922650ec65ca5b0b4db043c")}
for path in txt("diff","--name-only",b,h).splitlines():
 name=Path(path).stem; witness=name.endswith("Witnesses"); key=name.removesuffix("Witnesses")
 if key=="StructImpulse":key="StructImpulseBasics"
 pack,src=mapping[key]; frozen="pack/w4-stmts/"+pack+("Witnesses" if witness else "Frozen")+".lean"
 data=git("show",h+":"+path).decode().splitlines()
 old=git("show",p+":"+path).decode().splitlines()
 fd=git("show",d+":"+frozen).decode().splitlines()
 changed=[i+1 for i,(s,t) in enumerate(zip(old,data)) if s!=t]
 cols=[len(data)]+[sum(bool(re.match(rx,line)) for line in data) for rx in [r"^theorem ",r"^(?:noncomputable )?def ",r"^abbrev ",r"^private theorem ",r"^private def "]]
 print(name,cols,"原工位头与现头 / 第一轮原样",obj(src,path)==obj(h,path),obj(src,path)==obj(p,path),"变动行",changed,"冻结对应件",frozen)
 if name=="StructImpulseWitnesses":print("冻结与第一轮",fd==old,"冻结与新头",fd==data,"同长",len(fd)==len(data),"差异行",[i+1 for i,(s,t) in enumerate(zip(fd,data)) if s!=t])

