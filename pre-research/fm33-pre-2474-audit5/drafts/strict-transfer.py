from pathlib import Path
s=Path("NEW4/ChanExplore/SegMin.lean").read_text()
a=Path("NEW4/ChanExplore/D3RawValid.lean").read_text()
p=a[a.index("theorem edit1_len "):a.index("theorem edit1_append ")]
p=p.replace("edit1","edit1Strict")
for k in ["good","bound","even","start"]:
    p=p.replace("sweep1_"+k,"strictSpec."+k)
print(p)
print("abbrev walkAuditStrict := @walkTieL P _ reduceB1Strict")
t=s[s.index("private theorem reduceB1_len_step"):s.index("private theorem openRow_spec")]+s[s.index("private theorem walkSegMin_wellformed_chain"):s.index("/-! ## 五、单态不变式")]
for old,new in [("edit1","edit1Strict"),("reduceB1","reduceB1Strict"),("walkSegMin","walkAuditStrict"),("traceSegMin","auditStrictTrace"),("segMin_deterministic","auditStrict_deterministic"),("segMin_wellformed","auditStrict_wellformed")]:
    t=t.replace(old,new)
print(t)
print("#print axioms auditStrict_deterministic\n#print axioms auditStrict_wellformed")
