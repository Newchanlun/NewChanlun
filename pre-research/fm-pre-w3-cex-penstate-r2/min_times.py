def min_times(ds):
    vs,at=map(list,zip(*ds));n=len(ds);ps=[i for i in range(1,n-1) if (vs[i]>vs[i-1])!=(vs[i+1]>vs[i])]
    constraints=[]
    for i in ps:
        for j in ps:
            if j-i<3 or (vs[i]>vs[i-1])==(vs[j]>vs[j-1]):continue
            lo,hi=sorted([vs[i],vs[j]])
            if lo==hi or min(vs[i:j+1])<lo or max(vs[i:j+1])>hi:continue
            constraints.append((i,j,4) if at[i]+4<=at[j] else (j,i,-3))
    small=[0]*n
    for _ in range(n+1):
        for i,j,d in constraints:small[j]=max(small[j],small[i]+d)
    assert all(small[j]>=small[i]+d for i,j,d in constraints)
    return list(zip(vs,small))
