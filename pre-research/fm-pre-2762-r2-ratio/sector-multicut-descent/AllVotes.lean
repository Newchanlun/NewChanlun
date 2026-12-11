import Admission
namespace Multi.Permit
open Logged QCert Fast
set_option maxRecDepth 180000
set_option maxHeartbeats 0
def chunkOK (l : Prog.Log (Query Tick)) := sources.all fun z => icheck z l
theorem v0 : chunkOK b0 = true := by decide +kernel
theorem v1 : chunkOK b1 = true := by decide +kernel
theorem v2 : chunkOK b2 = true := by decide +kernel
theorem v3 : chunkOK b3 = true := by decide +kernel
theorem v4 : chunkOK b4 = true := by decide +kernel
theorem v5 : chunkOK b5 = true := by decide +kernel
theorem v6 : chunkOK b6 = true := by decide +kernel
theorem v7 : chunkOK b7 = true := by decide +kernel
theorem v8 : chunkOK b8 = true := by decide +kernel
theorem v9 : chunkOK b9 = true := by decide +kernel
theorem v10 : chunkOK b10 = true := by decide +kernel
theorem v11 : chunkOK b11 = true := by decide +kernel
theorem v12 : chunkOK b12 = true := by decide +kernel
theorem v13 : chunkOK b13 = true := by decide +kernel
theorem v14 : chunkOK b14 = true := by decide +kernel
theorem v15 : chunkOK b15 = true := by decide +kernel
theorem v16 : chunkOK b16 = true := by decide +kernel
theorem v17 : chunkOK b17 = true := by decide +kernel
theorem v18 : chunkOK b18 = true := by decide +kernel
theorem v19 : chunkOK b19 = true := by decide +kernel
theorem v20 : chunkOK b20 = true := by decide +kernel
theorem v21 : chunkOK b21 = true := by decide +kernel
theorem v22 : chunkOK b22 = true := by decide +kernel
theorem v23 : chunkOK b23 = true := by decide +kernel
theorem v24 : chunkOK b24 = true := by decide +kernel
theorem v25 : chunkOK b25 = true := by decide +kernel
theorem v26 : chunkOK b26 = true := by decide +kernel
theorem v27 : chunkOK b27 = true := by decide +kernel
theorem v28 : chunkOK b28 = true := by decide +kernel
theorem v29 : chunkOK b29 = true := by decide +kernel
theorem v30 : chunkOK b30 = true := by decide +kernel
theorem v31 : chunkOK b31 = true := by decide +kernel
theorem v32 : chunkOK b32 = true := by decide +kernel
theorem v33 : chunkOK b33 = true := by decide +kernel
theorem v34 : chunkOK b34 = true := by decide +kernel
theorem v35 : chunkOK b35 = true := by decide +kernel
theorem v36 : chunkOK b36 = true := by decide +kernel
theorem v37 : chunkOK b37 = true := by decide +kernel
theorem v38 : chunkOK b38 = true := by decide +kernel
theorem v39 : chunkOK b39 = true := by decide +kernel
theorem v40 : chunkOK b40 = true := by decide +kernel
theorem v41 : chunkOK b41 = true := by decide +kernel
theorem v42 : chunkOK b42 = true := by decide +kernel
theorem v43 : chunkOK b43 = true := by decide +kernel
theorem env : sources.all (fun z => ipos z && ibg z) = true := by decide +kernel
theorem allOK {z : Tick → ℤ} (hz : z ∈ sources) : ipos z = true ∧ ibg z = true ∧ icheck z log = true := by
  obtain ⟨p,g⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp env z hz)
  refine ⟨p,g,?_⟩
  have hc : chunks.all chunkOK = true := by
    simp only [chunks,List.all_cons,List.all_nil,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,v36,v37,v38,v39,v40,v41,v42,v43,Bool.and_self]
  unfold icheck Prog.holds log
  apply List.all_eq_true.mpr
  rintro x hx
  obtain ⟨l,hc₁,hc₂⟩ := List.mem_flatten.mp hx
  have ok := List.all_eq_true.mp hc l hc₁
  exact List.all_eq_true.mp (List.all_eq_true.mp ok _ hz) _ hc₂
end Multi.Permit
