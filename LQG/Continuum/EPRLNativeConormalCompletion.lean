import LQG.Continuum.EPRLNativeConormalTangent

namespace LQG.Continuum.EPRLNativeConormalRigidity
noncomputable section
open LQG.Continuum.EPRLNativeWedgeDerivative
open scoped BigOperators

/-- Differentiated genuine off-diagonal wedge closure is sufficient.
The diagonal is introduced solely to complete the null relation;
it is fixed by the actual native conormal, not a new physical degree. -/
theorem actual_native_offdiag_tangent (f:Flag) (hf:f∈nativeFlags) (k:ℝ) (hk:k≠0)
    (dN:Fin 5→Vec) (dS:Fin 5→Fin 5→ℝ)
    (sym:∀ i j,dS i j=dS j i)
    (closed:∀ i,wedgeVanishing (covector f i) (fun l=>weighted f (dS i) l+k*(∑ j,dN j l))) :
    ∃ dk:ℝ,∃ dw:Fin 5→ℝ,dw 0=0 ∧
      (∀ i j,i≠j→dS i j=dk+k*(dw i+dw j)) ∧
      ∀ l,weighted f dw l+(∑ j,dN j l)=0 := by
  choose c hc using fun i=>wedge_proportional (actual_covector_ne_zero f hf i) (closed i)
  let T(i j:Fin 5):ℝ:=dS i j-(if j=i then c i else 0)
  have hs:∀ i j,T i j=T j i := by
    intro i j
    by_cases hij:i=j
    · subst j; rfl
    · simp [T,hij,Ne.symm hij,sym i j]
  have hlin:∀ i l,weighted f (T i) l+k*(∑ j,dN j l)=0 := by
    intro i l
    have h:=congrFun (weighted_row_shift f (dS i) i (c i)) l
    change weighted f (T i) l=weighted f (dS i) l-c i*covector f i l at h
    rw [h]
    have hi:=congrFun (hc i) l
    linarith
  obtain ⟨dk,dw,h0,hD,hN⟩:=actual_native_rank_one_tangent f hf k hk dN T hs hlin
  exact ⟨dk,dw,h0,(fun i j hn=>by simpa [T,Ne.symm hn] using hD i j),hN⟩

def correctedNormal (f:Flag) (dN:Fin 5→Vec) (dw:Fin 5→ℝ) (i:Fin 5):Vec :=
  fun l=>dN i l+dw i*covector f i l

theorem corrected_normal_sum (f:Flag) (dN:Fin 5→Vec) (dw:Fin 5→ℝ)
    (h:∀ l,weighted f dw l+(∑ j,dN j l)=0) :
    ∀ l,∑ i,correctedNormal f dN dw i l=0 := by
  intro l
  simp only [correctedNormal,Finset.sum_add_distrib]
  exact (add_comm _ _).trans (h l)

/-- Reconstructed tangent of each genuine vertex displacement, using
the exact native barycentric dual pair. Vertex zero is fixed solely
as the translation origin. -/
def reconstructedEdgeVelocity (f:Flag) (D:Fin 5→Vec) (j:Fin 5):Vec :=
  fun l=>-∑ i:Fin 4,pair (D i.succ) (edgeVector f j)*edgeVector f i.succ l

theorem reconstructed_edge_pair (f:Flag) (hf:f∈nativeFlags) (D:Fin 5→Vec)
    (hs:∀ l,∑ i,D i l=0) (i j:Fin 5) :
    pair (covector f i) (reconstructedEdgeVelocity f D j) =
      -pair (D i) (edgeVector f j) := by
  have H:pair (covector f i) (reconstructedEdgeVelocity f D j)=
      -(∑ t:Fin 4,pair (D t.succ) (edgeVector f j)*pair (covector f i) (edgeVector f t.succ)) := by
    simp only [pair,reconstructedEdgeVelocity,mul_neg,Finset.sum_neg_distrib,Finset.mul_sum,neg_inj]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [H]
  by_cases h0:i=0
  · subst i
    have hpair0 (t:Fin 4):pair (covector f 0) (edgeVector f t.succ)= -1 := by
      rw [actual_dual_pair f hf]
      simp [Ne.symm (Fin.succ_ne_zero t)]
    simp_rw [hpair0,mul_neg,mul_one,Finset.sum_neg_distrib,neg_neg]
    have hpair:∑ s:Fin 5,pair (D s) (edgeVector f j)=0 := by
      unfold pair
      rw [Finset.sum_comm]
      simp [←Finset.sum_mul,hs]
    rw [Fin.sum_univ_succ] at hpair
    linarith
  · obtain ⟨t,ht⟩:=Fin.exists_succ_eq.mpr h0
    subst i
    simp only [actual_dual_pair f hf,Fin.succ_inj,Fin.succ_ne_zero,if_false,sub_zero,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq]
    simp

theorem reconstructed_edge_origin (f:Flag) (D:Fin 5→Vec) :
    reconstructedEdgeVelocity f D 0=0 := by
  have hz:edgeVector f 0=0 := by
    funext l
    fin_cases l <;> simp [edgeVector,LQG.Continuum.EPRLNativeMetricDifferential.castPoint,psub]
  ext l
  simp [reconstructedEdgeVelocity,hz,pair]

/-- The full conormal tangent from the differentiated physical closure
is a genuine inverse-barycentric vertex tangent, after changing the
normal relation weights. All native flags are included. -/
theorem native_conormal_vertex_tangent (f:Flag) (hf:f∈nativeFlags) (k:ℝ) (hk:k≠0)
    (dN:Fin 5→Vec) (dS:Fin 5→Fin 5→ℝ)
    (sym:∀ i j,dS i j=dS j i)
    (closed:∀ i,wedgeVanishing (covector f i) (fun l=>weighted f (dS i) l+k*(∑ j,dN j l))) :
    ∃ dk:ℝ,∃ dw:Fin 5→ℝ,∃ dX:Fin 5→Vec,
      dw 0=0 ∧ dX 0=0 ∧
      (∀ i j,i≠j→dS i j=dk+k*(dw i+dw j)) ∧
      ∀ i j,pair (covector f i) (dX j)+pair (correctedNormal f dN dw i) (edgeVector f j)=0 := by
  obtain ⟨dk,dw,h0,hD,hN⟩:=actual_native_offdiag_tangent f hf k hk dN dS sym closed
  let D:=correctedNormal f dN dw
  let dX:=reconstructedEdgeVelocity f D
  have hs := corrected_normal_sum f dN dw hN
  refine ⟨dk,dw,dX,h0,reconstructed_edge_origin f D,hD,?_⟩
  intro i j
  rw [reconstructed_edge_pair f hf D hs]
  ring

#print axioms actual_native_offdiag_tangent
#print axioms reconstructed_edge_pair
#print axioms native_conormal_vertex_tangent
end
end LQG.Continuum.EPRLNativeConormalRigidity
