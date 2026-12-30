import LQG.Geometry.HighValenceCasimir

namespace LQG.Geometry.HighValenceMeasuredSpin
noncomputable section
open Matrix Finset Complex
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite
open LQG.Geometry.HighValenceChannelFrame (mult)
open LQG.Geometry.HighValenceChannelCount (Top AllLabel)
open LQG.Geometry.HighValenceSchurChannels
open LQG.Geometry.HighValencePhysicalDecomposition (coupling coupling_right)
open LQG.Geometry.HighValenceCasimir
open LQG.Geometry.HighValenceFusionPaths (paths labels)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def individual (n:ι→ℕ) (c:ℕ) (k:mult n c) : Mat (SpinBasis n) := channel n c k*(channel n c k)ᴴ

def spinProjector (n:ι→ℕ) (c:ℕ) : Mat (SpinBasis n) := ∑ k:mult n c,individual n c k

theorem individual_trace (n:ι→ℕ) (c:ℕ) (k:mult n c) : (individual n c k).trace=(c+1:ℂ) := by
  unfold individual
  rw [Matrix.trace_mul_comm,same_gram n c k k,if_pos rfl,one_smul,Matrix.trace_one,Fintype.card_fin]
  push_cast;rfl

theorem spin_trace (n:ι→ℕ) (c:ℕ) : (spinProjector n c).trace=(((paths (labels n)).count c:ℕ):ℂ)*(c+1:ℂ) := by
  unfold spinProjector
  rw [Matrix.trace_sum]
  simp [individual_trace,mult,nsmul_eq_mul] <;> ring

theorem individual_idem (n:ι→ℕ) (c:ℕ) (k:mult n c) : individual n c k*individual n c k=individual n c k := by
  unfold individual
  rw [Matrix.mul_assoc (channel n c k) _ _,←Matrix.mul_assoc ((channel n c k)ᴴ) _ _,same_gram n c k k,if_pos rfl,one_smul,Matrix.one_mul]

theorem individual_orth_same (n:ι→ℕ) (c:ℕ) (k l:mult n c) (hne:k≠l) : individual n c k*individual n c l=0 := by
  unfold individual
  rw [Matrix.mul_assoc (channel n c k) _ _,←Matrix.mul_assoc ((channel n c k)ᴴ) _ _,same_gram n c k l,if_neg hne,zero_smul,Matrix.zero_mul,Matrix.mul_zero]

theorem individual_orth (n:ι→ℕ) {c d:ℕ} (hne:c≠d) (k:mult n c) (l:mult n d) : individual n c k*individual n d l=0 := by
  unfold individual
  rw [Matrix.mul_assoc (channel n c k) _ _,←Matrix.mul_assoc ((channel n c k)ᴴ) _ _,different_gram n hne,Matrix.zero_mul,Matrix.mul_zero]

theorem spin_positive (n:ι→ℕ) (c:ℕ) : 0 ≤ spinProjector n c := sum_nonneg (fun k _=>(Matrix.posSemidef_self_mul_conjTranspose (channel n c k)).nonneg)

theorem spin_idem (n:ι→ℕ) (c:ℕ) : spinProjector n c*spinProjector n c=spinProjector n c := by
  unfold spinProjector
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · exact individual_idem n c k
  · intro l _ hne;exact individual_orth_same n c k l hne.symm
  · simp

theorem spin_orth (n:ι→ℕ) {c d:ℕ} (hne:c≠d) : spinProjector n c*spinProjector n d=0 := by
  unfold spinProjector
  rw [sum_mul_sum]
  simp only [individual_orth n hne,Finset.sum_const_zero]

theorem spin_sum (n:ι→ℕ) : (∑c:Top n,spinProjector n (c:ℕ))=1 := by
  ext p q
  simp only [spinProjector,individual,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have h:=congrArg (fun A=>A p q) (coupling_right n)
  let F (c:Top n) (r:mult n c × Fin ((c:ℕ)+1)) : ℂ := channel n c r.1 p r.2 * star (channel n c r.1 q r.2)
  change (∑l:AllLabel n,F l.1 l.2)=_ at h
  rw [Fintype.sum_sigma' (f:=F)] at h
  simp_rw [Fintype.sum_prod_type] at h
  exact h

theorem spin_casimir (n:ι→ℕ) (c:ℕ) : totalCas n*spinProjector n c=casValue c •spinProjector n c := by
  unfold spinProjector individual
  rw [mul_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro k _
  rw [←Matrix.mul_assoc,channel_casimir,Matrix.smul_mul]

def casReal (c:ℕ) : ℝ := (c/2:ℝ)*(c/2+1)

theorem casReal_cast (c:ℕ) : (casReal c:ℂ)=casValue c := by unfold casReal casValue;push_cast;rfl

theorem casReal_injective : Function.Injective casReal := by
  intro c d h
  unfold casReal at h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hcd|hdc
  · have h1 : (c:ℝ)<d := by exact_mod_cast hcd
    have h2 := mul_pos (sub_pos.mpr h1) (show 0<(c:ℝ)+d+2 by positivity)
    nlinarith only [h,h2]
  · have h1 : (d:ℝ)<c := by exact_mod_cast hdc
    have h2 := mul_pos (sub_pos.mpr h1) (show 0<(c:ℝ)+d+2 by positivity)
    nlinarith only [h,h2]

theorem totalCas_herm (n:ι→ℕ) : (totalCas n).IsHermitian := by
  unfold totalCas LQG.Geometry.GeneralGraspCasimir.cas LQG.Geometry.GeneralGraspCasimir.dot Matrix.IsHermitian
  have h (a:LQG.Geometry.PauliGrasp.Axis) : (LQG.Geometry.VertexGaugeFlow.total n a)ᴴ=LQG.Geometry.VertexGaugeFlow.total n a := by simp [LQG.Geometry.VertexGaugeFlow.total,conjTranspose_sum,legs_herm]
  simp only [conjTranspose_add,conjTranspose_mul,h]

theorem total_cfc_resolution (n:ι→ℕ) (f:ℝ→ℝ) : cfc f (totalCas n)=∑c:Top n,(f (casReal c):ℂ) •spinProjector n c := by
  let A:=totalCas n
  let hA:=totalCas_herm n
  rw [hA.cfc_eq]
  have he (c:Top n) (v:SpinBasis n→ℂ) : A*ᵥ(spinProjector n c*ᵥv)=(casReal c:ℂ) •(spinProjector n c*ᵥv) := by
    rw [mulVec_mulVec];change (totalCas n*spinProjector n c)*ᵥv=_;rw [spin_casimir,smul_mulVec,casReal_cast]
  have h (c:Top n) : hA.cfc f*spinProjector n c=(f (casReal c):ℂ) •spinProjector n c := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [←mulVec_mulVec,smul_mulVec]
    exact LQG.Geometry.ALVolumeSpectral.function_on_eigen A hA f _ _ (he c v)
  calc
    _=hA.cfc f*∑c:Top n,spinProjector n c := by rw [spin_sum,mul_one]
    _=∑c:Top n,hA.cfc f*spinProjector n c := by rw [mul_sum]
    _=_ := by simp only [h]

theorem spin_is_cfc (n:ι→ℕ) (c:Top n) : spinProjector n c=cfc (fun x:ℝ=>if x=casReal c then 1 else 0) (totalCas n) := by
  rw [total_cfc_resolution]
  symm
  have h (d:Top n) : casReal d=casReal c ↔ d=c := ⟨fun hh=>Fin.ext (casReal_injective hh),fun hh=>congrArg (fun z:Top n=>casReal z) hh⟩
  simp_rw [h]
  rw [sum_eq_single c]
  · simp
  · intro d _ hd;simp [hd]
  · simp

#print axioms spin_trace
#print axioms spin_sum
#print axioms total_cfc_resolution
#print axioms spin_is_cfc
end
end LQG.Geometry.HighValenceMeasuredSpin
