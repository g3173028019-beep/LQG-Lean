import LQG.SpinFoam.MelonRelativeFrameAlgebra

/-! Joint all-positive-parabolic stratum of the actual four-node
relative-frame graph. Normalize one node to the identity. If every
other relative frame has trace +2 and every pairwise relative product
has trace +2, and at least one node is noncentral, the frames share
one common eigenline and a single upper triangular unipotent basis.
All edge nilpotent parameters are then differences of node
parameters. Mixed negative trace signs are not assumed to belong to
this stratum. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

theorem scale_nonzero_coeff (z : Vec K) (c : K) (h : smul c z≠(0,0)) : c≠0 := by
  intro H
  apply h
  rw [H]
  apply Prod.ext <;> simp only [smul] <;> grind

theorem smul_injective_nonzero (z w : Vec K) (c : K) (hc : c≠0)
    (H : smul c z=smul c w) : z=w := by
  have H0:=congrArg Prod.fst H
  have H1:=congrArg Prod.snd H
  simp only [smul] at H0 H1
  apply Prod.ext <;> grind

theorem common_line_from_regularized_pair (A B : Mat K) (z w : Vec K)
    (hzw : wedge z w≠0) (h0 : applyMat A z=z)
    (h1 : applyMat A w=vadd z w)
    (hA : tr A=2) (hB : tr B=2) (dA : det A=1) (dB : det B=1)
    (hn : A≠matId) (h : tr (matMul A (adjugate B))=2) :
    applyMat B z=z := by
  obtain ⟨v,hv,Av,Bv⟩:=positive_parabolic_pair_common_eigenline A B hA hB dA dB hn h
  have H0 : applyMat A z=smul 1 z := by
    rw [h0];apply Prod.ext <;> simp only [smul] <;> grind
  have H1 : applyMat A w=vadd z (smul 1 w) := by
    rw [h1];apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have W : wedge v (applyMat A v)=0 := by rw [Av];unfold wedge;grind
  obtain ⟨c,C⟩:=(exactly_one_parabolic_line A z w v 1 hzw H0 H1).mp W
  have hc : c≠0 := scale_nonzero_coeff z c (by simpa only [←C] using hv)
  have S : applyMat B (smul c z)=smul c z := by simpa only [←C] using Bv
  rw [transport_linear_scale] at S
  exact smul_injective_nonzero _ _ _ hc S

theorem unipotent_basis_for_trace_two (B : Mat K) (z w : Vec K)
    (hzw : wedge z w≠0) (hB : tr B=2) (H0 : applyMat B z=z) :
    ∃t:K,applyMat B w=vadd w (smul t z) := by
  let c:=firstCoordinate z w (applyMat B w)
  let d:=secondCoordinate z w (applyMat B w)
  have R1 : applyMat B w=combine z w c d := (basis_decompose z w _ hzw).symm
  have R0 : applyMat B z=combine z w 1 0 := by
    rw [H0];apply Prod.ext <;> simp only [combine,vadd,smul] <;> grind
  have trace := trace_in_basis B z w 1 0 c d hzw R0 R1
  have D : d=1 := by grind
  refine ⟨c,?_⟩
  rw [R1,D]
  apply Prod.ext <;> simp only [combine,vadd,smul] <;> grind

theorem inverse_unipotent_coordinates (B : Mat K) (z w : Vec K) (t : K)
    (hB : det B=1) (Hz : applyMat B z=z) (Hw : applyMat B w=vadd w (smul t z)) :
    applyMat (adjugate B) z=z ∧ applyMat (adjugate B) w=vadd w (smul (-t) z) := by
  have inv(z:Vec K) : applyMat (adjugate B) (applyMat B z)=z := by
    rw [←matrix_prod_action,adjugate_left_inverse B hB]
    apply Prod.ext <;> simp only [applyMat,matId,scalarMat] <;> grind
  have F:=inv z
  rw [Hz] at F
  have G:=inv w
  rw [Hw,transport_add,transport_linear_scale,F] at G
  refine ⟨F,?_⟩
  have G0:=congrArg Prod.fst G
  have G1:=congrArg Prod.snd G
  apply Prod.ext <;> simp only [vadd,smul] at G0 G1 ⊢ <;> grind

theorem unipotent_product_coordinates (A B : Mat K) (z w : Vec K) (s t : K)
    (hB : det B=1)
    (Az : applyMat A z=z) (Bz : applyMat B z=z)
    (Aw : applyMat A w=vadd w (smul s z)) (Bw : applyMat B w=vadd w (smul t z)) :
    applyMat (matMul A (adjugate B)) z=z ∧
      applyMat (matMul A (adjugate B)) w=vadd w (smul (s-t) z) := by
  obtain ⟨F,G⟩ := inverse_unipotent_coordinates B z w t hB Bz Bw
  constructor
  · rw [matrix_prod_action,F,Az]
  · rw [matrix_prod_action,G,transport_add,transport_linear_scale,Az,Aw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind

theorem complete_positive_parabolic_family {I : Type} (A : I→Mat K)
    (trA : ∀i,tr (A i)=2) (detA : ∀i,det (A i)=1)
    (trRel : ∀i j,tr (matMul (A i) (adjugate (A j)))=2)
    (i0 : I) (hn : A i0≠matId) :
    ∃z w:Vec K,wedge z w≠0 ∧
      (∀i,applyMat (A i) z=z) ∧
      (∀i,∃t:K,applyMat (A i) w=vadd w (smul t z)) := by
  have T : tr (A i0)=1+1 := by have H:=trA i0;grind
  have D : det (A i0)=1*1 := by have H:=detA i0;grind
  obtain ⟨z,w,hzw,H0,H1⟩:=parabolic_basis (A i0) 1 T D hn
  have Z : applyMat (A i0) z=z := by
    rw [H0];apply Prod.ext <;> simp only [smul] <;> grind
  have W : applyMat (A i0) w=vadd z w := by
    rw [H1];apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have C(i:I) : applyMat (A i) z=z :=
    common_line_from_regularized_pair (A i0) (A i) z w hzw Z W (trA i0) (trA i)
      (detA i0) (detA i) hn (trRel i0 i)
  exact ⟨z,w,hzw,C,fun i=>unipotent_basis_for_trace_two (A i) z w hzw (trA i) (C i)⟩

theorem joint_relative_parameter_difference {I : Type} (A : I→Mat K)
    (trA : ∀i,tr (A i)=2) (detA : ∀i,det (A i)=1)
    (trRel : ∀i j,tr (matMul (A i) (adjugate (A j)))=2)
    (i0 : I) (hn : A i0≠matId) :
    ∃z w:Vec K,∃t:I→K,wedge z w≠0 ∧
      (∀i,applyMat (A i) z=z) ∧
      (∀i,applyMat (A i) w=vadd w (smul (t i) z)) ∧
      (∀i j,applyMat (matMul (A i) (adjugate (A j))) z=z ∧
        applyMat (matMul (A i) (adjugate (A j))) w=vadd w (smul (t i-t j) z)) := by
  obtain ⟨z,w,hzw,Z,W⟩:=complete_positive_parabolic_family A trA detA trRel i0 hn
  let t := fun i:I=>Classical.choose (W i)
  have H(i:I) : applyMat (A i) w=vadd w (smul (t i) z) := Classical.choose_spec (W i)
  exact ⟨z,w,t,hzw,Z,H,fun i j=>unipotent_product_coordinates (A i) (A j) z w (t i) (t j)
    (detA j) (Z i) (Z j) (H i) (H j)⟩

#print axioms common_line_from_regularized_pair
#print axioms complete_positive_parabolic_family
#print axioms joint_relative_parameter_difference
end LQG.SpinFoam.ClosedTransport
