import LQG.Kinematics.RepairALFourRayNorm

/-! Actual raw QSD rectangular second cubic commutator on the complete
original four-ray magnetic blocks. The two insertion bounds express
the actual fixed temporary holonomy and its fixed-rank magnetic
insertions. Repeated cubic difference is derived from the explicit
twenty-four original cubic words and true ray commutators. -/
noncomputable section
namespace LQG.Kinematics.ALFourRay
open Matrix Finset ContinuousLinearMap
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume LQG.Geometry.ALFinite
open LQG.Geometry.PauliGrasp LQG.Geometry.FluxTetrahedron
open LQG.Canonical.HLLActualFluxNorm
open scoped Matrix
set_option maxHeartbeats 120000

section Rectangular
variable {H K:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def δ (A:K→L[ℂ]K) (B:H→L[ℂ]H) : (H→L[ℂ]K)→L[ℂ](H→L[ℂ]K) :=
  compL ℂ H K K A-(compL ℂ H H K).flip B

theorem δ_apply (A:K→L[ℂ]K) (B:H→L[ℂ]H) (X:H→L[ℂ]K) :
    δ A B X=A.comp X-X.comp B := rfl

theorem δ_triple (A B C:K→L[ℂ]K) (a b c:H→L[ℂ]H) (X:H→L[ℂ]K) :
    δ (A*B*C) (a*b*c) X=
      A.comp (B.comp (δ C c X)) +
      A.comp ((δ B b X).comp c) +
      (δ A a X).comp (b*c) := by
  ext x
  change A (B (C (X x))) - X (a (b (c x))) =
    A (B (C (X x) - X (c x))) + A (B (X (c x)) - X (b (c x))) +
      (A (X (b (c x))) - X (a (b (c x))))
  simp only [map_sub]
  abel

theorem norm_comp3 (A:K→L[ℂ]K) (X:H→L[ℂ]K) (B:H→L[ℂ]H)
    (a x b:ℝ) (ha:0≤a) (hx:0≤x) (hb:0≤b)
    (hA:‖A‖≤a) (hX:‖X‖≤x) (hB:‖B‖≤b) :
    ‖(A.comp X).comp B‖≤a*x*b := by
  calc
    _≤‖A.comp X‖*‖B‖ := opNorm_comp_le _ _
    _≤_ := mul_le_mul ((opNorm_comp_le _ _).trans
      (mul_le_mul hA hX (norm_nonneg _) ha)) hB (norm_nonneg _) (mul_nonneg ha hx)

theorem δ_triple_norm (A B C:K→L[ℂ]K) (a b c:H→L[ℂ]H) (X:H→L[ℂ]K)
    (J W:ℝ) (hJ:0≤J) (hW:0≤W)
    (hA:‖A‖≤J) (hB:‖B‖≤J) (hC:‖C‖≤J)
    (ha:‖a‖≤J) (hb:‖b‖≤J) (hc:‖c‖≤J)
    (hdA:‖δ A a X‖≤W) (hdB:‖δ B b X‖≤W) (hdC:‖δ C c X‖≤W) :
    ‖δ (A*B*C) (a*b*c) X‖≤3*J^2*W := by
  rw [δ_triple]
  have h1 : ‖A.comp (B.comp (δ C c X))‖≤J*J*W := by
    calc
      _≤‖A‖*‖B.comp (δ C c X)‖ := opNorm_comp_le _ _
      _≤J*(J*W) := mul_le_mul hA ((opNorm_comp_le _ _).trans
        (mul_le_mul hB hdC (norm_nonneg _) hJ)) (norm_nonneg _) hJ
      _=_ := by ring
  have h2 : ‖A.comp ((δ B b X).comp c)‖≤J*J*W := by
    rw [← ContinuousLinearMap.comp_assoc]
    exact (norm_comp3 A (δ B b X) c J W J hJ hW hJ hA hdB hc).trans_eq (by ring)
  have h3 : ‖(δ A a X).comp (b*c)‖≤J*J*W := by
    calc
      _≤‖δ A a X‖*‖b*c‖ := opNorm_comp_le _ _
      _≤W*(J*J) := mul_le_mul hdA ((norm_mul_le _ _).trans
        (mul_le_mul hb hc (norm_nonneg _) hJ)) (norm_nonneg _) hW
      _=_ := by ring
  calc
    _≤‖A.comp (B.comp (δ C c X))+A.comp ((δ B b X).comp c)‖+
      ‖(δ A a X).comp (b*c)‖ := norm_add_le _ _
    _≤3*J^2*W := by
      have h := norm_add_le (A.comp (B.comp (δ C c X))) (A.comp ((δ B b X).comp c))
      exact (add_le_add (h.trans (add_le_add h1 h2)) h3).trans_eq (by ring)

theorem δ_left (Q:K→L[ℂ]K) (q:H→L[ℂ]H) (L:K→L[ℂ]K) (Y:H→L[ℂ]K) :
    δ Q q (L.comp Y)= (Q*L-L*Q).comp Y+L.comp (δ Q q Y) := by
  ext x
  change Q (L (Y x)) - L (Y (q x)) = Q (L (Y x)) - L (Q (Y x)) + L (Q (Y x) - Y (q x))
  rw [map_sub]
  abel

theorem δ_right (Q:K→L[ℂ]K) (q:H→L[ℂ]H) (R:H→L[ℂ]H) (Y:H→L[ℂ]K) :
    δ Q q (Y.comp R)= (δ Q q Y).comp R+Y.comp (q*R-R*q) := by
  ext x
  change Q (Y (R x)) - Y (R (q x)) = Q (Y (R x)) - Y (q (R x)) + Y (q (R x) - R (q x))
  rw [map_sub]
  abel

theorem norm_δ_left (Q:K→L[ℂ]K) (q:H→L[ℂ]H) (L:K→L[ℂ]K) (Y:H→L[ℂ]K)
    (J U W V:ℝ) (hJ:0≤J) (hU:0≤U)
    (hL:‖L‖≤J) (hcomm:‖Q*L-L*Q‖≤U) (hY:‖Y‖≤W) (hδ:‖δ Q q Y‖≤V) :
    ‖δ Q q (L.comp Y)‖≤U*W+J*V := by
  rw [δ_left]
  exact (norm_add_le _ _).trans (add_le_add
    ((opNorm_comp_le _ _).trans (mul_le_mul hcomm hY (norm_nonneg _) hU))
    ((opNorm_comp_le _ _).trans (mul_le_mul hL hδ (norm_nonneg _) hJ)))

theorem norm_δ_right (Q:K→L[ℂ]K) (q:H→L[ℂ]H) (R:H→L[ℂ]H) (Y:H→L[ℂ]K)
    (J U W V:ℝ) (hJ:0≤J) (hU:0≤U) (hW:0≤W) (hV:0≤V)
    (hR:‖R‖≤J) (hcomm:‖q*R-R*q‖≤U) (hY:‖Y‖≤W) (hδ:‖δ Q q Y‖≤V) :
    ‖δ Q q (Y.comp R)‖≤V*J+W*U := by
  rw [δ_right]
  exact (norm_add_le _ _).trans (add_le_add
    ((opNorm_comp_le _ _).trans (mul_le_mul hδ hR (norm_nonneg _) hV))
    ((opNorm_comp_le _ _).trans (mul_le_mul hY hcomm (norm_nonneg _) hW)))

/-- Two fixed flux factors and one true insertion, in any of the
three placements in the cubic telescoping identity. -/
theorem two_left_bound (Q:K→L[ℂ]K) (q:H→L[ℂ]H) (L R:K→L[ℂ]K) (Y:H→L[ℂ]K)
    (J W:ℝ) (hJ:0≤J) (hW:0≤W) (hL:‖L‖≤J) (hR:‖R‖≤J)
    (hl:‖Q*L-L*Q‖≤72*J^3) (hr:‖Q*R-R*Q‖≤72*J^3)
    (hy:‖Y‖≤W) (hd:‖δ Q q Y‖≤72*J^2*W) :
    ‖δ Q q (L.comp (R.comp Y))‖≤216*J^4*W := by
  have h1 := norm_δ_left Q q R Y J (72*J^3) W (72*J^2*W) hJ (by positivity) hR hr hy hd
  have h2 : ‖R.comp Y‖≤J*W := (opNorm_comp_le _ _).trans (mul_le_mul hR hy (norm_nonneg _) hJ)
  have h3 := norm_δ_left Q q L (R.comp Y) J (72*J^3) (J*W) (72*J^3*W+J*(72*J^2*W))
    hJ (by positivity) hL hl h2 h1
  exact h3.trans_eq (by ring)

theorem one_each_bound (Q:K→L[ℂ]K) (q:H→L[ℂ]H) (L:K→L[ℂ]K) (R:H→L[ℂ]H) (Y:H→L[ℂ]K)
    (J W:ℝ) (hJ:0≤J) (hW:0≤W) (hL:‖L‖≤J) (hR:‖R‖≤J)
    (hl:‖Q*L-L*Q‖≤72*J^3) (hr:‖q*R-R*q‖≤72*J^3)
    (hy:‖Y‖≤W) (hd:‖δ Q q Y‖≤72*J^2*W) :
    ‖δ Q q (L.comp (Y.comp R))‖≤216*J^4*W := by
  have h1 := norm_δ_right Q q R Y J (72*J^3) W (72*J^2*W) hJ (by positivity) hW (by positivity)
    hR hr hy hd
  have h2 : ‖Y.comp R‖≤W*J := (opNorm_comp_le _ _).trans (mul_le_mul hy hR (norm_nonneg _) hW)
  have h3 := norm_δ_left Q q L (Y.comp R) J (72*J^3) (W*J) (72*J^2*W*J+W*(72*J^3))
    hJ (by positivity) hL hl h2 h1
  exact h3.trans_eq (by ring)

theorem two_right_bound (Q:K→L[ℂ]K) (q:H→L[ℂ]H) (L R:H→L[ℂ]H) (Y:H→L[ℂ]K)
    (J W:ℝ) (hJ:0≤J) (hW:0≤W) (hL:‖L‖≤J) (hR:‖R‖≤J)
    (hl:‖q*L-L*q‖≤72*J^3) (hr:‖q*R-R*q‖≤72*J^3)
    (hy:‖Y‖≤W) (hd:‖δ Q q Y‖≤72*J^2*W) :
    ‖δ Q q (Y.comp (L*R))‖≤216*J^4*W := by
  have he : Y.comp (L*R)=(Y.comp L).comp R := by ext x; rfl
  rw [he]
  have h1 := norm_δ_right Q q L Y J (72*J^3) W (72*J^2*W) hJ (by positivity) hW (by positivity)
    hL hl hy hd
  have h2 : ‖Y.comp L‖≤W*J := (opNorm_comp_le _ _).trans (mul_le_mul hy hL (norm_nonneg _) hW)
  have h3 := norm_δ_right Q q R (Y.comp L) J (72*J^3) (W*J) (72*J^2*W*J+W*(72*J^3))
    hJ (by positivity) (by positivity) (by positivity) hR hr h2 h1
  exact h3.trans_eq (by ring)
end Rectangular


#print axioms δ_triple
#print axioms two_left_bound
#print axioms one_each_bound
#print axioms two_right_bound
end LQG.Kinematics.ALFourRay
