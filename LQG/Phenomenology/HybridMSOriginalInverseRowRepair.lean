import LQG.Phenomenology.HybridMSOriginalSourceRangeRepair
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Actual normalized geometry inverse K, the adjoint of the compact
original source in the true edge-energy representation. Its local
adjoint row is obtained on actual lattice basis vectors, not by
assuming the formal inverse square root is bounded. -/
namespace LQG.Phenomenology.HybridMSOriginalInverseRowRepair
open HybridMSOriginalEnergyRepair (Geo grad chi scaledTail)
open HybridMSOriginalCompactMapRepair (edgeSource)
open HybridMSOriginalSourceRangeRepair (original_source_dense_range)
open HybridMSOriginalNeutralRepair (Y Y_bounds)
open scoped ENNReal InnerProductSpace

local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
set_option maxHeartbeats 400000

noncomputable def a (D : ℝ) (n : ℕ) : ℝ := Real.sqrt (n:ℝ)*(Y D n)⁻¹
noncomputable def b (c : ℝ) (n : ℕ) : ℝ := Real.sqrt (c*((n:ℝ)+1/2))
lemma a_zero (D : ℝ) : a D 0=0 := by simp [a]
lemma a_pos (D : ℝ) (n : ℕ) (hD : 0<D) (hn : 0<n) : 0<a D n := by
  have hY : 0<Y D n :=
    (by positivity : 0<(D/12)*(n:ℝ)^(4/3:ℝ)).trans_le (Y_bounds D n hD hn).1
  exact mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.mpr hn)) (inv_pos.mpr hY)
lemma b_pos (c : ℝ) (n : ℕ) (hc : 0<c) : 0<b c n := by unfold b; positivity

lemma actual_source_reduced (D : ℝ) (f : Geo) (n : ℕ) :
    chi (scaledTail D 0 f) n=(a D n:ℂ)*f n := by
  by_cases hn : n=0
  · simp [hn,chi,a]
  · rw [chi,scaledTail,if_neg (by omega : ¬n≤0),Complex.real_smul,a,Complex.ofReal_mul]
    ring

theorem actual_source_row (c D : ℝ) (hc : 0<c) (hD : 0<D) (f : Geo) (n : ℕ) :
    edgeSource c D 0 hc.le hD f n =
      (b c n:ℂ)*((a D (n+1):ℂ)*f (n+1)-(a D n:ℂ)*f n) := by
  change grad c (scaledTail D 0 f) n=_
  rw [grad,actual_source_reduced,actual_source_reduced]
  rfl

noncomputable def delta (n : ℕ) : Geo := lp.single (E:=fun _ : ℕ=>ℂ) 2 n 1

lemma delta_self (n : ℕ) : delta n n=1 := lp.single_apply_self _ _ _
lemma delta_ne (n k : ℕ) (hn : k≠n) : delta n k=0 :=
  lp.single_apply_ne _ _ _ hn

/-- True source of a basis vector: exactly its two incident edges,
with their exact original square-root weights. -/
theorem actual_source_basis (c D : ℝ) (hc : 0<c) (hD : 0<D) (n : ℕ) (hn : 0<n) :
    edgeSource c D 0 hc.le hD (delta n)=
      lp.single (E:=fun _ : ℕ=>ℂ) 2 (n-1) ((b c (n-1)*a D n:ℝ):ℂ)-
      lp.single (E:=fun _ : ℕ=>ℂ) 2 n ((b c n*a D n:ℝ):ℂ) := by
  apply lp.ext
  funext k
  rw [actual_source_row c D hc hD]
  change (b c k:ℂ)*((a D (k+1):ℂ)*delta n (k+1)-(a D k:ℂ)*delta n k)=
    lp.single (E:=fun _ : ℕ=>ℂ) 2 (n-1) ((b c (n-1)*a D n:ℝ):ℂ) k-
    lp.single (E:=fun _ : ℕ=>ℂ) 2 n ((b c n*a D n:ℝ):ℂ) k
  by_cases hk : k=n
  · subst k
    rw [delta_self,delta_ne n (n+1) (by omega),lp.single_apply_ne _ _ _ (by omega : n≠n-1),
      lp.single_apply_self,Complex.ofReal_mul]
    ring
  · by_cases hj : k=n-1
    · subst k
      rw [show n-1+1=n by omega,delta_self,delta_ne n (n-1) hk,
        lp.single_apply_self,lp.single_apply_ne _ _ _ hk,Complex.ofReal_mul]
      ring
    · rw [delta_ne n k hk,delta_ne n (k+1) (by omega),
        lp.single_apply_ne _ _ _ hj, lp.single_apply_ne _ _ _ hk]
      ring

theorem actual_zero_boundary_source (c D : ℝ) (hc : 0<c) (hD : 0<D) :
    edgeSource c D 0 hc.le hD (delta 0)=0 := by
  apply lp.ext
  funext n
  rw [actual_source_row c D hc hD,delta_ne 0 (n+1) (by omega)]
  by_cases hn : n=0
  · subst n; simp [a_zero]
  · simp [delta_ne 0 n hn]

noncomputable def K (c D : ℝ) (hc : 0<c) (hD : 0<D) : Geo →L[ℂ] Geo :=
  (edgeSource c D 0 hc.le hD).adjoint

lemma delta_inner (n : ℕ) (f : Geo) : ⟪delta n,f⟫_ℂ=f n := by
  rw [delta,lp.inner_single_left,RCLike.inner_apply]
  simp

/-- Exact original physical inverse map row. The bounded K recovers
physical geometry from the true edge-energy unknown. -/
theorem actual_K_row (c D : ℝ) (hc : 0<c) (hD : 0<D) (g : Geo) (n : ℕ) (hn : 0<n) :
    K c D hc hD g n=(a D n:ℂ)*((b c (n-1):ℂ)*g (n-1)-(b c n:ℂ)*g n) := by
  calc
    _ = ⟪delta n,K c D hc hD g⟫_ℂ := (delta_inner n _).symm
    _ = ⟪edgeSource c D 0 hc.le hD (delta n),g⟫_ℂ := by
      unfold K
      rw [ContinuousLinearMap.adjoint_inner_right]
    _ = _ := by
      rw [actual_source_basis c D hc hD n hn,inner_sub_left,
        lp.inner_single_left,lp.inner_single_left,RCLike.inner_apply,RCLike.inner_apply,
        Complex.conj_ofReal,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_mul]
      ring

theorem actual_K_boundary (c D : ℝ) (hc : 0<c) (hD : 0<D) (g : Geo) :
    K c D hc hD g 0=0 := by
  rw [← delta_inner 0, K,ContinuousLinearMap.adjoint_inner_right,actual_zero_boundary_source c D hc hD]
  simp

/-- K has no kernel because the *actual* source map just constructed
has dense range. -/
theorem actual_K_injective (c D : ℝ) (hc : 0<c) (hD : 0<D) :
    Function.Injective (K c D hc hD) := by
  have hz : ∀ u : Geo,K c D hc hD u=0 → u=0 := by
    intro u hu
    have hr := original_source_dense_range c D hc hD
    have hall : ∀ x : Geo, ⟪x,u⟫_ℂ=0 := by
      intro x
      apply hr.induction_on x
        (p:=fun v : Geo => ⟪v,u⟫_ℂ=0)
      · exact isClosed_eq (by fun_prop) continuous_const
      · intro y
        change ⟪edgeSource c D 0 hc.le hD y,u⟫_ℂ=0
        rw [← ContinuousLinearMap.adjoint_inner_right]
        change ⟪y,K c D hc hD u⟫_ℂ=0
        rw [hu]
        simp
    exact inner_self_eq_zero.mp (hall u)
  intro u v huv
  apply sub_eq_zero.mp
  exact hz (u-v) (by rw [map_sub,huv,sub_self])

#print axioms actual_source_basis
#print axioms actual_K_row
#print axioms actual_K_boundary
#print axioms actual_K_injective
end LQG.Phenomenology.HybridMSOriginalInverseRowRepair
