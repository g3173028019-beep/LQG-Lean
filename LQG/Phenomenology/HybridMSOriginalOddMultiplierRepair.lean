import LQG.Phenomenology.HybridMSOriginalNeutralRepair
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual inverse-congruence odd multiplier d_n=V_n^(1/3)/Y_n
from the published shifted-cuberoot volume regularization. Derive both
d_n=O(n^-1) and Δd_n=O(n^-2) from the original formula, as needed in
the previously proved compact odd factor's pure energy estimate. -/
namespace LQG.Phenomenology.HybridMSOriginalOddMultiplierRepair
open HybridMSOriginalNeutralRepair (Y Y_bounds rootDifference rootDifference_bounds)
open GowdyOriginalTriadTailRepair (cubeRoot cubeRoot_cube)
open Set
set_option maxHeartbeats 400000

noncomputable def a (t : ℝ) : ℝ := (t+1/4)^(1/3:ℝ)
noncomputable def b (t : ℝ) : ℝ := (t-1/4)^(1/3:ℝ)
noncomputable def ap (t : ℝ) : ℝ := (1/3)*(t+1/4)^(-2/3:ℝ)
noncomputable def bp (t : ℝ) : ℝ := (1/3)*(t-1/4)^(-2/3:ℝ)
noncomputable def T (t : ℝ) : ℝ := a t^2+a t*b t+b t^2
noncomputable def Tp (t : ℝ) : ℝ :=
  2*a t*ap t+ap t*b t+a t*bp t+2*b t*bp t

lemma a_derivative (t : ℝ) (ht : 1≤t) : HasDerivAt a (ap t) t := by
  have h := ((hasDerivAt_id t).add_const (1/4:ℝ)).rpow_const
    (p:=(1/3:ℝ)) (Or.inl (by linarith : t+1/4≠0))
  convert h using 1
  · rfl
  · unfold ap
    norm_num
lemma b_derivative (t : ℝ) (ht : 1≤t) : HasDerivAt b (bp t) t := by
  have h := ((hasDerivAt_id t).sub_const (1/4:ℝ)).rpow_const
    (p:=(1/3:ℝ)) (Or.inl (by linarith : t-1/4≠0))
  convert h using 1
  · rfl
  · unfold bp
    norm_num
lemma T_derivative (t : ℝ) (ht : 1≤t) : HasDerivAt T (Tp t) t := by
  have ha := a_derivative t ht
  have hb := b_derivative t ht
  have h := ((ha.mul ha).add (ha.mul hb)).add (hb.mul hb)
  convert h using 1
  · funext x
    change a x^2+a x*b x+b x^2=a x*a x+a x*b x+b x*b x
    ring
  · unfold Tp
    ring

lemma a_b_bounds (t : ℝ) (ht : 1≤t) :
    0≤a t ∧ 0≤b t ∧ a t≤2*t^(1/3:ℝ) ∧ b t≤2*t^(1/3:ℝ) := by
  have ht0 : 0≤t := by linarith
  have ha : 0≤a t := Real.rpow_nonneg (by linarith) _
  have hb : 0≤b t := Real.rpow_nonneg (by linarith) _
  have hab : b t≤a t := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have h2 : (2:ℝ)^(1/3:ℝ)≤2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (1/3:ℝ)≤1)
  have haup : a t≤2*t^(1/3:ℝ) := by
    calc
      _ ≤ (2*t)^(1/3:ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      _ = (2:ℝ)^(1/3:ℝ)*t^(1/3:ℝ) := Real.mul_rpow (by norm_num) ht0
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ht0 _)
  exact ⟨ha,hb,haup,hab.trans haup⟩

lemma ap_bp_bounds (t : ℝ) (ht : 1≤t) :
    0≤ap t ∧ 0≤bp t ∧ ap t≤2*t^(-2/3:ℝ) ∧ bp t≤2*t^(-2/3:ℝ) := by
  have ht0 : 0<t := by linarith
  have ha : 0≤ap t := by unfold ap; positivity
  have hb : 0≤bp t := mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  have hab : ap t≤bp t :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)) (by norm_num)
  have h2 : (2:ℝ)^(2/3:ℝ)≤2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (2/3:ℝ)≤1)
  have hlow : (t-1/4)^(-2/3:ℝ)≤2*t^(-2/3:ℝ) := by
    calc
      _ ≤ (t/2)^(-2/3:ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      _ = t^(-2/3:ℝ)*(2:ℝ)^(2/3:ℝ) := by
        rw [Real.div_rpow ht0.le (by norm_num),show (-2/3:ℝ)=-(2/3:ℝ) by ring,
          Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
      _ ≤ _ := by
        rw [mul_comm (2:ℝ)]
        exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht0.le _)
  have hbup : bp t≤2*t^(-2/3:ℝ) := by
    unfold bp
    calc
      _ ≤ (1/3:ℝ)*(2*t^(-2/3:ℝ)) := mul_le_mul_of_nonneg_left hlow (by norm_num)
      _ ≤ _ := by nlinarith [Real.rpow_nonneg ht0.le (-2/3:ℝ)]
  exact ⟨ha,hb,hab.trans hbup,hbup⟩

lemma T_bounds (t : ℝ) (ht : 1≤t) : 0≤T t ∧ T t≤12*t^(2/3:ℝ) := by
  obtain ⟨ha,hb,ha1,hb1⟩ := a_b_bounds t ht
  have hx : 0≤t^(1/3:ℝ) := Real.rpow_nonneg (by linarith) _
  constructor
  · unfold T; positivity
  · calc
      _ ≤ (2*t^(1/3:ℝ))^2+(2*t^(1/3:ℝ))*(2*t^(1/3:ℝ))+(2*t^(1/3:ℝ))^2 := by
        unfold T
        gcongr <;> positivity
      _ = _ := by
        rw [show t^(2/3:ℝ)=t^(1/3:ℝ)*t^(1/3:ℝ) by
          rw [← Real.rpow_add (by linarith : 0<t)]; congr 1 <;> ring]
        ring

lemma Tp_bounds (t : ℝ) (ht : 1≤t) : 0≤Tp t ∧ Tp t≤24*t^(-1/3:ℝ) := by
  obtain ⟨ha,hb,ha1,hb1⟩ := a_b_bounds t ht
  obtain ⟨hap,hbp,hap1,hbp1⟩ := ap_bp_bounds t ht
  let x := 2*t^(1/3:ℝ)
  let y := 2*t^(-2/3:ℝ)
  constructor
  · unfold Tp; positivity
  · calc
      _ ≤ 2*x*y+y*x+x*y+2*x*y := by
        unfold Tp x y
        gcongr <;> positivity
      _ = _ := by
        unfold x y
        have he : t^(1/3:ℝ)*t^(-2/3:ℝ)=t^(-1/3:ℝ) := by
          rw [← Real.rpow_add (by linarith : 0<t)]; congr 1 <;> ring
        calc
          _ = 24*(t^(1/3:ℝ)*t^(-2/3:ℝ)) := by ring
          _ = _ := by rw [he]

noncomputable def dReal (D t : ℝ) : ℝ := (2/D)*t^(-5/3:ℝ)*T t
noncomputable def dPrime (D t : ℝ) : ℝ :=
  (2/D)*((-(5/3))*t^(-8/3:ℝ)*T t+t^(-5/3:ℝ)*Tp t)
noncomputable def d (D : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)/Y D n

/-- Exact connection of the smooth formula to the physical discrete Y,
including its true shifted one-quarter volume arguments. -/
theorem actual_d_formula (D : ℝ) (n : ℕ) (hD : 0<D) (hn : 0<n) :
    d D n=dReal D n := by
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have ha : a (n:ℝ)^3=(n:ℝ)+1/4 := cubeRoot_cube _ (by linarith)
  have hb : b (n:ℝ)^3=(n:ℝ)-1/4 := cubeRoot_cube _ (by linarith)
  have hr : rootDifference n=a (n:ℝ)-b (n:ℝ) := rfl
  have hT : rootDifference n*T (n:ℝ)=1/2 := by
    rw [hr,T]
    calc
      _=a (n:ℝ)^3-b (n:ℝ)^3 := by ring
      _=1/2 := by linarith
  have hdiff : 0<rootDifference n := (by positivity : 0<1/(12*(n:ℝ)^(2/3:ℝ))).trans_le (rootDifference_bounds n hn).1
  have he : (rootDifference n)⁻¹=2*T (n:ℝ) := by
    field_simp [hdiff.ne']
    linarith
  have hpow : (n:ℝ)^(1/3:ℝ)/(n:ℝ)^2=(n:ℝ)^(-5/3:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_sub hn0]
    congr 1 <;> norm_num
  unfold d Y dReal
  calc
    _ = (1/D)*((n:ℝ)^(1/3:ℝ)/(n:ℝ)^2)*(rootDifference n)⁻¹ := by ring
    _ = _ := by rw [hpow,he]; ring

theorem d_derivative (D t : ℝ) (ht : 1≤t) :
    HasDerivAt (dReal D) (dPrime D t) t := by
  have h := (Real.hasDerivAt_rpow_const (p:=(-5/3:ℝ))
    (Or.inl (by linarith : t≠0))).mul (T_derivative t ht)
  have h' := h.const_mul (2/D)
  convert h' using 1
  · funext x
    simp only [dReal,Pi.mul_apply]
    ring
  · unfold dPrime
    rw [show (-5/3:ℝ)-1= -8/3 by ring]
    ring

/-- Quantitative actual derivative bound uniform in the original
positive semilattice, not an assumed smooth inverse-volume profile. -/
theorem actual_d_derivative_bound (D t : ℝ) (hD : 0<D) (ht : 1≤t) :
    |dPrime D t|≤(88/D)*t^(-2:ℝ) := by
  have ht0 : 0<t := by linarith
  obtain ⟨hT,hTu⟩ := T_bounds t ht
  obtain ⟨hTp,hTpu⟩ := Tp_bounds t ht
  have hp1 : t^(-8/3:ℝ)*t^(2/3:ℝ)=t^(-2:ℝ) := by
    rw [← Real.rpow_add ht0]; congr 1 <;> ring
  have hp2 : t^(-5/3:ℝ)*t^(-1/3:ℝ)=t^(-2:ℝ) := by
    rw [← Real.rpow_add ht0]; congr 1 <;> ring
  unfold dPrime
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤2/D)]
  calc
    _ ≤ (2/D)*(|(-(5/3:ℝ))*t^(-8/3:ℝ)*T t|+|t^(-5/3:ℝ)*Tp t|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ = (2/D)*((5/3)*t^(-8/3:ℝ)*T t+t^(-5/3:ℝ)*Tp t) := by
      rw [abs_of_nonpos (by
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_nonneg ht0.le _)) hT),
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) hTp)]
      ring
    _ ≤ (2/D)*((5/3)*t^(-8/3:ℝ)*(12*t^(2/3:ℝ))+
          t^(-5/3:ℝ)*(24*t^(-1/3:ℝ))) := by gcongr <;> positivity
    _ = _ := by
      calc
        _=(2/D)*(20*(t^(-8/3:ℝ)*t^(2/3:ℝ))+24*(t^(-5/3:ℝ)*t^(-1/3:ℝ))) := by ring
        _=_ := by rw [hp1,hp2]; ring

/-- Exact O(n^-2) first difference of the actual multiplier. -/
theorem actual_d_neighbor_bound (D : ℝ) (n : ℕ) (hD : 0<D) (hn : 0<n) :
    |d D (n+1)-d D n|≤(88/D)*(n:ℝ)^(-2:ℝ) := by
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=(n:ℝ)) (b:=(n:ℝ)+1) (f:=dReal D) (f':=dPrime D)
    (fun t ht => (d_derivative D t (hn1.trans ht.1)).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact (actual_d_derivative_bound D t hD (hn1.trans ht.1)).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hn0 ht.1 (by norm_num : (-2:ℝ)≤0)) (by positivity)))
    ((n:ℝ)+1) (right_mem_Icc.mpr (by linarith))
  rw [Real.norm_eq_abs,add_sub_cancel_left,mul_one] at h
  rw [actual_d_formula D (n+1) hD (by omega),actual_d_formula D n hD hn,Nat.cast_add,Nat.cast_one]
  exact h

/-- True original multiplier magnitude on the entire positive lattice. -/
theorem actual_d_value_bound (D : ℝ) (n : ℕ) (hD : 0<D) (hn : 0<n) :
    |d D n|≤(24/D)*(n:ℝ)^(-1:ℝ) := by
  have hn0 : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  obtain ⟨hT,hTu⟩ := T_bounds (n:ℝ) hn1
  rw [actual_d_formula D n hD hn,dReal,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2/D)*(n:ℝ)^(-5/3:ℝ)*(12*(n:ℝ)^(2/3:ℝ)) :=
      mul_le_mul_of_nonneg_left hTu (by positivity)
    _ = (24/D)*((n:ℝ)^(-5/3:ℝ)*(n:ℝ)^(2/3:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hn0]; congr 1 <;> ring

#print axioms actual_d_value_bound
#print axioms actual_d_formula
#print axioms actual_d_derivative_bound
#print axioms actual_d_neighbor_bound
end LQG.Phenomenology.HybridMSOriginalOddMultiplierRepair
