import LQG.Continuum.CenterFibres
/-! Exact signed/unsigned condensate-fibre remainder and the residue factors
of Han (32–33). This connects the finite-cutoff face to the all-level
functional at fixed excitation; a uniform original-face error is separate. -/
noncomputable section
open Filter Real
open scoped BigOperators Topology
namespace LQG.Continuum.CenterResidue

def rounded (H:ℕ) := (H+1)/3
def residue (H:ℕ) : Fin 3 := Fin.ofNat 3 (2*H)

/-- All configurations of given excitation energy H have exactly this many
available spin-half strands at cap 3m+1. -/
theorem room {m H:ℕ} (h:H≤3*m+1) : (3*m+1-H)/3=m-rounded H := by unfold rounded;omega

private theorem geom_reverse (x:ℝ) (hx:x≠0) (n:ℕ) :
    (∑ a∈Finset.range (n+1),x^a)=x^n*∑ a∈Finset.range (n+1),(x⁻¹)^a := by
  rw [←Finset.sum_range_reflect (fun a:ℕ=>x^a) (n+1),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have h : a≤n := by have := Finset.mem_range.mp ha;omega
  simp only [Nat.add_sub_cancel,inv_pow,←div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hx),
    ←pow_add,Nat.sub_add_cancel h]

theorem low_normalized {x:ℝ} (hx:x≠0) (hx1:x⁻¹≠1) {m H:ℕ} (h:H≤3*m+1) :
    (∑ a∈Finset.range ((3*m+1-H)/3+1),x^a)/x^m =
      (x⁻¹)^(rounded H) * (1-(x⁻¹)^(m-rounded H+1))/(1-x⁻¹) := by
  have hle : rounded H≤m := by unfold rounded;omega
  have hxpow : x^(m-rounded H)*x^(rounded H)=x^m := by rw [←pow_add,Nat.sub_add_cancel hle]
  have hr : x^(m-rounded H)/x^m=(x⁻¹)^(rounded H) := by
    rw [← hxpow,inv_pow]
    field_simp [hx]
  have hg : (∑ a∈Finset.range (m-rounded H+1),(x⁻¹)^a)=
      (1-(x⁻¹)^(m-rounded H+1))/(1-x⁻¹) := by
    simpa using (geom_sum_Ico' (x:=x⁻¹) hx1 (Nat.zero_le (m-rounded H+1)))
  rw [room h,geom_reverse _ hx,hg,←hr]
  ring

theorem residual_factor (b:Bool) {t:ℝ} (ht:t≠0) (H:ℕ) :
    sgn b^H * ((sgn b*t^3)⁻¹)^(rounded H) * t^H = probe b t (residue H) := by
  have hb : sgn b≠0 := by cases b <;> norm_num [sgn]
  have hb3 : sgn b^3=sgn b := by cases b <;> norm_num [sgn]
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    by_cases h : H<3
    · interval_cases H <;> cases b <;> norm_num [rounded,residue,probe,sgn,Fin.ofNat,Fin.reduceFinMk] <;> field_simp [ht] <;> ring
    · let j := H-3
      have hj : H=j+3 := by dsimp [j];omega
      have hRD : rounded (j+3)=rounded j+1 := by unfold rounded;omega
      have hRR : residue (j+3)=residue j := by apply Fin.ext; change 2*(j+3)%3=2*j%3;omega
      have hi := ih j (by dsimp [j];omega)
      rw [hj,hRD,hRR,←hi,pow_add (sgn b) j 3,hb3,pow_succ ((sgn b*t^3)⁻¹) (rounded j),pow_add t j 3]
      field_simp [ht,hb]

def fibreNorm (b:Bool) (l:ℝ) (H:ℕ) (w:ℝ) (m:ℕ) :=
  if H≤3*m+1 then (sgn b^H*w)*(∑ a∈Finset.range ((3*m+1-H)/3+1),(sgn b*(4*l))^a)/(sgn b*(4*l))^m else 0

/-- Exact error from dropping the final term of the low-strand geometric sum.
Residue modes here are tied to the upper occupation cutoff in the original face. -/
theorem finite_fibre_formula (b:Bool) {t:ℝ} (ht:1<t) {m H:ℕ} (h:H≤3*m+1) (w:ℝ) :
    fibreNorm b (t^3/4) H w m =
      probe b t (residue H)*(w/t^H)*
        (1-((sgn b*t^3)⁻¹)^(m-rounded H+1))/(1-(sgn b*t^3)⁻¹) := by
  have ht0 : t≠0 := by linarith
  have hx : sgn b*t^3≠0 := by cases b <;> simp [sgn,ht0]
  have ht3 : 1<t^3 := one_lt_pow₀ ht (by decide)
  have hx1 : (sgn b*t^3)⁻¹≠1 := by
    rw [ne_eq,inv_eq_one]
    cases b <;> norm_num [sgn] <;> linarith
  unfold fibreNorm
  rw [if_pos h,show 4*(t^3/4)=t^3 by ring,mul_div_assoc,low_normalized hx hx1 h,
    ←residual_factor b ht0 H]
  field_simp [ht0,hx,sub_ne_zero.mpr (Ne.symm hx1)]

#print axioms finite_fibre_formula
end LQG.Continuum.CenterResidue
