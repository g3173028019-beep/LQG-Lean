import LQG.Phenomenology.HorizonMicrocanonicalCore

/-! # Direct area-law bounds in the all-color fixed-level ensemble
Not a Tauberian extrapolation. At the exact critical area pressure, the
positive fusion eigenvector supplies exponential super- and subsolutions
of the true real-budget recurrence. The upper solution subtracts one
unit per state: all k≥2 colors have an available channel, absorbing the
empty-word inhomogeneity. A single matching puncture closes any charge.
-/
namespace LQG.Phenomenology.Horizon.AllSpin
open LQG.Phenomenology.Horizon Real
open scoped BigOperators
noncomputable section

theorem micro_vac_pos (k : ℕ) {u A : ℝ} (hu : 0<u) (hA : 0≤A) :
    1≤(micro k u hu A 0:ℝ) := by
  rw [micro_step k hu hA,ite_eq_left rfl]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  dsimp only
  split <;> positivity

/-- At most one extra puncture of spin c/2 closes charge c into the
vacuum, at a cost bounded by maxStep. -/
theorem affordable_return {k c : ℕ} (hc : c≤k) {u A : ℝ} (hu : 0<u)
    (ha : maxStep k u≤A) : 1≤(micro k u hu A c:ℝ) := by
  have hM : 0<maxStep k u := by unfold maxStep;positivity
  have hA := hM.le.trans ha
  cases c with
  | zero => exact micro_vac_pos _ hu hA
  | succ c =>
    let f:=fun a d=>if colorArea u a≤A then (micro k u hu (A-colorArea u a) d:ℝ) else 0
    have hfun (a d : ℕ) : 0≤f a d:=by dsimp [f];split <;> positivity
    rw [micro_step k hu hA,ite_eq_right (by omega : c+1≠0),zero_add]
    have hc' : c∈Finset.range k := Finset.mem_range.mpr (by omega)
    have he := (area_upper hu hc).trans ha
    calc
      1≤f (c+1) (output (c+1) (c+1) 0) := by
        simp [f,he,output,low]
        exact_mod_cast micro_vac_pos k hu (sub_nonneg.mpr he)
      _≤∑j ∈ Finset.range (width k (c+1) (c+1)+1),f (c+1) (output (c+1) (c+1) j) :=
        Finset.single_le_sum (fun j _=>hfun _ _) (by simp : 0∈Finset.range (width k (c+1) (c+1)+1))
      _≤edgeSum k (c+1) f := Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun j _=>hfun _ _)) hc'

theorem edge_sub_one (k c : ℕ) (f : ℕ→ℕ→ℝ) :
    edgeSum k c (fun a d=>f a d-1)=edgeSum k c f-edgeSum k c (fun _ _=>1) := by
  simp [edgeSum,Finset.sum_sub_distrib]

theorem upper_supersolution {k : ℕ} (hk : 2≤k) {u β K : ℝ} (hu : 0<u)
    (hr : pressure k u 0 β=1)
    (hfloor : ∀A, -maxStep k u≤A→∀c,c≤k→1≤K*exp (β*A)*mode k 0 c)
    (A : ℝ) (hA : 0≤A) (c : ℕ) (hc : c≤k) :
    (micro k u hu A c:ℝ)≤K*exp (β*A)*mode k 0 c-1 := by
  generalize hm : ⌊A/u⌋₊=m
  induction m using Nat.strong_induction_on generalizing A c with
  | ind m ih =>
    rw [micro_step k hu hA]
    let M:=maxStep k u
    have hlim := edge_mono (k:=k) hc (f:=fun a d=>if colorArea u a≤A then
      (micro k u hu (A-colorArea u a) d:ℝ) else 0)
      (g:=fun a d=>K*exp (β*(A-colorArea u a))*mode k 0 d-1) (by
        intro a hapos hak d hd
        cases a with
        | zero => omega
        | succ j =>
          by_cases hp : colorArea u (j+1)≤A
          · rw [ite_eq_left hp]
            exact ih _ ((budget_decreases hu hp).trans_le hm.le) _ (sub_nonneg.mpr hp) _ hd rfl
          · rw [ite_eq_right hp]
            have hB:=area_upper hu hak
            have hh:=hfloor (A-colorArea u (j+1)) (by linarith) d hd
            linarith)
    rw [edge_sub_one,critical_balance k c hc u β hr] at hlim
    have hN := edge_number_lower k c
    have hk' : 2≤(k:ℝ) := by exact_mod_cast hk
    split <;> linarith

theorem lower_subsolution {k : ℕ} {u β : ℝ} (hu : 0<u) (hb : 0<β)
    (hr : pressure k u 0 β=1) (A : ℝ) (hA : maxStep k u≤A) (c : ℕ) (hc : c≤k) :
    exp (-2*β*maxStep k u)*exp (β*A)*mode k 0 c≤(micro k u hu A c:ℝ) := by
  let M:=maxStep k u
  let K:=exp (-2*β*M)
  have hM : 0<M := by dsimp [M,maxStep];positivity
  generalize hm : ⌊A/u⌋₊=m
  induction m using Nat.strong_induction_on generalizing A c with
  | ind m ih =>
    by_cases small : A≤2*M
    · apply le_trans _ (affordable_return hc hu hA)
      have hs : -2*β*M+β*A≤0:=by nlinarith [mul_le_mul_of_nonneg_left small hb.le]
      have h : K*exp (β*A)≤1:=by dsimp [K];rw [←exp_add];exact exp_le_one_iff.mpr hs
      exact (mul_le_mul_of_nonneg_right h (ground_mode hc).le).trans (by simpa [mode] using sin_le_one (((c:ℝ)+1)*phase k 1))
    · rw [micro_step k hu (hM.le.trans hA)]
      have hS:=edge_mono (k:=k) hc (f:=fun a d=>K*exp (β*(A-colorArea u a))*mode k 0 d)
        (g:=fun a d=>if colorArea u a≤A then (micro k u hu (A-colorArea u a) d:ℝ) else 0) (by
          intro a hap hak d hd
          have hUpper : colorArea u a≤M := area_upper hu hak
          have hnext : M≤A-colorArea u a := by linarith
          have hp : colorArea u a≤A := by linarith
          cases a with
          | zero => omega
          | succ j =>
            rw [ite_eq_left hp]
            exact ih _ ((budget_decreases hu hp).trans_le hm.le) _ hnext _ hd rfl)
      rw [critical_balance k c hc u β hr] at hS
      exact hS.trans (le_add_of_nonneg_left (by split <;> positivity))

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.upper_supersolution
#print axioms LQG.Phenomenology.Horizon.AllSpin.lower_subsolution
