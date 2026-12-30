import LQG.Phenomenology.HorizonMicrocanonicalBounds

/-! # Uniform additive entropy remainder in the all-color fixed-k area ensemble
This concerns the exact cumulative count (total area ≤A), not an exact
eigenvalue or an arbitrarily narrow microcanonical window. All labels and
all puncture numbers are summed. k is kept fixed independently of area;
nothing here asserts absence of logarithms in k→∞ double scaling.
Compare the competing limit treatments in arXiv:1103.2723, §3, and
A. Ghosh–P. Mitra arXiv:1206.3411v2.
-/
namespace LQG.Phenomenology.Horizon.AllSpin
open LQG.Phenomenology.Horizon Real
open scoped BigOperators
noncomputable section

/-- Bilateral nonasymptotic estimates for the real-area cumulative count.
The pressure equation is the one derived from the full colored transfer. -/
theorem exponential_cumulative {k : ℕ} (hk : 2≤k) {u β : ℝ} (hu : 0<u) (hb : 0<β)
    (hr : pressure k u 0 β=1) :
    ∃ l h : ℝ,0<l ∧ 0<h ∧ ∀A,maxStep k u≤A→
      l*exp (β*A)≤(micro k u hu A 0:ℝ) ∧ (micro k u hu A 0:ℝ)≤h*exp (β*A) := by
  obtain ⟨m,hm,hml⟩:=mode_floor k
  let M:=maxStep k u
  let q:=mode k 0 0
  have hq : 0<q:=ground_mode (Nat.zero_le _)
  have hM : 0<M:=by dsimp [M,maxStep];positivity
  let K:=(exp (-(β*M))*m)⁻¹
  have hK : 0<K:=by dsimp [K];positivity
  have hfloor (A : ℝ) (ha : -M≤A) (c : ℕ) (hc : c≤k) :
      1≤K*exp (β*A)*mode k 0 c := by
    have he : exp (-(β*M)) ≤ exp (β*A) := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left ha hb.le])
    have hh:=mul_le_mul he (hml c hc) hm.le (exp_pos _).le
    calc
      1 = K*(exp (-(β*M))*m) := by dsimp [K];field_simp [hm.ne']
      _ ≤ K*(exp (β*A)*mode k 0 c) := mul_le_mul_of_nonneg_left hh hK.le
      _ = _ := by ring
  refine ⟨exp (-2*β*M)*q,K*q,mul_pos (exp_pos _) hq,mul_pos hK hq,?_⟩
  intro A hA
  have hl := lower_subsolution hu hb hr A hA 0 (Nat.zero_le _)
  have hh := upper_supersolution hk hu hr hfloor A (hM.le.trans hA) 0 (Nat.zero_le _)
  change exp (-2*β*M)*exp (β*A)*q≤_ at hl
  change _≤K*exp (β*A)*q-1 at hh
  constructor <;> linarith

theorem entropy_bounded_remainder {k : ℕ} (hk : 2≤k) {u β : ℝ} (hu : 0<u) (hb : 0<β)
    (hr : pressure k u 0 β=1) :
    ∃ L H : ℝ, ∀ A,maxStep k u≤A→
      L ≤ log (micro k u hu A 0:ℝ)-β*A ∧ log (micro k u hu A 0:ℝ)-β*A ≤ H := by
  obtain ⟨l,h,hl,hh,hbound⟩:=exponential_cumulative hk hu hb hr
  refine ⟨log l,log h,?_⟩
  intro A hA
  have ⟨low,upp⟩:=hbound A hA
  have hpos:=mul_pos hl (exp_pos (β*A))
  have h1:=log_le_log hpos low
  have h2:=log_le_log (hpos.trans_le low) upp
  rw [log_mul hl.ne' (exp_pos _).ne',log_exp] at h1
  rw [log_mul hh.ne' (exp_pos _).ne',log_exp] at h2
  constructor <;> linarith

/-- For some fixed, sufficiently wide real area window (independent of A),
the same two-sided exponential order holds; this is not a pointwise
area-eigenvalue statement. -/
theorem fixed_width_window {k : ℕ} (hk : 2≤k) {u β : ℝ} (hu : 0<u) (hb : 0<β)
    (hr : pressure k u 0 β=1) :
    ∃ Δ l h : ℝ,0<Δ ∧ 0<l ∧ 0<h ∧ ∀ A,maxStep k u≤A →
      l*exp (β*A) ≤ (micro k u hu (A+Δ) 0:ℝ)-(micro k u hu A 0:ℝ) ∧
      (micro k u hu (A+Δ) 0:ℝ)-(micro k u hu A 0:ℝ) ≤ h*exp (β*A) := by
  obtain ⟨l,h,hl,hh,hB⟩:=exponential_cumulative hk hu hb hr
  let R:=h/l+2
  have hR : 1<R:=by dsimp [R];linarith [div_pos hh hl]
  let Δ := log R/β
  have hd : 0<Δ := div_pos (log_pos hR) hb
  have hE : exp (β*Δ)=R := by
    dsimp [Δ];rw [show β*(log R/β)=log R by field_simp [hb.ne'],exp_log (by linarith)]
  refine ⟨Δ,2*l,h*R,hd,by positivity,mul_pos hh (by linarith),?_⟩
  intro A hA
  have ⟨lo,up⟩:=hB A hA
  have ⟨lo',up'⟩:=hB (A+Δ) (by linarith)
  rw [mul_add,exp_add,hE] at lo' up'
  have hA0 : 0≤(micro k u hu A 0:ℝ):=by positivity
  have hLR : l*R=h+2*l:=by dsimp [R];field_simp
  constructor
  · nlinarith [congrArg (·*exp (β*A)) hLR]
  · nlinarith

end
end LQG.Phenomenology.Horizon.AllSpin

#print axioms LQG.Phenomenology.Horizon.AllSpin.entropy_bounded_remainder
#print axioms LQG.Phenomenology.Horizon.AllSpin.fixed_width_window
