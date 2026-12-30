import LQG.Continuum.HanFace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
/-! Han arXiv:2612.40411v1 Appendix A (32)-(34). Exact three-residue
transfer for the signed/unsigned excitation generating sums, not a finite-m
replacement of the original stack. Only k=2 mod 3 can move these residues. -/
noncomputable section
open Filter Real Fin.NatCast
open scoped BigOperators
namespace LQG.Continuum.CenterResidue
open HanFace
abbrev Triple := Fin 3 → ℝ

theorem charge_classes (j:ℕ) :
    cas (3*j)%3=0 ∧ cas (3*j+1)%3=0 ∧ cas (3*j+2)%3=2 := by
  simp [cas,Nat.mul_mod,Nat.add_mod]

/-- r counts active strands modulo 3, with E=2r mod 3. The centered
residues δ in {0,−1,+1} give z^(δ/3), t=z^(1/3). -/
def probe (signed:Bool) (t:ℝ) (r:Fin 3) : ℝ :=
  if r=0 then 1 else (if signed then -1 else 1)*(if r=1 then t⁻¹ else t)

def step (q:ℝ) (f:Triple) (r:Fin 3) :=
  (f r+q*f (r+1)+q^2*f (r+2))/(1+q+q^2)

theorem step_bounded {q M:ℝ} (hq:0≤q) (f:Triple) (h:∀ r, |f r|≤M) (r:Fin 3) :
    |step q f r|≤M := by
  have hd : 0<1+q+q^2 := by positivity
  rw [step,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  have hr := abs_le.mp (h r)
  have h1 := abs_le.mp (h (r+1))
  have h2 := abs_le.mp (h (r+2))
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hq,mul_le_mul_of_nonneg_left h1.2 hq,
    mul_le_mul_of_nonneg_left h2.1 (sq_nonneg q),mul_le_mul_of_nonneg_left h2.2 (sq_nonneg q)]

/-- One extra mode of small q changes either normalized centered-residue mean
by at most 2 M q. The other finitely many modes need no independence ansatz:
their normalized transfers are convex averages. -/
theorem step_change {q M:ℝ} (hq:0≤q) (hM:0≤M) (f:Triple) (h:∀ r,|f r|≤M) (r:Fin 3) :
    |step q f r-f r|≤2*M*q := by
  have hd : 0<1+q+q^2 := by positivity
  have re : step q f r-f r = (q*(f (r+1)-f r)+q^2*(f (r+2)-f r))/(1+q+q^2) := by
    unfold step;field_simp [hd.ne'];ring
  have h1 : |f (r+1)-f r|≤2*M := (abs_sub _ _).trans (by linarith [h (r+1),h r])
  have h2 : |f (r+2)-f r|≤2*M := (abs_sub _ _).trans (by linarith [h (r+2),h r])
  rw [re,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  have ha := abs_add_le (q*(f (r+1)-f r)) (q^2*(f (r+2)-f r))
  rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg (sq_nonneg q)] at ha
  nlinarith [mul_le_mul_of_nonneg_left h1 hq,mul_le_mul_of_nonneg_left h2 (sq_nonneg q),
    mul_nonneg hM (pow_nonneg hq 3)]

/-- Actual normalized sum over all occupations n∈ℕ of a single active mode.
The neutral-mode specialization (zero residue increment) leaves f exactly fixed. -/
theorem step_geometric {q:ℝ} (hq:0≤q) (hq':q<1) (f:Triple) (M:ℝ)
    (hf:∀ r,|f r|≤M) (r:Fin 3) :
    (1-q)*(∑' n:ℕ,q^n*f (r+(n:Fin 3))) = step q f r := by
  let S : Fin 3 → ℝ := fun i => ∑' n:ℕ, q^n*f (i+(n:Fin 3))
  have hs (i:Fin 3): Summable (fun n:ℕ => q^n*f (i+(n:Fin 3))) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hq').mul_left M)
    intro n;rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hq _),mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf _) (pow_nonneg hq n)
  have recS (i:Fin 3) : S i = f i+q*S (i+1) := by
    unfold S
    rw [(hs i).tsum_eq_zero_add,←tsum_mul_left]
    simp only [pow_zero,Nat.cast_zero,add_zero,one_mul]
    congr 1;apply tsum_congr;intro n
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    have hi : i+((n:Fin 3)+1)=i+1+(n:Fin 3) := by abel
    rw [hi];ring
  have h21 : r+1+1=r+2 := by fin_cases r <;> decide
  have h30 : r+2+1=r := by fin_cases r <;> decide
  have ha := recS r
  have hb := recS (r+1)
  have hc := recS (r+2)
  rw [h21] at hb;rw [h30] at hc
  change (1-q)*S r=_
  unfold step
  apply (eq_div_iff (by positivity : (1+q+q^2:ℝ)≠0)).2
  linear_combination ha + q*hb + q^2*hc

theorem neutral_geometric {q:ℝ} (hq:0≤q) (hq':q<1) (x:ℝ) :
    (1-q)*(∑' n:ℕ,q^n*x)=x := by
  rw [tsum_mul_right,tsum_geometric_of_lt_one hq hq']
  field_simp [(sub_pos.mpr hq').ne']

#print axioms charge_classes
#print axioms step_geometric
#print axioms neutral_geometric
end LQG.Continuum.CenterResidue
