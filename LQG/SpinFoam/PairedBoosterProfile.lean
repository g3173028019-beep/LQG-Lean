import LQG.SpinFoam.JointCutoffLaw
import LQG.SpinFoam.SmallBoostCoherence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The positive four-link contraction that pairs two equal forward/backward
returns independently at one and the same Lorentz frame. The normalized
two-leg trace is d⁻¹ Tr(M†M); it is 1 at identity. No virtual shells.
At γ=0 the peak persists across the R~d^(-1/2) identity layer. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Real Finset Set Filter
open scoped Topology
noncomputable section

def spinDim(n:ℕ):ℝ:=(n:ℝ)+1
def identityWidth(n:ℕ):ℝ:=(Real.sqrt (spinDim n))⁻¹
def pairedProfile(γ:ℝ)(n:ℕ)(R:ℝ):ℝ:=sinh R^2*(magneticMass γ R n/spinDim n)^2

theorem mass_interval(γ R:ℝ)(n:ℕ):0 ≤ magneticMass γ R n ∧ magneticMass γ R n ≤ spinDim n:=by
  constructor
  · unfold magneticMass;positivity
  · unfold magneticMass
    calc _ ≤ ∑_k∈range (n+1),(1:ℝ):=sum_le_sum (fun k hk=>pow_le_one₀ (norm_nonneg _) (transfer_contracts γ _ (Nat.lt_succ_iff.mp (mem_range.mp hk))))
         _ = spinDim n:=by simp [spinDim]

theorem bounded_radial_flux (γ:ℝ):∃A:ℝ,0<A ∧ ∀ᶠ n:ℕ in atTop,∀ R:ℝ,0 ≤ R → radialReturn γ n R ≤ A:=by
  obtain ⟨k,F⟩:=large_radius_rectangle γ
  let A:=max (2/(1+γ^2)+1) (8*(cosh k+1))
  refine ⟨A,lt_of_lt_of_le (by positivity : 0<2/(1+γ^2)+1) (le_max_left _ _),?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 2] with n hk hn
  intro R hR
  by_cases h:(k:ℝ) ≤ R
  · exact (F _ hk _ h).trans (le_max_left _ _)
  · apply (compact_radius_spin_uniform γ hn hR).trans (le_trans _ (le_max_right _ _))
    gcongr;apply cosh_le_cosh.mpr;rw [abs_of_nonneg hR,abs_of_nonneg (Nat.cast_nonneg k)];exact le_of_not_ge h

theorem four_profile_cap(γ R A:ℝ)(n:ℕ)(hp:0<R)(B:radialReturn γ n R ≤ A):
    pairedProfile γ n R ≤ A/spinDim n ∧ pairedProfile γ n R ≤ A^2/(spinDim n^2*R^2):=by
  let d:=spinDim n
  let m:=magneticMass γ R n
  have dp:0<d:=by unfold d spinDim;positivity
  have sp:0<sinh R:=sinh_pos_iff.mpr hp
  have M:0 ≤ m ∧ m ≤ d:=mass_interval γ R n
  change sinh R^2*m ≤ A at B
  have ap:0 ≤ A:=le_trans (mul_nonneg (sq_nonneg _) M.1) B
  change sinh R^2*(m/d)^2 ≤ A/d ∧ sinh R^2*(m/d)^2 ≤ A^2/(d^2*R^2)
  constructor
  · apply (le_div_iff₀ dp).mpr
    calc _ = (sinh R^2*m)*(m/d):=by field_simp
         _ ≤ A*1:=mul_le_mul B ((div_le_one dp).mpr M.2) (div_nonneg M.1 dp.le) ap
         _ = A:=mul_one _
  · apply (le_div_iff₀ (mul_pos (sq_pos_of_pos dp) (sq_pos_of_pos hp))).mpr
    calc _ = (sinh R*m)^2*R^2:=by field_simp <;> ring
         _ ≤ (sinh R*m)^2*(sinh R)^2:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (self_le_sinh_iff.mpr hp.le) _) (sq_nonneg _)
         _ = (sinh R^2*m)^2:=by ring
         _ ≤ A^2:=pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) M.1) B _

theorem four_profile_core(n:ℕ){R:ℝ}(low:0 ≤ R)(high:R ≤ identityWidth n):
    Real.exp (-1/2)^4*R^2 ≤ pairedProfile 0 n R:=by
  let d:=spinDim n
  have dp:0<d:=by unfold d spinDim;positivity
  have E:identityWidth n^2=d⁻¹:=by unfold identityWidth d;rw [inv_pow,Real.sq_sqrt dp.le]
  have R2:R^2 ≤ d⁻¹:=by rw [←E];exact pow_le_pow_left₀ low high _
  have u:((n:ℝ)+2)*(R/2)^2 ≤ 1:=by
    have b:=mul_le_mul_of_nonneg_left R2 (show 0 ≤ (n:ℝ)+2 by positivity)
    have a:((n:ℝ)+2)/d ≤ 4:=by apply (div_le_iff₀ dp).mpr;unfold d spinDim;linarith [Nat.cast_nonneg n (α:=ℝ)]
    rw [←div_eq_mul_inv] at b;nlinarith
  have h(k:ℕ)(hk:k∈range (n+1)):Real.exp (-1/2)^2 ≤ ‖magneticTransfer 0 (R/2) n k‖^2:=
    pow_le_pow_left₀ (Real.exp_pos _).le (identity_layer (R/2) (Nat.lt_succ_iff.mp (mem_range.mp hk)) u) _
  have mass:d*Real.exp (-1/2)^2 ≤ magneticMass 0 R n:=by simpa [d,spinDim,magneticMass] using (sum_le_sum h)
  have b:Real.exp (-1/2)^2 ≤ magneticMass 0 R n/d:=(le_div_iff₀ dp).mpr (by linarith [mul_comm d (Real.exp (-1/2)^2)])
  unfold pairedProfile
  have t:=mul_le_mul (pow_le_pow_left₀ low (self_le_sinh_iff.mpr low) 2) (pow_le_pow_left₀ (sq_nonneg _) b 2) (sq_nonneg _) (sq_nonneg _)
  apply le_trans _ t;ring_nf;exact le_rfl

#print axioms bounded_radial_flux
#print axioms four_profile_cap
#print axioms four_profile_core
end
end LQG.SpinFoam.Magnetic
