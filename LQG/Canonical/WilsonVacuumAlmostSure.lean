import LQG.Canonical.WilsonHaarCap
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! The area-normalized Wilson deficit diverges almost surely, not just on a
subsequence. Borel–Cantelli needs summable squared face areas and the actual
SU(2) marginal law at each scale; correlations of the nested holonomies are
unrestricted. -/
noncomputable section
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph LQG.Continuum.MatrixClass MeasureTheory Filter Set

theorem ae_eventually_above {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ→Ω→SU2) (hf : ∀ n,MeasurePreserving (f n) μ H)
    (S : ℕ→ℝ) (hs : ∀ n,0<S n) (hsum : Summable (fun n=>S n^2))
    {R:ℝ} (hr:0<R) : ∀ᵐ a ∂μ, ∀ᶠ n in atTop, R < deficit (f n a) (S n) := by
  let ε := fun n=>R*(S n)^2
  let bad := fun n=>(f n) ⁻¹' identityCap (ε n)
  have positive (n:ℕ) : 0<ε n := mul_pos hr (sq_pos_of_pos (hs n))
  have bound (n:ℕ) : μ (bad n)≤ENNReal.ofReal ((8*R)*(S n)^2) := by
    rw [show μ (bad n)=H (identityCap (ε n)) from
      (hf n).measure_preimage (cap_measurable _).nullMeasurableSet,
      ←ofReal_measureReal (μ:=H) (s:=identityCap (ε n))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 8*ε n := cap_probability (positive n)
      _ = _ := by dsimp [ε]; ring
  have summable := hsum.mul_left (8*R)
  have fin : (∑' n,μ (bad n)) ≠ ⊤ :=
    (lt_of_le_of_lt (tsum_le_tsum bound) summable.tsum_ofReal_lt_top).ne
  filter_upwards [ae_eventually_notMem fin] with a ha
  filter_upwards [ha] with n hn
  change ¬(1-halfTrace (f n a)≤R*S n^2) at hn
  exact (lt_div_iff₀ (sq_pos_of_pos (hs n))).2 (lt_of_not_ge hn)

theorem vacuum_limit_atTop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ→Ω→SU2) (hf : ∀ n,MeasurePreserving (f n) μ H)
    (S : ℕ→ℝ) (hs : ∀ n,0<S n) (hsum : Summable (fun n=>S n^2)) :
    ∀ᵐ a ∂μ, Tendsto (fun n=>deficit (f n a) (S n)) atTop atTop := by
  have all : ∀ᵐ a ∂μ, ∀ k:ℕ,∀ᶠ n in atTop,(k:ℝ)+1<deficit (f n a) (S n) :=
    ae_all_iff.2 fun k=>ae_eventually_above f hf S hs hsum (R:=(k:ℝ)+1) (by positivity)
  filter_upwards [all] with a ha
  apply tendsto_atTop.2; intro r; obtain ⟨k,hk⟩:=exists_nat_gt r
  filter_upwards [ha k] with n hn; linarith

theorem cubic_ae_infinite :
    ∀ᵐ a ∂Cubic.μ,Tendsto (fun n=>deficit (Cubic.face (a n)) ((4:ℝ)⁻¹^n)) atTop atTop := by
  let f := fun (n:ℕ) (a:Cubic.History) => Cubic.face (a n)
  have hf (n:ℕ) : MeasurePreserving (f n) Cubic.μ H :=
    Cubic.face_law.comp (Cubic.marginal n)
  have sum : Summable (fun n:ℕ=>((4:ℝ)⁻¹^n)^2) := by
    have h : Summable (fun n:ℕ => (((4:ℝ)⁻¹)^2)^n) := summable_geometric_of_norm_lt_one (by norm_num)
    convert h using 2 with n
    rw [←pow_mul,←pow_mul,Nat.mul_comm]
  exact vacuum_limit_atTop (μ:=Cubic.μ) f hf (fun n=>(4:ℝ)⁻¹^n) (fun n=>pow_pos (by norm_num) n) sum

#print axioms vacuum_limit_atTop
#print axioms cubic_ae_infinite
end LQG.Canonical.Plaquette
