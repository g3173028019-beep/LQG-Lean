import LQG.Kinematics.IntrinsicSmoothFluxErgodicity
import LQG.Kinematics.HolonomyTranslationCommutant
import Mathlib.Dynamics.Ergodic.Function
/-! The joint fixed subspace of genuine smooth, compactly supported flux
unitaries is the one-dimensional constant vacuum, with no spatial
translation assumption. This holds even on the nonseparable intrinsic
holonomy Hilbert space. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Candidate
open PL Set MeasureTheory Filter Function Translation PrivateCut Surface
set_option backward.isDefEq.respectTransparency false

theorem invariant_observable_const {Y : Type*} [MeasurableSpace Y] [Nonempty Y]
    [MeasurableSpace.CountablySeparated Y] (f : Connection → Y) (mf : Measurable f)
    (inv : ∀ c x (k : SmoothSmear), f ∘ rot c x k =ᵐ[law] f) :
    ∃ y : Y, f =ᵐ[law] Function.const Connection y := by
  exact ConditionedFlux.observable action f mf (fun p=>inv p.1 p.2.1 p.2.2)
    (fun _ m h=>invariant_zero_one m (fun c x k=>h (c,x,k)))

abbrev smoothU (c : Carrier) (x : ℝ) (k : SmoothSmear) : Hilbert →ₗᵢ[ℂ] Hilbert :=
  Slices.fluxU (slice c x) k.field

theorem smooth_vac (c : Carrier) (x : ℝ) (k : SmoothSmear) (z : ℂ) :
    smoothU c x k (vac z) = vac z := by
  apply Lp.ext
  let p := true_smooth c x k
  have a := Lp.coeFn_compMeasurePreserving (vac z) p
  have b := p.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 law z)
  filter_upwards [a,b,Lp.coeFn_const 2 law z] with A h h' h''
  exact h.trans (h'.trans h''.symm)

/-- A Hilbert vector is fixed by this family iff it is its own vacuum component. -/
theorem intrinsic_fixed (v : Hilbert) :
    (∀ c x (k : SmoothSmear), smoothU c x k v = v) ↔ v = vac (mean v) := by
  constructor
  · intro fixed
    have eq (c : Carrier) (x : ℝ) (k : SmoothSmear) : (v : Connection → ℂ) ∘ rot c x k =ᵐ[law] v := by
      have e := Lp.coeFn_compMeasurePreserving v (true_smooth c x k)
      change ⇑(smoothU c x k v) =ᵐ[law] (v : Connection → ℂ) ∘ rot c x k at e
      rw [fixed] at e;exact e.symm
    obtain ⟨z,hz⟩ := invariant_observable_const (v : Connection → ℂ)
      (Lp.stronglyMeasurable v).measurable eq
    have val : mean v = z := by
      rw [mean,integral_congr_ae hz];simp
    rw [val];exact Lp.ext (hz.trans (Lp.coeFn_const 2 law z).symm)
  · intro h c x k
    exact (congrArg (smoothU c x k) h).trans ((smooth_vac c x k _).trans h.symm)

#print axioms invariant_observable_const
#print axioms intrinsic_fixed
end LQG.Kinematics.Graph.AnalyticLines.Candidate
