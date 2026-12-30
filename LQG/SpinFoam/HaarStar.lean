import LQG.SpinFoam.CompleteGraphBound
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral

/-! Exact Haar star integration. One variable is the center frame relative to
the fixed frame; the other k independent frames only meet that center. Fubini
and *left* invariance of Haar measure suffice. This uses no compactness of G
and does not set its volume to 1. -/
namespace LQG.SpinFoam
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable (μ : Measure G) [SigmaFinite μ] [Measure.IsMulLeftInvariant μ]

def rootedStar {k : ℕ} (q : G → ℝ) (g : G × (Fin k → G)) : ℝ :=
  q g.1 * ∏ i, q (g.1⁻¹ * g.2 i)

private theorem leaf_integral {k : ℕ} (q : G → ℝ) (x : G) :
    (∫ y : Fin k → G, rootedStar q (x,y) ∂Measure.pi (fun _=>μ)) =
      q x * (∫ z, q z ∂μ)^k := by
  simp only [rootedStar,Prod.fst,Prod.snd]
  rw [integral_const_mul,integral_fintype_prod_eq_prod (fun (_:Fin k) (y:G) => q (x⁻¹ * y))]
  simp [integral_mul_left_eq_self]

theorem rootedStar_integrable {k : ℕ} {q : G → ℝ} (hq : Integrable q μ)
    (hm : Measurable q) (hn : ∀ x, 0 ≤ q x) :
    Integrable (rootedStar (k:=k) q) (μ.prod (Measure.pi (fun _=>μ))) := by
  have hm' : Measurable (rootedStar (k:=k) q) := by unfold rootedStar; fun_prop
  apply (integrable_prod_iff hm'.aestronglyMeasurable).mpr
  constructor
  · apply Filter.Eventually.of_forall
    intro x
    have H : Integrable (fun y : Fin k → G => ∏ i, q (x⁻¹*y i)) (Measure.pi (fun _ => μ)) :=
      Integrable.fintype_prod (f:=fun (_:Fin k) (y:G) => q (x⁻¹*y)) (μ:=fun _ => μ)
        (fun _ => hq.comp_mul_left x⁻¹)
    exact H.const_mul (q x)
  · have hn' (x : G) (y : Fin k → G) : ‖rootedStar q (x,y)‖ = rootedStar q (x,y) :=
      Real.norm_of_nonneg (mul_nonneg (hn _) (Finset.prod_nonneg (fun _ _ => hn _)))
    simp_rw [hn',leaf_integral μ]
    exact hq.mul_const _

theorem rootedStar_integral {k : ℕ} {q : G → ℝ} (hq : Integrable q μ)
    (hm : Measurable q) (hn : ∀ x, 0 ≤ q x) :
    (∫ g, rootedStar (k:=k) q g ∂(μ.prod (Measure.pi (fun _=>μ)))) = (∫ x, q x ∂μ)^(k+1) := by
  rw [integral_prod _ (rootedStar_integrable μ hq hm hn)]
  simp_rw [leaf_integral μ, integral_mul_const]
  ring

#print axioms rootedStar_integrable
#print axioms rootedStar_integral
end
end LQG.SpinFoam
