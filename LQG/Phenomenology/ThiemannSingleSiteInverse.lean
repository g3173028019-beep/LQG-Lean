import Std

/-! # One genuine volume site's intensity separates the two quantization parameters
The squared overlap of the first physical tape preparation contains a
frequency 2ℓ, ℓ=asinh(1/γ), with a nonzero complex amplitude fixing β mod π.
Here the uniform high-band error and derivative control are proved from the
actual normalized matched channel, without a separately measured phase.
The exact spectral calibration and inverse Fourier/dark-node limits are
analytic, as recorded in tr-single-site-inverse-parameters.md. -/
namespace LQG.Phenomenology.TRSingleSiteInverse
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- `a,b` are the unweighted extension direction cosβ,sinβ; k's true
positive sign transfer replaces b by t b. The squared error is bounded
sharply by [(1−t)/(1+t)]², equal to exp(−2πk), uniformly over β. -/
theorem actual_phase_error (a b t D v:R) (norm:a^2+b^2=1)
    (pos:0<t) (bound:t≤1) (dpos:0<D) (scale:D^2=a^2+t^2*b^2)
    (det:D*v=a*b*(t-1)) :
    ((1+t)*v)^2≤(1-t)^2 ∧ (a^2=t*b^2 → ((1+t)*v)^2=(1-t)^2) := by
  have iden:D^2-(1+t)^2*a^2*b^2=(a^2-t*b^2)^2 := by grind
  have p:0<D^2 := by have:=OrderedRing.mul_pos dpos dpos; grind
  have ps:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=1-t)) (OrderedRing.sq_nonneg (a:=a^2-t*b^2))
  have e:((1-t)^2-((1+t)*v)^2)*D^2=(1-t)^2*(a^2-t*b^2)^2 := by
    have e:(D*v)^2=(a*b*(t-1))^2 := by rw [det]
    grind
  constructor
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right p).mp; grind
  · intro optimum
    have z:((1-t)^2-((1+t)*v)^2)*D^2=0 := by rw [e,optimum]; grind
    have inv:=Field.mul_inv_cancel (Preorder.ne_of_gt p)
    calc ((1+t)*v)^2 = ((1+t)*v)^2-( ((1+t)*v)^2-(1-t)^2 )*(D^2*(D^2)⁻¹) := by
                            have h:(((1+t)*v)^2-(1-t)^2)*D^2=0 := by grind
                            grind
         _=(1-t)^2 := by rw [inv]; grind

/-- Derivative bound after stripping the known positive factor t'(k):
2t|∂_t phase|≤1. It ensures true high-band dip spacing is unaliased. -/
theorem phase_speed (a b t D u:R) (dpos:0<D) (scale:D^2=a^2+t^2*b^2)
    (velocity:u*D^2=a*b) : (2*t*u)^2≤1 := by
  have h:=OrderedRing.mul_pos dpos dpos
  have pp:=OrderedRing.mul_pos h h
  have iden:(D^2)^2-(2*t*a*b)^2=(a^2-t^2*b^2)^2 := by grind
  have nn:=OrderedRing.sq_nonneg (a:=a^2-t^2*b^2)
  rw [←iden] at nn
  have addord (x y:R)(hh:0≤y-x) : x≤y := by grind
  have eq:(u*D^2)^2=(a*b)^2 := by rw [velocity]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (show 0<(D^2)^2 by grind)).mp
  calc (2*t*u)^2*(D^2)^2=4*t^2*(u*D^2)^2 := by grind
       _=(2*t*a*b)^2 := by rw [eq]; grind
       _≤(D^2)^2 := addord _ _ nn
       _=1*(D^2)^2 := by grind

/-- With x=cos(kℓ),y=sin(kℓ), the nonconstant Fourier coefficients
of the limiting first-site intensity determine a²−b² and 2ab.
Their norm is exactly one, so the probing frequency cannot disappear. -/
theorem intensity_line (a b x y:R) (h:a^2+b^2=1) (q:x^2+y^2=1) :
    2*(a*y+b*x)^2=1-(a^2-b^2)*(x^2-y^2)+(2*a*b)*(2*x*y) ∧
    (a^2-b^2)^2+(2*a*b)^2=1 := by constructor <;> grind
end LQG.Phenomenology.TRSingleSiteInverse
#print axioms LQG.Phenomenology.TRSingleSiteInverse.actual_phase_error
#print axioms LQG.Phenomenology.TRSingleSiteInverse.phase_speed
#print axioms LQG.Phenomenology.TRSingleSiteInverse.intensity_line
