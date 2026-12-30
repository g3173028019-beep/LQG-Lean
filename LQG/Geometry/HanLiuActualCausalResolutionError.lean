import Lean

/-! Uniform smooth finite-resolution error decomposition for
the genuine actual regular-background material causal response.
Only the continuum Fourier-tail and time-quadrature estimates
are UV quantitative; graph/Planck transfer stays fixed resolution. -/
namespace LQG.Geometry.HanLiuActualCausalResolutionError
open Lean.Grind

/-- Bilinear cutoff residual splits into the source and
detector error, removing the exactly zero compact response. -/
theorem bilinearTail (b fErr gErr fBound gBound : Rat)
    (h : b=fErr+gErr)
    (hf : -fBound≤fErr ∧ fErr≤fBound)
    (hg : -gBound≤gErr ∧ gErr≤gBound) :
    -(fBound+gBound)≤b ∧ b≤fBound+gBound := by grind

/-- An exact smooth causal zero, a finite spatial projection,
and a finite time sample have distinct error contributions. -/
theorem resolvedSampleError (q spatial clock transfer a b c : Rat)
    (h : q=spatial+clock+transfer)
    (ha : -a≤spatial ∧ spatial≤a)
    (hb : -b≤clock ∧ clock≤b)
    (hc : -c≤transfer ∧ transfer≤c) :
    -(a+b+c)≤q ∧ q≤a+b+c := by grind

/-- Nonnegative quadrature weights preserve a two-sided
uniform fixed-resolution transfer error. -/
theorem quadratureOne (w e E : Rat)
    (hw : 0≤w) (he : -E≤e ∧ e≤E) :
    -w*E≤w*e ∧ w*e≤w*E := by
  have h1 := OrderedRing.mul_nonneg hw (show 0≤e+E by grind)
  have h2 := OrderedRing.mul_nonneg hw (show 0≤E-e by grind)
  constructor <;> grind

/-- Uniform spatial/time pair tail bounds survive summing
two independent quadrature cells. -/
theorem quadratureSum (w v e f E : Rat)
    (hw : 0≤w) (hv : 0≤v)
    (he : -E≤e ∧ e≤E) (hf : -E≤f ∧ f≤E) :
    -(w+v)*E≤w*e+v*f ∧ w*e+v*f≤(w+v)*E := by
  have h1 := quadratureOne w e E hw he
  have h2 := quadratureOne v f E hv hf
  constructor <;> grind

/-- A local exact-response buffer is unchanged under a
sufficiently smaller combined time/space enlargement. -/
theorem strictBuffer (d a b margin : Rat)
    (hm : 0<margin) (h : margin≤d) (hab : a+b≤margin/2) :
    0<d-a-b := by grind

end LQG.Geometry.HanLiuActualCausalResolutionError
