import LQG.Kinematics.HaarRefinement
import Mathlib.MeasureTheory.Group.Integral
/-! The Brownian-increment cutoff in the compact cubical cylinder is
independent of the state at any chosen time, including times in the
middle of the path. This source supplies a generic arbitrary-Ω version:
all relative increments can be conditioned jointly. It is not an
assumption that increments are independent after adding the BF weight. -/
noncomputable section
namespace LQG.Kinematics.Graph.TemporalHaar
open MeasureTheory
variable {Ω:Type*}[MeasurableSpace Ω]
theorem any_slice (μ:Measure Ω)(shift:Ω→SU2)(Htest:Ω→ℂ)(f:SU2→ℂ):
 (∫w,Htest w*(∫g:SU2,f (g*shift w) ∂H) ∂μ)=
 (∫w,Htest w ∂μ)*(∫g:SU2,f g ∂H):=by
 have independent (w:Ω):(∫g:SU2,f (g*shift w) ∂H)=(∫g:SU2,f g ∂H):=
  integral_mul_right_eq_self (μ:=H) f (shift w)
 simp_rw [independent]
 rw [integral_mul_const]
/-- The three actual based holonomies, with a general joint test B on
their three-variable product; it need not factor into single-edge probes.
Heat path translations may be correlated in Ω. -/
theorem three_slices (μ:Measure Ω)(p q r:Ω→SU2)(A:Ω→ℂ)(B:SU2→SU2→SU2→ℂ):
 (∫w,A w*(∫g:SU2,(∫h:SU2,(∫k:SU2,B (g*p w) (h*q w) (k*r w) ∂H) ∂H) ∂H) ∂μ)=
 (∫w,A w ∂μ)*(∫g:SU2,(∫h:SU2,(∫k:SU2,B g h k ∂H) ∂H) ∂H):=by
 have kstep (w:Ω)(g h:SU2):
  (∫k:SU2,B (g*p w) (h*q w) (k*r w) ∂H)=(∫k:SU2,B (g*p w) (h*q w) k ∂H):=
  integral_mul_right_eq_self (μ:=H) _ _
 have hstep (w:Ω)(g:SU2):
  (∫h:SU2,(∫k:SU2,B (g*p w) (h*q w) k ∂H) ∂H)=
  (∫h:SU2,(∫k:SU2,B (g*p w) h k ∂H) ∂H):=
  integral_mul_right_eq_self (μ:=H) (fun h=>∫k:SU2,B (g*p w) h k ∂H) (q w)
 have gstep (w:Ω):
  (∫g:SU2,(∫h:SU2,(∫k:SU2,B (g*p w) h k ∂H) ∂H) ∂H)=
  (∫g:SU2,(∫h:SU2,(∫k:SU2,B g h k ∂H) ∂H) ∂H):=
  integral_mul_right_eq_self (μ:=H) (fun g=>∫h:SU2,(∫k:SU2,B g h k ∂H) ∂H) (p w)
 simp_rw [kstep,hstep,gstep]
 rw [integral_mul_const]
#print axioms three_slices
end LQG.Kinematics.Graph.TemporalHaar
