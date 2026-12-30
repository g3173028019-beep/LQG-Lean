import LQG.Kinematics.KSQSDHighInnerSpinSpectrum
import LQG.Kinematics.KSQSDPassiveCylinderEvolution

/-! The actual infinite-history extension can first be taken
on the genuine spatially invariant graph orbit, then the
homogeneous scalar shell is rigged with its absolute Jacobian. -/
namespace LQG.Kinematics.KS.QSDInfinitePhysicalRigging
open Lean.Grind

/-- A reflection normalizing the finite actual spatial
stabilizer preserves the invariant state space. -/
theorem invariant_normalizer {X G:Type}
    (act:G→X→X) (p:X→X) (conj:G→G) (x:X)
    (h:∀ g,act g x=x)
    (hn:∀ g y,act g (p y)=p (act (conj g) y)) :
    ∀ g,act g (p x)=p x := by
  intro g
  rw [hn,h]

section
variable {F : Type} [Field F]
/-- The shell weight is the absolute 2k Jacobian,
not the negative root's signed derivative. -/
theorem shell_factor (w k a b : F)
    (hw:w*w=2*k) (hk:2*k≠0) :
    (w*a)*(w*b)/(2*k)=a*b := by grind

theorem shell_inverse (w a : F) (hw:w≠0) :
    w*(a/w)=a := by grind

theorem two_sheet_identity (p k : F) :
    p*p-k*k=(p-k)*(p+k) := by grind

theorem abel_denominator (e p k : F) :
    e^2+(p^2-k^2)^2=e^2+((p-k)*(p+k))^2 := by grind
end

section
variable {R : Type} [Ring R]
/-- Restricting spectral evolution to the invariant actual
range must respect the original unitary spectral blocks. -/
theorem physical_intertwine (a u p : R) (ha:a*p=p*a) (hu:u*p=p*u) :
    p*(a*u)=(a*u)*p :=
      LQG.Kinematics.KS.QSDProtectedRadialTail.logical_insertion p a u ha.symm hu.symm

theorem complete_observable_order (u v p b:R)
    (hu:u*p=p*u) (hv:v*p=p*v) (hp:p*p=p) :
    p*(u*(p*b*p)*v)*p=u*(p*b*p)*v := by
  calc
    _=(p*u)*p*b*p*(v*p) := by grind
    _=((u*p)*p)*b*p*(p*v) := by rw [←hu, hv]
    _=u*p*b*p*v := by
      rw [Semiring.mul_assoc u p p, hp]
      calc
        _=u*p*b*(p*p)*v := by grind
        _=_ := by rw [hp]
    _=_ := by grind
end
end LQG.Kinematics.KS.QSDInfinitePhysicalRigging
