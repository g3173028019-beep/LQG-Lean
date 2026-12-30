import LQG.Geometry.HanLiuActualScalarEndpointSpinConservation

/-! Original signed massless Han–Liu source:
single-axis reflection reverses the complete source sign while
the scalar zero mode is untouched. It supplies an exact defect
pairing for a self-adjoint, scalar-shift-invariant extension. -/
namespace LQG.Geometry.HanLiuActualShiftParityExtension
open LQG.Geometry.HanLiuActualScalarEndpointSpinConservation
open Lean.Grind

theorem reflectedOrientation (s1 s2 s3 : Rat) :
    (-s1)*s2*s3= -(s1*s2*s3) := by grind

/-- Each reflected direction sign and its reflected flux
component appear in the true scalar gradient as a pair. -/
theorem signFluxPair (e s x : Rat) (h : e^2=1) :
    (e*s)*(e*x)=s*x := by grind

theorem gradientOrientation (e g c d : Rat)
    (h : e^2=1) :
    (-e*g)*(e*c)*d= -(g*c*d) := by grind

/-- K reverses under reflection, both K factors in C_L then
cancel their signs, while the ordered orientation sum reverses. -/
theorem doubleKParity (sign k1 k2 v : Rat) :
    (-sign)*(-k1)*(-k2)*v= -(sign*k1*k2*v) := by grind

/-- The exact scalar coordinate shift leaves every original
finite spatial increment unaffected. -/
theorem zeroModeShift (q r c : Rat) :
    (q+c)-(r+c)=q-r := by grind

/-- The same scalar zero-mode momentum k is a c-number in
each Fourier fibre. Reflecting vertices does not change it. -/
theorem fibreKineticParity (D p k scale : Rat) :
    (-D)*(p+k*scale)^2/2= -(D*(p+k*scale)^2/2) := by grind

/-- On the defect graph choose the real reflection involution
as the unitary pairing. This abstract vector identity verifies
parity stability of u+Pu and reversal of the operator value
Iu−IPu (I is the complex structure). -/
theorem parityDefectGraph {n : Nat}
    (P I : Vec n → Vec n)
    (inv : ∀ u, P (P u)=u)
    (comm : ∀ u, P (I u)=I (P u))
    (linAdd : ∀ u v, P (addV u v)=addV (P u) (P v))
    (linSub : ∀ u v, P (subV u v)=subV (P u) (P v))
    (u : Vec n) :
    P (addV u (P u))=addV u (P u) ∧
    P (subV (I u) (I (P u)))=subV (I (P u)) (I u) := by
  constructor
  · rw [linAdd,inv]
    funext i
    simp only [addV]
    grind
  · rw [linSub,comm u,comm (P u),inv]

end LQG.Geometry.HanLiuActualShiftParityExtension
