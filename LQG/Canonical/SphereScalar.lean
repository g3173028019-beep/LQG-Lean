import LQG.Canonical.SpherePolymer

/-! Conventional, minimally coupled scalar matter on the same radial
metric. It keeps its *own* undeformed shift coefficient; this is a
concrete diagnostic for this matter coupling and this vacuum
polymerization, not a no-go for other matter Hamiltonians or lapse
redefinitions. Angular normalization is absorbed in the scalar variables. -/
namespace LQG.Canonical.Sphere.Matter
noncomputable section
open MeasureTheory
/-- Scalar hamiltonian N/2 times Π²/(ab)+a³ φ′²/b+2ab U(φ).
The scalar bracket is {φ,Π}=1. -/
def H (n a b P u pot:ℝ):ℝ:=(n/2)*(P^2/(a*b)+a^3*u^2/b+2*a*b*pot)
def dP (n a b P:ℝ):ℝ:=n*P/(a*b)
def dU (n a b u:ℝ):ℝ:=n*a^3*u/b
theorem scalar_jet {P u φ U:ℝ→ℝ} {t p w v du:ℝ} (n a b:ℝ)
    (ha:a≠0) (hb:b≠0) (hp:HasDerivAt P p t) (hw:HasDerivAt u w t)
    (hv:HasDerivAt φ v t) (hU:HasDerivAt U du (φ t)):
    HasDerivAt (fun s=>H n a b (P s) (u s) (U (φ s)))
      (dP n a b (P t)*p+dU n a b (u t)*w+n*a*b*du*v) t:=by
  have h:=((((hp.pow 2).div_const (a*b)).add (((hw.pow 2).const_mul (a^3)).div_const b)).add
     ((hU.comp t hv).const_mul (2*a*b))).const_mul (n/2)
  apply HasDerivAt.congr_deriv h
  unfold dP dU;field_simp [ha,hb];ring
def ephi (n dn a b u dAu du:ℝ):ℝ:=n*a*b*du-dn*a^3*u/b-n*dAu
def PB (n dn m dm a b P u dAu du:ℝ):ℝ:=
  ephi n dn a b u dAu du*dP m a b P-dP n a b P*ephi m dm a b u dAu du
theorem scalar_bracket (n dn m dm a b P u dAu du:ℝ) (ha:a≠0) (hb:b≠0):
    PB n dn m dm a b P u dAu du=(n*dm-m*dn)*(a^2/b^2)*(P*u):=by
  unfold PB ephi dP;field_simp [ha,hb];ring
/-- The matter metric dependence is algebraic and the gravitational
momentum gradients contain no lapse derivative. All cross contributions
cancel pointwise upon lapse antisymmetrization, independent of a scalar
potential or a radial field gradient. -/
theorem mixed_zero (n m a b p df dg g ma mb:ℝ):
    (-1/2)*(jacP n g*(m*ma)+jacK n a b p df dg*(m*mb))-
    (-1/2)*(jacP m g*(n*ma)+jacK m a b p df dg*(n*mb))=0:=by
  unfold jacP jacK;ring
def totalShift (β q Dg Dm w:ℝ):ℝ:=w*q*(β*Dg+Dm)
theorem fails_unified (β q Dg Dm w:ℝ):
    totalShift β q Dg Dm w-w*q*β*(Dg+Dm)=w*q*(1-β)*Dm:=by unfold totalShift;ring
/-- For every nonzero δ these are actual radial phase-space jet values:
a=b=1, a′=1; K′=0, p=Π=φ′=1. The total momentum constraint vanishes
at that point, while the off-shell H–H value for W=1 is exactly 2. -/
theorem zero_D_nonzero_HH {δ:ℝ} (hd:δ≠0):
    let k:=Real.pi/(2*δ);let β:=(polyG δ).dx k
    let Dg:ℝ:=1*0-1*1;let Dm:ℝ:=1*1
    Dg+Dm=0 ∧ totalShift β 1 Dg Dm 1=2:=by
  dsimp only
  rw [polyG_deriv hd,show 2*δ*(Real.pi/(2*δ))=Real.pi by field_simp [hd],Real.cos_pi]
  norm_num [totalShift]
#print axioms scalar_jet
#print axioms scalar_bracket
#print axioms zero_D_nonzero_HH
end
end LQG.Canonical.Sphere.Matter
