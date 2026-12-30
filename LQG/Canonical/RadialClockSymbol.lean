import LQG.Canonical.RadialClockMaterial
/-! Exact coefficient of the antisymmetric lapse Wronskian. Derivatives
of the two chain-rule weights cancel between the radial ADM and
diffeomorphism terms; the remaining expression is Markopoulou's PDE.
No gravitational/matter constraints have been set to zero. -/
namespace LQG.Canonical.Sphere.Clock
noncomputable section
def dp (x:Point) (A B A' B':ℝ):ℝ:= -A'*x.k-A*x.t-B'*x.u-B*x.v
def dv (x:Point) (A A':ℝ):ℝ:=A'*x.a^2/x.b+2*A*x.a*x.u/x.b-A*x.a^2*x.s/x.b^2
def ds (x:Point) (A A':ℝ):ℝ:= -A'*x.a^2*x.u/x.b^2-2*A*x.a*x.u^2/x.b^2-A*x.a^2*x.v/x.b^2+2*A*x.a^2*x.u*x.s/x.b^3
def dt (x:Point) (B B':ℝ):ℝ:=B'*x.b+B*x.s
def symbol (x:Point)(A B R S A' B':ℝ):ℝ:=
  let q:=combine x A B R S
  q.p*dv x A A'-q.v*dp x A B A' B'+q.s*dt x B B'-q.t*ds x A A'-q.p*q.u+q.t*q.b-q.s*q.k
theorem reduce_symbol (x:Point)(A B R S A' B':ℝ)(ha:x.a≠0)(hb:x.b≠0):
    symbol x A B R S A' B'=A^2*(x.a/x.b)^2*D x+B^2*D x+A*B*C x+B*x.b*S:=by
  unfold symbol combine gradC gradD dp dv ds dt C D
  dsimp only; field_simp [ha,hb]; ring
theorem density_symbol (x:Point)(A' B':ℝ)(ha:x.a≠0)(hb:x.b≠0):
    symbol x (alpha x) (beta x) (explicitA x) (explicitB x) A' B'=
      (x.a/x.b)^2*D x*((ScalarClock.hSlope (H x) (F x))^2+2*ScalarClock.value (H x) (F x)*ScalarClock.fSlope (H x) (F x)-
        4*F x*(ScalarClock.fSlope (H x) (F x))^2):=by
  rw [reduce_symbol _ _ _ _ _ _ _ ha hb]
  unfold beta explicitB alpha
  generalize ScalarClock.hSlope (H x) (F x)=u
  generalize ScalarClock.fSlope (H x) (F x)=v
  generalize ScalarClock.value (H x) (F x)=w
  unfold H F;field_simp [ha,hb];ring
theorem vanishes (x:Point)(A' B':ℝ)(ha:x.a≠0)(hb:x.b≠0)(reg:ScalarClock.regular (H x) (F x)):
    symbol x (alpha x) (beta x) (explicitA x) (explicitB x) A' B'=0:=by
  rw [density_symbol _ _ _ ha hb,ScalarClock.weight_one reg,mul_zero]
#print axioms reduce_symbol
#print axioms density_symbol
#print axioms vanishes
end
end LQG.Canonical.Sphere.Clock
