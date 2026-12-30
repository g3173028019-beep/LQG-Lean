import LQG.Kinematics.ALTorusCentralHolonomy
/-! Fundamental SU(2) Wilson heat channel between two real independent
geometric loops. The transfer eigenvalues at spin 1/2 and 1 are
e^(-3s/4), e^(-2s); the squared fundamental decomposes as 0 ⊕ 1.
The Casimir-energy lower bound for any sharper disjoint readout is a
variance constraint, not merely a count of fine graph links. -/
namespace LQG.Kinematics.HeatLoop
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def m (z x:R):R:=z^3*x
def second (z x:R):R:=(1+z^8*(4*x^2-1))/4
def variance (z x:R):R:=second z x-(m z x)^2
theorem variance_exact (z x:R):
 variance z x=(1-z^8)/4+(z^8-z^6)*x^2:=by dsimp [variance,second,m];grind
theorem leading (z x:R):
 variance z x=(1-z^2)*((1+z^2+z^4+z^6)/4-z^6*x^2):=by rw [variance_exact];grind
theorem central (z:R):variance z 1=(1-z^2)^2*(1+2*z^2+3*z^4)/4:=by rw [variance_exact];grind
theorem mean_haar (z:R)(c:R)(haar:4*c=1):
 (1-z^8)/4+(z^8-z^6)*c=(1-z^6)/4:=by grind
def coord (s:R)(u:V R):V R:=V.scale s u
theorem remote_flux_gradient (u:Spin R):
 (coord (1/2:R) u.val.v).dot (coord (1/2:R) u.val.v)=(1-u.val.s^2)/4:=by
 have a:=u.property
 dsimp [coord,V.scale,V.dot,Q.norm] at *;grind
theorem anisotropic_information (a b x y:R):
 (a+b)*(a*x^2+b*y^2)-(a*x+b*y)^2=a*b*(x-y)^2:=by grind
/-- For an exact readout both hidden components satisfy AΩ=mΩ.
Differentiation in ANY remote flux direction has zero mean derivative
because the normalized vector has zero real radial derivative. -/
theorem sharp_energy (a b x y da db μ dμ:R)
 (normDerivative:a*da+b*db=0)(ev1:x*a=μ*a)(ev2:y*b=μ*b)
 (readDerivative:dμ=2*(x*a*da+y*b*db)):dμ=0:=by rw [ev1,ev2] at readDerivative;grind
/-- For arbitrary centred readouts the exact two-component Gram
determinant gives the Fisher-variance inequality. -/
theorem information (p q u v:R):
 (p^2+q^2)*(u^2+v^2)-(p*u+q*v)^2=(p*v-q*u)^2:=by grind
theorem nonnegative (x:R):0≤x^2:=by
 by_cases h:0≤x
 · have a:=OrderedRing.mul_nonneg h h;grind
 · have a:=OrderedRing.mul_nonneg (show 0≤ -x by grind) (show 0≤ -x by grind);grind
theorem tradeoff (p q u v d:R)(response:d=2*(p*u+q*v)):
 d^2≤4*(p^2+q^2)*(u^2+v^2):=by
 have h:=information p q u v;have g:=nonnegative (p*v-q*u)
 have e:4*(p^2+q^2)*(u^2+v^2)-d^2=4*(p*v-q*u)^2:=calc
  _=4*((p^2+q^2)*(u^2+v^2)-(p*u+q*v)^2):=by rw [response];grind
  _=_:=by rw [h]
 have z:=OrderedRing.mul_nonneg (show (0:R)≤4 by grind) g
 grind
#print axioms variance_exact
#print axioms leading
#print axioms sharp_energy
#print axioms tradeoff
end LQG.Kinematics.HeatLoop
