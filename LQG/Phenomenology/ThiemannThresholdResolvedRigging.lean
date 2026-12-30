import Std
/-! Do not project the kinematic negative gravitational tower before
regularizing p²−c²H. As the lowest negative order κ is born, set
λ=c κ/√ε. The raw box and Abel readouts retain different finite profiles.
This checks the actual positive-continuum sign difference and two exact
profiles' optima, separately from the Bessel/coarea double limit. -/
namespace LQG.Phenomenology.TRThresholdResolved
open Std Lean.Grind
variable {R:Type} [Field R]

/-- Real and imaginary parts of an arbitrary complex preparation. Opposite
boundary offsets have the same calibration N², while just one coefficient
changes sign; no change in the two square terms survives this subtraction. -/
theorem positive_difference (N X Y u v p q:R):
    N*((X*u+Y*p)*(X*u+Y*p)+(X*v+Y*q)*(X*v+Y*q))-
    N*((X*u-Y*p)*(X*u-Y*p)+(X*v-Y*q)*(X*v-Y*q))=
    4*N*X*Y*(u*p+v*q):=by grind

/-- Reciprocal substitution u→1/u combines two equal half-line quartic
integrals: (u−1/u)²+2(1+a) times u² is their entire quartic. -/
theorem quartic_reciprocal (a u v:R)(inverse:u*v=1):
    ((u-v)*(u-v)+2*(1+a))*u*u=u*u*u*u+2*a*u*u+1:=by grind

/-- x=λ² in [0,1] and b=F_box². The complement is a square. -/
theorem box_optimum (x b:R)(profile:b=x*(1-x)):1-4*b=(1-2*x)*(1-2*x):=by grind

/-- d²=1+λ⁴, x=λ², b=F_Abel². Uses the positive root d+x≠0.
At d=2x, both profile equations force λ⁴=1/3. -/
theorem abel_optimum {d x b:R}(D:d*d=1+x*x)(root:d+x≠0)
    (profile:2*d*d*(d+x)*b=x):
    d*d*(1-8*b)=(d-2*x)*(d-2*x) ∧ (d=2*x→3*x*x=1):=by
  have e:(d+x)*(d-x)=1:=by grind
  have a:2*d*d*b=x*(d-x):=by
    calc _=(2*d*d*(d+x)*b)*(d-x):=by grind
         _=_:=by rw [profile]
  constructor <;> grind

section
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
private theorem sq_pos_nonnegative (x:R):0≤x*x:=by
  by_cases s:0≤x
  · exact OrderedRing.mul_nonneg s s
  · have n:0≤ -x:=by grind
    have p:=OrderedRing.mul_nonneg n n;grind

theorem abel_bound {d x b:R}(D:d*d=1+x*x)(root:0<d+x)
    (profile:2*d*d*(d+x)*b=x):8*b≤1:=by
  have h: d+x≠0:=by grind
  have e:=(abel_optimum D h profile).1
  have positive:0<d*d:=by have v:=sq_pos_nonnegative x;grind
  have nonneg:=sq_pos_nonnegative (d-2*x)
  by_cases ok:8*b≤1
  · exact ok
  · have side:0<8*b-1:=by grind
    have contra:=OrderedRing.mul_pos positive side
    grind
end
end LQG.Phenomenology.TRThresholdResolved
#print axioms LQG.Phenomenology.TRThresholdResolved.positive_difference
#print axioms LQG.Phenomenology.TRThresholdResolved.quartic_reciprocal
#print axioms LQG.Phenomenology.TRThresholdResolved.abel_bound
