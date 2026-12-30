import Std
namespace LQG.Canonical.GowdyEnergy
open Lean.Grind Std
abbrev C:=Rat×Rat
def i(z:C):C:=(-z.2,z.1)
def scale(a:Rat)(z:C):C:=(a*z.1,a*z.2)
def add(z w:C):C:=(z.1+w.1,z.2+w.2)
def A:C:=(0,1/8)
def B:C:=(-9/128,0)
/-- e^(−ix)F solves F''−2iF'+F/(4x²)=0. The first two transport equations give the actual leakage coefficient. -/
theorem hankel: add (scale 2 (i A)) (1/4,0)=(0,0) ∧ add (scale (9/4) A) (scale 4 (i B))=(0,0) ∧ scale (1/2) (i A)=(-1/16,0):=by decide +kernel
variable {R:Type}[Field R]
theorem endpoints(a b c s:R)(unit:c^2+s^2=1):((a-b)*c)^2+((a+b)*s)^2=(a-b)^2+4*a*b*s^2:=by
 have h:=congrArg (fun t:R=>t*(a-b)^2) unit;grind
/-- Positive-frequency pair carries energy 2n, not n; the cubic tail supplies the factor of eight. -/
theorem tail_factor:((1:Rat)/256)*(2^3/3)=1/96:=by decide +kernel
/-- Exactly the one-mode PGF recursion underlying the compound-Poisson representation. -/
theorem geom(q z s:R)(gen:(1-q*z)*s=1-q):s=(1-q)+q*z*s:=by grind
#print axioms hankel
#print axioms endpoints
end LQG.Canonical.GowdyEnergy
