import Lean

/-! Exact phase and metric identities for projecting a pair of *genuine
evolving area* fluctuation ports into a selected finite-mode Gaussian
Cauchy state; includes the necessary Gowdy velocity shear. -/
namespace LQG.Geometry.ALMDustGowdyCauchyVacuum
open Lean.Grind

abbrev Vec := Rat × Rat
def add (u v : Vec) : Vec := (u.1+v.1,u.2+v.2)
def sub (u v : Vec) : Vec := (u.1-v.1,u.2-v.2)
def smul (c : Rat) (u : Vec) : Vec := (c*u.1,c*u.2)
def sym (u v : Vec) : Rat := u.1*v.2-u.2*v.1
def metric (a b : Rat) (u : Vec) := a*u.1^2+b*u.2^2
def first (y v w : Vec) := add y (smul (1/2) (sub w v))
def last (y v w : Vec) := sub (smul (1/2) (sub w v)) y

/-- The original order of the inserted physical Weyl pulse is retained.
After translating the integration variable there is no residual
midpoint phase. This underlies P W(v) P = chi(v) P. -/
theorem convolutionPhase (y v w : Vec) :
    sym (first y v w) v + sym (add (first y v w) v) (last y v w)
      = sym y (add w v) := by
  simp only [sym,add,first,last,smul,sub]
  grind

theorem convolutionMetric (a b : Rat) (y v w : Vec) :
    metric a b (first y v w) + metric a b (last y v w)
      = 2*metric a b y + metric a b (sub w v)/2 := by
  simp only [metric,add,first,last,smul,sub]
  grind

theorem fourierRotation (a b : Rat) (v : Vec) :
    b*v.2^2 + a*(-v.1)^2 = metric a b v := by
  simp only [metric]; grind

theorem finalMetric (a b : Rat) (v w : Vec) :
    metric a b (sub w v)+metric a b (add w v)
      = 2*metric a b w+2*metric a b v := by
  simp only [metric,sub,add]; grind

/-- a,b: physical unfiltered variances of Q and its genuine clock
derivative D. After the kinematic shear Pi=D+mu*Q the projection
success probability is the inverse square root of this determinant. -/
theorem overlapDet (a b c e mu : Rat) :
    (a+c)*(b+mu^2*a+e)-(mu*a)^2=(a+c)*(b+e)+mu^2*a*c := by grind

/-- Re-express a target covariance in the actual measured derivative
D=Pi-mu*Q, not in an invented independent momentum port. -/
theorem targetCauchy (c e mu : Rat) (h : c*e=1/4) :
    c*(e+mu^2*c)-(-mu*c)^2=1/4 := by grind

/-- For xi=sqrt(t)*P and t=1 the velocity entering the reduced
canonical momentum is the true measured P derivative plus P/2,
in the chosen initial clock units. -/
theorem firstJetScaling (q d : Rat) : (d+q/2)-q/2=d := by grind

/-- Unit test using r_w=1, sum r=2, z=-1, s2=13/10; the numerical
frequency is a check of normalization, not the torus mode 2*pi. -/
theorem fixture :
    ((13/10):Rat)/(2*(13/10))=1/2 ∧
    ((13/10):Rat)*2/(13/10)=2 ∧
    (((1/2):Rat)+1/4)*(2+1)+(1/2)^2*(1/2)*(1/4)=73/32 := by
  decide +kernel

end LQG.Geometry.ALMDustGowdyCauchyVacuum
