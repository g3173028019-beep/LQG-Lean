import LQG.Geometry.CyclicTangentVolume
/-! Actual four-ray dependence, not an assumed orientation table.
Its cofactor signs distinguish 4:0, 3:1 and 2:2 splits in the
squared Gauss-volume trace. Also exhibit a collapsing chart whose
signed volume does not agree with replacing the rays by their limit. -/
namespace LQG.Geometry.TangentDependenceReadout
open Lean.Grind Std
open LQG.Geometry.CyclicTangentVolume (Ray det)
variable {K:Type} [Field K]
def dep (a b c d:Ray K):K×K×K×K:=(-det b c d,det a c d,-det a b d,det a b c)
def linear (k:K×K×K×K) (a b c d:Ray K):Ray K:=
 (k.1*a.1+k.2.1*b.1+k.2.2.1*c.1+k.2.2.2*d.1,
  k.1*a.2.1+k.2.1*b.2.1+k.2.2.1*c.2.1+k.2.2.2*d.2.1,
  k.1*a.2.2+k.2.1*b.2.2+k.2.2.1*c.2.2+k.2.2.2*d.2.2)
theorem cofactor (a b c d:Ray K):linear (dep a b c d) a b c d=(0,0,0):=by
 apply Prod.ext; simp only [linear,dep,det];grind
 apply Prod.ext <;> simp only [linear,dep,det] <;> grind
def pm (x:Bool):Int:=if x then 1 else -1
def bitcount (x:Bool):Nat:=if x then 1 else 0
def splitEnergy:Nat→Int | 0|4=>16 | 1|3=>4 | _=>0
theorem signs (a b c d:Bool):
 (pm a+pm b+pm c+pm d)^2=splitEnergy (bitcount a+bitcount b+bitcount c+bitcount d):=by
 cases a <;> cases b <;> cases c <;> cases d <;> decide
def A (t:K):Ray K:=(0,0,1)
def B (t:K):Ray K:=(4*t,0,1)
def C (t:K):Ray K:=(0,4*t,1)
def D (t:K):Ray K:=(t,t,1)
theorem collapsing (t:K):dep (A t) (B t) (C t) (D t)=(-8*t^2,-4*t^2,-4*t^2,16*t^2):=by
 simp only [dep,A,B,C,D,det];congr 1
 all_goals first | grind | (congr 1 <;> first | grind | (congr 1 <;> grind))
theorem affine_det (e:K) (p q r:K×K):
 det (e*p.1,e*p.2,1) (e*q.1,e*q.2,1) (e*r.1,e*r.2,1)=
 e^2*((q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)):=by unfold det;grind
#print axioms cofactor
#print axioms collapsing
end LQG.Geometry.TangentDependenceReadout
