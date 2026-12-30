import Std
namespace LQG.Canonical.QRLGDispersion
abbrev P:=Int×Int×Int
def side(k:Int):Int:=if k=0 then -6 else if k=1 ∨ k= -1 then 4 else if k=2 ∨ k= -2 then -1 else 0
def odd(k:Int):Int:=if k=1 then 1 else if k= -1 then -1 else 0
def l(p:P):Int:=let (x,y,z):=p;(if y=0 ∧ z=0 then side x else 0)+(if x=0 ∧ z=0 then side y else 0)+(if x=0 ∧ y=0 then side z else 0)
def e(p:P):Int:=let (x,y,z):=p;(if z=0 then odd x*odd y else 0)+(if y=0 then odd x*odd z else 0)+(if x=0 then odd y*odd z else 0)
def ks:List Int:=[-2,-1,0,1,2]
def sites:List P:=ks.flatMap fun x=>ks.flatMap fun y=>ks.map fun z=>(x,y,z)
def score(f:P→Int):Int:=(sites.map f).sum
theorem variance:l (0,0,0) = -18 ∧ e (0,0,0)=0 ∧ score (fun p=>if p=(0,0,0) then 0 else (l p)^2)=102 ∧ score (fun p=>(e p)^2)=12 ∧ score (fun p=>l p*e p)=0:=by decide +kernel
theorem transverse:score (fun p=>(p.1-p.2.1)^2*(l p)^2)=80 ∧ score (fun p=>(p.1-p.2.1)^2*(e p)^2)=16 ∧ score (fun p=>(p.1-p.2.1)^2*l p*e p)=0:=by decide +kernel
/-- Actual support sorted into modules over translation by the equal-spin diagonal. -/
def fiber(a b:Int):List P:=sites.filter fun p=>decide (p.1-p.2.2=a ∧ p.2.1-p.2.2=b ∧ (l p≠0 ∨ e p≠0))
theorem single_channels:fiber 0 0=[(0,0,0)] ∧ fiber 2 0=[(2,0,0)] ∧ fiber 2 2=[(0,0,-2)] ∧ l (0,0,-2)= -1 ∧ e (0,0,-2)=0:=by decide +kernel
#print axioms variance
#print axioms transverse
#print axioms single_channels
end LQG.Canonical.QRLGDispersion
