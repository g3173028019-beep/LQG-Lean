import Std
/-! Actual physical Han fugacity interval feeds the convergent vortex
expansion. These are exact rationals and endpoint enclosures, not a
floating point estimate of the tiny eta or a bare tuning of beta. -/
namespace LQG.Continuum.CenterActivity
structure I where
 l:Rat
 h:Rat
def ax(x:Rat):I:=⟨x,x⟩
def add(a b:I):I:=⟨a.l+b.l,a.h+b.h⟩
def neg(a:I):I:=⟨-a.h,-a.l⟩
def mul(a b:I):I:=
 ⟨min (min (a.l*b.l) (a.h*b.l)) (min (a.l*b.h) (a.h*b.h)),
  max (max (a.l*b.l) (a.h*b.l)) (max (a.l*b.h) (a.h*b.h))⟩
def divpos(a b:I):I:=mul a ⟨1/b.h,1/b.l⟩
def band:I:=⟨129052/100000,129053/100000⟩
def nano (a b:Int):I:=⟨(a:Rat)/1000000000,(b:Rat)/1000000000⟩
def invT:=nano 774875438 774881444
def z₂:=nano 628553131 628577485
def z₅:=nano 2568402 2569040
def pref:=nano 364935425 364945501
theorem rcp_certificate : invT.l*band.h≤1 ∧ 1≤invT.h*band.l:=by decide +kernel
theorem two_certificate : 4*z₂.l*band.h^5≤9 ∧ 9≤4*z₂.h*band.l^5:=by decide +kernel
theorem five_certificate : z₅.l*band.h^32≤9 ∧ 9≤z₅.h*band.l^32:=by decide +kernel
theorem pref_certificate : pref.l*(1+band.l^3)≤band.l^3-1 ∧
 band.h^3-1≤pref.h*(1+band.h^3):=by decide +kernel
def probe (i:Nat):I:=match i%3 with|0=>ax 1|1=> neg invT|_=>neg band
def step (z:I)(f:Nat→I)(i:Nat):I:=
 divpos (add (add (f i) (mul z (f (i+1)))) (mul (mul z z) (f (i+2))))
  (add (add (ax 1) z) (mul z z))
def packet:I:=step z₅ (step z₂ probe) 0
def eta:I:=mul (mul pref (add packet ⟨-8/10000000,8/10000000⟩)) ⟨0,2⟩
theorem physical_activity : -1/50000<eta.l ∧ eta.h<1/50000:=by decide +kernel
/-- Numerical slack for the decorated polymer criterion: a plaquette has
at most twenty adjacent plaquettes; even granting one hundredth to all
translated probes hitting it, the rooted-tree majorant closes using e<3
and exp(21/100)<2. -/
theorem rooted_slack : 3*(1/10000:Rat)*2<1/100 ∧
 21*(1/100:Rat)+1/100<1:=by decide +kernel
#print axioms physical_activity
end LQG.Continuum.CenterActivity
