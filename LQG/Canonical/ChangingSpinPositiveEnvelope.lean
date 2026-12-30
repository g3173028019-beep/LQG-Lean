import LQG.Canonical.ChangingSpinProjectionNeeded
/-! A complementary GLOBAL positivity certificate. The incoming
charge lambda(s) is rational, depends only on physical s=2j, and is
affine at all s≥13. A finite table near the exceptional wall and
one polynomial inequality in the tail suffice to prove all rows,
without assuming any infinite-volume Riccati limit. -/
namespace LQG.Canonical.PositiveEnvelope
open Lean.Grind Std ConeHP ConePencil SpinForm
def massData:List Nat:=[1702,1788,2078,2461,2944,3534,4214,4937,5657,6330,6894,7203]
def charge(s:Nat):Rat:=if 13≤s then ((s:Rat)+1)/2 else ((massData[s-1]?.getD 1000:Nat):Rat)/1000
def gHi:Rat:=41/20
def budget(s:Nat):Rat:=charge s+ShellRates.rate s true*(charge (ShellRates.next s true))⁻¹+
  ShellRates.rate s false*(charge (ShellRates.next s false))⁻¹

private theorem small:∀t:Fin 13,0<charge (t.val+1) ∧ (budget (t.val+1))^2≤gHi^2*cas (t.val+1):=by decide +kernel
theorem charge_pos(s:Nat)(pos:1≤s):0<charge s:=by
  by_cases lo:s≤13
  · let i:Fin 13:=⟨s-1,by omega⟩
    have p:0<charge ((s-1)+1):=(small i).1;rwa [show s-1+1=s by omega] at p
  · have r:0<(s:Rat):=Rat.natCast_pos.mpr (by omega)
    simp only [charge,ite_eq_left (show 13≤s by omega)];grind

private theorem numer(s:Nat)(b:Bool)(hi:2≤s):
    ShellRates.rate s b*(8*((s:Rat)+1))=(s:Rat)*((s:Rat)+2)*(if b then (s:Rat) else (s:Rat)+2):=by
  have z:0≤(s:Rat):=Rat.natCast_nonneg
  unfold ShellRates.rate ShellRates.N ShellRates.D
  cases b <;>
    simp only [ite_eq_right (show ¬s<2 by omega),ite_true,ite_false,Bool.false_eq_true,
      Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] <;>
    apply Rat.div_mul_cancel <;>grind

/-- Outside the finite wall, the exact diagonal charge required by
the two genuine different hoppings is q+1/(2q), q=s+1. -/
theorem tail_identity(s:Nat)(hi:14≤s):2*((s:Rat)+1)*budget s=2*((s:Rat)+1)^2+1:=by
  let x:=(s:Rat);let q:=x+1
  have xp:0<x:=Rat.natCast_pos.mpr (by omega)
  have p:ShellRates.next s true=s+1:=by simp [ShellRates.next,Nat.max_eq_right (show 2≤s by omega)]
  have m:ShellRates.next s false=s-1:=by simp [ShellRates.next,Nat.max_eq_right (show 2≤s by omega)]
  have d:((s-1:Nat):Rat)+1=x:=by
    have e:=congrArg (fun n:Nat=>(n:Rat)) (show s-1+1=s by omega)
    simpa only [Rat.natCast_add,Rat.natCast_ofNat] using e
  have cv:charge s=q/2:=by simp only [charge,ite_eq_left (show 13≤s by omega)];rfl
  have cp:charge (ShellRates.next s true)=(x+2)/2:=by
    rw [p,charge,ite_eq_left (show 13≤s+1 by omega),Rat.natCast_add,Rat.natCast_ofNat];dsimp only [x];grind
  have cm:charge (ShellRates.next s false)=x/2:=by
    rw [m,charge,ite_eq_left (show 13≤s-1 by omega),d]
  let u:=ShellRates.rate s true;let v:=ShellRates.rate s false
  have pu:u*(8*q)=x*(x+2)*x:=numer s true (by omega)
  have pv:v*(8*q)=x*(x+2)*(x+2):=numer s false (by omega)
  let ip:=((x+2)/2)⁻¹;let im:=(x/2)⁻¹
  have ip1:((x+2)/2)*ip=1:=Rat.mul_inv_cancel _ (by grind)
  have im1:(x/2)*im=1:=Rat.mul_inv_cancel _ (by grind)
  have pp:=congrArg (fun a:Rat=>a*ip) pu
  have pm:=congrArg (fun a:Rat=>a*im) pv
  have ip2:=congrArg (fun a:Rat=>a*x^2) ip1
  have im2:=congrArg (fun a:Rat=>a*(x+2)^2) im1
  unfold budget;rw [cv,cp,cm];change 2*q*(q/2+u*ip+v*im)=2*q^2+1
  dsimp only [q] at *;grind

theorem global_budget(s:Nat)(hs:1≤s):budget s^2≤gHi^2*cas s:=by
  by_cases lo:s≤13
  · have u:budget (s-1+1)^2≤gHi^2*cas (s-1+1):=(small ⟨s-1,by omega⟩).2
    rwa [show s-1+1=s by omega] at u
  · let q:=(s:Rat)+1
    have ge:14≤(s:Rat):=by simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (show 14≤s by omega)
    have qp:0<q:=by dsimp only [q];grind
    have cert:2*q*budget s=2*q^2+1:=tail_identity s (by omega)
    have sq:=congrArg (fun a:Rat=>a^2) cert
    have sw:0≤(q-10)*(q+10):=Rat.mul_nonneg (by dsimp only [q];grind) (by grind)
    have qge:100≤q^2:=by grind
    have t:=Rat.mul_le_mul_of_nonneg_right qge (show 0≤q^2 by grind)
    have caser:4*cas s=q^2-1:=by dsimp only [cas,q];grind
    have cas4:=congrArg (fun a:Rat=>a*q^2) caser
    apply Classical.byContradiction;intro no
    have bad:=Rat.mul_lt_mul_of_pos_right (show gHi^2*cas s<budget s^2 by grind)
      (show 0<q^2 by grind)
    have num:400*gHi^2=1681:=by decide +kernel
    have id:=congrArg (fun a:Rat=>a*cas s*q^2) num
    have non:0≤81*q^4-3281*q^2-400:=by grind
    have alg:1600*(gHi^2*cas s*q^2-budget s^2*q^2)=81*q^4-3281*q^2-400:=by grind
    grind
#print axioms tail_identity
#print axioms global_budget
end LQG.Canonical.PositiveEnvelope
