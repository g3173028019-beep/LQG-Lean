import LQG.Canonical.ChangingSpinVarianceSplit
/-! Apply the sign-dependent variance formula to arbitrary unit ket
observations in the true signed section. Its graph, cut, initial
j=1/2 and normalized Hamiltonian are all fixed; the comparison never
identifies states having the same spin. -/
namespace LQG.Canonical.LocalMoments
open Lean.Grind Std ConePencil ConeHP AllWordGreen OrderedTrace SpinForm BulkSpin
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast

noncomputable def actualVariance {J:RatLift R}(Q:Roots J)(g:R)(σ:Nat→Bool)(i spare:Nat):R:=
  let T:=tipAt σ (i+1);let d:=fun u=>g*casScaled Q T u
  let a:=fun u b=> -(scale T*signed Q u b)
  let p:=path σ (spare+1) 0 (i+1)
  twoStep nextT d a (spare+1+(i+1)) 0 p - (oneStep nextT d a (spare+1+(i+1)) 0 p)^2

private theorem rat_scale (J:RatLift R)(T:Nat):
    J.f ((2:Rat)/((T+1:Nat):Rat))=scale (R:=R) T:=by
  let q:=((T+1:Nat):Rat);let s:=(T:R)+1
  have qp:0<q:=Rat.natCast_pos.mpr (by omega)
  have d:=congrArg J.f (show (2:Rat)/q*q=2 from Rat.div_mul_cancel (Rat.ne_of_gt qp))
  have t:J.f (2:Rat)=(2:R):=by rw [show (2:Rat)=1+1 by decide +kernel,J.plus,J.one];grind
  rw [J.times,t,show J.f q=s by dsimp only [q,s];rw [J_nat,Semiring.natCast_succ]] at d
  have nn:0≤(T:R):=OrderedRing.natCast_nonneg
  have sp:0<s:=by dsimp only [s];grind
  have one:=Field.mul_inv_cancel (Preorder.ne_of_gt sp)
  have e:=congrArg (fun a:R=>a*s⁻¹) d
  have f:=congrArg (fun a:R=>J.f ((2:Rat)/q)*a) one
  change J.f ((2:Rat)/q)=2*s⁻¹;grind

private theorem signed_rate {J:RatLift R}(Q:Roots J)(u:Nat)(b:Bool):
    (signed Q u b)^2=J.f (ShellRates.rate (u+1) b):=by
  have e:=Q.square (ShellRates.rate (u+1) b) (Rat.le_of_lt (ShellRates.all_positive _ _))
  cases b <;>simp only [signed,ite_true,ite_false,Bool.false_eq_true] <;>grind

theorem true_variance {J:RatLift R}(Q:Roots J)(g:R)(σ:Nat→Bool)(i spare:Nat):
    actualVariance Q g σ i spare=J.f (ratVar (tipAt σ (i+1)+1) (tipAt σ i+1) (σ i)):=by
  let T:=tipAt σ (i+1);let P:=tipAt σ i;let a:=fun u b=> -(scale T*signed Q u b)
  let d:=fun u=>g*casScaled Q T u
  obtain ⟨one,two⟩:=path_moments d a σ spare 0 i
  simp only [Nat.zero_add,tipAt] at one two
  change actualVariance Q g σ i spare=J.f (ratVar (T+1) (P+1) (σ i))
  change twoStep nextT d a (spare+1+(i+1)) 0 (path σ (spare+1) 0 (i+1))-
    (oneStep nextT d a (spare+1+(i+1)) 0 (path σ (spare+1) 0 (i+1)))^2=_
  rw [two,one]
  have rs:=rat_scale J T
  have jo(x:Rat):J.f (x^2)=J.f x^2:=by
    rw [show x^2=x*x by grind,J.times];grind
  unfold ratVar SpinForm.total
  rw [J.times,jo,rs,J.plus,J.plus,←signed_rate Q T true,←signed_rate Q T false,←signed_rate Q P (σ i)]
  change (d T^2+(a T true)^2+(a T false)^2+(a P (σ i))^2)-(d T)^2=
    (scale T)^2*((signed Q T true)^2+(signed Q T false)^2+(signed Q P (σ i))^2)
  dsimp only [a];grind

private theorem arriving(t:Nat)(b:Bool)(h:4≤nextT t b+1):
    (b=true→t+2=nextT t b+1) ∧ (b=false→t+1=nextT t b+2):=by
  cases b <;>simp [nextT,ShellRates.next] at * <;>omega

theorem actual_memory {J:RatLift R}(Q:Roots J)(g:R)(σ τ:Nat→Bool)(i j m n:Nat)
    (same:tipAt σ (i+1)=tipAt τ (j+1))(size:4≤tipAt σ (i+1)+1)
    (raise:σ i=true)(lower:τ j=false):
    actualVariance Q g σ i m<actualVariance Q g τ j n:=by
  let s:=tipAt σ (i+1)+1;let pu:=tipAt σ i+1;let pd:=tipAt τ j+1
  have up:pu+1=s:=(arriving _ _ size).1 raise
  have ht:4≤tipAt τ (j+1)+1:=same ▸ size
  have dt:pd=tipAt τ (j+1)+2:=(arriving _ _ ht).2 lower
  have dn:pd=s+1:=by dsimp only [s];rwa [same]
  have e:ratVar s pu true<ratVar s pd false:=(memory_gap s pu pd size up dn).2
  have gg:=J_mul_pos J (ratVar s pd false-ratVar s pu true) (by grind)
  have eq:=J.plus (ratVar s pd false-ratVar s pu true) (ratVar s pu true)
  rw [show ratVar s pd false-ratVar s pu true+ratVar s pu true=ratVar s pd false by grind] at eq
  rw [true_variance,true_variance,raise,lower,←same]
  change J.f (ratVar s pu true)<J.f (ratVar s pd false);grind
#print axioms actual_memory
end LQG.Canonical.LocalMoments
