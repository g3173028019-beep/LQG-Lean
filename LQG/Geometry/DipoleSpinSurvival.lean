import LQG.Geometry.DipoleFallingIdentities
/-! Candidate exact survival law for recoupling two coherent bundles.
Use r=a+d, s=a and N=a+b+d, so the smallest physical spin is d/2.
The tth channel has spin d/2+t; the last is t=min(a,b). All tails and
strictly positive masses are exact rationals. -/
namespace LQG.Geometry.DipoleSpinSurvival
open Lean.Grind Std
def surv (a b d:Nat) : Nat→Rat
  | 0=>1
  | t+1=>surv a b d t*((a-t:Nat):Rat)*((b-t:Nat):Rat)/
     (((a+d+t+1:Nat):Rat)*((b+d+t+1:Nat):Rat))
def mass (a b d t:Nat) := surv a b d t-surv a b d (t+1)

theorem posCast (x:Nat) : 0<((x+1:Nat):Rat) := by
  have h:=OrderedRing.natCast_nonneg (R:=Rat) (a:=x);grind
theorem den_pos (a b d t:Nat) : 0<((a+d+t+1:Nat):Rat)*((b+d+t+1:Nat):Rat) :=
  OrderedRing.mul_pos (posCast _) (posCast _)

theorem step (a b d t:Nat) :
    ((a+d+t+1:Nat):Rat)*((b+d+t+1:Nat):Rat)*surv a b d (t+1)=
    ((a-t:Nat):Rat)*((b-t:Nat):Rat)*surv a b d t := by
  let z:=((a+d+t+1:Nat):Rat)*((b+d+t+1:Nat):Rat)
  have hn:z≠0:=by have h:=den_pos a b d t;change 0<z at h;grind
  have h:=Field.mul_inv_cancel hn
  change z*(surv a b d t*((a-t:Nat):Rat)*((b-t:Nat):Rat)/z)=_
  rw [Field.div_eq_mul_inv]
  calc
    _=(z*z⁻¹)*(surv a b d t*((a-t:Nat):Rat)*((b-t:Nat):Rat)) := by grind
    _=_ := by rw [h];grind

theorem zero_after (a b d t:Nat) (h:min a b<t) : surv a b d t=0 := by
  cases t with
  | zero => omega
  | succ t =>
    have hh:a-t=0 ∨ b-t=0 := by omega
    rcases hh with ha|hb
    · simp [surv,ha,Field.div_eq_mul_inv]
    · simp [surv,hb,Field.div_eq_mul_inv]

theorem positive_tail (a b d t:Nat) (h:t≤min a b) : 0<surv a b d t := by
  induction t with
  | zero => change (0:Rat)<1;decide
  | succ t ih =>
    have hp:=ih (by omega)
    have hx:0<((a-t:Nat):Rat) := by
      have hh:a-t=(a-(t+1))+1:=by omega
      rw [hh];exact posCast _
    have hy:0<((b-t:Nat):Rat) := by
      have hh:b-t=(b-(t+1))+1:=by omega
      rw [hh];exact posCast _
    have h':=step a b d t;have hd:=den_pos a b d t
    have hj:=OrderedRing.mul_pos (OrderedRing.mul_pos hx hy) hp
    rw [←h'] at hj
    have hr:=OrderedRing.mul_pos_iff.mp hj;grind

theorem rate_identity (a b d t:Nat) (h:t≤min a b) :
    ((a+d+t+1:Nat):Rat)*((b+d+t+1:Nat):Rat)-((a-t:Nat):Rat)*((b-t:Nat):Rat)=
    ((d+t+t+1:Nat):Rat)*((a+b+d+1:Nat):Rat) := by
  have hx:=congrArg (fun (n:Nat)=>(n:Rat)) (show a-t+t=a by omega)
  have hy:=congrArg (fun (n:Nat)=>(n:Rat)) (show b-t+t=b by omega)
  simp only [Semiring.natCast_add] at *;grind

theorem positive_mass (a b d t:Nat) (h:t≤min a b) : 0<mass a b d t := by
  have h0:=positive_tail a b d t h
  have hp:=OrderedRing.mul_pos (posCast (d+t+t)) (posCast (a+b+d))
  rw [←rate_identity a b d t h] at hp
  have hz:=OrderedRing.mul_pos hp h0
  have hT:=step a b d t;have hd:=den_pos a b d t
  have he:((a+d+t+1:Nat):Rat)*((b+d+t+1:Nat):Rat)*mass a b d t=
    (((a+d+t+1:Nat):Rat)*((b+d+t+1:Nat):Rat)-((a-t:Nat):Rat)*((b-t:Nat):Rat))*surv a b d t := by
    unfold mass;grind
  rw [←he] at hz;have hr:=OrderedRing.mul_pos_iff.mp hz;grind

theorem telescoping (f:Nat→Rat) (k:Nat) :
    ((List.range k).map (fun t=>f t-f (t+1))).sum=f 0-f k := by
  induction k with
  | zero => simp;grind
  | succ k ih => simp [List.range_succ,ih];grind

theorem normalized (a b d:Nat) : ((List.range (min a b+1)).map (mass a b d)).sum=1 := by
  unfold mass;rw [telescoping,zero_after a b d (min a b+1) (Nat.lt_succ_self _)];change (1:Rat)-0=1;grind
#print axioms normalized
#print axioms positive_mass
end LQG.Geometry.DipoleSpinSurvival
