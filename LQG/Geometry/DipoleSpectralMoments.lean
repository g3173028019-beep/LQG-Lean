import LQG.Geometry.DipoleSpinSurvival
/-! The normalized positive tail-difference law reproduces every Newton
moment of the genuine two-bundle partial flux. The proof is a finite
telescoping identity, valid also on zero falling factors and extremal cuts. -/
namespace LQG.Geometry.DipoleSpectralMoments
open Lean.Grind
open LQG.Geometry.DipoleSpinSurvival LQG.Geometry.DipoleFallingIdentities
open LQG.Geometry.TwoBundleMatchingCounts LQG.Geometry.CutSingletPolynomial

private theorem algebra (x y c e D k T U X X' Y Y':Rat)
    (hd:D=x+e) (hc:c=x+e-y) (hi:c*e≠0)
    (ht:c*e*U=x*y*T) (hx:x*X'=(x-k)*X) (hy:c*Y=(c-k)*Y') :
    D*(T*X*Y-U*X'*Y')=(D-k)*(T-U)*X*Y' := by
  have hpol:D*(e*(c-k)-y*(x-k))=(D-k)*(c*e-x*y) := by rw [hd,hc];grind
  have h1:c*e*(D*(T*X*Y-U*X'*Y'))=D*T*(e*(c-k)-y*(x-k))*X*Y' := by
    calc
      _=D*(e*T*X*(c*Y)-(c*e*U)*X'*Y') := by grind
      _=D*T*(e*(c-k)*X-y*(x*X'))*Y' := by rw [ht,hy];grind
      _=_ := by rw [hx];grind
  have h2:c*e*((D-k)*(T-U)*X*Y')=(D-k)*(c*e-x*y)*T*X*Y' := by
    calc
      _=(D-k)*(c*e*T-c*e*U)*X*Y' := by grind
      _=_ := by rw [ht];grind
  have he:c*e*(D*(T*X*Y-U*X'*Y'))=c*e*((D-k)*(T-U)*X*Y') := by
    rw [h1,h2];calc
      _=(D*(e*(c-k)-y*(x-k)))*T*X*Y' := by grind
      _=_ := by rw [hpol]
  have hn:=Field.mul_inv_cancel hi
  have hz:=congrArg (fun z=>(c*e)⁻¹*z) he;grind

def prim (a b d k t:Nat) :=
  surv a b d t*(fall (a-t) k:Rat)*(fall (a+d+t) k:Rat)

theorem local_step (a b d k t:Nat) (h:t≤min a b) :
    ((a+b+d+1:Nat):Rat)*(prim a b d k t-prim a b d k (t+1))=
    (((a+b+d+1:Nat):Rat)-(k:Rat))*mass a b d t*
    spectralPoly (a+a+d) (level (a-t) (a+a+d):Rat) k := by
  let x:=a-t;let y:=b-t;let c:=a+d+t+1;let e:=b+d+t+1
  have hD:(a+b+d+1:Nat)=x+e :=by dsimp [x,e];omega
  have hC:c+y=x+e :=by dsimp [x,y,c,e];omega
  have hr:(a+a+d)+1-x=c :=by dsimp [x,c];omega
  have hsub:x-1=a-(t+1) :=by dsimp [x];omega
  have hct:c-1=a+d+t :=by simp [c]
  have hJ:a+d+(t+1)=c :=by dsimp [c];omega
  have hp:=den_pos a b d t
  have hn:(c:Rat)*(e:Rat)≠0 := by change 0<(c:Rat)*(e:Rat) at hp;grind
  have ca:=congrArg (fun (v:Nat)=>(v:Rat)) hC
  have dD:=congrArg (fun (v:Nat)=>(v:Rat)) hD
  simp only [Semiring.natCast_add] at ca dD
  have g1:=congrArg (fun (v:Int)=>(v:Rat)) (erase_factor x k)
  have g2:=congrArg (fun (v:Int)=>(v:Rat)) (erase_factor c k)
  have hx:(x:Rat)*(fall (x-1) k:Rat)=((x:Rat)-(k:Rat))*(fall x k:Rat) := by grind
  have hy:(c:Rat)*(fall (c-1) k:Rat)=((c:Rat)-(k:Rat))*(fall c k:Rat) := by grind
  have hs:=algebra x y c e (a+b+d+1:Nat) k (surv a b d t) (surv a b d (t+1))
    _ _ _ _ (by grind) (by grind) hn (step a b d t) hx hy
  change _=_*_*spectralPoly _ (level x _:Rat) _
  rw [newton_at_level (a+a+d) x k (by dsimp [x];omega),hr]
  simp only [mass,prim,hJ,←hsub,hct] at hs ⊢
  dsimp [x,c] at *;grind

theorem finite_moments (a b d k:Nat) :
    (((a+b+d+1:Nat):Rat)-(k:Rat))*((List.range (min a b+1)).map
      (fun t=>mass a b d t*spectralPoly (a+a+d) (level (a-t) (a+a+d):Rat) k)).sum=
    ((a+b+d+1:Nat):Rat)*(fall a k:Rat)*(fall (a+d) k:Rat) := by
  let D:=((a+b+d+1:Nat):Rat)
  have hp:(List.range (min a b+1)).map (fun t=>(D-(k:Rat))*(mass a b d t*
      spectralPoly (a+a+d) (level (a-t) (a+a+d):Rat) k))=
      (List.range (min a b+1)).map (fun t=>D*(prim a b d k t-prim a b d k (t+1))) := by
    apply List.map_congr_left;intro t ht
    have h:=local_step a b d k t (by have z:=List.mem_range.mp ht;omega)
    change _=D*_;dsimp [D];grind
  have hs:=congrArg (fun z:List Rat=>z.sum) hp
  rw [TwoRayCoherentIntertwiner.sum_out_factor,TwoRayCoherentIntertwiner.sum_out_factor,telescoping] at hs
  have hz:prim a b d k (min a b+1)=0 := by unfold prim;rw [zero_after _ _ _ _ (Nat.lt_succ_self _)];grind
  rw [hz] at hs;simp only [D,prim,surv,Nat.sub_zero,Nat.add_zero] at hs;grind

#print axioms local_step
#print axioms finite_moments
end LQG.Geometry.DipoleSpectralMoments
