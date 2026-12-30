import LQG.Canonical.ChangingSpinLocalMoments
/-! The first HISTORY-DEPENDENT finite-spin correction to the local
regular-tree variance. At fixed terminal s=2j≥4, only the last sign
matters for the second centered moment; by contrast, its limiting
value 3/2 is universal over all past histories. -/
namespace LQG.Canonical.LocalMoments
open Lean.Grind Std ConePencil ConeHP AllWordGreen OrderedTrace SpinForm BulkSpin
def ratVar (s p:Nat)(b:Bool):Rat:=((2:Rat)/(s:Rat))^2*(SpinForm.total s+ShellRates.rate p b)

private theorem numer(p:Nat)(b:Bool)(big:2≤p):
    ShellRates.rate p b*(8*((p:Rat)+1))=(p:Rat)*((p:Rat)+2)*(if b then (p:Rat) else (p:Rat)+2):=by
  have z:0≤(p:Rat):=Rat.natCast_nonneg
  unfold ShellRates.rate ShellRates.N ShellRates.D
  cases b <;>
    simp only [ite_eq_right (show ¬p<2 by omega),ite_true,ite_false,Bool.false_eq_true,
      Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] <;>
    apply Rat.div_mul_cancel <;>grind
private theorem var_normalize (s p:Nat)(b:Bool)(hs:0<s):
    ratVar s p b*(s:Rat)^2=4*(SpinForm.total s+ShellRates.rate p b):=by
  have sp:0<(s:Rat):=Rat.natCast_pos.mpr hs
  have id:(2:Rat)/(s:Rat)*(s:Rat)=2:=Rat.div_mul_cancel (Rat.ne_of_gt sp)
  have e:=congrArg (fun z:Rat=>z^2*(SpinForm.total s+ShellRates.rate p b)) id
  unfold ratVar;grind
private theorem total_id(s:Nat)(hs:2≤s):SpinForm.total s*4=(s:Rat)*((s:Rat)+2):=by
  unfold SpinForm.total;rw [ShellRates.local_total,ite_eq_right (show ¬s<2 by omega)]
  exact Rat.div_mul_cancel (by decide)

theorem up_correction(s p:Nat)(hs:4≤s)(hp:p+1=s):
    (2*ratVar s p true-3)*(s:Rat)^3=3*(s:Rat)^2-(s:Rat)+1:=by
  have rel:(p:Rat)+1=(s:Rat):=by simpa only [Rat.natCast_add,Rat.natCast_ofNat] using congrArg (fun n:Nat=>(n:Rat)) hp
  have ed:=numer p true (by omega)
  change ShellRates.rate p true*(8*((p:Rat)+1))=(p:Rat)*((p:Rat)+2)*(p:Rat) at ed
  rw [rel] at ed
  have ev:=var_normalize s p true (by omega)
  have m:=congrArg (fun t:Rat=>2*(s:Rat)*t) ev
  have pot:=congrArg (fun t:Rat=>2*(s:Rat)*t) (total_id s (by omega))
  grind
theorem down_correction(s p:Nat)(hs:4≤s)(hp:p=s+1):
    (2*ratVar s p false-3)*(s:Rat)^2*((s:Rat)+2)=9*(s:Rat)^2+23*(s:Rat)+9:=by
  have rel:(p:Rat)=(s:Rat)+1:=by simpa only [Rat.natCast_add,Rat.natCast_ofNat] using congrArg (fun n:Nat=>(n:Rat)) hp
  have ed:=numer p false (by omega)
  change ShellRates.rate p false*(8*((p:Rat)+1))=(p:Rat)*((p:Rat)+2)*((p:Rat)+2) at ed
  rw [rel] at ed
  have ev:=var_normalize s p false (by omega)
  have m:=congrArg (fun t:Rat=>2*((s:Rat)+2)*t) ev
  have pot:=congrArg (fun t:Rat=>2*((s:Rat)+2)*t) (total_id s (by omega))
  grind

theorem memory_gap(s pu pd:Nat)(hs:4≤s)(up:pu+1=s)(down:pd=s+1):
    let q:=(s:Rat)
    (ratVar s pd false-ratVar s pu true)*q^3*(q+2)=(q+1)*(3*q*(q+2)-1) ∧
      ratVar s pu true<ratVar s pd false:=by
  let x:=(s:Rat)
  have g:=congrArg (fun a:Rat=>a*(x+2)) (up_correction s pu hs up)
  have h:=congrArg (fun a:Rat=>a*x) (down_correction s pd hs down)
  change _ ∧ _
  have z:0<x:=Rat.natCast_pos.mpr (by omega)
  have ge:4≤x:=by simpa only [x,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr hs
  have eq:(ratVar s pd false-ratVar s pu true)*x^3*(x+2)=(x+1)*(3*x*(x+2)-1):=by dsimp only [x] at *;grind
  refine ⟨eq,?_⟩
  have sq:0<x*x:=Rat.mul_pos z z
  have pos:=Rat.mul_pos (show 0<x+1 by grind) (show 0<3*x*(x+2)-1 by grind)
  have cub:0<x^3:=by have p:=Rat.mul_pos sq z;grind
  apply Classical.byContradiction;intro no
  have bad:=Rat.mul_le_mul_of_nonneg_right (show ratVar s pd false-ratVar s pu true≤0 by grind)
    (Rat.le_of_lt cub)
  have no':=Rat.mul_le_mul_of_nonneg_right bad (show 0≤x+2 by grind)
  grind
#print axioms memory_gap
end LQG.Canonical.LocalMoments
