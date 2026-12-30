import LQG.Canonical.ChangingSpinWallOperator
import LQG.Canonical.ChangingSpinPhysicalUV
/-! Wall cone Green comparison at *all finite physical cutoffs*, not just
the first omitted return moments. At integer twice-spin s=2 the complete
child self-energy is exactly sixteen times that for s=1, independent of
the singular high-spin branch and independent of the depth of truncation. -/
namespace LQG.Canonical.WallTransfer
open Lean.Grind Std ConeHP
variable {R K:Type} [Field R] [CommRing K] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem map16 {A B:Type} [CommRing A] [CommRing B] (F:A→B)
    (one:F 1=1)(add:∀a b,F (a+b)=F a+F b):F 16=16:=by
  have two:F 2=2:=by rw [show (2:A)=1+1 by grind,add,one];grind
  have four:F 4=4:=by rw [show (4:A)=2+2 by grind,add,two];grind
  have eight:F 8=8:=by rw [show (8:A)=4+4 by grind,add,four];grind
  rw [show (16:A)=8+8 by grind,add,eight];grind

theorem split_self_energy (J:RatLift R)(L:Lift R K)(A:Nat→Nat→K)(n:Nat):
    let E:=selfEnergy ShellRates.next (kw L (physicalRates J)) A
    E n 2=16*E n 1 :=by
  have weight(b:Bool):kw L (physicalRates J) 2 b=16*kw L (physicalRates J) 1 b:=by
    simp only [kw,physicalRates,wall_rates,J.times,L.mul,map16 J.f J.one J.plus,map16 L.f L.one L.add]
  cases n with
  | zero=>change (0:K)=16*0;grind
  | succ n=>simp only [selfEnergy,weight,common_children];grind

/-- Complex shifted-diagonal form, Cₛ=z-dₛ. This algebraic relation has
no residual truncation error and no divisions by either Green value. -/
theorem finite_relation (J:RatLift R)(L:Lift R K)(shift:Nat→R)(y:R)(hy:0<y)(n:Nat):
    let A:=scalar L ShellRates.next shift (physicalRates J) y n
    (16+(upper L (shift 2) y-16*upper L (shift 1) y)*A 1)*A 2=A 1 :=by
  let w:=physicalRates J
  let A:=scalar L ShellRates.next shift w y
  let E:=selfEnergy ShellRates.next (kw L w) A
  have hw(s:Nat)(b:Bool):0≤w s b:=J.nn _ (Rat.le_of_lt (ShellRates.all_positive s b))
  have h: E n 2=16*E n 1:=split_self_energy J L A n
  let c₁:=upper L (shift 1) y
  let c₂:=upper L (shift 2) y
  have u:(c₁-E n 1)*A n 1=1:=schur_unit L ShellRates.next shift w y hy hw n 1
  have v:(c₂-E n 2)*A n 2=1:=schur_unit L ShellRates.next shift w y hy hw n 2
  rw [h] at v
  change (16+(c₂-16*c₁)*A n 1)*A n 2=A n 1
  calc
    _ = (16*A n 2)*(1-(c₁-E n 1)*A n 1) + A n 1*((c₂-16*E n 1)*A n 2) := by grind
    _ = _ :=by rw [u,v];grind

/-- For a real comparison energy c satisfying 15c=16d₁-d₂, the only
variable coefficient in the wall transform is −15(z−c). -/
theorem centered_relation (J:RatLift R)(L:Lift R K)(d:Nat→R)(x y c:R)
    (hc:15*c=16*d 1-d 2)(hy:0<y)(n:Nat):
    let A:=scalar L ShellRates.next (fun s=>x-d s) (physicalRates J) y n
    (16-15*(upper L x y-L.f c)*A 1)*A 2=A 1:=by
  have h:=finite_relation J L (fun s=>x-d s) y hy n
  have d15:L.f 15=15:=by
    have t:(15:R)=16-1:=by grind
    rw [t,L.sub,map16 L.f L.one L.add,L.one];grind
  have t:=congrArg L.f hc
  simp only [L.mul,L.sub,d15,map16 L.f L.one L.add] at t
  have z:upper L (x-d 2) y-16*upper L (x-d 1) y= -(15*(upper L x y-L.f c)):=by
    simp only [upper,L.sub];grind
  rw [z] at h
  let A:=scalar L ShellRates.next (fun s=>x-d s) (physicalRates J) y n
  change (16+ -(15*(upper L x y-L.f c))*A 1)*A 2=A 1 at h
  change (16-15*(upper L x y-L.f c)*A 1)*A 2=A 1
  rw [←h];grind
#print axioms split_self_energy
#print axioms finite_relation
#print axioms centered_relation
end LQG.Canonical.WallTransfer
