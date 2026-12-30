import LQG.Geometry.DipoleMeasuredTail
/-! Quantitative control of a single survival step when the incoming
spins and the two cut populations scale together. Algebra over exact
rationals avoids all assumptions about a continuum limit. -/
namespace LQG.Geometry.DipoleScalingFactors
open Lean.Grind Std
open LQG.Geometry.DipoleSpinSurvival

def share (A D:Nat) : Rat := (A:Rat)/((A+D:Nat):Rat)
def ratio (A D n u:Nat) : Rat := ((A*n-u:Nat):Rat)/((A*n+D*n+u+1:Nat):Rat)
def rho (A B D:Nat) : Rat := share A D*share B D

private theorem cancel_le {x y c:Rat} (hc:0<c) (h:c*x≤c*y) : x≤y := by
  apply Classical.byContradiction;intro hn
  have hh:y<x:=by grind
  have hz:=OrderedRing.mul_lt_mul_of_pos_left hh hc;grind

private theorem inv_clear (x c:Rat) (hc:0<c) : c*(x/c)=x := by
  have nz:c≠0:=by grind
  have hi:=Field.mul_inv_cancel nz
  rw [Field.div_eq_mul_inv];grind

theorem share_props (A D:Nat) (hA:0<A) :
    ((A+D:Nat):Rat)*share A D=(A:Rat) ∧ 0≤share A D ∧ share A D≤1 := by
  let c:=((A+D:Nat):Rat)
  have hc:0<c:=by have h:=Rat.natCast_lt_natCast.mpr (show 0<A+D by omega);dsimp [c];grind
  have he:c*share A D=(A:Rat):=inv_clear _ _ hc
  have h1:=OrderedRing.natCast_nonneg (R:=Rat) (a:=A)
  have h2:=Rat.natCast_le_natCast.mpr (show A≤A+D by omega)
  refine ⟨he,cancel_le hc ?_,cancel_le hc ?_⟩ <;> rw [he] <;> dsimp [c] <;> grind

theorem ratio_props (A D n u:Nat) (hA:0<A) (hu:u≤A*n) :
    0≤ratio A D n u ∧ ratio A D n u≤share A D ∧
    (n:Rat)*(share A D-ratio A D n u)≤2*(u:Rat)+1 := by
  let W:=((A*n+D*n+u+1:Nat):Rat)
  have hW:0<W:=posCast _
  have hstep:W*ratio A D n u=((A*n-u:Nat):Rat):=inv_clear _ _ hW
  have hn0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=A*n-u)
  have hq:0≤ratio A D n u:=cancel_le hW (by rw [hstep];grind)
  have hα:=share_props A D hA
  have hc:=congrArg (fun x:Nat=>(x:Rat)) (show (A*n-u)+u=A*n by omega)
  simp only [Semiring.natCast_add,Semiring.natCast_mul] at hc
  have hu0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=u)
  have hK:W*(share A D-ratio A D n u)=((u:Rat)+1)*share A D+(u:Rat) := by
    have E:W*((share A D):Rat)=((A+D:Nat):Rat)*share A D*(n:Rat)+((u:Rat)+1)*share A D := by
      simp only [W,Semiring.natCast_add,Semiring.natCast_mul,Semiring.natCast_one];grind
    calc
      _=W*share A D-W*ratio A D n u := by grind
      _=_ := by rw [E,hα.1,hstep];grind
  have hu1:0≤(u:Rat)+1:=by grind
  have lo:=OrderedRing.mul_nonneg hu1 hα.2.1
  have hi:=OrderedRing.mul_le_mul_of_nonneg_left hα.2.2 hu1
  have hs:ratio A D n u≤share A D := cancel_le hW (by grind)
  have h1:n≤A*n:=by have h:=Nat.mul_le_mul_right n (show 1≤A by omega);simpa using h
  have h2:(n:Rat)≤W:=Rat.natCast_le_natCast.mpr (by omega)
  have hh:=OrderedRing.mul_le_mul_of_nonneg_right h2 (show 0≤share A D-ratio A D n u by grind)
  exact ⟨hq,hs,by grind⟩

theorem survival_step (A B D n u:Nat) : surv (A*n) (B*n) (D*n) (u+1)=
    surv (A*n) (B*n) (D*n) u*(ratio A D n u*ratio B D n u) := by
  simp only [surv,ratio,Field.div_eq_mul_inv,Field.inv_mul];grind

theorem rho_unit (A B D:Nat) (hA:0<A) (hB:0<B) : 0≤rho A B D ∧ rho A B D≤1 := by
  have x:=share_props A D hA;have y:=share_props B D hB
  have he:=OrderedRing.mul_le_mul_of_nonneg_left y.2.2 x.2.1
  exact ⟨OrderedRing.mul_nonneg x.2.1 y.2.1,by unfold rho;grind⟩

theorem rate_error (A B D n u:Nat) (hA:0<A) (hB:0<B) (hu:u≤min (A*n) (B*n)) :
    let g:=ratio A D n u*ratio B D n u
    0≤rho A B D-g ∧ (n:Rat)*(rho A B D-g)≤2*(2*(u:Rat)+1) := by
  let α:=share A D;let β:=share B D;let x:=ratio A D n u;let y:=ratio B D n u
  have ha:=share_props A D hA;have hb:=share_props B D hB
  have hx:=ratio_props A D n u hA (by omega);have hy:=ratio_props B D n u hB (by omega)
  change 0≤x ∧ x≤α ∧ _ at hx;change 0≤y ∧ y≤β ∧ _ at hy
  change _ ∧ 0≤α ∧ α≤1 at ha;change _ ∧ 0≤β ∧ β≤1 at hb
  have n0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
  have p:0≤α-x:=by grind
  have q:0≤β-y:=by grind
  have lo1:=OrderedRing.mul_nonneg p hb.2.1;have lo2:=OrderedRing.mul_nonneg hx.1 q
  have up1:=OrderedRing.mul_le_mul_of_nonneg_left hb.2.2 (OrderedRing.mul_nonneg n0 p)
  have up2:=OrderedRing.mul_le_mul_of_nonneg_right (show x≤1 by grind) (OrderedRing.mul_nonneg n0 q)
  change 0≤α*β-x*y ∧ (n:Rat)*(α*β-x*y)≤_
  have hx2:(n:Rat)*(α-x)≤2*(u:Rat)+1:=hx.2.2
  have hy2:(n:Rat)*(β-y)≤2*(u:Rat)+1:=hy.2.2
  constructor <;> grind

#print axioms ratio_props
#print axioms rate_error
end LQG.Geometry.DipoleScalingFactors
