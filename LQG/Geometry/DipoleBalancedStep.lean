import LQG.Geometry.DipoleGeometricLimit
/-! Elementary uniform comparison of a balanced one-bundle recoupling
factor with repeated identical Euler survival factors. No approximating
saddle, logarithm, continuum density, or fitted parameter enters. -/
namespace LQG.Geometry.DipoleBalancedStep
open Lean.Grind Std
open LQG.Geometry.DipoleSpinSurvival LQG.Geometry.DipoleGeometricLimit

def p (n:Nat) : Rat := 1/((n+1:Nat):Rat)
def rate (n t:Nat) : Rat := ((n-t:Nat):Rat)/((n+t+1:Nat):Rat)

private theorem clear (a b:Rat) (h:0<b) : b*(a/b)=a := by
  have he:=Field.mul_inv_cancel (show b≠0 by grind);rw [Field.div_eq_mul_inv];grind
private theorem cancel {a b w:Rat} (hp:0<w) (h:w*a≤w*b) : a≤b := by
  apply Classical.byContradiction;intro hn
  have hl:=OrderedRing.mul_lt_mul_of_pos_left (show b<a by grind) hp;grind

theorem power_linear (x:Rat) (hx:0≤x) (h1:x≤1) (l:Nat) :
    0≤(1-x)^l-(1-(l:Rat)*x) ∧ (1-x)^l-(1-(l:Rat)*x)≤(l:Rat)^2*x^2 := by
  induction l with
  | zero=>simp only [Semiring.pow_zero,Semiring.natCast_zero];constructor <;> grind
  | succ l ih=>
    let E:=(1-x)^l-(1-(l:Rat)*x)
    change 0≤E ∧ E≤(l:Rat)^2*x^2 at ih
    have l0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=l)
    have x2:0≤x^2:=by have h:=OrderedRing.mul_nonneg hx hx;grind
    have he:=OrderedRing.mul_nonneg (show 0≤1-x by grind) ih.1
    have hb:=OrderedRing.mul_le_mul_of_nonneg_right (show 1-x≤1 by grind) ih.1
    have hl:=OrderedRing.mul_nonneg l0 x2
    have ez:(1-x)^(l+1)-(1-((l+1:Nat):Rat)*x)=(1-x)*E+(l:Rat)*x^2 := by
      simp only [E,Semiring.pow_succ,Semiring.natCast_succ];grind
    rw [ez];simp only [Semiring.natCast_succ];constructor <;> grind

theorem p_unit (n:Nat) : 0≤p n ∧ p n≤1 ∧ ((n+1:Nat):Rat)*p n=1 := by
  have hd:=posCast n;have he:((n+1:Nat):Rat)*p n=1:=clear _ _ hd
  have h1:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
  exact ⟨cancel hd (by rw [he];grind),cancel hd (by rw [he];simp only [Semiring.natCast_succ];grind),he⟩

theorem ratio_linear (n t:Nat) (ht:t≤n) :
    let l:=2*(t:Rat)+1;let x:=p n
    0≤rate n t ∧ rate n t≤1 ∧ 0≤rate n t-(1-l*x) ∧ rate n t-(1-l*x)≤l^2*x^2 := by
  let W:=((n+t+1:Nat):Rat)
  let l:=2*(t:Rat)+1
  let x:=p n
  have wp:0<W:=posCast _
  have hr:W*rate n t=((n-t:Nat):Rat):=clear _ _ wp
  have hz:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n-t)
  have t0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=t)
  have hw: ((n-t:Nat):Rat)≤W:=Rat.natCast_le_natCast.mpr (by omega)
  have ur:=p_unit n;change 0≤x ∧ x≤1 ∧ ((n+1:Nat):Rat)*x=1 at ur
  have s:=congrArg (fun q:Nat=>(q:Rat)) (show n-t+t=n by omega)
  have lin:W*(rate n t-(1-l*x))=l*(t:Rat)*x := by
    have en:=ur.2.2;simp only [Semiring.natCast_succ] at en
    have e:W=(n:Rat)+1+(t:Rat):=by simp only [W,Semiring.natCast_succ,Semiring.natCast_add];grind
    calc
      _=W*rate n t-W+l*(W*x) := by grind
      _= ((n-t:Nat):Rat)-W+l*(1+(t:Rat)*x) := by rw [hr,e];grind
      _=_ := by dsimp [l];simp only [Semiring.natCast_add] at s;rw [e];grind
  have pl:0≤l:=by dsimp [l];grind
  let E:=rate n t-(1-l*x)
  have ep:0≤E := by
    apply cancel wp;rw [show W*E=l*(t:Rat)*x from lin]
    have hh:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg pl t0) ur.1;grind
  have hWx:1≤W*x := by
    have ex:((n+1:Nat):Rat)≤W:=Rat.natCast_le_natCast.mpr (by omega)
    have h:=OrderedRing.mul_le_mul_of_nonneg_right ex ur.1;grind
  have hh:=OrderedRing.mul_le_mul_of_nonneg_right hWx ep
  have z1:=congrArg (fun y:Rat=>y*x) lin
  change W*E*x=_ at z1
  have x2:0≤x^2:=by have h:=OrderedRing.mul_nonneg ur.1 ur.1;grind
  have g:=OrderedRing.mul_le_mul_of_nonneg_right (show (t:Rat)≤l by dsimp [l];grind)
    (OrderedRing.mul_nonneg pl x2)
  exact ⟨cancel wp (by rw [hr];grind),cancel wp (by rw [hr];grind),ep,by change E≤_;grind⟩

/-- For one leg bundle the single true transition differs from (1-p)^(2t+1)
by at most (2t+1)^2 p² on both sides. -/
theorem error_step (n t:Nat) (ht:t≤n) :
    let z:=(1-p n)^(2*t+1)
    let E:=(2*(t:Rat)+1)^2*(p n)^2;
    -E≤rate n t-z ∧ rate n t-z≤E := by
  have h:=ratio_linear n t ht;have g:=p_unit n
  have b:=power_linear (p n) g.1 g.2.1 (2*t+1)
  simp only [Semiring.natCast_succ,Semiring.natCast_mul] at b
  dsimp only at *;constructor <;> grind

#print axioms ratio_linear
#print axioms error_step
end LQG.Geometry.DipoleBalancedStep
