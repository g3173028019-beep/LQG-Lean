import LQG.Canonical.ChangingSpinThreshold
import LQG.Canonical.ChangingSpinConeReciprocity
/-! Extend the sharp real form threshold to arbitrary complex amplitudes
on the ordered binary graph sector. A complex coefficient is represented
by its real and imaginary parts. Both components of the literal
sesquilinear finite-section expectation are computed from the signed
matrix; in particular the imaginary part cancels rather than being
deleted by definition. -/
namespace LQG.Canonical.SpinForm
open Lean.Grind Std ConeHP ConePencil
variable {R X:Type}[Field R]
def normC (n:Nat)(f:V n→R×R):R:=
  pointSum n (fun p=>(f p).1^2+(f p).2^2)
abbrev rx {n:Nat}(f:V n→R×R):V n→R:=fun p=>(f p).1
abbrev ix {n:Nat}(f:V n→R×R):V n→R:=fun p=>(f p).2
def expectationC (next:X→Bool→X)(v:X→R)(a:X→Bool→R)(g:R)(n:Nat)(s:X)(f:V n→R×R):R×R:=
  let P:=pencil next (fun t=> -(g*v t)) a n s
  (pointSum n (fun p=>rx f p*(-P (rx f) p)+ix f p*(-P (ix f) p)),
   pointSum n (fun p=>ix f p*P (rx f) p-rx f p*P (ix f) p))

theorem point_total (n:Nat)(h:V n→R):pointSum n h=ConeHP.total n h:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [pointSum,ConeHP.total,ih];grind
theorem sum_sq (next:X→Bool→X)(n:Nat)(s:X)(h:V n→R):
    pointSum n (fun p=>(h p)^2)=mass next n s h:=by
  induction n generalizing s with
  | zero=>simp only [mass,pointSum,weighted,Semiring.one_mul]
  | succ n ih=>
    change (h .root)^2+_+_ = (1:R)*(h .root)^2+_+_
    rw [Semiring.one_mul]
    rw [ih (next s true) (fun p=>h (.child true p)),ih (next s false) (fun p=>h (.child false p))]
theorem norm_split (next:X→Bool→X)(n:Nat)(s:X)(f:V n→R×R):
    normC n f=mass next n s (rx f)+mass next n s (ix f):=by
  unfold normC
  rw [sum_add,←sum_sq next n s (rx f),←sum_sq next n s (ix f)]
theorem expectation_split (next:X→Bool→X)(v:X→R)(a:X→Bool→R)(g:R)(n:Nat)(s:X)(f:V n→R×R):
    expectationC next v a g n s f=
      (energy next v a g n s (rx f)+energy next v a g n s (ix f),0):=by
  apply Prod.ext
  · change pointSum n _ = _
    rw [sum_add,physical_form,physical_form]
  · change pointSum n _ = 0
    rw [point_total,total_sub]
    let P:=pencil next (fun t=> -(g*v t)) a n s
    change pair n (ix f) (P (rx f))-pair n (rx f) (P (ix f))=0
    have tr:=transpose next (fun t=> -(g*v t)) a n s (rx f) (ix f)
    rw [pair_comm n (ix f),tr];grind

variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def boundC {J:RatLift R}(Q:Roots J)(g c:R)(lower:Bool):Prop:=
  ∀n (f:V n→R×R),
    let e:=(expectationC nextT (onSite Q) (signed Q) g n 0 f).1
    if lower then c*normC n f≤e else e≤c*normC n f
theorem pure_real {J:RatLift R}(Q:Roots J)(g:R)(n:Nat)(f:V n→R):
    normC n (fun p=>(f p,0))=mass nextT n 0 f ∧
    expectationC nextT (onSite Q) (signed Q) g n 0 (fun p=>(f p,0))=(eng Q g n 0 f,0):=by
  rw [norm_split nextT n 0,expectation_split]
  change mass nextT n 0 f+weighted nextT (fun _=>1) n 0 (fun _=>0)=_ ∧
    (eng Q g n 0 f+(g*weighted nextT (onSite Q) n 0 (fun _=>0)+hopping nextT (signed Q) n 0 (fun _=>0)),0)=_
  rw [zerosW,zerosW,zerosH];simp only [Semiring.mul_zero,Semiring.add_zero,and_self]
theorem complex_below_iff {J:RatLift R}(Q:Roots J)(arch:archimedean R)(g:R):
    (∃c,boundC Q g c true) ↔ 2≤g:=by
  rw [←below_iff Q arch g]
  constructor
  · rintro ⟨c,h⟩;refine ⟨c,?_⟩;intro n f
    have l:=h n (fun p=>(f p,0));have e:=pure_real Q g n f
    simp only [ite_true,e.1,e.2] at l;exact l
  · rintro ⟨c,h⟩;refine ⟨c,?_⟩;intro n f
    have x:=h n (rx f);have y:=h n (ix f)
    dsimp only;rw [norm_split nextT n 0,expectation_split]
    change _≤eng Q g n 0 (rx f)+eng Q g n 0 (ix f);grind
theorem complex_above_iff {J:RatLift R}(Q:Roots J)(arch:archimedean R)(g:R):
    (∃c,boundC Q g c false) ↔ g≤ -2:=by
  rw [←above_iff Q arch g]
  constructor
  · rintro ⟨c,h⟩;refine ⟨c,?_⟩;intro n f
    have l:=h n (fun p=>(f p,0));have e:=pure_real Q g n f
    simp only [Bool.false_eq_true,ite_false,e.1,e.2] at l;exact l
  · rintro ⟨c,h⟩;refine ⟨c,?_⟩;intro n f
    have x:=h n (rx f);have y:=h n (ix f)
    dsimp only;rw [norm_split nextT n 0,expectation_split]
    change eng Q g n 0 (rx f)+eng Q g n 0 (ix f)≤_;grind
#print axioms expectation_split
#print axioms complex_below_iff
#print axioms complex_above_iff
end LQG.Canonical.SpinForm
