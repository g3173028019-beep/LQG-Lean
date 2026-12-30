import LQG.Geometry.HusimiAngularInterpolation
/-! Finite division by XY−t of the true spin-coherent diagonal symbol,
bounded by m in EACH complex variable. Polynomial operations and the
circle remainder are constructed explicitly, without a UFD hypothesis. -/
namespace LQG.Geometry.HusimiConicDivision
open Lean.Grind Std LQG.Geometry.HusimiAngularInterpolation
variable {R:Type} [Field R]
abbrev Biv (R:Type):=R→R→R
inductive Bound (h:Nat) : Biv R→Prop
 | mon (a b:Nat) (ha:a≤h) (hb:b≤h) : Bound h (fun x y=>x^a*y^b)
 | lin (a b:R) {f g:Biv R} : Bound h f→Bound h g→Bound h (fun x y=>a*f x y+b*g x y)
theorem bound_zero (h:Nat):Bound (R:=R) h (fun _ _=>0) := by
 have b:=Bound.mon (R:=R) 0 0 (Nat.zero_le h) (Nat.zero_le h)
 have H:=Bound.lin (0:R) 0 b b
 have E:(fun x y:R=>0*(x^0*y^0)+0*(x^0*y^0))=fun _ _=>0:=by funext x y;grind
 rw [E] at H;exact H

theorem sigma_linear (n:Nat) (a b:R) (f g:Nat→R):
 sigma n (fun j=>a*f j+b*g j)=a*sigma n f+b*sigma n g := by
 induction n with
 | zero=>simp [sigma];grind
 | succ n ih=>rw [sigma_succ,sigma_succ,sigma_succ,ih];grind

theorem angular_linear (h:Nat) (a b:R) (f g:Nat→R) (x y:R):
 angular h (fun j=>a*f j+b*g j) x y=a*angular h f x y+b*angular h g x y := by
 unfold angular
 rw [←sigma_linear];apply sigma_eq;intro _ _;grind

theorem sigma_single (n i:Nat) (z:R):sigma n (fun j=>if j=i then z else 0)=if i<n then z else 0 := by
 induction n with
 | zero=>simp [sigma]
 | succ n ih=>
   rw [sigma_succ,ih];by_cases a:i=n
   · subst i;simp;grind
   · by_cases b:i<n
     · simp [b,show i<n+1 by omega,Ne.symm a];grind
     · simp [b,show ¬i<n+1 by omega,Ne.symm a];grind

def basis (i j:Nat):R:=if j=i then 1 else 0
theorem select (h i:Nat) (hi:i≤2*h) (x y:R):
 angular h (basis i) x y=mode h i x y := by
 unfold angular
 have e:=sigma_eq (2*h+1) (fun j=>basis (R:=R) i j*mode h j x y)
   (fun j=>if j=i then mode h i x y else 0) (by
     intro j _;by_cases a:j=i <;> simp [basis,a] <;> grind)
 rw [e,sigma_single,ite_eq_left (by omega)]

def Divide (h:Nat) (t:R) (f:Biv R):Prop:=
 ∃c:Nat→R,∃q:Biv R,Bound (h-1) q ∧ ∀x y,f x y=angular h c x y+(x*y-t)*q x y

theorem linear_div (h:Nat) (t a b:R) {f g:Biv R} (hf:Divide h t f) (hg:Divide h t g):
 Divide h t (fun x y=>a*f x y+b*g x y) := by
 obtain ⟨c,q,bq,v⟩:=hf;obtain ⟨d,r,br,u⟩:=hg
 refine ⟨(fun j=>a*c j+b*d j),(fun x y=>a*q x y+b*r x y),Bound.lin _ _ bq br,?_⟩
 intro x y;dsimp only;rw [v x y,u x y,angular_linear];grind

theorem mon_div (h:Nat) (t:R) (a b:Nat) (ha:a≤h) (hb:b≤h):
 Divide h t (fun x y=>x^a*y^b) := by
 induction a generalizing b with
 | zero=>
   refine ⟨basis (h-b),(fun _ _=>0),bound_zero _,?_⟩
   intro x y;rw [select _ _ (by omega)]
   simp only [mode,ite_eq_left (show h-b≤h by omega),show h-(h-b)=b by omega,Semiring.pow_zero];grind
 | succ a ih=>
   cases b with
   | zero=>
     refine ⟨basis (h+(a+1)),(fun _ _=>0),bound_zero _,?_⟩
     intro x y;rw [select _ _ (by omega)]
     simp only [mode,ite_eq_right (show ¬h+(a+1)≤h by omega),show h+(a+1)-h=a+1 by omega,Semiring.pow_zero];grind
   | succ b=>
     obtain ⟨c,q,bq,z⟩:=ih b (by omega) (by omega)
     have mm:=Bound.mon (R:=R) a b (show a≤h-1 by omega) (show b≤h-1 by omega)
     refine ⟨fun j=>t*c j+0*c j,(fun x y=>1*(x^a*y^b)+t*q x y),Bound.lin 1 t mm bq,?_⟩
     intro x y;rw [angular_linear]
     have Z:=z x y;change x^a*y^b=angular h c x y+(x*y-t)*q x y at Z
     dsimp only;rw [Semiring.pow_succ,Semiring.pow_succ]
     calc _=t*(x^a*y^b)+(x*y-t)*(x^a*y^b):=by grind
          _=_:=by rw [Z];grind

theorem split (h:Nat) (t:R) {f:Biv R} (H:Bound h f):Divide h t f := by
 induction H with
 | mon a b ha hb=>exact mon_div h t a b ha hb
 | lin a b _ _ h g=>exact linear_div _ _ _ _ h g

theorem zero_degree {f:Biv R} (h:Bound 0 f):∀x y z w:R,f x y=f z w := by
 induction h with
 | mon a b ha hb=>
   have e:a=0:=by omega
   have k:b=0:=by omega
   rw [e,k];intro x y z w;simp only [Semiring.pow_zero]
 | lin a b _ _ p q=>intro x y z w;dsimp only;rw [p x y z w,q x y z w]
#print axioms split
end LQG.Geometry.HusimiConicDivision
