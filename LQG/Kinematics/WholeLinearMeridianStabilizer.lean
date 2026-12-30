import LQG.Kinematics.MeridianSubspaceCertificate
import LQG.Kinematics.MeridianResidualWilsonProjector
/-! This closes the upper bound, not just a collection of examples: the
entire invertible LINEAR spatial stabilizer of the graph is precisely
the signed horizontal permutations and independent polar sign. Five test
vertices suffice to recognize it. This theorem is not an assertion that
every analytic diffeomorphism stabilizing the graph is linear off it. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open Lean.Grind
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def horiz (y neg:Bool):Point R:=if y then (0,pm neg 1,0) else (pm neg 1,0,0)
private theorem zero_or (x y:R) (e:x*y=0):x=0 ∨ y=0:=by
  by_cases h:x=0;exact .inl h
  have inv:=Field.mul_inv_cancel h;right;grind
private theorem sign_of_unit {c:R} (eq:c*c=1):∃b:Bool,c=pm b 1:=by
  obtain low|high:=zero_or (c-1) (c+1) (by grind)
  · exact ⟨false,by change c=1;grind⟩
  · exact ⟨true,by change c= -1;grind⟩
private theorem horizontal {p:Point R} (h:onGraph p) (flat:p.2.2=0):∃y neg,p=horiz y neg:=by
  obtain ⟨x,y,z⟩:=p
  obtain ⟨cross,n⟩:=h
  dsimp [dot3] at *;rcases zero_or x y cross with eq|eq
  · obtain ⟨neg,s⟩:=sign_of_unit (c:=y) (by grind)
    refine ⟨true,neg,?_⟩;change (x,y,z)=(0,pm neg 1,0);rw [eq,s,flat]
  · obtain ⟨neg,s⟩:=sign_of_unit (c:=x) (by grind)
    refine ⟨false,neg,?_⟩;dsimp [horiz];rw [eq,s,flat]

theorem five_suffice {X Y Z:Point R} (surj:Surj X Y Z)
    (H:Five (3*(5:R)⁻¹) (4*(5:R)⁻¹) X Y Z):∃k:Symmetry,linear X Y Z=ambient k:=by
  have iv:=Field.mul_inv_cancel (show (5:R)≠0 by grind)
  obtain ⟨z0,z1,x0,y0⟩:=no_tilt (by grind) (by grind) (by grind) (by grind) surj H
  have zn:=H.ez.2
  obtain ⟨v,e⟩:=sign_of_unit (c:=Z.2.2) (by dsimp [dot3] at zn;grind)
  have eqZ:Z=(0,0,pm v 1):=by
    have pairEq {a b:Point R} (h:a.1=b.1) (i:a.2.1=b.2.1) (j:a.2.2=b.2.2):a=b:=Prod.ext h (Prod.ext i j)
    exact pairEq z0 z1 e
  obtain ⟨x,s,hx⟩:=horizontal H.ex x0
  obtain ⟨y,t,hy⟩:=horizontal H.ey y0
  have sep:x≠y:=by
    intro fake;subst y
    cases x with
    | true=>
      obtain ⟨k,p⟩:=surj (1,0,0)
      have n:=congrArg Prod.fst p;rw [hx,hy,eqZ] at n;dsimp [linear,horiz] at n;grind
    | false=>
      obtain ⟨k,p⟩:=surj (0,1,0)
      have n:=congrArg (fun q:Point R=>q.2.1) p;rw [hx,hy,eqZ] at n;dsimp [linear,horiz] at n;grind
  have yx:y= !x:=by cases x <;> cases y <;> grind
  rw [yx] at hy
  refine ⟨make x s t v,?_⟩;funext p
  rw [hx,hy,eqZ]
  obtain ⟨a,b,c⟩:=p
  cases x <;> cases s <;> cases t <;> cases v <;> dsimp [make,ambient,horiz,linear,pm] <;>
    apply Prod.ext <;> first | apply Prod.ext <;> dsimp <;> grind | dsimp <;> grind
theorem entire_linear {X Y Z:Point R} (surj:Surj X Y Z) :
    (∀t,onGraph t→onGraph (linear X Y Z t)) ↔ ∃a:Symmetry,linear X Y Z=ambient a:=by
  constructor
  · intro h;exact five_suffice surj (domain_five h)
  · rintro ⟨a,rfl'⟩;intro p hp;rw [rfl'];obtain ⟨xx,yy⟩:=hp
    obtain ⟨s,f,e⟩:=a
    cases s <;> cases fx:f false <;> cases fy:f true <;> cases e <;>
      dsimp [ambient,pm,onGraph,dot3] at * <;> simp only [fx,fy,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> grind
#print axioms five_suffice
#print axioms entire_linear
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
