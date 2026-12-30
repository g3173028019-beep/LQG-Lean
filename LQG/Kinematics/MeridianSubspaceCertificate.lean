import LQG.Kinematics.AnalyticMeridianSymmetries
/-! Five probes rigidly certify the spatial linear stabilizer of the two
orthogonal great circles. This first step proves the key geometry: for an
ambient surjective linear map sending the x,y,z unit vectors and one
nondegenerate meridian point from each circle to their union, the shared
polar axis cannot tilt; both horizontal axes remain horizontal. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open Lean.Grind
variable {R:Type u} [Field R]
def dot3 (p q:Point R):R:=p.1*q.1+p.2.1*q.2.1+p.2.2*q.2.2
def onGraph (p:Point R):Prop:=p.1*p.2.1=0 ∧ dot3 p p=1
def linear (X Y Z:Point R) (a:Point R):Point R:=
  (a.1*X.1+a.2.1*Y.1+a.2.2*Z.1,
   a.1*X.2.1+a.2.1*Y.2.1+a.2.2*Z.2.1,a.1*X.2.2+a.2.1*Y.2.2+a.2.2*Z.2.2)
def blend (a b:R) (p q:Point R):Point R:=
  (a*p.1+b*q.1,a*p.2.1+b*q.2.1,a*p.2.2+b*q.2.2)
def Surj (X Y Z:Point R):Prop:=∀p,∃q,linear X Y Z q=p
structure Five (a b:R) (X Y Z:Point R):Prop where
  ex:onGraph X
  ey:onGraph Y
  ez:onGraph Z
  meridianX:onGraph (blend a b X Z)
  meridianY:onGraph (blend a b Y Z)

private theorem mixed_probe (a b:R) (nz:a*b≠0) (n:a*a+b*b=1) {p q:Point R}
    (hp:onGraph p) (hq:onGraph q) (m:onGraph (blend a b p q)):
    p.1*q.2.1+p.2.1*q.1=0 ∧ 2*(dot3 p q)=0:=by
  obtain ⟨pu,pn⟩:=hp;obtain ⟨qu,qn⟩:=hq;obtain ⟨mu,mn⟩:=m
  have inv:=Field.mul_inv_cancel nz;dsimp only [blend,dot3] at *;constructor <;> grind
private theorem missing_y (one:(1:R)≠0) {X Y Z:Point R} (surj:Surj X Y Z):
    ¬(X.2.1=0 ∧ Y.2.1=0 ∧ Z.2.1=0):=by
  rintro ⟨x,y,z⟩;obtain ⟨p,e⟩:=surj (0,1,0);have h:=congrArg (fun q:Point R=>q.2.1) e
  dsimp [linear] at h;grind
private theorem missing_x (one:(1:R)≠0) {X Y Z:Point R} (surj:Surj X Y Z):
    ¬(X.1=0 ∧ Y.1=0 ∧ Z.1=0):=by
  rintro ⟨x,y,z⟩;obtain ⟨p,e⟩:=surj (1,0,0);have h:=congrArg Prod.fst e
  dsimp [linear] at h;grind
theorem no_tilt (one:(1:R)≠0) (two:(2:R)≠0) {a b:R} (nz:a*b≠0) (n:a*a+b*b=1)
    {X Y Z:Point R} (surj:Surj X Y Z) (h:Five a b X Y Z):
    Z.1=0 ∧ Z.2.1=0 ∧ X.2.2=0 ∧ Y.2.2=0:=by
  obtain ⟨xz,dx⟩:=mixed_probe a b nz n h.ex h.ez h.meridianX
  obtain ⟨yz,dy⟩:=mixed_probe a b nz n h.ey h.ez h.meridianY
  obtain ⟨zaxis,zn⟩:=h.ez
  have zx:Z.1=0:=by
    apply Classical.byContradiction;intro bad
    have iv:=Field.mul_inv_cancel bad
    apply missing_y one surj;exact ⟨by grind,by grind,by grind⟩
  have zy:Z.2.1=0:=by
    apply Classical.byContradiction;intro bad
    have iv:=Field.mul_inv_cancel bad
    apply missing_x one surj;exact ⟨by grind,by grind,by grind⟩
  have inv:=Field.mul_inv_cancel two
  dsimp only [dot3] at zn dx dy
  refine ⟨zx,zy,?_,?_⟩ <;> grind

theorem domain_five [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    {X Y Z:Point R} (f:∀t,onGraph t→onGraph (linear X Y Z t)):
    Five (3*(5:R)⁻¹) (4*(5:R)⁻¹) X Y Z:=by
  have iv:=Field.mul_inv_cancel (show (5:R)≠0 by grind)
  have ex:=f (1,0,0) (by constructor <;> dsimp [dot3] <;> grind)
  have ey:=f (0,1,0) (by constructor <;> dsimp [dot3] <;> grind)
  have ez:=f (0,0,1) (by constructor <;> dsimp [dot3] <;> grind)
  have x:=f (3*(5:R)⁻¹,0,4*(5:R)⁻¹) (by constructor <;> dsimp [dot3] <;> grind)
  have y:=f (0,3*(5:R)⁻¹,4*(5:R)⁻¹) (by constructor <;> dsimp [dot3] <;> grind)
  constructor
  all_goals dsimp [linear,onGraph,dot3,blend] at *;constructor <;> grind
#print axioms no_tilt
#print axioms domain_five
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
