import LQG.Kinematics.TrefoilRationalMoves
/-! An ordinary oriented spatial plane y=0 cuts the embedded trefoil
in six distinct physical sites. The hits are derived from the cubic
phase polynomial, not supplied as an intersection schedule. For the
real instance use h=1/2, g=sqrt(3)/2. The absence of tangencies is
verified in the companion local-variation leaf. -/
namespace LQG.Kinematics.Trefoil
universe u
open Lean.Grind
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
inductive Site where | E | NE | NW | W | SW | SE deriving DecidableEq
def pos:Site→Bool | .E | .NW | .SW=>true | _=>false
def hex (h g:R):Site→Z R
  | .E=>⟨1,0⟩ | .NE=>⟨h,g⟩ | .NW=>⟨-h,g⟩
  | .W=>⟨-1,0⟩ | .SW=>⟨-h,-g⟩ | .SE=>⟨h,-g⟩
def site (h g:R) (half:2*h=1) (root:4*g*g=3) (i:Site):Phase R:=
  ⟨hex h g i,by cases i <;> dsimp [hex,Z.norm] <;> grind⟩
private theorem square_cases (x y:R) (e:x*x=y*y):x=y ∨ x= -y:=by
  by_cases z:x=y;exact .inl z
  have i:=Field.mul_inv_cancel (a:=x-y) (fun w=>z (by grind));right;grind
theorem actual_cube (t:Phase R):(cube t).val.im=t.val.im*(4*t.val.re*t.val.re-1):=by
  have n:=t.property;dsimp [Z.norm] at n
  change ((t.val.mul t.val).mul t.val).im=_
  dsimp [Z.mul];grind
theorem label_cubes (h g:R) (half:2*h=1) (root:4*g*g=3) (i:Site):
    (cube (site h g half root i)).val=⟨if pos i then 1 else -1,0⟩:=by
  change ((hex h g i).mul (hex h g i)).mul (hex h g i)=_
  cases i <;> apply Z.ext <;> dsimp [hex,pos,Z.mul] <;> grind
theorem roots (h g:R) (half:2*h=1) (root:4*g*g=3) (t:Phase R):
    (cube t).val.im=0 ↔ ∃i:Site,t=site h g half root i:=by
  constructor
  · rw [actual_cube];intro z
    have n:=t.property;dsimp [Z.norm] at n
    by_cases b:t.val.im=0
    · rcases square_cases t.val.re 1 (by grind) with e|w
      · exact ⟨.E,Subtype.ext (Z.ext e b)⟩
      · exact ⟨.W,Subtype.ext (Z.ext w b)⟩
    · have inv:=Field.mul_inv_cancel b
      have a:t.val.re*t.val.re=h*h:=by grind
      have y:t.val.im*t.val.im=g*g:=by grind
      rcases square_cases t.val.re h a with e|e <;> rcases square_cases t.val.im g y with w|w
      · exact ⟨.NE,Subtype.ext (Z.ext e w)⟩
      · exact ⟨.SE,Subtype.ext (Z.ext e w)⟩
      · exact ⟨.NW,Subtype.ext (Z.ext e w)⟩
      · exact ⟨.SW,Subtype.ext (Z.ext e w)⟩
  · rintro ⟨i,rfl⟩;rw [label_cubes]
theorem hits_plane {l r:R} (good:Radii l r) (t:Phase R):
    (knot l r t).2.1=0 ↔ (cube t).val.im=0:=by
  change (1-(lift l r t).2.im)⁻¹*(l*(cube t).val.im)=0 ↔ _
  have d:=lift_not_pole good t;have h:=Field.mul_inv_cancel (a:=1-(lift l r t).2.im) (by grind)
  have a:=Field.mul_inv_cancel (a:=l) (by have v:=good.left;grind)
  constructor <;> intro v <;> grind
theorem actual_sites {l r:R} (good:Radii l r) (h g:R) (half:2*h=1) (root:4*g*g=3) (p:Space R):
    cut l r p=0 ∧ p.2.1=0 ↔ ∃i:Site,p=knot l r (site h g half root i):=by
  constructor
  · rintro ⟨c,a⟩
    obtain ⟨t,rfl⟩:=(exact_support good _).mp ((cut_iff ..).mp c)
    obtain ⟨i,e⟩:=(roots h g half root t).mp ((hits_plane good t).mp a)
    exact ⟨i,congrArg _ e⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(cut_iff ..).mpr ((exact_support good _).mpr ⟨_,rfl⟩),
      (hits_plane good _).mpr ((roots ..).mpr ⟨i,rfl⟩)⟩
theorem disjoint_sites {l r:R} (good:Radii l r) (h g:R) (half:2*h=1) (root:4*g*g=3)
    (i j:Site) (e:knot l r (site h g half root i)=knot l r (site h g half root j)):i=j:=by
  have u:=embedded good e
  have a:=congrArg (fun t:Phase R=>t.val.re) u
  have b:=congrArg (fun t:Phase R=>t.val.im) u
  cases i <;> cases j <;> dsimp [site,hex] at a b <;> grind
#print axioms actual_sites
#print axioms disjoint_sites
end LQG.Kinematics.Trefoil
