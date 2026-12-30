import LQG.Kinematics.PlanarArmEmbeddings
/-! Two orthogonal great circles on the unit sphere in spatial three-space.
Their four analytic meridians form a second two-vertex graph. Unlike
assuming a combinatorial automorphism, every allowed swap of the two
supports and each independent sign within them is realized by a single
explicit ambient linear isometry. Endpoint exchange is independent.
The 16 maps include ambient orientation-reversing diffeomorphisms. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open Lean.Grind
abbrev Point (R:Type u):=R×R×R
abbrev Arm:=Bool×Bool
variable {R:Type u} [Field R]
def radial (s:R):R:=(1-s*s)*(1+s*s)⁻¹
def height (s:R):R:=2*s*(1+s*s)⁻¹
def pm (sign:Bool) (v:R):R:=if sign then -v else v
def path (i:Arm) (s:R):Point R:=
  if i.1 then (0,pm i.2 (radial s),height s) else (pm i.2 (radial s),0,height s)
structure Symmetry where
  swap:Bool
  flip:Bool→Bool
  ends:Bool
def onArm (a:Symmetry) (i:Arm):Arm:=(i.1.xor a.swap,i.2.xor (a.flip i.1))
def ambient (a:Symmetry) (p:Point R):Point R:=
  let x:=pm (a.flip false) p.1
  let y:=pm (a.flip true) p.2.1
  if a.swap then (y,x,pm a.ends p.2.2) else (x,y,pm a.ends p.2.2)
theorem pm_comp (p q:Bool) (t:R):pm p (pm q t)=pm (q.xor p) t:=by cases p <;> cases q <;> dsimp [pm] <;> grind
theorem pm_zero (p:Bool):pm p (0:R)=0:=by cases p <;> dsimp [pm] <;> grind
theorem even_rad (o:Bool) (s:R):radial (pm o s)=radial s:=by
  cases o <;> dsimp [pm,radial];rw [show (-s)*(-s)=s*s by grind]
theorem odd_height (o:Bool) (s:R):height (pm o s)=pm o (height s):=by
  cases o <;> dsimp [pm,height];rw [show (-s)*(-s)=s*s by grind];grind
theorem moves_true_path (a:Symmetry) (i:Arm) (s:R):
    ambient a (path i s)=path (onArm a i) (pm a.ends s):=by
  obtain ⟨swap,f,e⟩:=a
  obtain ⟨axis,side⟩:=i
  cases swap <;> cases axis <;> dsimp only [path,ambient,onArm]
  all_goals simp only [Bool.false_eq_true,ite_false,ite_true,pm_zero,pm_comp,even_rad,odd_height,
    Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false]

def compose (a b:Symmetry):Symmetry:=
  ⟨b.swap.xor a.swap,fun axis=>(b.flip axis).xor (a.flip (axis.xor b.swap)),b.ends.xor a.ends⟩
def inverse (a:Symmetry):Symmetry:=⟨a.swap,fun axis=>a.flip (axis.xor a.swap),a.ends⟩
theorem spatial_comp (a b:Symmetry) (p:Point R):ambient a (ambient b p)=ambient (compose a b) p:=by
  obtain ⟨s,f,v⟩:=a;obtain ⟨t,g,w⟩:=b
  cases s <;> cases t <;> dsimp only [ambient,compose]
  all_goals simp only [Bool.false_eq_true,ite_false,ite_true,pm_comp,Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true]
theorem spatial_inverse (a:Symmetry) (p:Point R):ambient (inverse a) (ambient a p)=p:=by
  obtain ⟨s,f,e⟩:=a;obtain ⟨x,y,z⟩:=p
  cases s <;> cases e <;> simp [inverse,ambient,pm_comp,pm] <;>
    cases f false <;> cases f true <;> simp [*] <;> grind
section Order
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem dpos (s:R):0<1+s*s:=by have v:=OrderedRing.sq_nonneg (a:=s);grind
theorem dunit (s:R):(1+s*s)*(1+s*s)⁻¹=1:=
  Field.mul_inv_cancel (fun e=>by have p:=dpos s;rw [e] at p;grind)
theorem in_sphere (i:Arm) (s:R):
    (path i s).1*(path i s).1+(path i s).2.1*(path i s).2.1+(path i s).2.2*(path i s).2.2=1:=by
  obtain ⟨a,b⟩:=i;have d:=dunit s
  cases a <;> cases b <;> dsimp [path,pm,radial,height] <;> grind
theorem poles (i:Arm):path i (1:R)=(0,0,1) ∧ path i (-(1:R))=(0,0,-1):=by
  obtain ⟨a,b⟩:=i;have d:=dunit (1:R);have dd:=dunit (-(1:R))
  cases a <;> cases b <;> dsimp [path,pm,radial,height] <;> constructor <;> apply Prod.ext <;>
    first | apply Prod.ext <;> dsimp <;> grind | dsimp <;> grind
theorem has_radial (s:R) (h:s*s<1):0<radial s:=
  OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr (dpos s))
theorem different_open {i j:Arm} (ij:i≠j) {s t:R} (hs:s*s<1) (ht:t*t<1):path i s≠path j t:=by
  obtain ⟨a,b⟩:=i;obtain ⟨c,d⟩:=j
  intro h;have x:=congrArg Prod.fst h;have y:=congrArg (fun p:Point R=>p.2.1) h
  have ps:=has_radial s hs;have pt:=has_radial t ht
  cases a <;> cases b <;> cases c <;> cases d <;> dsimp [path,pm] at * <;> grind
private theorem selector (s:R):height s=s*(1+radial s):=by have u:=dunit s;dsimp [height,radial];grind
theorem embedding (i:Arm) {s t:R} (e:path i s=path i t):s=t:=by
  obtain ⟨a,b⟩:=i;have x:=congrArg Prod.fst e;have y:=congrArg (fun p:Point R=>p.2.1) e
  have z:=congrArg (fun p:Point R=>p.2.2) e
  have r:radial s=radial t:=by cases a <;> cases b <;> dsimp [path,pm] at * <;> grind
  have h:height s=height t:=by cases a <;> exact z
  have st:=selector s;have tt:=selector t
  have inv:(1+radial s)*(1+s*s)=2:=by have d:=dunit s;unfold radial;grind
  rw [←h,←r] at tt;grind
end Order
#print axioms moves_true_path
#print axioms spatial_inverse
#print axioms different_open
#print axioms embedding
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
