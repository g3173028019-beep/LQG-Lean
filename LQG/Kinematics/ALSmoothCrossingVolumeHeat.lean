import LQG.Kinematics.ALGaussBridgeConsistency
/-! A genuine six-valent spin-half cross of three smooth
through-lines. In the all-line-singlet sector the natural
analytic-germ Laplacian vanishes but the AL volume is sharply
NONZERO. The signed triple and line heat span an exact two-state
block. Magnetic coordinate actions are derived from the actual
SU2 left and right holonomy matrices. -/
namespace LQG.Kinematics.CrossingVolumeHeat
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.RankTwoElectric (gen)
open LQG.Kinematics.BarbellRigidity (X Y Z qadd)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def kick (n:V R)(u:Q R):Q R:=qadd ((gen n).prod u) (u.prod (gen n))
theorem true_kick (n:V R)(u:Q R):
 (kick n u).s= -(n.dot u.v) ∧ (kick n u).v=V.scale u.s n:=by
 constructor
 · dsimp [kick,qadd,gen,Q.prod,V.scale,V.dot];grind
 · apply V.ext <;>dsimp [kick,qadd,gen,Q.prod,V.plus,V.scale,V.cross] <;>grind
def easy (n:V R)(u:Q R):Q R:=⟨-(n.dot u.v),V.scale u.s n⟩
theorem realize (n:V R)(u:Q R):kick n u=easy n u:=by
 have h:=true_kick n u
 apply Q.ext h.1 (congrArg V.x h.2) (congrArg V.y h.2) (congrArg V.z h.2)
abbrev F (R:Type)[Field R]:=Q R→Q R→Q R→R
def S:F R:=fun u v w=>u.s*v.s*w.s
def A:F R:=fun u v w=>V.vol u.v v.v w.v
def TR (f:F R)(u v w:Q R):R:=
 f (kick X u) (kick Y v) (kick Z w)+f (kick Y u) (kick Z v) (kick X w)+
 f (kick Z u) (kick X v) (kick Y w)-f (kick X u) (kick Z v) (kick Y w)-
 f (kick Y u) (kick X v) (kick Z w)-f (kick Z u) (kick Y v) (kick X w)
theorem oriented_mixed_wilson (u v w:Q R):
 ((u.prod v).prod w).tr-((u.prod w).prod v).tr= -4*A u v w:=by
 dsimp [Q.prod,Q.tr,V.cross,V.vol,V.dot,V.scale,V.plus,A];grind
theorem crossing_singlet (u v w:Q R):TR S u v w= -A u v w:=by
 simp only [TR,realize];dsimp [easy,S,A,X,Y,Z,V.dot,V.vol,V.cross];grind
theorem crossing_triplet (u v w:Q R):TR A u v w=6*S u v w:=by
 simp only [TR,realize];dsimp [easy,V.scale,A,S,X,Y,Z,V.vol,V.cross,V.dot];grind
def conjugateSecond (u:Q R):Q R:=⟨0, V.scale (-2) u.v⟩
def heat (f:F R)(u v w:Q R):R:=
 -(f (conjugateSecond u) v w+f u (conjugateSecond v) w+f u v (conjugateSecond w))
theorem natural_vacuum (u v w:Q R):heat S u v w=0:=by dsimp [heat,S,conjugateSecond];grind
theorem natural_six (u v w:Q R):heat A u v w=6*A u v w:=by
 dsimp [heat,A,conjugateSecond,V.scale,V.vol,V.dot,V.cross];grind
/-- The physical signed triple carries the factor i=(-i)³
relative to the real trilinear derivative, hence T²=6I on
both selected states (not just on its expectation value). -/
theorem singlet_square (u v w:Q R):
 -(TR (TR S) u v w)=6*S u v w:=by
 have eq:(TR S:F R)=fun a b c=> -A a b c:=by funext a b c;exact crossing_singlet a b c
 rw [eq]
 have lin:TR (fun a b c=> -A a b c) u v w= -TR A u v w:=by dsimp only [TR];grind
 rw [lin,crossing_triplet];grind
theorem triplet_square (u v w:Q R):
 -(TR (TR A) u v w)=6*A u v w:=by
 have eq:(TR A:F R)=fun a b c=> 6*S a b c:=by funext a b c;exact crossing_triplet a b c
 rw [eq]
 have lin:TR (fun a b c=> 6*S a b c) u v w= 6*TR S u v w:=by dsimp only [TR];grind
 rw [lin,crossing_singlet];grind
#print axioms singlet_square
#print axioms triplet_square
#print axioms true_kick
#print axioms oriented_mixed_wilson
#print axioms crossing_singlet
#print axioms crossing_triplet
#print axioms natural_six
end LQG.Kinematics.CrossingVolumeHeat
