import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.GlobalAreaColor
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
def sheet (u a b A s c:R):R:=A+(u-a)*s+c*(u-a)*(u-b)
def wiggle (u a b h k:R):R:=h*(u-b)^2+k*(u-a)^2
theorem hit (a b A B s c:R) (h:(b-a)*s=B-A):sheet a a b A s c=A ∧ sheet b a b A s c=B:=by simp only [sheet];constructor <;> grind
theorem set_sides (a b h k:R):wiggle a a b h k=h*(a-b)^2 ∧ wiggle b a b h k=k*(b-a)^2:=by simp only [wiggle];constructor <;> grind
theorem dual (u v w x t:V R):dot u (cross v w)*dot t x=dot u x*dot t (cross v w)+dot v x*dot t (cross w u)+dot w x*dot t (cross u v):=by simp only [dot,cross];grind
def signs {E:Type} (s:E→Bool):List E→Bool | []=>false | a::t=>Bool.xor (s a) (signs s t)
theorem joined {E:Type} (s:E→Bool)(l m:List E):signs s (l++m)=Bool.xor (signs s l) (signs s m):=by
 induction l with
 | nil => change signs s m=Bool.xor false (signs s m);cases signs s m <;> rfl
 | cons a l ih =>
  change Bool.xor (s a) (signs s (l++m))=Bool.xor (Bool.xor (s a) (signs s l)) (signs s m)
  rw[ih];cases s a <;> cases signs s l <;> cases signs s m <;> rfl
def collect {E:Type}:List (List E)→List E | []=>[] | f::r=>f++collect r
theorem filled {E:Type}(s:E→Bool)(fs:List (List E))(h:∀f∈fs,signs s f=false):signs s (collect fs)=false:=by
 induction fs with
 | nil => rfl
 | cons f fs ih =>
  change signs s (f++collect fs)=false
  rw[joined,h f (.head _),ih (fun g hg=>h g (.tail _ hg))];rfl
#print axioms set_sides
#print axioms filled
end LQG.Geometry.GlobalAreaColor
