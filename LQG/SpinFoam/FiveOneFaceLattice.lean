import Std
namespace LQG.SpinFoam.FiveOneFaceLattice
open Lean.Grind Std
structure Spokes where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
structure Rim where
  ab : Bool
  ac : Bool
  ad : Bool
  bc : Bool
  bd : Bool
  cd : Bool
structure Faces where
  abc : Bool
  abd : Bool
  acd : Bool
  bcd : Bool
def twist (q : Spokes) (r : Rim) : Rim :=
  ⟨(q.a^^q.b)^^r.ab,(q.a^^q.c)^^r.ac,(q.a^^q.d)^^r.ad,
   (q.b^^q.c)^^r.bc,(q.b^^q.d)^^r.bd,(q.c^^q.d)^^r.cd⟩
def triangles (r : Rim) : Faces :=
  ⟨(r.ab^^r.ac)^^r.bc,(r.ab^^r.ad)^^r.bd,(r.ac^^r.ad)^^r.cd,(r.bc^^r.bd)^^r.cd⟩
private theorem cancelBit (a b : Bool) : a^^(a^^b)=b := by cases a <;> cases b <;> rfl
private theorem triBit (a b c x y z : Bool) :
    ((((a^^b)^^x)^^((a^^c)^^y))^^((b^^c)^^z))=((x^^y)^^z) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl
theorem twist_invol (q : Spokes) (r : Rim) : twist q (twist q r)=r := by
  rcases q with ⟨a,b,c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases r <;> simp [twist]
theorem face_invariant (q : Spokes) (r : Rim) : triangles (twist q r)=triangles r := by
  simp only [triangles,twist,triBit]
theorem all_solutions (s w : Rim) (u : Faces) (q : Spokes) :
    (twist q w=s ∧ triangles w=u) ↔ (w=twist q s ∧ triangles s=u) := by
  constructor
  · intro ⟨h,t⟩
    constructor
    · calc w=twist q (twist q w) := (twist_invol q w).symm
           _=twist q s := by rw [h]
    · rw [←h,face_invariant,t]
  · intro ⟨h,t⟩
    constructor
    · rw [h,twist_invol]
    · rw [h,face_invariant,t]
structure Datum (K : Type) where
  wt : K
  sq : K
  dot : K
variable {K : Type} [Field K]
def areaRow (xi : K) : List (Datum K) → K
  | [] => 0
  | p::ps => p.wt*((xi+p.sq-2*p.dot)+p.sq-xi)+areaRow xi ps
def normsum : List (Datum K) → K
  | [] => 0
  | p::ps => p.wt*p.sq+normsum ps
def dotsum : List (Datum K) → K
  | [] => 0
  | p::ps => p.wt*p.dot+dotsum ps
theorem contracted_area_row (xi : K) (ps : List (Datum K)) :
    areaRow xi ps=2*(normsum ps-dotsum ps) := by
  induction ps with
  | nil => simp only [areaRow,normsum,dotsum]; grind only
  | cons p ps ih => simp only [areaRow,normsum,dotsum,ih]; grind only
theorem cosphere_annihilation (xi : K) (ps : List (Datum K))
    (h : normsum ps=0) (center : dotsum ps=0) : areaRow xi ps=0 := by
  rw [contracted_area_row,h,center];grind only
theorem folded_witness : (-32*61425+9*55425+14*47925+29*25425+10*5850 : Int)=0 := by decide +kernel
#print axioms all_solutions
#print axioms contracted_area_row
end LQG.SpinFoam.FiveOneFaceLattice
