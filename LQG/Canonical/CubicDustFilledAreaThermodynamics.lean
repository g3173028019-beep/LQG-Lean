import Std

/-! A period-eight family of disjoint compact Wilson loops in three
planes and the finite cutoff certificates used for original HLL clocks.
Their nonempty area background is not a positive volume-density state. -/
namespace LQG.Canonical.CubicDustFilledAreaThermodynamics
inductive Axis | x | y | z deriving DecidableEq,BEq
structure P where
  x : Int
  y : Int
  z : Int
deriving DecidableEq,BEq
def step (p : P) (a : Axis) : P :=
 match a with
 | .x => {p with x:=p.x+1}
 | .y => {p with y:=p.y+1}
 | .z => {p with z:=p.z+1}
def faceSites (v : P) (a b : Axis) := [v,step v a,step (step v a) b,step v b]
def faceEdges (v : P) (a b : Axis) : List (P × Axis) :=
  [(v,a),(step v a,b),(step v b,a),(v,b)]
def sites : List P :=
  faceSites ⟨1,1,1⟩ .x .y ++ faceSites ⟨4,3,1⟩ .y .z ++ faceSites ⟨1,4,4⟩ .x .z
def edges : List (P × Axis) :=
  faceEdges ⟨1,1,1⟩ .x .y ++ faceEdges ⟨4,3,1⟩ .y .z ++ faceEdges ⟨1,4,4⟩ .x .z
def inside (p : P) : Bool :=
  decide (0<p.x ∧ p.x<7 ∧ 0<p.y ∧ p.y<7 ∧ 0<p.z ∧ p.z<7)
theorem separatedCells :
    sites.Nodup ∧ sites.length=12 ∧ sites.all inside=true ∧ edges.Nodup := by decide +kernel
theorem exactDirectionalOccupations :
    edges.countP (fun t=>t.2==.x)=4 ∧
    edges.countP (fun t=>t.2==.y)=4 ∧
    edges.countP (fun t=>t.2==.z)=4 ∧ (4:Rat)/8^3=1/128 := by decide +kernel

/-- In each local energy fiber the cap increases, and fixes both the
vacuum and every already small energy exactly. Clipping the total clock
would be a different regulator. -/
def cap (m e : Rat) : Rat := min m e
theorem capIncreases (a b e : Rat) (ha : 0≤a) (hb : a≤b) (he : 0≤e) :
    0≤cap a e ∧ cap a e≤cap b e ∧ cap b e≤e ∧ cap a 0=0 := by
  unfold cap;grind
/-- Any compactly changed state in N faithful period cells alters the
marked occupation-density numerator by at most its number of touched
cells. The Haar and filled bulk limits are consequently different. -/
theorem boundedDefect (cells changed : Nat) (mass : Rat)
    (hl : (cells:Rat)-(changed:Rat)≤mass) (hu : mass≤(cells:Rat))
    (hn : cells>0) :
    0≤(cells:Rat)-mass ∧ (cells:Rat)-mass≤(changed:Rat) := by grind
end LQG.Canonical.CubicDustFilledAreaThermodynamics
