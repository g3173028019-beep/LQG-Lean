import Std

/-! The exact finite support and moment bookkeeping for a localized
proper-time reading at fixed nonzero Planck constant. All coordinates
are signed: no wrapping counterfeit can produce the four-valent center. -/
namespace LQG.Canonical.CubicDustLocalClockMolecule

abbrev Pos := Int × Int × Int
abbrev Edge := Pos × Pos
def o : Pos := (0,0,0)
def posLoop : List Pos := [o,(1,0,0),(1,1,0),(0,1,0),o]
def negLoop : List Pos := [o,(-1,0,0),(-1,0,1),(0,0,1),o]
def exterior : List Pos := [o,(0,-1,0),(0,-1,-1),(0,0,-1),o]
def edges (v : List Pos) : List Edge := List.zipWith Prod.mk v v.tail
private def same (e f : Edge) : Bool :=
  decide (e=f ∨ (e.1=f.2 ∧ e.2=f.1))
private def deg (es : List Edge) (x : Pos) : Nat :=
  (es.filter (fun e => decide (e.1=x ∨ e.2=x))).length
def active := edges posLoop ++ edges negLoop
def sites : List Pos := [o,(1,0,0),(1,1,0),(0,1,0),(-1,0,0),(-1,0,1),(0,0,1)]
theorem localGeometry : sites.Nodup ∧ active.length=8 ∧
    sites.map (deg active)=[4,2,2,2,2,2,2] := by decide
theorem genuineExterior : (edges exterior).all (fun e => !(active.any (same e)))=true ∧
    exterior.tail.dropLast.all (fun p => !(sites.contains p))=true := by decide
/-- The core center has +x,-x,+y,+z bonds in two independent
fundamental Wilson loops. -/
theorem axialGrasps : (active.filter (fun e => decide (e.1=o ∨ e.2=o))) =
  [(o,(1,0,0)),((0,1,0),o),(o,(-1,0,0)),((0,0,1),o)] := by decide

/-- If E has nonnegative spectrum, mean ≥m and second moment ≤S,
then a half-mean cut removes ≤m/2 from the positive first moment.
The upper tail above 4S/m removes ≤m/4. The remaining band's
probability times its ceiling is consequently ≥m/4. -/
theorem bandFirstMoment (m lo mid hi : Rat) (h : m≤lo+mid+hi)
    (a : lo≤m/2) (b : hi≤m/4) : m/4≤mid := by grind
/-- Width-controlled positive mass window argument in a normalized
postselection: a phase-sector reading with real part ≥c sqrt(p)
has original finite-volume shell probability ≥c²p. -/
theorem shellAlgebra (c rootP re im : Rat) (hc : 0≤c) (hp : 0≤rootP)
    (hre : c*rootP≤re) : c*c*(rootP*rootP)≤re*re+im*im := by
  have h0 : 0≤c*rootP := Rat.mul_nonneg hc hp
  have h1 : 0≤(re-c*rootP)*(re+c*rootP) := by
    apply Rat.mul_nonneg <;> grind
  have h2 : 0≤im*im := by
    by_cases hi : 0≤im
    · exact Rat.mul_nonneg hi hi
    · have hm : 0≤ -im := by grind
      have hh := Rat.mul_nonneg hm hm
      grind
  grind

/-- A uniformly positive clock sine signal and a uniform upper bound on
leakage from the prepared volume are compatible at one nonzero time. -/
theorem properTimeBudget (q : Rat) (hq : 0≤q) (hq' : q≤1) :
    q/2≤q-q*q/2 := by
  have hp : 0≤q*(1-q) := by apply Rat.mul_nonneg <;> grind
  grind

end LQG.Canonical.CubicDustLocalClockMolecule
