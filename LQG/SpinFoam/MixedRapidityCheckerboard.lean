import Std

/- Finite piece of the mixed noncompact Lorentz estimate. The actual integral,
   Fermi-coordinate domination, spherical matrix coefficients and Hilbert
   contraction estimates are proved in the analytical companion, not here. -/
namespace LQG.SpinFoam.MixedRapidityCheckerboard

abbrev Edge := Nat × Nat
abbrev Flag := Nat × Nat × Nat

def properVertices : List Nat := (List.range 14).map (· + 1)
def included (x y : Nat) : Bool := decide (x < y) && ((x &&& y) == x)
def linkEdges : List Edge := properVertices.flatMap fun x =>
  (properVertices.filter (included x)).map fun y => (x,y)
def linkFlags : List Flag := linkEdges.flatMap fun e =>
  (properVertices.filter (included e.2)).map fun z => (e.1,e.2,z)
def incident (e : Edge) (f : Flag) : Bool :=
  e == (f.1,f.2.1) || e == (f.1,f.2.2) || e == (f.2.1,f.2.2)
def inv (a b : Nat) : Nat := if a > b then 1 else 0
def permutationOf (f : Flag) : List Nat :=
  [f.1, f.2.1 - f.1, f.2.2 - f.2.1, 15 - f.2.2]
def black (f : Flag) : Bool :=
  let a := f.1
  let b := f.2.1 - f.1
  let c := f.2.2 - f.2.1
  let d := 15 - f.2.2
  (inv a b + inv a c + inv a d + inv b c + inv b d + inv c d) % 2 == 0
def adjacent (e : Edge) := linkFlags.filter (incident e)
def blackCount (e : Edge) := ((adjacent e).filter black).length
def whiteCount (e : Edge) := ((adjacent e).filter (fun f => !black f)).length

set_option maxRecDepth 4096 in
theorem actualCheckerboard :
    linkEdges.length = 36 ∧ linkFlags.length = 24 ∧
    linkFlags.all (fun f => [1,2,4,8].all (fun a => (permutationOf f).contains a)) = true ∧
    (linkFlags.filter black).length = 12 ∧
    linkEdges.all (fun e => blackCount e == 1 && whiteCount e == 1) = true := by
  decide +kernel

/-- At each deep edge the two fixed choices of root get exactly the previous
    averaged decay. The variables are actual face log-dimensions, not spins
    of any chosen intermediate recoupling. All exponents are scaled by six. -/
theorem oppositeRoots (m n : Nat) :
    (4*m + n) + (m + 4*n) = 5*(m+n) := by omega

/-- Abstract weighted reassembly on the actual finite edge list. -/
theorem certifiedReassembly (m n : Edge → Nat) :
  (linkEdges.map (fun e =>
    blackCount e*(4*m e+n e) + whiteCount e*(m e+4*n e))).sum =
  (linkEdges.map (fun e => 5*(m e+n e))).sum := by
  have hc := actualCheckerboard.2.2.2.2
  have go (l : List Edge) (h : l.all (fun e => blackCount e == 1 && whiteCount e == 1) = true) :
      (l.map (fun e => blackCount e*(4*m e+n e) + whiteCount e*(m e+4*n e))).sum =
      (l.map (fun e => 5*(m e+n e))).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have split : (blackCount a == 1 && whiteCount a == 1) = true ∧
          l.all (fun e => blackCount e == 1 && whiteCount e == 1) = true := by
        simpa only [List.all_cons, Bool.and_eq_true] using h
      have ha : blackCount a = 1 ∧ whiteCount a = 1 := by simpa using split.1
      simp only [List.map_cons, List.sum_cons]
      rw [ha.1,ha.2,Nat.one_mul,Nat.one_mul,oppositeRoots,ih split.2]
  exact go _ hc

/-- 114 actual internal spin dimensions with weights, 36 unbounded tags;
    if K increases like exp(120 R / 15841), the two errors balance. -/
theorem cutoffBalance :
    2 * 114 + 36 = 264 ∧ 264 * 60 + 1 = 15841 ∧
    120 * 264 + 2 = 2 * 15841 ∧ 60 * 2 = 120 := by decide

/-- Relative moments of Beta(4,4): mean 1/2, variance 1/36,
    using the integer denominators of its moment integrals. -/
def betaDenom (h : Nat) := (h+4)*(h+5)*(h+6)*(h+7)
theorem radialMomentConstants :
    betaDenom 0 = 6*140 ∧ 2*betaDenom 0 = betaDenom 1 ∧
    18*betaDenom 0 = 5*betaDenom 2 ∧ 36*5 = 18 + 9*18 := by
  decide

end LQG.SpinFoam.MixedRapidityCheckerboard
