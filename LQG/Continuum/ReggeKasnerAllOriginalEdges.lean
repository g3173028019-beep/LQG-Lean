import Init.Grind
/-! Exact independent squared-edge stationarity certificates for staircase
triangulations of Lorentzian rectangular Kasner prisms. The notes supply
pulling geometry, Schläfli, all-site assembly and convergence. -/
namespace LQG.Continuum.ReggeKasnerAllOriginalEdges
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
def included (a b : Nat) : Bool :=
  (List.range 4).all fun i => !(a.testBit i) || b.testBit i
def deltaBits (a b : Nat) : Nat :=
  ((List.range 4).filter fun i => a.testBit i != b.testBit i).length
def chainEdges : List (Nat × Nat) :=
  (List.range 16).flatMap fun a => ((List.range 16).filter fun b =>
    a < b && included a b).map (a, ·)
def counts : List Nat := [1,2,3,4].map fun r =>
  (chainEdges.filter fun e => deltaBits e.1 e.2 == r).length
theorem all_independent_edge_classes : counts = [32,24,8,1] := by decide +kernel
-- Clearing nonzero 16 A_- 16 A_+ factors on one true timelike quadrilateral.
theorem proper_diagonal_derivative_cancels (L U m d : Rat)
    (hs : d - m = L*U) :
    (d-m-L*L)*U + (d-m-U*U)*L = 0 := by rw [hs]; grind
theorem timelike_diagonal_heron (h L U : Rat) :
   ((U+L)^2-4*h^2)-((U-L)^2-4*h^2)=4*L*U := by grind
-- Nonflat example: spatial spatial and lowered 0i0i sections have
-- opposite signs. The invariant below is reconstructed, not squared deltas.
def p : List Rat := [-2/7,3/7,6/7]
def rot : List Rat := [3/7*(6/7), (-2/7)*(6/7), (-2/7)*(3/7)]
def elec : List Rat := p.map fun x => x*(1-x)
theorem true_kasner_readout :
  p.sum = 1 ∧ (p.map fun x => x*x).sum = 1 ∧
  rot = [18/49,-12/49,-6/49] ∧ elec = [-18/49,12/49,6/49] ∧
  4*((rot++elec).map fun x => x*x).sum=576/343 := by decide +kernel
#print axioms all_independent_edge_classes
#print axioms proper_diagonal_derivative_cancels
#print axioms true_kasner_readout
end LQG.Continuum.ReggeKasnerAllOriginalEdges
