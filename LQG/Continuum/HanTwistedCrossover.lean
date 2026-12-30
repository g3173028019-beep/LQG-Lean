import Init.Grind
/-! Finite witnesses for the background-center-sheet saddle competition.
The fixed-box signed Laplace and joint crossover statements are analytic. -/
namespace LQG.Continuum.HanTwistedCrossover
def assignments : List (Nat × Nat × Nat × Nat) :=
  (List.range 4).flatMap (fun a => (List.range 4).flatMap (fun b =>
    (List.range 4).flatMap (fun c => (List.range 4).map (fun d => (a,b,c,d)))))
def bianchi (p : Nat × Nat × Nat × Nat) : Bool :=
  (p.1==p.2.1) && (p.1==p.2.2.1) && (p.2.2.1==p.2.2.2) && (p.2.1==p.2.2.2)
theorem true_minimal_sheet_count :
    assignments.length=256 ∧ (assignments.filter bianchi).length=4 := by decide +kernel
theorem exponent_fixed_box :
    (4:Rat)*(3/8)=3/2 ∧ (3/8:Rat)<1 ∧ (4:Rat)>3/2 := by decide +kernel
theorem commutator_mixture (p a b : Rat) (h : (a+b)*p=b) :
    (a+b)*(1-2*p)=a-b := by grind
theorem balanced_twist_has_gap (m r : Nat) (h : 2≤m) (k : 2≤r) :
    3< m*r := by
  have hprod := Nat.mul_le_mul h k
  omega
#print axioms true_minimal_sheet_count
#print axioms commutator_mixture
end LQG.Continuum.HanTwistedCrossover
