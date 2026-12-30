import LQG.Phenomenology.LQCExponentialEllipticDensitySpectralMeasure

/-! Exact nonasymptotic resolvent-free transfer at either edge of
the original geometric-density lattice. Weighted jump and double
summation produce a Volterra equation with the actual odd
resistances, before any Bessel limit or high-volume approximation. -/
namespace LQG.Phenomenology.ExponentialDensityHardEdgeScaling
open LQG.Phenomenology.ExponentialEllipticDensitySpectralMeasure
open Lean.Grind

def edgeFlux (p : Nat → Rat) (n : Nat) :=
  (2*(n:Rat)+1)*(p (n+1)-p n)

def prefixMass (p : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => prefixMass p n+((n:Rat)+1)*p (n+1)

def volterra (p : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => volterra p n + prefixMass p n*(oddH (n+1)-oddH n)

theorem forced_jump (p : Nat → Rat) (x : Rat) (n : Nat)
    (h : degreeRow n x (p n) (p (n+1)) (p (n+2))=0) :
    edgeFlux p (n+1)-edgeFlux p n=4*((n:Rat)+1)*(x-1)*p (n+1) := by
  unfold edgeFlux degreeRow at *
  simp only [Rat.natCast_add] at *
  grind

theorem exact_first_sum (p : Nat → Rat) (x : Rat)
    (lo : p 0=0) (hi : p 1=1)
    (eqn : ∀ n, degreeRow n x (p n) (p (n+1)) (p (n+2))=0)
    (n : Nat) : edgeFlux p n = 1+4*(x-1)*prefixMass p n := by
  induction n with
  | zero => simp [edgeFlux,prefixMass,lo,hi]; grind
  | succ n ih =>
    have j := forced_jump p x n (eqn n)
    simp only [prefixMass]; grind

theorem exact_volterra (p : Nat → Rat) (x : Rat)
    (lo : p 0=0) (hi : p 1=1)
    (eqn : ∀ n, degreeRow n x (p n) (p (n+1)) (p (n+2))=0)
    (n : Nat) : p n=oddH n+4*(x-1)*volterra p n := by
  induction n with
  | zero => simp [volterra,oddH,lo]; grind
  | succ n ih =>
    have j := exact_first_sum p x lo hi eqn n
    have ir := oddH_flux n
    unfold edgeFlux at j
    have e := congrArg (fun v : Rat => v*(oddH (n+1)-oddH n)) j
    have step : p (n+1)-p n =
        (1+4*(x-1)*prefixMass p n)*(oddH (n+1)-oddH n) := by
      calc
        _ = ((2*(n:Rat)+1)*(oddH (n+1)-oddH n))*(p (n+1)-p n) := by
          rw [ir]; grind
        _ = ((2*(n:Rat)+1)*(p (n+1)-p n))*(oddH (n+1)-oddH n) := by grind
        _ = _ := e
    simp only [volterra]
    grind

end LQG.Phenomenology.ExponentialDensityHardEdgeScaling
