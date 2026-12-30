import Std

/-! Original Brown and Gaussian clocks on the exact regular
alternating transverse-area invariant sector, fixed total physical
mass and torus size on refinement. The finite algebra computes the
nonlinear parity exchange and the spatial homogenization budgets. -/
namespace LQG.Canonical.CubicDustBrownHomogenizedRefinement

/-- Λ=0 isotropic homogeneous scalar, before the universal 6/κ
conversion. The alternating one-axis perturbation is a genuine
positive local volume multiplier but does not change total mass. -/
def localMass (e r s : Rat) := e*(1+s*r/3)
def localVolume (v r s : Rat) := v*(1+s*r)
theorem pairAverage (e v r : Rat) :
    (localMass e r 1+localMass e r (-1))/2=e ∧
    (localVolume v r 1+localVolume v r (-1))/2=v := by
  simp [localMass,localVolume];grind

theorem positivity (e v r : Rat) (he : 0<e) (hv : 0<v)
    (l : -1<r) (u : r<1) :
    0<localMass e r 1 ∧ 0<localMass e r (-1) ∧
    0<localVolume v r 1 ∧ 0<localVolume v r (-1) := by
  have a:=Rat.mul_pos he (show 0<1+r/3 by grind)
  have b:=Rat.mul_pos he (show 0<1-r/3 by grind)
  have c:=Rat.mul_pos hv (show 0<1+r by grind)
  have d:=Rat.mul_pos hv (show 0<1-r by grind)
  unfold localMass localVolume
  constructor <;> grind

/-- Exact physical scaling of the alternating shape coefficient,
with z=sin²a; keep the small-holonomy factor 1-2(1+β²)z. -/
theorem ratioEquation (B z : Rat) :
    (1-B-2*(1+B)*z)-4*(1-2*(1+B)*z) =
       (-3-B)*(1-2*(1+B)*z)-2*B*(1+B)*z := by grind

/-- Small principal angle branch: take w=sqrt(1-4(1+B)c),
and pin z to the original homogeneous energy equation. -/
theorem massBranch (B c z w : Rat)
    (h : 2*(1+B)*z=1-w) (hw : w^2=1-4*(1+B)*c)
    (hb : 1+B≠0) :
    z*(1-(1+B)*z)=c := by grind

/-- Two parity groups exchange equal and opposite masses, despite
zero vector constraint. The whole averaged cell mass is conserved. -/
theorem parityExchange (m r0 r1 : Rat) :
    m*(1+r1/3)/2 - m*(1+r0/3)/2 = m*(r1-r0)/6 ∧
    m*(1-r1/3)/2 - m*(1-r0/3)/2 = -m*(r1-r0)/6 := by
  constructor <;> grind

/-- Compare adjacent physical cell widths at an arbitrary phase of
refinement. Their pair sum is exactly the same as the isotropic
physical distance. -/
theorem rodPair (a r mu : Rat) :
    a*mu*(1+r)+a*mu*(1-r)=2*a*mu := by grind

/-- Piecewise material-to-physical coordinate map differs from the
identity only by the alternating primitive at the cell boundaries. -/
def sign : Nat → Rat
  | n => if n%2=0 then 1 else -1
def primitive : Nat → Rat
  | 0 => 0
  | n+1 => primitive n+sign n

theorem primitiveBound (n : Nat) :
    primitive n=(if n%2=0 then 0 else 1) := by
  induction n with
  | zero => simp [primitive]
  | succ n ih =>
    by_cases h : n%2=0
    · have h' : (n+1)%2=1 := by omega
      simp [primitive,sign,ih,h,h']
      grind
    · have h' : (n+1)%2=0 := by omega
      simp [primitive,sign,ih,h,h']
      grind

/-- For one fixed macroscopic test weight the parity oscillation
contributes only through differences between adjacent cells. -/
theorem testedPair (e r w0 w1 : Rat) :
    localMass e r 1*w0+localMass e r (-1)*w1-e*(w0+w1)
      =e*r*(w0-w1)/3 := by unfold localMass;grind

#print axioms pairAverage
#print axioms positivity
#print axioms ratioEquation
#print axioms massBranch
#print axioms parityExchange
#print axioms rodPair
#print axioms primitiveBound
#print axioms testedPair
end LQG.Canonical.CubicDustBrownHomogenizedRefinement
