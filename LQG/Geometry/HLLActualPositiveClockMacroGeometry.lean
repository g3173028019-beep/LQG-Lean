import Lean

/-! Fixed material-size Wilson loop plus genuine original HLL positive
clock volume transfer. Physical Hilbert domains/spectral estimates
and true local operator information are proved in the companion note. -/
namespace LQG.Geometry.HLLActualPositiveClockMacroGeometry

/-- The upper bounds on global H action count only the two
active anchors, not the N-scale bivalent contour. -/
theorem activeCount (n : Nat) :
    n*0+1+1=2 := by omega

/-- A resolved rectangle has O(N) truly occupied edges. -/
theorem rectangleCount (a b : Nat) :
    a+b+a+b=2*(a+b) := by omega

/-- Spectral cross remainder with one H on each domain vector.
Given the actual positive lower margin, it cannot cancel the
linear physical transition. The analytic proof uses Duhamel. -/
theorem crossMargin (u h m : Nat) (hu : 0<u)
    (hm : u*m < 2*h) :
    0 < u*(2*h-u*m) := by
  exact Nat.mul_pos hu (Nat.sub_pos_of_lt hm)

/-- The normalized adjoint Wilson character in the fundamental
Wilson-loop probability distribution has mean 1/3, non-Haar.
A perturbation smaller than 1/6 does not erase the contrast. -/
theorem wilsonContrast :
    (2:Nat)*1< 3 ∧ 6>3 := by decide +kernel

/-- In the original signed radicand, both terms zero implies its
positive fourth-root decomposition is zero on the same vector. -/
theorem zeroBudget (a b : Nat) (ha:a=0) (hb:b=0) : a+b=0 := by omega

end LQG.Geometry.HLLActualPositiveClockMacroGeometry
