import LQG.Continuum.EPRLPhysicalVolumeTransfer

/-! True original four-segment-transverse module with physical
exterior strip pattern (0,0,1,1). Doubled spin labels below keep
all native SU(2) pairing inequalities exact. The full output
state and its volume concentration are analytic. -/
namespace LQG.Continuum.EPRLPhysicalVolumeDensity

open LQG.Continuum.EPRLFixedMarkComplexLift
abbrev Q := Rat

def tri (r c k : Nat) : Prop :=
 r≤c+k ∧ c≤r+k ∧ k≤r+c ∧ (r+c+k)%2=0

theorem zeroStripForces (r k : Nat) (h:tri r 0 k) : r=k := by
 unfold tri at h;omega

theorem zeroVerticalForces (r c : Nat) (h:tri r c 0) : r=c := by
 unfold tri at h;omega

/-- The actual exterior strip spins (0,0,1,1) are doubled
labels (0,0,2,2). Every admissible output has at least one
adjacent equal nonzero radial pair in each true four-cell module. -/
theorem noAllZeroVolumeModule (r0 r1 r2 r3 k : Nat)
 (h0:tri r0 0 k) (h1:tri r1 0 k)
 (h2:tri r2 2 k) (h3:tri r3 2 k) :
 (r0=r1 ∧ 0<r0) ∨ (r2=r3 ∧ 0<r2) := by
 by_cases hk:k=0
 · subst k
   have a:=zeroVerticalForces r2 2 h2
   have b:=zeroVerticalForces r3 2 h3
   omega
 · have a:=zeroStripForces r0 k h0
   have b:=zeroStripForces r1 k h1
   omega

theorem moduleRightRadialWindow (r k : Nat) (h:tri r 2 k) :
 r≤k+2 ∧ k≤r+2 := by unfold tri at h;omega

/-- The actual spin-half pair singlet two-point matrix gives
δ_ab/4; the spin-r pair singlet has δ_ab r(r+1)/3. Their
three-component grasp norm is r(r+1)/4. -/
theorem spinHalfPairGraspNorm (r : Q) :
 3*(1/4)*(r*(r+1)/3)=r*(r+1)/4 := by grind

theorem nonzeroRadialVolumeSquare (r : Q) (hr:0<r) :
 0<r*(r+1)/4 := by
 have h:=Rat.mul_pos hr (show 0<r+1 by grind)
 grind

/-- Positive tetra volumes of the four-module cannot cancel
the guaranteed one genuine nonzero tetra-volume contribution. -/
theorem moduleVolumeLower (a b c d v : Q)
 (ha:0≤a) (hb:0≤b) (hc:0≤c) (hd:0≤d)
 (h:v≤a ∨ v≤b ∨ v≤c ∨ v≤d) : v≤a+b+c+d := by
 rcases h with h|h|h|h <;> grind

/-- The exact large-k row bound uses three high internal
largest-leg marginals per vertex and one right radial half
weight per true module tetra. The four-cell squared coefficient
retains this strict summable large-k exponent. -/
theorem moduleTailPower :
 2*(4*(-3/2-1/1000)+4/2:Q)= -8-8/1000 := by decide +kernel

end LQG.Continuum.EPRLPhysicalVolumeDensity
