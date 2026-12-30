import Init.Grind

/-! Exact genuine pair-flux angular readout in the physical
(1/2,1/2,r,r) cut invariant. The actual area/volume state,
commuting measurements and central-edge continuum obstruction
are analytic in the accompanying note. -/
namespace LQG.Continuum.EPRLVolumeDihedralReadout

abbrev Q := Rat

def pairDot (r ellCas : Q) := (ellCas-2*r*(r+1))/2
def interiorCos (r ellCas : Q) := -pairDot r ellCas/(r*(r+1))

theorem singletAngleCos (r : Q) (hr:0<r) : interiorCos r 0=1 := by
 have hp:=Rat.mul_pos hr (show 0<r+1 by grind)
 unfold interiorCos pairDot
 grind

theorem tripletAngleCos (r : Q) (hr:0<r) :
 interiorCos r 2=1-1/(r*(r+1)) := by
 have hp:=Rat.mul_pos hr (show 0<r+1 by grind)
 unfold interiorCos pairDot
 grind

/-- The positive-volume pair's two angular cosines are distinct
at all allowed nonzero physical radial spins. -/
theorem tripletStrictAngle (r : Q) (hr:0<r) : interiorCos r 2<1 := by
 rw [tripletAngleCos r hr]
 have hp:=Rat.mul_pos hr (show 0<r+1 by grind)
 by_cases hbad:0<1/(r*(r+1))
 · grind
 · have hn:0≤ -(1/(r*(r+1))) := by grind
   have hh:=Rat.mul_nonneg hn (show 0≤r*(r+1) by grind)
   have he:(-(1/(r*(r+1))))*(r*(r+1))= -1 := by grind
   grind

/-- Exact monotone lower-angle bound when the physical vertical
spin is in a bounded maximizing set and each radial spin is at
most k+1. Expressed in cosines, without an artificial angle cutoff. -/
theorem boundedRadialAngleCos (r K : Q) (hr:0<r) (hK:0≤K)
 (h:r≤K+1) : interiorCos r 2≤1-1/((K+1)*(K+2)) := by
 rw [tripletAngleCos r hr]
 have h1:=Rat.mul_pos hr (show 0<r+1 by grind)
 have h2:=Rat.mul_pos (show 0<K+1 by grind) (show 0<K+2 by grind)
 have h3:=Rat.mul_nonneg (show 0≤K+1-r by grind) (show 0≤K+r+2 by grind)
 by_cases hh: 1-1/(r*(r+1))≤1-1/((K+1)*(K+2))
 · exact hh
 · have hpos:0<1/((K+1)*(K+2))-1/(r*(r+1)) := by grind
   have hp:=Rat.mul_pos h1 h2
   have hm:=Rat.mul_pos hp hpos
   have eq:(r*(r+1)*((K+1)*(K+2)))*(1/((K+1)*(K+2))-1/(r*(r+1)))=
     r*(r+1)-(K+1)*(K+2) := by grind
   grind

/-- The real central edge deficit cannot remain bounded if
at least n positive-volume tetrahedra each have dihedral >=δ. -/
theorem centralDeficitBound (n delta total c : Q)
 (hd:0<delta) (hn:0≤n) (h:n*delta≤total) :
 c-total≤c-n*delta := by grind

end LQG.Continuum.EPRLVolumeDihedralReadout
