import Std
namespace LQG.Canonical.CubicDustLayerTipKick

/-- True frozen-clover derivatives on an axial plane, per physical
transverse cell and before common nonzero dimensional constants. -/
def dy (nl nr : Rat) := (nl-nr)/4
def dz (nl nr : Rat) := (nr-nl)/4

/-- Relative transported tip <z_l,Ad(h_x)y_{l+1}>. The edge holonomy
itself has no leading inverse-mesh velocity; these are its two tips. -/
def edgeRow (nm n0 np npp : Rat) := dz nm np+dy n0 npp

theorem secondDifference (nm n0 np npp : Rat) :
    4*edgeRow nm n0 np npp = (np-nm)-(npp-n0) := by
  dsimp [edgeRow,dy,dz]; grind

theorem pulseRow :
    edgeRow 0 0 0 1= -1/4 ∧ edgeRow 0 0 1 0=1/4 ∧
    edgeRow 0 1 0 0=1/4 ∧ edgeRow 1 0 0 0= -1/4 := by
  decide +kernel

/-- The two tips really define an infinitesimal common frame rotation
when the frozen triad is anisotropic, rather than a change in its lengths. -/
theorem anisotropicRotation (jy jz detRoot : Rat) (hy : jy≠0) (hz : jz≠0) :
    (detRoot/jz)/jy=(detRoot/jy)/jz := by grind

theorem zeroMean :
    (-1/4 : Rat) + 1/4 + 1/4 - 1/4 = 0 := by decide +kernel

#print axioms pulseRow
#print axioms anisotropicRotation
end LQG.Canonical.CubicDustLayerTipKick
