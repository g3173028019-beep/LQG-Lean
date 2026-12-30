import Std

namespace LQG.Canonical.CubicDustAxialTensorBands

def tNum : Nat := 937846961343520883329537
def tDen : Nat := 169414560000000000000000
def uNum : Nat := 451695271987969584103029420389993974723543
def uDen : Nat := 29390124175353446400000000000000000000000

/-- True k=2pi/3 gives a complex quartet, not two real squared rates.
The physical quartic is g^4-T g^2+U with T negative at this mode. -/
theorem threeLayerNegativeDiscriminant :
    tNum^2*uDen < 4*uNum*tDen^2 := by decide

/-- The exact angular rule pairs all four quarter-rotations. The
fourth-harmonic remainder of the 3-4-5 tilted frame cancels the axis
frame; odd sine harmonics cancel with the reflected tilted frame. -/
theorem fourthHarmonicRule :
    527*625 + 625*((3:Int)^4-6*3^2*4^2+4^4)=0 := by decide

/-- Signed-sine change of coordinates changes mixed symbol entries
by a factor 1-x^2. The physical quartic coefficients stay polynomial. -/
theorem mixedPairScaling (x y u v : Rat) (h : y^2=1-x^2) :
    (y*u)*(y*v)=(1-x^2)*u*v := by grind

end LQG.Canonical.CubicDustAxialTensorBands
