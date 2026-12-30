import LQG.Geometry.SingletPairVolumeWitness
/-! Two separately prepared singlet insertions. Full tomography of an arbitrary magnetic tetrahedral density, including its imaginary coherence. -/
namespace LQG.Geometry.VolumeInsertionTomography
open Lean.Grind
open LQG.Geometry.CubicHalfGauss LQG.Geometry.SingletPairVolumeWitness
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def swapBC (p:Nat):Nat:=if bit p 2==bit p 4 then p else p ^^^ 20
def recut (a p:Nat):Int:=src a (swapBC p)
def cross48 (a b:Nat):Int:=2*inner (recut a) (channel 3)*inner (channel 3) (recut b)+inner (recut a) (channel 4)*inner (channel 4) (recut b)
def signed8 (a b:Nat):Int:=inner (src a) (enlarged (src b))
theorem magnetic_measurement : cross48 0 0=216 ∧ cross48 0 1=72 ∧ cross48 1 1=792 ∧ signed8 0 0=0 ∧ signed8 0 1= -192 ∧ signed8 1 0=192 ∧ signed8 1 1=0 := by decide
variable {R:Type} [CommRing R]
def observed (x y u v:R):R×R×R×R:=(8*x+24*y,288*x+576*y,216*x+792*y+144*u,-48*v)
theorem reconstruction (x y u v:R) : let (t,a,c,d):=observed x y u v; a-24*t=96*x ∧ 36*t-a=288*y ∧ 2*c+a-90*t=288*u ∧ -d=48*v := by simp only [observed];grind
#print axioms magnetic_measurement
#print axioms reconstruction
end LQG.Geometry.VolumeInsertionTomography
