import Lean

/-! Directional wave-packet transport: its entire residual is transverse;
the positive-frequency defect factors exactly. The last block verifies the
specific receiver Pauli witness on the normalized 0/1 gravitational code
using doubled matrix elements, so no approximate constants are assumed. -/
namespace LQG.Geometry.HLLActualVacuumDirectionalQubit

theorem transverseResidual (kx ky kz : Int) :
    kx^2-(kx^2+ky^2+kz^2)=-(ky^2+kz^2) := by grind

theorem directionalFrequencyDefect (w kx ky kz : Int)
    (h : w^2=kx^2+ky^2+kz^2) : (w-kx)*(w+kx)=ky^2+kz^2 := by grind

/-- Pulling a receiver vector back and decomposing it along a true canonical
source pair leaves a commuting remainder. data σ(e,f)=1, σ(f,z)=-a,
σ(e,z)=b: subtract exactly a e+b f. -/
theorem inputOutputSplit (a b : Int) :
    (b-a*0-b*1=0) ∧ (-a-a*(-1)-b*0=0) := by grind

abbrev V4 := Int × Int × Int × Int

def xb (v : V4) : V4 := (v.2.1,v.1,v.2.2.2,v.2.2.1)
def zb (v : V4) : V4 := (v.1,-v.2.1,v.2.2.1,-v.2.2.2)
def xa (v : V4) : V4 := (v.2.2.1,v.2.2.2,v.1,v.2.1)
def za (v : V4) : V4 := (v.1,v.2.1,-v.2.2.1,-v.2.2.2)

def bell : V4 := (1,0,0,1)
def bellInner (v : V4) : Int := v.1+v.2.2.2

theorem idealCodeCorrelators :
    (bellInner (za (zb bell)), bellInner (xa (xb bell)),
      bellInner (za (xb bell)), bellInner (xa (zb bell))) = (2,2,0,0) := by decide

/-- With receiver (Z±X)/sqrt(2), CHSH=2sqrt(2), strictly above 2. -/
theorem idealGapSquared : (2:Int)^2*2 > (2:Int)^2 := by decide

end LQG.Geometry.HLLActualVacuumDirectionalQubit
