import LQG.Continuum.ReggeEPRLGravitonPhotonWaves

/-! Physical dispersive split of the original native EPRL
Gaussian as gamma→0, and the resolved soft-denominator
crossover. Real Regge coefficients are the actual prior full
optical Schur stencil, not assumed speed parameters. -/
namespace LQG.Continuum.EPRLSmallGammaDispersion

open LQG.Continuum.ReggeEPRLGravitonPhotonWaves
abbrev Q := Rat

def plusShift : Q := gS[0]![0]!
def crossShift : Q := gS[1]![1]!

theorem actualDistinctReggeSplit :
 plusShift= -1872815/7776 ∧
 crossShift=67583013179/3569184 ∧
 plusShift<0 ∧ 0<crossShift ∧
 gS[0]![1]! = 0 ∧ gS[1]![0]! = 0 :=
 by decide +kernel

/-- Proper-axis p=(1,1,0,0), soft q=(1,0,0,1) has
p·q=-1. At epsilon/h²=tau its resolved denominator is
-2 tau+2 delta. Only the cross branch can meet its shifted
real cone for positive tau at this leading scale. -/
def axisSoftResolved (tau delta : Q) : Q := -2*tau+2*delta

theorem plusResolvedNeverZero (tau : Q) (ht:0≤tau) :
 axisSoftResolved tau plusShift<0 := by
 unfold axisSoftResolved plusShift gS
 simp
 grind

theorem crossResolvedThreshold :
 axisSoftResolved crossShift crossShift=0 ∧
 0<crossShift := by
 constructor
 · unfold axisSoftResolved
   grind
 · decide +kernel

theorem truePhysicalDensityCoefficient :
 gT/(2048/729:Q)= -1/2 :=
 by decide +kernel

theorem smallGammaPoleLossSign (D : Q) (hp:0<D) :
 D/(2*gT)<0 := by
 unfold gT
 have h:=Rat.mul_pos hp (show (0:Q)<729/2048 by decide +kernel)
 grind

end LQG.Continuum.EPRLSmallGammaDispersion
