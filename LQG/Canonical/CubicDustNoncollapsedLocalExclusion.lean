import LQG.Canonical.CubicDustOrientedSingularChannel

/-! Fresh upper plaquette in the original scalar: its full coframe has
two independent auxiliary-lowering rows on the TRUE unshifted positive
volume doublet. These rows act on the input, in contrast with the
reversed trace used for one zero-volume target. -/
namespace LQG.Canonical.CubicDustNoncollapsedLocalExclusion
open LQG.Canonical.CubicDustOrientedSingularChannel

def bright : V := plus p b
def xb : Bool → V
  | true => [88,88,-88,-88,0,-144,0,0,56,0,0,56,144,-56,-56,-144,0,0,56,0,0,56,144,-56,-56,200,200,-112,-200,0,0,-200,0,0,112]
  | false => [184,184,-184,-184,0,-144,0,0,-40,0,0,-40,144,40,40,-144,0,0,-40,0,0,-40,144,40,40,104,104,80,-104,0,0,-104,0,0,-80]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem plusBrightCyclic : X true bright=xb true ∧
    X true (xb true)=minus (mul 116 (xb true)) (mul 1600 bright) := by decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem minusBrightCyclic : X false bright=xb false ∧
    X false (xb false)=minus (mul 84 (xb false)) (mul 64 bright) := by decide

/-- The two inspected coordinates have an auxiliary *down* spin at
bit six. They were identically zero on both prepared singlets times
auxiliary up, so the constant of each rooted interpolation drops out. -/
theorem twoLoweringRows :
    masks[8]?=some 69 ∧ masks[11]?=some 73 ∧
    bright[8]?=some 0 ∧ bright[11]?=some 0 ∧
    dark[8]?=some 0 ∧ dark[11]?=some 0 ∧
    (xb true)[8]?=some 56 ∧ (xb true)[11]?=some 56 ∧
    (xd true)[8]?=some (-56) ∧ (xd true)[11]?=some 56 ∧
    (xb false)[8]?=some (-40) ∧ (xb false)[11]?=some (-40) ∧
    (xd false)[8]?=some 40 ∧ (xd false)[11]?=some (-40) := by decide

def kappa (bPlus bMinus : Rat) := 56*bPlus+40*bMinus
theorem noCancellation (bPlus bMinus : Rat) (hp : 0<bPlus) (hm : 0<bMinus) :
    0<kappa bPlus bMinus := by unfold kappa; grind
/-- Applied separately to real and imaginary parts, or by the Hilbert
parallelogram identity before taking spectator components. -/
theorem loweringNorm (k S D : Rat) :
    (k*(S-D))^2+(k*(S+D))^2=2*k^2*(S^2+D^2) := by grind

/-- Unshifted signed-grasp squared norms for genuine isotropic pair
singlets at ordinary six-valent and square-defect four-valent sites. -/
theorem otherStarsCanCarryVolume :
    6*(8:Nat)*1*1=16*3 ∧ 3*(8:Nat)=2*3*4 := by decide

#print axioms plusBrightCyclic
#print axioms minusBrightCyclic
#print axioms twoLoweringRows
#print axioms noCancellation
#print axioms loweringNorm
#print axioms otherStarsCanCarryVolume
end LQG.Canonical.CubicDustNoncollapsedLocalExclusion
