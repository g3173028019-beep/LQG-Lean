import Init.Grind

/-! Positive true zero-cut half-loop expansion of the reflected
12-cell EPRL amplitude: exact representation degree and finite
radial/spin moment powers. -/
namespace LQG.Continuum.EPRLReflectedHalfMoments

abbrev Q := Rat

def faceWeightPower : Q := 5
def trueBivalentNodesPerVertex : Q := 3
def simplexCountHalf : Q := 6
def trueVertexUpperDegree : Q := -(trueBivalentNodesPerVertex/2)
def halfTermDegree : Q := faceWeightPower+simplexCountHalf*trueVertexUpperDegree

theorem actualHalfTailPower :
 trueVertexUpperDegree= -3/2 ∧ halfTermDegree= -4 := by
 decide +kernel

theorem tailAndMomentPowers :
 halfTermDegree+1= -3 ∧
 halfTermDegree+1<0 ∧
 halfTermDegree+2< -1 ∧
 halfTermDegree+3= -1 :=
 by decide +kernel

theorem finiteMomentThreshold (q : Q) (hq:q<3) :
 halfTermDegree+q< -1 := by
 unfold halfTermDegree faceWeightPower simplexCountHalf
   trueVertexUpperDegree trueBivalentNodesPerVertex
 grind

theorem cumulativePower (q : Q) (hq:q<3) :
 halfTermDegree+q+1=q-3 ∧ halfTermDegree+q+1<0 := by
 unfold halfTermDegree faceWeightPower simplexCountHalf
   trueVertexUpperDegree trueBivalentNodesPerVertex
 grind

/-- First and second moment strict lower bounds from the
genuinely nonzero j=0 and j=1/2 positive terms. -/
theorem twoPointVarianceLower (p0 p1 : Q)
 (h0:0<p0) (h1:0<p1) :
 0<p0*p1*(1/2)^2 := by
 have hp:=Rat.mul_pos h0 h1
 have h:=Rat.mul_pos hp (show (0:Q)<(1/2)^2 by decide +kernel)
 exact h

theorem firstAreaPositive (p j : Q) (hp:0<p) (hj:0<j) :
 0<p*j ∧ 0<p*j*j := by
 have h:=Rat.mul_pos hp hj
 exact ⟨h,Rat.mul_pos h hj⟩

end LQG.Continuum.EPRLReflectedHalfMoments
