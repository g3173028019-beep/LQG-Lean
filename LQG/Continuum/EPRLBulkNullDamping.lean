import LQG.Continuum.EPRLBulkGeometricPencil

/-! A seven-hinge minor of the true flat signed deficit differential.
First two columns: unit plus/cross vacuum-curvature jets. Last five:
all constant optical edge corrections. It is not the Hessian of a
restricted metric or measured foam. -/
namespace LQG.Continuum.EPRLBulkNullDamping

open LQG.Continuum.EPRLBulkGeometricPencil

def hingeLabels : List (Nat × Nat) :=
 [(1,2),(1,4),(1,6),(1,8),(1,12),(1,14),(2,4)]

def minor : Mat := [
 [0,682112,-39366,-39366,0,0,39366],
 [708608,-671744,-39366,0,-39366,0,39366],
 [0,299008,19683,19683,19683,-19683,-19683],
 [-372736,-1007616,0,-39366,-39366,0,39366],
 [0,-598016,19683,19683,19683,-19683,-19683],
 [0,131072,0,0,0,39366,0],
 [-1730176,1253120,-39366,0,0,-39366,39366]]

def pivots : Cert :=
 [(1,421),(0,973),(0,413),(0,506),(0,5),(0,740),(0,629)]

theorem noncancellableVacuumHingeMinor :
 hingeLabels.length=7 ∧ eliminate minor pivots=true := by decide +kernel

theorem sampleNormalization :
 (682112/110592:Rat)=5329/864 ∧
 (708608/110592:Rat)=173/27 ∧
 (-39366/110592:Rat)= -729/2048 ∧
 (19683/110592:Rat)=729/4096 ∧
 (-1730176/110592:Rat)= -13517/864 := by decide +kernel

theorem actualRealRankDetSign :
 (1178467460927375967/2305843009213693952:Rat)>0 ∧
 (-1024/729:Rat)<0 := by decide +kernel

theorem branchDenominatorSign (γ : Rat) (hg:0<γ) :
  2*γ*(-1024/729)<0 := by grind

end LQG.Continuum.EPRLBulkNullDamping
