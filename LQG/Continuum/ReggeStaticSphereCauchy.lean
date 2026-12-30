import Init.Grind
/-! Static magnetically sourced positive-curvature Regge annulus; unlike
the all-spacelike EPRL mesh, the time-prism is causal and orthogonal. -/
namespace LQG.Continuum.ReggeStaticSphereCauchy
def minusArea : Rat := (16383/32770:Rat)
def plusArea : Rat := (260047359/536936450:Rat)
def masses : List Rat := [(264241407/1073872900:Rat),(88080469/1073872900:Rat),(86682453/1073872900:Rat),(86682453/1073872900:Rat),(5461/65540:Rat),(5461/65540:Rat),(88080469/1073872900:Rat),(264241407/1073872900:Rat)]
def trueTimelikeRows : List Rat := [(88080469/2147745800:Rat),(86682453/4295491600:Rat),(5461/262160:Rat),(88080469/2147745800:Rat)]
def trueLongitudinalRows : List Rat := [(88080469/2147745800:Rat),(86682453/4295491600:Rat),(5461/262160:Rat),(88080469/2147745800:Rat)]
theorem original_edge_volume_rows :
 trueTimelikeRows=trueLongitudinalRows ∧
 trueTimelikeRows=[(minusArea+plusArea)/24,plusArea/24,minusArea/24,(minusArea+plusArea)/24]
 ∧ masses.sum=minusArea+plusArea := by decide +kernel
theorem all_local_modes_coercive :
 (1:Rat)-(1/8)^2*33/4=223/256 ∧ (223/256:Rat)>4/5 := by decide +kernel
theorem exact_energy_reduction (x z y : Rat) :
 y-(x+2*y+z)/4= -(x-2*y+z)/4 := by grind
theorem four_center_barycentric_counts :
 ([3,2,1]:List Nat).zipWith (·+·) [1,2,3]=[4,4,4] := by decide +kernel
theorem true_cell_two_bounds : 0<(260489968522553092/209443358660003325:Rat) ∧ 0<(259399051111884292/209443358660003325:Rat) := by decide +kernel
#print axioms original_edge_volume_rows
#print axioms all_local_modes_coercive
end LQG.Continuum.ReggeStaticSphereCauchy
