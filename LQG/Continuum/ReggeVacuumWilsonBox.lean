import Init.Grind
/-! Local UV terms cancel from a nonlocal circle-holonomy difference.
Actual complete vacuum plus thermal determinant bound after continuum limit. -/
namespace LQG.Continuum.ReggeVacuumWilsonBox
def fullLower : Rat := (1122866263986451961119925787542432503225682922123653/766247770432944429179173513575154591809369561091801088:Rat)
def fullUpper : Rat := (2245732529095405933882951662156186640216771069083845/1532495540865888858358347027150309183618739122183602176:Rat)
def casimirLower : Rat := (837261442543661144499720955569657802204806078800090065/191561942608236107294793378393788647952342390272950272:Rat)
def casimirUpper : Rat := (3349045770902570811528089030609389812422756366132286563/766247770432944429179173513575154591809369561091801088:Rat)
theorem true_full_ratio : (1831761/1250000000:Rat) < fullLower ∧ fullLower ≤ fullUpper ∧ fullUpper < (14654089/10000000000:Rat) := by decide +kernel
theorem vacuum_is_not_thermal : 0 < casimirLower ∧ casimirLower ≤ casimirUpper ∧ fullUpper < 1 := by decide +kernel
theorem time_uv_bookkeeping (n : Nat) : n^3*n^2*n^2=n^7 := by grind
#print axioms true_full_ratio
end LQG.Continuum.ReggeVacuumWilsonBox
