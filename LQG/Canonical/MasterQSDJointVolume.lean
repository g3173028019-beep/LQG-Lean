import LQG.Canonical.MasterQSDValenceSeed
namespace LQG.Canonical.MasterQSDJointVolume
open LQG.Canonical.MasterQSDDressedArc
open LQG.Canonical.MasterQSDValenceSeed
def childGrasp (x : U) : U := ⟨-96*x.a-96*x.c-196*x.d,-2304*x.a-2304*x.c+2400*x.d,-2304*x.a-2304*x.c-4704*x.d,4800*x.a+4800*x.c+2400*x.d⟩
def basis : List U := [⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩]
theorem entire_channel : basis.map (fun x => B childGrasp (hi2 (hi1 x))) = basis.map (fun x => sc 17760000 (hi2 (hi1 x))) := by decide +kernel
theorem physical_squared_grasp : (17760000 : Int) = 16*1110000 := by decide +kernel
#print axioms entire_channel
end LQG.Canonical.MasterQSDJointVolume
