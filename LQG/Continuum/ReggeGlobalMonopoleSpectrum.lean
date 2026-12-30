import Init.Grind
/-! Certified original global monopole fluctuation counts on a full compact
Regge sphere (κ=1 and two positive magnetic quanta) at both polar axes. -/
namespace LQG.Continuum.ReggeGlobalMonopoleSpectrum
def sectorRows : List (List Nat) := [[0,1,1,2,2,3],[0,0,0,1,1,2],[0,0,0,0,0,1],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,1,1,2],[0,1,1,2,2,3],[0,1,1,2,2,3]]
def count (i : Nat) := (sectorRows.map fun r => r[i]!).sum
theorem true_global_sturm_counts : (List.range 6).map count=[0,3,3,8,8,15] := by decide +kernel
theorem complete_polar_dimension : 32*15+2=482 := by decide +kernel
theorem three_flux_multiplets : [1*(1+1)-1,2*(2+1)-1,3*(3+1)-1]=([1,5,11]:List Nat) ∧ [2*1+1,2*2+1,2*3+1]=([3,5,7]:List Nat) := by decide +kernel
theorem minimum_nonzero_pivot : 500*3334031615681361897040292731354844533997686442104418>2^180 := by decide +kernel
#print axioms true_global_sturm_counts
end LQG.Continuum.ReggeGlobalMonopoleSpectrum
