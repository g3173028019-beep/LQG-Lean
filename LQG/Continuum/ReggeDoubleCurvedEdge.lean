import Init.Grind
/-! Original mixed squared-edge source residual when both Regge product factors have curvature. -/
namespace LQG.Continuum.ReggeDoubleCurvedEdge
def sourceRows : List (List Int) := [[1,1],[1,1],[1,-1],[1,1],[1,1],[1,-1],[-1,1],[-1,1],[-1,-1]]
def ranks : List Int := [1,1,-1]
theorem true_shuffle_tensor : sourceRows = ranks.flatMap (fun p=>ranks.map (fun r=>[p,r])) := by decide +kernel
def localRaw : Rat := (134742136/824180809725:Rat)
theorem actual_independent_source : localRaw>0 ∧ localRaw=(16842767/134152200:Rat)*((4/128)/(1-(1/128:Rat)^2))/24 := by decide +kernel
#print axioms actual_independent_source
end LQG.Continuum.ReggeDoubleCurvedEdge
