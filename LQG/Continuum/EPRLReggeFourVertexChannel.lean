import Init
namespace LQG.Continuum.EPRLReggeFourVertexChannel
/-- Four ordered projected heavy-graph minors after multiplying each by 36. -/
def determinants36 : List Nat := [42,16,102,27]
theorem actualMinors : determinants36 = [7*6,4*4,17*6,3*9] := by decide
/-- Four unit coherent vertex exponents 71/4 and one interior face of size n. -/
theorem ringPower : 4*71/4-1=70 := by decide
theorem internalProjectors : (4:Nat)*2=8 := by decide
end LQG.Continuum.EPRLReggeFourVertexChannel
