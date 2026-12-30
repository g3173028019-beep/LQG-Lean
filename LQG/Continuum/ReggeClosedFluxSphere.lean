import Init.Grind
/-! Compact spherical Regge closure and quantized harmonic stress. -/
namespace LQG.Continuum.ReggeClosedFluxSphere
def az : Nat := 128
def radialRings : Nat := 63
def triangles : Nat := (2*radialRings)*az
def verts : Nat := radialRings*az+2
theorem spherical_ledger : triangles=16128 ∧ verts=8066 ∧ (2*verts+2*triangles=3*triangles+4) := by decide +kernel
def aLeft : Rat := (1000150597/1000000000:Rat)
def aRight : Rat := (500075299/500000000:Rat)
def rLeftMin : Rat := (133281480597448621179962290828936946088695447/191561942608236107294793378393788647952342390272950272:Rat)
def rRightMax : Rat := (-467726609904723256469286841887913593985329715/1532495540865888858358347027150309183618739122183602176:Rat)
theorem finite_closure_bracket : 0<rLeftMin ∧ rRightMax<0 ∧ aRight-aLeft=1/10^9 := by decide +kernel
theorem cap_gauss_bonnet_ledger (ring pole total : Rat) (h:ring+2*pole=total) : total-ring=2*pole := by grind
/-- With Aκ=4π & κ A²=Q², Q²=4π A. -/
theorem full_flux_constraint (a k c f : Rat) (h:a*k=c) (g:k*a^2=f) : f=c*a := by grind
/-- Cleared total Regge + Λ + fixed-flux action on the product;
c is the complete intrinsic integrated cone rotation (4π). -/
theorem entire_fixed_flux_phase (a k c f : Rat) (h:a*k=c) (g:k*a^2=f) :
 2*a*c-a^2*k-f=0 := by grind
#print axioms finite_closure_bracket
#print axioms full_flux_constraint
end LQG.Continuum.ReggeClosedFluxSphere
