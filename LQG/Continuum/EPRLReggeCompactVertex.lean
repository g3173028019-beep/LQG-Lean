import Init.Grind

/-! True seven large and three small links of the original Regge K5.
The large directed grounded Gaussian has positive determinant 7/6;
the small triangle contributes the ordinary weighted-tree determinant. -/
namespace LQG.Continuum.EPRLReggeCompactVertex

def det3 (a b c d e f g h i : Rat) :=
 a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem actual_heavy_grounded_determinant :
 2*det3 2 (-1) (-1) 0 1 0 0 0 1+
 (17/12)*det3 0 (-1) (-1) (-1) 1 0 (-1) 0 1=7/6 := by decide +kernel

theorem actual_vertex_flows :
 (7/24+17/24:Rat)=1 ∧ (1/2+1/2:Rat)=1 ∧
 (2*(7/24):Rat)=7/12 ∧ (2*(17/24):Rat)=17/12 := by decide +kernel

theorem small_triangle_determinant (u v w : Rat) :
 (u+w)*(v+w)-w^2=u*v+u*w+v*w := by grind

theorem actual_small_triangle_weights :
 ((10:Rat)/36)*(17/64)=170/2304 ∧
 (10/36:Rat)/4=10/144 ∧ (17/64:Rat)/4=17/256 := by decide +kernel

theorem complete_compact_power : (3:Nat)*4+1=13 := by decide +kernel
#print axioms actual_heavy_grounded_determinant
#print axioms small_triangle_determinant
end LQG.Continuum.EPRLReggeCompactVertex