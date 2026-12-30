/- Algebraic Lorentzian vacuum condition for the compact hyperbolic Milne
   slices, circumcenter normal-plane decomposition, and shifted tangent
   filter. The hyperbolic geometry and actual physical point construction
   are analytic in the companion note. -/
namespace LQG.Geometry.QSDHyperbolicVacuumTwist
open Lean.Grind
variable {R:Type} [CommRing R]
-- Spatial scalar curvature -6 H² and K=H q satisfy vacuum ADM.
theorem milne_scalar (H:R) : -6*H*H+(3*H)*(3*H)-3*H*H=0 := by grind
-- Isotropic momentum tensor K^b_a − tr(K) δ^b_a = −2H δ^b_a.
theorem milne_momentum (H:R) : H-3*H = -2*H := by grind
-- If sphere center = w+sN, N²=1 and w perpendicular to N in Lorentz
-- inner product, its timelike plane projection has norm −(1+s²).
theorem plane_projection (w2 s:R) (hn : w2+s*s = -1) : w2= -(1+s*s) := by grind
-- Rotation by the prescribed link twist in the tangent basis preserves norm.
theorem tangent_shift (u v c s:R) (hu:u*u+v*v=1) (hc:c*c+s*s=1) :
 (c*u+s*v)*(c*u+s*v)+(c*v-s*u)*(c*v-s*u)=1 := by grind
#print axioms milne_scalar
#print axioms milne_momentum
#print axioms plane_projection
#print axioms tangent_shift
end LQG.Geometry.QSDHyperbolicVacuumTwist
