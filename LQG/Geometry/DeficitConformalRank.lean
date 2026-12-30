import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.DeficitConformalRank
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
def leg (a b:V R)(x y:R):V R:=times (x+y) (minus b a)
def ph (g:V R)(t:R)(p:V R):R:=t+dot g p
theorem face_stokes (a b c g:V R)(t:R):plus (leg a b (ph g t a) (ph g t b)) (plus (leg b c (ph g t b) (ph g t c)) (leg c a (ph g t c) (ph g t a)))=cross (cross (minus b a) (minus c a)) g:=by simp only [leg,ph,times,plus,minus,cross,dot,V.mk.injEq];grind
def curlFace (u v:V R)(a b c:R):V R:=plus (times a u) (plus (times b (minus v u)) (times (-c) v))
theorem only_scale (u v:V R)(a b c:R):cross (curlFace u v a b c) v=times (a-b) (cross u v) ∧ cross u (curlFace u v a b c)=times (b-c) (cross u v):=by constructor <;> simp only [curlFace,plus,times,minus,cross,V.mk.injEq] <;> grind
#print axioms face_stokes
#print axioms only_scale
end LQG.Geometry.DeficitConformalRank
