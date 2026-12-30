import LQG.Geometry.HeronReducedFlux
import LQG.Geometry.PairedInverseTransfer
/-! Genuine half-integral lower cut and unequal face sums in a four-spin
tetrahedron: angular difference factors cannot simply be dropped. All
three monotone angular factors and the radial endpoint bounds are derived. -/
namespace LQG.Geometry.HeronBondGeometry
open Lean.Grind Std
open LQG.Geometry.PairedGapFactors
open LQG.Geometry.PairedInverseTransfer (positive_phi)
open LQG.Geometry.VolumeClassicalEnvelope (sqmon nn_sq)
open LQG.Geometry.FourFaceVolumeTrace (divide)
open LQG.Geometry.HeronReducedFlux (triangle)

def angular (t k:Rat):Rat:=(k^2-t^2)/k^2
def lowerFactor (u v k:Rat):Rat:=phi k*angular u k*angular v k
def link (u v a b:Rat) (s:Nat):Rat:=lowerFactor u v (u+(s:Rat))*gamma a b (u+(s:Rat))
theorem angular_id (t k:Rat) (kp:0<k):k^2*angular t k=k^2-t^2 := by
 have h:=OrderedRing.mul_pos kp kp;exact divide _ _ (by grind)
theorem angular_inc (t x y:Rat) (t0:0≤t) (tx:t<x) (xy:x≤y):
 0<angular t x ∧ angular t x≤angular t y := by
 have xp:0<x:=by grind
 have yp:0<y:=by grind
 have px:=OrderedRing.mul_pos xp xp;have py:=OrderedRing.mul_pos yp yp
 have a:=angular_id t x xp;have b:=angular_id t y yp
 have d:=OrderedRing.mul_pos (show 0<x-t by grind) (show 0<x+t by grind)
 have ax:0<angular t x:=by
   apply Classical.byContradiction;intro H
   have z:=OrderedRing.mul_nonneg (show 0≤x^2 by grind) (show 0≤ -angular t x by grind);grind
 have h:=sqmon (show 0≤x by grind) xy
 have q:=OrderedRing.mul_nonneg h (nn_sq t)
 have eq:(x^2*y^2)*(angular t y-angular t x)=t^2*(y^2-x^2):=by
   calc _=x^2*(y^2*angular t y)-y^2*(x^2*angular t x):=by grind
        _=_:=by rw [a,b];grind
 refine ⟨ax,?_⟩;apply Classical.byContradiction;intro no
 have z:=OrderedRing.mul_pos (OrderedRing.mul_pos (show 0<x^2 by grind) (show 0<y^2 by grind)) (show 0<angular t x-angular t y by grind);grind

theorem angular_law (u v x y:Rat) (hv:0≤v) (hu:v≤u) (ux:u<x) (hx:1≤x) (xy:x≤y):
 0<lowerFactor u v x ∧ lowerFactor u v x≤lowerFactor u v y := by
 have a:=angular_inc u x y (by grind) ux xy
 have b:=angular_inc v x y hv (by grind) xy
 have c:=positive_phi x hx;have d:=phi_increasing x y hx xy
 have e:=product_nn (phi x) (angular u x) (phi y) (angular u y) (by grind) (by grind) d a.2
 have p:=OrderedRing.mul_pos c a.1
 exact ⟨OrderedRing.mul_pos p b.1,product_nn _ _ _ _ (by grind) (by grind) e b.2⟩

theorem lower_id (u v k:Rat) (hk:1≤k):
 (4*k^2-1)*lowerFactor u v k=(k^2-u^2)*(k^2-v^2) := by
 have h:=phi_denom k hk
 have a:=angular_id u k (by grind);have b:=angular_id v k (by grind)
 unfold lowerFactor
 calc _=((4*k^2-1)*phi k)*(angular u k*angular v k):=by grind
      _=(k^2*angular u k)*(k^2*angular v k):=by rw [h.2.1];grind
      _=_:=by rw [a,b]

theorem lower_floor (u v k:Rat) (hv:0≤v) (hu:v≤u) (uk:u<k) (hk:1≤k):
 (k-u)^2≤4*lowerFactor u v k := by
 have kp:0<k:=by grind
 have ks:=OrderedRing.mul_pos kp (show 0<k-u by grind)
 have u1:=OrderedRing.mul_nonneg (show 0≤u by grind) (show 0≤k-u by grind)
 have u2:=sqmon hv hu
 have z:=product_nn (k*(k-u)) (k*(k-u)) (k^2-u^2) (k^2-v^2) (by grind) (by grind) (by grind) (by grind)
 have id:=lower_id u v k hk
 have fq:0<lowerFactor u v k:=(angular_law u v k k hv hu uk hk (by grind)).1
 apply Classical.byContradiction;intro no
 have q:=OrderedRing.mul_pos (OrderedRing.mul_pos kp kp) (show 0<(k-u)^2-4*lowerFactor u v k by grind);grind

/-- Normalization check against the true two-pair Wigner-Eckart transition
norms. This equation is symmetric under each pair's order. -/
theorem heron_normalization (j l r s u v a b k:Rat) (hk:1≤k)
 (diffs:(k^2-u^2)*(k^2-v^2)=(k^2-(j-l)^2)*(k^2-(r-s)^2))
 (sums:(a^2-k^2)*(b^2-k^2)=((j+l+1)^2-k^2)*((r+s+1)^2-k^2)) :
 (4*k^2-1)*(lowerFactor u v k*gamma a b k)=triangle j l k*triangle r s k := by
 unfold gamma triangle
 calc _=((4*k^2-1)*lowerFactor u v k)*((a^2-k^2)*(b^2-k^2)):=by grind
      _=_:=by rw [lower_id u v k hk,diffs,sums];grind
#print axioms angular_law
#print axioms lower_floor
#print axioms heron_normalization
end LQG.Geometry.HeronBondGeometry
