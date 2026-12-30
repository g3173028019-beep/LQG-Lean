import LQG.Kinematics.MeridianTensorWilsonTomography
import LQG.Kinematics.UnresolvedWilsonTwirlRotors
/-! Two genuinely different four-edge configurations can have EXACTLY the
same two based once-around holonomies at the south pole, not merely the
same characters or conjugacy classes, yet their proper-rotation-averaged
spin-one observables differ. The difference is transported through the
previously unobserved mixed lens connecting the poles. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [Lean.Grind.CommRing R]
def east:Spin R:=⟨tripod true .i,all_unit ..⟩
def phase (h:R) (hh:2*h=1):Spin R:=⟨Tetra.cyclicQ h .forward,Tetra.cyclic_unit h hh .forward⟩
def lensState (k:Spin R):Bank R:=fun i=>
  if i.1 then (if i.2 then k else east*k) else (if i.2 then 1 else east)
theorem primary_loops (k:Spin R) (i:Bool):loop (lensState k) i=east:=by
  cases i
  · change east*(1:Spin R)⁻¹=east;rw [inv_unit,unitR]
  · change east*k*k⁻¹=east;rw [assoc,inverseR,unitR]
theorem same_fundamental (k:Spin R):productState (lensState k)=0:=by
  unfold productState character;rw [primary_loops,primary_loops]
  dsimp [east,tripod,Q.tr];grind
theorem south_sees (k:Spin R):basedMix (lensState k) false= -2:=by
  change (loop (lensState k) false*loop (lensState k) true).val.tr=_
  rw [primary_loops,primary_loops]
  change ((tripod true .i).prod (tripod true .i)).tr=_
  dsimp [Q.tr,Q.prod,tripod,V.dot];grind
private theorem north (k:Spin R):
    basedMix (lensState k) true=(east⁻¹*(k⁻¹*east⁻¹*k)).val.tr:=by
  change (east⁻¹*(1:Spin R)⁻¹⁻¹*((east*k)⁻¹*k⁻¹⁻¹)).val.tr=_
  simp only [inv_inv,unitR,inv_mul]
theorem north_aligned:basedMix (lensState (1:Spin R)) true= -2:=by
  rw [north,inv_unit,unitL,unitR]
  change ((tripod true .i).bar.prod (tripod true .i).bar).tr=_
  dsimp [Q.tr,Q.prod,Q.bar,tripod,V.dot,V.neg];grind
theorem north_rotated (h:R) (hh:2*h=1):basedMix (lensState (phase h hh)) true=0:=by
  rw [north]
  change ((tripod true .i).bar.prod ((((Tetra.cyclicQ h .forward).bar.prod
    (tripod true .i).bar).prod (Tetra.cyclicQ h .forward)))).tr=_
  dsimp [tripod,Tetra.cyclicQ,Q.tr,Q.prod,Q.bar,V.neg,V.dot,V.scale,V.plus,V.cross];grind
theorem aligned_vector:properSum Sone (lensState (1:Spin R))=24:=by
  rw [first_measure,same_fundamental]
  dsimp only [power1,axisSquare]
  rw [south_sees,north_aligned,same_fundamental];grind
theorem rotated_vector (h:R) (hh:2*h=1):properSum Sone (lensState (phase h hh))=8:=by
  rw [first_measure,same_fundamental]
  dsimp only [power1,axisSquare];rw [south_sees,north_rotated,same_fundamental];grind
#print axioms primary_loops
#print axioms north_rotated
#print axioms aligned_vector
#print axioms rotated_vector
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
