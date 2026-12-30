import LQG.Kinematics.TripletWilsonTraceLaw
import LQG.Kinematics.SpatialWilsonWordNorm
/-! Gram elements of the four true vertex readings in the vector (spin
one) channel: diagonal 1, distinct vertices 1/9. This replaces the
incorrect fiction that different shared basepoints carry independent
loop words. The physically induced cyclic projection has norm square
1/3, in contrast to 7/16 in the fundamental channel. -/
namespace LQG.Kinematics.PetalOrientation.MixedOrbit
open Lean.Grind Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.Trefoil.Fiber (Mean)
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def vecWord (k m a b:Spin R):R:=vectorChar (rebase a m*rebase b k)
def vecSquare (x:Spin R):R:=vectorChar x*vectorChar x
theorem polynomial_char:Poly (vectorChar (R:=R)):=by
  rw [show (vectorChar:Spin R→R)=(fun x=>tr2 x-1) from funext is_triplet]
  exact poly_trace.sub (Poly.constant 1)
theorem to_insert (k m a b:Spin R):vecWord k m a b=vectorChar ((a*rebase b k*a⁻¹)*m):=by
  have t:=measured k m a b
  unfold vecWord;rw [is_triplet,is_triplet];unfold tr2;change word k m a b*word k m a b-1=_
  rw [t];rfl
theorem translation (M:Mean R) (k a b:Spin R):
    M.I (fun m=>vecWord k m a b*vecWord k m a b)=1:=by
  have p:Poly (vecSquare (R:=R)):=polynomial_char.mul polynomial_char
  simp only [to_insert]
  simpa only [vecSquare] using (M.shift p (a*rebase b k*a⁻¹)).trans (unit_triplet M)
theorem read_poly (k m b:Spin R):Poly (fun a=>vecWord k m a b):=by
  have eq:(fun a=>vecWord k m a b)=(fun a=>probe (rebase b k) m a*probe (rebase b k) m a-1):=by
    funext a;rw [to_insert,is_triplet];rfl
  rw [eq];exact ((Poly.observe _ _).mul (Poly.observe _ _)).sub (Poly.constant 1)
def classMean (k m:Spin R):R:=(3:R)⁻¹*vectorChar k*vectorChar m
theorem local_mean (M:Mean R) (k m b:Spin R):M.I (fun a=>vecWord k m a b)=classMean k m:=by
  simp only [to_insert]
  have g:=channel_triplet M (rebase b k) m
  have t:vectorChar (rebase b k)=vectorChar k:=by rw [is_triplet,is_triplet];unfold tr2;rw [based_trace]
  rw [t] at g;have j:=Field.mul_inv_cancel (a:=(3:R)) (by grind);unfold classMean;grind
def sameSite (M:Mean R):R:=M.I fun k=>M.I fun a=>M.I fun b=>M.I fun m=>vecWord k m a b*vecWord k m a b
theorem diagonal (M:Mean R):sameSite M=1:=by unfold sameSite;simp only [translation,M.norm]
def crossSite (M:Mean R):R:=M.I fun k=>M.I fun m=>M.I fun b=>M.I fun a=>M.I fun d=>M.I fun c=>
    vecWord k m a b*vecWord k m c d
theorem different (M:Mean R):9*crossSite M=1:=by
  have sep (k m a b d:Spin R):M.I (fun c=>vecWord k m a b*vecWord k m c d)=
      vecWord k m a b*classMean k m:=by rw [M.scale _ (read_poly k m d),local_mean]
  have second (k m b:Spin R):M.I (fun a=>vecWord k m a b*classMean k m)=classMean k m*classMean k m:=by
    rw [show (fun a=>vecWord k m a b*classMean k m)=(fun a=>classMean k m*vecWord k m a b) from funext (fun x=>by grind),
      M.scale _ (read_poly _ _ _),local_mean]
  let h:R:=(3:R)⁻¹
  have one (k:Spin R):M.I (fun m=>classMean k m*classMean k m)=h*h*vecSquare k:=by
    have p:Poly (vecSquare (R:=R)):=polynomial_char.mul polynomial_char
    rw [show (fun m=>classMean k m*classMean k m)=(fun m=>(h*h*vecSquare k)*vecSquare m) from
      funext (fun m=>by dsimp [classMean,vecSquare,h];grind),M.scale _ p,show M.I vecSquare=1 from unit_triplet M]
    grind
  unfold crossSite;simp only [sep,M.norm,second,one];rw [M.scale (h*h) (f:=vecSquare) (polynomial_char.mul polynomial_char),
    show M.I vecSquare=1 from unit_triplet M];have div:=Field.mul_inv_cancel (a:=(3:R)) (by grind);dsimp only [h];grind
open LQG.Kinematics.Trefoil.TorusKnot.Intersection.Four
def gram (M:Mean R) (i j:Mark):R:=if i=j then sameSite M else crossSite M
def orbitSquare (M:Mean R):R:=fourMean fun i=>fourMean fun j=>gram M i j
theorem actual_vector_projection (M:Mean R):3*orbitSquare M=1:=by
  have a:=different M;have b:=diagonal M;have v:=Field.mul_inv_cancel (a:=(4:R)) (by grind)
  dsimp [orbitSquare,fourMean,gram];grind
#print axioms diagonal
#print axioms different
#print axioms actual_vector_projection
end LQG.Kinematics.PetalOrientation.MixedOrbit
