import LQG.Kinematics.OrbitWilsonHaarMoments
/-! Exact norm loss of the cyclic spatial projection and its residual
overlap. Two shared-vertex Wilson words with independent relative
frames are not orthogonal: they remember the same two conjugacy
classes, contributing a disconnected 1/4 to the pair product.
The n-site averaged observable has mean square (n+3)/(4n);
in particular one vertex has norm square 1, four give 7/16. -/
namespace LQG.Kinematics.PetalOrientation.MixedOrbit
open Lean.Grind Tetra
open LQG.Kinematics.Trefoil.Fiber (Mean)
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def totalNorm (M:Mean R) (n:Nat):R:=M.I fun k=>M.I fun m=>addSites M k m n 0 (fun z=>z*z)
theorem first_affine (M:Mean R) (a b:R):M.I (fun x=>a+b*tr2 x)=a+b:=by
  rw [M.plus (Poly.constant a) ((Poly.constant b).mul poly_trace),M.norm,M.scale _ poly_trace,fundamental_square];grind
private theorem inv4:4*(4:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
private theorem inv12:12*(12:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
theorem midpoint_pair (k m:Spin R):
    4*midpoint k m*midpoint k m=tr2 k*tr2 m:=by dsimp [midpoint,tr2,Q.tr];grind
theorem common_class_term (M:Mean R):
    4*M.I (fun k=>M.I (fun m=>midpoint k m*midpoint k m))=1:=by
  have f (k:Spin R):(fun m=>midpoint k m*midpoint k m)=(fun m=>0+((4:R)⁻¹*tr2 k)*tr2 m):=by
    funext m;have e:=midpoint_pair k m;have a:=inv4 (R:=R);grind
  have z:(fun k=>M.I (fun m=>midpoint k m*midpoint k m))=(fun k=>0+(4:R)⁻¹*tr2 k):=by
    funext k;rw [f,first_affine]
  rw [z,first_affine];have a:=inv4 (R:=R);grind
theorem square_sum (M:Mean R) (n:Nat):4*totalNorm M n=size n*size n+3*size n:=by
  let t:R:=size n;let h:R:=(4:R)⁻¹;let e:R:=(12:R)⁻¹
  let A (k:Spin R):R:=4*t*(4-tr2 k)*e
  let B (k:Spin R):R:=t*t*h*tr2 k-t*(4-tr2 k)*e
  have f (k m:Spin R):addSites M k m n 0 (fun z=>z*z)=A k+B k*tr2 m:=by
    rw [add_square];have v:=midpoint_pair k m;have w:=inv4 (R:=R)
    dsimp only [A,B,t,h,e,variance];grind
  have inner (k:Spin R):M.I (fun m=>addSites M k m n 0 (fun z=>z*z))=A k+B k:=by
    rw [show (fun m=>addSites M k m n 0 (fun z=>z*z))=(fun m=>A k+B k*tr2 m) from funext (f k)]
    exact first_affine M _ _
  have affine:(fun k=>M.I (fun m=>addSites M k m n 0 (fun z=>z*z)))=
      (fun k=>12*t*e+(t*t*h-3*t*e)*tr2 k):=by
    funext k;rw [inner];dsimp only [A,B];grind
  unfold totalNorm;rw [affine,first_affine]
  have v:=inv4 (R:=R);have w:=inv12 (R:=R);dsimp only [t,h,e];grind
def projectedNorm (M:Mean R) (n:Nat):R:=(size n:R)⁻¹*(size n:R)⁻¹*totalNorm M n
theorem mean_square (M:Mean R) (n:Nat) (nonempty:(size n:R)≠0):
    4*size n*projectedNorm M n=size n+3:=by
  have a:=square_sum M n;have b:=Field.mul_inv_cancel nonempty;unfold projectedNorm;grind
theorem four_exact (M:Mean R):16*projectedNorm M 4=7:=by
  have s:(size 4:R)=4:=by dsimp [size];grind
  have a:=mean_square M 4 (by rw [s];grind);rw [s] at a;grind
theorem one_exact (M:Mean R):projectedNorm M 1=1:=by
  have s:(size 1:R)=1:=by dsimp [size];grind
  have a:=mean_square M 1 (by rw [s];grind);rw [s] at a;grind
#print axioms common_class_term
#print axioms mean_square
#print axioms four_exact
end LQG.Kinematics.PetalOrientation.MixedOrbit
