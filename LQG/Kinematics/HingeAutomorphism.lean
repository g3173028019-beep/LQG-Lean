import LQG.Kinematics.BentPolygonalPaths
import LQG.Kinematics.UnitarySurfaceFlux
/-! The genuine PL hinge and its inverse act by mutually inverse
isometries on AL L². At a crossing, inversion undoes the geometric kink
and rejoins the original two collinear transports; it is crucial that
we do not assume such identities on arbitrary raw coordinate arrays. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Hinge.Bend
open MeasureTheory Surface
open LQG.Kinematics.Graph.Infinite (edgeLaw)
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
variable {n:Plane} (B:Hinge.Bend n)

def inverse : Hinge.Bend n where
  motion := B.motion.symm
  height x := by simpa using (B.height (B.motion.symm x)).symm
  fixed x z := B.motion.injective (by simpa using (B.fixed x z).symm)
@[simp] theorem inverse_inverse : B.inverse.inverse=B := by cases B; rfl

theorem point_inverse (x:Point) : B.inverse.points (B.points x)=x := by
  by_cases hx:0<n x <;> simp [points,hx,B.height,inverse]
def pointEquiv : Point≃Point where
  toFun := B.points
  invFun := B.inverse.points
  left_inv := B.point_inverse
  right_inv x := by simpa only [inverse_inverse] using B.inverse.point_inverse x

private theorem hit_left {p q:Point} (h:n p=0) : hit n p q=p := by
  simp [hit,h]
private theorem hit_right {p q:Point} (h:n q=0) (nz:n p≠0) : hit n p q=q := by
  simp [hit,h,neg_ne_zero.mpr nz,nz]

theorem rejoin (a:Frames) : B.inverse.word (B.word (field a))=field a := by
  funext s; rcases s with ⟨x,y⟩
  have undo (p:Point) : B.motion (B.inverse.motion p)=p := B.motion.apply_symm_apply p
  by_cases hx:0<n x <;> by_cases hy:0<n y
  · simp only [word,Prod.fst,Prod.snd,B.inverse.height,hx,hy,ite_true,undo]
  · let p := hit n x y
    have ne : n y≠n x := by linarith
    have hp : n p=0 := hit_zero ne
    have z : ¬0<n p := by rw [hp]; simp
    have nz : n (B.inverse.motion x)≠0 := by rw [B.inverse.height]; linarith
    change _=field a (x,y)
    simp only [word,Prod.fst,Prod.snd,←show p=hit n x y from rfl,hx,hy,ite_true,ite_false,B.inverse.height,z,
      hit_right hp nz,unit,inv_mul_cancel,one_mul,mul_one,undo]
    change field a (x,p)*field a (p,y)=field a (x,y)
    exact join a x p y (hit_mem n x y)
  · let p := hit n x y
    have ne : n y≠n x := by linarith
    have hp : n p=0 := hit_zero ne
    have z : ¬0<n p := by rw [hp]; simp
    simp only [word,Prod.fst,Prod.snd,←show p=hit n x y from rfl,hx,hy,ite_true,ite_false,B.inverse.height,z,
      hit_left hp,unit,one_mul,mul_one,undo]
    change field a (x,p)*field a (p,y)=field a (x,y)
    exact join a x p y (hit_mem n x y)
  · simp [word,hx,hy]

def U : GlobalH →ₗᵢ[ℂ] GlobalH := Lp.compMeasurePreservingₗᵢ ℂ _ B.preserves_AL

theorem pull_inverse (v:GlobalH) : B.U (B.inverse.U v)=v := by
  apply Surface.quotientPull.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)) =
    Lp.compMeasurePreserving _ _ v
  simp only [← Lp.compMeasurePreserving_comp_apply]
  have eq : B.inverse.word ∘ B.word ∘ field=field := funext (fun a=>B.rejoin a)
  have repl {f g:Frames→Segment→SU2} (m:MeasurePreserving f (edgeLaw Flag) law)
      (k:MeasurePreserving g (edgeLaw Flag) law) (e:f=g) :
      Lp.compMeasurePreserving f m v=Lp.compMeasurePreserving g k v := by subst g; rfl
  exact repl _ _ eq
def unitary : GlobalH ≃ₗᵢ[ℂ] GlobalH := LinearIsometryEquiv.ofSurjective B.U (fun v=>⟨B.inverse.U v,B.pull_inverse v⟩)

#print axioms rejoin
#print axioms unitary
end LQG.Kinematics.Graph.PL.Hinge.Bend
