import LQG.Geometry.FluxTetrahedron
import LQG.Continuum.EPRLNativeMetricDifferential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Genuine spacelike tetrahedron normal/area reconstruction on the
native geometric branch. Euclidean rest-frame edges are arbitrary,
nondegenerate; no regular tetrahedron symmetry is imposed. -/
noncomputable section
namespace LQG.Continuum.EPRLTetraShapeReconstruction
open Matrix LQG.Geometry.FluxTetrahedron
open scoped Matrix BigOperators
set_option maxHeartbeats 250000

def flux (u v w:V) : Fin 4→V :=
  ![face v w,face w u,face u v,-face v w-face w u-face u v]

def rods (u v w:V) : Fin 6→V := ![u,v,w,w-v,w-u,v-u]
def endpoints (i:Fin 6) : Fin 4×Fin 4 := ![(1,2),(2,0),(0,1),(0,3),(1,3),(2,3)] i
def fluxGram (u v w:V) (i j:Fin 4) : ℝ := flux u v w i ⬝ᵥ flux u v w j
def edgeSquare (u v w:V) (i:Fin 6) : ℝ := rods u v w i ⬝ᵥ rods u v w i
def triple (u v w:V) : ℝ := jac u v w ^2/8

theorem flux_closed (u v w:V) : (∑ i:Fin 4,flux u v w i)=0 := by
  simp [flux,Fin.sum_univ_four]

theorem fluxGram_row (u v w:V) (i:Fin 4) :
    (∑ j:Fin 4,fluxGram u v w i j)=0 := by
  simp only [fluxGram,← dotProduct_sum,flux_closed,dotProduct_zero]

theorem dual_flux_dots (u v w:V) :
    flux u v w 0 ⬝ᵥ u=jac u v w/2 ∧
    flux u v w 1 ⬝ᵥ u=0 ∧ flux u v w 2 ⬝ᵥ u=0 ∧
    flux u v w 0 ⬝ᵥ v=0 ∧ flux u v w 1 ⬝ᵥ v=jac u v w/2 ∧
    flux u v w 2 ⬝ᵥ v=0 ∧
    flux u v w 0 ⬝ᵥ w=0 ∧ flux u v w 1 ⬝ᵥ w=0 ∧
    flux u v w 2 ⬝ᵥ w=jac u v w/2 := by
  simp [flux,face,jac,cross_apply,vec3_dotProduct,Pi.smul_apply,Matrix.vecHead,Matrix.vecTail]
  ring_nf
  simp

theorem fluxGram_diagonal_pos (u v w:V) (h:jac u v w≠0) (i:Fin 4) :
    0<fluxGram u v w i i := by
  have hn : flux u v w i≠0 := by
    have hh := dual_flux_dots u v w
    intro hz
    fin_cases i
    · change flux u v w (0:Fin 4)=0 at hz
      have z:=hh.1; rw [hz,zero_dotProduct] at z; exact h (by linarith)
    · change flux u v w (1:Fin 4)=0 at hz
      have z:=hh.2.2.2.2.1; rw [hz,zero_dotProduct] at z; exact h (by linarith)
    · change flux u v w (2:Fin 4)=0 at hz
      have z:=hh.2.2.2.2.2.2.2.2; rw [hz,zero_dotProduct] at z; exact h (by linarith)
    · change flux u v w (3:Fin 4)=0 at hz
      have z : flux u v w 3 ⬝ᵥ u= -(jac u v w/2) := by
        change (-face v w-face w u-face u v) ⬝ᵥ u=_
        rw [sub_dotProduct,sub_dotProduct,neg_dotProduct]
        change -(flux u v w 0 ⬝ᵥ u)-(flux u v w 1 ⬝ᵥ u)-(flux u v w 2 ⬝ᵥ u)=_
        rw [hh.1,hh.2.1,hh.2.2.1]; ring
      rw [hz,zero_dotProduct] at z
      exact h (by linarith)
  unfold fluxGram
  rw [dotProduct]
  by_contra! hnpos
  apply hn
  ext k
  have hk : flux u v w i k * flux u v w i k ≤ ∑ k,flux u v w i k*flux u v w i k :=
    Finset.single_le_sum (fun k _=>mul_self_nonneg _) (Finset.mem_univ k)
  change flux u v w i k=0
  nlinarith

/-- The actual null-relation between the four oriented face vectors
is precisely their closure; no extra relation at a nondegenerate tetra. -/
theorem null_face_gram (u v w:V) (h:jac u v w≠0) (r:Fin 4→ℝ)
    (hr:∀ i, ∑ j:Fin 4, r j*fluxGram u v w i j=0) :
    ∀ i,r i=r 3 := by
  let z : V := ∑ j:Fin 4,r j • flux u v w j
  have hz (i:Fin 4) : flux u v w i ⬝ᵥ z=0 := by
    unfold z
    rw [dotProduct_sum]
    simp_rw [dotProduct_smul,smul_eq_mul]
    exact hr i
  have hz2 : z⬝ᵥz=0 := by
    calc
      z⬝ᵥz = (∑ j:Fin 4,r j • flux u v w j)⬝ᵥz := rfl
      _ = ∑ j:Fin 4,(r j • flux u v w j)⬝ᵥz := sum_dotProduct _ _ _
      _ = 0 := by simp only [smul_dotProduct,smul_eq_mul,hz,mul_zero,Finset.sum_const_zero]
  have hzero : z=0 := by
    ext k
    have hk : z k*z k≤∑ k,z k*z k := Finset.single_le_sum (fun k _=>mul_self_nonneg _) (Finset.mem_univ k)
    change z k=0
    change (∑ k,z k*z k)=0 at hz2
    nlinarith
  have hrepr : z=(r 0-r 3)•flux u v w 0+(r 1-r 3)•flux u v w 1+(r 2-r 3)•flux u v w 2 := by
    ext k
    simp [z,flux,Fin.sum_univ_four,Pi.smul_apply,smul_eq_mul]
    ring
  have hd:=dual_flux_dots u v w
  have he : (r 0-r 3)*(jac u v w/2)=0 ∧ (r 1-r 3)*(jac u v w/2)=0 ∧ (r 2-r 3)*(jac u v w/2)=0 := by
    have hu := congrArg (fun t:V=>t⬝ᵥu) (hrepr.symm.trans hzero)
    have hv := congrArg (fun t:V=>t⬝ᵥv) (hrepr.symm.trans hzero)
    have hw := congrArg (fun t:V=>t⬝ᵥw) (hrepr.symm.trans hzero)
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct] at hu hv hw
    rw [hd.1,hd.2.1,hd.2.2.1] at hu
    rw [hd.2.2.2.1,hd.2.2.2.2.1,hd.2.2.2.2.2.1] at hv
    rw [hd.2.2.2.2.2.2.1,hd.2.2.2.2.2.2.2.1,hd.2.2.2.2.2.2.2.2] at hw
    exact ⟨by simpa using hu,by simpa using hv,by simpa using hw⟩
  have hj : jac u v w/2≠0 := div_ne_zero h (by norm_num)
  intro i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp he.1).resolve_right hj)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp he.2.1).resolve_right hj)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp he.2.2).resolve_right hj)
  · rfl

/-- True cofactor reconstruction of all six metric rods. The flux
Gram determines the actual squared rods through its pair minors and
oriented triple product, not just a face-area coordinate count. -/
theorem edge_minor (u v w:V) (k:Fin 6) :
    2*(fluxGram u v w (endpoints k).1 (endpoints k).1*
       fluxGram u v w (endpoints k).2 (endpoints k).2-
       fluxGram u v w (endpoints k).1 (endpoints k).2^2)=
       triple u v w*edgeSquare u v w k := by
  fin_cases k <;> simp [fluxGram,flux,edgeSquare,rods,endpoints,triple,face,jac,cross_apply,vec3_dotProduct,
    Pi.smul_apply,Matrix.vecHead,Matrix.vecTail] <;> ring

def gramDet (u v w:V) : ℝ :=
  fluxGram u v w 0 0 * (fluxGram u v w 1 1 * fluxGram u v w 2 2-fluxGram u v w 1 2^2)-
  fluxGram u v w 0 1 * (fluxGram u v w 0 1 * fluxGram u v w 2 2-fluxGram u v w 0 2*fluxGram u v w 1 2)+
  fluxGram u v w 0 2 * (fluxGram u v w 0 1 * fluxGram u v w 1 2-fluxGram u v w 1 1*fluxGram u v w 0 2)

theorem gramDet_triple (u v w:V) : gramDet u v w = (triple u v w)^2 := by
  simp [gramDet,fluxGram,flux,triple,face,jac,cross_apply,vec3_dotProduct,
    Pi.smul_apply,Matrix.vecHead,Matrix.vecTail]
  ring

#print axioms null_face_gram
#print axioms edge_minor
#print axioms gramDet_triple
end LQG.Continuum.EPRLTetraShapeReconstruction
