import LQG.Geometry.CGPhysicalDecomposition
import LQG.Kinematics.PhysicalSpinCasimir

namespace LQG.Geometry.CGChannelFlux
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.SpinDiff
open LQG.Kinematics.Graph.SpinAxis (curve curve_zero)
open LQG.SpinFoam.Edge (PairIndex Channel sizeAt Coupled)
open LQG.Geometry.CGChannelMatrix
open LQG.Geometry.CGPhysicalDecomposition
open LQG.Geometry.ALFinite (Mat)

def pairJ (a b:ℕ) (d:Cartesian) : Mat (PairIndex a b) := fun p q=>
  J a d p.1 q.1*(1:Matrix (Fin (b+1)) (Fin (b+1)) ℂ) p.2 q.2+
  (1:Matrix (Fin (a+1)) (Fin (a+1)) ℂ) p.1 q.1*J b d p.2 q.2

theorem D_one (n:ℕ) : D n 1=1 := congrArg Subtype.val ((Lightlike.SU2.spinRep n).map_one)

theorem pair_tangent (a b:ℕ) (d:Cartesian) (p q:PairIndex a b) :
    HasDerivAt (fun t=>pairD a b (curve (direction d) t) p q) ((Complex.I •pairJ a b d) p q) 0 := by
  have hA : HasDerivAt (fun t=>D a (curve (direction d) t) p.1 q.1) ((Complex.I •J a d) p.1 q.1) 0 := spin_rotation_derivative a d p.1 q.1
  have hB : HasDerivAt (fun t=>D b (curve (direction d) t) p.2 q.2) ((Complex.I •J b d) p.2 q.2) 0 := spin_rotation_derivative b d p.2 q.2
  convert hA.mul hB using 1
  · funext t; rfl
  · simp only [curve_zero,D_one,Matrix.smul_apply,smul_eq_mul,pairJ]
    ring

theorem channel_flux (a b:ℕ) (k:Channel a b) (d:Cartesian) :
    pairJ a b d*channelMat a b k=channelMat a b k*J (sizeAt a b k) d := by
  let c:=sizeAt a b k
  let W:=channelMat a b k
  ext p j
  have hL : HasDerivAt (fun t=>(pairD a b (curve (direction d) t)*W) p j) (((Complex.I •pairJ a b d)*W) p j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum (fun q _=>(pair_tangent a b d p q).mul_const (W q j))
  have hR : HasDerivAt (fun t=>(W*D c (curve (direction d) t)) p j) ((W*(Complex.I •J c d)) p j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum (fun q _=>(spin_rotation_derivative c d q j).const_mul (W p q))
  have he : (fun t=>(pairD a b (curve (direction d) t)*W) p j)=fun t=>(W*D c (curve (direction d) t)) p j := by
    funext t
    exact congrFun (congrFun (channel_intertwines a b k (curve (direction d) t)) p) j
  rw [he] at hL
  have hh:=hL.unique hR
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at hh
  exact mul_left_cancel₀ Complex.I_ne_zero hh

def pairCas (a b:ℕ) : Mat (PairIndex a b) := pairJ a b .x*pairJ a b .x+pairJ a b .y*pairJ a b .y+pairJ a b .z*pairJ a b .z

def casValue (n:ℕ) : ℂ := ((n:ℂ)/2)*((n:ℂ)/2+1)

theorem channel_casimir (a b:ℕ) (k:Channel a b) : pairCas a b*channelMat a b k=casValue (sizeAt a b k) •channelMat a b k := by
  let c:=sizeAt a b k
  let W:=channelMat a b k
  have h (d:Cartesian) : pairJ a b d*pairJ a b d*W=W*(J c d*J c d) := by
    rw [Matrix.mul_assoc,channel_flux a b k d,←Matrix.mul_assoc,channel_flux a b k d,Matrix.mul_assoc]
  unfold pairCas
  rw [Matrix.add_mul,Matrix.add_mul,h,h,h,←Matrix.mul_add,←Matrix.mul_add]
  change W*LQG.Kinematics.Graph.SpinDiff.casimir c=_
  rw [casimir_from_rotations,Matrix.mul_smul,Matrix.mul_one]
  rfl

def coupledCas (a b:ℕ) : Mat (Coupled a b) := diagonal (fun q=>casValue (sizeAt a b q.1))

theorem cas_intertwines (a b:ℕ) : pairCas a b*coupling a b=coupling a b*coupledCas a b := by
  ext p q
  rcases q with ⟨k,j⟩
  rw [coupledCas,Matrix.mul_diagonal]
  have h:=congrArg (fun A:Matrix (PairIndex a b) (Fin (sizeAt a b k+1)) ℂ=>A p j) (channel_casimir a b k)
  change (pairCas a b*channelMat a b k) p j=casValue (sizeAt a b k)*channelMat a b k p j at h
  change (pairCas a b*channelMat a b k) p j=channelMat a b k p j*casValue (sizeAt a b k)
  exact h.trans (mul_comm _ _)

theorem casimir_diagonalization (a b:ℕ) : pairCas a b=coupling a b*coupledCas a b*(coupling a b)ᴴ := by rw [←cas_intertwines,Matrix.mul_assoc,coupling_right,Matrix.mul_one]

#print axioms pair_tangent
#print axioms channel_flux
#print axioms casimir_diagonalization
end
end LQG.Geometry.CGChannelFlux
