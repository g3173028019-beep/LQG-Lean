import LQG.Geometry.CoherentTransition
import LQG.Geometry.CoherentSaddlePhase

namespace LQG.Geometry.CoherentGraspTransition
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.SpinDiff (half)
open LQG.SpinFoam LQG.SpinFoam.Edge
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.FiniteLegLift
open LQG.Geometry.CoherentGraspReadout (productV tensor_act product_inner oneAt place_tensor magLeg)
open LQG.Geometry.CoherentTransition (transition magnetic_transition)
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentSaddlePhase (base kernel_power)
open LQG.Geometry.SpinParity (localSpin index)
open LQG.Geometry.PauliGrasp (Axis)

def readPair {m:Type} [Fintype m] (u v:m→ℂ) (A:Mat m) := star u ⬝ᵥ(A*ᵥv)

theorem tensor_transition (s:Spins) (A:∀i,Mat (dim s i)) (u v:∀i,dim s i→ℂ) :
    readPair (productV s u) (productV s v) (LQG.Geometry.OrientedVertex.tensor s A)=∏i,readPair (u i) (v i) (A i) := by
  unfold readPair;rw [tensor_act,product_inner]

theorem three012 (s:Spins) (u v:∀i,dim s i→ℂ) (A:Mat (dim s 0)) (B:Mat (dim s 1)) (C:Mat (dim s 2)) :
    readPair (productV s u) (productV s v) (place (dim s) 0 A*place (dim s) 1 B*place (dim s) 2 C)=
      readPair (u 0) (v 0) A*readPair (u 1) (v 1) B*readPair (u 2) (v 2) C*(star (u 3) ⬝ᵥv 3) := by
  rw [place_tensor,place_tensor,place_tensor,←LQG.Geometry.OrientedVertex.tensor_mul,←LQG.Geometry.OrientedVertex.tensor_mul,tensor_transition,Fin.prod_univ_four]
  simp [CoherentGraspReadout.oneAt,readPair]

def O (g:SU2) (i:Fin 4) : ℂ := herm (ray (dirs i)) (ray (g*dirs i))
def T (g:SU2) (i:Fin 4) (a:Axis) : ℂ := transition (fun j=>(dirs i).val j 0) (fun j=>(g*dirs i).val j 0) (half (index a))

def Q (n:ℕ) := grasp (geomLegs (pairedSpins n n)) (0,1,2)

def coeff (g:SU2) : ℂ :=
    (T g 0 .x*T g 1 .y*T g 2 .z+T g 0 .y*T g 1 .z*T g 2 .x+T g 0 .z*T g 1 .x*T g 2 .y-
     T g 0 .x*T g 1 .z*T g 2 .y-T g 0 .z*T g 1 .y*T g 2 .x-T g 0 .y*T g 1 .x*T g 2 .z)*O g 3

theorem kernel_four (n:ℕ) (g:SU2) : kernel (pairedSpins n n) dirs g=O g 0^n*O g 1^n*O g 2^n*O g 3^n := by
  rw [kernel_overlap,Fin.prod_univ_four]
  rfl

theorem insert_term (n:ℕ) (g:SU2) (a b c:Axis) :
    let s:=pairedSpins (n+1) (n+1)
    readPair (coherentBasis s dirs) (coherentBasis s (fun i=>g*dirs i)) (geomLegs s 0 a*geomLegs s 1 b*geomLegs s 2 c)=
      (n+1:ℂ)^3*(T g 0 a*T g 1 b*T g 2 c*O g 3)*kernel (pairedSpins n n) dirs g := by
  let s:=pairedSpins (n+1) (n+1)
  let u:=magLeg s dirs
  let v:=magLeg s (fun i=>g*dirs i)
  change readPair (productV s u) (productV s v) (place (dim s) 0 (localSpin (s 0) a)*place (dim s) 1 (localSpin (s 1) b)*place (dim s) 2 (localSpin (s 2) c))=_
  rw [three012]
  have h0 : readPair (u 0) (v 0) (localSpin (s 0) a)=(n+1:ℂ)*T g 0 a*O g 0^n := magnetic_transition n _ _ a
  have h1 : readPair (u 1) (v 1) (localSpin (s 1) b)=(n+1:ℂ)*T g 1 b*O g 1^n := magnetic_transition n _ _ b
  have h2 : readPair (u 2) (v 2) (localSpin (s 2) c)=(n+1:ℂ)*T g 2 c*O g 2^n := magnetic_transition n _ _ c
  have h3 : star (u 3) ⬝ᵥv 3=O g 3^(n+1) := (magnetic_overlap (n+1) _ _).symm
  rw [h0,h1,h2,h3,kernel_four,pow_succ]
  ring

theorem insert_grasp (n:ℕ) (g:SU2) :
    let s:=pairedSpins (n+1) (n+1)
    star (coherentBasis s dirs) ⬝ᵥ(Q (n+1)*ᵥcoherentBasis s (fun i=>g*dirs i))=
      (n+1:ℂ)^3*coeff g*kernel (pairedSpins n n) dirs g := by
  let s:=pairedSpins (n+1) (n+1)
  change readPair (coherentBasis s dirs) (coherentBasis s (fun i=>g*dirs i)) (Q (n+1))=_
  have hadd (A B:Mat (SpinBasis s)) : readPair (coherentBasis s dirs) (coherentBasis s (fun i=>g*dirs i)) (A+B)=readPair (coherentBasis s dirs) (coherentBasis s (fun i=>g*dirs i)) A+readPair (coherentBasis s dirs) (coherentBasis s (fun i=>g*dirs i)) B := by simp only [readPair,add_mulVec,dotProduct_add]
  have hsub (A B:Mat (SpinBasis s)) : readPair (coherentBasis s dirs) (coherentBasis s (fun i=>g*dirs i)) (A-B)=readPair (coherentBasis s dirs) (coherentBasis s (fun i=>g*dirs i)) A-readPair (coherentBasis s dirs) (coherentBasis s (fun i=>g*dirs i)) B := by simp only [readPair,sub_mulVec,dotProduct_sub]
  simp only [Q,grasp,hadd,hsub,coeff]
  dsimp only [s]
  simp_rw [insert_term]
  ring

theorem coeff_one : coeff 1=2/27 := by
  have h:=insert_grasp 0 (1:SU2)
  dsimp only at h
  simp only [one_mul, Nat.cast_zero, zero_add, one_pow, kernel_one] at h
  have hu:=LQG.Geometry.CoherentGraspReadout.explicit_unprojected_readout 1
  change star (coherentBasis (pairedSpins 1 1) dirs) ⬝ᵥ(Q 1*ᵥcoherentBasis (pairedSpins 1 1) dirs)=_ at hu
  rw [hu] at h
  norm_num at h ⊢
  exact h.symm

#print axioms three012
#print axioms insert_grasp
#print axioms coeff_one
end
end LQG.Geometry.CoherentGraspTransition
