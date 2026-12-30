import LQG.Geometry.CoherentSecondTransition
import LQG.Geometry.CoherentGraspTransition

namespace LQG.Geometry.CoherentGraspPairTerm
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.SpinDiff (half)
open LQG.SpinFoam LQG.SpinFoam.Edge
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.FiniteLegLift
open LQG.Geometry.CoherentGraspReadout (productV oneAt place_tensor magLeg)
open LQG.Geometry.CoherentGraspTransition (readPair tensor_transition O T kernel_four)
open LQG.Geometry.CoherentTransition (transition)
open LQG.Geometry.CoherentSecondTransition (magnetic_second_transition)
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.SpinParity (localSpin index)
open LQG.Geometry.PauliGrasp (Axis)

theorem compound012 (s:Spins) (u v:∀i,dim s i→ℂ) (A A':Mat (dim s 0)) (B B':Mat (dim s 1)) (C C':Mat (dim s 2)) :
    readPair (productV s u) (productV s v) ((place (dim s) 0 A*place (dim s) 1 B*place (dim s) 2 C)*(place (dim s) 0 A'*place (dim s) 1 B'*place (dim s) 2 C'))=
      readPair (u 0) (v 0) (A*A')*readPair (u 1) (v 1) (B*B')*readPair (u 2) (v 2) (C*C')*(star (u 3) ⬝ᵥv 3) := by
  simp only [place_tensor,←LQG.Geometry.OrientedVertex.tensor_mul,tensor_transition,Fin.prod_univ_four]
  simp [LQG.Geometry.CoherentGraspReadout.oneAt,readPair]

def U (g:SU2) (i:Fin 4) (a b:Axis) : ℂ := transition (fun j=>(dirs i).val j 0) (fun j=>(g*dirs i).val j 0) (half (index a)*half (index b))

def pairCoeff (n:ℕ) (g:SU2) (i:Fin 4) (a b:Axis) : ℂ := T g i a*T g i b+(U g i a b*O g i-T g i a*T g i b)/(n+2:ℂ)

theorem pair_local (n:ℕ) (g:SU2) (i:Fin 4) (a b:Axis) :
    star (fun m=>D (n+2) (dirs i) m 0) ⬝ᵥ((localSpin (n+2) a*localSpin (n+2) b)*ᵥ(fun m=>D (n+2) (g*dirs i) m 0))=
      (n+2:ℂ)^2*pairCoeff n g i a b*O g i^n := by
  rw [magnetic_second_transition]
  change (n+2:ℂ)*U g i a b*O g i^(n+1)+(n+2:ℂ)*(n+1:ℂ)*T g i a*T g i b*O g i^n=_
  rw [pow_succ]
  unfold pairCoeff
  have h : (n+2:ℂ)≠0 := by exact_mod_cast (show n+2≠0 by omega)
  field_simp [h] <;> ring

def term (n:ℕ) (a b c:Axis) := geomLegs (pairedSpins n n) 0 a*geomLegs (pairedSpins n n) 1 b*geomLegs (pairedSpins n n) 2 c

theorem pair_term (n:ℕ) (g:SU2) (a b c a' b' c':Axis) :
    let s:=pairedSpins (n+2) (n+2)
    readPair (coherentBasis s dirs) (coherentBasis s (fun i=>g*dirs i)) (term (n+2) a b c*term (n+2) a' b' c')=
      (n+2:ℂ)^6*(pairCoeff n g 0 a a'*pairCoeff n g 1 b b'*pairCoeff n g 2 c c'*(O g 3)^2)*kernel (pairedSpins n n) dirs g := by
  let s:=pairedSpins (n+2) (n+2)
  let u:=magLeg s dirs
  let v:=magLeg s (fun i=>g*dirs i)
  change readPair (productV s u) (productV s v) ((place (dim s) 0 (localSpin (s 0) a)*place (dim s) 1 (localSpin (s 1) b)*place (dim s) 2 (localSpin (s 2) c))*(place (dim s) 0 (localSpin (s 0) a')*place (dim s) 1 (localSpin (s 1) b')*place (dim s) 2 (localSpin (s 2) c')))=_
  rw [compound012]
  have h0 : readPair (u 0) (v 0) (localSpin (s 0) a*localSpin (s 0) a')=(n+2:ℂ)^2*pairCoeff n g 0 a a'*O g 0^n := pair_local n g 0 a a'
  have h1 : readPair (u 1) (v 1) (localSpin (s 1) b*localSpin (s 1) b')=(n+2:ℂ)^2*pairCoeff n g 1 b b'*O g 1^n := pair_local n g 1 b b'
  have h2 : readPair (u 2) (v 2) (localSpin (s 2) c*localSpin (s 2) c')=(n+2:ℂ)^2*pairCoeff n g 2 c c'*O g 2^n := pair_local n g 2 c c'
  have h3 : star (u 3) ⬝ᵥv 3=O g 3^(n+2) := (magnetic_overlap (n+2) _ _).symm
  rw [h0,h1,h2,h3,kernel_four,pow_add]
  ring

#print axioms compound012
#print axioms pair_local
#print axioms pair_term
end
end LQG.Geometry.CoherentGraspPairTerm
