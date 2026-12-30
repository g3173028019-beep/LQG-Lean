import LQG.Geometry.CoherentPairTransitions
import LQG.Geometry.CoherentProjectedSquare
import LQG.Geometry.WedgeFlux

namespace LQG.Geometry.CoherentDotCoefficients
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.SpinFoam.Edge
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ALGauss LQG.Geometry.GeneralGraspCasimir
open LQG.Geometry.CoherentPairTransitions
open LQG.Geometry.CoherentGraspTransition (readPair T O)
open LQG.Geometry.CoherentGraspPairTerm (pairCoeff)
open LQG.Geometry.CoherentProjectedSquare (projected_operator normalized_operator)
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.PauliGrasp (Axis)

def ax : Fin 3→Axis := ![.x,.y,.z]
def D (n:ℕ) (i j:Fin 4) := dot (geomLegs (pairedSpins n n) i) (geomLegs (pairedSpins n n) j)
def firstTerm (g:SU2) (i j:Fin 4) (a:Axis) := T g i a*T g j a*complement g i j
def secondTerm (n:ℕ) (g:SU2) (i j:Fin 4) (a b:Axis) := pairCoeff n g i a b*pairCoeff n g j a b*(complement g i j)^2

def firstCoeff (g:SU2) (i j:Fin 4) : ℂ := ∑a:Fin 3,firstTerm g i j (ax a)
def secondCoeff (n:ℕ) (g:SU2) (i j:Fin 4) : ℂ := ∑a:Fin 3,∑b:Fin 3,secondTerm n g i j (ax a) (ax b)

theorem D_sum (n:ℕ) (i j:Fin 4) : D n i j=∑a:Fin 3,pairOp n i j (ax a) (ax a) := by rw [D,dot,Fin.sum_univ_three];rfl

theorem D_herm (n:ℕ) (i j:Fin 4) (hij:i≠j) : (D n i j)ᴴ=D n i j := by
  have h (a:Axis) : (geomLegs (pairedSpins n n) i a*geomLegs (pairedSpins n n) j a)ᴴ=geomLegs (pairedSpins n n) i a*geomLegs (pairedSpins n n) j a := by
    rw [conjTranspose_mul,legs_herm,legs_herm,legs_commute _ j i hij.symm]
  simp only [D,dot,conjTranspose_add,h]

theorem D_closed (n:ℕ) (i j:Fin 4) (v:SpinBasis (pairedSpins n n)→ℂ) (hv:gauss (geomLegs (pairedSpins n n)) v) : gauss (geomLegs (pairedSpins n n)) (D n i j*ᵥv) := by
  let s:=pairedSpins n n
  let G (b:Axis) := ∑ k,geomLegs s k b
  have h (k:Fin 4) (b c:Axis) : br (G b) (geomLegs s k c)=rot b c (geomLegs s k) := LQG.Geometry.FiniteLegGauss.total_br (dim s) (fun l=>LQG.Geometry.SpinParity.localSpin (s l)) (fun l=>local_lie (s l)) k b c
  intro a
  have hd:=LQG.Geometry.WedgeFlux.dot_invariant (geomLegs s i) (geomLegs s j) G (h i) (h j) a
  have hh : Commute (D n i j) (G a) := (sub_eq_zero.mp hd).symm
  change G a*ᵥ(D n i j*ᵥv)=0
  rw [mulVec_mulVec,←hh.eq,←mulVec_mulVec,show G a*ᵥv=0 from hv a,mulVec_zero]

theorem insert_dot (n:ℕ) (g:SU2) (i j:Fin 4) (hij:i≠j) :
    let s:=pairedSpins (n+1) (n+1)
    star (coherentBasis s dirs) ⬝ᵥ(D (n+1) i j*ᵥcoherentBasis s (fun l=>g*dirs l))=
      (n+1:ℂ)^2*firstCoeff g i j*kernel (pairedSpins n n) dirs g := by
  let s:=pairedSpins (n+1) (n+1)
  let u:=coherentBasis s dirs
  let v:=coherentBasis s (fun l=>g*dirs l)
  change readPair u v (D (n+1) i j)=_
  have hh (A:Fin 3→Mat (SpinBasis s)) : readPair u v (∑a,A a)=∑a,readPair u v (A a) := by simp only [readPair,sum_mulVec,dotProduct_sum]
  rw [D_sum,hh]
  have h (a:Fin 3) : readPair u v (pairOp (n+1) i j (ax a) (ax a))=(n+1:ℂ)^2*firstTerm g i j (ax a)*kernel (pairedSpins n n) dirs g := pair_first n g i j hij _ _
  simp_rw [h]
  unfold firstCoeff
  simp only [Finset.mul_sum,Finset.sum_mul]

theorem insert_dot_square (n:ℕ) (g:SU2) (i j:Fin 4) (hij:i≠j) :
    let s:=pairedSpins (n+2) (n+2)
    star (coherentBasis s dirs) ⬝ᵥ((D (n+2) i j*D (n+2) i j)*ᵥcoherentBasis s (fun l=>g*dirs l))=
      (n+2:ℂ)^4*secondCoeff n g i j*kernel (pairedSpins n n) dirs g := by
  let s:=pairedSpins (n+2) (n+2)
  let u:=coherentBasis s dirs
  let v:=coherentBasis s (fun l=>g*dirs l)
  change readPair u v (D (n+2) i j*D (n+2) i j)=_
  have hh (A:Fin 3→Mat (SpinBasis s)) : readPair u v (∑a,A a)=∑a,readPair u v (A a) := by simp only [readPair,sum_mulVec,dotProduct_sum]
  rw [D_sum,Finset.sum_mul_sum,hh]
  simp_rw [hh]
  have h (a b:Fin 3) : readPair u v (pairOp (n+2) i j (ax a) (ax a)*pairOp (n+2) i j (ax b) (ax b))=(n+2:ℂ)^4*secondTerm n g i j (ax a) (ax b)*kernel (pairedSpins n n) dirs g := pair_second n g i j hij _ _ _ _
  simp_rw [h]
  unfold secondCoeff
  simp only [Finset.mul_sum,Finset.sum_mul]

theorem firstCoeff_square (g:SU2) (i j:Fin 4) : (firstCoeff g i j)^2=∑a:Fin 3,∑b:Fin 3,firstTerm g i j (ax a)*firstTerm g i j (ax b) := by rw [firstCoeff,pow_two,Finset.sum_mul_sum]

#print axioms D_closed
#print axioms insert_dot
#print axioms insert_dot_square
end
end LQG.Geometry.CoherentDotCoefficients
