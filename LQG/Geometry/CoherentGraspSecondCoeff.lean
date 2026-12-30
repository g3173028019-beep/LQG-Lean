import LQG.Geometry.CoherentGraspPairTerm

namespace LQG.Geometry.CoherentGraspSecondCoeff
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph
open LQG.SpinFoam.Edge
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.CoherentGraspTransition (Q readPair O T coeff)
open LQG.Geometry.CoherentGraspPairTerm
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.PauliGrasp (Axis)

def word : Fin 6→Axis×Axis×Axis := ![(.x,.y,.z),(.y,.z,.x),(.z,.x,.y),(.x,.z,.y),(.z,.y,.x),(.y,.x,.z)]
def sign (p:Fin 6) : ℂ := if p.val<3 then 1 else -1

def wordTerm (n:ℕ) (p:Fin 6) := term n (word p).1 (word p).2.1 (word p).2.2

def baseTerm (g:SU2) (p:Fin 6) := T g 0 (word p).1*T g 1 (word p).2.1*T g 2 (word p).2.2*O g 3

def pairTerm (n:ℕ) (g:SU2) (p q:Fin 6) :=
  pairCoeff n g 0 (word p).1 (word q).1*pairCoeff n g 1 (word p).2.1 (word q).2.1*pairCoeff n g 2 (word p).2.2 (word q).2.2*(O g 3)^2

def coeff2 (n:ℕ) (g:SU2) : ℂ := ∑ p:Fin 6,∑ q:Fin 6,sign p*sign q*pairTerm n g p q

theorem Q_sum (n:ℕ) : Q n=∑ p:Fin 6,sign p • wordTerm n p := by
  rw [Q,grasp,Fin.sum_univ_six]
  norm_num [wordTerm,term,word,sign,sub_eq_add_neg]
  <;> abel

theorem coeff_sum (g:SU2) : coeff g=∑ p:Fin 6,sign p*baseTerm g p := by
  rw [coeff,Fin.sum_univ_six]
  norm_num [baseTerm,word,sign]
  <;> ring

theorem coeff_square (g:SU2) : (coeff g)^2=∑p:Fin 6,∑q:Fin 6,sign p*sign q*(baseTerm g p*baseTerm g q) := by
  rw [coeff_sum,pow_two,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem insert_grasp_square (n:ℕ) (g:SU2) :
    let s:=pairedSpins (n+2) (n+2)
    star (coherentBasis s dirs) ⬝ᵥ((Q (n+2)*Q (n+2))*ᵥcoherentBasis s (fun i=>g*dirs i))=
      (n+2:ℂ)^6*coeff2 n g*kernel (pairedSpins n n) dirs g := by
  let s:=pairedSpins (n+2) (n+2)
  let u:=coherentBasis s dirs
  let v:=coherentBasis s (fun i=>g*dirs i)
  change readPair u v (Q (n+2)*Q (n+2))=_
  have hsum (A:Fin 6→Mat (SpinBasis s)) : readPair u v (∑ p,A p)=∑ p,readPair u v (A p) := by simp only [readPair,sum_mulVec,dotProduct_sum]
  have hscale (r:ℂ) (A:Mat (SpinBasis s)) : readPair u v (r • A)=r*readPair u v A := by simp only [readPair,smul_mulVec,dotProduct_smul,smul_eq_mul]
  rw [Q_sum,Finset.sum_mul_sum,hsum]
  simp_rw [hsum,smul_mul_smul_comm,hscale]
  have h (p q:Fin 6) : readPair u v (wordTerm (n+2) p*wordTerm (n+2) q)=(n+2:ℂ)^6*pairTerm n g p q*kernel (pairedSpins n n) dirs g :=
    pair_term n g (word p).1 (word p).2.1 (word p).2.2 (word q).1 (word q).2.1 (word q).2.2
  simp_rw [h]
  unfold coeff2
  simp only [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

#print axioms Q_sum
#print axioms coeff_square
#print axioms insert_grasp_square
end
end LQG.Geometry.CoherentGraspSecondCoeff
