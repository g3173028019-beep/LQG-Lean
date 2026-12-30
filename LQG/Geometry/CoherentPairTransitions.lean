import LQG.Geometry.CoherentGraspPairTerm

namespace LQG.Geometry.CoherentPairTransitions
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam.Edge
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.FiniteLegLift
open LQG.Geometry.FiniteLegGauss (place_mul)
open LQG.Geometry.CoherentGraspReadout (productV place_tensor magLeg)
open LQG.Geometry.CoherentGraspTransition (readPair tensor_transition T O kernel_four)
open LQG.Geometry.CoherentGraspPairTerm (pairCoeff pair_local)
open LQG.Geometry.CoherentTransition (magnetic_transition)
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.SpinParity (localSpin)
open LQG.Geometry.PauliGrasp (Axis)

def rest (i j:Fin 4) : Finset (Fin 4) := (univ.erase i).erase j

theorem rest_prod (i j:Fin 4) (hij:i≠j) (f:Fin 4→ℂ) : (∏ l,f l)=f i*f j*(∏ l∈rest i j,f l) := by
  unfold rest
  rw [←prod_erase_mul univ f (mem_univ i),←prod_erase_mul (univ.erase i) f (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)]
  ring

theorem two_read (s:Spins) (u v:∀i,dim s i→ℂ) (i j:Fin 4) (hij:i≠j) (A:Mat (dim s i)) (B:Mat (dim s j)) :
    readPair (productV s u) (productV s v) (place (dim s) i A*place (dim s) j B)=
      readPair (u i) (v i) A*readPair (u j) (v j) B*(∏ l∈rest i j,star (u l) ⬝ᵥv l) := by
  rw [place_tensor,place_tensor,←LQG.Geometry.OrientedVertex.tensor_mul,tensor_transition,rest_prod i j hij]
  have h : (∏ l∈rest i j,readPair (u l) (v l) (LQG.Geometry.CoherentGraspReadout.oneAt s i A l*LQG.Geometry.CoherentGraspReadout.oneAt s j B l))=(∏ l∈rest i j,star (u l) ⬝ᵥv l) := by
    apply prod_congr rfl
    intro l hl
    have hl':l∈(univ.erase i).erase j:=hl
    have hi := (mem_erase.mp (mem_erase.mp hl').2).1
    have hj := (mem_erase.mp hl').1
    simp [LQG.Geometry.CoherentGraspReadout.oneAt,hi,hj,readPair]
  rw [h]
  simp [LQG.Geometry.CoherentGraspReadout.oneAt,hij,hij.symm]

theorem two_pair_read (s:Spins) (u v:∀i,dim s i→ℂ) (i j:Fin 4) (hij:i≠j) (A A':Mat (dim s i)) (B B':Mat (dim s j)) :
    readPair (productV s u) (productV s v) ((place (dim s) i A*place (dim s) j B)*(place (dim s) i A'*place (dim s) j B'))=
      readPair (u i) (v i) (A*A')*readPair (u j) (v j) (B*B')*(∏ l∈rest i j,star (u l) ⬝ᵥv l) := by
  have h : (place (dim s) i A*place (dim s) j B)*(place (dim s) i A'*place (dim s) j B')=place (dim s) i (A*A')*place (dim s) j (B*B') := by
    calc
      _ = place (dim s) i A*(place (dim s) j B*place (dim s) i A')*place (dim s) j B' := by noncomm_ring
      _ = place (dim s) i A*(place (dim s) i A'*place (dim s) j B)*place (dim s) j B' := by rw [commuting (dim s) j i hij.symm]
      _ = (place (dim s) i A*place (dim s) i A')*(place (dim s) j B*place (dim s) j B') := by noncomm_ring
      _ = _ := by rw [place_mul,place_mul]
  rw [h,two_read s u v i j hij]

def complement (g:SU2) (i j:Fin 4) : ℂ := ∏ l∈rest i j,O g l

theorem kernel_pair (n:ℕ) (g:SU2) (i j:Fin 4) (hij:i≠j) :
    kernel (pairedSpins n n) dirs g=O g i^n*O g j^n*(∏ l∈rest i j,O g l^n) := by
  rw [kernel_overlap]
  have h (l:Fin 4) : pairedSpins n n l=n := by fin_cases l <;> rfl
  simp_rw [h]
  exact rest_prod i j hij (fun l=>O g l^n)

def pairOp (n:ℕ) (i j:Fin 4) (a b:Axis) := geomLegs (pairedSpins n n) i a*geomLegs (pairedSpins n n) j b

theorem pair_first (n:ℕ) (g:SU2) (i j:Fin 4) (hij:i≠j) (a b:Axis) :
    let s:=pairedSpins (n+1) (n+1)
    readPair (coherentBasis s dirs) (coherentBasis s (fun l=>g*dirs l)) (pairOp (n+1) i j a b)=
      (n+1:ℂ)^2*(T g i a*T g j b*complement g i j)*kernel (pairedSpins n n) dirs g := by
  let s:=pairedSpins (n+1) (n+1)
  let u:=magLeg s dirs
  let v:=magLeg s (fun l=>g*dirs l)
  change readPair (productV s u) (productV s v) (place (dim s) i (localSpin (s i) a)*place (dim s) j (localSpin (s j) b))=_
  rw [two_read s u v i j hij]
  have h (l:Fin 4) (d:Axis) : readPair (u l) (v l) (localSpin (s l) d)=(n+1:ℂ)*T g l d*O g l^n := by fin_cases l <;> exact magnetic_transition n _ _ _
  have ho (l:Fin 4) : star (u l) ⬝ᵥv l=O g l^(n+1) := by fin_cases l <;> exact (magnetic_overlap (n+1) _ _).symm
  rw [h,h,kernel_pair n g i j hij]
  simp_rw [ho,pow_succ]
  rw [Finset.prod_mul_distrib]
  unfold complement
  ring

theorem pair_second (n:ℕ) (g:SU2) (i j:Fin 4) (hij:i≠j) (a b a' b':Axis) :
    let s:=pairedSpins (n+2) (n+2)
    readPair (coherentBasis s dirs) (coherentBasis s (fun l=>g*dirs l)) (pairOp (n+2) i j a b*pairOp (n+2) i j a' b')=
      (n+2:ℂ)^4*(pairCoeff n g i a a'*pairCoeff n g j b b'*(complement g i j)^2)*kernel (pairedSpins n n) dirs g := by
  let s:=pairedSpins (n+2) (n+2)
  let u:=magLeg s dirs
  let v:=magLeg s (fun l=>g*dirs l)
  change readPair (productV s u) (productV s v) ((place (dim s) i (localSpin (s i) a)*place (dim s) j (localSpin (s j) b))*(place (dim s) i (localSpin (s i) a')*place (dim s) j (localSpin (s j) b')))=_
  rw [two_pair_read s u v i j hij]
  have h (l:Fin 4) (d e:Axis) : readPair (u l) (v l) (localSpin (s l) d*localSpin (s l) e)=(n+2:ℂ)^2*pairCoeff n g l d e*O g l^n := by fin_cases l <;> exact pair_local n g _ _ _
  have ho (l:Fin 4) : star (u l) ⬝ᵥv l=O g l^(n+2) := by fin_cases l <;> exact (magnetic_overlap (n+2) _ _).symm
  rw [h,h,kernel_pair n g i j hij]
  simp_rw [ho,pow_add]
  rw [Finset.prod_mul_distrib]
  simp_rw [Finset.prod_pow]
  unfold complement
  ring

#print axioms two_read
#print axioms pair_first
#print axioms pair_second
end
end LQG.Geometry.CoherentPairTransitions
