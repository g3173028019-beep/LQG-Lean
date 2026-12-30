import LQG.Geometry.NondegenerateCoherentTetra
import LQG.Geometry.SpinCoherentFluctuations

namespace LQG.Geometry.CoherentGraspReadout
noncomputable section
open Matrix Finset Complex
open scoped ComplexConjugate
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.SpinFoam LQG.SpinFoam.Edge
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.FiniteLegLift
open LQG.Geometry.SpinCoherentProduct (coherent coherent_emb pure mean)
open LQG.Geometry.SpinCoherentFluctuations (μ_cast expJ expJ_exact)
open LQG.Geometry.SpinParity (localSpin index)
open LQG.Geometry.PauliGrasp (Axis)

def productV (s:Spins) (v:∀i,dim s i→ℂ) : SpinBasis s→ℂ := fun p=>∏ i,v i (p i)
def read {m:Type} [Fintype m] (v:m→ℂ) (A:Mat m) := star v ⬝ᵥ(A*ᵥv)
def observed (s:Spins) (v:∀i,dim s i→ℂ) (A:Mat (SpinBasis s)) := read (productV s v) A

theorem tensor_act (s:Spins) (A:∀i,Mat (dim s i)) (v:∀i,dim s i→ℂ) :
    LQG.Geometry.OrientedVertex.tensor s A*ᵥproductV s v=productV s (fun i=>A i*ᵥv i) := by
  funext p
  change (∑ q:SpinBasis s,(∏ i,A i (p i) (q i))*(∏ i,v i (q i)))=∏ i,∑ q:dim s i,A i (p i) q*v i q
  simp only [←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i:Fin 4) (q:dim s i)=>A i (p i) q*v i q)).symm

theorem product_inner (s:Spins) (v w:∀i,dim s i→ℂ) : star (productV s v) ⬝ᵥproductV s w=∏ i,star (v i) ⬝ᵥ w i := by
  change (∑ p:SpinBasis s,star (∏ i,v i (p i))*(∏ i,w i (p i)))=∏ i,∑ q:dim s i,star (v i q)*w i q
  simp only [star_prod,←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i:Fin 4) (q:dim s i)=>star (v i q)*w i q)).symm

theorem tensor_read (s:Spins) (A:∀i,Mat (dim s i)) (v:∀i,dim s i→ℂ) :
    observed s v (LQG.Geometry.OrientedVertex.tensor s A)=∏ i,read (v i) (A i) := by
  unfold observed read
  rw [tensor_act,product_inner]

def oneAt (s:Spins) (i:Fin 4) (A:Mat (dim s i)) (j:Fin 4) : Mat (dim s j) := if h:j=i then h.symm▸A else 1

theorem place_tensor (s:Spins) (i:Fin 4) (A:Mat (dim s i)) : place (dim s) i A=LQG.Geometry.OrientedVertex.tensor s (oneAt s i A) := by
  ext p q
  unfold LQG.Geometry.FiniteLegLift.place LQG.Geometry.OrientedVertex.tensor
  rw [←prod_erase_mul univ (fun k=>oneAt s i A k (p k) (q k)) (mem_univ i)]
  by_cases h:∀k,k≠i→p k=q k
  · rw [if_pos h]
    have he : (∏ k∈univ.erase i,oneAt s i A k (p k) (q k))=1 := by
      apply prod_eq_one
      intro k hk
      simp [oneAt,(mem_erase.mp hk).1,Matrix.one_apply,h k (mem_erase.mp hk).1]
    rw [he,one_mul]
    simp [oneAt]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨k,hki,hne⟩:=h
    have hz : (∏ k∈univ.erase i,oneAt s i A k (p k) (q k))=0 :=
      prod_eq_zero (mem_erase.mpr ⟨hki,mem_univ k⟩) (by simp [oneAt,hki,Matrix.one_apply,hne])
    rw [hz,zero_mul]

theorem read_one {m:Type} [Fintype m] [DecidableEq m] (v:m→ℂ) (hv:star v ⬝ᵥv=1) : read v 1=1 := by simp only [read,one_mulVec,hv]

theorem three_read (s:Spins) (v:∀i,dim s i→ℂ) (hv:∀i,star (v i) ⬝ᵥv i=1)
    (i j k:Fin 4) (hij:i≠j) (hik:i≠k) (hjk:j≠k) (A:Mat (dim s i)) (B:Mat (dim s j)) (C:Mat (dim s k)) :
    observed s v (place (dim s) i A*place (dim s) j B*place (dim s) k C)=read (v i) A*read (v j) B*read (v k) C := by
  simp only [place_tensor,←LQG.Geometry.OrientedVertex.tensor_mul,tensor_read]
  have h (l:Fin 4) : read (v l) (oneAt s i A l*oneAt s j B l*oneAt s k C l)=
      (if l=i then read (v i) A else 1)*(if l=j then read (v j) B else 1)*(if l=k then read (v k) C else 1) := by
    by_cases hi:l=i
    · subst l; simp [oneAt,hij,hik]
    · by_cases hj:l=j
      · subst l; simp [oneAt,hij.symm,hjk]
      · by_cases hk:l=k
        · subst l; simp [oneAt,hik.symm,hjk.symm]
        · simp [oneAt,hi,hj,hk,read_one _ (hv l)]
  simp_rw [h]
  simp only [prod_mul_distrib,Fintype.prod_ite_eq']

theorem observed_add (s:Spins) (v:∀i,dim s i→ℂ) (A B:Mat (SpinBasis s)) : observed s v (A+B)=observed s v A+observed s v B := by simp only [observed,read,add_mulVec,dotProduct_add]
theorem observed_sub (s:Spins) (v:∀i,dim s i→ℂ) (A B:Mat (SpinBasis s)) : observed s v (A-B)=observed s v A-observed s v B := by simp only [observed,read,sub_mulVec,dotProduct_sub]

def localRead (s:Spins) (v:∀i,dim s i→ℂ) (i:Fin 4) (a:Axis) := read (v i) (localSpin (s i) a)

theorem geom_term (s:Spins) (v:∀i,dim s i→ℂ) (hv:∀i,star (v i) ⬝ᵥv i=1)
    (i j k:Fin 4) (hij:i≠j) (hik:i≠k) (hjk:j≠k) (a b c:Axis) :
    observed s v (geomLegs s i a*geomLegs s j b*geomLegs s k c)=localRead s v i a*localRead s v j b*localRead s v k c :=
  three_read s v hv i j k hij hik hjk _ _ _

theorem grasp_read (s:Spins) (v:∀i,dim s i→ℂ) (hv:∀i,star (v i) ⬝ᵥv i=1)
    (i j k:Fin 4) (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    observed s v (grasp (geomLegs s) (i,j,k))=
       localRead s v i .x*localRead s v j .y*localRead s v k .z+
       localRead s v i .y*localRead s v j .z*localRead s v k .x+
       localRead s v i .z*localRead s v j .x*localRead s v k .y-
       localRead s v i .x*localRead s v j .z*localRead s v k .y-
       localRead s v i .z*localRead s v j .y*localRead s v k .x-
       localRead s v i .y*localRead s v j .x*localRead s v k .z := by
  simp only [grasp,observed_add,observed_sub,geom_term s v hv i j k hij hik hjk]

theorem magnetic_norm (n:ℕ) (g:SU2) : star (fun m=>D n g m 0) ⬝ᵥ(fun m=>D n g m 0)=1 := by
  have h:=congrArg (fun A : Mat (Fin (n+1))=>A 0 0) (Dstar n g)
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,if_pos rfl,ite_true,dotProduct,Pi.star_apply] using h

theorem coherent_ray (n:ℕ) (g:SU2) : coherent n (fun i=>g.val i 0)=fun k=>D n g k 0 := by
  have h : Lightlike.SU2.emb n *ᵥ(fun k=>D n g k 0)=pure n (fun i=>g.val i 0) := by
    funext p
    change (Lightlike.SU2.emb n*Lightlike.SU2.spinMat n g.val) p 0=∏i,g.val (p i) 0
    rw [←Lightlike.SU2.kron_mul_emb]
    simp [Matrix.mul_apply,zero_column,Lightlike.SU2.kron_apply,up,mul_ite]
  unfold coherent
  rw [←h,mulVec_mulVec,Lightlike.SU2.emb_conjTranspose_mul_emb,one_mulVec]

def axisCoord : Axis→Fin 3 | .x=>0 | .y=>1 | .z=>2

theorem mean_boundary (g:SU2) (a:Axis) :
    (LQG.Geometry.SpinCoherentFluctuations.μ (fun i=>g.val i 0) (index a):ℂ)=
      (boundaryAxis (axisCoord a) (ray g):ℂ)/2 := by
  rw [μ_cast,←pauli_expect]
  cases a <;> simp [LQG.Geometry.SpinCoherentProduct.mean,dotProduct,Matrix.mulVec,Fin.sum_univ_two,index,LQG.Kinematics.Graph.SpinDiff.half,axisCoord,ray,axisSpin,LQG.SpinFoam.LightlikePort.pauli,act,herm] <;> ring

theorem magnetic_mean (n:ℕ) (g:SU2) (a:Axis) :
    read (fun m=>D n g m 0) (localSpin n a)=((((n:ℝ)/2)*boundaryAxis (axisCoord a) (ray g):ℝ):ℂ) := by
  have hU : star (fun i=>g.val i 0) ⬝ᵥ(fun i=>g.val i 0)=1 := by
    have h:=congrArg (fun A:Mat (Fin 2)=>A 0 0) (Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.property))
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,dotProduct] using h
  rw [←coherent_ray]
  change expJ n (fun i=>g.val i 0) (index a)=_
  rw [expJ_exact n _ hU,mean_boundary]
  push_cast
  ring

open LQG.Geometry.CoherentHaarNorm (pairedSpins)
open LQG.Geometry.NondegenerateCoherentTetra (dirs normal normal_exact expected)

def magLeg (s:Spins) (u:Directions) (i:Fin 4) : dim s i→ℂ := fun m=>D (s i) (u i) m 0

theorem explicit_unprojected_readout (n:ℕ) :
    let s:=pairedSpins n n
    star (coherentBasis s dirs) ⬝ᵥ (grasp (geomLegs s) (0,1,2)*ᵥcoherentBasis s dirs)=
      ((((n:ℝ)/2)^3*(16/27):ℝ):ℂ) := by
  let s:=pairedSpins n n
  let v:=magLeg s dirs
  change observed s v (grasp (geomLegs s) (0,1,2))=_
  have hv (i:Fin 4) : star (v i) ⬝ᵥv i=1 := magnetic_norm (s i) (dirs i)
  rw [grasp_read s v hv 0 1 2 (by decide) (by decide) (by decide)]
  have hm (i:Fin 4) (a:Axis) : localRead s v i a=((((n:ℝ)/2)*normal i (axisCoord a):ℝ):ℂ) := by
    have hs : s i=n := by fin_cases i <;> rfl
    calc
      _ = ((((s i:ℝ)/2)*boundaryAxis (axisCoord a) (ray (dirs i)):ℝ):ℂ) := magnetic_mean (s i) (dirs i) a
      _ = _ := by rw [hs];rfl
  simp only [hm,normal_exact,axisCoord]
  norm_num [expected] <;> ring
#print axioms explicit_unprojected_readout

#print axioms three_read
#print axioms grasp_read
#print axioms coherent_ray
#print axioms magnetic_mean
end
end LQG.Geometry.CoherentGraspReadout
