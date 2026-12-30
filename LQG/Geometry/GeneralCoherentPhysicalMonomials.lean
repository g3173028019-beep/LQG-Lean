import LQG.Geometry.GeneralCoherentInsertions
import LQG.Geometry.WedgeFlux
namespace LQG.Geometry.GeneralCoherentPhysicalMonomials
noncomputable section
open Matrix Finset Complex
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.ALGauss
open LQG.Geometry.FiniteLegLift (place)
open LQG.Geometry.FiniteLegGauss (place_smul total_br lifted)
open LQG.Geometry.GeneralGraspCasimir (dot)
open LQG.Geometry.WedgeFlux (dot_invariant)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.SpinParity (localSpin)
open LQG.Geometry.OrientedVertex (tensor tensor_mul)
open LQG.Geometry.GeneralCoherentEnvelope (equalSpins)
open LQG.Geometry.GeneralCoherentInsertions (localNormalized normalizedMonomial)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def scaledLegs (n:ℕ) : Legs ι (SpinBasis (equalSpins (ι:=ι) n)) := fun i a=>(n:ℂ)⁻¹ • geomLegs (equalSpins n) i a

def oneChoice (i:ι) (a:Axis) (l:ι) : Option Axis := if l=i then some a else none
def pairChoice (i j:ι) (a b:Axis) (l:ι) : Option Axis := if l=i then some a else if l=j then some b else none
def tripleChoice (i j k:ι) (a b c:Axis) (l:ι) : Option Axis := if l=i then some a else if l=j then some b else if l=k then some c else none

theorem mono_one (n:ℕ) (i:ι) (a:Axis) : normalizedMonomial n (oneChoice i a)=scaledLegs n i a := by
  change tensor (equalSpins n) (fun l=>localNormalized n (oneChoice i a l))=(n:ℂ)⁻¹ • place (dim (equalSpins n)) i (localSpin n a)
  rw [←place_smul]
  ext p q
  unfold tensor place
  rw [←prod_erase_mul univ (fun k=>localNormalized n (oneChoice i a k) (p k) (q k)) (mem_univ i)]
  by_cases h:∀k,k≠i→p k=q k
  · rw [if_pos h]
    have he : (∏k∈univ.erase i,localNormalized n (oneChoice i a k) (p k) (q k))=1 := by
      apply prod_eq_one
      intro k hk
      simp only [oneChoice,if_neg (mem_erase.mp hk).1,localNormalized]
      change (1:Mat (Fin (n+1))) (p k) (q k)=1
      have hh:(p k:Fin (n+1))=q k:=h k (mem_erase.mp hk).1
      rw [Matrix.one_apply,if_pos hh]
    rw [he,one_mul]
    simp [oneChoice,localNormalized]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨k,hki,hne⟩:=h
    have hz : (∏k∈univ.erase i,localNormalized n (oneChoice i a k) (p k) (q k))=0 := by
      apply prod_eq_zero (mem_erase.mpr ⟨hki,mem_univ k⟩)
      simp only [oneChoice,if_neg hki,localNormalized]
      change (1:Mat (Fin (n+1))) (p k) (q k)=0
      have hh:(p k:Fin (n+1))≠q k:=hne
      rw [Matrix.one_apply,if_neg hh]
    rw [hz,zero_mul]

theorem mono_pair (n:ℕ) (i j:ι) (hij:i≠j) (a b:Axis) : scaledLegs n i a*scaledLegs n j b=normalizedMonomial n (pairChoice i j a b) := by
  rw [←mono_one,←mono_one]
  unfold normalizedMonomial
  rw [←tensor_mul]
  apply congrArg (tensor (equalSpins n))
  funext l
  by_cases h:l=i
  · subst l;simp [oneChoice,pairChoice,localNormalized,hij] <;> first | exact mul_one (α:=Mat (Fin (n+1))) _ | exact one_mul (α:=Mat (Fin (n+1))) _
  · by_cases h':l=j
    · subst l;simp [oneChoice,pairChoice,localNormalized,hij.symm] <;> first | exact mul_one (α:=Mat (Fin (n+1))) _ | exact one_mul (α:=Mat (Fin (n+1))) _
    · simp [oneChoice,pairChoice,localNormalized,h,h'] <;> first | exact mul_one (α:=Mat (Fin (n+1))) _ | exact one_mul (α:=Mat (Fin (n+1))) _

theorem mono_triple (n:ℕ) (i j k:ι) (hij:i≠j) (hik:i≠k) (hjk:j≠k) (a b c:Axis) : scaledLegs n i a*scaledLegs n j b*scaledLegs n k c=normalizedMonomial n (tripleChoice i j k a b c) := by
  rw [mono_pair n i j hij,←mono_one]
  unfold normalizedMonomial
  rw [←tensor_mul]
  apply congrArg (tensor (equalSpins n))
  funext l
  by_cases h:l=i
  · subst l;simp [oneChoice,pairChoice,tripleChoice,localNormalized,hik] <;> first | exact mul_one (α:=Mat (Fin (n+1))) _ | exact one_mul (α:=Mat (Fin (n+1))) _
  · by_cases h':l=j
    · subst l;simp [oneChoice,pairChoice,tripleChoice,localNormalized,hij.symm,hjk] <;> first | exact mul_one (α:=Mat (Fin (n+1))) _ | exact one_mul (α:=Mat (Fin (n+1))) _
    · by_cases h'':l=k
      · subst l;simp [oneChoice,pairChoice,tripleChoice,localNormalized,hik.symm,hjk.symm] <;> first | exact mul_one (α:=Mat (Fin (n+1))) _ | exact one_mul (α:=Mat (Fin (n+1))) _
      · simp [oneChoice,pairChoice,tripleChoice,localNormalized,h,h',h''] <;> first | exact mul_one (α:=Mat (Fin (n+1))) _ | exact one_mul (α:=Mat (Fin (n+1))) _

theorem scaled_herm (n:ℕ) (i:ι) (a:Axis) : (scaledLegs n i a)ᴴ=scaledLegs n i a := by simp [scaledLegs,conjTranspose_smul,legs_herm]

theorem scaled_commute (n:ℕ) (i j:ι) (hij:i≠j) (a b:Axis) : scaledLegs n i a*scaledLegs n j b=scaledLegs n j b*scaledLegs n i a := by simp only [scaledLegs,smul_mul_smul_comm,legs_commute _ i j hij]

theorem scaled_rotation (n:ℕ) (i:ι) (b c:Axis) : br (∑k:ι,geomLegs (equalSpins n) k b) (scaledLegs n i c)=rot b c (scaledLegs n i) := by
  let s:ι→ℕ:=equalSpins n
  have h := total_br (dim s) (fun l=>localSpin (s l)) (fun l=>local_lie (s l)) i b c
  change br (∑k:ι,geomLegs s k b) (geomLegs s i c)=rot b c (geomLegs s i) at h
  have h0:br (∑k:ι,geomLegs s k b) (scaledLegs n i c)=(n:ℂ)⁻¹ •br (∑k:ι,geomLegs s k b) (geomLegs s i c) := by unfold br;change _=((n:ℂ)⁻¹) • _;simp only [scaledLegs,s,mul_smul_comm,smul_mul_assoc,smul_sub]
  rw [h0,h]
  cases b <;> cases c <;> simp [rot,scaledLegs,s,smul_smul,mul_comm]

def scaledDot (n:ℕ) (i j:ι) := dot (scaledLegs n i) (scaledLegs n j)
def scaledGrasp (n:ℕ) (i j k:ι) := grasp (scaledLegs n) (i,j,k)

theorem dot_herm (n:ℕ) (i j:ι) (hij:i≠j) : (scaledDot n i j)ᴴ=scaledDot n i j := by
  have h(a:Axis):(scaledLegs n i a*scaledLegs n j a)ᴴ=scaledLegs n i a*scaledLegs n j a := by rw [conjTranspose_mul,scaled_herm,scaled_herm,scaled_commute n j i hij.symm]
  simp only [scaledDot,dot,conjTranspose_add,h]

theorem grasp_herm (n:ℕ) (i j k:ι) (hij:i≠j) (hik:i≠k) (hjk:j≠k) : (scaledGrasp n i j k)ᴴ=scaledGrasp n i j k := grasp_hermitian _ _ ⟨hij,hik,hjk⟩ (scaled_herm n) (scaled_commute n)

theorem dot_closed (n:ℕ) (i j:ι) (v:SpinBasis (equalSpins (ι:=ι) n)→ℂ) (hv:gauss (geomLegs (equalSpins n)) v) : gauss (geomLegs (equalSpins n)) (scaledDot n i j*ᵥv) := by
  let G (b:Axis):=∑k:ι,geomLegs (equalSpins n) k b
  intro b
  have h:=dot_invariant (scaledLegs n i) (scaledLegs n j) G (scaled_rotation n i) (scaled_rotation n j) b
  have hh:Commute (scaledDot n i j) (G b):=(sub_eq_zero.mp h).symm
  change G b*ᵥ(scaledDot n i j*ᵥv)=0
  rw [mulVec_mulVec,←hh.eq,←mulVec_mulVec,show G b*ᵥv=0 from hv b,mulVec_zero]

theorem grasp_closed (n:ℕ) (i j k:ι) (v:SpinBasis (equalSpins (ι:=ι) n)→ℂ) (hv:gauss (geomLegs (equalSpins n)) v) : gauss (geomLegs (equalSpins n)) (scaledGrasp n i j k*ᵥv) := by
  let G (b:Axis):=∑l:ι,geomLegs (equalSpins n) l b
  intro b
  have h:=invariant_grasp (scaledLegs n) (i,j,k) G (fun b l c=>scaled_rotation n l b c) b
  have hh:Commute (scaledGrasp n i j k) (G b):=(sub_eq_zero.mp h).symm
  change G b*ᵥ(scaledGrasp n i j k*ᵥv)=0
  rw [mulVec_mulVec,←hh.eq,←mulVec_mulVec,show G b*ᵥv=0 from hv b,mulVec_zero]
#print axioms mono_pair
#print axioms mono_triple
#print axioms scaled_rotation
#print axioms dot_closed
#print axioms grasp_closed
end
end LQG.Geometry.GeneralCoherentPhysicalMonomials
