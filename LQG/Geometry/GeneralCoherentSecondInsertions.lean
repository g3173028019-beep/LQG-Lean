import LQG.Geometry.GeneralCoherentInsertions
import LQG.Geometry.CoherentSecondTransition

/-! The exchange term in two flux insertions on any leg, including the
identity legs of an arbitrary tensor monomial. No independence of projected
legs is assumed. All normalizations here are by n = 2j, not by j. -/
namespace LQG.Geometry.GeneralCoherentSecondInsertions
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.SpinDiff (half)
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.SpinParity (index localSpin)
open LQG.Geometry.OrientedVertex (tensor tensor_mul)
open LQG.Geometry.CoherentTransition (transition)
open LQG.Geometry.CoherentSecondTransition (magnetic_second_transition)
open LQG.Geometry.CoherentGraspTransition (readPair)
open LQG.Geometry.GeneralCoherentHaar (coherent kernel kernel_overlap)
open LQG.Geometry.GeneralCoherentEnvelope (equalSpins overlap)
open LQG.Geometry.GeneralCoherentInsertions
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def U (u:ι→SU2) (g:SU2) (i:ι) (a b:Axis) :=
  transition (fun j=>(u i).val j 0) (fun j=>(g*u i).val j 0) (half (index a)*half (index b))

def orderedFactor (n:ℕ) (u:ι→SU2) (g:SU2) (i:ι) : Option Axis→Option Axis→ℂ
  | some a, some b => T u g i a*T u g i b+
      (U u g i a b*overlap u g i-T u g i a*T u g i b)/(n+2:ℂ)
  | a, b => factor u g i a*factor u g i b

def pairCoeff (n:ℕ) (u:ι→SU2) (a b:ι→Option Axis) (g:SU2) :=
  ∏i, orderedFactor n u g i (a i) (b i)

theorem local_two (n:ℕ) (u:ι→SU2) (g:SU2) (i:ι) (a b:Option Axis) :
    readPair (fun m=>D (n+2) (u i) m 0) (fun m=>D (n+2) (g*u i) m 0)
        (localNormalized (n+2) a*localNormalized (n+2) b)=
    orderedFactor n u g i a b*overlap u g i^n := by
  cases a with
  | none =>
    cases b with
    | none =>
      rw [show localNormalized (n+2) none*localNormalized (n+2) none=localNormalized (n+2) none from one_mul _]
      rw [local_first (n+1)]
      simp only [orderedFactor,factor,pow_succ];ring
    | some b =>
      rw [show localNormalized (n+2) none*localNormalized (n+2) (some b)=localNormalized (n+2) (some b) from one_mul _]
      rw [local_first (n+1)]
      simp only [orderedFactor,factor,pow_succ];ring
  | some a =>
    cases b with
    | none =>
      rw [show localNormalized (n+2) (some a)*localNormalized (n+2) none=localNormalized (n+2) (some a) from mul_one _]
      rw [local_first (n+1)]
      simp only [orderedFactor,factor,pow_succ];ring
    | some b =>
      simp only [localNormalized,smul_mul_smul_comm,readPair,smul_mulVec,dotProduct_smul,smul_eq_mul]
      rw [magnetic_second_transition n (u i) (g*u i) a b]
      change (((n+2:ℕ):ℂ)⁻¹*((n+2:ℕ):ℂ)⁻¹)*
          ((n+2:ℂ)*U u g i a b*overlap u g i^(n+1)+
           (n+2:ℂ)*(n+1:ℂ)*T u g i a*T u g i b*overlap u g i^n)=_
      rw [pow_succ]
      simp only [orderedFactor]
      have hn:(n+2:ℂ)≠0 := by exact_mod_cast (show n+2≠0 by omega)
      push_cast
      field_simp [hn] <;> ring

theorem insert_two (n:ℕ) (u:ι→SU2) (a b:ι→Option Axis) (g:SU2) :
    readPair (coherent (equalSpins (n+2)) u)
      (coherent (equalSpins (n+2)) (fun i=>g*u i))
      (normalizedMonomial (n+2) a*normalizedMonomial (n+2) b)=
    pairCoeff n u a b g*kernel (equalSpins n) u g := by
  unfold normalizedMonomial
  rw [←tensor_mul, tensor_read]
  change (∏i,readPair (fun m=>D (n+2) (u i) m 0) (fun m=>D (n+2) (g*u i) m 0)
      (localNormalized (n+2) (a i)*localNormalized (n+2) (b i)))=_
  simp_rw [local_two,Finset.prod_mul_distrib]
  rw [kernel_overlap]
  rfl

#print axioms local_two
#print axioms insert_two
end
end LQG.Geometry.GeneralCoherentSecondInsertions
