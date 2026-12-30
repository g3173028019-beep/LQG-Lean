import LQG.Geometry.GeneralCoherentHaar
import LQG.Geometry.GeneralCoherentEnvelope
import LQG.Geometry.CoherentGraspTransition
namespace LQG.Geometry.GeneralCoherentInsertions
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.SpinDiff (half)
open LQG.SpinFoam.Edge (ray magnetic_overlap)
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.OrientedVertex (tensor)
open LQG.Geometry.CoherentGraspTransition (readPair)
open LQG.Geometry.CoherentTransition (transition magnetic_transition)
open LQG.Geometry.SpinParity (localSpin index)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.GeneralCoherentHaar (coherent kernel kernel_overlap)
open LQG.Geometry.GeneralCoherentEnvelope (equalSpins overlap)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem tensor_read (s:ι→ℕ) (u v:ι→SU2) (A:∀i,Mat (dim s i)) :
  readPair (coherent s u) (coherent s v) (tensor s A)=∏i,readPair (fun m=>D (s i) (u i) m 0) (fun m=>D (s i) (v i) m 0) (A i) := by
  have hact (p:SpinBasis s) : (tensor s A*ᵥcoherent s v) p=∏i,(A i*ᵥ(fun m=>D (s i) (v i) m 0)) (p i) := by
    change (∑q:SpinBasis s,(∏i,A i (p i) (q i))*(∏i,D (s i) (v i) (q i) 0))=∏i,∑q:dim s i,A i (p i) q*D (s i) (v i) q 0
    simp only [←prod_mul_distrib]
    exact (Fintype.prod_sum (fun (i:ι) (q:dim s i)=>A i (p i) q*D (s i) (v i) q 0)).symm
  change (∑p:SpinBasis s,star (∏i,D (s i) (u i) (p i) 0)*(tensor s A*ᵥcoherent s v) p)=_
  simp only [hact,star_prod,←prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i:ι) (q:dim s i)=>star (D (s i) (u i) q 0)*(A i*ᵥ(fun m=>D (s i) (v i) m 0)) q)).symm

def localNormalized (n:ℕ) (a:Option Axis) : Mat (Fin (n+1)) := match a with
  | none=>1
  | some a=>(n:ℂ)⁻¹ • localSpin n a

def normalizedMonomial (n:ℕ) (axes:ι→Option Axis) := tensor (equalSpins n) (fun i=>localNormalized n (axes i))

def T (u:ι→SU2) (g:SU2) (i:ι) (a:Axis) := transition (fun j=>(u i).val j 0) (fun j=>(g*u i).val j 0) (half (index a))

def factor (u:ι→SU2) (g:SU2) (i:ι) (a:Option Axis) : ℂ := match a with
  | none=>overlap u g i
  | some a=>T u g i a

def coeff (u:ι→SU2) (a:ι→Option Axis) (g:SU2) := ∏i,factor u g i (a i)

theorem local_first (n:ℕ) (u:ι→SU2) (g:SU2) (i:ι) (a:Option Axis) :
  readPair (fun m=>D (n+1) (u i) m 0) (fun m=>D (n+1) (g*u i) m 0) (localNormalized (n+1) a)=factor u g i a*overlap u g i^n := by
  cases a with
  | none=>
    simp only [localNormalized,readPair,one_mulVec,factor]
    change (∑m : Fin (n+1+1),(starRingEnd ℂ) (D (n+1) (u i) m 0)*D (n+1) (g*u i) m 0)=_
    rw [←magnetic_overlap (n+1) (u i) (g*u i)]
    change overlap u g i^(n+1)=_
    rw [pow_succ,mul_comm]
  | some a=>
    simp only [localNormalized,readPair,smul_mulVec,dotProduct_smul,smul_eq_mul,factor]
    rw [magnetic_transition n (u i) (g*u i) a]
    change (((n+1:ℕ):ℂ)⁻¹)*((n+1:ℂ)*T u g i a*overlap u g i^n)=_
    have hn:(n+1:ℂ)≠0 := by exact_mod_cast (show n+1≠0 by omega)
    push_cast
    field_simp [hn]

theorem insert_monomial (n:ℕ) (u:ι→SU2) (a:ι→Option Axis) (g:SU2) :
  readPair (coherent (equalSpins (n+1)) u) (coherent (equalSpins (n+1)) (fun i=>g*u i)) (normalizedMonomial (n+1) a)=coeff u a g*kernel (equalSpins n) u g := by
  unfold normalizedMonomial
  rw [tensor_read (equalSpins (n+1)) u (fun i=>g*u i) (fun i => (show Mat (dim (equalSpins (n+1)) i) from localNormalized (n+1) (a i)))]
  change (∏i,readPair (fun m=>D (n+1) (u i) m 0) (fun m=>D (n+1) (g*u i) m 0) (localNormalized (n+1) (a i)))=_
  simp_rw [local_first,Finset.prod_mul_distrib]
  rw [kernel_overlap]
  rfl
#print axioms tensor_read
#print axioms local_first
#print axioms insert_monomial
end
end LQG.Geometry.GeneralCoherentInsertions
