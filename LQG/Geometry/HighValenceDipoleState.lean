import LQG.Geometry.HighValenceRealHaar
import LQG.Geometry.GraphVertexFlags
import LQG.Geometry.HighValenceFusionPaths

namespace LQG.Geometry.HighValenceDipoleState
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.HighValenceHaarRank (allProjector fixed_projection fixedSpace)
open LQG.Geometry.HighValenceRealHaar (P_herm P_idem)
open LQG.Geometry.HighValenceFusionPaths (paths labels arbitrary_valence_rank)
open LQG.Geometry.VertexGaugeFlow (net)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

def Γ (ι:Type) : LQG.Kinematics.Graph Bool ι := ⟨fun _=>false,fun _=>true⟩
abbrev B (n:ι→ℕ) := SpinBasis n
abbrev I (n:ι→ℕ) := Indices n

def left (n:ι→ℕ) (p:I n) : B n := fun i=>(p i).1
def right (n:ι→ℕ) (p:I n) : B n := fun i=>(p i).2
def join (n:ι→ℕ) (p:B n×B n) : I n := fun i=>(p.1 i,p.2 i)
def basisPair (n:ι→ℕ) : I n≃B n×B n where
  toFun p:=(left n p,right n p)
  invFun:=join n
  left_inv p:=by funext i;exact Prod.eta _
  right_inv p:=by rcases p with ⟨x,y⟩;rfl

def pairTensor (n:ι→ℕ) (A C:Mat (B n)) : Mat (I n) := fun p q=>A (left n p) (left n q)*C (right n p) (right n q)
def graphVec (n:ι→ℕ) (W:Mat (B n)) : I n→ℂ := fun p=>W (left n p) (right n p)

theorem tensor_action (n:ι→ℕ) (A C W:Mat (B n)) : pairTensor n A C*ᵥgraphVec n W=graphVec n (A*W*Cᵀ) := by
  funext u
  change (∑p:I n,A (left n u) (left n p)*C (right n u) (right n p)*W (left n p) (right n p))=_
  rw [←(basisPair n).symm.sum_comp]
  change (∑p:B n×B n,A (left n u) p.1*C (right n u) p.2*W p.1 p.2)=_
  rw [Fintype.sum_prod_type]
  simp only [graphVec,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _;ring

def nativeFI (n:ι→ℕ) : Fintype (I n) := inferInstance

theorem tensor_action_any (n:ι→ℕ) (f:Fintype (I n)) (A C W:Mat (B n)) : @Matrix.mulVec (I n) (I n) ℂ _ f (pairTensor n A C) (graphVec n W)=graphVec n (A*W*Cᵀ) := by
  rw [show f=nativeFI n from Subsingleton.elim _ _]
  exact tensor_action n A C W

theorem actual_action (n:ι→ℕ) (g:Bool→Lightlike.SU2) : magneticAction (Γ ι) n g=pairTensor n (net n (g false)) (cjM (net n (g true))) := by
  ext p q
  change (∏ i:ι,D (n i) (g false) (left n p i) (left n q i)*star (D (n i) (g true) (right n p i) (right n q i)))=_
  rw [prod_mul_distrib]
  change _=(∏ i:ι,D (n i) (g false) (left n p i) (left n q i))*starRingEnd ℂ (∏ i:ι,D (n i) (g true) (right n p i) (right n q i))
  rw [map_prod];rfl

theorem left_net (n:ι→ℕ) (g:SU2) : net n g*allProjector n=allProjector n := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [←mulVec_mulVec]
  exact (fixed_projection n).map_mem v g

theorem right_net (n:ι→ℕ) (g:SU2) : allProjector n*(net n g)ᴴ=allProjector n := by
  have hh:=congrArg Matrix.conjTranspose (left_net n g)
  simpa only [conjTranspose_mul,P_herm] using hh

theorem group_bell (n:ι→ℕ) (g h:SU2) : net n g*allProjector n*(cjM (net n h))ᵀ=allProjector n := by
  rw [left_net]
  change allProjector n*(net n h)ᴴ=allProjector n
  exact right_net n h

def state (n:ι→ℕ) := graphVec n (allProjector n)

theorem state_fixed (n:ι→ℕ) : state n∈magneticFixed (Γ ι) n := by
  intro g
  rw [state,actual_action]
  exact (tensor_action_any n _ _ _ _).trans (congrArg (graphVec n) (group_bell n (g false) (g true)))

def rank (n:ι→ℕ) : ℕ := (paths (labels n)).count 0

theorem state_norm_sq (n:ι→ℕ) : star (state n) ⬝ᵥ state n=(rank n:ℂ) := by
  calc
    _=∑p:B n×B n,star (allProjector n p.1 p.2)*allProjector n p.1 p.2 := by
      change (∑p:I n,star (allProjector n (left n p) (right n p))*allProjector n (left n p) (right n p))=_
      exact ((basisPair n).sum_comp (fun p:B n×B n=>star (allProjector n p.1 p.2)*allProjector n p.1 p.2))
    _=(allProjector n).trace := by
      have h:(∑p:B n×B n,star (allProjector n p.1 p.2)*allProjector n p.1 p.2)=((allProjector n)ᴴ*allProjector n).trace := by
        rw [Fintype.sum_prod_type,Matrix.trace];simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply];exact Finset.sum_comm
      rw [h,P_herm,P_idem]
    _=_ := by rw [←Matrix.trace_mulVecLin_eq,(fixed_projection n).trace,arbitrary_valence_rank];rfl

def normalized (n:ι→ℕ) : I n→ℂ := ((Real.sqrt (rank n:ℝ))⁻¹:ℝ) •state n

theorem normalized_norm (n:ι→ℕ) (hr:0<rank n) : star (normalized n) ⬝ᵥ normalized n=1 := by
  let w:ℂ:=↑((Real.sqrt (rank n:ℝ))⁻¹:ℝ)
  have hw:star w=w := by unfold w;simp
  have hR:0<(rank n:ℝ):=by exact_mod_cast hr
  have hs:Real.sqrt (rank n:ℝ)≠0:=(Real.sqrt_pos.2 hR).ne'
  have h:((Real.sqrt (rank n:ℝ))⁻¹)^2*(rank n:ℝ)=1 := by rw [inv_pow,Real.sq_sqrt hR.le,inv_mul_cancel₀ hR.ne']
  change star (w •state n) ⬝ᵥ w •state n=1
  rw [star_smul,hw,smul_dotProduct,dotProduct_smul,state_norm_sq,smul_eq_mul,smul_eq_mul,←mul_assoc,←pow_two]
  unfold w
  exact_mod_cast h

theorem normalized_fixed (n:ι→ℕ) : normalized n∈magneticFixed (Γ ι) n := by
  let z:ℂ := ↑((Real.sqrt (rank n:ℝ))⁻¹:ℝ)
  change z • state n ∈ magneticFixed (Γ ι) n
  exact (magneticFixed (Γ ι) n).smul_mem z (state_fixed n)

#print axioms actual_action
#print axioms state_norm_sq
#print axioms normalized_norm
end
end LQG.Geometry.HighValenceDipoleState
