import LQG.Geometry.FaceLengthMatch
import LQG.Geometry.GaussBell
import LQG.Geometry.BianchiHalfSpectrum

namespace LQG.Geometry.DipoleFaceMatch
noncomputable section
open Matrix Finset
open LQG.Kinematics LQG.Kinematics.Graph.Spin
open LQG.Geometry.GraphVertexFlags LQG.Geometry.GraphGeometry
open LQG.Geometry.ReindexedIntertwiner LQG.Geometry.GraphLength LQG.Geometry.FaceLengthMatch
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.OrientedVertex
open LQG.Geometry.GaussBell LQG.Geometry.VertexGaugeFlow
open LQG.Geometry.BianchiLength (length)

abbrev n := LQG.Geometry.HalfSpinActual.n
abbrev B := SpinBasis n
abbrev I := Indices n
def Γ : LQG.Kinematics.Graph Bool (Fin 4) := ⟨fun _=>false,fun _=>true⟩

def eL : Fin 4 ≃ Flag Γ false where
  toFun i := ⟨Sum.inl i,rfl⟩
  invFun f := Sum.elim id id f.val
  left_inv i := rfl
  right_inv f := by
    rcases f with ⟨f,h⟩
    cases f with
    | inl i => rfl
    | inr i => cases (show true=false from h)

def eR : Fin 4 ≃ Flag Γ true where
  toFun i := ⟨Sum.inr i,rfl⟩
  invFun f := Sum.elim id id f.val
  left_inv i := rfl
  right_inv f := by
    rcases f with ⟨f,h⟩
    cases f with
    | inl i => cases (show false=true from h)
    | inr i => rfl

def pairing : FacePairing Γ (0:Fin 4) where
  different := by decide
  leftOrder := eL
  rightOrder := eR
  leftFace := 0
  rightFace := 0
  leftIncident := rfl
  rightIncident := rfl
  pairing := Equiv.refl _

def left (p:I) : B := fun i=>(p i).1
def right (p:I) : B := fun i=>(p i).2
def join (p:B×B) : I := fun i=>(p.1 i,p.2 i)
def basisPair : I≃B×B where
  toFun p := (left p,right p)
  invFun := join
  left_inv p := by funext i; exact Prod.eta _
  right_inv p := by rcases p with ⟨x,y⟩;rfl

def pairTensor (A C:Mat B) : Mat I := fun p q=>A (left p) (left q)*C (right p) (right q)
def graphVec (W:Mat B) : I→ℂ := fun p=>W (left p) (right p)
theorem graphVec_inj : Function.Injective graphVec := by
  intro X Y h
  ext p q
  exact congrFun h (join (p,q))

theorem tensor_action (A C W:Mat B) : pairTensor A C*ᵥgraphVec W=graphVec (A*W*Cᵀ) := by
  funext u
  change (∑ p:I,A (left u) (left p)*C (right u) (right p)*W (left p) (right p))=_
  rw [←basisPair.symm.sum_comp]
  change (∑ p:B×B,A (left u) p.1*C (right u) p.2*W p.1 p.2)=_
  rw [Fintype.sum_prod_type]
  simp only [graphVec,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  ring

def nativeFI : Fintype I := inferInstance

theorem tensor_action_any (f:Fintype I) (A C W:Mat B) :
    @Matrix.mulVec I I ℂ _ f (pairTensor A C) (graphVec W)=graphVec (A*W*Cᵀ) := by
  have hf : f=nativeFI := Subsingleton.elim _ _
  rw [hf]
  exact tensor_action A C W

/-- A directed dipole is not an invented tensor action: the equality follows
 from the original graph holonomy transformation and all four edges. -/
theorem actual_action (g:Bool→Lightlike.SU2) : magneticAction Γ n g=pairTensor (net n (g false)) (cjM (net n (g true))) := by
  ext p q
  change (∏ i:Fin 4,D (n i) (g false) (left p i) (left q i)*star (D (n i) (g true) (right p i) (right q i)))=_
  rw [prod_mul_distrib]
  change _=(∏ i:Fin 4,D (n i) (g false) (left p i) (left q i)) *
      starRingEnd ℂ (∏ i:Fin 4,D (n i) (g true) (right p i) (right q i))
  rw [map_prod]
  rfl

/-- Conjugating an observable by the actual duality identification commutes
 with relabeling flags, including the dependent magnetic indices. -/
theorem reindex_orient {v:Bool} (e:Fin 4≃Flag Γ v) (A:Mat (OrderedBasis Γ n e)) :
    orientOp (labels Γ n v) (incoming Γ v) (toFlags Γ n e A)=
      toFlags Γ n e (orientOp (colors Γ n e) (fun i=>incoming Γ v (e i)) A) := by
  have hb : bridge (labels Γ n v) (incoming Γ v)=
      toFlags Γ n e (bridge (colors Γ n e) (fun i=>incoming Γ v (e i))) := by
    ext p q
    change (∏ f:Flag Γ v,changeEnd (labels Γ n v f) (incoming Γ v f) (p f) (q f))=_
    rw [←e.prod_comp]
    rfl
  unfold orientOp
  rw [hb]
  simp only [toFlags,conjTranspose_submatrix,submatrix_mul_equiv]

theorem orientFalse (s:Fin 4→ℕ) (A:Mat (SpinBasis s)) : orientOp s (fun _=>false) A=A := by
  have hB : bridge s (fun _=>false)=1 := by
    change tensor s (fun _=>1)=1
    exact tensor_one s
  rw [orientOp,hB,conjTranspose_one,one_mul,mul_one]

theorem orient_inst {ι:Type} (f g:Fintype ι) (d e:DecidableEq ι) (s:ι→ℕ) (b:ι→Bool)
    (A:Mat (SpinBasis s)) : @orientOp ι f d s b A=@orientOp ι g e s b A := by
  rw [show f=g from Subsingleton.elim _ _,show d=e from Subsingleton.elim _ _]

theorem reindex_orient_all {v:Bool} (e:Fin 4≃Flag Γ v) (A:Mat (OrderedBasis Γ n e))
    (f:Fintype (Flag Γ v)) (d:DecidableEq (Flag Γ v)) (g:Fintype (Fin 4)) (dd:DecidableEq (Fin 4)) :
    @orientOp (Flag Γ v) f d (labels Γ n v) (incoming Γ v) (toFlags Γ n e A)=
      toFlags Γ n e (@orientOp (Fin 4) g dd (colors Γ n e) (fun i=>incoming Γ v (e i)) A) :=
  (orient_inst _ _ _ _ _ _ _).trans ((reindex_orient e A).trans (congrArg (toFlags Γ n e) (orient_inst _ _ _ _ _ _ _)))

def castColors {s t:Fin 4→ℕ} (h:s=t) (A:Mat (SpinBasis s)) : Mat (SpinBasis t) := h ▸ A

theorem end_reindex_typed {v:Bool} (e:Fin 4≃Flag Γ v) (s:Fin 4→ℕ)
    (hc:s=colors Γ n e) (b:Fin 4→Bool) (hb:b=(fun i=>incoming Γ v (e i))) (κ:ℝ) (i j:Fin 4) :
    endLength Γ n e κ i j=toFlags Γ n e (castColors hc (orientOp s b (length κ s i j))) := by
  subst s
  subst b
  unfold endLength
  simp only [castColors]
  exact reindex_orient_all e (length κ (colors Γ n e) i j) _ _ _ _

theorem endL (κ:ℝ) (i j:Fin 4) : endLength Γ n eL κ i j=toFlags Γ n eL (length κ n i j) := by
  let A : Mat B := length κ n i j
  have h := end_reindex_typed eL n rfl (fun _=>false) rfl κ i j
  exact h.trans (congrArg (fun C:Mat B=>toFlags Γ n eL (castColors (rfl:n=colors Γ n eL) C)) (orientFalse n A))

theorem endR (κ:ℝ) (i j:Fin 4) : endLength Γ n eR κ i j=toFlags Γ n eR (orientOp n (fun _=>true) (length κ n i j)) :=
  end_reindex_typed eR n rfl (fun _=>true) rfl κ i j

theorem insertL (A:Mat B) : graphInsert Γ n false (toFlags Γ n eL A)=pairTensor A 1 := by
  ext p q
  unfold graphInsert graphTensor
  rw [Fintype.prod_bool]
  simp only [slot,(show true≠false from by decide),dif_neg,dif_pos]
  have ho : toFlags Γ n eR (1:Mat B)=1 := submatrix_one_equiv _
  rw [←ho]
  change (1:Mat B) (right p) (right q)*A (left p) (left q)=pairTensor A 1 p q
  exact mul_comm _ _

theorem insertR (C:Mat B) : graphInsert Γ n true (toFlags Γ n eR C)=pairTensor 1 C := by
  ext p q
  unfold graphInsert graphTensor
  rw [Fintype.prod_bool]
  simp only [slot,Bool.false_ne_true,dif_neg,dif_pos]
  have ho : toFlags Γ n eL (1:Mat B)=1 := submatrix_one_equiv _
  rw [←ho]
  change C (right p) (right q)*(1:Mat B) (left p) (left q)=pairTensor 1 C p q
  exact mul_comm _ _

theorem left_apply (f:Fintype I) (κ:ℝ) (i j:Fin 4) (W:Mat B) :
    @Matrix.mulVec I I ℂ _ f (vertexLength Γ n eL κ i j) (graphVec W)=graphVec (length κ n i j*W) := by
  have hm : vertexLength Γ n eL κ i j=pairTensor (length κ n i j) 1 :=
    (congrArg (graphInsert Γ n false) (endL κ i j)).trans (insertL _)
  calc
    _ = @Matrix.mulVec I I ℂ _ f (pairTensor (length κ n i j) 1) (graphVec W) := congrArg (fun A=>@Matrix.mulVec I I ℂ _ f A (graphVec W)) hm
    _ = graphVec (length κ n i j*W*1ᵀ) := tensor_action_any f _ _ _
    _ = _ := by rw [transpose_one,mul_one]

theorem right_apply (f:Fintype I) (κ:ℝ) (i j:Fin 4) (W:Mat B) :
    @Matrix.mulVec I I ℂ _ f (vertexLength Γ n eR κ i j) (graphVec W)=graphVec (W*(orientOp n (fun _=>true) (length κ n i j))ᵀ) := by
  have hm : vertexLength Γ n eR κ i j=pairTensor 1 (orientOp n (fun _=>true) (length κ n i j)) :=
    (congrArg (graphInsert Γ n true) (endR κ i j)).trans (insertR _)
  calc
    _ = @Matrix.mulVec I I ℂ _ f (pairTensor 1 (orientOp n (fun _=>true) (length κ n i j))) (graphVec W) := congrArg (fun A=>@Matrix.mulVec I I ℂ _ f A (graphVec W)) hm
    _ = graphVec (1*W*(orientOp n (fun _=>true) (length κ n i j))ᵀ) := tensor_action_any f _ _ _
    _ = _ := by rw [one_mul]

theorem both_apply (f g:Fintype I) (κ:ℝ) (i j:Fin 4) (hij:i≠j) :
    @Matrix.mulVec I I ℂ _ f (vertexLength Γ n eL κ i j) (graphVec (P n))=
    @Matrix.mulVec I I ℂ _ g (vertexLength Γ n eR κ i j) (graphVec (P n)) :=
  (left_apply f κ i j (P n)).trans ((congrArg graphVec (length_bell κ n i j hij)).trans (right_apply g κ i j (P n)).symm)

theorem transfer_zero {f g:Fintype I} {M:Mat I} {w:I→ℂ}
    (h:@Matrix.mulVec I I ℂ _ f M w=0) : @Matrix.mulVec I I ℂ _ g M w=0 := by
  cases Subsingleton.elim f g
  exact h

def state : I→ℂ := graphVec (P n)
theorem state_fixed : state∈magneticFixed Γ n := by
  intro g
  rw [state,actual_action]
  exact (tensor_action_any _ _ _ _).trans (congrArg graphVec (group_bell n (g false) (g true)))
theorem state_nonzero : state≠0 := by
  intro h
  apply half_nonzero
  apply graphVec_inj
  exact h

theorem all_lengths_match (κ:ℝ) : shapeMatching Γ n κ pairing state := by
  intro k
  exact both_apply _ _ κ 0 k.val k.property.symm

theorem physical_nonzero_matching (κ:ℝ) : state≠0 ∧ state∈magneticFixed Γ n ∧
    shapeMaster Γ n κ pairing*ᵥstate=0 :=
  ⟨state_nonzero,state_fixed,transfer_zero ((master_zero_iff Γ n κ pairing state).mpr (all_lengths_match κ))⟩

theorem nontrivial_length (κ:ℝ) (hk:0<κ) : vertexLength Γ n eL κ 0 1*ᵥstate≠0 := by
  intro h
  have hz : graphVec (length κ n 0 1*P n)=graphVec 0 := (left_apply _ κ 0 1 (P n)).symm.trans h
  have hA : length κ n 0 1*P n=0 := graphVec_inj hz
  let w:=LQG.Canonical.CoarseTetra.Tt
  have h' := congrArg (fun M:Mat B=>M*ᵥw) hA
  rw [←mulVec_mulVec,P_fixes n w LQG.Canonical.CoarseTetra.physical.2,
      LQG.Geometry.BianchiHalfSpectrum.length_Tt κ hk,zero_mulVec] at h'
  have hp : 0<Real.sqrt (κ*LQG.Canonical.VarTetra.Realized.root3) := Real.sqrt_pos.2 (mul_pos hk LQG.Canonical.VarTetra.Realized.root3_positive)
  have hp' : (Real.sqrt (κ*LQG.Canonical.VarTetra.Realized.root3):ℂ)≠0 := by exact_mod_cast hp.ne'
  exact (smul_ne_zero hp' LQG.Canonical.CoarseTetra.retained_nonzero) h'

#print axioms actual_action
#print axioms physical_nonzero_matching
#print axioms nontrivial_length
end
end LQG.Geometry.DipoleFaceMatch
