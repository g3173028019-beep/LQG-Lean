import LQG.Kinematics.RepairALStarVolumeHilbert
import LQG.Kinematics.RepairDiagonalGraphLimit

/-! Actual zero-volume spectral subspace and inverse powers of the original
AL volume on the complete spin Haar star, without assuming a positive
spectral gap. The zero-volume space is the closure of genuine zero-volume
spin-kernel modes. The scalar constraint's right sqrt(V) wing kills every
such mode, so any closed extension of that actual ordered source kills the
whole zero-volume subspace. The unsandwiched source need not do so. -/
noncomputable section
namespace LQG.Kinematics.ALStarVolume
open LQG.Kinematics.Graph
open LQG.Kinematics.Diagonal
open scoped InnerProductSpace LinearPMap Topology

variable {E : Type} [Fintype E] [LinearOrder E]
variable (T : E → LQG.Geometry.FluxTetrahedron.V) (κ : ℝ)

abbrev Ind := Index E
abbrev HStar := Space E

def volumeZero : Submodule ℂ (HStar (E := E)) where
  carrier := {x | ∀ i : Ind (E := E), weights E T κ i ≠ 0 →
    inner ℂ (volumeBasis E T i) x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    rw [inner_add_right,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro c x hx i hi
    rw [inner_smul_right,hx i hi,mul_zero]

theorem volumeZero_closed : IsClosed (volumeZero T κ : Set (HStar (E := E))) := by
  have h : (volumeZero T κ : Set (HStar (E := E))) =
      ⋂ i : Ind (E := E), ⋂ (_ : weights E T κ i ≠ 0),
        {x : HStar (E := E) | inner ℂ (volumeBasis E T i) x = 0} := by
    ext x
    simp [volumeZero]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.inner continuous_id) continuous_const

theorem volumeZero_graph_iff (x : HStar (E := E)) :
    x ∈ volumeZero T κ ↔ (x,0) ∈ (volumeOp E T κ).graph := by
  constructor
  · intro h
    have hm : Matches (volumeBasis E T) (weights E T κ) x 0 := by
      intro i
      by_cases hi : weights E T κ i = 0
      · simp [hi]
      · rw [inner_zero_right]
        have hh : inner ℂ (volumeBasis E T i) x = 0 := h i hi
        rw [hh,mul_zero]
    let z : (volumeOp E T κ).domain := ⟨x,⟨0,hm⟩⟩
    have he : volumeOp E T κ z = 0 :=
      unique _ _ (coefficients _ _ z) hm
    exact (volumeOp E T κ).mem_graph_iff.mpr ⟨z,rfl,he⟩
  · rintro h i hi
    obtain ⟨z,hzx,hz⟩ := (volumeOp E T κ).mem_graph_iff.mp h
    have hm := coefficients (volumeBasis E T) (weights E T κ) z i
    change inner ℂ (volumeBasis E T i) (volumeOp E T κ z) = _ at hm
    rw [hz,hzx,inner_zero_right] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left (by exact_mod_cast hi)

def zeroCore : Submodule ℂ (HStar (E := E)) :=
  Submodule.span ℂ (Set.range (fun i : {i : Ind (E := E) // weights E T κ i = 0} =>
    volumeBasis E T i.val))

theorem zeroCore_closure : (zeroCore T κ).topologicalClosure = volumeZero T κ := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ (volumeZero_closed T κ)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩ j hj
    rw [orthonormal_iff_ite.mp (volumeBasis E T).orthonormal]
    have h : j ≠ i := by intro e; exact hj (e.symm ▸ hi)
    simp [h]
  · intro x hx
    have hs := (volumeBasis E T).hasSum_repr x
    apply mem_closure_of_tendsto hs (Filter.Eventually.of_forall ?_)
    intro I
    apply Submodule.sum_mem
    intro i _
    by_cases hi : weights E T κ i = 0
    · exact (zeroCore T κ).smul_mem _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    · have he : (volumeBasis E T).repr x i = 0 := by
        rw [(volumeBasis E T).repr_apply_apply]
        exact hx i hi
      rw [he,zero_smul]
      exact (zeroCore T κ).zero_mem

/-- The actual first inverse-volume graph exists on the full physical
spin Haar space, including zero-volume modes (pseudoinverse value 0).
Boundedness requires the separate four-ray positive-volume gap. -/
def actualInverseVolume : HStar (E := E) →ₗ.[ℂ] HStar (E := E) :=
  op (volumeBasis E T) (fun i => (weights E T κ i)⁻¹)

theorem inverseVolume_selfadjoint : IsSelfAdjoint (actualInverseVolume T κ) :=
  selfAdjoint _ _

def actualInverseHalfVolume : HStar (E := E) →ₗ.[ℂ] HStar (E := E) :=
  op (volumeBasis E T) (fun i => (Real.sqrt (weights E T κ i))⁻¹)

theorem inverseHalfVolume_selfadjoint : IsSelfAdjoint (actualInverseHalfVolume T κ) :=
  selfAdjoint _ _

def volumeWing : HStar (E := E) →ₗ.[ℂ] HStar (E := E) :=
  op (volumeBasis E T) (fun i => Real.sqrt (weights E T κ i))

theorem volumeWing_selfadjoint : IsSelfAdjoint (volumeWing T κ) := selfAdjoint _ _

theorem volumeWing_square_graph (x y : HStar (E := E)) :
    (x,y) ∈ (volumeOp E T κ).graph ↔
      ∃ u, (x,u) ∈ (volumeWing T κ).graph ∧ (u,y) ∈ (volumeWing T κ).graph := by
  let b := volumeBasis E T
  let v := weights E T κ
  let w := fun i => Real.sqrt (v i)
  have hs (i) : w i*w i = v i := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hle : (op b v).domain ≤ (op b w).domain := by
    intro x hx
    rw [weighted_domain] at hx ⊢
    have hbound : ∀ i, ‖(w i : ℂ)*b.repr x i‖ ≤
        ‖b.repr x i‖ + ‖(v i : ℂ)*b.repr x i‖ := by
      intro i
      have vnn : 0 ≤ v i := Real.sqrt_nonneg _
      have wnn : 0 ≤ w i := Real.sqrt_nonneg _
      simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg vnn,Real.norm_of_nonneg wnn]
      have hi : w i ≤ 1+v i := by
        nlinarith [hs i, sq_nonneg (w i-1)]
      have h := mul_le_mul_of_nonneg_right hi (norm_nonneg (b.repr x i))
      linarith
    exact ((b.repr x).memℓp'.norm.add hx.norm).mono hbound
  have spec_of_graph (q : Ind (E:=E) → ℝ) (p r : HStar (E:=E))
      (h : (p,r) ∈ (op b q).graph) : Matches b q p r := by
    obtain ⟨z,hz,he⟩ := (op b q).mem_graph_iff.mp h
    change (z:HStar (E:=E))=p at hz
    change op b q z=r at he
    rw [← hz,← he]
    exact coefficients _ _ z
  have graph_of_spec (q : Ind (E:=E) → ℝ) (p r : HStar (E:=E))
      (h : Matches b q p r) : (p,r) ∈ (op b q).graph := by
    let z : (op b q).domain := ⟨p,⟨r,h⟩⟩
    exact (op b q).mem_graph_iff.mpr ⟨z,rfl,unique _ _ (coefficients _ _ z) h⟩
  change (x,y) ∈ (op b v).graph ↔ _
  constructor
  · intro h
    obtain ⟨z,rfl,hzy⟩ := (op b v).mem_graph_iff.mp h
    let xw : (op b w).domain := ⟨(z:HStar (E:=E)),hle z.property⟩
    let u := op b w xw
    have hu := coefficients b w xw
    refine ⟨u,(op b w).mem_graph xw,graph_of_spec w u y ?_⟩
    intro i
    have hy := coefficients b v z i
    rw [hzy] at hy
    rw [hu i, ← mul_assoc, ← Complex.ofReal_mul,hs i]
    exact hy
  · rintro ⟨u,hxu,huy⟩
    have h1 := spec_of_graph w x u hxu
    have h2 := spec_of_graph w u y huy
    apply graph_of_spec v x y
    intro i
    rw [h2 i,h1 i,← mul_assoc,← Complex.ofReal_mul,hs i]

/-- Closed extensions of the real ordered source kill the entire actual
spectral zero-volume space once the source's zero columns have been
established. The next model layer must construct the original H' expression
and its finite-word domain explicitly. -/
theorem closed_source_zero (A : HStar (E := E) →ₗ.[ℂ] HStar (E := E))
    (hA : A.IsClosed) (h : ∀ i : Ind (E := E), weights E T κ i = 0 →
      (volumeBasis E T i,0) ∈ A.graph) (x : HStar (E := E))
    (hx : x ∈ volumeZero T κ) : (x,0) ∈ A.graph := by
  have hcl : IsClosed {x : HStar (E := E) | (x,0) ∈ A.graph} :=
    hA.preimage (continuous_id.prodMk continuous_const)
  have hk : (zeroCore T κ : Set (HStar (E := E))) ⊆ {x | (x,0) ∈ A.graph} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨i,rfl⟩ := hz; exact h i.val i.property
    | zero => exact A.graph.zero_mem
    | add x y _ _ hx hy =>
      change (x+y,0) ∈ A.graph
      simpa only [Prod.mk_add_mk,add_zero] using A.graph.add_mem hx hy
    | smul c x _ hx =>
      change (c • x,0) ∈ A.graph
      simpa only [Prod.smul_mk,smul_zero] using A.graph.smul_mem c hx
  apply closure_minimal hk hcl
  rw [← Submodule.topologicalClosure_coe,zeroCore_closure]
  exact hx

/-- Genuine finite AL volume eigenmode span and its ordered right wing,
not a domain imposed on the self-adjoint closure. -/
def finiteVolumeCore : Submodule ℂ (HStar (E:=E)) :=
  Submodule.span ℂ (Set.range (volumeBasis E T))

def finiteVolumeBasis : Module.Basis (Ind (E:=E)) ℂ (finiteVolumeCore T) :=
  Module.Basis.span (volumeBasis E T).orthonormal.linearIndependent

@[simp] theorem finiteVolumeBasis_coe (i : Ind (E:=E)) :
    ((finiteVolumeBasis T i : finiteVolumeCore T):HStar (E:=E)) = volumeBasis E T i :=
  Module.Basis.coe_span_apply _ _

def finiteWing : finiteVolumeCore T →ₗ[ℂ] finiteVolumeCore T :=
  (finiteVolumeBasis T).constr ℂ (fun i =>
    ((Real.sqrt (weights E T κ i) : ℝ) : ℂ) • finiteVolumeBasis T i)

theorem finiteWing_basis (i : Ind (E:=E)) :
    finiteWing T κ (finiteVolumeBasis T i) =
      (Real.sqrt (weights E T κ i) : ℂ) • finiteVolumeBasis T i := by
  simp [finiteWing,Module.Basis.constr_basis]

/-- The exact graph agreement of the actual positive volume wing on its
finite spin-network core, for every finite linear combination. -/
theorem finiteWing_graph (z : finiteVolumeCore T) :
    (z.val,(finiteWing T κ z).val) ∈ (volumeWing T κ).graph := by
  let B := finiteVolumeBasis T
  have hm (i : Ind (E:=E)) :
      (B i : finiteVolumeCore T).val ∈ (volumeWing T κ).domain := by
    rw [finiteVolumeBasis_coe]
    exact mode_mem _ _ _
  have hb (i : Ind (E:=E)) : ((B i).val,(finiteWing T κ (B i)).val) ∈ (volumeWing T κ).graph := by
    have h := (volumeWing T κ).mem_graph ⟨(B i).val,hm i⟩
    have h' : volumeWing T κ ⟨(B i).val,hm i⟩ =
        (Real.sqrt (weights E T κ i) : ℂ) • volumeBasis E T i := by
      change op (volumeBasis E T) (fun i => Real.sqrt (weights E T κ i)) _ = _
      have heq : (⟨(B i).val,hm i⟩ : (volumeWing T κ).domain) =
          ⟨volumeBasis E T i,mode_mem _ _ i⟩ := Subtype.ext (finiteVolumeBasis_coe T i)
      rw [heq]
      exact mode_eval (volumeBasis E T) (fun i => Real.sqrt (weights E T κ i)) i
    rw [h'] at h
    rw [finiteWing_basis]
    simpa only [Submodule.coe_smul_of_tower,finiteVolumeBasis_coe] using h
  let F : finiteVolumeCore T →ₗ[ℂ] HStar (E:=E) × HStar (E:=E) :=
    (finiteVolumeCore T).subtype.prod ((finiteVolumeCore T).subtype.comp (finiteWing T κ))
  have hker : ⊤ ≤ (volumeWing T κ).graph.comap F := by
    rw [← B.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hb i
  exact hker (Submodule.mem_top : z ∈ (⊤ : Submodule ℂ (finiteVolumeCore T)))

/-- Original ordered density expression −2 sqrt(V) H' sqrt(V) on the
finite-volume eigenmode span. B is the still separately constructed
unsandwiched finite physical source H'. This result derives zero-mode
annihilation from the actual AL square-root wing, not an assumed
zero-column identity. It applies once original H' acts on this core. -/
def orderedDensity (B : finiteVolumeCore T →ₗ[ℂ] finiteVolumeCore T) :
    HStar (E:=E) →ₗ.[ℂ] HStar (E:=E) where
  domain := finiteVolumeCore T
  toFun := (-2:ℂ) • ((finiteVolumeCore T).subtype.comp
    ((finiteWing T κ).comp (B.comp (finiteWing T κ))))

theorem orderedDensity_mode_zero (B : finiteVolumeCore T →ₗ[ℂ] finiteVolumeCore T)
    (i : Ind (E:=E)) (hi : weights E T κ i = 0) :
    (volumeBasis E T i,0) ∈ (orderedDensity T κ B).graph := by
  let z := finiteVolumeBasis T i
  have hz : finiteWing T κ z = 0 := by
    rw [show z = finiteVolumeBasis T i from rfl,finiteWing_basis,hi,Real.sqrt_zero,Complex.ofReal_zero,zero_smul]
  have h := (orderedDensity T κ B).mem_graph z
  change (z.val,(-2:ℂ) • (finiteWing T κ (B (finiteWing T κ z))).val) ∈ _ at h
  rw [hz,map_zero,map_zero,Submodule.coe_zero,smul_zero,show z.val = volumeBasis E T i from finiteVolumeBasis_coe T i] at h
  exact h

theorem orderedDensity_closed_extension_zero
    (B : finiteVolumeCore T →ₗ[ℂ] finiteVolumeCore T)
    (A : HStar (E:=E) →ₗ.[ℂ] HStar (E:=E))
    (hA : A.IsClosed) (he : orderedDensity T κ B ≤ A)
    (x : HStar (E:=E)) (hx : x ∈ volumeZero T κ) :
    (x,0) ∈ A.graph :=
  closed_source_zero T κ A hA (fun i hi =>
    (LinearPMap.le_graph_iff.mpr he) (orderedDensity_mode_zero T κ B i hi)) x hx

#print axioms finiteWing_graph
#print axioms orderedDensity_mode_zero
#print axioms orderedDensity_closed_extension_zero

#print axioms volumeZero_graph_iff
#print axioms zeroCore_closure
#print axioms inverseVolume_selfadjoint
#print axioms inverseHalfVolume_selfadjoint
#print axioms volumeWing_square_graph
#print axioms closed_source_zero
end LQG.Kinematics.ALStarVolume
