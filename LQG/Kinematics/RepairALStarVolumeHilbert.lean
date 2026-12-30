import LQG.Kinematics.SpinFourier
import LQG.Kinematics.DiagonalFluxDomain
import LQG.Geometry.ActualVolume

/-! The actual AL volume operator on the full finite outgoing-star Haar
Hilbert space (all spin labels, all source and target magnetic indices).
The finite matrices are the original oriented cubic of the group-derived
flux matrices, and their spectral square roots are the original Vop.
Assemble the actual unitary eigenvector columns into a complete Haar
Hilbert basis, then prove the maximal self-adjoint volume graph and its
exact original magnetic matrix entries. No abstract volume eigenbasis or
bounded spin cutoff is assumed. -/
noncomputable section
set_option maxHeartbeats 250000
namespace LQG.Kinematics.ALStarVolume
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.ActualAL LQG.Geometry.ActualVolume
open scoped InnerProductSpace LinearPMap Matrix
open Matrix Finset Unitary

variable (E : Type) [Fintype E] [LinearOrder E]

/-- Spin colors, untouched target indices, and source spectral index.
This is an infinite countable family even on a fixed nonempty star. -/
abbrev Index := (n : E → ℕ) × SpinBasis n × SpinBasis n

def label (s : Index E) : E → Label :=
  fun e => ⟨s.1 e,s.2.2 e,s.2.1 e⟩

def unlabel (s : E → Label) : Index E :=
  ⟨fun e => (s e).twiceJ,fun e => (s e).tgt,fun e => (s e).src⟩

def labelEquiv : Index E ≃ (E → Label) where
  toFun := label E
  invFun := unlabel E
  left_inv := by rintro ⟨n,t,a⟩; rfl
  right_inv := by
    intro s
    funext e
    change Label.mk (s e).twiceJ (s e).src (s e).tgt = s e
    cases s e
    rfl

def raw (n : E → ℕ) (t a : SpinBasis n) : Space E :=
  PW.basis E (label E ⟨n,t,a⟩)

theorem raw_inner_same (n : E → ℕ) (t a b : SpinBasis n) :
    inner ℂ (raw E n t a) (raw E n t b) = if a=b then 1 else 0 := by
  unfold raw
  rw [orthonormal_iff_ite.mp (PW.basis E).orthonormal]
  have h : label E ⟨n,t,a⟩ = label E ⟨n,t,b⟩ ↔ a=b := by
    constructor
    · intro q
      have he := (labelEquiv E).injective q
      cases he
      rfl
    · rintro rfl; rfl
  simp only [h]

theorem raw_inner_different (n m : E → ℕ) (t a : SpinBasis n) (u b : SpinBasis m)
    (h : (⟨n,t⟩ : (n : E → ℕ) × SpinBasis n) ≠ ⟨m,u⟩) :
    inner ℂ (raw E n t a) (raw E m u b) = 0 := by
  unfold raw
  rw [orthonormal_iff_ite.mp (PW.basis E).orthonormal]
  apply if_neg
  intro he
  apply h
  exact congrArg (fun s : Index E => (⟨s.1,s.2.1⟩ : (n : E → ℕ) × SpinBasis n))
    ((labelEquiv E).injective he)

variable (T : E → LQG.Geometry.FluxTetrahedron.V)

def U (n : E → ℕ) : Matrix (SpinBasis n) (SpinBasis n) ℂ :=
  (herm n T).eigenvectorUnitary

theorem UH_U (n : E → ℕ) : (U E T n)ᴴ * U E T n = 1 :=
  Unitary.coe_star_mul_self (herm n T).eigenvectorUnitary

theorem U_UH (n : E → ℕ) : U E T n * (U E T n)ᴴ = 1 :=
  Unitary.coe_mul_star_self (herm n T).eigenvectorUnitary

def eigenState (s : Index E) : Space E :=
  ∑ a : SpinBasis s.1, U E T s.1 a s.2.2 • raw E s.1 s.2.1 a

private theorem eigen_inner_same (n : E → ℕ) (t i j : SpinBasis n) :
    inner ℂ (eigenState E T ⟨n,t,i⟩) (eigenState E T ⟨n,t,j⟩) =
      if i=j then 1 else 0 := by
  calc
    _ = ∑ a : SpinBasis n, star (U E T n a i) * U E T n a j := by
      simp only [eigenState,sum_inner,inner_sum,inner_smul_left,inner_smul_right,raw_inner_same]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro b _ hb; simp [hb]
      · simp
    _ = ((U E T n)ᴴ * U E T n) i j := by
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply]
    _ = _ := by rw [UH_U,Matrix.one_apply]

theorem eigenState_orthonormal : Orthonormal ℂ (eigenState E T) := by
  rw [orthonormal_iff_ite]
  rintro ⟨n,t,i⟩ ⟨m,u,j⟩
  by_cases h : (⟨n,t⟩ : (n : E → ℕ) × SpinBasis n) = ⟨m,u⟩
  · cases h
    rw [eigen_inner_same]
    have h : (⟨n,t,i⟩ : Index E) = ⟨n,t,j⟩ ↔ i=j := by
      constructor
      · intro hh; cases hh; rfl
      · rintro rfl; rfl
    simp only [h]
  · have hn : (⟨n,t,i⟩ : Index E) ≠ ⟨m,u,j⟩ := by
      intro h'; apply h
      exact congrArg (fun s : Index E => (⟨s.1,s.2.1⟩ : (n : E → ℕ) × SpinBasis n)) h'
    rw [if_neg hn]
    simp only [eigenState,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
      raw_inner_different E n m t _ u _ h,mul_zero,Finset.sum_const_zero]

/-- Exact inverse finite magnetic rotation, hence density of all physical
volume eigenstates with no discarded spin sectors. -/
theorem raw_expansion (n : E → ℕ) (t a : SpinBasis n) :
    raw E n t a = ∑ i : SpinBasis n, star (U E T n a i) • eigenState E T ⟨n,t,i⟩ := by
  symm
  simp only [eigenState,Finset.smul_sum,smul_smul]
  calc
    (∑ i : SpinBasis n, ∑ b : SpinBasis n, (star (U E T n a i) * U E T n b i) • raw E n t b) =
      ∑ b : SpinBasis n, ∑ i : SpinBasis n, (star (U E T n a i) * U E T n b i) • raw E n t b := Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_smul]
      have h (b : SpinBasis n) : ∑ i, star (U E T n a i) * U E T n b i =
          if b=a then 1 else 0 := by
        have hu := congrArg (fun M : Matrix (SpinBasis n) (SpinBasis n) ℂ => M b a) (U_UH E T n)
        simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,mul_comm] using hu
      simp_rw [h]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · simp

theorem eigenState_total : ⊤ ≤ (Submodule.span ℂ (Set.range (eigenState E T))).topologicalClosure := by
  let A := Submodule.span ℂ (Set.range (eigenState E T))
  have hle : Submodule.span ℂ (Set.range (PW.state E)) ≤ A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    let q := unlabel E s
    have e : PW.state E s = raw E q.1 q.2.1 q.2.2 := by
      rw [raw,PW.basis_apply]
      exact congrArg (PW.state E) ((labelEquiv E).right_inv s).symm
    rw [e,raw_expansion E T]
    exact A.sum_mem (fun i _ => A.smul_mem _ (Submodule.subset_span ⟨_,rfl⟩))
  exact (PW.state_total E).trans (Submodule.topologicalClosure_mono hle)

def volumeBasis : HilbertBasis (Index E) ℂ (Space E) :=
  HilbertBasis.mk (eigenState_orthonormal E T) (eigenState_total E T)

@[simp] theorem volumeBasis_apply (s : Index E) : volumeBasis E T s = eigenState E T s := by
  rw [volumeBasis,HilbertBasis.coe_mk]

def weights (κ : ℝ) (s : Index E) : ℝ := shape κ ((herm s.1 T).eigenvalues s.2.2)

def volumeOp (κ : ℝ) : Space E →ₗ.[ℂ] Space E :=
  LQG.Kinematics.Diagonal.op (volumeBasis E T) (weights E T κ)

theorem volume_selfadjoint (κ : ℝ) : IsSelfAdjoint (volumeOp E T κ) :=
  LQG.Kinematics.Diagonal.selfAdjoint _ _

theorem volume_domain (κ : ℝ) (ψ : Space E) :
    ψ ∈ (volumeOp E T κ).domain ↔
      Memℓp (fun s => (weights E T κ s : ℂ)*(volumeBasis E T).repr ψ s) 2 :=
  LQG.Kinematics.Diagonal.weighted_domain _ _ _

theorem volume_graph_closure (κ : ℝ) :
    (LQG.Kinematics.Diagonal.core (volumeBasis E T) (weights E T κ)).graph.topologicalClosure =
      (volumeOp E T κ).graph :=
  LQG.Kinematics.Diagonal.core_graph_closure _ _

/-- The actual matrix spectral formula for the original AL physical volume,
with all universal orientation and physical scale factors unchanged. -/
theorem actual_matrix_entry (κ : ℝ) (n : E → ℕ) (b a : SpinBasis n) :
    Vop κ n T b a = ∑ i : SpinBasis n,
       star (U E T n a i) * (weights E T κ ⟨n,b,i⟩ : ℂ) * U E T n b i := by
  have hv : Vop κ n T = (herm n T).cfc (shape κ) := by
    unfold Vop
    rw [(herm n T).cfc_eq]
  rw [show Vop κ n T b a = ((herm n T).cfc (shape κ)) b a from congrArg (fun M : Matrix (SpinBasis n) (SpinBasis n) ℂ => M b a) hv]
  simp only [Matrix.IsHermitian.cfc,conjStarAlgAut_apply,Function.comp_apply]
  change (U E T n * diagonal (fun i => (shape κ ((herm n T).eigenvalues i) : ℂ)) *
    (U E T n)ᴴ) b a = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  unfold weights
  ring

/-- Apply the genuine finite physical matrix to a raw Haar ket. The
finite eigenvector change of coordinates is exact. -/
theorem raw_volume_expansion (κ : ℝ) (n : E → ℕ) (t a : SpinBasis n) :
    (∑ i : SpinBasis n, (star (U E T n a i) * (weights E T κ ⟨n,t,i⟩ : ℂ)) •
      eigenState E T ⟨n,t,i⟩) =
      ∑ b : SpinBasis n, Vop κ n T b a • raw E n t b := by
  let u : Matrix (SpinBasis n) (SpinBasis n) ℂ := U E T n
  let w : SpinBasis n → ℂ := fun i => (weights E T κ ⟨n,t,i⟩ : ℂ)
  let r : SpinBasis n → Space E := raw E n t
  change (∑ i, (star (u a i) * w i) • (∑ b, u b i • r b)) =
    ∑ b, Vop κ n T b a • r b
  simp only [Finset.smul_sum,smul_smul]
  calc
    (∑ i : SpinBasis n, ∑ b : SpinBasis n, (star (u a i) * w i * u b i) • r b) =
      ∑ b : SpinBasis n, ∑ i : SpinBasis n, (star (u a i) * w i * u b i) • r b :=
        Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_smul]
      congr 1
      exact (actual_matrix_entry E T κ n b a).symm

/-- On every actual magnetic spin-network ket, the unbounded Hilbert
volume graph is exactly the finite matrix column of Vop (not just its
eigenvalue list). Target indices are untouched. -/
theorem volume_raw_graph (κ : ℝ) (n : E → ℕ) (t a : SpinBasis n) :
    (raw E n t a,∑ b : SpinBasis n, Vop κ n T b a • raw E n t b) ∈
      (volumeOp E T κ).graph := by
  let f (i : SpinBasis n) : Space E :=
    star (U E T n a i) • eigenState E T ⟨n,t,i⟩
  let g (i : SpinBasis n) : Space E :=
    (star (U E T n a i) * (weights E T κ ⟨n,t,i⟩ : ℂ)) • eigenState E T ⟨n,t,i⟩
  have hsum : (∑ i : SpinBasis n, (f i,g i)) ∈ (volumeOp E T κ).graph := by
    apply Submodule.sum_mem
    intro i _
    let s : Index E := ⟨n,t,i⟩
    have h := (volumeOp E T κ).mem_graph
      ⟨volumeBasis E T s,LQG.Kinematics.Diagonal.mode_mem _ _ s⟩
    rw [show volumeOp E T κ
      ⟨volumeBasis E T s,LQG.Kinematics.Diagonal.mode_mem _ _ s⟩ =
      (weights E T κ s : ℂ) • volumeBasis E T s from
      LQG.Kinematics.Diagonal.mode_eval _ _ s] at h
    have hh := (volumeOp E T κ).graph.smul_mem (star (U E T n a i)) h
    simpa only [Prod.smul_mk,volumeBasis_apply,smul_smul,f,g,s] using hh
  have hpair : (∑ i : SpinBasis n, (f i,g i)) =
      (raw E n t a,∑ b : SpinBasis n, Vop κ n T b a • raw E n t b) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact (raw_expansion E T n t a).symm
    · rw [Prod.snd_sum]
      exact raw_volume_expansion E T κ n t a
  rwa [hpair] at hsum

#print axioms eigenState_orthonormal
#print axioms eigenState_total
#print axioms volume_selfadjoint
#print axioms volume_domain
#print axioms volume_graph_closure
#print axioms actual_matrix_entry
#print axioms volume_raw_graph
end LQG.Kinematics.ALStarVolume
