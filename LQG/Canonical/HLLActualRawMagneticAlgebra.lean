import LQG.Canonical.HLLActualALVolumeWord
import LQG.Canonical.HLLActualHolonomyBandGrowth
import LQG.Canonical.HLLClosedGraphCutLimit

/-! Exact all-spin raw normalized Haar algebra of source magnetic block
operators, retaining the independent target magnetic index. This
lifts the original finite AL/Q/flux matrices to the real Hilbert cuts,
not a replacement by a source-only Hilbert space. -/
namespace LQG.Canonical.HLLActualRawMagneticAlgebra
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.Kinematics.ALStarVolume
open LQG.Geometry.ActualAL
open HLLActualGaussSpinCore HLLActualALVolumeWord ReducedDustSpinCore HLLNativeFiniteWords
open HLLActualHolonomyBandGrowth HLLActualSpinCutProjection HLLClosedGraphCutLimit
open Matrix Finset
open scoped InnerProductSpace Matrix
noncomputable section
variable {E : Type} [Fintype E] [LinearOrder E]

abbrev MatFamily (E : Type) [Fintype E] [DecidableEq E] :=
  ∀ n : E→ℕ, Matrix (SpinBasis n) (SpinBasis n) ℂ

def rawCore' (n : E→ℕ) (t a : SpinBasis n) : preCore (E:=E) :=
  spinBasis (basis E) (label E ⟨n,t,a⟩)

theorem rawCore'_coe (n : E→ℕ) (t a : SpinBasis n) :
    (rawCore' n t a : Space E)=ALStarVolume.raw E n t a := spinBasis_coe _ _

def mColumn (F : MatFamily E) (n : E→ℕ) (t a : SpinBasis n) : preCore (E:=E) :=
  ∑ b : SpinBasis n,F n b a • rawCore' n t b

def mMap (F : MatFamily E) : preCore (E:=E)→ₗ[ℂ] preCore (E:=E) :=
  (spinBasis (basis E)).constr ℂ (fun s=>
    let q:=unlabel E s
    mColumn F q.1 q.2.1 q.2.2)

@[simp] theorem mMap_raw (F : MatFamily E) (n : E→ℕ) (t a : SpinBasis n) :
    mMap F (rawCore' n t a)=mColumn F n t a := by
  rw [mMap,rawCore',Module.Basis.constr_basis]
  rw [show unlabel E (label E ⟨n,t,a⟩)=⟨n,t,a⟩ from (labelEquiv E).left_inv _]

theorem mMap_ext {A B : preCore (E:=E)→ₗ[ℂ] preCore (E:=E)}
    (h : ∀ n t a,A (rawCore' n t a)=B (rawCore' n t a)) : A=B := by
  apply (spinBasis (basis E)).ext
  intro s
  obtain ⟨⟨n,t,a⟩,rfl⟩ := (labelEquiv E).surjective s
  exact h n t a

theorem mMap_add (F G : MatFamily E) : mMap (fun n=>F n+G n)=mMap F+mMap G := by
  apply mMap_ext
  intro n t a
  simp [mColumn,Matrix.add_apply,add_smul,Finset.sum_add_distrib]

theorem mMap_smul (z : ℂ) (F : MatFamily E) : mMap (fun n=>z•F n)=z•mMap F := by
  apply mMap_ext
  intro n t a
  simp [mColumn,Matrix.smul_apply,smul_smul,Finset.smul_sum]

theorem mMap_one : mMap (fun n : E→ℕ=>(1:Matrix (SpinBasis n) (SpinBasis n) ℂ))=LinearMap.id := by
  apply mMap_ext
  intro n t a
  simp [mColumn,Matrix.one_apply,ite_smul]

theorem mMap_mul (F G : MatFamily E) :
    mMap (fun n=>F n*G n)=(mMap F).comp (mMap G) := by
  apply mMap_ext
  intro n t a
  simp only [mMap_raw,mColumn,LinearMap.comp_apply,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Matrix.mul_apply,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm (G n b a)]

theorem mColumn_pair (F : MatFamily E) (n m : E→ℕ) (t a : SpinBasis n) (u b : SpinBasis m) :
    inner ℂ (mColumn F n t a : Space E) (rawCore' m u b : Space E)=
      inner ℂ (rawCore' n t a : Space E) (mColumn (fun n=> (F n)ᴴ) m u b : Space E) := by
  simp only [mColumn,Submodule.coe_sum,Submodule.coe_smul,rawCore'_coe,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,Matrix.conjTranspose_apply]
  by_cases h : (⟨n,t⟩ : (n:E→ℕ)×SpinBasis n)=⟨m,u⟩
  · cases h
    simp only [raw_inner_same,mul_ite, mul_one,mul_zero,ite_mul,one_mul,zero_mul]
    simp
  · have h' : (⟨n,t⟩ : (n:E→ℕ)×SpinBasis n)≠⟨m,u⟩ := h
    simp [raw_inner_different E n m _ _ _ _ h']

theorem mMap_pair (F : MatFamily E) (x y : preCore (E:=E)) :
    inner ℂ (mMap F x : Space E) y.val =
      inner ℂ x.val (mMap (fun n=>(F n)ᴴ) y : Space E) := by
  let cols : (E→Label)→preCore (E:=E) := fun s=>mColumn F
    (unlabel E s).1 (unlabel E s).2.1 (unlabel E s).2.2
  let adjcols : (E→Label)→preCore (E:=E) := fun s=>mColumn (fun n=>(F n)ᴴ)
    (unlabel E s).1 (unlabel E s).2.1 (unlabel E s).2.2
  have h : (spinWord (basis E) cols).IsFormalAdjoint (spinWord (basis E) adjcols) := by
    apply spinWord_formalAdjoint
    intro i j
    obtain ⟨⟨n,t,a⟩,rfl⟩ := (labelEquiv E).surjective i
    obtain ⟨⟨m,u,b⟩,rfl⟩ := (labelEquiv E).surjective j
    have hi : unlabel E (label E ⟨n,t,a⟩)=⟨n,t,a⟩ := (labelEquiv E).left_inv _
    have hj : unlabel E (label E ⟨m,u,b⟩)=⟨m,u,b⟩ := (labelEquiv E).left_inv _
    change inner ℂ (mColumn F n t a : Space E) (basis E (label E ⟨m,u,b⟩)) =
      inner ℂ (basis E (label E ⟨n,t,a⟩)) (mColumn (fun n=>(F n)ᴴ) m u b : Space E)
    simpa [rawCore',spinBasis_coe] using mColumn_pair F n m t a u b
  exact h x y

theorem mMap_cut (F : MatFamily E) (J : ℕ) (x : preCore (E:=E))
    (hx : x.val∈cut (basis E) rawCap J) : (mMap F x).val∈cut (basis E) rawCap J := by
  let S := cut (basis E) rawCap J
  have hs : ∀ z (hz : z∈S),((mMap F ⟨z,cut_le_core _ _ _ hz⟩):Space E)∈S := by
    intro z hz
    change z∈cut (basis E) rawCap J at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s,hs,rfl⟩ := hz
      obtain ⟨⟨n,t,a⟩,rfl⟩ := (labelEquiv E).surjective s
      have he : (⟨basis E (label E ⟨n,t,a⟩),cut_le_core _ _ _ (Submodule.subset_span ⟨_,hs,rfl⟩)⟩:preCore (E:=E))=rawCore' n t a :=
        Subtype.ext (spinBasis_coe _ _).symm
      change ((mMap F ⟨basis E (label E ⟨n,t,a⟩),_⟩):Space E)∈S
      rw [he,mMap_raw,mColumn,Submodule.coe_sum]
      apply Submodule.sum_mem
      intro b _
      rw [Submodule.coe_smul,rawCore'_coe]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨label E ⟨n,t,b⟩,hs,rfl⟩
    | zero =>
      change ((mMap F 0):Space E)∈S
      rw [map_zero]
      exact Submodule.zero_mem S
    | add x y hx hy ihx ihy =>
      rw [show (⟨x+y,cut_le_core _ _ _ (Submodule.add_mem _ hx hy)⟩:preCore (E:=E)) =
        (⟨x,cut_le_core _ _ _ hx⟩:preCore (E:=E)) + ⟨y,cut_le_core _ _ _ hy⟩ from rfl,
          map_add,Submodule.coe_add]
      exact S.add_mem ihx ihy
    | smul c x hx ih =>
      rw [show (⟨c•x,cut_le_core _ _ _ (Submodule.smul_mem _ c hx)⟩:preCore (E:=E)) =
        c • (⟨x,cut_le_core _ _ _ hx⟩:preCore (E:=E)) from rfl,map_smul,Submodule.coe_smul]
      exact S.smul_mem c ih
  exact hs x.val hx

theorem mMap_vol_eq (κ : ℝ) (T : E→LQG.Geometry.FluxTetrahedron.V) :
    mMap (fun n=>LQG.Geometry.ActualVolume.Vop κ n T)=volMap T κ := by
  apply mMap_ext
  intro n t a
  rw [mMap_raw]
  change mColumn (fun n=>LQG.Geometry.ActualVolume.Vop κ n T) n t a = volMap T κ (spinBasis (basis E) (label E ⟨n,t,a⟩))
  rw [volMap_basis]
  change _=volColumn T κ (label E ⟨n,t,a⟩)
  unfold volColumn
  rw [show unlabel E (label E ⟨n,t,a⟩)=⟨n,t,a⟩ from (labelEquiv E).left_inv _]
  rfl

#print axioms mMap_mul
#print axioms mMap_pair
#print axioms mMap_cut
#print axioms mMap_vol_eq
end
end LQG.Canonical.HLLActualRawMagneticAlgebra
