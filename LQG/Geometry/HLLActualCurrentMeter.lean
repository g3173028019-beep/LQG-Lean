import LQG.Canonical.HLLOriginalScalarGauge
import LQG.Canonical.HLLRectangularResolvent
import LQG.Geometry.WedgeFlux

/-! Original local bounded matter-current meter (§7 of the actual
Gaussian-current/Weyl/Regge note): angular cofactor on the complete
Peter-Weyl raw Haar core, direction-corrected local volume measurement,
actual primitive C_a and its full finite-core adjoint, and the final
finite-rank physical spin compression. -/
namespace LQG.Geometry.HLLActualCurrentMeter
open Matrix Finset
open scoped ComplexOrder MatrixOrder InnerProductSpace
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Kinematics.Graph.Spin.PW LQG.Kinematics.Graph.Spin.Block LQG.Kinematics.ALStarVolume
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALGauss LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.FiniteLegGauss
open LQG.Geometry.ActualVolume LQG.Geometry.WedgeFlux
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.HLLActualGaussSpinCore LQG.Canonical.HLLActualSpinReorientation
open LQG.Canonical.HLLActualVertexVolumeGauge LQG.Canonical.HLLActualCloverCovariance
open LQG.Canonical.HLLOriginalScalarGauge LQG.Canonical.HLLOriginalPositiveRealization
open LQG.Canonical.HLLActualSpinCutProjection
noncomputable section
variable {E V : Type} [Fintype E] [LinearOrder E] [Fintype V]
variable (Γ : Graph V E)

/-- Six physical cubical incidences in outgoing-root coordinates;
spectator edges have no angular coefficient. -/
structure StarArms (v : V) where
  arms : Fin 6 ↪ E
  incident : ∀ a, Γ.source (arms a)=v ∨ Γ.target (arms a)=v

def plusArm (i : Fin 3) : Fin 6 := ⟨2*i.val,by omega⟩
def minusArm (i : Fin 3) : Fin 6 := ⟨2*i.val+1,by omega⟩

def angular (n : E→ℕ) (s : Fin 6 ↪ E) (c : ℝ) (i : Fin 3) (a : Axis) : Mat (SpinBasis n) :=
  (c:ℂ) • (geomLegs n (s (plusArm i)) a - geomLegs n (s (minusArm i)) a)

theorem angular_herm (n : E→ℕ) (s : Fin 6 ↪ E) (c : ℝ) (i : Fin 3) (a : Axis) :
    (angular n s c i a)ᴴ=angular n s c i a := by
  simp [angular,conjTranspose_smul,conjTranspose_sub,legs_herm]

theorem angular_commute (n : E→ℕ) (s : Fin 6 ↪ E) (c : ℝ) (i j : Fin 3) (hij : i≠j)
    (a b : Axis) : Commute (angular n s c i a) (angular n s c j b) := by
  have hpp : s (plusArm i)≠s (plusArm j) := by
    intro he
    apply hij
    have h' := congrArg Fin.val (s.injective he)
    apply Fin.ext
    simp [plusArm] at h'
    omega
  have hmm : s (minusArm i)≠s (minusArm j) := by
    intro he
    apply hij
    have h' := congrArg Fin.val (s.injective he)
    apply Fin.ext
    simp [minusArm] at h'
    omega
  have hpm : s (plusArm i)≠s (minusArm j) := by
    intro he
    have h' := congrArg Fin.val (s.injective he)
    simp [plusArm,minusArm] at h'
    omega
  have hmp : s (minusArm i)≠s (plusArm j) := by
    intro he
    have h' := congrArg Fin.val (s.injective he)
    simp [plusArm,minusArm] at h'
    omega
  unfold angular
  exact (((show Commute _ _ from legs_commute n _ _ hpp a b).sub_right
    (show Commute _ _ from legs_commute n _ _ hpm a b)).sub_left
      ((show Commute _ _ from legs_commute n _ _ hmp a b).sub_right
       (show Commute _ _ from legs_commute n _ _ hmm a b))).smul_left (c:ℂ) |>.smul_right (c:ℂ)

def cofactor (n : E→ℕ) (s : Fin 6 ↪ E) (c : ℝ) (i : Fin 3) (a : Axis) :=
  crossOp (angular n s c (i+1)) (angular n s c (i+2)) a

theorem cofactorHerm (n : E→ℕ) (s : Fin 6 ↪ E) (c : ℝ) (i : Fin 3) (a : Axis) :
    (cofactor n s c i a)ᴴ=cofactor n s c i a :=
  cross_herm _ _ (angular_herm n s c _) (angular_herm n s c _)
    (fun a b => (angular_commute n s c _ _ (by decide +revert) a b).eq) a

/-- The Haar PW coefficient vectors use source magnetic transpose
(as in the actual rooted sourceMatrix gauge action). Cross-products
have commuting distinct arms, so transposing the assembled cofactor
gives exactly the product of the true transposed angular matrices. -/
def actualCoframeMat (n : E→ℕ) (s : Fin 6 ↪ E) (κ μ c : ℝ)
    (T : E→LQG.Geometry.FluxTetrahedron.V) (r : ℝ→ℝ) (i : Fin 3) (a : Axis) : Mat (SpinBasis n) :=
  let B := (cofactor n s c i a)ᵀ
  let R := cfc (fun q=>r (shape κ q/μ^3)) (actualQ n T)
  ((1/2:ℝ):ℂ) • (R*B+B*R)

theorem coframeMatHerm (n : E→ℕ) (s : Fin 6 ↪ E) (κ μ c : ℝ)
    (T : E→LQG.Geometry.FluxTetrahedron.V) (r : ℝ→ℝ) (i : Fin 3) (a : Axis) :
    (actualCoframeMat n s κ μ c T r i a).IsHermitian := by
  have hB : ((cofactor n s c i a)ᵀ)ᴴ=(cofactor n s c i a)ᵀ :=
    (show (cofactor n s c i a).IsHermitian from cofactorHerm n s c i a).transpose
  have hR : (cfc (fun q=>r (shape κ q/μ^3)) (actualQ n T))ᴴ =
      cfc (fun q=>r (shape κ q/μ^3)) (actualQ n T) :=
    (IsSelfAdjoint.cfc (a:=actualQ n T) (f:=fun q=>r (shape κ q/μ^3))).isHermitian
  unfold Matrix.IsHermitian
  simp only [actualCoframeMat,conjTranspose_smul,conjTranspose_add,conjTranspose_mul,hR,hB]
  simp
  abel

/-- Exact block coefficients: every whole graph spin is preserved
and unrelated target magnetic factors are the identity. -/
def entryAux (B : (n:E→ℕ)→Mat (SpinBasis n)) (n m : E→ℕ)
    (a t : SpinBasis n) (b u : SpinBasis m) : ℂ :=
  if h : n=m then
    if (h ▸ t)=u then B m (h ▸ a) b else 0
  else 0

def entry (B : (n:E→ℕ)→Mat (SpinBasis n)) (s t : E→Label) : ℂ :=
  let i := unlabel E s
  let j := unlabel E t
  entryAux B i.1 j.1 i.2.2 i.2.1 j.2.2 j.2.1

theorem entryBanded (B : (n:E→ℕ)→Mat (SpinBasis n)) :
    Banded (maxSpin (fun (s:E→Label) e => (s e).twiceJ)) 0 (entry B) := by
  apply block_banded
  intro s t h e
  have he : (unlabel E s).1=(unlabel E t).1 := by
    by_contra hn
    exact h (by simp [entry,entryAux,hn])
  exact congrFun he e

theorem entryHerm (B : (n:E→ℕ)→Mat (SpinBasis n)) (hB : ∀ n,(B n).IsHermitian)
    (s t : E→Label) : star (entry B t s)=entry B s t := by
  unfold entry
  rcases unlabel E s with ⟨n,u,a⟩
  rcases unlabel E t with ⟨m,v,b⟩
  dsimp
  by_cases hn : n=m
  · subst m
    by_cases ht : u=v
    · subst v
      simp only [entryAux,dif_pos rfl,if_pos rfl]
      exact congrFun (congrFun (hB n) a) b
    · simp [entryAux,ht,Ne.symm ht]
  · simp [entryAux,hn,Ne.symm hn]

def blockWord (B : (n:E→ℕ)→Mat (SpinBasis n)) : Word (basis E) :=
  nativeWord (basis E) (maxSpin (fun (s:E→Label) e =>(s e).twiceJ)) rawFiniteCap (entry B) 0 (entryBanded B)

theorem blockWord_entry (B : (n:E→ℕ)→Mat (SpinBasis n)) (s t : E→Label) :
    inner ℂ (basis E s) ((blockWord B).forward (spinBasis (basis E) t) : Space E)=entry B s t :=
  native_entry _ _ _ _ _ _ _ _

theorem blockWord_sym (B : (n:E→ℕ)→Mat (SpinBasis n)) (hB : ∀ n,(B n).IsHermitian) :
    (blockWord B).backward=(blockWord B).forward := by
  let cp := maxSpin (fun (s:E→Label) e =>(s e).twiceJ)
  let C := fun j=>nativeColumn cp rawFiniteCap (entry B) 0 (entryBanded B) j
  let D := fun j=>nativeAdjColumn cp rawFiniteCap (entry B) 0 (entryBanded B) j
  change (spinBasis (basis E)).constr ℂ (fun j=>column (basis E) (D j)) =
    (spinBasis (basis E)).constr ℂ (fun j=>column (basis E) (C j))
  have he : D=C := by
    funext j
    ext i
    exact entryHerm B hB i j
  rw [he]


/-- Incoming physical arms are inverted before taking the angular
matrix, and inverted back after it, by the actual Haar unitary. -/
def coframeWord (v : V) (s : StarArms Γ v) (T : VertexTangents Γ)
    (p : Params) (μ c : ℝ) (r : ℝ→ℝ) (i : Fin 3) (a : Axis) : Word (basis E) :=
  let W := blockWord (fun n=>actualCoframeMat n s.arms
    (LQG.Canonical.HLLActualVolumeScale.alScale p.beta p.lp2) μ c (T.tangent v) r i a)
  let A := (reoCore (revAt Γ v)).toLinearMap
  ⟨A.comp (W.forward.comp A),A.comp (W.backward.comp A),by
    intro x y
    let U := reoCore (revAt Γ v)
    have hi (a b : preCore (E:=E)) : inner ℂ (U a : Space E) b.val =
        inner ℂ a.val (U b : Space E) := by
      have hh := U.inner_map_map a (U b)
      change inner ℂ (U a : Space E) (U (U b) : Space E) = inner ℂ a.val (U b : Space E) at hh
      rw [reoCore_involution] at hh
      exact hh
    change inner ℂ (U (W.forward (U x)) : Space E) y.val =
      inner ℂ x.val (U (W.backward (U y)) : Space E)
    rw [hi,W.pairing,←hi]⟩

def axisToFin : Axis→Fin 3 | .x=>0 | .y=>1 | .z=>2

/-- Actual complete signed local vector primitive C_a. Its true
adjoint acts after the coframe, so there is no replacement by separate
color-square meters. -/
def currentWord (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (i : Fin 3) : Word (basis E) :=
  scale ((ς/(4*μ^3):ℝ):ℂ) (sumW (fun a : Fin 3 =>
    let ax : Axis := if a=0 then .x else if a=1 then .y else .z
    let W := comp (coframeWord Γ v s T p μ c r i ax) (vectorRaw Γ C T p v a)
    add W (adj W)))

private theorem sym_sum_scaled {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {I : Type*} (b : HilbertBasis I ℂ H)
    (W : Fin 3→Word b) (c : ℝ) :
    (LQG.Canonical.HLLNativeFiniteWords.scale (c:ℂ)
      (sumW (fun a=>LQG.Canonical.HLLNativeFiniteWords.add (W a) (adj (W a))))).backward =
    (LQG.Canonical.HLLNativeFiniteWords.scale (c:ℂ)
      (sumW (fun a=>LQG.Canonical.HLLNativeFiniteWords.add (W a) (adj (W a))))).forward := by
  change (star (c:ℂ)) • (∑ a, ((W a).backward+(W a).forward)) =
    (c:ℂ) • (∑ a, ((W a).forward+(W a).backward))
  simp only [Complex.star_def,Complex.conj_ofReal]
  apply congrArg ((c:ℂ) • ·)
  exact Finset.sum_congr rfl (fun a _=>add_comm _ _)

theorem currentWord_sym (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (i : Fin 3) :
    (currentWord Γ C T p v s ς μ c r i).backward=(currentWord Γ C T p v s ς μ c r i).forward :=
  sym_sum_scaled (basis E) (fun a =>
    comp (coframeWord Γ v s T p μ c r i (if a=0 then .x else if a=1 then .y else .z))
      (vectorRaw Γ C T p v a)) (ς/(4*μ^3))

/-- Actual physical Gauss-basis compression. Its finite matrix
elements are exactly those of the raw symmetrically ordered word. -/
def physicalCurrentWord (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (i : Fin 3) : Word (gaussBasis Γ) :=
  actualGaussWord Γ (currentWord Γ C T p v s ς μ c r i)

private theorem gaussSym (W : Word (basis E)) (hW : W.backward=W.forward) :
    (actualGaussWord Γ W).backward=(actualGaussWord Γ W).forward := by
  change (P Γ).comp (W.backward.comp (J Γ))=(P Γ).comp (W.forward.comp (J Γ))
  rw [hW]

theorem physicalCurrent_sym (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (i : Fin 3) :
    (physicalCurrentWord Γ C T p v s ς μ c r i).backward=
      (physicalCurrentWord Γ C T p v s ς μ c r i).forward :=
  gaussSym Γ _ (currentWord_sym Γ C T p v s ς μ c r i)


open LQG.Canonical.HLLRectangularResolvent
def cappedCurrent (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (i : Fin 3) (N : ℕ) :
    Γ.gaussSpace →L[ℂ] Γ.gaussSpace :=
  (gaussSpinProjection Γ N).comp
    (rect (gaussBasis Γ) (gaussCap Γ) (gaussCap_finite Γ)
      (physicalCurrentWord Γ C T p v s ς μ c r i) N)

theorem cappedCurrent_mem (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (i : Fin 3) (N : ℕ)
    (x : Γ.gaussSpace) :
    cappedCurrent Γ C T p v s ς μ c r i N x ∈ cut (gaussBasis Γ) (gaussCap Γ) N :=
  cutP_mem (gaussBasis Γ) (gaussCap Γ) (gaussCap_finite Γ) N _

private theorem cap_sa {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {I : Type*} (b : HilbertBasis I ℂ H) (cap : I→ℕ)
    (hf : ∀ N,{i | cap i≤N}.Finite) (W : Word b) (hW : W.backward=W.forward) (N : ℕ) :
    IsSelfAdjoint ((cutP b cap hf N).comp (rect b cap hf W N)) := by
  let K := cut b cap N
  letI : FiniteDimensional ℂ K := cutFinDim b cap hf N
  let Q := K.starProjection
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  have hm (z : H) : Q z ∈ spinCore b := cut_le_core b cap N (cutP_mem b cap hf N z)
  let x' : spinCore b := ⟨Q x,hm x⟩
  let y' : spinCore b := ⟨Q y,hm y⟩
  change inner ℂ (Q (rect b cap hf W N x)) y = inner ℂ x (Q (rect b cap hf W N y))
  calc
    _ = inner ℂ (rect b cap hf W N x) (Q y) := K.inner_starProjection_left_eq_right _ _
    _ = inner ℂ (W.forward x' : H) y'.val := by rw [rect_value]; rfl
    _ = inner ℂ x'.val (W.forward y' : H) := by rw [W.pairing,hW]
    _ = inner ℂ (Q x) (rect b cap hf W N y) := by rw [rect_value]; rfl
    _ = _ := K.inner_starProjection_left_eq_right _ _

theorem cappedCurrent_selfAdjoint (C : Clover Γ) (T : VertexTangents Γ) (p : Params)
    (v : V) (s : StarArms Γ v) (ς μ c : ℝ) (r : ℝ→ℝ) (i : Fin 3) (N : ℕ) :
    IsSelfAdjoint (cappedCurrent Γ C T p v s ς μ c r i N) :=
  cap_sa (gaussBasis Γ) (gaussCap Γ) (gaussCap_finite Γ)
      (physicalCurrentWord Γ C T p v s ς μ c r i) (physicalCurrent_sym Γ C T p v s ς μ c r i) N

#print axioms coframeMatHerm
#print axioms blockWord_entry
#print axioms blockWord_sym
#print axioms currentWord_sym
#print axioms cappedCurrent_selfAdjoint
end
end LQG.Geometry.HLLActualCurrentMeter
