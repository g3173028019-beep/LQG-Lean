import LQG.Canonical.ReducedDustSpinCore
import LQG.Canonical.CubicDustQuantumGeometryScale
import LQG.Kinematics.KSQSDHighSpinPhysicalBridge

/-! Normalized spin-network finite-word/adjoint realization of the
HLL cubical Hamiltonian (2005.00883v3 eqs. 31–36). The primitive data
are actual Peter–Weyl entry kernels with their existing spin selection
rules. All finite row/column, composition and adjoint steps below are
proved, and the resulting physical word feeds the repaired Hilbert core.
The Gauss restriction and matrix elements of the primitive SU(2)
operators themselves are model-side input, not new axioms. -/
namespace LQG.Canonical.HLLNativeFiniteWords
open Set
open scoped InnerProductSpace BigOperators
open LQG.Canonical.ReducedDustSpinCore
open LQG.Canonical.ReducedDustActualPositiveHamiltonian
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*}

/-- The actual finite-span basis vector with prescribed finite
Peter–Weyl coefficient column. -/
def column (b : HilbertBasis κ ℂ H) (c : κ →₀ ℂ) : spinCore b :=
  (spinBasis b).repr.symm c

@[simp] theorem column_repr (b : HilbertBasis κ ℂ H) (c : κ →₀ ℂ) :
    (spinBasis b).repr (column b c) = c := LinearEquiv.apply_symm_apply _ _

/-- Basis coefficient is the normalized Hilbert matrix element, not
a formal symbol or a nonnormalized magnetic vector entry. -/
theorem column_inner (b : HilbertBasis κ ℂ H) (c : κ →₀ ℂ) (i : κ) :
    inner ℂ (b i) (column b c : H) = c i := by
  have hc : (column b c : H) = Finsupp.linearCombination ℂ b c := by
    change (((spinBasis b).repr.symm c : spinCore b) : H) = _
    rw [Module.Basis.repr_symm_apply]
    exact Finsupp.apply_linearCombination ℂ (spinCore b).subtype (spinBasis b) c |>.trans
      (by congr; funext j; exact spinBasis_coe b j)
  rw [hc]
  exact b.orthonormal.inner_right_finsupp c i

/-- The fixed-graph bound per finite word is a cap on doubled edge
spins. Its finite fibers follow from the finite edge set and finite
magnetic/intertwiner multiplicities. -/
def Banded (cap : κ → Nat) (r : Nat) (a : κ → κ → ℂ) : Prop :=
  ∀ i j, a i j ≠ 0 → cap i ≤ cap j+r ∧ cap j ≤ cap i+r

/-- Convert the existing per-edge doubled-spin selection law to the
simultaneous cap used for genuine finite graph matrix columns. -/
def maxSpin {E : Type*} [Fintype E] (sp : κ → E → Nat) (i : κ) : Nat :=
  Finset.univ.sup (sp i)

theorem edgewise_banded {E : Type*} [Fintype E] (sp : κ → E → Nat)
    (r : Nat) (a : κ → κ → ℂ)
    (h : ∀ i j, a i j ≠ 0 → ∀ e, sp i e ≤ sp j e+r ∧ sp j e ≤ sp i e+r) :
    Banded (maxSpin sp) r a := by
  intro i j hij
  constructor
  · apply Finset.sup_le
    intro e he
    have he' : sp j e ≤ maxSpin sp j := Finset.le_sup (f := sp j) he
    have hh := (h i j hij e).1
    omega
  · apply Finset.sup_le
    intro e he
    have he' : sp i e ≤ maxSpin sp i := Finset.le_sup (f := sp i) he
    have hh := (h i j hij e).2
    omega

/-- Native fundamental holonomy element: one edge takes the genuine
j±1/2 Clebsch–Gordan channel, all other spins stay fixed. We reuse the
verified doubled-spin Reach shift lemma rather than allowing arbitrary
spin growth. -/
theorem fundamental_banded {E : Type*} [Fintype E] (sp : κ → E → Nat)
    (a : κ → κ → ℂ) (e₀ : E)
    (h : ∀ i j, a i j ≠ 0 → ∀ e,
      (e = e₀ ∧ LQG.Kinematics.KS.QSDHighSpinPhysicalBridge.Reach 1 (sp j e) (sp i e)) ∨
      (e ≠ e₀ ∧ sp i e = sp j e)) : Banded (maxSpin sp) 1 a := by
  apply edgewise_banded
  intro i j hij e
  rcases h i j hij e with ⟨_,hr⟩ | ⟨_,he⟩
  · exact (LQG.Kinematics.KS.QSDHighSpinPhysicalBridge.shift_budget hr).symm
  · omega

/-- Original invariant-vector-field and AL volume spectral block
operators preserve every edge spin, including degenerate blocks. -/
theorem block_banded {E : Type*} [Fintype E] (sp : κ → E → Nat)
    (a : κ → κ → ℂ) (h : ∀ i j, a i j ≠ 0 → ∀ e, sp i e = sp j e) :
    Banded (maxSpin sp) 0 a := by
  apply edgewise_banded
  intro i j hij e
  rw [h i j hij e]
  omega

theorem finite_column (cap : κ → Nat) (hf : ∀ n, {i | cap i ≤ n}.Finite)
    (a : κ → κ → ℂ) (r : Nat) (h : Banded cap r a) (j : κ) :
    (Function.support (fun i => a i j)).Finite :=
  (hf (cap j+r)).subset (fun i hi => (h i j hi).1)

theorem finite_row (cap : κ → Nat) (hf : ∀ n, {i | cap i ≤ n}.Finite)
    (a : κ → κ → ℂ) (r : Nat) (h : Banded cap r a) (i : κ) :
    (Function.support (fun j => a i j)).Finite :=
  (hf (cap i+r)).subset (fun j hj => (h i j hj).2)

/-- Conjugate transpose uses the true full row of the native matrix,
not the adjoint of its square spin compression. -/
def nativeColumn (cap : κ → Nat) (hf : ∀ n, {i | cap i ≤ n}.Finite)
    (a : κ → κ → ℂ) (r : Nat) (h : Banded cap r a) (j : κ) : κ →₀ ℂ :=
  Finsupp.ofSupportFinite (fun i => a i j) (finite_column cap hf a r h j)

def nativeAdjColumn (cap : κ → Nat) (hf : ∀ n, {i | cap i ≤ n}.Finite)
    (a : κ → κ → ℂ) (r : Nat) (h : Banded cap r a) (j : κ) : κ →₀ ℂ :=
  Finsupp.ofSupportFinite (fun i => star (a j i))
    ((finite_row cap hf a r h j).subset (by intro i hi; change star (a j i) ≠ 0 at hi; simpa using hi))

/-- A true finite-core word has its forward and formal adjoint map on
the actual spin basis. The equality is an honest Hilbert pairing. -/
structure Word (b : HilbertBasis κ ℂ H) where
  forward : spinCore b →ₗ[ℂ] spinCore b
  backward : spinCore b →ₗ[ℂ] spinCore b
  pairing : ∀ x y, inner ℂ (forward x : H) y.val = inner ℂ x.val (backward y : H)

/-- From the native matrix kernel and known spin support, build the
literal forward and reverse words. The entrywise adjoint identity is
proved automatically by orthonormality and conjugate transpose. -/
def nativeWord (b : HilbertBasis κ ℂ H) (cap : κ → Nat)
    (hf : ∀ n, {i | cap i ≤ n}.Finite) (a : κ → κ → ℂ) (r : Nat)
    (h : Banded cap r a) : Word b where
  forward := (spinBasis b).constr ℂ (fun i => column b (nativeColumn cap hf a r h i))
  backward := (spinBasis b).constr ℂ (fun i => column b (nativeAdjColumn cap hf a r h i))
  pairing := by
    have hp := spinWord_formalAdjoint b
      (fun i => column b (nativeColumn cap hf a r h i))
      (fun i => column b (nativeAdjColumn cap hf a r h i)) (by
        intro i j
        rw [← inner_conj_symm, column_inner, column_inner]
        rfl)
    exact hp

/-- On every actual column, the operator just built has exactly the
supplied native matrix element, including normalization. -/
theorem native_entry (b : HilbertBasis κ ℂ H) (cap : κ → Nat)
    (hf : ∀ n, {i | cap i ≤ n}.Finite) (a : κ → κ → ℂ) (r : Nat)
    (h : Banded cap r a) (i j : κ) :
    inner ℂ (b i) ((nativeWord b cap hf a r h).forward (spinBasis b j) : H) = a i j := by
  change inner ℂ (b i) (((spinBasis b).constr ℂ
    (fun j => column b (nativeColumn cap hf a r h j))) (spinBasis b j) : H) = _
  rw [Module.Basis.constr_basis, column_inner]
  rfl

variable {b : HilbertBasis κ ℂ H}

/-- Hilbert adjoints reverse composition on the common finite span. -/
def comp (A B : Word b) : Word b where
  forward := A.forward.comp B.forward
  backward := B.backward.comp A.backward
  pairing := by intro x y; exact (A.pairing (B.forward x) y).trans (B.pairing x (A.backward y))

def adj (A : Word b) : Word b where
  forward := A.backward
  backward := A.forward
  pairing := by intro x y; rw [← inner_conj_symm, ← A.pairing y x, inner_conj_symm]

def add (A B : Word b) : Word b where
  forward := A.forward+B.forward
  backward := A.backward+B.backward
  pairing := by
    intro x y
    simp only [LinearMap.add_apply, Submodule.coe_add, inner_add_left, inner_add_right, A.pairing, B.pairing]

def scale (c : ℂ) (A : Word b) : Word b where
  forward := c • A.forward
  backward := star c • A.backward
  pairing := by
    intro x y
    simp only [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_left, inner_smul_right, A.pairing]
    rfl

def sub (A B : Word b) : Word b := add A (scale (-1) B)
def comm (A B : Word b) : Word b := sub (comp A B) (comp B A)

def unit (b : HilbertBasis κ ℂ H) : Word b :=
  ⟨LinearMap.id, LinearMap.id, by intro x y; rfl⟩
def zero (b : HilbertBasis κ ℂ H) : Word b := scale 0 (unit b)

def sumW {I : Type*} [Fintype I] (f : I → Word b) : Word b where
  forward := ∑ i, (f i).forward
  backward := ∑ i, (f i).backward
  pairing := by
    classical
    intro x y
    simp only [LinearMap.sum_apply, Submodule.coe_sum, sum_inner, inner_sum, Word.pairing]

/-- Finite support of every column and every row of any composite word:
columns are actual basis repr of forward, rows of reverse, not infinite
matrix products inferred by formal notation. -/
theorem repr_inner (x : spinCore b) (i : κ) :
    inner ℂ (b i) x.val = (spinBasis b).repr x i := by
  have he : column b ((spinBasis b).repr x) = x := LinearEquiv.symm_apply_apply _ _
  rw [← he, column_inner]
  simp

theorem word_col_row (A : Word b) (i j : κ) :
    inner ℂ (b i) (A.forward (spinBasis b j) : H) =
      (spinBasis b).repr (A.forward (spinBasis b j)) i ∧
    star (inner ℂ (b i) (A.forward (spinBasis b j) : H)) =
      (spinBasis b).repr (A.backward (spinBasis b i)) j := by
  refine ⟨repr_inner _ _, ?_⟩
  rw [← inner_conj_symm]
  rw [← spinBasis_coe b i, A.pairing]
  rw [spinBasis_coe]
  rw [starRingEnd_apply, star_star]
  exact repr_inner (b := b) (A.backward (spinBasis b i)) j

theorem all_word_columns_finite (A : Word b) (j : κ) :
    (Function.support (fun i => inner ℂ (b i) (A.forward (spinBasis b j) : H))).Finite := by
  have h : (fun i => inner ℂ (b i) (A.forward (spinBasis b j) : H)) =
      ((spinBasis b).repr (A.forward (spinBasis b j)) : κ → ℂ) := funext (fun i => (word_col_row A i j).1)
  rw [h]
  rw [Finsupp.fun_support_eq]
  exact Finset.finite_toSet _

theorem all_word_rows_finite (A : Word b) (i : κ) :
    (Function.support (fun j => inner ℂ (b i) (A.forward (spinBasis b j) : H))).Finite := by
  have hf : (Function.support (((spinBasis b).repr (A.backward (spinBasis b i))) : κ → ℂ)).Finite := by
    rw [Finsupp.fun_support_eq]
    exact Finset.finite_toSet _
  apply hf.subset
  intro j hj
  change (spinBasis b).repr (A.backward (spinBasis b i)) j ≠ 0
  rw [← (word_col_row A i j).2]
  intro hz
  apply hj
  simpa only [star_star, star_zero] using congrArg star hz

/-- All original gauge-index matrix multiplications use honest operator
composition on the finite-spin domain. -/
abbrev WordMat (b : HilbertBasis κ ℂ H) := Fin 2 → Fin 2 → Word b

def matMul (A B : WordMat b) : WordMat b := fun i j => sumW (fun k : Fin 2 => comp (A i k) (B k j))
/-- Actual elementary plaquette matrix product in its oriented cyclic
order (inverse orientation matrices are supplied at the two reverse
edges). -/
def plaquette4 (A B C D : WordMat b) : WordMat b := matMul (matMul (matMul A B) C) D

def matSub (A B : WordMat b) : WordMat b := fun i j => sub (A i j) (B i j)
def diagW (A : Word b) : WordMat b := fun i j => if i=j then A else zero b
def traceW (A : WordMat b) : Word b := sumW (fun i : Fin 2 => A i i)

/-- Genuine coframe h[h^{-1},V] from HLL (32),(33). -/
def coframe (h hi : WordMat b) (V : Word b) : WordMat b :=
  matMul h (matSub (matMul hi (diagW V)) (matMul (diagW V) hi))

/-- tau^a=-i sigma^a from HLL Eq. (24), with a indexed from zero. -/
def tau (a : Fin 3) (i j : Fin 2) : ℂ :=
  if a=0 then if i=j then 0 else -Complex.I
  else if a=1 then if i=j then 0 else if i=0 then -1 else 1
  else if i=j then if i=0 then -Complex.I else Complex.I else 0

def tauMat (b : HilbertBasis κ ℂ H) (a : Fin 3) : WordMat b :=
  fun i j => scale (tau a i j) (unit b)

abbrev Dir := Fin 3 × Bool

def signedWeight (d e f : Dir) : ℂ :=
  (if d.2 then 1 else -1) * (if e.2 then 1 else -1) * (if f.2 then 1 else -1) *
  (LQG.Canonical.CubicDustQuantumGeometryScale.eps d.1 e.1 f.1 : ℂ)

/-- The actual finite Eq. (33) vector word at one vertex. The inputs
are the oriented native h(e), h(e)^-1 and h(α) plaquette words (the
latter is the four-edge matrix product), the actual V_v and constants.
No truncation is inserted between its constituent contractions. -/
def hllVector (a : Fin 3) (beta kappa lp2 : ℂ)
    (h hi : Dir → WordMat b) (plaquette : Dir → Dir → WordMat b) (V : Word b) : Word b :=
  scale ((-4)/(Complex.I*beta^2*kappa*lp2))
    (sumW (fun ds : Dir × Dir × Dir =>
      scale (signedWeight ds.1 ds.2.1 ds.2.2)
        (traceW (matMul (matMul (tauMat b a) (plaquette ds.1 ds.2.1))
          (coframe (h ds.2.2) (hi ds.2.2) V)))))

/-- The original Euclidean scalar word Eq. (32), sharing the same
clover and coframe without the vector's tau insertion. -/
def hllEuclidean (beta kappa lp2 : ℂ) (h hi : Dir → WordMat b)
    (plaquette : Dir → Dir → WordMat b) (V : Word b) : Word b :=
  scale ((-2)/(Complex.I*beta*kappa*lp2))
    (sumW (fun ds : Dir × Dir × Dir =>
      scale (signedWeight ds.1 ds.2.1 ds.2.2)
        (traceW (matMul (plaquette ds.1 ds.2.1)
          (coframe (h ds.2.2) (hi ds.2.2) V)))))

/-- Same HLL Eq. (34) Lorentz scalar, with the actual nested K word
computed from the global commutator of Euclidean scalar and volume. -/
def hllK {Vtx : Type*} [Fintype Vtx] (hbar beta : ℂ) (C0 V : Vtx → Word b) : Word b :=
  scale (Complex.I/(hbar*beta^2)) (comm (sumW C0) (sumW V))

def hllLorentz (beta kappa lp2 : ℂ) (h hi : Dir → WordMat b) (K V : Word b) : Word b :=
  scale (16/(kappa*(Complex.I*beta*lp2)^3))
    (sumW (fun ds : Dir × Dir × Dir => scale (signedWeight ds.1 ds.2.1 ds.2.2)
      (traceW (matMul (matMul (coframe (h ds.1) (hi ds.1) K)
        (coframe (h ds.2.1) (hi ds.2.1) K)) (coframe (h ds.2.2) (hi ds.2.2) V)))))

def hllScalar (beta kappa Λ : ℂ) (C0 CL V : Word b) : Word b :=
  add (add C0 (scale (1+beta^2) CL)) (scale (2*Λ/kappa) V)

/-- HLL Eq. (31) native signed primitive, alpha=0 or 1 for the
published Gaussian/Brown choices. This is the actual C†C-minus-vector
square, not the square of a compressed signed scalar. -/
def hllMMinus (alpha : ℂ) (C : Word b) (D : Fin 3 → Word b) : Word b :=
  sub (comp (adj C) C) (scale (alpha/4) (sumW (fun a => comp (adj (D a)) (D a))))

/-- Assemble the literal published M_- from the finite primitive holonomy
matrices, inverse-orientation matrices, four-edge plaquettes and V_v.
The global K commutator uses exactly the same finite vertex family. -/
def hllCompletePrimitive {Vtx : Type*} [Fintype Vtx]
    (beta kappa lp2 hbar Λ alpha : ℂ) (h hi : Vtx → Dir → WordMat b)
    (plaquette : Vtx → Dir → Dir → WordMat b) (V : Vtx → Word b) (v : Vtx) : Word b :=
  let C0 := fun w => hllEuclidean beta kappa lp2 (h w) (hi w) (plaquette w) (V w)
  let K := hllK hbar beta C0 V
  let CL := hllLorentz beta kappa lp2 (h v) (hi v) K (V v)
  let C := hllScalar beta kappa Λ (C0 v) CL (V v)
  let D := fun a => hllVector a beta kappa lp2 (h v) (hi v) (plaquette v) (V v)
  hllMMinus alpha C D

/-- The elementary magnetic holonomy entries act before Gauss
averaging. An actual Gauss finite-core inclusion and its projection
are an adjoint pair. The compression of any assembled word has the
exact reverse-word pairing on the Gauss finite span. For the original
invariant complete M_- this compression agrees with restriction; that
model fact is not inferred from primitive gauge-covariant entries. -/
def gaussWord {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {γ : Type*} (bg : HilbertBasis γ ℂ G)
    (J : spinCore bg →ₗ[ℂ] spinCore b) (P : spinCore b →ₗ[ℂ] spinCore bg)
    (hp : ∀ x y, inner ℂ (J x : H) y.val = inner ℂ x.val (P y : G))
    (W : Word b) : Word bg where
  forward := P.comp (W.forward.comp J)
  backward := P.comp (W.backward.comp J)
  pairing := by
    intro x y
    change inner ℂ (P (W.forward (J x)) : G) y.val =
      inner ℂ x.val (P (W.backward (J y)) : G)
    rw [← inner_conj_symm, ← hp, inner_conj_symm, W.pairing, hp]

/-- On the actual included Gauss subspace a gauge-invariant assembled
word agrees with its true restriction, not merely an arbitrary
compressed operator. The hypothesis is exactly the remaining physical
invariance of the image, and P J = 1 for the actual projection. -/
theorem gauss_restriction {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] {γ : Type*} (bg : HilbertBasis γ ℂ G)
    (J : spinCore bg →ₗ[ℂ] spinCore b) (P : spinCore b →ₗ[ℂ] spinCore bg)
    (hp : ∀ x y, inner ℂ (J x : H) y.val = inner ℂ x.val (P y : G))
    (hPJ : ∀ x, P (J x) = x) (W : Word b) (x : spinCore bg)
    (hInv : ∃ y : spinCore bg, W.forward (J x) = J y) :
    J ((gaussWord bg J P hp W).forward x) = W.forward (J x) := by
  change J (P (W.forward (J x))) = W.forward (J x)
  obtain ⟨y,hy⟩ := hInv
  rw [hy, hPJ]

/-- The column representation is exactly the native finite word,
by uniqueness of linear extension on the algebraic spin basis. -/
theorem word_reconstruction (W : Word b) (x : spinCore b) :
    spinWord b (fun i => W.forward (spinBasis b i)) x = (W.forward x : H) ∧
    spinWord b (fun i => W.backward (spinBasis b i)) x = (W.backward x : H) := by
  have hF : (spinBasis b).constr ℂ (fun i => W.forward (spinBasis b i)) = W.forward :=
    (spinBasis b).constr_eq ℂ (fun _ => rfl)
  have hB : (spinBasis b).constr ℂ (fun i => W.backward (spinBasis b i)) = W.backward :=
    (spinBasis b).constr_eq ℂ (fun _ => rfl)
  constructor
  · change ((spinBasis b).constr ℂ (fun i => W.forward (spinBasis b i)) x : H) = _
    rw [hF]
  · change ((spinBasis b).constr ℂ (fun i => W.backward (spinBasis b i)) x : H) = _
    rw [hB]

/-- Directly construct the repaired native core for the HLL primitives
assembled by the word calculus. Its columns are the actual operator
outputs, its formal-adjoint column action is the actual reversed word. -/
theorem word_core {Vtx : Type*} [Fintype Vtx] (W : Vtx → Word b) :
    NativeWordCore (spinCore b)
      (fun v => spinWord b (fun i => (W v).forward (spinBasis b i)))
      (fun v => spinWord b (fun i => (W v).backward (spinBasis b i))) := by
  apply nativeCoreFromColumns
  intro v i j
  have he := (W v).pairing (spinBasis b i) (spinBasis b j)
  simpa only [spinBasis_coe] using he

/-- Real source-core instantiation for HLL equations (31)–(34) after
actual Gauss inclusion/projection; every assembled column is finite and
its formal adjoint is the actual reversed word. -/
theorem hll_gauss_native_core {Vtx : Type*} [Fintype Vtx]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {γ : Type*} (bg : HilbertBasis γ ℂ G)
    (J : spinCore bg →ₗ[ℂ] spinCore b) (P : spinCore b →ₗ[ℂ] spinCore bg)
    (hp : ∀ x y, inner ℂ (J x : H) y.val = inner ℂ x.val (P y : G))
    (beta kappa lp2 hbar Λ alpha : ℂ) (h hi : Vtx → Dir → WordMat b)
    (plaquette : Vtx → Dir → Dir → WordMat b) (V : Vtx → Word b) :
    let W := fun v => gaussWord bg J P hp
      (hllCompletePrimitive beta kappa lp2 hbar Λ alpha h hi plaquette V v)
    NativeWordCore (spinCore bg)
      (fun v => spinWord bg (fun i => (W v).forward (spinBasis bg i)))
      (fun v => spinWord bg (fun i => (W v).backward (spinBasis bg i))) :=
  word_core _

/-- Direct end-to-end bridge from the literal HLL assembled word on
its projected finite-Gauss core to the actual positive Hamiltonian
and Stone group. The physically required gauge invariant image is
recorded separately by `gauss_restriction`; no claim that elementary
magnetic holonomy entries preserve the Gauss sector is made. -/
theorem hll_gauss_positive_propagation {Vtx : Type*} [Fintype Vtx]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {γ : Type*} (bg : HilbertBasis γ ℂ G) (roots : SpectralOcticRoot G) (stone : StoneTheorem G)
    (J : spinCore bg →ₗ[ℂ] spinCore b) (P : spinCore b →ₗ[ℂ] spinCore bg)
    (hp : ∀ x y, inner ℂ (J x : H) y.val = inner ℂ x.val (P y : G))
    (beta kappa lp2 hbar Λ alpha : ℂ) (h hi : Vtx → Dir → WordMat b)
    (plaquette : Vtx → Dir → Dir → WordMat b) (V : Vtx → Word b) :
    let W := fun v => gaussWord bg J P hp
      (hllCompletePrimitive beta kappa lp2 hbar Λ alpha h hi plaquette V v)
    ∃ R : Vtx → G →ₗ.[ℂ] G,
      (∀ v, IsSelfAdjoint (R v) ∧ Positive (R v) ∧ ∀ x y : G,
        powerGraph (R v) 8 x y ↔ (x,y) ∈
          (LQG.Canonical.ReducedDustGramOperator.gram
            (spinWord bg (fun i => (W v).forward (spinBasis bg i))).closure).graph) ∧
      IsSelfAdjoint (LQG.Canonical.ReducedDustGramOperator.gram
        (LQG.Canonical.ReducedDustHilbertOperators.stack R)) ∧
      Positive (LQG.Canonical.ReducedDustGramOperator.gram
        (LQG.Canonical.ReducedDustHilbertOperators.stack R)) ∧
      Nonempty (PhysicalStoneGroup (LQG.Canonical.ReducedDustGramOperator.gram
        (LQG.Canonical.ReducedDustHilbertOperators.stack R))) :=
  original_positive_propagation roots stone (spinCore bg) _ _
    (hll_gauss_native_core bg J P hp beta kappa lp2 hbar Λ alpha h hi plaquette V)

/-- On the stated finite graph/operator representation, the exact
assembled HLL primitive supplies the native core and hence the actual
positive self-adjoint Hamiltonian and physical unitary group. -/
theorem hll_word_positive {Vtx : Type*} [Fintype Vtx]
    (roots : SpectralOcticRoot H) (stone : StoneTheorem H)
    (alpha : ℂ) (C : Vtx → Word b) (D : Vtx → Fin 3 → Word b) :
    ∃ R : Vtx → H →ₗ.[ℂ] H,
      (∀ v, IsSelfAdjoint (R v) ∧ Positive (R v) ∧
        ∀ x y : H, powerGraph (R v) 8 x y ↔ (x,y) ∈
          (LQG.Canonical.ReducedDustGramOperator.gram
            (spinWord b (fun i => (hllMMinus alpha (C v) (D v)).forward (spinBasis b i))).closure).graph) ∧
      IsSelfAdjoint (LQG.Canonical.ReducedDustGramOperator.gram
        (LQG.Canonical.ReducedDustHilbertOperators.stack R)) ∧
      Positive (LQG.Canonical.ReducedDustGramOperator.gram
        (LQG.Canonical.ReducedDustHilbertOperators.stack R)) ∧
      Nonempty (PhysicalStoneGroup (LQG.Canonical.ReducedDustGramOperator.gram
        (LQG.Canonical.ReducedDustHilbertOperators.stack R))) :=
  original_positive_propagation roots stone (spinCore b) _ _
    (word_core (fun v => hllMMinus alpha (C v) (D v)))

#print axioms column_inner
#print axioms edgewise_banded
#print axioms fundamental_banded
#print axioms block_banded
#print axioms finite_column
#print axioms finite_row
#print axioms native_entry
#print axioms comp
#print axioms word_col_row
#print axioms all_word_columns_finite
#print axioms all_word_rows_finite
#print axioms hllVector
#print axioms hllLorentz
#print axioms hllMMinus
#print axioms hllCompletePrimitive
#print axioms gaussWord
#print axioms gauss_restriction
#print axioms word_reconstruction
#print axioms hll_gauss_native_core
#print axioms hll_gauss_positive_propagation
#print axioms word_core
#print axioms hll_word_positive
end
end LQG.Canonical.HLLNativeFiniteWords
