import LQG.Canonical.HLLVectorWordGrowth
import LQG.Canonical.HLLClosedGraphCutLimit
import LQG.Canonical.HLLFiniteCapAnalyticVectors

/-! Actual finite-family block operator A(u,w)=(sum W†w,Wu):
factorial analytic-vector estimate in the sum norm on its algebraic
core, which dominates the genuine finite Hilbert direct-sum norm.
Use the universal analytic-vector theorem plus its square consequence
as in the prior proof, without assuming analytic vectors of W†W. -/
namespace LQG.Canonical.HLLVectorColumnNelson
open HLLActualSpinCutProjection HLLVectorWordGrowth HLLNativeFiniteWords ReducedDustSpinCore HLLClosedGraphCutLimit
open scoped InnerProductSpace LinearPMap
noncomputable section
variable {H I ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι]
variable {b : HilbertBasis I ℂ H} (cap : I→ℕ)

abbrev DblCore (b : HilbertBasis I ℂ H) (ι : Type*) := spinCore b × (ι→spinCore b)

def normD (z : DblCore b ι) : ℝ := ‖z.1.val‖+∑ i,‖(z.2 i).val‖

def inCut (J : ℕ) (z : DblCore b ι) : Prop :=
  z.1.val∈cut b cap J ∧ ∀ i,(z.2 i).val∈cut b cap J

def step (W : ι→Word b) (z : DblCore b ι) : DblCore b ι :=
  (∑ i,(W i).backward (z.2 i),fun i=>(W i).forward z.1)

def pow (W : ι→Word b) (z : DblCore b ι) : ℕ→DblCore b ι
  | 0=>z
  | k+1=>step W (pow W z k)

theorem normD_nonneg (z : DblCore b ι) : 0≤normD z := by unfold normD;positivity

theorem cut_exhaustive (z : DblCore b ι) : ∃ J,inCut cap J z := by
  obtain ⟨J,hJ⟩ := core_cut_exhaustion b cap z.1.val z.1.property
  choose K hK using fun i : ι=>core_cut_exhaustion b cap (z.2 i).val (z.2 i).property
  let L := max J (Finset.univ.sup K)
  exact ⟨L,cut_mono b cap (le_max_left _ _) hJ,
    fun i=>cut_mono b cap ((Finset.le_sup (f:=K) (Finset.mem_univ i)).trans (le_max_right _ _)) (hK i)⟩

theorem uniform_growth (W : ι→Word b) (h : ∀ i,Growth cap 1 (W i)) :
    ∃ r : ℕ,∃ C : ℝ, 0≤C ∧
      ∀ i J (x : spinCore b),x.val∈cut b cap J →
      ((W i).forward x).val∈cut b cap (J+r) ∧ ((W i).backward x).val∈cut b cap (J+r) ∧
      ‖((W i).forward x:H)‖≤C*(1+(J:ℝ))*‖x.val‖ ∧
      ‖((W i).backward x:H)‖≤C*(1+(J:ℝ))*‖x.val‖ := by
  classical
  choose r C hC hW using h
  let R := Finset.univ.sup r
  let K := ∑ i,C i
  refine ⟨R,K,Finset.sum_nonneg (fun i _=>hC i),?_⟩
  intro i J x hx
  obtain ⟨ha,hb,hf,hg⟩ := hW i J x hx
  have hr : r i≤R := Finset.le_sup (f:=r) (Finset.mem_univ i)
  have hc : C i≤K := Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i)
  refine ⟨cut_mono b cap (Nat.add_le_add_left hr _) ha,cut_mono b cap (Nat.add_le_add_left hr _) hb,?_,?_⟩
  · simp only [pow_one] at hf
    exact hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (norm_nonneg _))
  · simp only [pow_one] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (norm_nonneg _))

theorem step_cut (W : ι→Word b) (r : ℕ)
    (h : ∀ i J (x : spinCore b),x.val∈cut b cap J →
      ((W i).forward x).val∈cut b cap (J+r) ∧ ((W i).backward x).val∈cut b cap (J+r))
    (J : ℕ) (z : DblCore b ι) (hz : inCut cap J z) :
    inCut cap (J+r) (step W z) := by
  constructor
  · change ((∑ i,(W i).backward (z.2 i):spinCore b):H) ∈cut b cap (J+r)
    rw [Submodule.coe_sum]
    exact Submodule.sum_mem _ (fun i _=>(h i J (z.2 i) (hz.2 i)).2)
  · intro i
    exact (h i J z.1 hz.1).1

theorem step_norm (W : ι→Word b) (C : ℝ) (hC : 0≤C)
    (h : ∀ i J (x : spinCore b),x.val∈cut b cap J →
      ‖((W i).forward x:H)‖≤C*(1+(J:ℝ))*‖x.val‖ ∧
      ‖((W i).backward x:H)‖≤C*(1+(J:ℝ))*‖x.val‖)
    (J : ℕ) (z : DblCore b ι) (hz : inCut cap J z) :
    normD (step W z)≤C*(1+Fintype.card ι)*(1+(J:ℝ))*normD z := by
  unfold normD step
  rw [Submodule.coe_sum]
  have hn₁ : ‖∑ i, ((W i).backward (z.2 i) : H)‖≤C*(1+(J:ℝ))*(∑ i,‖(z.2 i).val‖) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>(h i J (z.2 i) (hz.2 i)).2)
  have hn₂ : (∑ i,‖((W i).forward z.1 : H)‖)≤(Fintype.card ι:ℝ)*(C*(1+(J:ℝ))*‖z.1.val‖) := by
    calc
      _≤∑ _i : ι,C*(1+(J:ℝ))*‖z.1.val‖ :=
        Finset.sum_le_sum (fun i _=>(h i J z.1 hz.1).1)
      _=_ := by simp
  refine (add_le_add hn₁ hn₂).trans ?_
  have h₁ : 0≤C*(1+(J:ℝ))*(Fintype.card ι:ℝ)*(∑ i, ‖(z.2 i).val‖) := by positivity
  have h₂ : 0≤C*(1+(J:ℝ))*‖z.1.val‖ := by positivity
  nlinarith

theorem pow_cut (W : ι→Word b) (r : ℕ)
    (h : ∀ i J (x : spinCore b),x.val∈cut b cap J →
      ((W i).forward x).val∈cut b cap (J+r) ∧ ((W i).backward x).val∈cut b cap (J+r))
    (J : ℕ) (z : DblCore b ι) (hz : inCut cap J z) (n : ℕ) :
    inCut cap (J+r*n) (pow W z n) := by
  induction n with
  | zero => simpa [pow] using hz
  | succ n ih =>
    simpa only [pow,Nat.mul_succ,Nat.add_assoc] using step_cut cap W r h (J+r*n) (pow W z n) ih

theorem pow_normFactorial (W : ι→Word b) (r : ℕ) (C : ℝ) (hC : 0≤C)
    (hc : ∀ i J (x : spinCore b),x.val∈cut b cap J →
      ((W i).forward x).val∈cut b cap (J+r) ∧ ((W i).backward x).val∈cut b cap (J+r))
    (hn : ∀ i J (x : spinCore b),x.val∈cut b cap J →
      ‖((W i).forward x:H)‖≤C*(1+(J:ℝ))*‖x.val‖ ∧
      ‖((W i).backward x:H)‖≤C*(1+(J:ℝ))*‖x.val‖)
    (J : ℕ) (z : DblCore b ι) (hz : inCut cap J z) (n : ℕ) :
    normD (pow W z n)≤(C*(1+Fintype.card ι)*(1+J+r))^n*(n.factorial:ℝ)*normD z := by
  let L : ℝ := C*(1+Fintype.card ι)
  have hL : 0≤L := by dsimp [L]; positivity
  change _≤(L*(1+J+r))^n*(n.factorial:ℝ)*normD z
  induction n with
  | zero => simp [pow]
  | succ n ih =>
    have hh := step_norm cap W C hC hn (J+r*n) (pow W z n) (pow_cut cap W r hc J z hz n)
    have he : (1:ℝ)+(J+r*n:ℕ)≤(1+J+r)*(n+1) := by push_cast; nlinarith [show 0≤(1+(J:ℝ))*(n:ℝ) by positivity]
    calc
      normD (pow W z (n+1))≤L*(1+(J+r*n:ℕ))*normD (pow W z n) := hh
      _≤L*(1+(J+r*n:ℕ))*((L*(1+J+r))^n*(n.factorial:ℝ)*normD z) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _≤L*((1+J+r)*(n+1)) *((L*(1+J+r))^n*(n.factorial:ℝ)*normD z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hL)
          (by positivity [normD_nonneg z])
      _=_ := by rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ];ring

theorem family_analytic (W : ι→Word b) (h : ∀ i,Growth cap 1 (W i)) :
    ∀ z : DblCore b ι,∃ M≥0,∀ n,normD (pow W z n)≤M^n*(n.factorial:ℝ)*normD z := by
  obtain ⟨r,C,hC,hW⟩ := uniform_growth cap W h
  intro z
  obtain ⟨J,hJ⟩ := cut_exhaustive cap z
  exact ⟨C*(1+Fintype.card ι)*(1+J+r),by positivity,fun n=>
    pow_normFactorial cap W r C hC (fun i J x hx=>⟨(hW i J x hx).1,(hW i J x hx).2.1⟩)
      (fun i J x hx=>(hW i J x hx).2.2) J z hJ n⟩

/-- Standard general operator-theoretic Nelson square consequence:
for the symmetric doubled graph, analytic vectors imply a selfadjoint
closure of the square (bounded analytic matrix coefficients rule out
the -1 deficiency). The sum norm controls the genuine finite direct
sum Hilbert norm. Inputs are general actual adjoint-paired words, not
any HLL conclusion. -/
def NelsonColumnSquare (b : HilbertBasis I ℂ H) (ι : Type*) [Fintype ι] : Prop :=
  ∀ W : ι→Word b,
    (∀ z : DblCore b ι,∃ M≥0,∀ n,normD (pow W z n)≤M^n*(n.factorial:ℝ)*normD z) →
    IsSelfAdjoint (T0 b (sumW (fun i=>comp (adj (W i)) (W i)))).closure

theorem column_square_esa (nelson : NelsonColumnSquare b ι) (W : ι→Word b)
    (h : ∀ i,Growth cap 1 (W i)) :
    IsSelfAdjoint (T0 b (sumW (fun i=>comp (adj (W i)) (W i)))).closure :=
  nelson W (family_analytic cap W h)

#print axioms family_analytic
#print axioms column_square_esa
end
end LQG.Canonical.HLLVectorColumnNelson
