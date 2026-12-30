import LQG.SpinFoam.RepairNativeGroupTagIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Quantitative full physical native-box moment and cutoff. The
absolute original group/tag integrals are those proved summable in
RepairNativeGroupTagIntegral; no chosen radial history or shell. -/
namespace LQG.SpinFoam.RepairNativeBoxCutoff
open Finset MeasureTheory
open RepairNativeBoxSeries
noncomputable section

variable {I : Type*} [Fintype I]

def zetaDim (q : ℝ) : ℝ := ∑' n : ℕ,dim n^q
lemma zeta_one_le {q : ℝ} (hq : q < -1) : 1≤zetaDim q := by
  unfold zetaDim
  have h := (dim_summable hq).le_tsum 0 (fun n _=>Real.rpow_nonneg (dim_pos n).le q)
  simpa [dim] using h

lemma product_tsum {q : ℝ} (hq : q < -1) :
    (∑' k : Hist I, ∏ f : I,dim (k f)^q)=zetaDim q ^ Fintype.card I := by
  classical
  let R (k : Hist I) : ℝ := ∏ f : I,dim (k f)^q
  let r (n : ℕ) : ℝ := dim n^q
  have hR : Integrable R Measure.count := by
    rw [integrable_count_iff]
    simpa only [R, Real.norm_of_nonneg (prod_nonneg (fun f _=>Real.rpow_nonneg (dim_pos _).le _))]
      using (product_summable (I:=I) hq)
  have hr : Integrable r Measure.count := by
    rw [integrable_count_iff]
    simpa only [r,Real.norm_of_nonneg (Real.rpow_nonneg (dim_pos _).le _)] using dim_summable hq
  have heq : Measure.pi (fun _ : I=>(Measure.count:Measure ℕ))=Measure.count :=
    Measure.ext_of_singleton (fun _ => by simp)
  have h := integral_fintype_prod_eq_prod (fun (_ : I) n=>r n)
    (μ:=fun _=>(Measure.count:Measure ℕ))
  rw [heq] at h
  change (∫ k,R k ∂Measure.count) = ∏ _ : I,∫ n,r n ∂Measure.count at h
  rw [integral_countable hR] at h
  simp_rw [integral_countable hr] at h
  simpa [R,r,zetaDim] using h

variable {V B : Type*} [Fintype V] [Fintype B]
open RepairNativeFaceAllocation

lemma internal_face_count (inc : V→Face→I⊕B) (kind : I⊕B→Bool)
    (hdeg : ∀ f : I,degree inc (Sum.inl f)=if kind (.inl f) then 6 else 4) :
    Fintype.card I ≤ 10*Fintype.card V := by
  classical
  have hx (f : I) : ∃ q : V×Face,inc q.1 q.2=Sum.inl f := by
    have hp : 0<degree inc (Sum.inl f) := by
      rw [hdeg]
      split_ifs <;> decide
    unfold degree at hp
    obtain ⟨q,hq⟩ := card_pos.mp hp
    exact ⟨q,(mem_filter.mp hq).2⟩
  choose q hq using hx
  have inj : Function.Injective q := by
    intro a b h
    exact Sum.inl.inj ((hq a).symm.trans (h ▸ hq b))
  simpa [Fintype.card_prod,face_card,mul_comm] using Fintype.card_le_of_injective q inj

/-- Exponential four-volume majorant from the actual degree margin and
one independent zeta factor per true internal face. -/
theorem physical_moment_bound
    (inc : V→Face→I⊕B) (kind : I⊕B→Bool) (b : B→ℕ)
    (hkind : ∀ v f,six f=kind (inc v f))
    (hdeg : ∀ f : I,degree inc (Sum.inl f)=if kind (.inl f) then 6 else 4)
    (C : ℝ) (hc : 0≤C) (M : Hist I→ℝ) (hM : ∀ k,0≤M k)
    (hC : ∀ k,M k ≤ ∏ v : V,C*localBound (fun f=>totalDim k b (inc v f)))
    (p : ℝ) (hp0 : 0≤p) (hp : p<7/25) :
    let ε := (7/25-p)/12
    let δ := (7/25-p)/2
    (∑' k,productMoment p k * mass M k) ≤
      (C*(1+1/ε)^10*(zetaDim (-1-δ))^10)^(Fintype.card V) := by
  dsimp only
  let ε : ℝ := (7/25-p)/12
  let δ : ℝ := (7/25-p)/2
  let K : ℝ := C*(1+1/ε)^10
  have he : 0<ε := by dsimp [ε]; linarith
  have hK : 0≤K := by dsimp [K]; positivity
  have hq : -1-δ < -1 := by dsimp [δ]; linarith
  have hs := all_face_moment_summable inc kind b hkind hdeg C hc M hM hC p hp0 hp
  calc
    _ ≤ ∑' k : Hist I,K^(Fintype.card V)*∏ f : I,dim (k f)^(-1-δ) :=
      hs.tsum_le_tsum (product_mass_bound inc kind b hkind hdeg C hc M hM hC p hp0 hp)
        ((product_summable hq).mul_left _)
    _ = K^(Fintype.card V)*zetaDim (-1-δ)^(Fintype.card I) := by
      rw [tsum_mul_left,product_tsum hq]
    _ ≤ K^(Fintype.card V)*zetaDim (-1-δ)^(10*Fintype.card V) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (zeta_one_le hq) (internal_face_count inc kind hdeg)) (by positivity)
    _ = _ := by
      change K^(Fintype.card V)*zetaDim (-1-δ)^(10*Fintype.card V) =
        (K*zetaDim (-1-δ)^10)^(Fintype.card V)
      rw [pow_mul]
      exact (mul_pow K (zetaDim (-1-δ)^10) (Fintype.card V)).symm

def kept {E : Type*} [Zero E] (A : Hist I→E) (L : ℕ) (k : Hist I) : E := by
  classical
  exact if ∀ f, k f < L then A k else 0
def omitted {E : Type*} [Zero E] (A : Hist I→E) (L : ℕ) (k : Hist I) : E := by
  classical
  exact if ∀ f,k f < L then 0 else A k

/-- Every actual dimension <=L means exactly k<L. This is the finite
complete maximum-colour projection, all simultaneous labels retained. -/
def maxCut {E : Type*} [AddCommMonoid E] (A : Hist I→E) (L : ℕ) : E := by
  classical
  exact ∑ k : I→Fin L,A (fun f => (k f).val)

lemma kept_eq_maxCut (A : Hist I→ℂ) (L : ℕ) :
    (∑' k,kept A L k)=maxCut A L := by
  classical
  let e : (I→Fin L)→Hist I := fun k f=>(k f).val
  have inj : Function.Injective e := by
    intro x y h
    funext f
    exact Fin.ext (congrFun h f)
  let s := univ.image e
  have hm (k : Hist I) : k∈s ↔ ∀ f,k f<L := by
    constructor
    · intro h f
      obtain ⟨x,_,hx⟩ := mem_image.mp h
      rw [← hx]
      exact (x f).isLt
    · intro h
      exact mem_image.mpr ⟨fun f=>⟨k f,h f⟩,mem_univ _,rfl⟩
  unfold kept
  rw [tsum_eq_sum (s:=s) (fun k hk=>if_neg (fun h=>hk ((hm k).2 h)))]
  unfold maxCut s
  rw [sum_image (fun _ _ _ _ h=>inj h)]
  exact sum_congr rfl (fun k _=>if_pos (fun f=>(k f).isLt))

lemma moment_ge_cut {p : ℝ} (hp : 0≤p) (k : Hist I) {L : ℕ}
    (h : ¬∀ f,k f<L) : (L:ℝ)^p ≤ productMoment p k := by
  classical
  push_neg at h
  obtain ⟨f,hf⟩ := h
  have hL : (L:ℝ)≤dim (k f) := by
    unfold dim
    have hn : (L:ℝ)≤k f := by exact_mod_cast hf
    linarith
  apply (Real.rpow_le_rpow (Nat.cast_nonneg L) hL hp).trans
  unfold productMoment
  rw [← mul_prod_erase univ _ (mem_univ f)]
  apply le_mul_of_one_le_right (Real.rpow_nonneg (dim_pos _).le _)
  calc
    1 = ∏ _i ∈ (univ : Finset I).erase f,(1:ℝ) := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _=>zero_le_one) (fun i _=>Real.one_le_rpow (dim_one _) hp)

/-- The actual signed full coefficient cutoff tail from its positive
absolute group/tag moment. No lower or positivity of coefficients. -/
theorem true_max_cutoff_tail (A : Hist I→ℂ) (M : Hist I→ℝ)
    (hM : ∀ k,0≤M k) (hA : ∀ k,‖A k‖≤M k)
    (p : ℝ) (hp : 0≤p)
    (hs : Summable M)
    (hm : Summable (fun k=>productMoment p k*M k))
    {L : ℕ} (hL : 0<L) :
    ‖(∑' k,A k)-maxCut A L‖ ≤
      (L:ℝ)^(-p)*(∑' k,productMoment p k*M k) := by
  classical
  have hke : Summable (kept A L) :=
    (Summable.of_nonneg_of_le (fun k=>norm_nonneg _) (fun k=>by
      unfold kept; split_ifs
      · exact hA k
      · simpa only [norm_zero] using hM k) hs).of_norm
  have ho : Summable (fun k=>‖omitted A L k‖) :=
    Summable.of_nonneg_of_le (fun k=>norm_nonneg _) (fun k=>by
      unfold omitted; split_ifs
      · simpa only [norm_zero] using hM k
      · exact hA k) hs
  have hpart (k : Hist I) : A k=kept A L k+omitted A L k := by
    unfold kept omitted; split_ifs <;> simp
  have hsum : (∑' k,A k)=maxCut A L + ∑' k,omitted A L k := by
    rw [show (fun k=>A k)=(fun k=>kept A L k+omitted A L k) from funext hpart]
    rw [hke.tsum_add ho.of_norm,kept_eq_maxCut]
  rw [hsum,add_sub_cancel_left]
  have hpow : 0<(L:ℝ)^p := Real.rpow_pos_of_pos (by exact_mod_cast hL) _
  calc
    _ ≤ ∑' k,‖omitted A L k‖ := norm_tsum_le_tsum_norm ho
    _ ≤ ∑' k,(L:ℝ)^(-p)*(productMoment p k*M k) := by
      apply ho.tsum_le_tsum _ (hm.mul_left _)
      intro k
      unfold omitted
      split_ifs with h
      · rw [norm_zero]
        exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _)
          (mul_nonneg (prod_nonneg fun f _=>Real.rpow_nonneg (dim_pos _).le _) (hM k))
      · apply (hA k).trans
        rw [Real.rpow_neg (Nat.cast_nonneg L),← div_eq_inv_mul]
        apply (le_div_iff₀ hpow).2
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (moment_ge_cut hp k h) (hM k)
    _ = _ := tsum_mul_left

section ActualNative
open RepairNativeGroupTagIntegral RepairTagNetworkFrobenius
variable {n : ℕ} {Q : Option V→Type*} [∀ a,MeasurableSpace (Q a)]
variable (ν : ∀ a,Measure (Q a)) [∀ a,SigmaFinite (ν a)]
variable {TagAt : Hist I→Type*} [∀ k,Fintype (TagAt k)] [∀ k,Inhabited (TagAt k)]
variable (s t : Fin n→Option V) (D : (k : Hist I)→PhysicalTensor Q n (TagAt k))
variable (slots : ∀ k,hasSlots s t (D k))
variable (meas : ∀ k a x,AEStronglyMeasurable (fun g=>D k a g x) (ν a))
variable (localInt : ∀ k a,Integrable (siteFrob s t (D k) a) (ν a))
variable (noLoops : ∀ e,s e≠t e)
variable (inc : V→Face→I⊕B) (kind : I⊕B→Bool) (b : B→ℕ)
  (hkind : ∀ v f,six f=kind (inc v f))
  (hdeg : ∀ f : I,degree inc (Sum.inl f)=if kind (.inl f) then 6 else 4)
  (C : ℝ) (hc : 0≤C)
  (foss : ∀ (k : Hist I) (a : V),vertexL1 ν s t (D k) (some a)≤C*localBound (fun f=>totalDim k b (inc a f)))
  (boundaryUnit : ∀ k,vertexL1 ν s t (D k) none≤1)

def actualCoefficient (k : Hist I) : ℂ :=
  amplitude (fun k=>integratedAmplitude ν (D k)) k
def actualMass (k : Hist I) : ℝ :=
  mass (fun k=>integratedMass ν (D k)) k

include slots meas localInt noLoops foss boundaryUnit hc hkind hdeg in
/-- Quantitative bound for the true complete original group-and-tag
coefficient series, with all actual triangle dimensions <=L. -/
theorem original_native_max_cutoff (p : ℝ) (hp0 : 0≤p) (hp : p<7/25) {L : ℕ} (hL : 0<L) :
    let ε := (7/25-p)/12
    let δ := (7/25-p)/2
    ‖(∑' k, actualCoefficient ν D k) - maxCut (actualCoefficient ν D) L‖ ≤
      (L:ℝ)^(-p)*(C*(1+1/ε)^10*zetaDim (-1-δ)^10)^(Fintype.card V) := by
  dsimp only
  have hM (k : Hist I) : 0≤actualMass ν D k := by
    unfold actualMass mass physicalWeight
    exact mul_nonneg (prod_nonneg fun f _=>(dim_pos _).le) (integratedMass_nonneg ν (D k))
  have hA (k : Hist I) : ‖actualCoefficient ν D k‖ ≤ actualMass ν D k := by
    unfold actualCoefficient actualMass amplitude mass
    rw [norm_smul,Real.norm_of_nonneg (show 0≤physicalWeight k from prod_nonneg fun f _=>(dim_pos _).le)]
    exact mul_le_mul_of_nonneg_left
      (complete_norm_bound ν s t (D k) (slots k) (meas k) (localInt k))
      (prod_nonneg fun f _=>(dim_pos _).le)
  have hs : Summable (actualMass ν D) := by
    have h := original_full_native_group_moment ν s t D slots meas localInt noLoops
      inc kind b hkind hdeg C hc foss boundaryUnit 0 le_rfl (by norm_num)
    change Summable (fun k => mass (fun k=>integratedMass ν (D k)) k)
    simpa [productMoment] using h
  have hm := original_full_native_group_moment ν s t D slots meas localInt noLoops
    inc kind b hkind hdeg C hc foss boundaryUnit p hp0 hp
  have hcut := true_max_cutoff_tail (actualCoefficient ν D) (actualMass ν D)
    hM hA p hp0 hs hm hL
  apply hcut.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg L) _)
  exact physical_moment_bound inc kind b hkind hdeg C hc
    (fun k=>integratedMass ν (D k)) (fun k=>integratedMass_nonneg ν (D k))
    (native_integrated_mass_bound ν s t D slots meas localInt noLoops inc b C hc foss boundaryUnit) p hp0 hp

include slots meas localInt noLoops foss boundaryUnit hc hkind hdeg in
theorem original_native_uncut_han :
    RepairHanPureIntegral.bareAmplitude (actualCoefficient ν D) =
      ∫ t,RepairHanPureIntegral.pureKernel (actualCoefficient ν D) t ∂RepairHanPureIntegral.etaMeasure I :=
  RepairHanPureIntegral.bare_eq_pure_integral _
    (original_full_native_absolute ν s t D slots meas localInt noLoops
      inc kind b hkind hdeg C hc foss boundaryUnit)
end ActualNative

#print axioms product_tsum
#print axioms physical_moment_bound
#print axioms true_max_cutoff_tail
#print axioms original_native_max_cutoff
#print axioms original_native_uncut_han
end
end LQG.SpinFoam.RepairNativeBoxCutoff
