import LQG.SpinFoam.RepairNativeFaceAllocation
import LQG.SpinFoam.RepairHanPureIntegral
import Mathlib.Analysis.PSeries

/-! Actual all-colour absolute convergence in the native Freudenthal
4-box. The remaining external local analytic input is Foss v5 Prop.5
(9), the open Frobenius integral bound. The native face incidence and
standard one-dimension weight are explicit. The independent infinite
spin summation, product moment, and uncut Han transfer are proved. -/
namespace LQG.SpinFoam.RepairNativeBoxSeries
open Finset MeasureTheory
open RepairNativeFaceAllocation
noncomputable section

def dim (n : ℕ) : ℝ := (n:ℝ)+1
lemma dim_one (n : ℕ) : 1≤dim n := by
  unfold dim
  linarith [show (0:ℝ)≤n from Nat.cast_nonneg n]
lemma dim_pos (n : ℕ) : 0<dim n := lt_of_lt_of_le zero_lt_one (dim_one n)
def logs (d : ℝ) : ℝ := (1+Real.log d)^((2:ℝ)/5)

lemma logs_absorb {d ε : ℝ} (hd : 1≤d) (he : 0<ε) :
    logs d ≤ (1+1/ε)*d^ε := by
  have h1 : 0≤Real.log d := Real.log_nonneg hd
  have h2 : 1≤1+Real.log d := by linarith
  have h3 : 1≤d^ε := Real.one_le_rpow hd he.le
  unfold logs
  calc
    (1+Real.log d)^((2:ℝ)/5) ≤ (1+Real.log d)^(1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
    _ = 1+Real.log d := Real.rpow_one _
    _ ≤ d^ε + d^ε/ε :=
      add_le_add h3 (Real.log_le_rpow_div (le_trans zero_le_one hd) he)
    _ = (1+1/ε)*d^ε := by ring

def localBound (d : Face→ℝ) : ℝ :=
  (∏ t : Fin 5, minimum d t ^ ((1:ℝ)/4)) *
  (∏ f : Face,d f ^ (-(3:ℝ)/5)) *
  (∏ f : Face,logs (d f))

lemma localBound_nonneg (d : Face→ℝ) (hd : ∀ f,1≤d f) : 0≤localBound d := by
  unfold localBound
  apply mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact prod_nonneg fun t _ => Real.rpow_nonneg
      (le_trans zero_le_one (minimum_ge_one d hd t)) _
  · exact prod_nonneg fun f _ => Real.rpow_nonneg (le_trans zero_le_one (hd f)) _
  · exact prod_nonneg fun f _ => Real.rpow_nonneg (by linarith [Real.log_nonneg (hd f)]) _

lemma absorb_local (d : Face→ℝ) (hd : ∀ f, 1≤d f) {ε : ℝ}
    (he : 0<ε) :
    localBound d ≤ (1+1/ε)^10 * ∏ f : Face,d f ^ (-beta (six f)+ε) := by
  have hg : (∏ f : Face, logs (d f)) ≤ (1+1/ε)^10 * ∏ f : Face,(d f)^ε := by
    have h := prod_le_prod₀ (s:=(univ : Finset Face))
      (fun f _ => by unfold logs; exact Real.rpow_nonneg (by linarith [Real.log_nonneg (hd f)]) _)
      (fun f _ => logs_absorb (hd f) he)
    rw [prod_mul_distrib, prod_const, card_univ, face_card] at h
    exact h
  unfold localBound
  have hnn : 0 ≤ ∏ f : Face, logs (d f) := prod_nonneg fun f _ =>
    Real.rpow_nonneg (by linarith [Real.log_nonneg (hd f)]) _
  have hnn' : 0≤∏ f : Face,d f ^ (-beta (six f)) :=
    prod_nonneg fun f _ => Real.rpow_nonneg (le_trans zero_le_one (hd f)) _
  apply (mul_le_mul (allocate_foss_bound d hd) hg hnn hnn').trans_eq
  rw [mul_left_comm, ← prod_mul_distrib]
  apply congrArg ((1+1/ε)^10 * ·)
  apply prod_congr rfl
  intro f _
  rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one (hd f))]

variable {V I B : Type*} [Fintype V] [Fintype I] [Fintype B]
abbrev Hist (I : Type*) := I→ℕ

def totalDim (k : Hist I) (b : B→ℕ) (f : I⊕B) : ℝ :=
  Sum.elim (fun i => dim (k i)) (fun i => dim (b i)) f
theorem totalDim_one (k : Hist I) (b : B→ℕ) (f : I⊕B) : 1≤totalDim k b f := by
  cases f <;> exact dim_one _

def degree (inc : V→Face→I⊕B) (f : I⊕B) : ℕ := by
  classical
  exact (univ.filter fun q : V×Face => inc q.1 q.2=f).card
def physicalWeight (k : Hist I) : ℝ := ∏ f : I,dim (k f)
def productMoment (p : ℝ) (k : Hist I) : ℝ := ∏ f : I,dim (k f)^p
def amplitude (A : Hist I→ℂ) (k : Hist I) : ℂ := physicalWeight k • A k
def mass (M : Hist I→ℝ) (k : Hist I) : ℝ := physicalWeight k * M k

private theorem collect {J : Type*} [Fintype J] [DecidableEq J] (inc : V→Face→J)
    (d : J→ℝ) (q : J→ℝ) (hd : ∀ f,0<d f) :
    (∏ v : V, ∏ e : Face, d (inc v e)^q (inc v e)) =
      ∏ f : J, d f ^ (q f * ((univ.filter fun r : V×Face => inc r.1 r.2=f).card : ℝ)) := by
  classical
  rw [← Fintype.prod_prod_type (f:=fun a : V×Face => d (inc a.1 a.2)^q (inc a.1 a.2))]
  rw [← prod_fiberwise' (univ : Finset (V×Face)) (fun a => inc a.1 a.2) (fun f => d f^q f)]
  apply prod_congr rfl
  intro f _
  rw [prod_const, ← Real.rpow_mul_natCast (hd f).le]

private theorem beta_pos (s : Bool) : 0<beta s := by cases s <;> norm_num [beta]
private theorem native_margin (s : Bool) :
    beta s * (if s then (6:ℝ) else 4) = 2+7/25 := by
  cases s <;> norm_num [beta]

/-- q-type logarithmic absorption and the exact physical incidence give
an independent dim^(-1-δ) majorant INCLUDING the chosen product moment. -/
theorem product_mass_bound
    (inc : V→Face→I⊕B) (kind : I⊕B→Bool) (b : B→ℕ)
    (hkind : ∀ v f, six f=kind (inc v f))
    (hdeg : ∀ f : I, degree inc (Sum.inl f)=if kind (.inl f) then 6 else 4)
    (C : ℝ) (hc : 0≤C) (M : Hist I→ℝ) (hM : ∀ k,0≤M k)
    (hC : ∀ k, M k ≤ ∏ v : V, C*localBound (fun f=>totalDim k b (inc v f)))
    (p : ℝ) (hp0 : 0≤p) (hp : p<7/25) (k : Hist I) :
    let ε := (7/25-p)/12
    let δ := (7/25-p)/2
    productMoment p k * mass M k ≤
      (C*(1+1/ε)^10)^(Fintype.card V) * ∏ f : I,dim (k f)^(-1-δ) := by
  classical
  dsimp only
  let ε : ℝ := (7/25-p)/12
  let δ : ℝ := (7/25-p)/2
  have he : 0<ε := by dsimp [ε]; linarith
  have hδ : 0<δ := by dsimp [δ]; linarith
  have heβ (s : Bool) : ε<beta s := by cases s <;> norm_num [ε,beta] <;> linarith
  have bd : M k ≤
      (C*(1+1/ε)^10)^(Fintype.card V) *
      ∏ v : V, ∏ f : Face, totalDim k b (inc v f)^(-beta (kind (inc v f))+ε) := by
    calc
      M k ≤ ∏ v : V, C*localBound (fun f=>totalDim k b (inc v f)) := hC k
      _ ≤ ∏ v : V, (C*(1+1/ε)^10) *
          ∏ f : Face,totalDim k b (inc v f)^(-beta (kind (inc v f))+ε) := by
        apply prod_le_prod₀
        · intro v _
          exact mul_nonneg hc (localBound_nonneg _ (fun f => totalDim_one k b (inc v f)))
        · intro v _
          have hv := mul_le_mul_of_nonneg_left
            (absorb_local (fun f => totalDim k b (inc v f))
              (fun f => totalDim_one k b (inc v f)) he) hc
          change C*localBound (fun f=>totalDim k b (inc v f)) ≤
            C*((1+1/ε)^10 * ∏ f : Face, totalDim k b (inc v f)^(-beta (six f)+ε)) at hv
          have heq : (fun f : Face => totalDim k b (inc v f)^(-beta (six f)+ε)) =
              fun f : Face => totalDim k b (inc v f)^(-beta (kind (inc v f))+ε) := by
            funext f
            rw [hkind v f]
          rw [heq] at hv
          simpa only [mul_assoc] using hv
      _ = _ := by rw [prod_mul_distrib,prod_const,card_univ]
  have g := collect inc (totalDim k b) (fun f => -beta (kind f)+ε)
    (fun f => lt_of_lt_of_le zero_lt_one (totalDim_one k b f))
  rw [g] at bd
  change M k ≤ _ * ∏ f : I⊕B, totalDim k b f^((-beta (kind f)+ε)*(degree inc f:ℝ)) at bd
  rw [Fintype.prod_sum_type] at bd
  have hB : (∏ f : B,totalDim k b (Sum.inr f)^((-beta (kind (.inr f))+ε)*(degree inc (.inr f):ℝ))) ≤ 1 := by
    calc
      _ ≤ ∏ _f : B,(1:ℝ) := by
        apply prod_le_prod₀ (fun f _ => Real.rpow_nonneg (le_trans zero_le_one (totalDim_one k b (.inr f))) _)
        intro f _
        exact Real.rpow_le_one_of_one_le_of_nonpos (totalDim_one k b (.inr f))
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [heβ (kind (.inr f))]) (Nat.cast_nonneg _))
      _ = _ := by simp
  have bd' := bd.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (prod_nonneg fun f _ => Real.rpow_nonneg
      (le_trans zero_le_one (totalDim_one k b (.inl f))) _) hB)
    (by positivity : 0≤(C*(1+1/ε)^10)^(Fintype.card V)))
  have hw : 0≤productMoment p k * physicalWeight k := by
    unfold productMoment physicalWeight
    exact mul_nonneg (prod_nonneg fun f _ => Real.rpow_nonneg (dim_pos _).le _)
      (prod_nonneg fun f _ => (dim_pos _).le)
  unfold mass
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_left bd' hw).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold productMoment physicalWeight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro f _
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (dim_pos _).le _) (dim_pos _).le)
      (Real.rpow_nonneg (dim_pos _).le _)
  · intro f _
    change dim (k f)^p * dim (k f) *
      dim (k f)^((-beta (kind (.inl f))+ε)*(degree inc (.inl f):ℝ)) ≤ _
    conv_lhs =>
      arg 1
      arg 2
      rw [← Real.rpow_one (dim (k f))]
    rw [← Real.rpow_add (dim_pos _), ← Real.rpow_add (dim_pos _)]
    apply Real.rpow_le_rpow_of_exponent_le (dim_one _)
    rw [hdeg f]
    cases hq : kind (Sum.inl f) <;> norm_num [hq,beta,ε,δ] <;> linarith

theorem dim_summable {q : ℝ} (hq : q < -1) : Summable (fun n => dim n ^ q) := by
  have h := Real.summable_nat_rpow.mpr hq
  simpa only [dim, Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)^q) 1).2 h

theorem product_summable {q : ℝ} (hq : q < -1) :
    Summable (fun k : Hist I => ∏ f : I,dim (k f)^q) := by
  classical
  have hi : Integrable (fun n => dim n^q) Measure.count := by
    rw [integrable_count_iff]
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (dim_pos _).le _)] using dim_summable hq
  have full := Integrable.fintype_prod
    (f:=fun (_:I) n=>dim n^q) (μ:=fun _=>(Measure.count:Measure ℕ)) (fun _ => hi)
  have count_eq : Measure.pi (fun _ : I=>(Measure.count:Measure ℕ))=Measure.count :=
    Measure.ext_of_singleton (fun _ => by simp)
  rw [count_eq,integrable_count_iff] at full
  have hn (k : Hist I) : 0≤∏ f : I,dim (k f)^q :=
    prod_nonneg (fun f _ => Real.rpow_nonneg (dim_pos _).le _)
  simpa only [Real.norm_of_nonneg (hn _)] using full

theorem all_face_moment_summable
    (inc : V→Face→I⊕B) (kind : I⊕B→Bool) (b : B→ℕ)
    (hkind : ∀ v f, six f=kind (inc v f))
    (hdeg : ∀ f : I, degree inc (Sum.inl f)=if kind (.inl f) then 6 else 4)
    (C : ℝ) (hc : 0≤C) (M : Hist I→ℝ) (hM : ∀ k,0≤M k)
    (hC : ∀ k, M k ≤ ∏ v : V, C*localBound (fun f=>totalDim k b (inc v f)))
    (p : ℝ) (hp0 : 0≤p) (hp : p<7/25) :
    Summable (fun k => productMoment p k * mass M k) := by
  let ε : ℝ := (7/25-p)/12
  let δ : ℝ := (7/25-p)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  apply Summable.of_nonneg_of_le
    (fun k => by
      unfold productMoment mass physicalWeight
      exact mul_nonneg (prod_nonneg fun f _ => Real.rpow_nonneg (dim_pos _).le _)
        (mul_nonneg (prod_nonneg fun f _ => (dim_pos _).le) (hM k)))
    (fun k => product_mass_bound inc kind b hkind hdeg C hc M hM hC p hp0 hp k)
    ((product_summable (I:=I) (q:= -1-δ) (by linarith)).mul_left
      ((C*(1+1/ε)^10)^(Fintype.card V)))

/-- The actual native physical spin coefficients are absolutely summable,
from the local bound and the true normalized tag/group contraction; no
global spin summability hypothesis remains. -/
theorem all_color_absolute
    (inc : V→Face→I⊕B) (kind : I⊕B→Bool) (b : B→ℕ)
    (hkind : ∀ v f, six f=kind (inc v f))
    (hdeg : ∀ f : I, degree inc (Sum.inl f)=if kind (.inl f) then 6 else 4)
    (C : ℝ) (hc : 0≤C) (M : Hist I→ℝ) (hM : ∀ k,0≤M k)
    (hC : ∀ k, M k ≤ ∏ v : V, C*localBound (fun f=>totalDim k b (inc v f)))
    (A : Hist I→ℂ) (hA : ∀ k, ‖A k‖≤M k) :
    Summable (fun k => ‖amplitude A k‖) := by
  have hs := all_face_moment_summable inc kind b hkind hdeg C hc M hM hC 0 le_rfl (by norm_num)
  have hs' : Summable (mass M) := by simpa [productMoment] using hs
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _ hs'
  intro k
  unfold amplitude mass physicalWeight
  rw [norm_smul, Real.norm_of_nonneg (prod_nonneg fun f _ => (dim_pos _).le)]
  exact mul_le_mul_of_nonneg_left (hA k) (prod_nonneg fun f _ => (dim_pos _).le)

/-- Actual unrestricted Han representation on this native box, with all
independent spins. Group/tag integrations are taken first. -/
theorem native_uncut_han
    (inc : V→Face→I⊕B) (kind : I⊕B→Bool) (b : B→ℕ)
    (hkind : ∀ v f, six f=kind (inc v f))
    (hdeg : ∀ f : I, degree inc (Sum.inl f)=if kind (.inl f) then 6 else 4)
    (C : ℝ) (hc : 0≤C) (M : Hist I→ℝ) (hM : ∀ k,0≤M k)
    (hC : ∀ k, M k ≤ ∏ v : V, C*localBound (fun f=>totalDim k b (inc v f)))
    (A : Hist I→ℂ) (hA : ∀ k, ‖A k‖≤M k) :
    RepairHanPureIntegral.bareAmplitude (amplitude A) =
      ∫ t, RepairHanPureIntegral.pureKernel (amplitude A) t ∂RepairHanPureIntegral.etaMeasure I :=
  RepairHanPureIntegral.bare_eq_pure_integral _ (all_color_absolute inc kind b hkind hdeg C hc M hM hC A hA)

#print axioms product_mass_bound
#print axioms all_face_moment_summable
#print axioms all_color_absolute
#print axioms native_uncut_han
end
end LQG.SpinFoam.RepairNativeBoxSeries
