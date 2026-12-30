import LQG.Canonical.HLLActualHolonomyBandGrowth
import LQG.Canonical.HLLActualCloverCovariance

/-! Actual HLL one-coframe vector words: operator growth exponent one,
rather than the raw volume exponent 3/2. The norm estimate propagates
through literal original forward and reverse holonomy multiplication,
matrix trace and clovers, with a finite physical spin-cap shift. -/
namespace LQG.Canonical.HLLVectorWordGrowth
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open HLLActualGaussSpinCore HLLActualHaarHolonomyWord HLLActualHaarHolonomyNorm
open HLLActualHolonomyBandGrowth HLLActualSpinCutProjection HLLNativeFiniteWords ReducedDustSpinCore
open HLLActualCoreGaugeAction HLLActualCloverCovariance
open scoped InnerProductSpace
noncomputable section
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {b : HilbertBasis I ℂ H} (cap : I→ℕ)

def Growth (p : ℕ) (W : Word b) : Prop :=
  ∃ r : ℕ, ∃ C : ℝ, 0≤C ∧
  ∀ J (x : spinCore b), x.val∈cut b cap J →
    (W.forward x).val∈cut b cap (J+r) ∧ (W.backward x).val∈cut b cap (J+r) ∧
    ‖(W.forward x : H)‖≤C*(1+(J:ℝ))^p*‖x.val‖ ∧
    ‖(W.backward x : H)‖≤C*(1+(J:ℝ))^p*‖x.val‖

theorem growth_adj {p : ℕ} {W : Word b} (h : Growth cap p W) : Growth cap p (adj W) := by
  obtain ⟨r,C,hC,h⟩ := h
  exact ⟨r,C,hC,fun J x hx=>let q:=h J x hx; ⟨q.2.1,q.1,q.2.2.2,q.2.2.1⟩⟩

theorem growth_add {p : ℕ} {A B : Word b} (hA : Growth cap p A) (hB : Growth cap p B) :
    Growth cap p (add A B) := by
  obtain ⟨r,C,hC,hA⟩ := hA
  obtain ⟨s,D,hD,hB⟩ := hB
  refine ⟨r+s,C+D,add_nonneg hC hD,?_⟩
  intro J x hx
  obtain ⟨ha,ha',hn,hn'⟩ := hA J x hx
  obtain ⟨hb,hb',hm,hm'⟩ := hB J x hx
  have h₁ : J+r≤J+(r+s) := by omega
  have h₂ : J+s≤J+(r+s) := by omega
  refine ⟨?_,?_,?_,?_⟩
  · change ((A.forward x : H)+(B.forward x : H))∈_
    exact Submodule.add_mem _ (cut_mono b cap h₁ ha) (cut_mono b cap h₂ hb)
  · change ((A.backward x : H)+(B.backward x : H))∈_
    exact Submodule.add_mem _ (cut_mono b cap h₁ ha') (cut_mono b cap h₂ hb')
  · change ‖(A.forward x : H)+(B.forward x : H)‖≤_
    exact (norm_add_le _ _).trans ((add_le_add hn hm).trans_eq (by ring))
  · change ‖(A.backward x : H)+(B.backward x : H)‖≤_
    exact (norm_add_le _ _).trans ((add_le_add hn' hm').trans_eq (by ring))

theorem growth_scale {p : ℕ} {A : Word b} (hA : Growth cap p A) (z : ℂ) :
    Growth cap p (scale z A) := by
  obtain ⟨r,C,hC,hA⟩ := hA
  refine ⟨r,‖z‖*C,by positivity,?_⟩
  intro J x hx
  obtain ⟨ha,ha',hn,hn'⟩ := hA J x hx
  refine ⟨?_,?_,?_,?_⟩
  · change z • (A.forward x : H)∈_
    exact Submodule.smul_mem _ _ ha
  · change star z • (A.backward x : H)∈_
    exact Submodule.smul_mem _ _ ha'
  · change ‖z • (A.forward x : H)‖≤_
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (by ring)
  · change ‖star z • (A.backward x : H)‖≤_
    rw [norm_smul,norm_star]
    exact (mul_le_mul_of_nonneg_left hn' (norm_nonneg _)).trans_eq (by ring)

theorem growth_comp {p q : ℕ} {A B : Word b} (hA : Growth cap p A) (hB : Growth cap q B) :
    Growth cap (p+q) (comp A B) := by
  obtain ⟨r,C,hC,hA⟩ := hA
  obtain ⟨s,D,hD,hB⟩ := hB
  let K := C*D*(1+(s:ℝ))^p*(1+(r:ℝ))^q
  have hrr : (1:ℝ)≤1+(r:ℝ) := by linarith [show 0≤(r:ℝ) by positivity]
  have hss : (1:ℝ)≤1+(s:ℝ) := by linarith [show 0≤(s:ℝ) by positivity]
  refine ⟨r+s,K,by positivity,?_⟩
  intro J x hx
  obtain ⟨ha,ha',hn,hn'⟩ := hA J x hx
  obtain ⟨hb,hb',hm,hm'⟩ := hB J x hx
  obtain ⟨hf,_,hfN,_⟩ := hA (J+s) (B.forward x) hb
  obtain ⟨_,hg,_,hgN⟩ := hB (J+r) (A.backward x) ha'
  have hshift : J+s+r=J+(r+s) := by omega
  have hshift' : J+r+s=J+(r+s) := by omega
  have hbnd (u : ℕ) : (1+(J+u:ℕ):ℝ)≤(1+(u:ℝ))*(1+(J:ℝ)) := by
    push_cast
    nlinarith [show 0≤(J:ℝ)*(u:ℝ) by positivity]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [comp,LinearMap.comp_apply,hshift] using hf
  · simpa only [comp,LinearMap.comp_apply,hshift'] using hg
  · change ‖(A.forward (B.forward x):H)‖≤_
    calc
      _≤C*(1+(J+s:ℕ):ℝ)^p*‖(B.forward x:H)‖ := hfN
      _≤C*((1+(s:ℝ))*(1+(J:ℝ)))^p*(D*(1+(J:ℝ))^q*‖x.val‖) := by gcongr; exact hbnd s
      _≤K*(1+(J:ℝ))^(p+q)*‖x.val‖ := by
        dsimp [K]
        rw [mul_pow,pow_add]
        have hrq : 1≤(1+(r:ℝ))^q := one_le_pow₀ hrr
        calc
          _=C*D*(1+(s:ℝ))^p*((1+(J:ℝ))^p*(1+(J:ℝ))^q)*‖x.val‖ := by ring
          _≤_ := by
            nth_rw 1 [←mul_one (C*D*(1+(s:ℝ))^p)]
            gcongr <;> exact hrr
  · change ‖(B.backward (A.backward x):H)‖≤_
    calc
      _≤D*(1+(J+r:ℕ):ℝ)^q*‖(A.backward x:H)‖ := hgN
      _≤D*((1+(r:ℝ))*(1+(J:ℝ)))^q*(C*(1+(J:ℝ))^p*‖x.val‖) := by gcongr; exact hbnd r
      _≤K*(1+(J:ℝ))^(p+q)*‖x.val‖ := by
        dsimp [K]
        rw [mul_pow,pow_add]
        have hsp : 1≤(1+(s:ℝ))^p := one_le_pow₀ hss
        calc
          _=C*D*1*(1+(r:ℝ))^q*((1+(J:ℝ))^p*(1+(J:ℝ))^q)*‖x.val‖ := by ring
          _≤_ := by gcongr <;> exact hss

theorem growth_zero (p : ℕ) : Growth cap p (zero b) := by
  refine ⟨0,0,le_rfl,?_⟩
  intro J x hx
  simp [zero,HLLNativeFiniteWords.scale,unit]

theorem growth_sum {p : ℕ} {F : Type*} [Fintype F] (f : F→Word b)
    (h : ∀ i,Growth cap p (f i)) : Growth cap p (sumW f) := by
  classical
  have hs : ∀ s : Finset F, ∃ A : Word b,Growth cap p A ∧
    A.forward=∑ i∈s,(f i).forward ∧ A.backward=∑ i∈s,(f i).backward := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨zero b,growth_zero cap p,by simp [zero,HLLNativeFiniteWords.scale],by simp [zero,HLLNativeFiniteWords.scale]⟩
    | insert i s hi ih =>
      obtain ⟨A,hA,hf,hb⟩ := ih
      exact ⟨add (f i) A,growth_add cap (h i) hA,by simp [add,Finset.sum_insert hi,hf],
        by simp [add,Finset.sum_insert hi,hb]⟩
  obtain ⟨A,hA,hf,hb⟩ := hs Finset.univ
  obtain ⟨r,C,hC,hA⟩ := hA
  refine ⟨r,C,hC,?_⟩
  intro J x hx
  simpa only [sumW,←hf,←hb] using hA J x hx

def MatGrowth (p : ℕ) (A : WordMat b) := ∀ i j,Growth cap p (A i j)

theorem growth_matMul {p q : ℕ} {A B : WordMat b}
    (hA : MatGrowth cap p A) (hB : MatGrowth cap q B) :
    MatGrowth cap (p+q) (matMul A B) := by
  intro i j
  exact growth_sum cap _ (fun k=>growth_comp cap (hA i k) (hB k j))

theorem growth_mat_trace {p : ℕ} {A : WordMat b} (hA : MatGrowth cap p A) :
    Growth cap p (traceW A) := growth_sum cap _ (fun i=>hA i i)

theorem growth_unit : Growth cap 0 (unit b) := by
  refine ⟨0,1,zero_le_one,?_⟩
  intro J x hx
  simpa [unit] using hx

theorem growth_tau (a : Fin 3) : MatGrowth cap 0 (tauMat b a) :=
  fun i j=>growth_scale cap (growth_unit cap) _

variable {E V : Type} [Fintype E] [Fintype V] (Γ : Graph V E)

theorem entry_growth (e : E) (i j : Fin 2) : Growth rawCap 0 (entryWord e i j) := by
  refine ⟨1,1,zero_le_one,?_⟩
  intro J x hx
  obtain ⟨h₁,h₂⟩ := entry_cut e i j J x hx
  exact ⟨h₁,h₂,by simpa using entry_norm e i j x,by simpa using entry_adj_norm e i j x⟩

theorem step_growth {v w : V} (s : Γ.Step v w) : MatGrowth rawCap 0 (stepWord Γ s) := by
  intro i j
  cases s with
  | fwd e => exact entry_growth e i j
  | bwd e => exact growth_adj rawCap (entry_growth e j i)

theorem plaquette_growth (C : Clover Γ) (v : V) (d e : Dir) : MatGrowth rawCap 0 (pC Γ C v d e) := by
  exact growth_matMul rawCap
    (growth_matMul rawCap (growth_matMul rawCap (step_growth Γ (C.square v d e).e₁)
      (step_growth Γ (C.square v d e).e₂)) (step_growth Γ (C.square v d e).e₃))
    (step_growth Γ (C.square v d e).e₄)

set_option maxHeartbeats 200000 in
theorem actual_vector_growth (C : Clover Γ) (v : V) (W : Word (basis E))
    (a : Fin 3) (β κ lp : ℂ)
    (hcomm : ∀ d, MatGrowth rawCap 1
      (matSub (matMul (hiC Γ C v d) (diagW W)) (matMul (diagW W) (hiC Γ C v d)))) :
    Growth rawCap 1 (hllVector a β κ lp (hC Γ C v) (hiC Γ C v) (pC Γ C v) W) := by
  unfold hllVector
  apply growth_scale
  apply growth_sum
  intro ds
  apply growth_scale
  apply growth_mat_trace
  have ht : MatGrowth rawCap 0 (matMul (tauMat (basis E) a) (pC Γ C v ds.1 ds.2.1)) :=
    growth_matMul rawCap (growth_tau rawCap a) (plaquette_growth Γ C v ds.1 ds.2.1)
  have hc : MatGrowth rawCap 1 (coframe (hC Γ C v ds.2.2) (hiC Γ C v ds.2.2) W) :=
    growth_matMul rawCap (step_growth Γ (C.step v ds.2.2)) (hcomm ds.2.2)
  exact growth_matMul rawCap ht hc

#print axioms growth_comp
#print axioms actual_vector_growth
end
end LQG.Canonical.HLLVectorWordGrowth
