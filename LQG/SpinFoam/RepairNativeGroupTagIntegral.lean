import LQG.SpinFoam.RepairTagNetworkFrobenius
import LQG.SpinFoam.RepairNativeBoxSeries
import Mathlib.MeasureTheory.Integral.Pi

/-! Full actual tag contraction before taking the noncompact vertex
integrals, then one physical face dimension per true internal face.
Local Frobenius integrability and its numerical bound are the external
Foss v5 Prop.5 (9) interface. The graph inequality, all group Fubini,
every independent spin sum and consequent absolute moment are proved. -/
namespace LQG.SpinFoam.RepairNativeGroupTagIntegral
open Finset MeasureTheory
open RepairTagNetworkFrobenius
noncomputable section

variable {W : Type*} [Fintype W] {n : ℕ} {A : Type*} [Fintype A] [Inhabited A]
variable {G : W→Type*} [∀ a, MeasurableSpace (G a)]

abbrev PhysicalTensor (G : W→Type*) (n : ℕ) (A : Type*) :=
  (a : W)→G a→Tags n A→ℂ

/-- Only the genuine incident orthonormal tags enter a vertex. -/
def hasSlots (u v : Fin n→W) (T : PhysicalTensor G n A) : Prop :=
  ∀ a g x y, (∀ e,(u e=a ∨ v e=a) → x e=y e) → T a g x=T a g y

def siteFrob (u v : Fin n→W) (T : PhysicalTensor G n A) (a : W) (g : G a) : ℝ := by
  classical
  exact Real.sqrt (∑ x : Tags n A, if allowed u v a x then ‖T a g x‖^2 else 0)

def productTensor (T : PhysicalTensor G n A) (g : ∀ a,G a) (x : Tags n A) : ℂ :=
  ∏ a : W,T a (g a) x

def rawAmplitude (T : PhysicalTensor G n A) (g : ∀ a,G a) : ℂ :=
  ∑ x : Tags n A,productTensor T g x

def rawAbsolute (T : PhysicalTensor G n A) (g : ∀ a,G a) : ℝ :=
  ∑ x : Tags n A,∏ a : W,‖T a (g a) x‖

lemma raw_nonneg (T : PhysicalTensor G n A) (g : ∀ a,G a) :
    0≤rawAbsolute T g :=
  sum_nonneg fun x _=>prod_nonneg fun a _=>norm_nonneg _

lemma raw_norm_le (T : PhysicalTensor G n A) (g : ∀ a,G a) :
    ‖rawAmplitude T g‖≤rawAbsolute T g := by
  unfold rawAmplitude rawAbsolute
  apply (norm_sum_le _ _).trans_eq
  simp only [productTensor,norm_prod]

/-- A true component is dominated by its own Frobenius norm (also
when the supplied global tag assignment has irrelevant coordinates). -/
lemma component_le (u v : Fin n→W) (T : PhysicalTensor G n A)
    (hSlots : hasSlots u v T) (a : W) (g : G a) (x : Tags n A) :
    ‖T a g x‖≤siteFrob u v T a g := by
  classical
  let y : Tags n A := fun e => if u e=a ∨ v e=a then x e else default
  have hy : allowed u v a y := by
    intro e
    by_cases he : u e=a ∨ v e=a
    · exact he.elim Or.inl (fun z=>Or.inr (Or.inl z))
    · exact Or.inr (Or.inr (if_neg he))
  have ht : T a g x=T a g y := hSlots a g x y (fun e he => (if_pos he).symm)
  rw [ht]
  unfold siteFrob
  apply (Real.le_sqrt (norm_nonneg _) (sum_nonneg fun x _ => by split_ifs <;> positivity)).2
  calc
    ‖T a g y‖^2 = if allowed u v a y then ‖T a g y‖^2 else 0 := by rw [if_pos hy]
    _ ≤ ∑ z : Tags n A, if allowed u v a z then ‖T a g z‖^2 else 0 :=
      single_le_sum (f:=fun z : Tags n A =>
        if allowed u v a z then ‖T a g z‖^2 else 0)
        (fun z _ => by split_ifs <;> positivity) (mem_univ y)

/-- Original pointwise absolute magnetic contraction, before any
normal cancellation. Valid on arbitrary true finite dual graphs. -/
lemma raw_frobenius_le (u v : Fin n→W) (T : PhysicalTensor G n A)
    (huv : ∀ e,u e≠v e) (hSlots : hasSlots u v T) (g : ∀ a,G a) :
    rawAbsolute T g ≤ ∏ a : W,siteFrob u v T a (g a) := by
  have h := network_frobenius n u v (fun a x=>‖T a (g a) x‖) huv
    (fun a x y h=>congrArg norm (hSlots a (g a) x y h)) (fun _ _ => norm_nonneg _)
  exact h

variable (μ : ∀ a,Measure (G a)) [∀ a,SigmaFinite (μ a)]

def integratedAmplitude (T : PhysicalTensor G n A) : ℂ :=
  ∫ g,rawAmplitude T g ∂Measure.pi μ
def integratedMass (T : PhysicalTensor G n A) : ℝ :=
  ∫ g,rawAbsolute T g ∂Measure.pi μ
def vertexL1 (u v : Fin n→W) (T : PhysicalTensor G n A) (a : W) : ℝ :=
  ∫ g,siteFrob u v T a g ∂μ a

lemma integratedMass_nonneg (T : PhysicalTensor G n A) :
    0 ≤ integratedMass μ T := integral_nonneg (raw_nonneg T)

variable (u v : Fin n→W) (T : PhysicalTensor G n A)
  (hSlots : hasSlots u v T)
  (hMeas : ∀ a x,AEStronglyMeasurable (fun g=>T a g x) (μ a))
  (hLocal : ∀ a,Integrable (siteFrob u v T a) (μ a))

include hSlots hMeas hLocal in
lemma entries_integrable (a : W) (x : Tags n A) :
    Integrable (fun g=>T a g x) (μ a) :=
  (hLocal a).mono' (hMeas a x) (Filter.Eventually.of_forall fun g=>component_le u v T hSlots a g x)

include hSlots hMeas hLocal in
lemma raw_integrable : Integrable (rawAmplitude T) (Measure.pi μ) := by
  unfold rawAmplitude productTensor
  apply integrable_finsetSum
  intro x _
  exact Integrable.fintype_prod_dep (f:=fun a g=>T a g x) (μ:=μ)
    (fun a=>entries_integrable μ u v T hSlots hMeas hLocal a x)

include hSlots hMeas hLocal in
lemma rawAbsolute_integrable : Integrable (rawAbsolute T) (Measure.pi μ) := by
  unfold rawAbsolute
  apply integrable_finsetSum
  intro x _
  exact Integrable.fintype_prod_dep (f:=fun a g=>‖T a g x‖) (μ:=μ)
    (fun a=>(entries_integrable μ u v T hSlots hMeas hLocal a x).norm)

include hSlots hMeas hLocal in
theorem complete_norm_bound : ‖integratedAmplitude μ T‖ ≤ integratedMass μ T := by
  unfold integratedAmplitude integratedMass
  apply (norm_integral_le_integral_norm _).trans
  exact integral_mono (raw_integrable μ u v T hSlots hMeas hLocal).norm
    (rawAbsolute_integrable μ u v T hSlots hMeas hLocal) (raw_norm_le T)

include hSlots hMeas hLocal in
theorem complete_mass_bound (huv : ∀ e,u e≠v e) :
    integratedMass μ T ≤ ∏ a : W,vertexL1 μ u v T a := by
  unfold integratedMass vertexL1
  calc
    _ ≤ ∫ g : (∀ a,G a), ∏ a : W,siteFrob u v T a (g a) ∂Measure.pi μ :=
      integral_mono (rawAbsolute_integrable μ u v T hSlots hMeas hLocal)
        (Integrable.fintype_prod_dep hLocal) (raw_frobenius_le u v T huv hSlots)
    _ = _ := integral_fintype_prod_eq_prod (siteFrob u v T)

include hSlots hMeas hLocal in
/-- The fixed-colour complete signed integral equals the finite true tag
contraction of actual vertex integrals. -/
theorem complete_integral_sewing :
    integratedAmplitude μ T =
      ∑ x : Tags n A,∏ a : W,∫ g,T a g x ∂μ a := by
  unfold integratedAmplitude rawAmplitude productTensor
  rw [integral_finsetSum _ (fun x _=>Integrable.fintype_prod_dep
    (fun a=>entries_integrable μ u v T hSlots hMeas hLocal a x))]
  exact sum_congr rfl (fun x _=>integral_fintype_prod_eq_prod (fun a g=>T a g x))

/- The same complete fixed-colour contraction on every physical native
history, with one extra normalized exterior state (node none). -/
section Native
open RepairNativeBoxSeries
open RepairNativeFaceAllocation
variable {V I B : Type*} [Fintype V] [Fintype I] [Fintype B]
variable {Q : Option V→Type*} [∀ a,MeasurableSpace (Q a)]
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
  (foss : ∀ (k : Hist I) (a : V), vertexL1 ν s t (D k) (some a) ≤ C*localBound (fun f=>totalDim k b (inc a f)))
  (boundaryUnit : ∀ k,vertexL1 ν s t (D k) none ≤ 1)

include slots meas localInt noLoops foss boundaryUnit hc in
lemma native_integrated_mass_bound (k : Hist I) :
    integratedMass ν (D k) ≤ ∏ a : V,C*localBound (fun f=>totalDim k b (inc a f)) := by
  apply (complete_mass_bound ν s t (D k) (slots k) (meas k) (localInt k) noLoops).trans
  rw [Fintype.prod_option]
  have hn (a : Option V) : 0≤vertexL1 ν s t (D k) a :=
    integral_nonneg fun _=>Real.sqrt_nonneg _
  apply (mul_le_of_le_one_left (prod_nonneg fun a _=>hn (some a)) (boundaryUnit k)).trans
  exact prod_le_prod₀ (fun a _=>hn (some a)) (fun a _=>foss k a)

include slots meas localInt noLoops foss boundaryUnit hc hkind hdeg in
/-- Original full physical sum of actual absolute group-and-tag integrals,
all independent internal face colours, common product moment p<7/25. -/
theorem original_full_native_group_moment (p : ℝ) (hp0 : 0≤p) (hp : p<7/25) :
    Summable (fun k=>productMoment p k * mass (fun k=>integratedMass ν (D k)) k) :=
  all_face_moment_summable inc kind b hkind hdeg C hc
    (fun k=>integratedMass ν (D k)) (fun k=>integratedMass_nonneg ν (D k))
    (native_integrated_mass_bound ν s t D slots meas localInt noLoops inc b C hc foss boundaryUnit)
    p hp0 hp

include slots meas localInt noLoops foss boundaryUnit hc hkind hdeg in
theorem original_full_native_absolute :
    Summable (fun k=>‖amplitude (fun k=> integratedAmplitude ν (D k)) k‖) :=
  all_color_absolute inc kind b hkind hdeg C hc
    (fun k=>integratedMass ν (D k)) (fun k=>integratedMass_nonneg ν (D k))
    (native_integrated_mass_bound ν s t D slots meas localInt noLoops inc b C hc foss boundaryUnit)
    (fun k=>integratedAmplitude ν (D k))
    (fun k=>complete_norm_bound ν s t (D k) (slots k) (meas k) (localInt k))
end Native

#print axioms complete_integral_sewing
#print axioms complete_mass_bound
#print axioms original_full_native_group_moment
#print axioms original_full_native_absolute
end
end LQG.SpinFoam.RepairNativeGroupTagIntegral
