import LQG.Kinematics.CubicTower
import LQG.Kinematics.FiniteCylinders
import LQG.Kinematics.SpinFourier
/-! The inductive-limit Hilbert space of the actual infinite 3D cubic tower.
Finite-spin, finite-edge wavefunctions at one finite subdivision level are
jointly dense in the L² space of coherent Haar histories. No density
assumption on cylindrical wavefunctions is imposed. -/
noncomputable section
namespace LQG.Kinematics.Graph.Cubic
open MeasureTheory LQG.Kinematics.Cyl Spin.PW
open LQG.Kinematics.Graph.Infinite (edgeLaw)
abbrev LevelH := Lp ℂ 2 (edgeLaw Edge)
abbrev HistH := Lp ℂ 2 μ

theorem separateSU (x y : SU2) (h : x≠y) : ∃ f : C(SU2,ℂ), f x ≠ f y := by
  have sep : ∃ i j, x.val i j ≠ y.val i j := by
    by_contra! H; exact h (Subtype.ext (Matrix.ext H))
  obtain ⟨i,j,H⟩ := sep
  exact ⟨⟨fun a => a.val i j,continuous_subtypeVal.matrix_elem i j⟩,H⟩

theorem separateLevel (x y : Config) (h : x≠y) : ∃ f : C(Config,ℂ), f x ≠ f y := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp h
  obtain ⟨f,hf⟩ := separateSU _ _ he
  exact ⟨f.comp ⟨fun a => a e,continuous_apply e⟩,hf⟩

theorem subsetLaw (J : Finset Edge) : MeasurePreserving (fun a : Config => fun j : J => a j.val)
    (edgeLaw Edge) (graphHaar J) := Interval.distinct_frames ⟨_,Subtype.val_injective⟩
def finitePull (J : Finset Edge) : Space J →ₗᵢ[ℂ] LevelH :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (subsetLaw J)
abbrev Packet := (J : Finset Edge) × graphSpan J
def packet (q : Packet) : LevelH := finitePull q.1 (embed q.2.val)

private theorem lifted {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {S : Set A} {T : Set B}
    {f : A→B} (hf : Continuous f) (h : ∀ x∈S, f x∈T) {x : A} (hx : x∈closure S) : f x∈closure T :=
  by
    have h₁ : S ⊆ f ⁻¹' closure T := fun a ha => subset_closure (h a ha)
    exact (closure_minimal h₁ (isClosed_closure.preimage hf)) hx

private theorem finiteSection (J : Finset Edge) (F : C(J→SU2,ℂ)) (f : C(Config,ℂ))
    (eq : ∀ a, f a = F (fun j => a j.val)) :
    ContinuousMap.toLp 2 (edgeLaw Edge) ℂ f = finitePull J (embed F) := by
  apply Lp.ext
  have hf := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (edgeLaw Edge) f
  have hF := (subsetLaw J).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar J) F)
  have hp := Lp.coeFn_compMeasurePreserving (embed F) (subsetLaw J)
  filter_upwards [hf,hF,hp] with a ha hb hc
  exact ha.trans ((eq a).trans (hb.symm.trans hc.symm))

theorem graph_packets_total : DenseRange packet := by
  let inc := ContinuousMap.toLp 2 (edgeLaw Edge) ℂ (E:=ℂ)
  have ht : DenseRange (fun f : finite Edge SU2 => inc f.val) :=
    (ContinuousMap.toLp_denseRange (p:=2) ℂ (edgeLaw Edge) ℂ (by simp)).comp
      (dense separateSU).denseRange_subtypeVal inc.continuous
  intro x; apply closure_minimal _ isClosed_closure (ht x)
  rintro y ⟨f,rfl⟩
  obtain ⟨J,F,hF⟩ := descends (1:SU2) f.val f.property
  change inc f.val ∈ closure (Set.range packet)
  rw [show inc f.val = finitePull J (embed F) from finiteSection J F f.val hF]
  apply lifted (finitePull J).continuous _ (graph_L2_total J (embed F))
  rintro y ⟨q,rfl⟩; exact ⟨⟨J,q⟩,rfl⟩

def atLevel (x : ℕ × Packet) : HistH := embedLevel x.1 (packet x.2)

theorem axes_coherent : ∀ᵐ a ∂μ, ∀ J : Finset ℕ, J.restrict a = Tower.coordinates coarse J (a (Tower.top J)) := by
  filter_upwards [coherence] with a h J; funext i
  have itr (m k : ℕ) : a m = coarse^[k] (a (m+k)) := by
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      calc
        a m = coarse (a (m+1)) := h m
        _ = coarse (coarse^[k] (a ((m+1)+k))) := congrArg coarse (ih (m+1))
        _ = coarse^[k+1] (a (m+(k+1))) := by rw [Function.iterate_succ_apply',show (m+1)+k=m+(k+1) by omega]
  have hj : i.val ≤ Tower.top J := Finset.le_sup (f:=id) i.property
  simpa only [Tower.coordinates,Finset.restrict_def,Nat.add_sub_of_le hj] using itr i.val (Tower.top J - i.val)

theorem coarse_continuous : Continuous coarse := continuous_pi (fun e => (continuous_apply (child e 0)).mul (continuous_apply (child e 1)))
def historySection (J : Finset ℕ) (F : C(J → Config,ℂ)) : C(Config,ℂ) :=
  F.comp ⟨Tower.coordinates coarse J,continuous_pi (fun j => coarse_continuous.iterate _)⟩

theorem topSection (J : Finset ℕ) (F : C(J → Config,ℂ)) (f : C(History,ℂ))
    (eq : ∀ a, f a = F (fun j => a j.val)) :
    ContinuousMap.toLp 2 μ ℂ f = embedLevel (Tower.top J)
      (ContinuousMap.toLp 2 (edgeLaw Edge) ℂ (historySection J F)) := by
  apply Lp.ext
  let n := Tower.top J
  have hf := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ f
  have hF := (marginal n).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (edgeLaw Edge) (historySection J F))
  have hp := Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 (edgeLaw Edge) ℂ (historySection J F)) (marginal n)
  filter_upwards [hf,hF,hp,axes_coherent] with a ha hb hc hcons
  exact ha.trans ((eq a).trans ((congrArg F (hcons J)).trans (hb.symm.trans hc.symm)))

theorem physical_graph_limit : DenseRange atLevel := by
  let inc := ContinuousMap.toLp 2 μ ℂ (E:=ℂ)
  have ht : DenseRange (fun f : finite ℕ Config => inc f.val) :=
    (ContinuousMap.toLp_denseRange (p:=2) ℂ μ ℂ (by simp)).comp
      (dense separateLevel).denseRange_subtypeVal inc.continuous
  intro x; apply closure_minimal _ isClosed_closure (ht x)
  rintro y ⟨f,rfl⟩
  obtain ⟨J,F,hF⟩ := descends (fun _=> (1:SU2)) f.val f.property
  change inc f.val ∈ closure (Set.range atLevel)
  rw [show inc f.val = _ from topSection J F f.val hF]
  apply lifted (embedLevel _).continuous _ (graph_packets_total _)
  rintro y ⟨q,rfl⟩; exact ⟨⟨_,q⟩,rfl⟩

#print axioms graph_packets_total
#print axioms topSection
#print axioms physical_graph_limit
end LQG.Kinematics.Graph.Cubic
