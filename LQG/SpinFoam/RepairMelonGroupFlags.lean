import LQG.SpinFoam.MelonReducedAmplitude
import LQG.SpinFoam.RepairRotatedPhysicalCarrier
import LQG.SpinFoam.PolarizationSchur
namespace LQG.SpinFoam.Melon
open Complex Matrix Finset MeasureTheory LightlikePort Edge Magnetic
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped ComplexConjugate Matrix ENNReal
noncomputable section
set_option maxHeartbeats 300000

abbrev GroupPair := Groups×Groups
abbrev groupPairMeasure : Measure GroupPair := gaugeHaar.prod gaugeHaar

def propPair (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(u:Rays)(g:GroupPair)(e:Face):ℂ :=
    conj (propagator γ (boundary n b A u) g.1 e) * propagator γ (boundary n b B u) g.2 e

def groupPairKernel (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(t:Rays×GroupPair):ℂ :=
    ∏e:Face,propPair γ n b A B t.1 t.2 e

abbrev SeparatedFlags := (Internal → rotations)×(External → SU2)
abbrev separatedMeasure : Measure SeparatedFlags :=
  (Measure.pi (fun _:Internal=>rotationMeasure)).prod (Measure.pi (fun _:External=>H))

def separateFlags : SeparatedFlags ≃ᵐ Rays where
  toFun p := fun i => match i with
    | .inl (e,false) => p.1 e |>.1
    | .inl (e,true) => p.1 e |>.2
    | .inr e => p.2 e
  invFun u := (fun e=>(u (.inl (e,false)),u (.inl (e,true))), fun e=>u (.inr e))
  left_inv p := by cases p; rfl
  right_inv u := by funext i; cases i with
    | inl q => rcases q with ⟨e,s⟩; cases s <;> rfl
    | inr e => rfl
  measurable_toFun := by
    apply Measurable.of_eval
    intro i
    rcases i with ⟨e,s⟩|e
    · cases s
      · exact measurable_fst.comp ((measurable_pi_apply e).comp measurable_fst)
      · exact measurable_snd.comp ((measurable_pi_apply e).comp measurable_fst)
    · exact (measurable_pi_apply e).comp measurable_snd
  measurable_invFun := by
    apply Measurable.prodMk
    · exact Measurable.of_eval (fun e:Internal=>(measurable_pi_apply (Sum.inl (e,false):Flag)).prodMk
        (measurable_pi_apply (Sum.inl (e,true):Flag)))
    · exact Measurable.of_eval (fun e:External=>measurable_pi_apply (Sum.inr e:Flag))

lemma separateFlags_preserving : MeasurePreserving separateFlags separatedMeasure U := by
  refine ⟨separateFlags.measurable,?_⟩
  change separatedMeasure.map separateFlags=Measure.pi (fun _:Flag=>H)
  symm
  apply Measure.pi_eq
  intro s hs
  rw [MeasurableEquiv.map_apply]
  have h : separateFlags ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun i:Internal=>s (.inl (i,false)) ×ˢ s (.inl (i,true)))) ×ˢ
        (Set.univ.pi (fun i:External=>s (.inr i))) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun i=>⟨h (.inl (i,false)),h (.inl (i,true))⟩,fun i=>h (.inr i)⟩
    · intro h i
      rcases i with ⟨e,b⟩|e
      · cases b
        · exact (h.1 e).1
        · exact (h.1 e).2
      · exact h.2 e
  rw [h,separatedMeasure,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,Fintype.prod_sum_type,
    Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,rotationMeasure,Measure.prod_prod]
  congr 1
  exact Finset.prod_congr rfl (fun i _=>mul_comm _ _)

def internalPair (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(g:GroupPair)(i:Internal)
    (z:rotations):ℂ :=
  propPair γ n b A B (separateFlags ((fun _=>z),fun _=>1)) g i

def externalPair (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(g:GroupPair)(i:External)
    (z:SU2):ℂ :=
  propPair γ n b A B (separateFlags ((fun _=>(1,1)),fun _=>z)) g i

lemma internal_pair_dep (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(g:GroupPair)(p:SeparatedFlags)
    (i:Internal) : propPair γ n b A B (separateFlags p) g i = internalPair γ n b A B g i (p.1 i) := by
  unfold internalPair propPair propagator weightedFace
  simp only [boundary,front,back,dif_pos i.2]
  rfl

lemma external_pair_dep (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(g:GroupPair)(p:SeparatedFlags)
    (i:External) : propPair γ n b A B (separateFlags p) g i = externalPair γ n b A B g i (p.2 i) := by
  unfold externalPair propPair propagator weightedFace
  simp only [boundary,front,back,dif_neg i.2]
  rfl

theorem angular_product_exact (γ:ℝ)(n:Spins)(b:External→ℕ)(A B:Boundary)(g:GroupPair) :
    (∫u:Rays,groupPairKernel γ n b A B (u,g) ∂U) =
      (∏i:Internal,∫z:rotations,internalPair γ n b A B g i z ∂rotationMeasure)*
      (∏i:External,∫z:SU2,externalPair γ n b A B g i z ∂H) := by
  rw [←separateFlags_preserving.integral_comp separateFlags.measurableEmbedding]
  simp only [groupPairKernel,←Fintype.prod_subtype_mul_prod_subtype inside]
  simp_rw [internal_pair_dep,external_pair_dep]
  rw [separatedMeasure]
  rw [integral_prod_mul (fun x:Internal → rotations=>∏i,internalPair γ n b A B g i (x i))
    (fun x:External → SU2=>∏i,externalPair γ n b A B g i (x i))]
  rw [integral_fintype_prod_eq_prod,integral_fintype_prod_eq_prod]

#print axioms angular_product_exact


end
end LQG.SpinFoam.Melon
