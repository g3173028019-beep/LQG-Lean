import LQG.Kinematics.MatrixCoefficientDensity
import Mathlib.Probability.Independence.InfinitePi

/-! An exact projectively compatible random transport on *one interval*.
Independent Haar vertex frames on arbitrarily many points induce independent
Haar holonomies on the links of every finite non-repeating chain. This
constructs an actual probability space and all its cylindrical marginals,
not merely a finite-dimensional consistency postulate. Outside the interval
model one must supply independent loop data; pure frames trivialize cycles. -/
noncomputable section
namespace LQG.Kinematics.Graph.Interval
open MeasureTheory MeasureTheory.Measure ProbabilityTheory

/-- No smoothness of the random frames is assumed. -/
def transport {T : Type*} (u : T → SU2) (s t : T) : SU2 := (u s)⁻¹ * u t

theorem cut {T : Type*} (u : T → SU2) (s x t : T) :
    transport u s x * transport u x t = transport u s t := by simp [transport,mul_assoc]

theorem backward {T : Type*} (u : T → SU2) (s t : T) :
    transport u t s = (transport u s t)⁻¹ := by simp [transport]

def adjacent (m : ℕ) (u : Fin (m+1) → SU2) (i : Fin m) : SU2 :=
  transport u i.castSucc i.succ

private def split (m : ℕ) : (Fin (m+1) → SU2) ≃ᵐ SU2 × (Fin m → SU2) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => SU2) 0

private theorem split_apply (m : ℕ) (u : Fin (m+1) → SU2) :
    split m u = (u 0, fun i => u i.succ) := by
  apply Prod.ext
  · rfl
  · funext i
    change u ((0 : Fin (m+1)).succAbove i) = u i.succ
    rw [Fin.zero_succAbove]

private theorem split_law (m : ℕ) :
    MeasurePreserving (split m) (graphHaar (Fin (m+1))) (H.prod (graphHaar (Fin m))) :=
  measurePreserving_piFinSuccAbove (fun _ => H) 0

private def pivot (m : ℕ) (w : (Fin (m+1) → SU2) × SU2) :
    (Fin m → SU2) × SU2 := (adjacent m w.1, w.2⁻¹ * w.1 0)

/-- Unlike independent choices of link weights, this triangular change
of variables is compatible with cutting any segment at an intermediate point. -/
theorem adjacent_haar (m : ℕ) :
    MeasurePreserving (adjacent m) (graphHaar (Fin (m+1))) (graphHaar (Fin m)) := by
  induction m with
  | zero =>
    have eq : adjacent 0 = fun _ => (Fin.elim0 : Fin 0 → SU2) := by
      funext u; exact Subsingleton.elim _ _
    rw [eq]; refine ⟨measurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
    exact (Measure.pi_of_empty _ _).symm
  | succ m ih =>
    have hp : MeasurePreserving (pivot m) ((graphHaar (Fin (m+1))).prod H)
        ((graphHaar (Fin m)).prod H) := by
      refine ih.skew_product (g := fun x y => y⁻¹ * x 0) ?_ ?_
      · change Measurable (fun w : (Fin (m+1) → SU2) × SU2 => w.2⁻¹ * w.1 0)
        fun_prop
      · exact Filter.Eventually.of_forall fun x =>
          ((measurePreserving_mul_right H (x 0)).comp reverse_haar).map_eq
    let F := (split m).symm ∘ Prod.swap ∘ pivot m ∘ Prod.swap ∘ split (m+1)
    have hm : MeasurePreserving F (graphHaar (Fin (m+2))) (graphHaar (Fin (m+1))) :=
      ((split_law m).symm _).comp <| Measure.measurePreserving_swap.comp <|
        hp.comp <| Measure.measurePreserving_swap.comp (split_law (m+1))
    have eq : F = adjacent (m+1) := by
      funext u
      apply (split m).injective
      simp only [F, Function.comp_apply, MeasurableEquiv.apply_symm_apply, split_apply, pivot, Prod.swap]
      rfl
    exact eq ▸ hm

/-- A single measure for all points; only a finite set is queried in any
cylinder. T may, for instance, be the entire closed unit interval. -/
def framesLaw (T : Type*) : Measure (T → SU2) := infinitePi fun _ => H

theorem distinct_frames {T I : Type*} [Fintype I] (v : I ↪ T) :
    MeasurePreserving (fun u : T → SU2 => fun i => u (v i)) (framesLaw T) (graphHaar I) := by
  have hind : iIndepFun (fun i (u : T → SU2) => u (v i)) (framesLaw T) :=
    iIndepFun.precomp v.injective (iIndepFun_infinitePi (P := fun _ : T => H)
      (X := fun _ (u : SU2) => u) (fun _ => measurable_id))
  have hcoord (i : I) : HasLaw (fun u : T → SU2 => u (v i)) H (framesLaw T) :=
    (measurePreserving_eval_infinitePi (fun _ : T => H) (v i)).hasLaw
  have hm : Measurable (fun u : T → SU2 => fun i => u (v i)) := measurable_pi_iff.mpr
    (fun i => measurable_pi_apply (v i))
  refine ⟨hm,?_⟩
  simpa only [framesLaw,graphHaar,infinitePi_eq_pi] using
    (hind.hasLaw_infinitePi hcoord hm.aemeasurable).map_eq

/-- All finite partition laws are exact on this one probability space. On an
ordered interval, strictly increasing points in particular are non-repeating. -/
theorem partition_haar {T : Type*} {m : ℕ} (v : Fin (m+1) ↪ T) :
    MeasurePreserving
      (fun u : T → SU2 => fun i : Fin m => transport u (v i.castSucc) (v i.succ))
      (framesLaw T) (graphHaar (Fin m)) := by
  have hm := (adjacent_haar m).comp (distinct_frames (I := Fin (m+1)) (T := T) v)
  have hf : adjacent m ∘ (fun (u : T → SU2) i => u (v i)) =
      (fun u i => transport u (v i.castSucc) (v i.succ)) := by
    funext u i
    rfl
  rw [hf] at hm
  exact hm

#print axioms adjacent_haar
#print axioms partition_haar
end LQG.Kinematics.Graph.Interval
