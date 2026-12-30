import LQG.SpinFoam.MelonCycleLossDerivative
import LQG.SpinFoam.MelonQuadraticLossDifferential
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Actual smooth-function interpretation of the stock-core
differential-ring and evaluation magnitude theorems. A phase line
is an ordinary ℝ parameter with all projective/spectator coordinates
fixed. Smooth real/complex scalar functions form a commutative
differential ring, deriv is its derivation, and evaluation magnitude
is the ordinary norm at the point. This provides the bridge from
the checked abstract Bell/Leibniz theorem to physical ordinary
iteratedDeriv. Pending Mathlib. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory
open scoped ContDiff Topology
noncomputable section

def phaseSmoothSubring (K : Type*) [RCLike K] : Subring (ℝ→K) where
  carrier:={f | ContDiff ℝ ∞ f}
  zero_mem':=contDiff_const
  one_mem':=contDiff_const
  add_mem':=fun hf hg=>hf.add hg
  mul_mem':=fun hf hg=>hf.mul hg
  neg_mem':=fun hf=>hf.neg

abbrev PhaseSmoothLine (K:Type*) [RCLike K] := phaseSmoothSubring K

def smoothLineDeriv (K:Type*) [RCLike K] (f:PhaseSmoothLine K) : PhaseSmoothLine K :=
  ⟨deriv f.1, (contDiff_infty_iff_deriv.mp f.2).2⟩

def smoothLineDiffLaw (K:Type*) [RCLike K] : DampedDerivative.DiffLaw (PhaseSmoothLine K) where
  D:=smoothLineDeriv K
  add:=by
    intro f g
    apply Subtype.ext
    funext t
    exact deriv_add (f.2.differentiable (by simp) t) (g.2.differentiable (by simp) t)
  mul:=by
    intro f g
    apply Subtype.ext
    funext t
    exact deriv_mul (f.2.differentiable (by simp) t) (g.2.differentiable (by simp) t)
  nat:=by
    intro n
    apply Subtype.ext
    exact deriv_natCast n

def smoothLineNormAt (K:Type*) [RCLike K] (t:ℝ) : DampedDerivative.NormAt (PhaseSmoothLine K) ℝ where
  mag:=fun f=>‖f.1 t‖
  nonnegative:=fun _=>norm_nonneg _
  nat:=fun n=>RCLike.norm_natCast _
  mul:=fun f g=>norm_mul _ _
  add_le:=fun f g=>norm_add_le _ _

def smoothLineEval (t:ℝ) : DampedDerivative.RealEvaluation (PhaseSmoothLine ℝ) ℝ where
  value:=fun f=>f.1 t
  zero:=rfl
  one:=rfl
  add:=fun _ _=>rfl
  mul:=fun _ _=>rfl

lemma smooth_iterates_eq (K:Type*) [RCLike K] (f:PhaseSmoothLine K) (k:ℕ) :
    (DampedDerivative.iterates (smoothLineDiffLaw K) f k).1=iteratedDeriv k f.1 := by
  induction k with
  | zero=>simp [DampedDerivative.iterates]
  | succ k ih=>rw [DampedDerivative.iterates,iteratedDeriv_succ,←ih];rfl

theorem smooth_damped_power_jet (K:Type*) [RCLike K] (f:PhaseSmoothLine K) (t:ℝ)
    (n k:ℕ) (C:ℝ) (C0:0≤C) (h:‖f.1 t‖≤1)
    (hd:∀j:ℕ,0<j→j≤k→‖iteratedDeriv j f.1 t‖≤C*(1-‖f.1 t‖)) :
    ‖iteratedDeriv k (fun t=>f.1 t^n) t‖≤DampedDerivative.uniformJetConstant C k := by
  have H:=DampedDerivative.uniform_power_jet (smoothLineDiffLaw K) (smoothLineNormAt K t)
    f n k C C0 h (by
      intro j hj H
      simpa only [smoothLineNormAt,smooth_iterates_eq] using hd j hj H)
  simpa only [smoothLineNormAt,smooth_iterates_eq] using H

def frozenRealCoord (c:ℝ) : PhaseSmoothLine ℝ := ⟨fun _=>c,contDiff_const⟩

lemma frozen_deriv_zero (c:ℝ) : (smoothLineDiffLaw ℝ).D (frozenRealCoord c)=0 := by
  apply Subtype.ext
  funext t
  simp [smoothLineDiffLaw,smoothLineDeriv,frozenRealCoord,deriv_const]

theorem smooth_real_quadratic_loss_jet (r:PhaseSmoothLine ℝ)
    (a:Fin 4→Fin 4→PhaseSmoothLine ℝ) (ξ:Fin 4→ℝ) (t:ℝ)
    (loss:1-r=DampedDerivative.quadraticFourRing a (fun i=>frozenRealCoord (ξ i)))
    (k:ℕ) (hk:0<k) (K c:ℝ) (K0:0≤K) (c0:0<c)
    (coeff:∀i j,|iteratedDeriv k (a i j).1 t|≤K)
    (coercive:c*DampedDerivative.fourNormSq ξ≤1-r.1 t) :
    |iteratedDeriv k r.1 t|≤4*K/c*(1-r.1 t) := by
  have H:=DampedDerivative.quadratic_loss_jet_comparable
    (smoothLineDiffLaw ℝ) (smoothLineEval t) r a (fun i=>frozenRealCoord (ξ i))
    (fun i=>frozen_deriv_zero _) loss k hk K c K0 c0
    (fun i j=>by simpa only [smoothLineEval,smooth_iterates_eq,abs_le] using coeff i j)
    coercive
  exact abs_le.mpr (by simpa only [smoothLineEval,smooth_iterates_eq] using H)

theorem smooth_cycle_damped_jet (K:Type*) [RCLike K] (xs:List (PhaseSmoothLine K))
    (t:ℝ) (n k:ℕ) (C:ℝ) (C1:1≤C)
    (h:∀f∈xs,‖f.1 t‖≤1 ∧ ∀j:ℕ,0<j→j≤k→‖iteratedDeriv j f.1 t‖≤C*(1-‖f.1 t‖)) :
    ‖iteratedDeriv k (fun t=>xs.prod.1 t^n) t‖≤
      DampedDerivative.uniformJetConstant (DampedDerivative.cycleLossConstant C k xs.length) k := by
  have H:=DampedDerivative.derivative_loss_cycle (smoothLineDiffLaw K) (smoothLineNormAt K t) xs C C1 k
    (by intro f hf;simpa only [DampedDerivative.derivativeLossBound,smoothLineNormAt,smooth_iterates_eq] using h f hf)
  have C0:0≤DampedDerivative.cycleLossConstant C k xs.length :=
    zero_le_one.trans (DampedDerivative.cycle_loss_constant_at_least_one C C1 k xs.length)
  have A:=DampedDerivative.uniform_power_jet (smoothLineDiffLaw K) (smoothLineNormAt K t)
    xs.prod n k _ C0 H.1 H.2
  simpa only [smoothLineNormAt,smooth_iterates_eq] using A

/-- Once the smooth physical line functions (cycle damping powers
and compact physical weight) have the verified pointwise jets,
their product is uniformly controlled for every derivative order
through k and every chart spin. -/
theorem smooth_phase_product_jets (K:Type*) [RCLike K] (xs:List (PhaseSmoothLine K))
    (t:ℝ) (k:ℕ) (B:ℝ) (B0:0≤B)
    (h:∀f∈xs,∀j≤k,‖iteratedDeriv j f.1 t‖≤B) :
    ∀j≤k,‖iteratedDeriv j xs.prod.1 t‖≤DampedDerivative.productJetConstant B k xs.length := by
  have H:=DampedDerivative.uniform_product_jets (smoothLineDiffLaw K) (smoothLineNormAt K t)
    xs B B0 k (by intro f hf j hj;simpa only [smoothLineNormAt,smooth_iterates_eq] using h f hf j hj)
  intro j hj
  simpa only [smoothLineNormAt,smooth_iterates_eq] using H j hj

#print axioms smooth_damped_power_jet
#print axioms smooth_real_quadratic_loss_jet
#print axioms smooth_cycle_damped_jet
#print axioms smooth_phase_product_jets
end
end LQG.SpinFoam.Melon
