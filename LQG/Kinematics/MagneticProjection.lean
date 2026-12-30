import LQG.Kinematics.SpinGaugeNetwork
import Mathlib.LinearAlgebra.Trace

/-! The finite-dimensional gauge block at prescribed spins. Haar integration
is a genuine projector onto simultaneous invariants, and its trace counts
the dimension of that subspace. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin
open MeasureTheory
open scoped Matrix
variable {V E : Type*} [Fintype V] [Fintype E] (Γ : Graph V E) (n : E → ℕ)
attribute [local instance] Classical.decEq

def linkAction (e : E) (g : V → SU2) (p q : I (n e) × I (n e)) : ℂ :=
  D (n e) (g (Γ.source e)) p.1 q.1 * star (D (n e) (g (Γ.target e)) p.2 q.2)

private theorem link_mul (e : E) (g h : V → SU2) (p q : I (n e) × I (n e)) :
    linkAction Γ n e (g*h) p q =
      ∑ r, linkAction Γ n e g p r * linkAction Γ n e h r q := by
  simp only [linkAction,Pi.mul_apply,Dmul,Matrix.mul_apply,star_sum,star_mul,
    Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

def magneticAction (g : V → SU2) : Matrix (Indices n) (Indices n) ℂ :=
  Matrix.of fun p q => ∏ e, linkAction Γ n e g (p e) (q e)

theorem magnetic_mul (g h : V → SU2) :
    magneticAction Γ n (g*h) = magneticAction Γ n g * magneticAction Γ n h := by
  ext p q
  simp only [magneticAction,Matrix.of_apply,Matrix.mul_apply,link_mul,Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro r _
  exact Finset.prod_mul_distrib

theorem magnetic_continuous (p q : Indices n) :
    Continuous (fun g : V → SU2 => magneticAction Γ n g p q) := by
  apply continuous_finsetProd _; intro e _
  exact (((Dc _).comp (continuous_apply (Γ.source e))).matrix_elem _ _).mul
    (((Dc _).comp (continuous_apply (Γ.target e))).matrix_elem _ _).star

/-- Entrywise Haar average on this finite-dimensional block. -/
def magneticProjector : Matrix (Indices n) (Indices n) ℂ :=
  Matrix.of fun p q => ∫ g, magneticAction Γ n g p q ∂graphHaar V

theorem magnetic_fix_left (h : V → SU2) :
    magneticAction Γ n h * magneticProjector Γ n = magneticProjector Γ n := by
  ext p q
  letI : Measure.IsMulLeftInvariant (graphHaar V) := by unfold graphHaar; infer_instance
  calc
    _ = ∫ g, (magneticAction Γ n h * magneticAction Γ n g) p q ∂graphHaar V := by
      simp only [Matrix.mul_apply,magneticProjector,Matrix.of_apply]
      rw [integral_finsetSum (f := fun r g => magneticAction Γ n h p r * magneticAction Γ n g r q)
        Finset.univ (fun r _ => (continuous_const.mul (magnetic_continuous Γ n r q)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp [integral_const_mul]
    _ = ∫ g, magneticAction Γ n (h*g) p q ∂graphHaar V := by simp_rw [magnetic_mul]
    _ = _ := integral_mul_left_eq_self (μ := graphHaar V) (fun g => magneticAction Γ n g p q) h

def magneticFixed : Submodule ℂ (Indices n → ℂ) where
  carrier := {c | ∀ g, magneticAction Γ n g *ᵥ c = c}
  zero_mem' _ := Matrix.mulVec_zero _
  add_mem' hx hy g := by rw [Matrix.mulVec_add,hx g,hy g]
  smul_mem' z c hc g := by rw [Matrix.mulVec_smul,hc g]

theorem magnetic_isProj :
    LinearMap.IsProj (magneticFixed Γ n) (magneticProjector Γ n).mulVecLin := by
  constructor
  · intro c g
    change magneticAction Γ n g *ᵥ (magneticProjector Γ n *ᵥ c) = _
    rw [Matrix.mulVec_mulVec,magnetic_fix_left]
    rfl
  · intro c hc
    change ∀ g, magneticAction Γ n g *ᵥ c = c at hc
    funext p
    calc
      _ = ∫ g, (magneticAction Γ n g *ᵥ c) p ∂graphHaar V := by
        change (∑ j, (∫ g, magneticAction Γ n g p j ∂graphHaar V) * c j) = _
        simp only [Matrix.mulVec,dotProduct]
        rw [integral_finsetSum (f := fun j g => magneticAction Γ n g p j * c j)
          Finset.univ (fun j _ => ((magnetic_continuous Γ n p j).mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
        simp [integral_mul_const]
      _ = c p := by simp [hc]

theorem magnetic_count : (magneticProjector Γ n).trace =
    (Module.finrank ℂ (magneticFixed Γ n) : ℂ) := by
  rw [← Matrix.trace_mulVecLin_eq]
  exact (magnetic_isProj Γ n).trace

#print axioms magnetic_isProj
#print axioms magnetic_count
end LQG.Kinematics.Graph.Spin
