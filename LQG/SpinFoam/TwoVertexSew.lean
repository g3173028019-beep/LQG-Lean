import LQG.SpinFoam.CoherentEdgeResolution
import LQG.SpinFoam.VertexContinuity

/-! A pair of actual Lorentzian vertices sewn at their tetrahedron 0 in the
coherent resolution convention. Four common triangle labels are fixed;
there is no divergent internal-spin sum hidden in this theorem. Complex
conjugation reverses the orientation of one boundary amplitude. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

def ray (g : SU2) : Spinor := (g.val 0 0,g.val 1 0)

theorem ray_unit (g : SU2) : sizeSq (ray g)=1 := by
  have H := (Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup g.property))
  have HH := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) H
  change (g.valᴴ*g.val) 0 0=(1:Matrix (Fin 2) (Fin 2) ℂ) 0 0 at HH
  have hz : (sizeSq (ray g):ℂ)=1 := by
    simpa [ray,sizeSq,Matrix.mul_apply,Fin.sum_univ_two,normSq_eq_conj_mul_self,Matrix.conjTranspose_apply] using HH
  exact_mod_cast hz

theorem ray_cont : Continuous ray := by
  apply Continuous.prodMk <;> exact continuous_subtypeVal.matrix_elem _ _

theorem right_nonzero (e : Face) : e.val.2≠0 := by
  intro h;have he:=e.property;rw [h] at he;exact Fin.not_lt_zero _ he

def sideIndex (e : Face) : Fin 4 := e.val.2.pred (right_nonzero e)
def atJoint (D : Boundary) (u : Directions) : Boundary :=
  {D with source := fun e => if e.val.1=0 then ray (u (sideIndex e)) else D.source e,
          source_norm := fun e => by split;exact ray_unit _;exact D.source_norm _}

def leg (i : Fin 4) : Face := ⟨(0,i.succ),Fin.succ_pos i⟩
def localSpins (D : Boundary) : Spins := fun i => D.twoSpin (leg i)
def jointValue (γ : ℝ) (D : Boundary) (cross : ℕ) (u : Directions) := finiteVertex γ (atJoint D u) cross

theorem joint_cont (γ : ℝ) (D : Boundary) (cross : ℕ) : Continuous (jointValue γ D cross) := by
  apply vertex_param_continuous (D:=atJoint D) D cross continuous_const (fun _ _ => rfl)
  · intro e
    by_cases h : e.val.1=0
    · change Continuous (fun u:Directions => if e.val.1=0 then ray (u (sideIndex e)) else D.source e)
      simp only [if_pos h];exact ray_cont.comp (show Continuous (fun u : Directions => u (sideIndex e)) from continuous_apply _)
    · change Continuous (fun u:Directions => if e.val.1=0 then ray (u (sideIndex e)) else D.source e)
      simp only [if_neg h];exact continuous_const
  · exact fun _ => continuous_const

def sew (γ : ℝ) (A B : Boundary) (ca cb : ℕ) (_matched : localSpins A=localSpins B) : ℂ :=
  weights (localSpins A) * ∫ u,conj (jointValue γ A ca u)*jointValue γ B cb u ∂Ω

theorem sewing_integrable (γ : ℝ) (A B : Boundary) (ca cb : ℕ) :
    Integrable (fun u => conj (jointValue γ A ca u)*jointValue γ B cb u) Ω :=
  (((Complex.continuous_conj.comp (joint_cont γ A ca)).mul (joint_cont γ B cb)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

theorem weights_real (s : Spins) : weights s=(↑(∏ i:Fin 4,((s i:ℝ)+1)):ℂ) := by simp [weights]
theorem weights_positive (s : Spins) : 0<∏ i:Fin 4,((s i:ℝ)+1) := by apply Finset.prod_pos;intro i _;positivity

theorem doubled (γ : ℝ) (A : Boundary) (cross : ℕ) :
    sew γ A A cross cross rfl=↑((∏ i:Fin 4,((localSpins A i:ℝ)+1))*∫ u,normSq (jointValue γ A cross u) ∂Ω) := by
  unfold sew
  rw [weights_real,ofReal_mul,←integral_complex_ofReal]
  simp_rw [normSq_eq_conj_mul_self]

theorem doubled_nonnegative (γ : ℝ) (A : Boundary) (cross : ℕ) :
    0≤(sew γ A A cross cross rfl).re := by
  rw [doubled,ofReal_re]
  exact mul_nonneg (weights_positive _).le (integral_nonneg (fun _ => normSq_nonneg _))

#print axioms joint_cont
#print axioms sewing_integrable
#print axioms doubled_nonnegative
end
end LQG.SpinFoam.Edge
