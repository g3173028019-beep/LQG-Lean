import LQG.Kinematics.GaussFluxWard
import LQG.Continuum.MatrixWeyl
/-! Schur evaluation of the translated Wilson character and the magnetic
weights for arbitrary internal axes, independent of an Euler gauge choice. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Probe
open MeasureTheory Spin SpinAxis LQG.Continuum.MatrixClass
set_option backward.isDefEq.respectTransparency false
theorem traced (j:ℕ) (p q:I j) :
    (∫g:SU2,D j g p q*star (character j g) ∂H)=if p=q then (j+1:ℂ)⁻¹ else 0 := by
  have val (g:SU2):D j g p q*star (character j g)=∑k:I j,D j g p q*star (D j g k k):=by
    simp [character,Matrix.trace,star_sum,Finset.mul_sum]
  simp_rw [val]
  rw [integral_finsetSum (f:=fun k:I j=>fun g:SU2=>D j g p q*star (D j g k k)) Finset.univ
     (fun k _=>(((Dc j).matrix_elem p q).mul ((Dc j).matrix_elem k k).star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  change (∑k:I j,moment p q k k)=_;simp_rw [schur_same]
  by_cases pq:p=q
  · subst q;simp
  · rw [if_neg pq];apply Finset.sum_eq_zero;intro k _
    exact if_neg (fun ⟨a,b⟩=>pq (a.trans b.symm))
theorem kernel (j:ℕ) (h:SU2) :
    (∫g:SU2,character j (h*g)*star (character j g) ∂H)=character j h/(j+1:ℂ) := by
  let F(i k:I j)(g:SU2):=D j h i k*(D j g k i*star (character j g))
  have c(i k:I j):Continuous (F i k):=continuous_const.mul (((Dc j).matrix_elem k i).mul (character_continuous j).star)
  have v(g:SU2):character j (h*g)*star (character j g)=∑i:I j,∑k:I j,F i k g:=by
    simp [character,Dmul,Matrix.trace,Matrix.mul_apply,Finset.sum_mul,F,mul_assoc]
  simp_rw [v]
  rw [integral_finsetSum (f:=fun i:I j=>fun g:SU2=>∑k:I j,F i k g) Finset.univ
    (fun i _=>(continuous_finsetSum _ (fun k _=>c i k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have inner (i:I j):(∫g:SU2,(∑k:I j,F i k g) ∂H)=D j h i i*(j+1:ℂ)⁻¹:=by
    rw [integral_finsetSum (f:=fun k:I j=>F i k) Finset.univ (fun k _=>(c i k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [F,integral_const_mul,traced,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [inner];simp [character,Matrix.trace,Finset.sum_mul,div_eq_mul_inv]

theorem magnetic_sum (j:ℕ) (d:Direction) (t:ℝ) :
    character j (curve d t)=∑k:I j,Flux.oscillator (PW.magneticWeight j k) t := by
  have he:su2HalfTr (curve d t)=su2HalfTr (torusExp (t/2)):=by rw [su2HalfTr_torusExp];rfl
  rw [su2Spin_character_eq_U,he,←su2Spin_character_eq_U,su2Spin_character_torusExp]
  apply Finset.sum_congr rfl;intro k _;unfold PW.magneticWeight Flux.oscillator;congr 1;push_cast;ring
#print axioms kernel
#print axioms magnetic_sum
end LQG.Kinematics.Graph.PL.Surface.Probe
