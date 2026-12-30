import LQG.Geometry.CoherentDotCenterBounds
import LQG.Geometry.CoherentDotCoefficients

namespace LQG.Geometry.CoherentDotFirstBound
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph
open LQG.Geometry.CoherentGraspTransition (T O)
open LQG.Geometry.CoherentPairTransitions (rest rest_prod complement)
open LQG.Geometry.CoherentDotCoefficients
open LQG.Geometry.CoherentDotCenterBounds
open LQG.Geometry.CoherentFundamentalBounds (T_bound O_bound)
open LQG.Geometry.CoherentSecondCoeffBound (base_norm_le_one)
open LQG.Geometry.CoherentSaddleEnvelope LQG.Geometry.CoherentSaddlePhase
open LQG.Geometry.CoherentGraspBound (radius_le_one)
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentGraspReadout (axisCoord)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Continuum.MatrixClass (su2HalfTr)

def classicalDot (i j:Fin 4) : ℝ := ∑a:Fin 3,μ i (ax a)*μ j (ax a)

theorem classicalDot_gram (i j:Fin 4) : classicalDot i j=(normal i ⬝ᵥnormal j)/4 := by
  unfold classicalDot μ dotProduct
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  simp [ax,axisCoord] <;> ring

theorem classicalDot_exact (i j:Fin 4) (hij:i≠j) : classicalDot i j=if i.val+j.val=3 then -7/36 else -1/36 := by
  rw [classicalDot_gram,gram_exact,if_neg hij]
  split_ifs <;> ring

theorem classicalDot_abs (i j:Fin 4) : |classicalDot i j|≤1 := by
  rw [classicalDot_gram,gram_exact]
  split_ifs <;> norm_num

def wt (g:SU2) (i j:Fin 4) (a:Axis) (l:Fin 4) : ℂ := if l=i then T g i a else if l=j then T g j a else O g l

def rt (i j:Fin 4) (a:Axis) (l:Fin 4) : ℂ := if l=i then (μ i a:ℂ) else if l=j then (μ j a:ℂ) else 1

theorem wt_prod (g:SU2) (i j:Fin 4) (hij:i≠j) (a:Axis) : (∏l,wt g i j a l)=firstTerm g i j a := by
  rw [rest_prod i j hij]
  have h : (∏l∈rest i j,wt g i j a l)=complement g i j := by
    unfold complement
    apply prod_congr rfl
    intro l hl
    have hl':l∈(univ.erase i).erase j:=hl
    simp [wt,(mem_erase.mp hl').1,(mem_erase.mp (mem_erase.mp hl').2).1]
  rw [h]
  simp [wt,hij.symm,firstTerm]

theorem rt_prod (i j:Fin 4) (hij:i≠j) (a:Axis) : (∏l,rt i j a l)=(μ i a:ℂ)*(μ j a:ℂ) := by
  rw [rest_prod i j hij]
  have h : (∏l∈rest i j,rt i j a l)=1 := by
    apply prod_eq_one
    intro l hl
    have hl':l∈(univ.erase i).erase j:=hl
    simp [rt,(mem_erase.mp hl').1,(mem_erase.mp (mem_erase.mp hl').2).1]
  rw [h]
  simp [rt,hij.symm]

theorem halfTr_norm (g:SU2) : ‖(su2HalfTr g:ℂ)‖≤1 := by rw [Complex.norm_real,Real.norm_eq_abs];exact (coordinates_bound g).1

theorem wt_bound (g:SU2) (i j:Fin 4) (a:Axis) (l:Fin 4) : ‖wt g i j a l‖≤4 := by
  unfold wt
  split_ifs
  · exact T_bound _ _ _
  · exact T_bound _ _ _
  · exact (O_bound g l).trans (by norm_num)

theorem rt_bound (i j:Fin 4) (a:Axis) (l:Fin 4) : ‖rt i j a l‖≤1 := by
  unfold rt
  split_ifs
  · rw [Complex.norm_real,Real.norm_eq_abs];exact μ_abs _ _
  · rw [Complex.norm_real,Real.norm_eq_abs];exact μ_abs _ _
  · simp

theorem wt_diff (g:SU2) (i j:Fin 4) (a:Axis) (l:Fin 4) : ‖wt g i j a l-(su2HalfTr g:ℂ)*rt i j a l‖≤3*radius g := by
  unfold wt rt
  split_ifs
  · exact T_center _ _ _
  · exact T_center _ _ _
  · simpa only [mul_one] using O_center g l

theorem firstTerm_bound (g:SU2) (i j:Fin 4) (hij:i≠j) (a:Axis) :
    ‖firstTerm g i j a-(su2HalfTr g:ℂ)^4*((μ i a:ℂ)*(μ j a:ℂ))‖≤768*radius g := by
  have hb (l:Fin 4) : ‖(su2HalfTr g:ℂ)*rt i j a l‖≤4 := by
    rw [norm_mul]
    exact (mul_le_mul (halfTr_norm g) (rt_bound i j a l) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h := four_product_diff (wt g i j a) (fun l=>(su2HalfTr g:ℂ)*rt i j a l) (M:=4) (E:=3*radius g) (by norm_num) (by positivity [radius_nonneg g]) (wt_bound g i j a) hb (wt_diff g i j a)
  rw [wt_prod g i j hij a,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,rt_prod i j hij a] at h
  linarith only [h]

theorem base_center (g:SU2) : ‖base g-(su2HalfTr g:ℂ)^4‖≤768*radius g := by
  have h := four_product_diff (O g) (fun _=>(su2HalfTr g:ℂ)) (M:=4) (E:=3*radius g) (by norm_num) (by positivity [radius_nonneg g]) (fun l=>(O_bound g l).trans (by norm_num)) (fun _=>(halfTr_norm g).trans (by norm_num)) (O_center g)
  have hb : base g=∏l:Fin 4,O g l := by
    unfold base
    rw [kernel_overlap]
    have h1 (l:Fin 4):pairedSpins 1 1 l=1:=by fin_cases l <;> rfl
    simp_rw [h1,pow_one]
    rfl
  rw [←hb,prod_const,card_univ,Fintype.card_fin] at h
  linarith only [h]

def firstDelta (g:SU2) (i j:Fin 4) : ℂ := firstCoeff g i j-(classicalDot i j:ℂ)*base g

theorem first_delta_bound (g:SU2) (i j:Fin 4) (hij:i≠j) : ‖firstDelta g i j‖≤3072*radius g := by
  have hC : (classicalDot i j:ℂ)=∑a:Fin 3,(μ i (ax a):ℂ)*(μ j (ax a):ℂ) := by unfold classicalDot;push_cast;rfl
  have he : firstDelta g i j=(∑a:Fin 3,(firstTerm g i j (ax a)-(su2HalfTr g:ℂ)^4*((μ i (ax a):ℂ)*(μ j (ax a):ℂ))))+(classicalDot i j:ℂ)*((su2HalfTr g:ℂ)^4-base g) := by
    unfold firstDelta firstCoeff
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←hC]
    ring
  have hb : ‖(su2HalfTr g:ℂ)^4-base g‖≤768*radius g := by rw [norm_sub_rev];exact base_center g
  have hLam : ‖(classicalDot i j:ℂ)‖≤1 := by rw [Complex.norm_real,Real.norm_eq_abs];exact classicalDot_abs i j
  rw [he]
  calc
    _≤‖∑a:Fin 3,(firstTerm g i j (ax a)-(su2HalfTr g:ℂ)^4*((μ i (ax a):ℂ)*(μ j (ax a):ℂ)))‖+‖(classicalDot i j:ℂ)*((su2HalfTr g:ℂ)^4-base g)‖ := norm_add_le _ _
    _≤(∑_a:Fin 3,768*radius g)+1*(768*radius g) := by
      apply add_le_add
      · apply (norm_sum_le _ _).trans;apply sum_le_sum;intro a _;exact firstTerm_bound g i j hij (ax a)
      · rw [norm_mul];exact mul_le_mul hLam hb (norm_nonneg _) (by norm_num)
    _=_ := by simp [nsmul_eq_mul];ring

#print axioms classicalDot_exact
#print axioms first_delta_bound
end
end LQG.Geometry.CoherentDotFirstBound
