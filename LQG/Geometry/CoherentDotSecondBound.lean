import LQG.Geometry.CoherentDotFirstBound
import LQG.Geometry.CoherentSecondCoeffBound

namespace LQG.Geometry.CoherentDotSecondBound
noncomputable section
open Matrix Finset Complex
open LQG.Kinematics.Graph
open LQG.Geometry.CoherentPairTransitions (rest complement)
open LQG.Geometry.CoherentDotCoefficients
open LQG.Geometry.CoherentDotFirstBound
open LQG.Geometry.CoherentGraspTransition (T O)
open LQG.Geometry.CoherentGraspPairTerm (pairCoeff)
open LQG.Geometry.CoherentFundamentalBounds
open LQG.Geometry.CoherentSecondCoeffBound (base_norm_le_one)
open LQG.Geometry.CoherentGraspBound (radius_le_one)
open LQG.Geometry.CoherentSaddlePhase (base radius radius_nonneg)
open LQG.Geometry.PauliGrasp (Axis)

theorem rest_card (i j:Fin 4) (hij:i≠j) : (rest i j).card=2 := by
  unfold rest
  rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,mem_univ j⟩),card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

theorem complement_bound (g:SU2) (i j:Fin 4) (hij:i≠j) : ‖complement g i j‖≤4 := by
  unfold complement
  rw [Complex.norm_prod]
  calc
    _≤∏ _l∈rest i j,(2:ℝ) := Finset.prod_le_prod₀ (fun l _=>norm_nonneg _) (fun l _=>O_bound g l)
    _=_ := by rw [prod_const,rest_card _ _ hij];norm_num

theorem secondTerm_diff (n:ℕ) (g:SU2) (i j:Fin 4) (hij:i≠j) (a b:Axis) :
    ‖secondTerm n g i j a b-firstTerm g i j a*firstTerm g i j b‖≤(16*2*48*32:ℝ)/(n+2:ℝ) := by
  let x:=pairCoeff n g i a b
  let y:=pairCoeff n g j a b
  let x':=T g i a*T g i b
  let y':=T g j a*T g j b
  let E:=32/(n+2:ℝ)
  have hx : ‖x‖≤48 := pair_norm_bound _ _ _ _ _
  have hy : ‖y‖≤48 := pair_norm_bound _ _ _ _ _
  have hx': ‖x'‖≤48 := by unfold x';rw [norm_mul];exact (mul_le_mul (T_bound _ _ _) (T_bound _ _ _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have dx : ‖x-x'‖≤ E := pair_diff_bound _ _ _ _ _
  have dy : ‖y-y'‖≤ E := pair_diff_bound _ _ _ _ _
  have hxy : ‖x*y-x'*y'‖≤2*48*E := by
    have h : x*y-x'*y'=(x-x')*y+x'*(y-y') := by ring
    rw [h]
    calc
      _≤‖(x-x')*y‖+‖x'*(y-y')‖ := norm_add_le _ _
      _≤ E*48+48*E := by simp only [norm_mul];exact add_le_add (mul_le_mul dx hy (norm_nonneg _) (by positivity)) (mul_le_mul hx' dy (norm_nonneg _) (by norm_num))
      _=_ := by ring
  have he : secondTerm n g i j a b-firstTerm g i j a*firstTerm g i j b=(x*y-x'*y')*(complement g i j)^2 := by unfold secondTerm firstTerm x y x' y';ring
  rw [he,norm_mul,norm_pow]
  have hc := pow_le_pow_left₀ (norm_nonneg _) (complement_bound g i j hij) 2
  have hh : ‖complement g i j‖^2≤16 := by norm_num at hc;exact hc
  calc
    _≤(2*48*E)*16 := mul_le_mul hxy hh (sq_nonneg _) (by positivity)
    _=_ := by unfold E;ring

def exchangeConstant : ℝ := 9*(16*2*48*32)

theorem exchangeConstant_nonneg : 0≤ exchangeConstant := by unfold exchangeConstant;norm_num

theorem second_exchange (n:ℕ) (g:SU2) (i j:Fin 4) (hij:i≠j) :
    ‖secondCoeff n g i j-(firstCoeff g i j)^2‖≤ exchangeConstant/(n+2:ℝ) := by
  have he : secondCoeff n g i j-(firstCoeff g i j)^2=∑a:Fin 3,∑b:Fin 3,(secondTerm n g i j (ax a) (ax b)-firstTerm g i j (ax a)*firstTerm g i j (ax b)) := by
    rw [secondCoeff,firstCoeff_square];simp only [Finset.sum_sub_distrib]
  rw [he]
  calc
    _≤∑a:Fin 3,‖∑b:Fin 3,(secondTerm n g i j (ax a) (ax b)-firstTerm g i j (ax a)*firstTerm g i j (ax b))‖ := norm_sum_le _ _
    _≤∑a:Fin 3,∑b:Fin 3,‖secondTerm n g i j (ax a) (ax b)-firstTerm g i j (ax a)*firstTerm g i j (ax b)‖ := sum_le_sum (fun _ _=>norm_sum_le _ _)
    _≤∑_a:Fin 3,∑_b:Fin 3,(16*2*48*32:ℝ)/(n+2:ℝ) := sum_le_sum (fun a _=>sum_le_sum (fun b _=>secondTerm_diff n g i j hij (ax a) (ax b)))
    _=_ := by simp [exchangeConstant,nsmul_eq_mul];ring

theorem firstCoeff_norm (g:SU2) (i j:Fin 4) (hij:i≠j) : ‖firstCoeff g i j‖≤3073 := by
  have he : firstCoeff g i j=firstDelta g i j+(classicalDot i j:ℂ)*base g := by unfold firstDelta;ring
  have hLam : ‖(classicalDot i j:ℂ)*base g‖≤1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa using mul_le_mul (classicalDot_abs i j) (base_norm_le_one g) (norm_nonneg _) (by norm_num:(0:ℝ)≤1)
  rw [he]
  exact (norm_add_le _ _).trans (by linarith only [first_delta_bound g i j hij,radius_le_one g,hLam])

def mainConstant : ℝ := 3072*3074

theorem mainConstant_nonneg : 0≤ mainConstant := by unfold mainConstant;norm_num

theorem square_main_bound (g:SU2) (i j:Fin 4) (hij:i≠j) : ‖(firstCoeff g i j)^2-(classicalDot i j:ℂ)^2*(base g)^2‖≤ mainConstant*radius g := by
  have hLam : ‖(classicalDot i j:ℂ)*base g‖≤1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa using mul_le_mul (classicalDot_abs i j) (base_norm_le_one g) (norm_nonneg _) (by norm_num:(0:ℝ)≤1)
  have hsum : ‖firstCoeff g i j+(classicalDot i j:ℂ)*base g‖≤3074 := (norm_add_le _ _).trans (by linarith only [firstCoeff_norm g i j hij,hLam])
  have he : (firstCoeff g i j)^2-(classicalDot i j:ℂ)^2*(base g)^2=firstDelta g i j*(firstCoeff g i j+(classicalDot i j:ℂ)*base g) := by unfold firstDelta;ring
  rw [he,norm_mul]
  calc
    _≤(3072*radius g)*3074 := mul_le_mul (first_delta_bound g i j hij) hsum (norm_nonneg _) (by positivity [radius_nonneg g])
    _=_ := by unfold mainConstant;ring

def secondDelta (n:ℕ) (g:SU2) (i j:Fin 4) : ℂ := secondCoeff n g i j-(classicalDot i j:ℂ)^2*(base g)^2

theorem second_delta_bound (n:ℕ) (g:SU2) (i j:Fin 4) (hij:i≠j) : ‖secondDelta n g i j‖≤ exchangeConstant/(n+2:ℝ)+mainConstant*radius g := by
  have he : secondDelta n g i j=(secondCoeff n g i j-(firstCoeff g i j)^2)+((firstCoeff g i j)^2-(classicalDot i j:ℂ)^2*(base g)^2) := by unfold secondDelta;ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (second_exchange n g i j hij) (square_main_bound g i j hij))

#print axioms complement_bound
#print axioms second_exchange
#print axioms second_delta_bound
end
end LQG.Geometry.CoherentDotSecondBound
