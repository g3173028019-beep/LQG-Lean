import LQG.Geometry.GeneralCoherentPolynomial
import LQG.Geometry.GeneralCoherentSecondBound

/-! Factorization of the second moment for an invariant Hermitian sum of
distinct-leg tensor monomials. On each leg the ordered product retains the
same-slot exchange contribution until its finite-spin bound has been used. -/
namespace LQG.Geometry.GeneralCoherentSquareLimit
noncomputable section
open Matrix Finset Complex Filter
open scoped Topology
open LQG.Kinematics.Graph
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.GeneralCoherentHaar (coherent kernel)
open LQG.Geometry.GeneralCoherentEnvelope (equalSpins base FrameLower Closed)
open LQG.Geometry.GeneralCoherentInsertions (normalizedMonomial)
open LQG.Geometry.GeneralCoherentCoefficientBound (classicalCoeff)
open LQG.Geometry.GeneralCoherentSecondInsertions (pairCoeff insert_two)
open LQG.Geometry.GeneralCoherentSecondBound (pair_error pair_cont cardCap cardCap_nonneg)
open LQG.Geometry.GeneralCoherentPolynomial (polynomial classical)
open LQG.Geometry.CoherentGraspTransition (readPair)
open LQG.Geometry.CoherentSaddlePhase (radius radius_nonneg)
open LQG.Geometry.GeneralCoherentReadout (normalized_insert reading ratio)
open LQG.Geometry.GeneralCoherentMomentTransfer (ratio_limit eventual_ratio_rate)
variable {ι α:Type} [Fintype ι] [DecidableEq ι] [Fintype α]

def squareCoeff (u:ι→SU2) (a:α→ι→Option Axis) (w:α→ℂ) (n:ℕ) (g:SU2) :=
  ∑x,∑y,w x*w y*pairCoeff n u (a x) (a y) g

def sumWeight (w:α→ℂ) : ℝ := ∑x,∑y,‖w x*w y‖

theorem weight_nonneg (w:α→ℂ) : 0≤sumWeight w := by unfold sumWeight;positivity

theorem square_cont (u:ι→SU2) (a:α→ι→Option Axis) (w:α→ℂ) (n:ℕ) :
    Continuous (squareCoeff u a w n) := by
  unfold squareCoeff
  exact continuous_finsetSum _ (fun x _=>continuous_finsetSum _
    (fun y _=>continuous_const.mul (pair_cont n u (a x) (a y))))

theorem square_insert (n:ℕ) (u:ι→SU2) (a:α→ι→Option Axis) (w:α→ℂ) (g:SU2) :
    readPair (coherent (equalSpins (n+2)) u) (coherent (equalSpins (n+2)) (fun i=>g*u i))
      (polynomial (n+2) a w*polynomial (n+2) a w)=squareCoeff u a w n g*kernel (equalSpins n) u g := by
  let v:=coherent (equalSpins (n+2)) u
  let z:=coherent (equalSpins (n+2)) (fun i=>g*u i)
  change readPair v z _=_
  have hs (A:α→Mat (SpinBasis (equalSpins (ι:=ι) (n+2)))) :
      readPair v z (∑x,A x)=∑x,readPair v z (A x) := by simp only [readPair,sum_mulVec,dotProduct_sum]
  have hm (c:ℂ) (A:Mat (SpinBasis (equalSpins (ι:=ι) (n+2)))) :
      readPair v z (c • A)=c*readPair v z A := by simp only [readPair,smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hi (x y:α) : readPair v z (normalizedMonomial (n+2) (a x)*normalizedMonomial (n+2) (a y))=
      pairCoeff n u (a x) (a y) g*kernel (equalSpins n) u g := insert_two n u (a x) (a y) g
  unfold polynomial
  rw [Finset.sum_mul_sum]
  simp_rw [hs,smul_mul_smul_comm,hm,hi]
  unfold squareCoeff
  simp only [Finset.sum_mul]
  apply sum_congr rfl;intro x _
  apply sum_congr rfl;intro y _
  ring

theorem square_error (n:ℕ) (u:ι→SU2) (a:α→ι→Option Axis) (w:α→ℂ) (g:SU2) :
    ‖squareCoeff u a w n g-(classical u a w)^2*(base u g)^2‖≤
      (sumWeight w*(24*cardCap ι))/(n+2:ℝ)+sumWeight w*(20*cardCap ι)*radius g := by
  have he:squareCoeff u a w n g-(classical u a w)^2*(base u g)^2=
      ∑x,∑y,w x*w y*(pairCoeff n u (a x) (a y) g-classicalCoeff u (a x)*classicalCoeff u (a y)*(base u g)^2) := by
    unfold squareCoeff classical
    rw [pow_two,Finset.sum_mul_sum]
    simp only [Finset.sum_mul,←sum_sub_distrib]
    apply sum_congr rfl;intro x _
    apply sum_congr rfl;intro y _
    ring
  rw [he]
  let E:ℝ:=(24*cardCap ι)/(n+2:ℝ)+(20*cardCap ι)*radius g
  calc
    _≤∑x,∑y,‖w x*w y*(pairCoeff n u (a x) (a y) g-classicalCoeff u (a x)*classicalCoeff u (a y)*(base u g)^2)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum (fun _ _=>norm_sum_le _ _))
    _≤∑x,∑y,‖w x*w y‖*E := by
      apply sum_le_sum;intro x _
      apply sum_le_sum;intro y _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (pair_error n u (a x) (a y) g) (norm_nonneg _)
    _ = _ := by simp only [←Finset.sum_mul];unfold sumWeight E;ring

theorem square_limit (u:ι→SU2) (he:Even (Fintype.card ι)) (hc:Closed u)
    {γ:ℝ} (hg:0<γ) (hf:FrameLower u γ) (a:α→ι→Option Axis) (w:α→ℂ)
    (hH:∀n:ℕ,0<n→(polynomial n a w)ᴴ=polynomial n a w)
    (hG:∀n:ℕ,0<n→∀v,gauss (geomLegs (equalSpins n)) v→gauss (geomLegs (equalSpins n)) (polynomial n a w*ᵥv)) :
    Tendsto (fun n:ℕ=>reading u (n+2) (polynomial (n+2) a w*polynomial (n+2) a w))
      atTop (𝓝 ((classical u a w)^2)) := by
  let C:=sumWeight w*(24*cardCap ι)
  let D:=sumWeight w*(20*cardCap ι)
  have hC:0≤C := by dsimp [C];positivity [weight_nonneg w,cardCap_nonneg ι]
  have hD:0≤D := by dsimp [D];positivity [weight_nonneg w,cardCap_nonneg ι]
  have hE(n:ℕ) (g:SU2):‖squareCoeff u a w n g-(classical u a w)^2*(base u g)^2‖≤
      C/(n+(2:ℕ):ℝ)+D*radius g := by simpa [C,D] using square_error n u a w g
  have h:=ratio_limit u he hc hg hf 2 (by norm_num) (squareCoeff u a w) (square_cont u a w) _ hC hD hE
  obtain ⟨N,hN⟩:=eventual_ratio_rate u he hc hg hf 2 (by norm_num) (squareCoeff u a w) (square_cont u a w) _ hC hD hE
  apply h.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hp:0<n+2 := by omega
  have hH':(polynomial (n+2) a w*polynomial (n+2) a w)ᴴ=polynomial (n+2) a w*polynomial (n+2) a w := by
    rw [conjTranspose_mul,hH _ hp]
  have hG' (v:SpinBasis (equalSpins (ι:=ι) (n+2))→ℂ) (hv:gauss (geomLegs (equalSpins (n+2))) v) :
      gauss (geomLegs (equalSpins (n+2))) ((polynomial (n+2) a w*polynomial (n+2) a w)*ᵥv) := by
    rw [←mulVec_mulVec]
    exact hG _ hp _ (hG _ hp v hv)
  exact (normalized_insert u (hN n hn).1 _ hH' hG' _ (square_insert n u a w)).symm
#print axioms square_insert
#print axioms square_error
#print axioms square_limit
end
end LQG.Geometry.GeneralCoherentSquareLimit
