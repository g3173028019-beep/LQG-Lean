import LQG.Geometry.CoherentSecondCoeffBound
import LQG.Geometry.CoherentProjectedSquare

namespace LQG.Geometry.CoherentSecondIntegralError
noncomputable section
open Matrix Finset Complex MeasureTheory
open LQG.Kinematics.Graph
open LQG.Geometry.CoherentGraspTransition (T O)
open LQG.Geometry.CoherentGraspCoeff (T_x T_y T_z O_coord tx ty tz)
open LQG.Geometry.CoherentGraspPairTerm
open LQG.Geometry.CoherentGraspSecondCoeff
open LQG.Geometry.CoherentSecondCoeffBound
open LQG.Geometry.CoherentNormalizedError (entry_cont delta_cont coeff_cont norm_kernel_cast normPacket_pos)
open LQG.Geometry.CoherentProjectedSquare
open LQG.Geometry.CoherentSaddlePhase (base radius kernel_power radius_nonneg)
open LQG.Geometry.CoherentSaddleEnvelope (loss envelope kernel_envelope)
open LQG.Geometry.CoherentFirstMoment (first first_cont first_rate envelope_cont envelope_rate)
open LQG.Geometry.CoherentSaddleRate (cap cap_nonneg)
open LQG.Geometry.CoherentErrorMoment (momentCap momentCap_nonneg)
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentSaddleTwoSided (normSqPacket)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.CoherentTransition (transition)
open LQG.Geometry.SpinParity (index)
open LQG.Kinematics.Graph.SpinDiff (half)
open LQG.SpinFoam LQG.SpinFoam.Edge
open LQG.Continuum.MatrixClass (su2HalfTr continuous_su2HalfTr)

theorem transition_cont (u:Fin 2→ℂ) (A:Matrix (Fin 2) (Fin 2) ℂ) (i:Fin 4) :
    Continuous (fun g:SU2=>transition u (fun j=>(g*dirs i).val j 0) A) := by
  have hv (j:Fin 2) : Continuous (fun g:SU2=>(g*dirs i).val j 0) := (entry_cont j 0).comp (continuous_id.mul continuous_const)
  unfold transition Matrix.mulVec dotProduct
  apply continuous_finsetSum
  intro p _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro q _
  exact continuous_const.mul (hv q)

theorem T_cont (i:Fin 4) (a:Axis) : Continuous (fun g:SU2=>T g i a) := transition_cont _ _ i

theorem U_cont (i:Fin 4) (a b:Axis) : Continuous (fun g:SU2=>U g i a b) := transition_cont _ _ i

theorem O_cont (i:Fin 4) : Continuous (fun g:SU2=>O g i) := by
  have h : (fun g:SU2=>O g i)=fun g:SU2=>transition (fun j=>(dirs i).val j 0) (fun j=>(g*dirs i).val j 0) 1 := by
    funext g
    simp [O,transition,Matrix.one_mulVec,dotProduct,Fin.sum_univ_two,herm,ray]
  rw [h]
  exact transition_cont _ _ i

theorem pairCoeff_cont (n:ℕ) (i:Fin 4) (a b:Axis) : Continuous (fun g:SU2=>pairCoeff n g i a b) := by
  unfold pairCoeff
  exact ((T_cont i a).mul (T_cont i b)).add ((((U_cont i a b).mul (O_cont i)).sub ((T_cont i a).mul (T_cont i b))).div_const _)

theorem coeff2_cont (n:ℕ) : Continuous (coeff2 n) := by
  unfold coeff2
  apply continuous_finsetSum
  intro p _
  apply continuous_finsetSum
  intro q _
  apply continuous_const.mul
  unfold pairTerm
  exact (((pairCoeff_cont n 0 _ _).mul (pairCoeff_cont n 1 _ _)).mul (pairCoeff_cont n 2 _ _)).mul ((O_cont 3).pow 2)

theorem delta2_cont (n:ℕ) : Continuous (delta2 n) := by
  have hb : Continuous (base:SU2→ℂ) := kernel_cont (pairedSpins 1 1) dirs
  unfold delta2
  exact (coeff2_cont n).sub ((continuous_const : Continuous (fun _ : SU2 => (2/27:ℂ)^2)).mul (hb.pow 2))

def secondCap : ℝ := exchangeCap*cap+8*(cap+momentCap)

theorem secondCap_nonneg : 0≤ secondCap := by unfold secondCap;positivity [exchangeCap_nonneg,cap_nonneg,momentCap_nonneg]

theorem delta2_integral_bound {n:ℕ} (hn:0<n) :
    ‖∫g:SU2,delta2 n g*kernel (pairedSpins n n) dirs g ∂H‖≤ secondCap/(n:ℝ)^2 := by
  have hnR:0<(n:ℝ) := by exact_mod_cast hn
  let s:=Real.sqrt (n:ℝ)
  have hs : 0<s := Real.sqrt_pos.mpr hnR
  have hsq : s^2=(n:ℝ) := Real.sq_sqrt hnR.le
  have hsN : s≤ n+2 := by
    apply (sq_le_sq₀ hs.le (by positivity)).mp
    rw [hsq]
    nlinarith only [hnR,sq_nonneg (n:ℝ)]
  have hD : Integrable (fun g:SU2=>delta2 n g*kernel (pairedSpins n n) dirs g) H := ((delta2_cont n).mul (kernel_cont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE : Integrable (fun g:SU2=>envelope n (su2HalfTr g)) H := ((envelope_cont n).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF : Integrable (fun g:SU2=>first n (su2HalfTr g)) H := ((first_cont n).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : (∫g:SU2,‖delta2 n g*kernel (pairedSpins n n) dirs g‖ ∂H)≤∫g:SU2,(exchangeCap/(n+2:ℝ))*envelope n (su2HalfTr g)+8*first n (su2HalfTr g) ∂H := by
    apply integral_mono hD.norm ((hE.const_mul _).add (hF.const_mul _))
    intro g
    change ‖delta2 n g*kernel (pairedSpins n n) dirs g‖ ≤ (exchangeCap/(n+2:ℝ))*envelope n (su2HalfTr g)+8*first n (su2HalfTr g)
    rw [norm_mul]
    have h:=mul_le_mul (total_bound n g) (kernel_envelope n g) (norm_nonneg _) (by positivity [exchangeCap_nonneg,radius_nonneg g])
    simpa only [first,envelope,loss,radius,add_mul,mul_assoc] using h
  calc
    _ ≤ ∫g:SU2,‖delta2 n g*kernel (pairedSpins n n) dirs g‖ ∂H := norm_integral_le_integral_norm _
    _ ≤ _ := hsum
    _ = (exchangeCap/(n+2:ℝ))*(∫g:SU2,envelope n (su2HalfTr g) ∂H)+8*(∫g:SU2,first n (su2HalfTr g) ∂H) := by rw [integral_add (hE.const_mul _) (hF.const_mul _),integral_const_mul,integral_const_mul]
    _ ≤ (exchangeCap/(n+2:ℝ))*(cap/s^3)+8*((cap+momentCap)/(n:ℝ)^2) := add_le_add (mul_le_mul_of_nonneg_left (envelope_rate hn) (by positivity [exchangeCap_nonneg])) (mul_le_mul_of_nonneg_left (first_rate hn) (by norm_num))
    _ ≤ (exchangeCap/s)*(cap/s^3)+8*((cap+momentCap)/(n:ℝ)^2) := add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left exchangeCap_nonneg hs hsN) (show 0 ≤ cap/s^3 by positivity [cap_nonneg])) le_rfl
    _ = _ := by unfold secondCap;rw [←hsq];field_simp [hs.ne'] <;> ring

theorem delta2_kernel_identity (n:ℕ) :
    (∫g:SU2,delta2 n g*kernel (pairedSpins n n) dirs g ∂H)=
      (∫g:SU2,coeff2 n g*kernel (pairedSpins n n) dirs g ∂H)-(2/27:ℂ)^2*(normSqPacket (n+2):ℂ) := by
  have hA : Integrable (fun g:SU2=>coeff2 n g*kernel (pairedSpins n n) dirs g) H := ((coeff2_cont n).mul (kernel_cont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB : Integrable (kernel (pairedSpins (n+2) (n+2)) dirs) H := (kernel_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (g:SU2) : delta2 n g*kernel (pairedSpins n n) dirs g=coeff2 n g*kernel (pairedSpins n n) dirs g-(2/27:ℂ)^2*kernel (pairedSpins (n+2) (n+2)) dirs g := by unfold delta2;rw [kernel_power,kernel_power,pow_add];ring
  simp_rw [h]
  rw [integral_sub hA (hB.const_mul _),integral_const_mul,←norm_kernel_cast]

theorem reduced2_error (n:ℕ) : reduced2 (n+2)-(2/27:ℂ)^2=(∫g:SU2,delta2 n g*kernel (pairedSpins n n) dirs g ∂H)/(normSqPacket (n+2):ℂ) := by
  rw [normalized_square_integral,delta2_kernel_identity]
  have hP : (normSqPacket (n+2):ℂ)≠0 := by exact_mod_cast (normPacket_pos (n+2)).ne'
  field_simp [hP]

#print axioms delta2_integral_bound
#print axioms reduced2_error
end
end LQG.Geometry.CoherentSecondIntegralError
