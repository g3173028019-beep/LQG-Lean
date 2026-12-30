import LQG.Geometry.CoherentFirstMoment
import LQG.Geometry.CoherentGraspBound
import LQG.Geometry.CoherentProjectedIntegral
import LQG.Geometry.CoherentSaddleTwoSided
import LQG.Geometry.CoherentAreaScale

namespace LQG.Geometry.CoherentNormalizedError
noncomputable section
open Matrix MeasureTheory Complex
open LQG.Kinematics.Graph LQG.SpinFoam.Edge
open LQG.Geometry.CoherentGraspTransition LQG.Geometry.CoherentGraspCoeff LQG.Geometry.CoherentGraspBound
open LQG.Geometry.CoherentSaddleEnvelope LQG.Geometry.CoherentSaddlePhase
open LQG.Geometry.CoherentHaarNorm LQG.Geometry.NondegenerateCoherentTetra
open LQG.Geometry.CoherentProjectedIntegral LQG.Geometry.CoherentSaddleTwoSided
open LQG.Geometry.CoherentFirstMoment (first first_cont first_rate)
open LQG.Geometry.CoherentSaddleRate (cap)
open LQG.Geometry.CoherentErrorMoment (momentCap)
open LQG.Geometry.CoherentAreaScale (normalized weight rawPacket norm_pos raw_norm_real)
open LQG.Continuum.MatrixClass (su2HalfTr continuous_su2HalfTr)

theorem entry_cont (i j:Fin 2) : Continuous (fun g:SU2=>g.val i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem x_cont : Continuous xCoord := Complex.continuous_im.comp (entry_cont 0 1)
theorem y_cont : Continuous yCoord := Complex.continuous_re.comp (entry_cont 0 1)
theorem z_cont : Continuous zCoord := Complex.continuous_im.comp (entry_cont 0 0)

private theorem continuous_complex_pair {G : Type} [TopologicalSpace G]
    (f h : G → ℝ) (hf : Continuous f) (hh : Continuous h) :
    Continuous (fun x => (f x : ℂ) + Complex.I * (h x : ℂ)) := by
  exact (Complex.continuous_ofReal.comp hf).add ((continuous_const : Continuous (fun _ : G => Complex.I)).mul (Complex.continuous_ofReal.comp hh))

theorem coeff_cont : Continuous coeff := by
  have hr : Continuous (fun g:SU2=>(coeff g).re) := by
    simp_rw [coeff_real]
    exact continuous_const.add (((continuous_const.mul x_cont).mul y_cont |>.sub ((continuous_const.mul x_cont).mul z_cont) |>.sub ((continuous_const.mul y_cont).mul z_cont)).div_const _)
  have hi : Continuous (fun g:SU2=>(coeff g).im) := by
    simp_rw [coeff_imag]
    exact (continuous_su2HalfTr.mul (((continuous_const.mul x_cont).add (continuous_const.mul y_cont)).sub (continuous_const.mul z_cont))).div_const _
  have h : coeff=fun g=>((coeff g).re:ℂ)+Complex.I*((coeff g).im:ℂ) := by funext g;apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  rw [h]
  exact continuous_complex_pair (fun g : SU2 => (coeff g).re) (fun g : SU2 => (coeff g).im) hr hi

theorem delta_cont : Continuous delta := by
  have hb : Continuous (base : SU2→ℂ) := kernel_cont (pairedSpins 1 1) dirs
  unfold delta
  exact coeff_cont.sub ((continuous_const : Continuous (fun _ : SU2 => (2/27:ℂ))).mul hb)

theorem delta_kernel_integrable (n:ℕ) : Integrable (fun g:SU2=>delta g*kernel (pairedSpins n n) dirs g) H :=
  by
  have hK : Continuous (kernel (pairedSpins n n) dirs) := kernel_cont _ _
  exact (delta_cont.mul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem delta_integral_bound {n:ℕ} (hn:0<n) :
    ‖∫g:SU2,delta g*kernel (pairedSpins n n) dirs g ∂H‖≤2*((cap+momentCap)/(n:ℝ)^2) := by
  have hF : Integrable (fun g:SU2=>first n (su2HalfTr g)) H := ((first_cont n).comp continuous_su2HalfTr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫g:SU2,‖delta g*kernel (pairedSpins n n) dirs g‖ ∂H := norm_integral_le_integral_norm _
    _ ≤ ∫g:SU2,2*first n (su2HalfTr g) ∂H := by
      apply integral_mono (delta_kernel_integrable n).norm (hF.const_mul _)
      intro g
      change ‖delta g*kernel (pairedSpins n n) dirs g‖ ≤ 2*first n (su2HalfTr g)
      rw [norm_mul]
      change _ ≤ 2*(radius g*Real.exp (-(10/9)*(n:ℝ)*loss g))
      rw [←mul_assoc]
      exact mul_le_mul (delta_bound g) (kernel_envelope n g) (norm_nonneg _) (mul_nonneg (by norm_num) (radius_nonneg g))
    _ = 2*(∫g:SU2,first n (su2HalfTr g) ∂H) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (first_rate hn) (by norm_num)

def normRead (n:ℕ) : ℂ := star (normalized n) ⬝ᵥ(Q n*ᵥnormalized n)
def reduced (n:ℕ) : ℂ := normRead n/(n:ℂ)^3

theorem normPacket_pos (n:ℕ) : 0<normSqPacket n := norm_pos n

theorem normRead_eq (n:ℕ) : normRead n=measured n/(normSqPacket n:ℂ) := by
  have hr : star (CoherentAreaScale.weight n)=CoherentAreaScale.weight n := by simp [CoherentAreaScale.weight]
  have hwR : ((Real.sqrt (normSqPacket n))⁻¹)^2=(normSqPacket n)⁻¹ := by rw [inv_pow,Real.sq_sqrt (normPacket_pos n).le]
  have hw : CoherentAreaScale.weight n*CoherentAreaScale.weight n=(normSqPacket n:ℂ)⁻¹ := by
    change ((↑((Real.sqrt (normSqPacket n))⁻¹:ℝ):ℂ)*↑((Real.sqrt (normSqPacket n))⁻¹:ℝ))=_
    rw [←Complex.ofReal_mul,←pow_two,hwR,Complex.ofReal_inv]
  unfold normRead
  rw [normalized,star_smul,hr,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change CoherentAreaScale.weight n*(CoherentAreaScale.weight n*measured n)=_
  rw [←mul_assoc,hw,div_eq_mul_inv,mul_comm]

theorem reduced_integral (n:ℕ) : reduced (n+1)=(∫g:SU2,coeff g*kernel (pairedSpins n n) dirs g ∂H)/(normSqPacket (n+1):ℂ) := by
  have hn : (n+1:ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have hP : (normSqPacket (n+1):ℂ)≠0 := by exact_mod_cast (normPacket_pos (n+1)).ne'
  rw [reduced,normRead_eq,projected_grasp_integral]
  push_cast
  field_simp [hn,hP]

theorem norm_kernel_cast (n:ℕ) : (normSqPacket n:ℂ)=∫g:SU2,kernel (pairedSpins n n) dirs g ∂H := by
  rw [←packet_norm_kernel]
  exact (raw_norm_real n).symm

theorem delta_kernel_identity (n:ℕ) :
    (∫g:SU2,delta g*kernel (pairedSpins n n) dirs g ∂H)=
      (∫g:SU2,coeff g*kernel (pairedSpins n n) dirs g ∂H)-(2/27:ℂ)*(normSqPacket (n+1):ℂ) := by
  have hA : Integrable (fun g:SU2=>coeff g*kernel (pairedSpins n n) dirs g) H := (coeff_cont.mul (kernel_cont _ _)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB : Integrable (kernel (pairedSpins (n+1) (n+1)) dirs) H := (kernel_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (g:SU2) : delta g*kernel (pairedSpins n n) dirs g=coeff g*kernel (pairedSpins n n) dirs g-(2/27:ℂ)*kernel (pairedSpins (n+1) (n+1)) dirs g := by unfold delta;rw [kernel_power,kernel_power,pow_succ];ring
  simp_rw [h]
  rw [integral_sub hA (hB.const_mul _),integral_const_mul,←norm_kernel_cast]

theorem reduced_error (n:ℕ) : reduced (n+1)-(2/27:ℂ)=(∫g:SU2,delta g*kernel (pairedSpins n n) dirs g ∂H)/(normSqPacket (n+1):ℂ) := by
  rw [reduced_integral,delta_kernel_identity]
  have hP : (normSqPacket (n+1):ℂ)≠0 := by exact_mod_cast (normPacket_pos (n+1)).ne'
  field_simp [hP]

#print axioms delta_integral_bound
#print axioms normRead_eq
#print axioms reduced_error
end
end LQG.Geometry.CoherentNormalizedError
