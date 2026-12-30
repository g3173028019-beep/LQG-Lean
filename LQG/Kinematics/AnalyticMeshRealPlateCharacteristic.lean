import LQG.Kinematics.AnalyticMeshPlateFourthCumulant
import LQG.Kinematics.AnalyticMeshRealPlateFluctuation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.MeasureTheory.Integral.Pi
/-! One-face characteristic function of the *actual* SU(2) trace, and
a uniform quartic estimate against the unit-variance Gaussian. Pairing
a center flip proves the sine integral vanishes. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Noise
open Set MeasureTheory
open LQG.Kinematics.AnalyticMesh.FaceElimination (PlateHaar)
open PetalOrientation.WilsonReference.Fund (tr minusOne odd)
open WilsonMatrix.HiddenLink (quaternion spin_mul)
open LQG.Continuum.MatrixClass (su2HalfTr continuous_su2HalfTr)
def raw (p:SU2):ℝ:=2*su2HalfTr p
theorem raw_cont:Continuous raw:=continuous_const.mul continuous_su2HalfTr
theorem raw_second:(∫p,(raw p)^2 ∂H)=1:=by
 simp only [raw,mul_pow,integral_const_mul,single.2];norm_num
theorem raw_fourth:(∫p,(raw p)^4 ∂H)=2:=by
 have h:=PlateHaar.actual_fourth MaterialWilson.realReference
 change (∫p,((raw p*raw p)*(raw p*raw p)) ∂H)=2 at h
 convert h using 1;congr 1;funext p;ring
def turn:SU2:=WilsonMatrix.fromUnit (minusOne:PetalOrientation.Spin ℝ).val minusOne.property
theorem minus_trace (p:SU2):raw (turn*p)= -raw p:=by
 change tr (quaternion (turn*p))= -tr (quaternion p)
 rw [spin_mul,show quaternion turn=minusOne from Subtype.ext (WilsonMatrix.fromUnit_code ..),odd]
theorem sine (t:ℝ):(∫p,Real.sin (t*raw p) ∂H)=0:=by
 let f:=fun p:SU2=>Real.sin (t*raw p)
 have opp:(fun p=>f (turn*p))=(fun p=> -f p):=by funext p;simp [f,minus_trace]
 have h:=integral_mul_left_eq_self (μ:=H) f turn;rw [opp,integral_neg] at h;change (∫p,f p ∂H)=0;linarith
def C (t:ℝ):ℝ:=∫p,Real.cos (t*raw p) ∂H
private theorem integrable_c {G:Type}[NormedAddCommGroup G]{f:SU2→G}(h:Continuous f):Integrable f H:=
 h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem char (t:ℝ):(∫p,Complex.exp ((t*raw p:ℝ)*Complex.I) ∂H)=(C t:ℂ):=by
 let s:=fun p:SU2=>Real.sin (t*raw p);let c:=fun p:SU2=>Real.cos (t*raw p)
 have sc:Continuous s:=Real.continuous_sin.comp (continuous_const.mul raw_cont)
 have cc:Continuous c:=Real.continuous_cos.comp (continuous_const.mul raw_cont)
 have e (p:SU2):Complex.exp ((t*raw p:ℝ)*Complex.I)=(c p:ℂ)+(s p:ℂ)*Complex.I:=by rw [Complex.exp_mul_I];simp [s,c]
 simp_rw [e];rw [integral_add (integrable_c (Complex.continuous_ofReal.comp cc)) (integrable_c ((Complex.continuous_ofReal.comp sc).mul continuous_const)),integral_mul_const]
 rw [Complex.ofRealCLM.integral_comp_comm (integrable_c cc),Complex.ofRealCLM.integral_comp_comm (integrable_c sc)]
 change _+((∫p,Real.sin (t*raw p) ∂H):ℂ)*Complex.I=_;rw [sine];simp [C,c]
theorem bounded (t:ℝ):|C t|≤1:=by
 calc |C t|≤∫p,‖Real.cos (t*raw p)‖ ∂H:=norm_integral_le_integral_norm _
      _≤∫_p:SU2,(1:ℝ) ∂H:=integral_mono (integrable_c (Real.continuous_cos.comp (continuous_const.mul raw_cont)).norm) (integrable_const _) (fun p=>Real.abs_cos_le_one _)
      _=1:=by simp
theorem sandwich (t:ℝ):1-t^2/2≤C t ∧ C t≤1-t^2/2+t^4/12:=by
 let x:=fun p:SU2=>t*raw p
 have cx:Continuous x:=continuous_const.mul raw_cont
 have lo:=integral_mono (integrable_c (continuous_const.sub ((cx.pow 2).div_const 2))) (integrable_c (Real.continuous_cos.comp cx)) (fun p=>Real.one_sub_sq_div_two_le_cos (x:=x p))
 have hi:=integral_mono (integrable_c (Real.continuous_cos.comp cx)) (integrable_c ((continuous_const.sub ((cx.pow 2).div_const 2)).add ((cx.pow 4).div_const 24))) (fun p=>Real.cos_le_one_sub_sq_div_two_add_pow_four (x p))
 have a:(∫p,1-(x p)^2/2 ∂H)=1-t^2/2:=by
   rw [integral_sub (integrable_const _) (integrable_c ((cx.pow 2).div_const 2)),integral_div]
   simp only [x,mul_pow,integral_const_mul,raw_second,integral_const,probReal_univ,one_smul,mul_one]
 have b:(∫p,(1-(x p)^2/2)+(x p)^4/24 ∂H)=1-t^2/2+t^4/12:=by
   rw [integral_add (integrable_c (continuous_const.sub ((cx.pow 2).div_const 2))) (integrable_c ((cx.pow 4).div_const 24)),a,integral_div]
   simp only [x,mul_pow,integral_const_mul,raw_fourth];ring
 rw [a] at lo;rw [b] at hi;exact ⟨lo,hi⟩
theorem gaussian_error (t:ℝ):|C t-Real.exp (-(t^2)/2)|≤t^4/4:=by
 have c:=sandwich t;let y:=t^2/2;have hy:0≤y:=by dsimp [y];positivity
 have below:=Real.one_sub_le_exp_neg y
 have expelled:Real.exp (-y)≤1-y+y^2:=by
   by_cases h:y≤1
   · have z:=Real.abs_exp_sub_one_sub_id_le (x:=-y) (by rw [abs_neg,abs_of_nonneg hy];exact h)
     obtain ⟨zl,zu⟩:=abs_le.mp z; nlinarith
   · have z:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy);nlinarith [mul_nonneg hy (by linarith:0≤y-1)]
 change |C t-Real.exp (-y)|≤_;apply abs_le.mpr
 dsimp [y] at below expelled;constructor <;> nlinarith [c.1,c.2,sq_nonneg (t^2)]
#print axioms raw_fourth
#print axioms gaussian_error
end LQG.Kinematics.Graph.ManifoldAL.Plate.Noise
