import LQG.Canonical.HalfSpinPairExchange
import LQG.Geometry.WedgeFlux
import LQG.Geometry.AngleSpectral
/-! The actual length numerator times deficit at an individual wedge,
with no inverse volume: Alesci–Assanioussi–Lewandowski–Mäkinen,
arXiv:1504.02068v1, eqs. III.99, III.108–110. κ₂/2 and the ordered
wedge summation are extracted as global factors. Actual magnetic
fluxes, finite spectral calculus, noncommuting hands on a common leg.
The ordered inverse-volume prescription of 1506.00299 is different. -/
namespace LQG.Canonical.WedgeDynamics
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.ActualAL LQG.Geometry.HalfSpinActual
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
open LQG.Geometry.WedgeFlux LQG.Geometry.AngleMatrix LQG.Geometry.AngleSpectral
open scoped MatrixOrder ComplexOrder
set_option backward.isDefEq.respectTransparency false
private theorem nonnegative_herm {I:Type} [Fintype I] [DecidableEq I] (A:Matrix I I ℂ) (h:0≤A):A.IsHermitian:=by simpa only [sub_zero] using h.isHermitian
def Y (i j:Fin 4):Mat B:=cfc Real.sqrt (normSquared n i j)
def deficit (count:ℝ) (i j:Fin 4):Mat B:=((2*Real.pi/count:ℝ):ℂ) •1-interior n i j
def wedge (count:ℝ) (i j:Fin 4):Mat B:=Y i j*deficit count i j
def value (count r:ℝ):ℝ:=Real.sqrt (9/16-r^2-r)*(2*Real.pi/count-Real.pi+Real.arccos (4/3*r))
theorem radial (i j:Fin 4) (hi:i≠j) (v:B→ℂ) (r:ℝ) (h:D i j*ᵥv=(r:ℂ) •v):
    normSquared n i j*ᵥv=((9/16-r^2-r:ℝ):ℂ) •v:=by
  change dot (geomLegs n i) (geomLegs n j)*ᵥv=_ at h
  rw [actual_norm_identity n i j hi,geom_leg_casimir,geom_leg_casimir]
  simp only [sub_mulVec,←mulVec_mulVec,smul_mulVec,one_mulVec,mulVec_smul,h,smul_smul]
  funext b;simp [n,spinCoeff];ring
theorem true_cosine (i j:Fin 4) (v:B→ℂ) (r:ℝ) (h:D i j*ᵥv=(r:ℂ) •v):
    cosine n i j*ᵥv=((4/3*r:ℝ):ℂ) •v:=by
  have k (a:Fin 4):c (n a)=3/4:=by norm_num [c,n]
  have hsq:((Real.sqrt (3/4:ℝ))⁻¹)^2=4/3:=by rw [inv_pow,Real.sq_sqrt (by norm_num :0≤(3/4:ℝ))];norm_num
  have A:cosine n i j=((((Real.sqrt (c (n i)))⁻¹:ℝ):ℂ)*(((Real.sqrt (c (n j)))⁻¹:ℝ):ℂ)) •D i j:=dot_scaled _ _ _ _
  rw [A,smul_mulVec,h,k,smul_smul,←Complex.ofReal_mul,←pow_two,hsq];push_cast;rfl
theorem actual_wedge (count:ℝ) (i j:Fin 4) (hi:i≠j) (v:B→ℂ) (r:ℝ) (h:D i j*ᵥv=(r:ℂ) •v):
    wedge count i j*ᵥv=(value count r:ℂ) •v:=by
  have hy: (normSquared n i j).IsHermitian:=nonnegative_herm _ (actual_norm_nonneg n i j hi)
  have YY:Y i j*ᵥv=(Real.sqrt (9/16-r^2-r):ℂ) •v:=by
    unfold Y;rw [hy.cfc_eq];exact LQG.Geometry.ALVolumeSpectral.function_on_eigen _ hy _ _ _ (radial i j hi v r h)
  have hc:=cosine_herm n i j hi
  have AC:angle n i j*ᵥv=(Real.arccos (4/3*r):ℂ) •v:=by
    unfold angle;rw [hc.cfc_eq];exact LQG.Geometry.ALVolumeSpectral.function_on_eigen _ hc _ _ _ (true_cosine i j v r h)
  rw [wedge,←mulVec_mulVec,deficit,LQG.Geometry.AngleSpectral.interior]
  simp only [sub_mulVec,smul_mulVec,one_mulVec,AC,mulVec_sub,mulVec_smul,YY,smul_smul]
  funext b;simp [value];push_cast;ring
def antisym (count:ℝ):ℝ:=(Real.sqrt 3/2)*(2*Real.pi/count)
def symmVal (count:ℝ):ℝ:=(1/2)*(2*Real.pi/count-Real.pi+Real.arccos (1/3))
theorem values (count:ℝ):value count (-3/4)=antisym count ∧ value count (1/4)=symmVal count:=by
  have S:Real.sqrt (3/4:ℝ)=Real.sqrt 3/2:=by rw [Real.sqrt_div (by norm_num :0≤(3:ℝ))];norm_num
  norm_num [value,antisym,symmVal,Real.arccos_neg_one,S] <;> ring
#print axioms actual_wedge
#print axioms values
end
end LQG.Canonical.WedgeDynamics
