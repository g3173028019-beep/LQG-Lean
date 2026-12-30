import LQG.Canonical.HalfArrayExchange
import LQG.Canonical.LorentzianWedge
/-! For any number of fundamental legs, actual CFC of the flux norm
and angle at a distinct wedge is an affine expression in its singlet
projector. Enables the 6-valent child rather than pretending it
continues to have the old 4-valent curvature. -/
namespace LQG.Canonical.HalfArray
noncomputable section
open Matrix Finset LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
open LQG.Geometry.WedgeFlux LQG.Geometry.AngleMatrix LQG.Geometry.AngleSpectral
open LQG.Canonical.WedgeDynamics (value antisym symmVal values)
open scoped MatrixOrder ComplexOrder
variable {N:ℕ}
def hand (i j:Fin N):Mat (Index N):=cfc Real.sqrt (normSquared (colors N) i j)
def hWedge (c:ℝ) (i j:Fin N):Mat (Index N):=
  hand i j*(((2*Real.pi/c:ℝ):ℂ) •1-interior (colors N) i j)
theorem hand_on (i j:Fin N) (h:i≠j) (v:Index N→ℂ) (r:ℝ) (he:dip i j*ᵥv=(r:ℂ) •v):
    normSquared (colors N) i j*ᵥv=((9/16-r^2-r:ℝ):ℂ) •v:=by
  change dot (leg i) (leg j)*ᵥv=_ at he
  rw [actual_norm_identity _ _ _ h,geom_leg_casimir,geom_leg_casimir]
  simp only [sub_mulVec,←mulVec_mulVec,smul_mulVec,one_mulVec,mulVec_smul,he,smul_smul]
  funext p;simp [colors,spinCoeff];ring
theorem cosine_on (i j:Fin N) (v:Index N→ℂ) (r:ℝ) (he:dip i j*ᵥv=(r:ℂ) •v):
    cosine (colors N) i j*ᵥv=((4/3*r:ℝ):ℂ) •v:=by
  have sq:((Real.sqrt (3/4:ℝ))⁻¹)^2=4/3:=by rw [inv_pow,Real.sq_sqrt (by norm_num:0≤(3/4:ℝ))];norm_num
  have M:cosine (colors N) i j=((((Real.sqrt (3/4))⁻¹:ℝ):ℂ)*(((Real.sqrt (3/4))⁻¹:ℝ):ℂ)) •dip i j:=by
    have D0:cosine (colors N) i j=((((Real.sqrt (c (colors N i)))⁻¹:ℝ):ℂ)*(((Real.sqrt (c (colors N j)))⁻¹:ℝ):ℂ)) •dip i j:=dot_scaled _ _ _ _
    have hc:c 1=3/4:=by norm_num [c]
    simpa only [colors,hc] using D0
  rw [M,smul_mulVec,he,smul_smul,←Complex.ofReal_mul,←pow_two,sq];push_cast;rfl
theorem curvature_on (c:ℝ) (i j:Fin N) (h:i≠j) (v:Index N→ℂ) (r:ℝ) (he:dip i j*ᵥv=(r:ℂ) •v):
    hWedge c i j*ᵥv=(value c r:ℂ) •v:=by
  have hH:(normSquared (colors N) i j).IsHermitian:=by
    simpa only [sub_zero] using (actual_norm_nonneg (colors N) i j h).isHermitian
  have HA:hand i j*ᵥv=(Real.sqrt (9/16-r^2-r):ℂ) •v:=by
    unfold hand;rw [hH.cfc_eq];exact LQG.Geometry.ALVolumeSpectral.function_on_eigen _ hH _ _ _ (hand_on i j h v r he)
  have hC:=cosine_herm (colors N) i j h
  have AN:angle (colors N) i j*ᵥv=(Real.arccos (4/3*r):ℂ) •v:=by
    unfold angle;rw [hC.cfc_eq];exact LQG.Geometry.ALVolumeSpectral.function_on_eigen _ hC _ _ _ (cosine_on i j v r he)
  rw [hWedge,←mulVec_mulVec,LQG.Geometry.AngleSpectral.interior]
  simp only [sub_mulVec,smul_mulVec,one_mulVec,AN,mulVec_sub,mulVec_smul,HA,smul_smul]
  funext q;simp [value];push_cast;ring
theorem curvature_affine (c:ℝ) (i j:Fin N) (h:i≠j):hWedge c i j=
    (symmVal c:ℂ) •(1:Mat (Index N))+((antisym c-symmVal c:ℝ):ℂ) •proj i j:=by
  apply Matrix.ext_iff_mulVec.mpr;intro w
  have m:dip i j*ᵥpart (-1) i j w=((-3/4:ℝ):ℂ) •part (-1) i j w:=by
    convert branches i j h w (-1) (by norm_num) using 1 <;>norm_num
  have p:dip i j*ᵥpart 1 i j w=((1/4:ℝ):ℂ) •part 1 i j w:=by
    convert branches i j h w 1 (by norm_num) using 1 <;>norm_num
  have M:=curvature_on c i j h _ _ m;have P:=curvature_on c i j h _ _ p
  rw [(values c).1] at M;rw [(values c).2] at P
  calc
    _=hWedge c i j*ᵥ(part (-1) i j w+part 1 i j w):=by rw [split]
    _=_:=by
      rw [mulVec_add,M,P,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,singlet i j h]
      funext q;simp [part];ring
#print axioms hand_on
#print axioms curvature_affine
end
end LQG.Canonical.HalfArray
