import LQG.Continuum.HypercubeCoupledHaar
import LQG.Continuum.HanBoundaryFaceEnvelope
import LQG.Continuum.LorentzHaarCubeEnvelope
import LQG.SpinFoam.VertexRadialBound
/-! A genuine 4D interior hypercubic star of Han 2612.40411 §II,V.
One of eight Lorentz frames is fixed. The other seven are integrated over
the product of full SL(2,C) Haar measures, not over a picked radial ray.
The other three corners of each of its twenty-four incident elementary
plaquettes can be arbitrary contractive transports, including fixed boundary
data. The common integrable envelope is independent of cap, spin, and γ. -/
noncomputable section
open MeasureTheory Matrix Finset Complex Real Set
open scoped ENNReal
namespace LQG.Continuum.CubeStar
open BoostRadial BoostJet LQG.Kinematics.Graph.SpinDiff
open LQG.SpinFoam LQG.SpinFoam.LightlikePort
abbrev Config:=Fin 7→Frame
def starHaar:Measure Config:=Measure.pi (fun _:Fin 7=>haarC)
def kernel (g:Frame):ℝ≥0∞:=radialCapE (coshDist g)
def G (x:Config)(e:Edge):Frame:=((pin x e.1)⁻¹*pin x e.2)
def R (x:Config)(e:Edge):ℝ:=arcosh (coshDist (G x e))
abbrev Data (A:ℕ):=Edge → Config → (i:Fin A) → LQG.Kinematics.Graph.SpinDiff.Small (i.val+1)
def z (A:ℕ)(g:ℝ)(P Q F:Data A)(e:Edge)(x:Config)(i:Fin A):ℂ:=
 (((F e x i)*magCorner g (R x e) (P e x i) (Q e x i)).trace)/(((i.val+1:ℕ):ℂ)+1)
def product (A:ℕ)(l g:ℝ)(P Q F:Data A)(x:Config):ℂ:=
 ∏e∈edges,observe A l (z A g P Q F e x)
def ctr {A:ℕ}(P:Data A):Prop:=∀e x i,Contraction (P e x i)
theorem pin_meas (i:Half):Measurable (fun x:Config=>pin x i):=by
  refine Fin.cases ?_ (fun i=>?_) i
  · exact measurable_const
  · exact measurable_pi_apply i
theorem kernel_meas:Measurable kernel:=radialCap_meas.comp continuous_coshDist.measurable
theorem star_meas:Measurable (star kernel:Config→ℝ≥0∞):=by
  apply Finset.measurable_prod;intro e _;exact kernel_meas.comp ((pin_meas e.1).inv.mul (pin_meas e.2))
theorem face_dominated (A:ℕ)(hA:3≤A)(l g:ℝ)(hl:0<l)(P Q F:Data A)
 (p:ctr P)(q:ctr Q)(f:ctr F)(x:Config)(e:Edge):
 ‖observe A l (z A g P Q F e x)‖≤polarEnvelope (coshDist (G x e)):=by
  have U:=coshDist_at_least_one (G x e)
  apply observe_bound hA hl (le_min (by norm_num) (div_nonneg (by norm_num) (by linarith))) (min_le_left _ _)
  intro i;have V:=norm_corner_word (Nat.succ_pos i.val) g (R x e) (P e x i) (Q e x i) (F e x i) (p e x i) (q e x i) (f e x i)
  simpa only [z,R,Real.cosh_arcosh U,polarEnvelope,Nat.succ_eq_add_one] using V
theorem star_absolute (A:ℕ)(hA:3≤A)(l g:ℝ)(hl:0<l)(P Q F:Data A)
 (p:ctr P)(q:ctr Q)(f:ctr F)(x:Config):‖product A l g P Q F x‖ₑ ≤ star kernel x:=by
  unfold product star;rw [←ofReal_norm,norm_prod,ENNReal.ofReal_prod_of_nonneg (fun _ _=>norm_nonneg _)]
  apply Finset.prod_le_prod';intro e _
  exact ENNReal.ofReal_le_ofReal (face_dominated A hA l g hl P Q F p q f x e)
theorem finite_seven_frames:(∫⁻ x,star kernel x ∂starHaar)<⊤:=by
  have K:∀g,kernel g≤1:=by
    intro g;change ENNReal.ofReal (min 1 _)≤1
    exact_mod_cast ENNReal.ofReal_le_ofReal (min_le_left (1:ℝ) (32/(1+coshDist g)))
  have S:∀g,kernel g⁻¹=kernel g:=by intro g;unfold kernel;rw [inv_coshDist]
  have h:=joint_majorant haarC kernel kernel_meas K S
  apply h.trans_lt
  have V:(∫⁻t,kernel t^3 ∂haarC)<⊤:=cubic_majorant
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top V,ENNReal.pow_lt_top V⟩,ENNReal.pow_lt_top V⟩
theorem absolute_integrable (A:ℕ)(hA:3≤A)(l g:ℝ)(hl:0<l)(P Q F:Data A)
 (p:ctr P)(q:ctr Q)(f:ctr F)(hm:AEStronglyMeasurable (product A l g P Q F) starHaar):
  Integrable (product A l g P Q F) starHaar:=
 ⟨hm,(lintegral_mono (star_absolute A hA l g hl P Q F p q f)).trans_lt finite_seven_frames⟩
#print axioms finite_seven_frames
#print axioms absolute_integrable
end LQG.Continuum.CubeStar
