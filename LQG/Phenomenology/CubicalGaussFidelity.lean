import LQG.Phenomenology.CubicalHaarOverlap
import LQG.Kinematics.GaussHilbert
import Mathlib.MeasureTheory.Integral.Pi

/-! # How much of the unaveraged cubical state survives the Gauss law?
On a finite one-vertex bouquet of loops the physical orthogonal
projection is diagonal vertex Haar averaging in product Haar L².
Its surviving fraction is the Haar integral of a product of coherent
magnetic return probabilities. Any single nonzero spin bounds that
fraction by 1/(2j+1), independently of the other spins and their frames.
-/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Real MeasureTheory Finset Filter
open scoped Topology BigOperators InnerProductSpace
noncomputable section
variable {E:Type*} [Fintype E]

def bouquet (E:Type*) : LQG.Kinematics.Graph Unit E :=⟨fun _=>(),fun _=>()⟩

theorem frame_cont (F:SU2):Continuous (fun g:SU2=>F⁻¹*g*F):= by
  exact (continuous_const_mul (M:=SU2) F⁻¹).mul_const F

def magneticProduct (n:E→ℕ) (F:E→SU2):C(E→SU2,ℂ) where
  toFun u:=∏e,aligned (n e) (F e) (u e)
  continuous_toFun:=continuous_finsetProd _ fun e _ =>
    (((Dc (n e)).comp ((frame_cont (F e)).comp (continuous_apply e))).matrix_elem 0 0)

def haarMass (n:E→ℕ):ℝ:=∏e,((n e:ℝ)+1)⁻¹
def returnProduct (n:E→ℕ) (F:E→SU2) (g:SU2):ℝ:=
    ∏e,overlap (n e) ((F e)⁻¹*g*F e)
def keptFraction (n:E→ℕ) (F:E→SU2):=∫g,returnProduct n F g ∂H

theorem returnProduct_cont (n:E→ℕ) (F:E→SU2):Continuous (returnProduct n F):=by
  exact continuous_finsetProd _ (fun e _=>(overlap_cont (n e)).comp (frame_cont (F e)))

theorem returnProduct_one (n:E→ℕ) (F:E→SU2):returnProduct n F 1=1:=by
  simp [returnProduct,overlap,LQG.SpinFoam.Edge.highest]

theorem haarMass_pos (n:E→ℕ):0<haarMass n:=Finset.prod_pos (fun _ _=>by positivity)

theorem inner_embed_product (f h:C(E→SU2,ℂ)):
    inner ℂ (embed f) (embed h)=∫u,h u*star (f u) ∂graphHaar E:=by
  rw [L2.inner_def];apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar E) f,
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar E) h] with u hf hh
  change inner ℂ (embed f u) (embed h u)=_
  rw [hf,hh,RCLike.inner_apply];rfl

theorem overlap_full_orbit (n:E→ℕ) (F:E→SU2) (g:Unit→SU2):
    inner ℂ (embed (magneticProduct n F)) (embed ((bouquet E).orbit (magneticProduct n F) g))=
    (haarMass n:ℂ)*(returnProduct n F (g ()):ℂ):=by
  rw [inner_embed_product]
  change (∫u,(∏e,aligned (n e) (F e) (g ()*u e*(g ())⁻¹))*star (∏e,aligned (n e) (F e) (u e)) ∂graphHaar E)=_
  simp_rw [star_prod,←prod_mul_distrib]
  rw [show (∫u:E→SU2,∏e,aligned (n e) (F e) (g ()*u e*(g ())⁻¹)*star (aligned (n e) (F e) (u e)) ∂graphHaar E)=
      ∏e,∫h,aligned (n e) (F e) (g ()*h*(g ())⁻¹)*star (aligned (n e) (F e) h) ∂H from
        integral_fintype_prod_eq_prod (fun e (h:SU2)=>aligned (n e) (F e) (g ()*h*(g ())⁻¹)*star (aligned (n e) (F e) h))]
  simp_rw [aligned_return];rw [Finset.prod_mul_distrib]
  simp [haarMass,returnProduct]

theorem raw_mass (n:E→ℕ) (F:E→SU2):‖embed (magneticProduct n F)‖^2=haarMass n:=by
  let f:=magneticProduct n F
  have h:=(overlap_full_orbit n F (fun _=>1))
  have he:(bouquet E).orbit f (fun _=>1)=f:=by
    ext u; change f (fun e=>1*u e*1⁻¹)=f u;simp
  change inner ℂ (embed f) (embed ((bouquet E).orbit f (fun _=>1)))=_ at h
  rw [he,returnProduct_one] at h
  have hi:=congrArg Complex.re h
  rw [Complex.ofReal_one,mul_one,Complex.ofReal_re] at hi
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) (embed f)).symm.trans hi

theorem projection_mass (n:E→ℕ) (F:E→SU2):
    ‖(bouquet E).gaussSpace.starProjection (embed (magneticProduct n F))‖^2=
    haarMass n*keptFraction n F:=by
  let Γ:=bouquet E
  let f:=magneticProduct n F
  let P:=Γ.gaussSpace.starProjection
  have hin:inner ℂ (embed f) (P (embed f))=
      ∫g:Unit→SU2,inner ℂ (embed f) (embed (Γ.orbit f g)) ∂graphHaar Unit:=by
    change inner ℂ (embed f) (Γ.gaussSpace.starProjection _)=_
    rw [Γ.gauss_projector_toLp,Γ.gauss_bochner]
    let B: C(E→SU2,ℂ)→L[ℝ]ℂ:=((innerSL ℂ (embed f)).comp (embed (E:=E))).restrictScalars ℝ
    exact (B.integral_comp_comm ((Γ.orbit f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  have hh:inner ℂ (embed f) (P (embed f))=inner ℂ (P (embed f)) (P (embed f)):=by
    have ho:=Γ.gaussSpace.starProjection_inner_eq_zero (embed f) (P (embed f)) (Submodule.coe_mem (Γ.gaussSpace.orthogonalProjectionOnto (embed f)))
    rw [inner_sub_left] at ho;exact sub_eq_zero.mp ho
  change ‖P (embed f)‖^2=_
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ),←hh,hin]
  simp_rw [show ∀g:Unit→SU2,inner ℂ (embed f) (embed (Γ.orbit f g))=(haarMass n:ℂ)*(returnProduct n F (g ()):ℂ) from overlap_full_orbit n F]
  rw [integral_const_mul]
  have mev:(∫g:Unit→SU2,(returnProduct n F (g ()):ℂ) ∂graphHaar Unit)=∫g,(returnProduct n F g:ℂ) ∂H:=
    integral_comp_eval (X:=fun _:Unit=>SU2) (μ:=fun _:Unit=>H) (i:=()) (f:=fun g=>(returnProduct n F g:ℂ)) (Complex.continuous_ofReal.comp (returnProduct_cont n F)).aestronglyMeasurable
  rw [mev,integral_complex_ofReal,←Complex.ofReal_mul];rfl

theorem fraction_bound (n:E→ℕ) (F:E→SU2) (i:E):
    0≤keptFraction n F ∧ keptFraction n F≤((n i:ℝ)+1)⁻¹:=by
  classical
  have hp (g:SU2):returnProduct n F g≤overlap (n i) ((F i)⁻¹*g*F i):=by
    unfold returnProduct;rw [←prod_erase_mul _ _ (mem_univ i)]
    exact mul_le_of_le_one_left (overlap_bounds ..).1 (prod_le_one₀ (fun _ _=>(overlap_bounds ..).1) (fun _ _=>(overlap_bounds ..).2))
  constructor
  · exact integral_nonneg (fun g=>prod_nonneg (fun e _=>(overlap_bounds ..).1))
  calc
    _≤∫g,overlap (n i) ((F i)⁻¹*g*F i) ∂H:=by
      apply integral_mono ((returnProduct_cont n F).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      · exact ((overlap_cont (n i)).comp (frame_cont (F i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact hp
    _=_:=(conjugation_integral _ _).trans (mean_overlap _)

theorem survival_bound (n:E→ℕ) (F:E→SU2) (i:E):
    ‖(bouquet E).gaussSpace.starProjection (embed (magneticProduct n F))‖^2 ≤
      ‖embed (magneticProduct n F)‖^2/((n i:ℝ)+1):=by
  rw [projection_mass,raw_mass,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (fraction_bound n F i).2 (haarMass_pos n).le

end
end LQG.Phenomenology.CubicalReduction

#print axioms LQG.Phenomenology.CubicalReduction.survival_bound
