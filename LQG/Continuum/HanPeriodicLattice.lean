import LQG.Continuum.MeasuredHanFace
import LQG.Continuum.TorusPlaquetteIncidence
import LQG.Continuum.HaarRepeatedSites
import Mathlib.Data.ZMod.Basic
/-! Han's finite positive-cutoff weight on an oriented periodic 4d hypercubic
two-skeleton. All sites are gauge-fixed once, all other frame variables remain
genuine SL(2,C) Haar variables. Four distinct sites contribute to each
plaquette of the standard N≥3 torus. The amplitude itself does not factorize. -/
noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace LQG.Continuum.CubeStar
open BoostRadial LQG.SpinFoam LQG.SpinFoam.LightlikePort
variable {V:Type*}[Fintype V][AddCommGroup V]
abbrev Field (V:Type*):=V → Config
instance starHaar_sigma:SigmaFinite starHaar:=by unfold starHaar;infer_instance
def siteMeasure (V:Type*)[Fintype V]:Measure (Field V):=Measure.pi (fun _:V=>starHaar)
def cornerFn (δ:Axis → V)(v:V)(d:Plane)(k:Fin 4)(x:Field V):Frame:=
 G (x (v+siteStep δ d k)) (corner d k)
def loopFrames (δ:Axis → V)(v:V)(d:Plane)(x:Field V):List Frame:=
 (List.ofFn (cornerFn δ v d)).map (fun f=>f x)
def amplitude (δ:Axis → V)(A:ℕ)(l g:ℝ)(x:Field V):ℂ:=
 ∏v:V,∏d:Plane,faceIntegral A l g (loopFrames δ v d x)
theorem G_meas (e:Edge):Measurable (fun x:Config=>G x e):=(pin_meas e.1).inv.mul (pin_meas e.2)
theorem lattice_meas (δ:Axis → V)(A:ℕ)(l g:ℝ):Measurable (amplitude δ A l g):=by
  apply Finset.measurable_prod;intro v _;apply Finset.measurable_prod;intro d _
  apply face_meas A l g _;intro f hf
  obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hf
  exact (G_meas _).comp (measurable_pi_apply _)
theorem kernel_inv (g:Frame):kernel g⁻¹=kernel g:=by unfold kernel;rw [inv_coshDist]
theorem major_as_edges (ls:List Frame):ENNReal.ofReal (major ls)=(ls.map kernel).prod:=by
  induction ls with
  | nil=>simp [major]
  | cons g gs ih=>
    change ENNReal.ofReal (cap g*major gs)=kernel g*(gs.map kernel).prod
    rw [ENNReal.ofReal_mul (cap_pos _).le,ih];rfl
theorem corner_product (δ:Axis → V)(v:V)(d:Plane)(x:Field V):
 ((loopFrames δ v d x).map kernel).prod=
  ∏k:Fin 4,edgeValue kernel (pin (x (v+siteStep δ d k))) (edgeTable (d,k)):=by
  simp only [loopFrames,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  apply prod_congr rfl;intro k _
  exact (canon_value kernel_inv (pin (x (v+siteStep δ d k))) (corner d k).1 (corner d k).2).symm
theorem norm_prodE {ι:Type*}(s:Finset ι)(f:ι → ℂ):
 ‖∏i∈s,f i‖ₑ=∏i∈s,‖f i‖ₑ:=by
  simp only [←ofReal_norm,norm_prod,ENNReal.ofReal_prod_of_nonneg (fun i _=>norm_nonneg (f i))]
theorem lattice_bound (δ:Axis → V)(A:ℕ)(hA:3≤A)(l g:ℝ)(hl:0<l)(x:Field V):
 ‖amplitude δ A l g x‖ₑ ≤ ∏v:V,star kernel (x v):=by
  unfold amplitude;rw [norm_prodE];simp_rw [norm_prodE]
  calc _≤∏v:V,∏d:Plane,((loopFrames δ v d x).map kernel).prod:=by
         apply prod_le_prod;intro v _;apply prod_le_prod;intro d _
         rw [←major_as_edges,←ofReal_norm]
         exact ENNReal.ofReal_le_ofReal (face_majorized _ hA _ _ hl _)
       _=_:=by simp_rw [corner_product];exact periodic_cover δ (fun v e=>edgeValue kernel (pin (x v)) e)
theorem finite_periodic_haar (δ:Axis → V)(A:ℕ)(hA:3≤A)(l g:ℝ)(hl:0<l):
 Integrable (amplitude δ A l g) (siteMeasure V):=by
  refine ⟨(lattice_meas δ A l g).aestronglyMeasurable, (lintegral_mono (lattice_bound δ A hA l g hl)).trans_lt ?_⟩
  unfold siteMeasure
  rw [repeated_sites starHaar (star kernel) star_meas]
  exact ENNReal.pow_lt_top finite_seven_frames
abbrev Torus (N:ℕ):=Fin 4 → ZMod N
def step (N:ℕ)(i:Axis):Torus N:=fun j=>if j=i then 1 else 0
/-- In particular N=3 means 81 actual sites, 486 plaquettes, and 567
unbounded group variables after vertex gauge fixing. -/
theorem torus_integrable (N:ℕ)[NeZero N](A:ℕ)(hA:3≤A)(l g:ℝ)(hl:0<l):
 Integrable (amplitude (step N) A l g) (siteMeasure (Torus N)):=finite_periodic_haar _ _ hA _ _ hl
theorem torus_three_counts:Fintype.card (Torus 3)=81 ∧ 6*Fintype.card (Torus 3)=486 ∧ 7*Fintype.card (Torus 3)=567:=by
  simp [Torus,Fintype.card_fun]
#print axioms torus_integrable
#print axioms torus_three_counts
end LQG.Continuum.CubeStar
