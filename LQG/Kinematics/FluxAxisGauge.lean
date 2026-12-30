import LQG.Kinematics.FluxBornMeasure
import LQG.Kinematics.SurfaceGaugeCovariance
import LQG.Continuum.MatrixConjugacy
/-! Full operator covariance under arbitrary changes of local internal
axes, not just a rotation by a fixed global Cartesian angle. One gauge
rotation intertwines the complete strong groups for all real times.
Hence graph domains and fluxes are unitarily transported; on Gauss states
*the entire spectral distribution* is independent of the choice of axes. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface.Reflection
open MeasureTheory SpinAxis Spatial LQG.Continuum.MatrixClass
set_option backward.isDefEq.respectTransparency false
theorem quarter_conjugate (d e:Direction) :
    ∃g:SU2,g*curve d Real.pi=curve e Real.pi*g := by
  obtain ⟨u,s,s₀,sπ,hs⟩:=exists_conj_torusExp_Icc (curve d Real.pi)
  obtain ⟨v,t,t₀,tπ,ht⟩:=exists_conj_torusExp_Icc (curve e Real.pi)
  have half:su2HalfTr (curve d Real.pi)=su2HalfTr (curve e Real.pi):=rfl
  rw [hs,ht,su2HalfTr_conj,su2HalfTr_conj,su2HalfTr_torusExp,su2HalfTr_torusExp] at half
  have eq:=congrArg Real.arccos half
  rw [Real.arccos_cos s₀ sπ,Real.arccos_cos t₀ tπ] at eq
  refine ⟨v*u⁻¹,?_⟩;rw [hs,ht,eq];group
def axisGauge (d e:Direction):SU2:=(quarter_conjugate d e).choose
theorem axes_intertwine (d e:Direction) (t:ℝ):
    axisGauge d e*curve d t=curve e t*axisGauge d e:=by
  have C:=congrArg Subtype.val (quarter_conjugate d e).choose_spec
  change (axisGauge d e).val*(curve d Real.pi).val=(curve e Real.pi).val*(axisGauge d e).val at C
  apply Subtype.ext
  change (axisGauge d e).val*(curve d t).val=(curve e t).val*(axisGauge d e).val
  rw [Charge.curve_linear d t,Charge.curve_linear e t]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,C]
def axisField (d e:Point→Direction):Fields:=fun p=>axisGauge (d p) (e p)
theorem transport_group (n:Plane) (d e:Point→Direction) (a:Point→ℝ) (v:GlobalH) (t:ℝ):
    Wilson.spatialGauge (axisField d e) (weighted n e a t v)=weighted n d a t (Wilson.spatialGauge (axisField d e) v):=by
  have eq:conjugate (axisField d e) (fun p=>curve (d p) (a p*t))=(fun p=>curve (e p) (a p*t)):=by
    funext p;simp [conjugate,axisField,axes_intertwine,mul_assoc]
  have T:=covariance n (axisField d e) (fun p=>curve (d p) (a p*t)) v
  rw [eq] at T;exact T
theorem rotate_born (n:Plane) (d e:Point→Direction) (a:Point→ℝ) (v:GlobalH):
    Born.measure n e a v=Born.measure n d a (Wilson.spatialGauge (axisField d e) v):=by
  apply Measure.ext_of_charFun;funext t;rw [Born.born_character,Born.born_character,←transport_group]
  exact ((Wilson.spatialGauge (axisField d e)).inner_map_map ..).symm
theorem gauss_isotropic (n:Plane) (d e:Point→Direction) (a:Point→ℝ) (v:Wilson.fixedSpace):
    Born.measure n e a v.val=Born.measure n d a v.val:=by
  rw [rotate_born n d e a,v.property]
theorem transported_generator (n:Plane) (d e:Point→Direction) (a:Point→ℝ) (v:(Spectrum.generator n e a).domain):
    ∃w:(Spectrum.generator n d a).domain,w.val=Wilson.spatialGauge (axisField d e) v.val ∧
      Spectrum.generator n d a w=Wilson.spatialGauge (axisField d e) (Spectrum.generator n e a v) := by
  let G:=Wilson.spatialGauge (axisField d e)
  have D:HasDerivAt (fun t=>weighted n e a t v.val) (Complex.I • Spectrum.generator n e a v) 0 :=
    (Spectrum.strong n e a _ _).mpr (Diagonal.coefficients _ _ v)
  let A:=G.toContinuousLinearMap.restrictScalars ℝ
  have T:=A.hasFDerivAt.comp_hasDerivAt (0:ℝ) D
  change HasDerivAt (fun t=>G (weighted n e a t v.val)) (G (Complex.I • Spectrum.generator n e a v)) 0 at T
  simp only [G,transport_group,map_smul] at T
  have M:=(Spectrum.strong n d a _ _).mp T
  let w:(Spectrum.generator n d a).domain:=⟨G v.val,_,M⟩
  exact ⟨w,rfl,Diagonal.unique _ _ (Diagonal.coefficients _ _ w) M⟩
#print axioms transported_generator
#print axioms gauss_isotropic
end LQG.Kinematics.Graph.PL.Surface.Reflection
