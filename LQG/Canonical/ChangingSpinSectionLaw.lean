import LQG.Canonical.ChangingSpinBornLaw
import LQG.Canonical.ChangingSpinSectionGreen
import LQG.Canonical.ChangingSpinBareWidth
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory Finset InnerProductSpace
open scoped InnerProductSpace
theorem finite_im(g c r:ℝ)(s:Finset Word)(x:H):(inner ℂ (sectionH g s x-spectralZ c r •x) x).im=r*‖x‖^2:=by
  let A:=sectionH g s;let z:=spectralZ c r
  have hi:(inner ℂ (A x) x).im=0:= (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (section_sa g s)).im_inner_apply_self x
  rw [inner_sub_left,inner_smul_left,inner_self_eq_norm_sq_to_K]
  change (inner ℂ (A x) x-(starRingEnd ℂ) z*(Complex.ofReal ‖x‖)^2).im=_
  rw [←Complex.ofReal_pow,Complex.sub_im,hi,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.conj_im];simp [z,spectralZ]
def wordSpace(s:Finset Word):Submodule ℂ H:=Submodule.span ℂ (ket '' (s:Set Word))
instance(s:Finset Word):FiniteDimensional ℂ (wordSpace s):=FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image ket)
theorem kept_mem {s:Finset Word}{p:Word}(hp:p∈s):ket p∈wordSpace s:=Submodule.subset_span ⟨p,hp,rfl⟩
theorem cut_mem(s:Finset Word)(x:H):wordCut s x∈wordSpace s:=by
  simp only [wordCut,_root_.sum_apply,rankOne_apply];exact Submodule.sum_mem _ fun i hi=>Submodule.smul_mem _ _ (kept_mem hi)
def restricted(g:ℝ)(s:Finset Word):wordSpace s→ₗ[ℂ]wordSpace s:=(sectionH g s).toLinearMap.restrict fun x _=>cut_mem s (precut g s x)
theorem restricted_sa(g:ℝ)(s:Finset Word):(restricted g s).IsSymmetric:=fun x y=>(section_sa g s).isSymmetric (x:H) (y:H)
abbrev Dim(s:Finset Word):=Fin (Module.finrank ℂ (wordSpace s))
def eigen(g:ℝ)(s:Finset Word):OrthonormalBasis (Dim s) ℂ (wordSpace s):=(restricted_sa g s).eigenvectorBasis rfl
def levels(g:ℝ)(s:Finset Word):Dim s→ℝ:=(restricted_sa g s).eigenvalues rfl
def bare(s:Finset Word)(h:[]∈s):wordSpace s:=⟨ket [],kept_mem h⟩
theorem diagonal(g:ℝ)(s:Finset Word)(v:wordSpace s)(i:Dim s):inner (E:=wordSpace s) ℂ (eigen g s i) (restricted g s v)=(levels g s i:ℂ)*inner (E:=wordSpace s) ℂ (eigen g s i) v:=by
  simpa only [eigen,levels,OrthonormalBasis.repr_apply_apply,RCLike.ofReal_eq_complex_ofReal] using (restricted_sa g s).eigenvectorBasis_apply_self_apply rfl v i
def sectionLaw(g:ℝ)(s:Finset Word)(h:[]∈s):ProbabilityMeasure ℝ:=⟨FiniteBorn.law (eigen g s) (levels g s) (bare s h),FiniteBorn.normalized _ _ _ (ket_norm [])⟩
theorem section_poisson(g c r:ℝ)(hr:0<r)(s:Finset Word)(h:[]∈s):
    (∫t,poisson c r t ∂(sectionLaw g s h:Measure ℝ))=(finiteGreen g s (spectralZ c r) (ket []) []).im:=by
  let z:=spectralZ c r;let u:=finiteGreen g s z (ket [])
  have eq:sectionH g s u=z •u+ket []:=finite_eq g c r hr s _
  have nz:z≠0:=fun h'=> (show z.im≠0 by simp [z,spectralZ,hr.ne']) (by rw [h'];rfl)
  have mu:u∈wordSpace s:=by
    apply ((wordSpace s).smul_mem_iff nz).mp
    have a:sectionH g s u-ket []∈wordSpace s:=(wordSpace s).sub_mem (cut_mem s _) (kept_mem h)
    simpa only [eq,add_sub_cancel_right] using a
  let v:wordSpace s:=⟨u,mu⟩
  have er:restricted g s v=z •v+bare s h:=Subtype.ext eq
  have rows(i:Dim s):inner (E:=wordSpace s) ℂ (eigen g s i) (bare s h)=((levels g s i:ℂ)-z)*inner (E:=wordSpace s) ℂ (eigen g s i) v:=by
    have lin:inner (E:=wordSpace s) ℂ (eigen g s i) (z •v) = z*inner (E:=wordSpace s) ℂ (eigen g s i) v := inner_smul_right (𝕜:=ℂ) (eigen g s i) v z
    have e:=diagonal g s v i;rw [er,inner_add_right,lin] at e;linear_combination e
  have im:=finite_im g c r s u
  change (inner ℂ (sectionH g s u-z •u) u).im=_ at im;rw [eq,add_sub_cancel_left,ket_eval] at im
  exact (FiniteBorn.poisson_eval (eigen g s) (levels g s) v (bare s h) c r hr rows).trans im.symm
theorem section_second(g:ℝ)(s:Finset Word)(h:[]∈s)(hp:([true]:Word)∈s)(hm:([false]:Word)∈s):
    (∫t,t^2 ∂(sectionLaw g s h:Measure ℝ))=(d g)^2+1/8:=by
  have eq:sectionH g s (ket [])=column g []:=by
    change wordCut s (precut g s (ket []))=_;rw [precut_kept g s [] h,column,parent];simp only [map_add,map_smul,map_zero,cut_kept s [] h,cut_kept s [true] hp,cut_kept s [false] hm]
  have m:=FiniteBorn.moment2 (eigen g s) (levels g s) (restricted g s (bare s h)) (bare s h) (diagonal g s (bare s h))
  change (∫t,t^2 ∂(sectionLaw g s h:Measure ℝ))=‖sectionH g s (ket [])‖^2 at m
  rw [m,eq];simpa [err] using actual_width g 0
#print axioms section_poisson
#print axioms section_second
end
end LQG.Canonical.ChangingSpinTree
