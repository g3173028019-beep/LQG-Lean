import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.LIntegral
/-! A pinned path on n independent group frames. Contiguous edge increments
share frames and are not postulated independent. Haar invariance plus Tonelli
proves their integral exactly; permutation of the free frames is included. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LQG.Continuum.HaarPath
variable {G:Type*}[Group G][MeasurableSpace G][MeasurableMul₂ G][MeasurableInv G]
def walk (k:G→ℝ≥0∞):∀n:ℕ,G→(Fin n→G)→ℝ≥0∞
  | 0,_,_=>1
  | n+1,a,y=>k (a⁻¹*y 0)*walk k n (y 0) (fun i=>y i.succ)
theorem joint (k:G→ℝ≥0∞)(hm:Measurable k)(n:ℕ):
 Measurable (fun u:G×(Fin n→G)=>walk k n u.1 u.2):=by
  induction n with
  | zero=>exact measurable_const
  | succ n ih=>
    have a:Measurable (fun u:G×(Fin (n+1)→G)=>u.2 0):=(measurable_pi_apply 0).comp measurable_snd
    apply (hm.comp (measurable_fst.inv.mul a)).mul (ih.comp (a.prodMk ?_))
    exact Measurable.of_eval (fun i:Fin n=>(measurable_pi_apply i.succ).comp measurable_snd)
variable (μ:Measure G)[SigmaFinite μ][μ.IsMulLeftInvariant]
theorem walk_int (k:G→ℝ≥0∞)(hm:Measurable k):
 ∀(n:ℕ)(a:G),(∫⁻y,walk k n a y ∂(Measure.pi fun _:Fin n=>μ))=(∫⁻t,k t ∂μ)^n
 | 0,_=>by simp [walk]
 | n+1,a=>by
  have e:=measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) 0
  rw [← e.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,walk,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero]
  have F:Measurable (fun z:G×(Fin n→G)=>k (a⁻¹*z.1)*walk k n z.1 z.2):=
    (hm.comp (measurable_const.mul measurable_fst)).mul (joint k hm n)
  rw [lintegral_prod _ F.aemeasurable]
  have H(y:G):(∫⁻z:Fin n→G,k (a⁻¹*y)*walk k n y z ∂(Measure.pi fun _=>μ))
     =k (a⁻¹*y)*(∫⁻t,k t ∂μ)^n:=by
    rw [lintegral_const_mul (f:=fun z:Fin n→G=>walk k n y z) _ ((joint k hm n).comp (measurable_const.prodMk measurable_id)),walk_int k hm n y]
  simp_rw [H];rw [lintegral_mul_const (f:=fun x:G=>k (a⁻¹*x)) _ (hm.comp (measurable_const.mul measurable_id)),lintegral_mul_left_eq_self,pow_succ']
theorem permutation_int (k:G→ℝ≥0∞)(hm:Measurable k)(n:ℕ)(a:G)(p:Equiv.Perm (Fin n)):
 (∫⁻y,walk k n a (fun i=>y (p i)) ∂(Measure.pi fun _:Fin n=>μ))=(∫⁻t,k t ∂μ)^n:=by
  let eqv:=MeasurableEquiv.piCongrLeft (fun _:Fin n=>G) p.symm
  have h:=measurePreserving_piCongrLeft (fun _:Fin n=>μ) p.symm
  have eqy (y:Fin n→G):eqv y=(fun i=>y (p i)):=by
    funext i;change Equiv.piCongrLeft (fun _:Fin n=>G) p.symm y i=_
    rw [Equiv.piCongrLeft_apply_eq_cast];simp
  calc
    _=(∫⁻y,walk k n a y ∂(Measure.pi fun _:Fin n=>μ)):=by
      have R:=h.lintegral_comp_emb eqv.measurableEmbedding (walk k n a)
      change (∫⁻ y,walk k n a (eqv y) ∂(Measure.pi fun _:Fin n=>μ))=_ at R
      simpa only [eqy] using R
    _=_:=walk_int μ k hm n a
#print axioms permutation_int
end LQG.Continuum.HaarPath
