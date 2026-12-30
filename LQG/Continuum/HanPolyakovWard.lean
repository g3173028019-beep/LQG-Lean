import LQG.Continuum.HanOneFormSymmetry
import LQG.Continuum.PolarPairLinkLaw
/-! Finite-volume center Ward identity of the coupled Han stack model.
An axis Polyakov line crosses the flat seam exactly once, even when the
number of sites is even. One half-integer line therefore vanishes in the
complex numerator and in the positive absolute ensemble. It is a global
selection rule, not an area law or a continuum confinement result. -/
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped ENNReal
namespace LQG.Continuum.HanPolar
open CubeStar BoostJet LQG.Kinematics.Graph
def axisPoint (l:ℕ)(a:Axis)(k:ℕ):NBox l:=fun i=>if i=a then k else 0
theorem axis_follows (l:ℕ)(a:Axis)(k:ℕ):axisPoint l a (k+1)=axisPoint l a k+step (l+1) a:=by
  funext i;by_cases h:i=a <;> simp [axisPoint,step,Pi.add_apply,h]
theorem axis_closes (l:ℕ)(a:Axis):axisPoint l a (l+1)=axisPoint l a 0:=by
  funext i;by_cases h:i=a <;> simp [axisPoint,h]
def tailEdges (l:ℕ)(a:Axis):List (NBox l×Axis):=List.ofFn (fun k:Fin l=>(axisPoint l a (k.val+1),a))
def basedLoop {l:ℕ}(a:Axis)(U:Links (NBox l)):SU2:=U (axisPoint l a 0,a)*((tailEdges l a).map U).prod
theorem seam_tail {l:ℕ}(a:Axis){e:NBox l×Axis}(he:e∈tailEdges l a):sheet a e=1:=by
  obtain ⟨k,rfl⟩:=List.mem_ofFn.mp he
  have hk:k.val+1<l+1:=by omega
  have hn:((k.val+1:ℕ):ZMod (l+1))≠0:=by
    intro h;have r:=congrArg ZMod.val h;rw [ZMod.val_natCast_of_lt hk,ZMod.val_zero] at r;omega
  have hz:((k.val:ℕ):ZMod (l+1))+1≠0:=by simpa only [Nat.cast_add,Nat.cast_one] using hn
  simp [sheet,marked,axisPoint,centerTag,hz]
theorem loop_twists {l:ℕ}(a:Axis)(U:Links (NBox l)):
 basedLoop a (sheet a*U)=Lightlike.SU2.negOne*basedLoop a U:=by
  have B:(tailEdges l a).map (sheet a*U)=(tailEdges l a).map U:=by
    apply List.map_congr_left;intro e he;simp only [Pi.mul_apply,seam_tail a he,one_mul]
  simp only [basedLoop,B,Pi.mul_apply]
  have H:sheet a (axisPoint l a 0,a)=Lightlike.SU2.negOne:=by simp [sheet,centerTag,marked,axisPoint]
  rw [H,mul_assoc]
theorem loop_cont (l:ℕ)(a:Axis):Continuous (basedLoop (l:=l) a):=
 (continuous_apply _).mul (continuous_list_prod _ (fun e _=>continuous_apply e))
def polyakov {l:ℕ}(a:Axis)(n:ℕ)(U:Links (NBox l)):ℂ:=(Spin.D n (basedLoop a U)).trace/((n:ℂ)+1)
theorem line_cont (l:ℕ)(a:Axis)(n:ℕ):Continuous (polyakov (l:=l) a n):=(((Spin.Dc n).comp (loop_cont l a)).matrix_trace).div_const _
theorem line_bounded {l:ℕ}(a:Axis)(n:ℕ)(U:Links (NBox l)):‖polyakov a n U‖≤1:=
 normalized_trace_le _ (unitary_contract _ (Spin.Dstar n _))
theorem line_sign {l:ℕ}(a:Axis)(n:ℕ)(U:Links (NBox l)):
 polyakov a n (sheet a*U)=(-1:ℂ)^n*polyakov a n U:=by
  unfold polyakov;rw [loop_twists,Spin.Dmul]
  have D:Spin.D n Lightlike.SU2.negOne=(-1:ℂ)^n • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℂ):=Lightlike.SU2.spinMat_negOne
  rw [D,Matrix.smul_mul,one_mul,trace_smul,smul_eq_mul,mul_div_assoc]
def flip (l:ℕ)(a:Axis):Both (NBox l) ≃ᵐ Both (NBox l):=
 (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.mulLeft (sheet (l:=l) a))
theorem flip_apply (l:ℕ)(a:Axis)(p:Both (NBox l)):flip l a p=(p.1,sheet a*p.2):=rfl
theorem flip_law (l:ℕ)(a:Axis):MeasurePreserving (flip l a) (originalMeasure (NBox l)) (originalMeasure (NBox l)):=
 (MeasurePreserving.id (siteBoosts (NBox l))).prod (link_left (sheet a))
theorem ward {l n:ℕ}(hn:Odd n)(a:Axis)(A:ℕ)(t g:ℝ)(f:ℂ→ℂ):
 (∫p:Both (NBox l), polyakov a n p.2*f (model (step (l+1)) A t g p) ∂originalMeasure (NBox l))=0:=by
  let b(p:Both (NBox l)):=polyakov a n p.2*f (model (step (l+1)) A t g p)
  have E(p:Both (NBox l)):b (flip l a p)= -b p:=by
    obtain ⟨Y,U⟩:=p
    rw [flip_apply];simp only [b,line_sign,seam_invariance,hn.neg_one_pow,neg_one_mul,neg_mul,one_mul]
  have Z: (∫p,b p ∂originalMeasure (NBox l))= -(∫p,b p ∂originalMeasure (NBox l)):=by
    rw [←integral_neg];exact ((flip_law l a).integral_comp' b).symm.trans (integral_congr_ae (Eventually.of_forall E))
  change (∫p,b p ∂originalMeasure (NBox l))=0
  linear_combination Z/2
theorem ward_integrable {l:ℕ}(a:Axis)(n A:ℕ)(t g:ℝ){f:ℂ→ℂ}(hf:Integrable (fun p:Both (NBox l)=>f (model (step (l+1)) A t g p)) (originalMeasure (NBox l))):
 Integrable (fun p:Both (NBox l)=>polyakov a n p.2*f (model (step (l+1)) A t g p)) (originalMeasure (NBox l)):=by
  apply hf.bdd_mul ((line_cont l a n).comp continuous_snd).aestronglyMeasurable
  exact Eventually.of_forall (fun p=>line_bounded a n p.2)
#print axioms loop_twists
#print axioms ward
#print axioms ward_integrable
end LQG.Continuum.HanPolar
