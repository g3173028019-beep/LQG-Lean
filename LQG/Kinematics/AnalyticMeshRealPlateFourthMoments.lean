import LQG.Kinematics.AnalyticMeshPlateProbabilityGap
import LQG.Kinematics.AnalyticMeshRealPlateNoise
/-! Pinned ordinary matrix probability transfer of the weighted quartic
cumulant. The exact correction applies to real, signed test weights. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Noise
open MeasureTheory Set
open LQG.Kinematics.AnalyticMesh.FaceElimination
open LQG.Kinematics.AnalyticMesh.ManifoldReal
variable {K:Type}[Fintype K]
private theorem IntC {X:Type}[TopologicalSpace X][CompactSpace X][MeasurableSpace X][OpensMeasurableSpace X]
 {μ:Measure X}[IsFiniteMeasureOnCompacts μ]{f:X→ℝ}(c:Continuous f):Integrable f μ:=c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem first:(∫p,raw p ∂H)=0:=by simp only [raw,integral_const_mul,single.1,mul_zero]
theorem third:(∫p,(raw p)^3 ∂H)=0:=by
 let f:=fun p:SU2=>(raw p)^3
 have a:(fun p=>f (turn*p))=(fun p=> -f p):=by funext p;simp [f,minus_trace]
 have h:=integral_mul_left_eq_self (μ:=H) f turn;rw [a,integral_neg] at h;change (∫p,f p ∂H)=0;linarith
theorem polynomial (a b c d e:ℝ):
 (∫p:SU2,((((a+b*raw p)+c*(raw p)^2)+d*(raw p)^3)+e*(raw p)^4) ∂H)=a+c+2*e:=by
 have cb:Continuous (fun p:SU2=>b*raw p):=continuous_const.mul raw_cont
 have cc:Continuous (fun p:SU2=>c*(raw p)^2):=continuous_const.mul (raw_cont.pow 2)
 have cd:Continuous (fun p:SU2=>d*(raw p)^3):=continuous_const.mul (raw_cont.pow 3)
 have ce:Continuous (fun p:SU2=>e*(raw p)^4):=continuous_const.mul (raw_cont.pow 4)
 rw [integral_add (IntC (((continuous_const.add cb).add cc).add cd)) (IntC ce),
   integral_add (IntC ((continuous_const.add cb).add cc)) (IntC cd),
   integral_add (IntC (continuous_const.add cb)) (IntC cc),integral_add (integrable_const _) (IntC cb)]
 simp only [integral_const_mul,first,raw_second,third,raw_fourth,integral_const,probReal_univ,one_smul];ring
theorem local_four (a t K D:ℝ):
 (∫p:SU2,(a+t*raw p)^4+6*(a+t*raw p)^2*K+3*K^2-D ∂H)=
    a^4+6*a^2*(t^2+K)+3*(t^2+K)^2-(t^4+D):=by
 let A:=a^4+6*a^2*K+3*K^2-D
 let B:=4*a^3*t+12*a*t*K
 let C:=6*a^2*t^2+6*t^2*K
 have expand (p:SU2):(a+t*raw p)^4+6*(a+t*raw p)^2*K+3*K^2-D=
    ((((A+B*raw p)+C*(raw p)^2)+(4*a*t^3)*(raw p)^3)+t^4*(raw p)^4:=by dsimp [A,B,C];ring
 simp_rw [expand];rw [polynomial];dsimp [A,C];ring
theorem fin_fourth (n:ℕ)(w:Fin n→ℝ)(a:ℝ):
 (∫p,(a+linear w p)^4 ∂graphHaar (Fin n))=
 a^4+6*a^2*(∑i,(w i)^2)+3*(∑i,(w i)^2)^2-(∑i,(w i)^4):=by
 induction n generalizing a with
 | zero=>simp [linear]
 | succ n ih=>
   let ws:=fun i:Fin n=>w i.succ
   let G:=fun p:SU2×(Fin n→SU2)=>(a+w 0*raw p.1+linear ws p.2)^4
   have cG:Continuous G:=((continuous_const.add (continuous_const.mul (raw_cont.comp continuous_fst))).add ((linear_cont ws).comp continuous_snd)).pow 4
   have fub:(∫p,(a+linear w p)^4 ∂graphHaar (Fin (n+1)))=∫x:SU2,(∫y:Fin n→SU2,(a+w 0*raw x+linear ws y)^4 ∂graphHaar (Fin n)) ∂H:=by
     calc _=∫p,G p ∂(H.prod (graphHaar (Fin n))):=by
            rw [←((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>H) 0).symm).integral_comp']
            simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,linear,Fin.sum_univ_succ,
              Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero,G,ws,add_assoc]
          _=_:=integral_prod G (IntC cG)
   rw [fub];simp_rw [ih ws];rw [local_four]
   simp [Fin.sum_univ_succ,ws]
theorem fourth_moment (w:K→ℝ)(a:ℝ):
 (∫p,(a+linear w p)^4 ∂graphHaar K)=a^4+6*a^2*(∑i,(w i)^2)+3*(∑i,(w i)^2)^2-∑i,(w i)^4:=by
 let e:Fin (Fintype.card K)≃K:=(Fintype.equivFin K).symm
 let ws:=w∘e
 have eq:(∫p,(a+linear w p)^4 ∂graphHaar K)=(∫p,(a+linear ws p)^4 ∂graphHaar (Fin (Fintype.card K))):=by
   rw [←(measurePreserving_piCongrLeft (fun _:K=>H) e).integral_comp']
   congr 1;funext p;congr 2;unfold linear
   rw [←e.sum_comp];simp [ws,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
 rw [eq,fin_fourth]
 congr 1 <;> simp [ws,Function.comp_def,e.sum_comp]
def X (k:ℕ): (Arc Three→SU2)→ℝ:=macroscopic k (fun _=>pitch k)
theorem channel_four (k:ℕ):(∫A,(X k A)^4 ∂law)=3-(pitch k)^2:=by
 let w:=fun _:Grid.Faces (k+1)=>pitch k
 have t:(∫A,(X k A)^4 ∂law)=(∫p,(linear w p)^4 ∂graphHaar (Grid.Faces (k+1))):=
   (unit_joint k).integral_comp ((linear_cont w).pow 4).aestronglyMeasurable
 rw [t,←show (fun p=>(0+linear w p)^4)=(fun p=>(linear w p)^4) by simp, fourth_moment]
 simp [w,Grid.Faces,pitch];push_cast;field_simp <;> ring
#print axioms fourth_moment
#print axioms channel_four
end LQG.Kinematics.Graph.ManifoldAL.Plate.Noise
