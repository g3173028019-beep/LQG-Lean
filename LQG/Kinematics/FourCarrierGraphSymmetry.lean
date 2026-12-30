import LQG.Kinematics.AmbientHalfTurn
import LQG.Kinematics.FourValentGaussStates
/-! Four distinct polynomial carriers join the endpoints (0,0,0) and
(1,0,0). A spatial half-turn interchanges the y pair, fixes the z pair
as sets, and reverses *all* four directed edges. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.HalfTurn
open PL Set MeasureTheory
open Coupled (Idx Four)
set_option backward.isDefEq.respectTransparency false
def f (t:ℝ):ℝ:=t*(1-t)
def sign (i:Fin 2):ℝ:=if i=0 then 1 else -1
def profile:Idx→XGraph
  | .inl i=>⟨fun t=>sign i*f t,fun _=>0,by unfold f;fun_prop,analyticOnNhd_const⟩
  | .inr i=>⟨fun _=>0,fun t=>sign i*f t,analyticOnNhd_const,by unfold f;fun_prop⟩
def carrier (i:Idx):Track:=.X (profile i)
theorem carrier_inj:Function.Injective carrier:=by
  intro i j eq
  have e:=congrArg (fun c=>(point c 2 1,point c 2 2)) eq
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;> first | rfl | norm_num [point,carrier,profile,sign,f] at e
def edgeNet:Bundle.Net Idx where
  c:=⟨carrier,carrier_inj⟩
  v:=Digon.two ![(0:ℝ),0,0] ![1,0,0] (fun e=>zero_ne_one (congrFun e 0:(0:ℝ)=1))
  on_ i j:=by
    cases i with
    | inl k=>fin_cases j
             · exact ⟨0,by funext u;fin_cases u <;> simp [carrier,profile,f,point,Digon.two]⟩
             · exact ⟨1,by funext u;fin_cases u <;> simp [carrier,profile,f,point,Digon.two]⟩
    | inr k=>fin_cases j
             · exact ⟨0,by funext u;fin_cases u <;> simp [carrier,profile,f,point,Digon.two]⟩
             · exact ⟨1,by funext u;fin_cases u <;> simp [carrier,profile,f,point,Digon.two]⟩
def exchange:Idx→Idx
  | .inl i=>.inl i.rev
  | .inr i=>.inr i
theorem permutes (i:Idx):Symmetry.dest F (carrier i)=carrier (exchange i):=by
  rw [dest];apply congrArg Track.X
  cases i with
  | inl k=>fin_cases k <;> apply XGraph.ext <;> funext t <;> norm_num [profile,exchange,curved,sign,f,Fin.rev,carrier,track] <;> ring
  | inr k=>fin_cases k <;> apply XGraph.ext <;> funext t <;> norm_num [profile,exchange,curved,sign,f] <;> ring
theorem bank (w:Fresh.Bank) (i:Idx):Bundle.hol edgeNet (observe w) i=(w (carrier i,0))⁻¹*w (carrier i,1):=by
  rw [Bundle.hol,Bundle.edge,observe_realize];rfl
theorem frame (w:Fresh.Bank) (i:Idx) (t:ℝ):Symmetry.frame F w (carrier i,t)=w (carrier (exchange i),1-t):=by
  change w (Symmetry.dest F (carrier i),Symmetry.param F (carrier i) t)=_;rw [permutes,param];rfl
theorem reversed_edge (w:Fresh.Bank) (i:Idx):Bundle.hol edgeNet (Symmetry.pull F (observe w)) i=(Bundle.hol edgeNet (observe w) (exchange i))⁻¹:=by
  rw [Symmetry.lift,bank,bank,frame,frame];simp
def flip (z:Four):Four:=((z.1.2⁻¹,z.1.1⁻¹),(z.2.1⁻¹,z.2.2⁻¹))
theorem on_sample (w:Fresh.Bank):Coupled.sample edgeNet (Symmetry.pull F (observe w))=flip (Coupled.sample edgeNet (observe w)):=by
  simp only [Coupled.sample,Function.comp_apply,Coupled.order,reversed_edge,flip];rfl
#print axioms permutes
#print axioms reversed_edge
#print axioms on_sample
end LQG.Kinematics.Graph.Curved.Atlas.HalfTurn

