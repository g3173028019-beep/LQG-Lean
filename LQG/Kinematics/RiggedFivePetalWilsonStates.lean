import LQG.Kinematics.ExactWilsonWordPolynomials
import LQG.Kinematics.DistinctClosedPetalFlags
/-! Five closed spin-half Wilson petals with fixed endpoints but variable
tangent modulus furnish actual, nonzero Gauss-plus-Diff states. The
construction lives on the physical arc holonomy space via descent. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Tangents
open PL Set MeasureTheory Spin Orbits
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def link (s:ℝ) (i:Fin 5) (b:Bool):Word.Gfun (inventory s):=
  (Word.edge (atIndex s (i,b,false)))⁻¹*Word.edge (atIndex s (i,b,true))
def ringHol (s:ℝ) (i:Fin 5):Word.Gfun (inventory s):=link s i false*(link s i true)⁻¹
def fiveWilson (s:ℝ):Word.Zfun (inventory s):=∏i:Fin 5,Word.traced (ringHol s i)
theorem belongs (s:ℝ):fiveWilson s∈PW.graphSpan (inventory s):=by
  have links (i:Fin 5) (b:Bool):Word.Poly (link s i b):=Word.mul_poly (Word.inv_poly (Word.edge_poly _)) (Word.edge_poly _)
  apply (PW.graphAlgebra (inventory s)).prod_mem
  exact fun i _=>Word.trace_poly (Word.mul_poly (links i false) (Word.inv_poly (links i true)))
abbrev graph (s:ℝ):=Bipartite.Γ (inventory s)
def node (s:ℝ) (endp:Bool):Bipartite.sites (inventory s):=(graph s).target (atIndex s (0,false,endp))
theorem target (s:ℝ) (i:Fin 5) (b v:Bool):(graph s).target (atIndex s (i,b,v))=node s v:=by
  apply Subtype.ext;cases v <;> rfl
theorem source (s:ℝ) (i:Fin 5) (b:Bool):(graph s).source (atIndex s (i,b,true))=(graph s).source (atIndex s (i,b,false)):=by apply Subtype.ext;rfl
theorem gauge_link (s:ℝ) (i:Fin 5) (b:Bool) (w:inventory s→SU2) (g:Bipartite.sites (inventory s)→SU2):
    link s i b ((graph s).gauge g w)=g (node s false)*link s i b w*(g (node s true))⁻¹:=by
  change (g ((graph s).source _)*w (atIndex s (i,b,false))*(g ((graph s).target _))⁻¹)⁻¹ *
    (g ((graph s).source _)*w (atIndex s (i,b,true))*(g ((graph s).target _))⁻¹)=
    g (node s false)*((w (atIndex s (i,b,false)))⁻¹*w (atIndex s (i,b,true)))*(g (node s true))⁻¹
  rw [source,target,target];group
theorem gauge_five (s:ℝ):(graph s).GaugeInvariant (fiveWilson s):=by
  intro w g;unfold fiveWilson;simp only [ContinuousMap.prod_apply,Word.traced_apply]
  apply Finset.prod_congr rfl;intro i _
  change halfCharacter (link s i false ((graph s).gauge g w)*(link s i true ((graph s).gauge g w))⁻¹)=halfCharacter _
  rw [gauge_link,gauge_link,show ∀a b x y:SU2,(a*x*b⁻¹)*(a*y*b⁻¹)⁻¹=a*(x*y⁻¹)*a⁻¹ from by intros;group,Word.conj_trace];rfl
private theorem flat_edge {E:Type*} (j:E):Word.edge j (fun _=>1)=1:=rfl
private theorem flat_link (s:ℝ) (i:Fin 5) (b:Bool):link s i b (fun _=>1)=1:=by
  simp only [link,ContinuousMap.mul_apply,ContinuousMap.inv_apply,flat_edge,inv_one,mul_one]
private theorem flat_ring (s:ℝ) (i:Fin 5):ringHol s i (fun _=>1)=1:=by
  simp only [ringHol,ContinuousMap.mul_apply,ContinuousMap.inv_apply,flat_link,inv_one,mul_one]
theorem flat_five (s:ℝ):fiveWilson s (Bipartite.limit (inventory s) unitBank)=2^5:=by
  rw [show Bipartite.limit (inventory s) unitBank=(fun _=>1) from rfl]
  simp only [fiveWilson,ContinuousMap.prod_apply,Word.traced_apply,flat_ring,Word.unit_trace,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
def witness (s:ℝ):tests:=(genuine_test _ (belongs s) (gauge_five s)).choose
theorem reads (s:ℝ) (w:Bank):polynomial w (coeff (witness s))=fiveWilson s (Bipartite.limit _ w):=(genuine_test _ (belongs s) (gauge_five s)).choose_spec.2 w
theorem survives_five (s:ℝ):rig (witness s)≠0:=by apply survives;rw [reads,flat_five];norm_num
#print axioms gauge_five
#print axioms survives_five
end LQG.Kinematics.Graph.AnalyticLines.Tangents
