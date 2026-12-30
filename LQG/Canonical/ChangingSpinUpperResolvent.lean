import LQG.Canonical.ChangingSpinLimitPoint
import LQG.Canonical.ChangingSpinResolventEnergy
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Filter Topology
open scoped InnerProductSpace NNReal
def shiftedGraph(g:ℝ)(z:ℂ):G g→L[ℂ] H:=((ContinuousLinearMap.snd ℂ H H)-z •(ContinuousLinearMap.fst ℂ H H)).comp (G g).subtypeL
theorem shiftedGraph_apply(g:ℝ)(z:ℂ)(p:G g):shiftedGraph g z p=(p:H×H).2-z •(p:H×H).1:=rfl
theorem shifted_closed(g c r:ℝ)(hr:0<r):IsClosed (Set.range (shiftedGraph g (spectralZ c r))) :=by
  let z:=spectralZ c r
  let K:ℝ≥0:=⟨1+1/r+‖z‖*(1/r),by positivity⟩
  letI : CompleteSpace (G g):=by unfold G;infer_instance
  have lb(p:G g):‖p‖≤(K:ℝ)*‖shiftedGraph g z p‖:=by
    rcases p with ⟨⟨x,y⟩,h⟩
    let f:=y-z •x
    have eq:y=z •x+f:=by dsimp [f];abel
    have h':(x,spectralZ c r •x+f)∈G g:=by rw [←eq];exact h
    have xb:‖x‖≤(1/r)*‖f‖:=by rw [one_div_mul_eq_div];apply (le_div_iff₀ hr).mpr;simpa only [mul_comm] using source_bound g c r h'
    have yb:‖y‖≤‖z‖*‖x‖+‖f‖:=by rw [eq];simpa only [norm_smul] using norm_add_le (z •x) f
    change max ‖x‖ ‖y‖≤(1+1/r+‖z‖*(1/r))*‖f‖
    have a:0≤(1/r)*‖f‖:=by positivity
    have b:0≤‖z‖*(1/r)*‖f‖:=by positivity
    exact max_le (by nlinarith only [xb,b,norm_nonneg f]) (by nlinarith only [yb,mul_le_mul_of_nonneg_left xb (norm_nonneg z),a])
  exact ((shiftedGraph g z).antilipschitz_of_bound (K:=K) lb).isClosed_range (shiftedGraph g z).uniformContinuous
theorem all_sources(g c r:ℝ)(hr:0<r)(f:H):∃u:H,(u,spectralZ c r •u+f)∈G g:=by
  let z:=spectralZ c r
  let M:Submodule ℂ H:=(shiftedGraph g z).toLinearMap.range
  have cl:IsClosed (M:Set H):=shifted_closed g c r hr
  have orth:Mᗮ=⊥:=by
    apply (Submodule.eq_bot_iff _).mpr;intro w hw
    have e:((starRingEnd ℂ) z).im≠0:=by simp [z,spectralZ,hr.ne']
    apply no_deficiency g e w;intro p
    have m:column g p-z •ket p∈M:=⟨⟨(ket p,column g p),graph_ket g p⟩,rfl⟩
    have a:=Submodule.inner_right_of_mem_orthogonal m hw
    rw [inner_sub_left,inner_smul_left,ket_eval] at a;exact sub_eq_zero.mp a
  have dense:Dense (M:Set H):=Submodule.dense_iff_topologicalClosure_eq_top.mpr (by rw [←M.orthogonal_orthogonal_eq_closure,orth,Submodule.bot_orthogonal_eq_top])
  have mf:f∈closure (M:Set H):=dense f
  rw [cl.closure_eq] at mf
  obtain ⟨p,e⟩:=mf
  change (p:H×H).2-z •(p:H×H).1=f at e
  refine ⟨(p:H×H).1,?_⟩
  have same:(p:H×H).2=z •(p:H×H).1+f:=by rw [←e];abel
  change ((p:H×H).1,z •(p:H×H).1+f)∈G g
  rw [←same];exact p.property
#print axioms shifted_closed
#print axioms all_sources
end
end LQG.Canonical.ChangingSpinTree
