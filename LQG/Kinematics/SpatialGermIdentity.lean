import LQG.Kinematics.AnchoredArcIdentity
import LQG.Kinematics.CarrierAutomorphisms
import Mathlib.Topology.LocallyConstant.Basic
/-! A one-sided germ on any genuine compact mixed-atlas arc fixes the
entire analytic carrier. In particular a later gluing of local quantum
transports cannot acquire an extra ambiguity at a spatial seam. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
inductive Side | left | right
def half : Side→ℝ→Set ℝ | .left,t=>Iic t | .right,t=>Ici t
def germ (s:Side) (t:ℝ):Filter ℝ:=𝓝[half s t] t
theorem open_piece {P:ℝ→Prop} (s:Side) (t:ℝ) (h:∀ᶠ r in germ s t,P r):∃u:ℝ,∀ᶠr in 𝓝 u,P r:=by
  obtain ⟨e,pos,inc⟩:=Metric.mem_nhdsWithin_iff.mp h
  cases s with
  | left=>
    refine ⟨t-e/2,?_⟩;filter_upwards [Ioo_mem_nhds (show t-e<t-e/2 by linarith) (show t-e/2<t by linarith)] with r hr
    exact inc ⟨by change |r-t|<e;rw [abs_lt];constructor <;> linarith [hr.1,hr.2],hr.2.le⟩
  | right=>
    refine ⟨t+e/2,?_⟩;filter_upwards [Ioo_mem_nhds (show t<t+e/2 by linarith) (show t+e/2<t+e by linarith)] with r hr
    exact inc ⟨by change |r-t|<e;rw [abs_lt];constructor <;> linarith [hr.1,hr.2],hr.1.le⟩
theorem analytic_coord (c:Track) (j:Fin 3):AnalyticOnNhd ℝ (fun t=>point c t j) univ:=by
  cases c with
  | X f=>fin_cases j;exact analyticOnNhd_id;exact f.ya;exact f.za
  | Y x a b=>fin_cases j;exact analyticOnNhd_const;exact analyticOnNhd_id;intro t _;change AnalyticAt ℝ (fun r:ℝ=>a*r+b) t;fun_prop
  | Z x y=>fin_cases j;exact analyticOnNhd_const;exact analyticOnNhd_const;exact analyticOnNhd_id
theorem analytic_param (c d:Track):AnalyticOnNhd ℝ (fun t=>coord d (point c t)) univ:=by
  cases d with | X f=>exact analytic_coord c 0 | Y x a b=>exact analytic_coord c 1 | Z x y=>exact analytic_coord c 2
theorem includes {c d:Track} (h:∀t,point d (coord d (point c t))=point c t):d=c:=by
  have ip:Function.Injective (fun t=>coord d (point c t)):=by intro s t e;apply point_inj c;exact (h s).symm.trans ((congrArg (point d) e).trans (h t))
  have same {k j:Track} (e:∀t,point k t=point j t):k=j:=support_injective (congrArg Set.range (funext e))
  have const_bad {f:ℝ→ℝ} (inj:Function.Injective f) (e:f 0=f 1):False:=zero_ne_one (inj e)
  cases c with
  | X a=>cases d with
    | X b=>exact same h
    | Y x m b=>have a:x=0:=congrFun (h 0) 0;have b:x=1:=congrFun (h 1) 0;exact False.elim (zero_ne_one (a.symm.trans b))
    | Z x y=>have a:x=0:=congrFun (h 0) 0;have b:x=1:=congrFun (h 1) 0;exact False.elim (zero_ne_one (a.symm.trans b))
  | Y x m b=>cases d with
    | X f=>exact False.elim (const_bad ip rfl)
    | Y a n k=>exact same h
    | Z a q=>have e:q=0:=congrFun (h 0) 1;have f:q=1:=congrFun (h 1) 1;exact False.elim (zero_ne_one (e.symm.trans f))
  | Z x y=>cases d with
    | X f=>exact False.elim (const_bad ip rfl)
    | Y a n k=>exact False.elim (const_bad ip rfl)
    | Z a b=>exact same h
theorem carrier_unique {c d:Track} (s:Side) (t:ℝ) (h:∀ᶠr in germ s t,point d (coord d (point c r))=point c r):d=c:=by
  obtain ⟨u,g⟩:=open_piece s t h
  apply includes;intro r;funext j
  let p:=fun r=>coord d (point c r)
  have a:AnalyticOnNhd ℝ (fun r=>point d (p r) j) univ:=(analytic_coord d j).comp (analytic_param c d) (Set.mapsTo_univ _ _)
  have e:(fun r=>point d (p r) j)=(fun r=>point c r j):=a.eq_of_eventuallyEq (analytic_coord c j) (g.mono (fun r hr=>congrFun hr j))
  exact congrFun e r
#print axioms carrier_unique
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff
