import LQG.Kinematics.MarkedProjectiveVertexModulus
import LQG.Kinematics.IntrinsicDiffFlagStabilizers
/-! Actual polynomial arcs with common endpoints O,P. Pairs of carriers
per tangent direction are available for closed, colored petal graphs;
the endpoint tangent is independent of the quadratic thickening. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Tangents
open PL Set
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
def bump (t:ℝ):ℝ:=t*(1-t)
def place (a b e t:ℝ):Point:=![t,a*bump t,b*bump t+e*(bump t)^2]
def leaf (s:ℝ) (i:Fin 5) (e:ℝ):Chart where
  path:=place (dirs s i 1) (dirs s i 2) e
  clock x:=x 0
  analytic_path:=by
    intro t _;apply analyticAt_pi_iff.mpr;intro k;fin_cases k
    · exact analyticAt_id
    · change AnalyticAt ℝ (fun r:ℝ=>dirs s i 1*(r*(1-r))) t;fun_prop
    · change AnalyticAt ℝ (fun r:ℝ=>dirs s i 2*(r*(1-r))+e*(r*(1-r))^2) t;fun_prop
  analytic_clock:=fun p _=>((LinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) 0).toContinuousLinearMap).analyticAt p
  read _:=rfl
def corner:Point:=![1,0,0]
theorem begins (s:ℝ) (i:Fin 5) (e:ℝ):(leaf s i e).path 0=0:=by funext j;fin_cases j <;> simp [leaf,place,bump]
theorem ends (s:ℝ) (i:Fin 5) (e:ℝ):(leaf s i e).path 1=corner:=by funext j;fin_cases j <;> simp [leaf,place,bump,corner]
theorem jet (s:ℝ) (i:Fin 5) (e:ℝ):deriv (leaf s i e).path 0=dirs s i:=by
  apply HasDerivAt.deriv;apply hasDerivAt_pi.mpr;intro a
  have db:HasDerivAt bump 1 0:=by
    change HasDerivAt (fun t:ℝ=>t*(1-t)) 1 0
    simpa [Pi.mul_def,Pi.sub_def,id_def] using ((hasDerivAt_id (0:ℝ)).mul ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id (0:ℝ))))
  fin_cases a
  · have x:dirs s i 0=1:=by fin_cases i <;> rfl
    change HasDerivAt (fun t:ℝ=>t) (dirs s i 0) 0;rw [x];exact hasDerivAt_id 0
  · change HasDerivAt (fun t=>(dirs s i 1)*bump t) (dirs s i 1) 0
    simpa using db.const_mul (dirs s i 1)
  · change HasDerivAt (fun t=>(dirs s i 2)*bump t+e*(bump t)^2) (dirs s i 2) 0
    simpa [bump,Pi.add_def] using (db.const_mul (dirs s i 2)).add ((db.pow 2).const_mul e)
def flagAt (s:ℝ) (i:Fin 5) (e:ℝ):Flag:=⟨(leaf s i e).line,0,begins s i e ▸ mem_range_self 0⟩
def flagEnd (s:ℝ) (i:Fin 5) (e:ℝ):Flag:=⟨(leaf s i e).line,corner,ends s i e ▸ mem_range_self 1⟩
def petalArc (s:ℝ) (i:Fin 5) (e:ℝ):Arc:=⟨_,0,corner,(flagAt s i e).lies,(flagEnd s i e).lies⟩
theorem immutable {s t:ℝ} (F:Diff) (a b:Fin 5→ℝ)
    (eq:∀i,(flagAt s i (a i)).move F=flagAt t i (b i)):s=t:=by
  apply actual_modulus F (fun i=>leaf s i (a i)) (fun i=>leaf t i (b i)) 0 0
    (fun i=>begins ..) (fun i=>begins ..) (congrArg Flag.x (eq 0)) (fun i=>jet ..) (fun i=>jet ..)
  exact fun i=>congrArg Flag.c (eq i)
#print axioms jet
#print axioms immutable
end LQG.Kinematics.Graph.AnalyticLines.Tangents
