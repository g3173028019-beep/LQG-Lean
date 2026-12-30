import LQG.Kinematics.PinnedGaussCharts
import Mathlib.Analysis.Analytic.Uniqueness
/-! The identity of an actual oriented anchored arc is exactly its
start, endpoint and unparametrized point set. For analytic x-graphs
this uses the real identity theorem, not an assumed path-label axiom. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def arc (i:Pin.Flag):Set Point:=point i.1 '' uIcc 0 i.2.val
private theorem middle {t:ℝ} (ne:t≠0):uIcc 0 t∈𝓝 (t/2):=by
  rcases lt_or_gt_of_ne ne with neg|pos
  · rw [uIcc_of_ge neg.le];exact Icc_mem_nhds (by linarith) (by linarith)
  · rw [uIcc_of_le pos.le];exact Icc_mem_nhds (by linarith) (by linarith)
private theorem x_eq (c d:XGraph) {t s:Pin.Nonzero} (eq:arc (.X c,t)=arc (.X d,s)):c=d:=by
  have matchAt (r:ℝ) (hr:r∈uIcc 0 t.val):point (.X c) r=point (.X d) r:=by
    have h:point (.X c) r∈arc (.X d,s):=eq ▸ mem_image_of_mem _ hr
    obtain ⟨k,_,e⟩:=h;have v:k=r:=congrFun e 0;exact v ▸ e.symm
  apply XGraph.ext
  · apply c.ya.eq_of_eventuallyEq d.ya (z₀:=t.val/2)
    filter_upwards [middle t.property] with r hr;exact congrFun (matchAt r hr) 1
  · apply c.za.eq_of_eventuallyEq d.za (z₀:=t.val/2)
    filter_upwards [middle t.property] with r hr;exact congrFun (matchAt r hr) 2
theorem arc_ext {i j:Pin.Flag} (src:Pin.src i=Pin.src j) (dst:Pin.dst i=Pin.dst j) (eq:arc i=arc j):i=j:=by
  rcases i with ⟨c,t⟩;rcases j with ⟨d,s⟩
  have site {a b:Track} {u v:Pin.Nonzero} (tr:a=b) (h:Pin.dst (a,u)=Pin.dst (b,v)):(a,u)=(b,v):=by
    subst b;exact Prod.ext rfl (Subtype.ext (point_inj a h))
  cases c with
  | X c=>cases d with
    | X d=>exact site (congrArg Track.X (x_eq c d eq)) dst
    | Y x m b=>exact False.elim (t.property ((show t.val=x from congrFun dst 0).trans (show (0:ℝ)=x from congrFun src 0).symm))
    | Z x y=>exact False.elim (t.property ((show t.val=x from congrFun dst 0).trans (show (0:ℝ)=x from congrFun src 0).symm))
  | Y x m b=>cases d with
    | X d=>exact False.elim (s.property ((show x=s.val from congrFun dst 0).symm.trans (show x=(0:ℝ) from congrFun src 0)))
    | Y v n w=>
      have hx:x=v:=congrFun src 0;have hb:m*0+b=n*0+w:=congrFun src 2
      have ht:t.val=s.val:=congrFun dst 1;have hm:m*t.val+b=n*s.val+w:=congrFun dst 2
      simp only [mul_zero,zero_add] at hb;rw [←ht,←hb] at hm
      have e:m=n:=mul_right_cancel₀ t.property (add_right_cancel hm)
      exact site (by rw [hx,hb,e]) dst
    | Z v w=>exact False.elim (t.property ((show t.val=w from congrFun dst 1).trans (show (0:ℝ)=w from congrFun src 1).symm))
  | Z x y=>cases d with
    | X d=>exact False.elim (s.property ((show x=s.val from congrFun dst 0).symm.trans (show x=(0:ℝ) from congrFun src 0)))
    | Y v n w=>exact False.elim (s.property ((show y=s.val from congrFun dst 1).symm.trans (show y=(0:ℝ) from congrFun src 1)))
    | Z v w=>
      have ex:x=v:=congrFun src 0;have ey:y=w:=congrFun src 1
      exact site (by rw [ex,ey]) dst
#print axioms arc_ext
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
