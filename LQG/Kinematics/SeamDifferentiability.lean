import LQG.Kinematics.PiecewiseSpatialShear
import LQG.Kinematics.CarrierAutomorphisms
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Analytic.Uniqueness
/-! A genuine C¹ ambient diffeomorphism (with C¹ inverse) that falls
strictly outside the former whole-carrier group. The obstruction is
analytic continuation of an actual image of a horizontal line. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Seam
open PL Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
def hinge (x:ℝ):ℝ:=(max x 0)^2
theorem deriv_h (x:ℝ):HasDerivAt hinge (2*max x 0) x:=by
  have sq (t:ℝ):HasDerivAt (fun y:ℝ=>y^2) (2*t) t:=by simpa using hasDerivAt_pow 2 t
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_right h.le,mul_zero];apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht;simp [hinge,max_eq_right ht.le]
  · subst x;rw [max_self,mul_zero]
    have left:HasDerivWithinAt hinge 0 (Iic 0) 0:=(hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr (fun t ht=>by change t≤0 at ht;simp [hinge,max_eq_right ht]) (by simp [hinge])
    have right:HasDerivWithinAt hinge 0 (Ici 0) 0:=by
      have hs:HasDerivAt (fun y:ℝ=>y^2) 0 0:=by simpa using sq 0
      exact hs.hasDerivWithinAt.congr (fun t ht=>by change 0≤t at ht;simp [hinge,max_eq_left ht]) (by simp [hinge])
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using left.union right
  · rw [max_eq_left h.le];apply (sq x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht;simp [hinge,max_eq_left ht.le]
theorem hinge_c1:ContDiff ℝ 1 hinge:=by
  rw [contDiff_one_iff_deriv];refine ⟨fun x=>(deriv_h x).differentiableAt,?_⟩
  rw [show deriv hinge=(fun x:ℝ=>2*max x 0) from funext (fun x=>(deriv_h x).deriv)];fun_prop
theorem smooth_once (a:ℝ):ContDiff ℝ 1 (spatial a):=by
  have h:ContDiff ℝ 1 (amp a):=Real.contDiff_exp.comp (contDiff_const.mul hinge_c1)
  apply contDiff_pi.mpr;intro i;fin_cases i
  · exact contDiff_apply ℝ (fun _:Fin 3=>ℝ) (0:Fin 3)
  · exact (h.comp (contDiff_apply ℝ (fun _:Fin 3=>ℝ) (0:Fin 3))).mul (contDiff_apply ℝ (fun _:Fin 3=>ℝ) (1:Fin 3))
  · exact contDiff_apply ℝ (fun _:Fin 3=>ℝ) (2:Fin 3)
theorem inverse_smooth_once (a:ℝ):ContDiff ℝ 1 (homeo a).symm:=smooth_once (-a)
def offAxis:XGraph:=⟨fun _=>1,fun _=>0,analyticOnNhd_const,analyticOnNhd_const⟩
theorem outside (a:ℝ) (ha:a≠0):¬Symmetry.Preserves (spatial a):=by
  intro preserve;obtain ⟨k,hk⟩:=preserve (.X offAxis)
  have included (t:ℝ):∃s,point k s=spatial a (point (.X offAxis) t):=by
    change spatial a (point (.X offAxis) t)∈support k;rw [hk];exact mem_image_of_mem _ (mem_range_self _)
  cases k with
  | X c=>
    have eq (t:ℝ):c.y t=amp a t:=by
      obtain ⟨s,h⟩:=included t;have x:s=t:=congrFun h 0;subst s
      have y:=congrFun h 1;change c.y t=amp a t*1 at y;simpa using y
    have germ:c.y =ᶠ[𝓝 (-1:ℝ)] (fun _=>1):=by
      filter_upwards [gt_mem_nhds (show (-1:ℝ)<0 by norm_num)] with t ht;rw [eq,negative _ ht.le]
    have all:c.y=(fun _=>1):=c.ya.eq_of_eventuallyEq analyticOnNhd_const germ
    have e:=eq 1;rw [all,positive a zero_le_one,one_pow,mul_one] at e
    apply ha;apply Real.exp_injective;rw [Real.exp_zero];exact e.symm
  | Y x m b=>obtain ⟨s,e⟩:=included (x+1);have z:x=x+1:=congrFun e 0;linarith
  | Z x y=>obtain ⟨s,e⟩:=included (x+1);have z:x=x+1:=congrFun e 0;linarith
#print axioms smooth_once
#print axioms inverse_smooth_once
#print axioms outside
end LQG.Kinematics.Graph.Curved.Atlas.Seam

