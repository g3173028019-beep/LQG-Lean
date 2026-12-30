import LQG.Kinematics.CurvedFluxGroup
import LQG.Kinematics.IsolatingPlane
/-! A geometric test that cannot arise on one affine segment: the
embedded parabola (t,t²,0) leaves and re-enters the positive side of
y=1. Both endpoints have the same positive height. Two actual
nonabelian holonomies are inserted in order with opposite exponents. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Parabolic
open PL Set
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
abbrev c:=parabola.analytic
abbrev n:=Surface.level 1 1
abbrev S:=levelOfPlane n
theorem hval (u:ℝ):height S c u=u^2-1:=by simp [height,levelOfPlane,n,Surface.level_val,c,aSite,Curve.analytic,parabola,evalFn]
theorem proper:¬contained S c:=by intro eq;have H:=congrFun eq 0;change height S c 0=0 at H;rw [hval] at H;norm_num at H
theorem zero_iff (u:ℝ):height S c u=0 ↔ u=(-1:ℝ) ∨ u=1:=by
  rw [hval];constructor
  · intro eq;have p:(u+1)*(u-1)=0:=by nlinarith
    rcases mul_eq_zero.mp p with l|r;left;linarith;right;linarith
  · rintro (rfl|rfl) <;> norm_num
theorem signL:plusLeft S c (-1):=by
  apply (germ_left (S:=S) (c:=c) (show (-3/2:ℝ)∈Ioo (-2) (-1) by constructor <;> norm_num) ?_).mpr
  · rw [hval];norm_num
  · intro z hz h;rcases (zero_iff z).mp h with eq|eq <;> rcases hz with ⟨l,r⟩ <;> linarith
theorem signR:plusRight S c 1:=by
  apply (germ_right (S:=S) (c:=c) (show (3/2:ℝ)∈Ioo 1 2 by constructor <;> norm_num) ?_).mpr
  · rw [hval];norm_num
  · intro z hz h;rcases (zero_iff z).mp h with eq|eq <;> rcases hz with ⟨l,r⟩ <;> linarith
theorem inside:¬plusRight S c (-1) ∧ ¬plusLeft S c 1:=by
  have mid:(0:ℝ)∈Ioo (-1) 1:=by constructor <;> norm_num
  have free:∀z∈Ioo (-1:ℝ) 1,height S c z≠0:=by
    intro z hz h;rcases (zero_iff z).mp h with eq|eq <;> rcases hz with ⟨l,r⟩ <;> linarith
  rw [germ_right mid free,germ_left mid free,hval];norm_num
private theorem clear {a b:ℝ} (l:(-1:ℝ)∉Ioo a b) (r:(1:ℝ)∉Ioo a b):∀x∈Ioo a b,x∉contacts S (c,a,b):=by
  intro x hx hit;rcases (zero_iff x).mp (((is_contact (q:=(c,a,b)) proper).mp hit).2) with eq|eq
  · exact l (eq ▸ hx)
  · exact r (eq ▸ hx)
theorem double (v:Seed) (h:Point→SU2):
    Flux.plane n h (connection v) (arc c (-2) 2)=
    connection v (arc c (-2) (-1))*(h (aSite c (-1)))⁻¹*connection v (arc c (-1) 1)*
      h (aSite c 1)*connection v (arc c 1 2):=by
  let A (s t:ℝ):=Flux.all S h (connection v) (arc c s t)
  have split:A (-2) 2=A (-2) (-1)*(A (-1) 1*A 1 2):=by
    rw [show A (-1) 1*A 1 2=A (-1) 2 from Flux.join S h v c _ _ _,show A (-2) (-1)*A (-1) 2=A (-2) 2 from Flux.join S h v c _ _ _]
  change A (-2) 2=_
  rw [split]
  unfold A
  rw [Flux.link S h _ c (by norm_num :(-2:ℝ)<(-1:ℝ)) (clear (by simp) (by norm_num)) (Flux.one_unit ..) (Flux.one_unit ..),
    Flux.link S h _ c (by norm_num :(-1:ℝ)<1) (clear (by simp) (by simp)) (Flux.one_unit ..) (Flux.one_unit ..),
    Flux.link S h _ c (by norm_num :(1:ℝ)<2) (clear (by norm_num) (by simp)) (Flux.one_unit ..) (Flux.one_unit ..)]
  norm_num [Flux.factor,Flux.active,proper,hval,signL,signR,inside.1,inside.2];group
theorem endpoint_test (v:Seed) (h:Point→SU2) (hL:h (aSite c (-1))=1) (hR:h (aSite c 1)≠1):
    Flux.plane n h (connection v) (arc c (-2) 2)≠connection v (arc c (-2) 2):=by
  intro eq;rw [double,hL,inv_one,mul_one,arc_join] at eq
  have cut:=arc_join v c (-2) 1 2
  rw [←cut] at eq
  have hh:=mul_right_cancel eq
  exact hR (mul_left_cancel (hh.trans (mul_one _).symm))
#print axioms double
#print axioms endpoint_test
end LQG.Kinematics.Graph.Curved.Parabolic
