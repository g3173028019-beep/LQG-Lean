import LQG.Kinematics.SphereParabolaGerms
/-! Four ordered noncommuting insertions for a round sphere, directly in
a Wilson path, not an abelian count of algebraic intersection numbers. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.SphereCuts
open PL Set
set_option backward.isDefEq.respectTransparency false
theorem full_transport (v:Seed) (h:Point→SU2):
    GeneralSurface.surface S h (connection v) (arc C (-3) 3)=
    connection v (arc C (-3) (-2))*(h (aSite C (-2)))⁻¹*connection v (arc C (-2) (-1))*
    h (aSite C (-1))*connection v (arc C (-1) 1)*(h (aSite C 1))⁻¹*
    connection v (arc C 1 2)*h (aSite C 2)*connection v (arc C 2 3):=by
  let A (s t:ℝ):=Flux.all S h (connection v) (arc C s t)
  have join (a b c:ℝ):A a b*A b c=A a c:=Flux.join S h v C _ _ _
  have split:A (-3) 3=A (-3) (-2)*A (-2) (-1)*A (-1) 1*A 1 2*A 2 3:=by rw [join,join,join,join]
  change A (-3) 3=_
  rw [split];unfold A
  rw [Flux.link S h _ C (by norm_num :(-3:ℝ)<(-2:ℝ)) (adapted freeL) (Flux.one_unit ..) (Flux.one_unit ..),
    Flux.link S h _ C (by norm_num :(-2:ℝ)<(-1:ℝ)) (adapted freeA) (Flux.one_unit ..) (Flux.one_unit ..),
    Flux.link S h _ C (by norm_num :(-1:ℝ)<1) (adapted freeB) (Flux.one_unit ..) (Flux.one_unit ..),
    Flux.link S h _ C (by norm_num :(1:ℝ)<2) (adapted freeC) (Flux.one_unit ..) (Flux.one_unit ..),
    Flux.link S h _ C (by norm_num :(2:ℝ)<3) (adapted freeR) (Flux.one_unit ..) (Flux.one_unit ..)]
  norm_num [Flux.factor,Flux.active,proper,height_eq,outer.1,outer.2,left.1,left.2,middle.1,middle.2,right.1,right.2]
  group
theorem detects (v:Seed) (h:Point→SU2) (a:h (aSite C (-2))=1) (b:h (aSite C (-1))=1)
    (c:h (aSite C 1)=1) (d:h (aSite C 2)≠1):
    GeneralSurface.surface S h (connection v) (arc C (-3) 3)≠connection v (arc C (-3) 3):=by
  intro eq;rw [full_transport,a,b,c] at eq;simp only [inv_one,mul_one,arc_join] at eq
  have cut:=arc_join v C (-3) 2 3
  rw [←cut] at eq
  exact d (mul_left_cancel ((mul_right_cancel eq).trans (mul_one _).symm))
#print axioms full_transport
#print axioms detects
end LQG.Kinematics.Graph.Curved.SphereCuts
