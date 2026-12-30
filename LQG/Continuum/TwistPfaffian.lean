import LQG.Continuum.TwistRelations
/-! SU(2) four-cycle twist selection rule, derived from actual matrices.
Compare P. van Baal CMP 92 (1983) 1; González-Arroyo hep-th/9807108
§4.2 Eqs.22,35. Signs are exponents in F₂; κ is the 4×4 Pfaffian. -/
noncomputable section
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph
def pf (ab ac ad bc bd cd:F):F:=ab*cd+ac*bd+ad*bc

private theorem pivot {A B C D:SU2} {ac ad bc bd cd:F} (hAB:Rel 1 A B)
    (hAC:Rel ac A C) (hAD:Rel ad A D) (hBC:Rel bc B C) (hBD:Rel bd B D) (hCD:Rel cd C D):
    cd+ac*bd+ad*bc=0:=by
  have hb:A*B≠B*A:=by intro h;exact one_ne_zero (hAB.unique (rel_zero.mpr h))
  have hc:A*(C*pick ac B)=(C*pick ac B)*A:=by
    have h:=hAC.right (hAB.pickRight ac)
    simpa [CharTwo.add_self_eq_zero] using h
  have hd:A*(D*pick ad B)=(D*pick ad B)*A:=by
    have h:=hAD.right (hAB.pickRight ad)
    simpa [CharTwo.add_self_eq_zero] using h
  have hz:Rel 0 B B:=rel_zero.mpr rfl
  have hbase:=commuting_centralizer A B (C*pick ac B) (D*pick ad B) hb hc hd
  have rule:Rel ((cd+ad*bc)+(ac*bd+(ad*(ac*0)))) (C*pick ac B) (D*pick ad B):=
    (hCD.right (hBC.swap.pickRight ad)).left ((hBD.pickLeft ac).right ((hz.pickLeft ac).pickRight ad))
  have he:=rule.unique (rel_zero.mpr hbase)
  simpa only [mul_zero,add_zero,add_assoc,add_left_comm,add_comm] using he

theorem pfaffian_zero {A B C D:SU2} {ab ac ad bc bd cd:F} (hAB:Rel ab A B)
    (hAC:Rel ac A C) (hAD:Rel ad A D) (hBC:Rel bc B C) (hBD:Rel bd B D) (hCD:Rel cd C D):
    pf ab ac ad bc bd cd=0:=by
  rcases binary ab with rfl|rfl
  · rcases binary ac with rfl|rfl
    · rcases binary ad with rfl|rfl
      · simp [pf]
      · simpa [pf] using pivot hAD hAB hAC hBD.swap hCD.swap hBC
    · simpa [pf,add_comm,add_left_comm,add_assoc] using pivot hAC hAB hAD hBC.swap hCD hBD
  · simpa [pf] using pivot hAB hAC hAD hBC hBD hCD

theorem no_double_pair {A B C D:SU2} (hAB:Rel 1 A B) (hAC:Rel 0 A C)
    (hAD:Rel 0 A D) (hBC:Rel 0 B C) (hBD:Rel 0 B D):¬Rel 1 C D:=by
  intro h;have hf:=pfaffian_zero hAB hAC hAD hBC hBD h;simp [pf] at hf
#print axioms pfaffian_zero
#print axioms no_double_pair
end LQG.Continuum.Sheet.Twist
