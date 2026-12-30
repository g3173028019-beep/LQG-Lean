import LQG.Canonical.ScalarClockBranch
/-! Direct elimination of the massless scalar from the actual pair
of canonical constraints (AALM II.14–20). h=Cgr/V, d=Dr/V,
r=π/V, g=qʳʳ, u=∂rφ. The plus, positive-clock branch is selected
by r>0 and r²≥g u², not a sign choice made after squaring. -/
namespace LQG.Canonical.ScalarClock
noncomputable section
def equations (h d g r u:ℝ):Prop:=h+(r^2+g*u^2)/2=0 ∧ d+r*u=0
theorem reconstruct (h d g:ℝ)(b:regular h (g*d^2)):
    let r:=value h (g*d^2);let u:= -d/r
    equations h d g r u ∧ 0<r ∧g*u^2<r^2:=by
  let f:=g*d^2;let r:=value h f;let s:=rad h f
  have rp:0<r:=value_pos b;have sp:0<s:=rad_pos b
  have re:r^2= -h+s:=value_sq b;have se:s^2=h^2-f:=rad_sq b
  have prod:r^2*(-h-s)=f:=by rw [re];nlinarith [se]
  have momentum:d+r*(-d/r)=0:=by field_simp [rp.ne'];ring
  have du:g*(-d/r)^2= -h-s:=by field_simp [rp.ne'];dsimp [f] at prod;linarith
  change equations h d g r (-d/r) ∧ 0<r ∧ g*(-d/r)^2<r^2
  refine ⟨⟨?_,momentum⟩,rp,?_⟩ <;>rw [du,re] <;>linarith
theorem unique_plus {h d g r u:ℝ}(b:regular h (g*d^2))(eq:equations h d g r u)
    (rp:0<r)(time:g*u^2≤r^2):
    r=value h (g*d^2) ∧u= -d/value h (g*d^2):=by
  obtain ⟨C,D⟩:=eq
  have hs:r^2+h=rad h (g*d^2):=by
    have pos:0≤r^2+h:=by linarith
    have e:(r^2+h)^2=h^2-g*d^2:=by
      have de:d= -(r*u):=by linarith
      rw [de];linear_combination (norm:=ring) 2*r^2*C
    nlinarith [e,rad_sq b,rad_pos b,sq_nonneg (r^2+h-rad h (g*d^2))]
  have rE:r=value h (g*d^2):=by nlinarith [value_pos b,value_sq b]
  refine ⟨rE,?_⟩;rw [←rE];apply (eq_div_iff rp.ne').2;linarith
#print axioms reconstruct
#print axioms unique_plus
end
end LQG.Canonical.ScalarClock
