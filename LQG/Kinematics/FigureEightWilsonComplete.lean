import LQG.Kinematics.FigureEightWilsonModulus
/-! On the constructed two-loop family the mixed fundamental Wilson trace
is not just a necessary invariant: it is a complete Gauss orbit coordinate.
Equality is implemented by either the identity or the same explicit
half-turn that fixes the first petal. No local section of the orbit map
and no assertion about all possible field configurations is required. -/
namespace LQG.Kinematics.ClosedCarrier.RationalSpin.FigureEight

theorem second_plane (t:Rat) : (second t).val.a=0 ∧ (second t).val.d=0 := by
  change (Q.product (Q.product (rotor t).val unitI.val) (rotor t).val.bar).a=0 ∧
    (Q.product (Q.product (rotor t).val unitI.val) (rotor t).val.bar).d=0
  dsimp [Q.product,Q.bar,rotor,unitI];grind
theorem mixed_axis (t:Rat) : mixed t= -2*(second t).val.b := by
  change 2*(Q.product unitI.val (second t).val).a=_
  dsimp [Q.product,unitI];grind
theorem plane_norm (t:Rat) :
    (second t).val.b*(second t).val.b+(second t).val.c*(second t).val.c=1 := by
  have h:=(second t).property
  obtain ⟨a,d⟩:=second_plane t
  dsimp [Q.norm] at h;grind

theorem half_turn (g:U) : (unitI*g*unitI⁻¹).val=⟨g.val.a,g.val.b,-g.val.c,-g.val.d⟩ := by
  change Q.product (Q.product unitI.val g.val) unitI.val.bar=_
  apply Q.ext <;> dsimp [unitI,Q.product,Q.bar] <;> grind

theorem complete {u v:Rat} : Together u v ↔ mixed u=mixed v := by
  constructor
  · exact joint_invariant
  · intro e
    obtain ⟨au,du⟩:=second_plane u
    obtain ⟨av,dv⟩:=second_plane v
    have b : (second u).val.b=(second v).val.b := by rw [mixed_axis,mixed_axis] at e;grind
    have nu:=plane_norm u;have nv:=plane_norm v
    have h:((second v).val.c-(second u).val.c)*((second v).val.c+(second u).val.c)=0 := by grind
    rcases Rat.mul_eq_zero.mp h with z|z
    · have g:second v=second u := Subtype.ext (Q.ext (av.trans au.symm) b.symm (by grind) (dv.trans du.symm))
      exact ⟨1,by simp only [Laws.unitL,inv_unit,Laws.unitR],by simpa only [Laws.unitL,inv_unit,Laws.unitR] using g⟩
    · refine ⟨unitI,?_,?_⟩
      · simp only [Laws.assoc,Laws.inverseR,Laws.unitR]
      · apply Subtype.ext
        rw [half_turn]
        exact Q.ext (av.trans au.symm) b.symm (by dsimp;grind) (by dsimp;grind)

/-- For this family a Wilson loop that is sometimes treated as more
informative (the petal commutator) actually forgets the sign of the
mixed trace. The identity is evaluated on the group elements directly. -/
def commutator (g h:U) : U := g*h*g⁻¹*h⁻¹
theorem commutator_trace (t:Rat) :
    trace (commutator unitI (second t))=mixed t*mixed t-2 := by
  obtain ⟨a,d⟩:=second_plane t
  have n:=plane_norm t
  rw [mixed_axis]
  change 2*(Q.product (Q.product (Q.product unitI.val (second t).val) unitI.val.bar) (second t).val.bar).a=_
  dsimp [Q.product,Q.bar,unitI];grind

#print axioms complete
#print axioms commutator_trace
end LQG.Kinematics.ClosedCarrier.RationalSpin.FigureEight
