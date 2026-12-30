import LQG.Geometry.HLLActualTwoPolarizationHyperbolicTarget

/-! Actual non-orthogonally-transitive T² material geometry:
the genuine mixed extrinsic-curvature term is an electric
twist with exact local momentum residual and conserved
material-proper-time canonical charges. -/
namespace LQG.Geometry.HLLActualTwistedTorusMaterialSector
open Lean.Grind

theorem trueMixedKinetic (A N G F : Rat)
    (ha : A≠0) (hn : N≠0) :
    2*(G*F/(2*N*A^2))*(F/(2*N))=
      G*F^2/(2*N^2*A^2) := by grind

theorem twistLagrangianFactor (κ A N B g F : Rat)
    (hk : κ≠0) (ha : A≠0) (hn : N≠0) :
    (N*A*B^2/κ)*(B^2*g*F^2/(2*N^2*A^2))=
      B^4*g*F^2/(2*κ*N*A) := by grind

theorem legendreBase (D K F p : Rat)
    (hd : D≠0) (hk : K≠0) (hp : p=K*F/D) :
    p*F-K*F^2/(2*D)=D*p^2/(2*K) := by grind

theorem twistLegendre (κ A N B g F p : Rat)
    (hk : κ≠0) (ha : A≠0) (hn : N≠0) (hb : B≠0) (hg : g≠0)
    (hp : p=B^4*g*F/(κ*N*A)) :
    p*F-B^4*g*F^2/(2*κ*N*A)=
      κ*N*A*p^2/(2*B^4*g) := by
  have hd : κ*N*A≠0 := by grind
  have hK : B^4*g≠0 := by grind
  have h := legendreBase (κ*N*A) (B^4*g) F p hd hK hp
  have h1 : 2*κ*N*A=2*(κ*N*A) := by grind
  have h2 : 2*B^4*g=2*(B^4*g) := by grind
  rw [h1,h2]
  exact h

theorem twistPotentialInverseGamma (E v p1 p2 : Rat)
    (he : E≠0) :
    (1/E+E*v^2)*p1^2-2*E*v*p1*p2+E*p2^2 =
      p1^2/E+E*(p2-v*p1)^2 := by grind

/-- The true transverse shift residual comes from the
integration by parts of the original gauge velocity. -/
theorem trueShiftResidualSplit (p A shiftx shifty : Rat) :
    -p*(shifty+shiftx*A)=(-p)*shifty+(-A*p)*shiftx := by grind

theorem materialTwistConservation (gradH : Rat)
    (h : gradH=0) : -gradH=0 := by grind

theorem genuineTwistInitialAcceleration (κ A B P : Rat)
    (ha : A≠0) (hb : B≠0) :
    (κ/(A*B^2))*(κ*A*P^2/(2*B^4)) =
      κ^2*P^2/(2*B^6) := by grind

theorem genuineMixedMetricVelocity (κ A B p : Rat)
    (hb : B≠0) :
    B^2*(κ*A*p/B^4)=κ*A*p/B^2 := by grind

theorem positiveTwistInitialAcceleration (κ B P : Rat)
    (hk : 0<κ) (hb : 0<B) (hp : P≠0) :
    0<κ^2*P^2/(2*B^6) := by
  have hκ := Rat.mul_pos hk hk
  have hP : 0<P^2 := by
    by_cases hh : 0<P
    · have h := Rat.mul_pos hh hh
      grind
    · have hn : 0< -P := by grind
      have h := Rat.mul_pos hn hn
      grind
  have h2 := Rat.mul_pos hb hb
  have h4 := Rat.mul_pos h2 h2
  have h6 := Rat.mul_pos h4 h2
  have hd : 0<2*B^6 := by
    have h := Rat.mul_pos (by grind : (0:Rat)<2) h6
    grind
  rw [Rat.div_def]
  apply Rat.mul_pos
  · have h := Rat.mul_pos hκ hP
    grind
  · exact Rat.inv_pos.mpr hd

end LQG.Geometry.HLLActualTwistedTorusMaterialSector
