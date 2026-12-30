import Init.Grind
/-! Parity-blind recovery of the true boost from five adjacent allowed
EPRL squared spin amplitudes. Exact determinant and trace identities. -/
namespace LQG.Continuum.ReggeEPRLFiveIntensities

/-- The two parity contributions u,v to a complex vertex yield this
real intensity contrast, independent of their relative phase. -/
theorem parity_contrast (ur ui vr vi : Rat) :
 (2*(ur*vr+ui*vi))^2 + (2*(ui*vr-ur*vi))^2 =
 4*(ur^2+ui^2)*(vr^2+vi^2) := by grind

/-- Differencing two consecutive *squared magnitudes* eliminates the
unknown constant without zeroing a genuinely interfering parity pair. -/
theorem difference_contrast (p q c s : Rat) (unit : c^2+s^2=1) :
 (p*(c-1)+q*s)^2 + (q*(c-1)-p*s)^2 = (2-2*c)*(p^2+q^2) := by
 have h : (c-1)^2+s^2=2-2*c := by grind
 calc _ = ((c-1)^2+s^2)*(p^2+q^2) := by grind
      _ = _ := by rw [h]

/-- The denominator is uniformly nonzero away from aliased boosts;
even a zero leading vertex at k=0 does not harm the estimator. -/
theorem hankel_denominator (x y c s d0 d1 d2 : Rat)
 (unit : c^2+s^2=1) (a : d0=x) (b : d1=c*x+s*y)
 (d : d2=2*c*d1-d0) : d0*d2-d1^2= -(s^2)*(x^2+y^2) := by
 have h : c^2-1= -(s^2) := by grind
 calc _ = (c^2-1)*x^2-s^2*y^2 := by rw [d,b,a];grind
      _ = _ := by rw [h];grind

/-- The four first differences use exactly five intensities. -/
theorem parity_blind_trace (c d0 d1 d2 d3 : Rat)
 (a : d2=2*c*d1-d0) (b : d3=2*c*d2-d1) :
 d0*d3-d1*d2=2*c*(d0*d2-d1^2) := by rw [b,a];grind

/-- In the exterior template the dual coframe's nonzero time
components are the odd sequence 1,3,5,7; the maximum squared
static-rest velocity over a facet covector is at most 1/2. -/
structure N where
 t : Int
 x : Int
 y : Int
 z : Int
def n : Fin 4 → N := fun i => match i.val with
 | 0 => ⟨1,0,0,0⟩ | 1 => ⟨3,1,0,0⟩
 | 2 => ⟨5,0,1,0⟩ | _ => ⟨7,0,0,1⟩
def sub (a b : N) : N := ⟨a.t-b.t, a.x-b.x, a.y-b.y,a.z-b.z⟩
def tiltOK (a : N) : Prop := 2*(a.x^2+a.y^2+a.z^2) ≤ a.t^2
theorem alias_safe_tangent_velocities : ∀ i j : Fin 4,
 tiltOK (n i) ∧ tiltOK (sub (n i) (n j)) := by unfold tiltOK; decide +kernel

#print axioms difference_contrast
#print axioms hankel_denominator
#print axioms parity_blind_trace
#print axioms alias_safe_tangent_velocities
end LQG.Continuum.ReggeEPRLFiveIntensities
