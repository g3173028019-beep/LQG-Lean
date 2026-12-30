import Std.Tactic

/-! At a=c the escape cone is exactly one time-like wedge, not a
transverse open null shell. The light-front chart r=P+s converts the
true comparison density of the original coupled reducing space to
dr dE/(2 c r). The next theorems track both endpoints, not a
vanishing relative velocity argument. -/
namespace LQG.Phenomenology.ExponentialCriticalEscapeThreshold
open Lean.Grind

/-- Signed scalar momentum in the escaping wedge is -P,
signed volume momentum is -s/c. -/
def vol (r E : Rat) : Rat := (r-E*r⁻¹)/2
def scalar (r E : Rat) : Rat := (r+E*r⁻¹)/2

theorem critical_cone (c k p : Rat) (hc : 0<c) :
    (-2*c^2*k>0 ∧ -2*c^2*k+2*c*p<0) ↔ (0<(-c*k) ∧ -c*k<(-p)) := by
  have hc2 : 0<2*c := by grind
  have h₁ : -2*c^2*k=(2*c)*(-c*k) := by grind
  have h₂ : -2*c^2*k+2*c*p=(2*c)*((-c*k)-(-p)) := by grind
  rw [h₂,h₁]
  constructor
  · intro ⟨a,b⟩
    constructor
    · by_cases h : 0< -c*k
      · exact h
      · have q := Rat.mul_le_mul_of_nonneg_left (show -c*k≤0 by grind) (show 0≤2*c by grind)
        grind
    · by_cases h : -c*k< -p
      · exact h
      · have q := Rat.mul_nonneg (show 0≤2*c by grind) (show 0≤(-c*k)-(-p) by grind)
        grind
  · intro ⟨a,b⟩
    have neg := Rat.mul_lt_mul_of_pos_left (show (-c*k)-(-p)<0 by grind) hc2
    exact ⟨Rat.mul_pos hc2 a,by grind⟩

theorem energy_wedge (s P : Rat) (hs : 0<s) (hP : s<P) : 0<P^2-s^2 := by
  have pos := Rat.mul_pos (show 0<P-s by grind) (show 0<P+s by grind)
  grind

theorem recovered_coordinates (s P : Rat) (hs : 0<s) (hP : s<P) :
    vol (P+s) (P^2-s^2)=s ∧ scalar (P+s) (P^2-s^2)=P := by
  have inv := Rat.mul_inv_cancel (P+s) (by grind)
  have fact : P^2-s^2=(P-s)*(P+s) := by grind
  have off : (P^2-s^2)*(P+s)⁻¹=P-s := by rw [fact]; calc
    (P-s)*(P+s)*(P+s)⁻¹ = (P-s)*((P+s)*(P+s)⁻¹) := by grind
    _ = _ := by rw [inv]; grind
  unfold vol scalar; rw [off]; grind

theorem original_energy (c r E : Rat) (hc : 0<c) (hr : 0<r) :
    (-scalar r E)^2-c^2*(-vol r E*c⁻¹)^2=E := by
  have inv := Rat.mul_inv_cancel r (by grind)
  have ic := Rat.mul_inv_cancel c (by grind)
  have eqc : c^2*(-vol r E*c⁻¹)^2=(vol r E)^2 := by
    calc
      c^2*(-vol r E*c⁻¹)^2=(vol r E)^2*(c*c⁻¹)*(c*c⁻¹) := by grind
      _ = _ := by rw [ic]; grind
  rw [eqc]; unfold scalar vol
  calc
    _ = E*(r*r⁻¹) := by grind
    _ = _ := by rw [inv]; grind

theorem admissible (E r : Rat) (hE : 0<E) (hr : 0<r) (openEdge : E<r^2) :
    0<vol r E ∧ vol r E<scalar r E := by
  have pos := Rat.inv_pos.mpr hr
  have s := Rat.mul_lt_mul_of_pos_right openEdge pos
  have inv := Rat.mul_inv_cancel r (by grind)
  have eq : r^2*r⁻¹=r := by calc
    r^2*r⁻¹ = r*(r*r⁻¹) := by grind
    _ = _ := by rw [inv]; grind
  rw [eq] at s
  have pp := Rat.mul_pos hE pos
  unfold vol scalar; grind

/-- The actual scalar magnitude and the chart radius always differ
by at most a factor two, uniformly up to the singular apex. -/
theorem scalar_readout_compare (r E : Rat) (hr : 0<r) (hE : 0≤E) (edge : E≤r^2) :
    r/2≤scalar r E ∧ scalar r E≤r := by
  have inv := Rat.mul_inv_cancel r (by grind)
  have pos := Rat.inv_pos.mpr hr
  have q := Rat.mul_le_mul_of_nonneg_right edge (show 0≤r⁻¹ by grind)
  have q0 := Rat.mul_nonneg hE (show 0≤r⁻¹ by grind)
  have eq : r^2*r⁻¹=r := by calc
    r^2*r⁻¹ = r*(r*r⁻¹) := by grind
    _ = _ := by rw [inv]; grind
  rw [eq] at q; unfold scalar; grind

/-- In coordinates (r,E) the determinant d(s,P)/d(r,E) is
positive exactly 1/(2r), independent of E, not 1/(2P) dr dE. -/
theorem endpoint_jacobian (r E : Rat) :
    ((1+E*(r⁻¹)^2)/2)*(r⁻¹/2)-
      ((-r⁻¹)/2)*((1-E*(r⁻¹)^2)/2)=r⁻¹/2 := by grind

/-- The coordinate error for bounded-gradient ambient preparations is
E/r (sum of the two magnitudes); integration against dr/r from
sqrt(E) therefore costs only O(sqrt(E)). -/
theorem shell_trace_error (r E : Rat) :
    vol r 0-vol r E=E*r⁻¹/2 ∧ scalar r E-scalar r 0=E*r⁻¹/2 := by
  unfold vol scalar; grind

end LQG.Phenomenology.ExponentialCriticalEscapeThreshold
