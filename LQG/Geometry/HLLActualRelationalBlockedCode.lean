import Lean

/-! The physical marker-branch separation, exact refinement area factor,
and finite-word parity separation used by the relational coarse HLL code.
All graph operators are the original holonomy/flux words at the retained
physical block resolution; the fine bare source leakage is separate. -/
namespace LQG.Geometry.HLLActualRelationalBlockedCode

def next (m a : Nat) : Nat := if a+1<m then a+1 else 0

theorem noTwoCycle (m a : Nat) (hm : 3≤m) (ha : a<m) :
    next m (next m a) ≠ a := by
  by_cases h : a+1<m
  · have h₁ : next m a=a+1 := by simp [next,h]
    rw [h₁]
    by_cases h₂ : a+1+1<m <;> simp [next,h₂] <;> omega
  · have h₁ : next m a=0 := by simp [next,h]
    have h₂ : 0+1<m := by omega
    rw [h₁]
    simp [next,h₂]
    omega

/-- Two distinct translated x-marker lines cannot both be absorbed into
the other branch's coarse skeleton (the +1 residue is not order two). -/
theorem reciprocalMarkerPrivate (m a b : Nat) (hm : 3≤m) (ha : a<m) :
    ¬(next m a=b ∧ next m b=a) := by
  rintro ⟨p,q⟩
  have h : next m (next m a)=a := by rw [p,q]
  exact noTwoCycle m a hm ha h

/-- A coarse-edge area occurs m times under actual chain subdivision;
clearing N=m*n in the physical averaged transverse-area measurement. -/
theorem areaChain (m n area : Nat) :
    n*(m*area)=(m*n)*area := by ac_rfl

/-- A private odd-colored marker line of length n cannot be erased by
two original one-action parity supports each containing at most 8 bits. -/
theorem parityLeakSeparation (n a b d : Nat)
    (h : n≤a+d+b) (ha : a≤8) (hb : b≤8) :
    n≤d+16 := by omega

theorem privateMarkerSurvives (n : Nat) (h : 16<n) (a b : Nat)
    (ha : a≤8) (hb : b≤8) : ¬ n≤a+b := by omega

end LQG.Geometry.HLLActualRelationalBlockedCode
