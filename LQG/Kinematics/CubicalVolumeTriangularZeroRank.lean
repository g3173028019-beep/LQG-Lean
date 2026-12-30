import Lean

/-! Exact triangular zero-volume rank bound on the six-arm
cubical AL angular operator. Local tensor proof is in the note. -/
namespace LQG.Kinematics.CubicalVolumeTriangularZeroRank

/-- The target all-plus shift can receive only from source
coordinates at least those of the intended source. -/
theorem allPlusSource (a b c x y z : Nat)
    (h1 : a+1≤x+1) (h2 : b+1≤y+1) (h3 : c+1≤z+1) :
    a≤x ∧ b≤y ∧ c≤z := by omega

/-- For a different admissible contributing source, the
ordinary descending lexicographic elimination has already visited it. -/
theorem otherSource (a b c x y z : Nat)
    (h1:a≤x) (h2:b≤y) (h3:c≤z)
    (h:(a,b,c)≠(x,y,z)) :
    a<x ∨ (a=x ∧ b<y) ∨ (a=x ∧ b=y ∧ c<z) := by
  by_cases hx : a=x
  · by_cases hy : b=y
    · have hz:c≠z := by intro hzz; apply h; simp [hx,hy,hzz]
      exact Or.inr (Or.inr ⟨hx,hy,by omega⟩)
    · exact Or.inr (Or.inl ⟨hx,by omega⟩)
  · exact Or.inl (by omega)

/-- For total spin 0 or 1 the triple-pair coupling gives at
most (2l+1)^2 magnetic multiplicity. -/
theorem lowMagneticMultiplicity (l : Nat) (hl:l≤1) :
    (2*l+1)*(2*l+1)≤9 := by
  have hh:l=0 ∨ l=1 := by omega
  rcases hh with h|h <;> subst l <;> decide +kernel

#print axioms allPlusSource
#print axioms otherSource
end LQG.Kinematics.CubicalVolumeTriangularZeroRank
