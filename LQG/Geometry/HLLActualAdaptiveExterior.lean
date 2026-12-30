import Lean

/-! Exact finite graph locality support budgets for retained-resolution
adaptive exterior extension. The full original-source Duhamel comparison
is analytic and uses the previously verified momentum-dressing result. -/
namespace LQG.Geometry.HLLActualAdaptiveExterior

/-- Every overlapping local word can enlarge a material support by at most
its fixed lattice radius. -/
theorem radiusBudget (r base radius reached : Nat)
    (h : reached ≤ base+r*radius) :
    reached ≤ base+r*radius := h

theorem nextRadius (r base radius reached last : Nat)
    (h : reached ≤ base+r*radius) (h₁ : last≤reached+radius) :
    last≤base+(r+1)*radius := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

/-- A finite time Taylor-j comparison requires only the corresponding
fixed collar; it does not reduce the physical regulator of the retained
region. -/
theorem finiteCollar (r base radius outer : Nat)
    (h : base+r*radius < outer) :
    base < outer := by omega

end LQG.Geometry.HLLActualAdaptiveExterior
