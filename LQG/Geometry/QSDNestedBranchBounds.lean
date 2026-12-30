namespace LQG.Geometry.QSDNestedBranchBounds
-- Validated finite-branch singular lower margins, expressed in thousandths.
theorem retains_rank (s err : Int) (a : 972 ≤ s) (b : err ≤ 913) :
 59 ≤ s-err := by omega
theorem distinguishes (entry err : Int) (a : 185977 ≤ entry) (b : err ≤ 913) :
 185064 ≤ entry-err := by omega
theorem no_erased_stub (old cuts spins : Nat) (h : old=3) (k : cuts≤2)
 (p : old≤spins+cuts) : 1≤spins := by omega
#print axioms retains_rank
end LQG.Geometry.QSDNestedBranchBounds
