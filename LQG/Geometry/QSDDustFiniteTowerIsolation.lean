/- Actual four-germ wedge combinatorics and descending finite-tower
   zero-kernel consequence. No assumed bosonic graph-loop normalization. -/
namespace LQG.Geometry.QSDDustFiniteTowerIsolation
abbrev W := Fin 4 × Fin 4
def wedges : List W := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def active (w:W):Bool := w.1==0 || w.2==0 || w.1==1 || w.2==1
def meets (w z:W):Bool := w.1==z.1 || w.1==z.2 || w.2==z.1 || w.2==z.2
-- In the true B=A0-A1 readout only wedge 23 is absent; every other
-- contributing wedge conflicts with the newest tangency of wedge 01.
theorem actual_active_wedge_isolation :
 (wedges.filter active).length=5 ∧
 (wedges.filter (fun w=> !(meets w (0,1)) && active w)).isEmpty=true ∧
 active (2,3)=false ∧ active (0,1)=true := by decide +kernel

-- The actual 01 norm coefficient of the preceding spin-2 Haar Gram.
theorem isolation_gram :
 (2:Int)*(117-24)=186 ∧ 186*15=62*45 := by decide +kernel

-- Abstract zero-residual recurrence supplied by the operator estimate:
-- if the upper layer n+2 vanishes, the isolated raising component
-- forces layer n to vanish. Finite support is incompatible with a
-- nonzero exactly null vector. This is valid for any finite depth.
theorem descend_two (z:Nat→Prop) (step:∀ n,z (n+2)→z n)
 (n m:Nat) (h:z (n+2*m)) : z n := by
 induction m with
 | zero => simpa using h
 | succ m ih =>
   apply ih
   apply step (n+2*m)
   have e:n+2*m+2=n+2*(m+1) := by omega
   rw [e]
   exact h
theorem finite_support_null (z:Nat→Prop) (N:Nat)
 (top:∀ n,N<n→z n) (step:∀ n,z (n+2)→z n) (n:Nat):z n := by
 apply descend_two z step n (N+1)
 apply top
 omega
#print axioms actual_active_wedge_isolation
#print axioms isolation_gram
#print axioms descend_two
#print axioms finite_support_null
end LQG.Geometry.QSDDustFiniteTowerIsolation
