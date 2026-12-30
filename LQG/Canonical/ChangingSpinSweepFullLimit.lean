import LQG.Canonical.ChangingSpinSweepLimit
/-! Passage to any fixed pair of ordered histories, in every positive
spin cone. The infinite-volume matrix entries are explicit finite algebraic
functions of one bare limiting scalar m(z) and the known coefficients.
The result is off-real; it does not assert operator cyclicity or that an
arbitrary boundary value at real frequency exists. -/
namespace LQG.Canonical.InverseSweep
open Lean.Grind Std ConeHP ConePencil AllWordGreen
/-- Natural inclusion of the same history when N outer layers are added. -/
def extend (N:Nat): {n:Nat}→V n→V (N+n)
  | _,.root=>.root
  | _,.child b p=>.child b (extend N p)
theorem extend_word (N n:Nat)(p:V n):word (extend N p)=word p:=by
  induction p with | root=>rfl | child b p ih=>simp only [extend,word,ih]

variable {K R:Type} [Field K] [Field R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] {M:Magnitude K R}
private theorem later_by (C:SeqRules K R M){f:Nat→K}{u:K}(h:C.tends f u)(k:Nat):
    C.tends (fun n=>f (n+k)) u:=by
  induction k with
  | zero=>exact h
  | succ k ih=>simpa only [Nat.succ_add,Nat.add_succ] using C.later ih

private theorem next_positive(s:Nat)(b:Bool):0<ShellRates.next s b:=by
  cases b <;>simp only [ShellRates.next,Bool.false_eq_true,ite_false,ite_true] <;>omega

theorem column_converges (C:SeqRules K R M)(a:Nat→Bool→K)(G:Nat→Nat→K)(T:Nat→K)
    (conv:∀s,0<s→C.tends (fun n=>G n s) (T s))(n s:Nat)(hs:0<s)(p:V n):
    C.tends (fun N=>fieldColumn ShellRates.next a G (N+n) s (extend N p))
      (fieldColumn ShellRates.next a (fun _ j=>T j) n s p):=by
  induction p generalizing s with
  | root=>exact later_by C (conv s hs) _
  | @child n b p ih=>
    exact C.times (C.times (later_by C (conv s hs) (n+1)) (C.c (a s b)))
      (ih _ (next_positive s b))

theorem matrix_converges (C:SeqRules K R M)(a:Nat→Bool→K)(G:Nat→Nat→K)(T:Nat→K)
    (conv:∀s,0<s→C.tends (fun n=>G n s) (T s))(n s:Nat)(hs:0<s)(p q:V n):
    C.tends (fun N=>entry ShellRates.next a G (N+n) s (extend N p) (extend N q))
      (entry ShellRates.next a (fun _ j=>T j) n s p q):=by
  induction p generalizing s with
  | root=>exact column_converges C a G T conv _ s hs q
  | @child n b p ih=>
    let j:=ShellRates.next s b
    let B:=fun N=>entry ShellRates.next a G (N+n) j (extend N p)
    let U:=entry ShellRates.next a (fun _ t=>T t) n j p
    have root:C.tends (fun N=>B N .root) (U .root):=ih j (next_positive s b) .root
    have splice:C.tends (fun N=>put b (B N) (extend N q)) (put b U q):=by
      cases q with
      | root=>exact C.c 0
      | child k w=>
        simp only [extend,put]
        by_cases t:k=b
        · simp only [t,ite_true];exact ih j (next_positive s b) w
        · simp only [t,ite_false];exact C.c 0
    exact C.plus splice (C.times (C.times (C.c (a s b)) root) (column_converges C a G T conv _ s hs q))

private theorem upper_bound (J:RatLift R)(L:Lift R K)(N:Magnitude K R)(sh:Nat→R)(y:R)
    (hr:0<y)(coord:∀p,N.norm (value L p)^2=size p)(k s:Nat):
    N.norm (scalar L ShellRates.next sh (physicalRates J) y k s)≤y⁻¹:=by
  let w:=physicalRates J
  let p:=green ShellRates.next sh w y k s
  have hw(j:Nat)(b:Bool):0≤w j b:=J.nn _ (Rat.le_of_lt (ShellRates.all_positive j b))
  have h:=uniform_disk ShellRates.next sh w y hr hw k s
  change y^2*size p≤1 at h
  rw [←coord] at h
  have r:y*N.norm (value L p)≤1:=by
    apply Classical.byContradiction;intro notle
    have gt:1<y*N.norm (value L p):=by grind
    have dd:=OrderedRing.mul_lt_mul_of_pos_right gt (show 0<y*N.norm (value L p) by grind);grind
  have iv:=Field.inv_mul_cancel (Preorder.ne_of_gt hr)
  have t:=OrderedRing.mul_le_mul_of_nonneg_left r (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hr))
  rw [←Semiring.mul_assoc,iv,Semiring.one_mul,Semiring.mul_one] at t;exact t

/-- No unknown higher-spin limiting data or nonvanishing suppositions.
Only the ORIGINAL bare cutoff sequence must be known to converge. -/
theorem physical_entries (N:Magnitude K R)(C:SeqRules K R N)(J:RatLift R)(L:Lift R K)
    (sh:Nat→R)(y:R)(hy:0<y)
    (coord:∀p,N.norm (value L p)^2=size p)(wr:∀s b,N.norm (L.f (physicalRates J s b))=physicalRates J s b)
    (norm1:N.norm 1=1)(m:K)
    (root:C.tends (fun n=>scalar L ShellRates.next sh (physicalRates J) y n 1) m)
    (a:Nat→Bool→K)(n s:Nat)(p q:V n)(hs:0<s):
    let G:=scalar L ShellRates.next sh (physicalRates J) y
    let W:=fun j=>upper L (sh j) y;let kwt:=kw L (physicalRates J)
    let T:=stationary W (fun j=>kwt j true) (fun j=>kwt j false) m
    C.tends (fun N=>entry ShellRates.next a G (N+n) s (extend N p) (extend N q))
      (entry ShellRates.next a (fun _ j=>T j) n s p q):=by
  apply matrix_converges C a _ _ _ n s hs p q
  intro j pos
  exact (all_limits N C J L sh y hy coord wr norm1 m root (fun t=>upper_bound J L N sh y hy coord t 2) j pos).1
#print axioms extend_word
#print axioms matrix_converges
#print axioms physical_entries
end LQG.Canonical.InverseSweep
