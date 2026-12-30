import LQG.Canonical.ChangingSpinPhysicalSweep
/-! In a ball of radius N, its N+1 concentric bare diagonal values
suffice for every source and every component of its full normalized
Green matrix at the fixed off-real regulator. The known signed hoppings
and real diagonal are held fixed. Degenerate terminal labels still
index different rows/columns; this is NOT cyclicity or index counting. -/
namespace LQG.Canonical.InverseSweep
open Lean.Grind Std ConeHP ConePencil AllWordGreen
variable {K:Type}[Field K]
private theorem child_budget (s n N:Nat)(b:Bool)(hs:0<s)(h:n+1+(s-2)≤N):
    0<ShellRates.next s b ∧ n+(ShellRates.next s b-2)≤N:=by
  cases b <;>simp only [ShellRates.next,Bool.false_eq_true,ite_false,ite_true]
  all_goals cases Nat.le_total 2 s with
    | inl up=>rw [Nat.max_eq_right up];omega
    | inr low=>rw [Nat.max_eq_left low];omega

private theorem column_data (G F:Nat→Nat→K)(a:Nat→Bool→K)(N:Nat)
    (eq:∀n s,0<s→n+(s-2)≤N→G n s=F n s)(n s:Nat)(p:V n)(hs:0<s)(h:n+(s-2)≤N):
    fieldColumn ShellRates.next a G n s p=fieldColumn ShellRates.next a F n s p:=by
  induction p generalizing s with
  | root=>exact eq _ s hs h
  | @child n b p ih=>
    obtain ⟨t,l⟩:=child_budget s n N b hs h
    simp only [fieldColumn,eq _ s hs h,ih _ t l]

private theorem entry_data (G F:Nat→Nat→K)(a:Nat→Bool→K)(N:Nat)
    (eq:∀n s,0<s→n+(s-2)≤N→G n s=F n s)(n s:Nat)(p q:V n)(hs:0<s)(h:n+(s-2)≤N):
    entry ShellRates.next a G n s p q=entry ShellRates.next a F n s p q:=by
  induction p generalizing s with
  | root=>exact column_data G F a N eq _ s q hs h
  | @child n b p ih=>
    obtain ⟨t,l⟩:=child_budget s n N b hs h
    have sub:entry ShellRates.next a G n (ShellRates.next s b) p=
        entry ShellRates.next a F n (ShellRates.next s b) p:=funext (fun w=>ih _ w t l)
    simp only [entry,sub,column_data G F a N eq _ s q hs h]

variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
/-- Replace inaccessible bare values above N by absolutely *anything*:
every reconstructed entry and true row remains identical at depth N.
The procedure is exact algebra; no uniform numerical stability near
real-axis resonances is asserted. -/
theorem entire (J:RatLift R)(L:Lift R K)(shift:Nat→R)(y:R)(hy:0<y)
    (a:Nat→Bool→K)(N:Nat)(archive:Nat→K)
    (data:∀j,j≤N→archive j=scalar L ShellRates.next shift (physicalRates J) y j 1)(p q:V N):
    let U:=replay (fun t=>upper L (shift t) y) (fun t=>kw L (physicalRates J) t true)
      (fun t=>kw L (physicalRates J) t false) archive
    entry ShellRates.next a (fun h s=>U s h) N 1 p q=
      entry ShellRates.next a (scalar L ShellRates.next shift (physicalRates J) y) N 1 p q:=by
  let W:=fun t=>upper L (shift t) y
  let A:=fun t=>kw L (physicalRates J) t true;let B:=fun t=>kw L (physicalRates J) t false
  let G:=scalar L ShellRates.next shift (physicalRates J) y
  have same(n s:Nat)(hs:0<s)(budget:n+(s-2)≤N):
      replay W A B archive s n=G n s:=by
    rw [local_data W A B archive (fun j=>G j 1) s n (fun j _ hj=>data j (by omega))]
    exact all_positive_spins J L shift y hy s n hs
  exact entry_data _ _ a N same N 1 p q (by decide) (by omega)

/-- Check the literal reconstructed matrix against the actual word pencil
rather than assuming that matching symbolically chosen entries suffices. -/
theorem original_rows (J:RatLift R)(L:Lift R K)(shift:Nat→R)(y:R)(hy:0<y)
    (a:Nat→Bool→K)(sq:∀s b,a s b*a s b=L.f (physicalRates J s b))(N:Nat)(archive:Nat→K)
    (data:∀j,j≤N→archive j=scalar L ShellRates.next shift (physicalRates J) y j 1)(p q:V N):
    let U:=replay (fun t=>upper L (shift t) y) (fun t=>kw L (physicalRates J) t true)
      (fun t=>kw L (physicalRates J) t false) archive
    pencil ShellRates.next (diagonal L shift y) a N 1
      (entry ShellRates.next a (fun h s=>U s h) N 1 p) q=unit N p q:=by
  let U:=replay (fun t=>upper L (shift t) y) (fun t=>kw L (physicalRates J) t true)
      (fun t=>kw L (physicalRates J) t false) archive
  let G:=scalar L ShellRates.next shift (physicalRates J) y
  have eq:entry ShellRates.next a (fun h s=>U s h) N 1 p=entry ShellRates.next a G N 1 p:=funext
    (entire J L shift y hy a N archive data p)
  change pencil _ _ a N 1 (entry _ a (fun h s=>U s h) N 1 p) q=_
  rw [eq]
  exact all_rows ShellRates.next _ a G (homogeneous L ShellRates.next shift (physicalRates J) y hy
    (fun s b=>J.nn _ (Rat.le_of_lt (ShellRates.all_positive s b))) a sq) N 1 p q
#print axioms entire
#print axioms original_rows
end LQG.Canonical.InverseSweep
