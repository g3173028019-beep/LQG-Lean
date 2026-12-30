import LQG.Canonical.ChangingSpinConeReciprocity
/-! Full matrix elements of the exact finite changing-spin cone
resolvent, with *arbitrary* graph-word source, not just a root source.
Recursively attach each child cone to its parent retaining the boundary
edge's feedback. No matrix inverse or countably many eigenvalues is
postulated. -/
namespace LQG.Canonical.AllWordGreen
open Lean.Grind Std ConePencil ConeHP
variable {S K:Type} [CommRing K]
def put (b:Bool)(f:V n→K):V (n+1)→K
  | .root=>0
  | .child j p=>if j=b then f p else 0
def unit (n:Nat):V n→V n→K
  | .root=>spike 1
  | .child b p=>put b (unit _ p)

theorem put_pencil (next:S→Bool→S)(x:S→K)(a:S→Bool→K)(n:Nat)(s:S)(b:Bool)
    (f:V n→K)(p:V (n+1)):
    pencil next x a (n+1) s (put b f) p=
      put b (pencil next x a n (next s b) f) p-spike (a s b*f .root) p:=by
  cases p with
  | root=>cases b <;>simp only [pencil,put,spike,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false] <;>grind
  | child j p=>
    by_cases h:j=b
    · subst j;simp only [pencil,put,ite_true,spike]
      cases p <;>simp only [spike] <;>grind
    · have zero: (fun _q:V n=> (0:K))=fun q=>0*f q:=by funext q;grind
      simp only [pencil,put,h,ite_false,spike]
      rw [zero,pencil_scale];cases p <;>simp only [spike] <;>grind

theorem add_pencil (next:S→Bool→S)(x:S→K)(a:S→Bool→K)(n:Nat)(s:S)(f h:V n→K)(q:V n):
    pencil next x a n s (fun v=>f v+h v) q=pencil next x a n s f q+pencil next x a n s h q:=by
  induction n generalizing s with
  | zero=>cases q;simp only [pencil];grind
  | succ n ih=>
    cases q with
    | root=>simp only [pencil];grind
    | child b q=>
      simp only [pencil]
      rw [ih (next s b) (fun v=>f (.child b v)) (fun v=>h (.child b v))]
      cases q <;>simp only [spike] <;>grind

/-- Argument order source, observation vertex. -/
def entry (next:S→Bool→S)(a:S→Bool→K)(G:Nat→S→K):(n:Nat)→S→V n→V n→K
  | n,s,.root,q=>fieldColumn next a G n s q
  | n+1,s,.child b p,q=>
    let branch:=entry next a G n (next s b) p
    put b branch q+a s b*branch .root*fieldColumn next a G (n+1) s q

theorem all_rows (next:S→Bool→S)(x:S→K)(a:S→Bool→K)(G:Nat→S→K)
    (base:∀n s p,pencil next x a n s (fieldColumn next a G n s) p=spike 1 p)
    (n:Nat)(s:S)(p q:V n):
    pencil next x a n s (entry next a G n s p) q=unit n p q:=by
  induction p generalizing s with
  | root=>exact base _ s q
  | @child n b p ih=>
    let branch:=entry next a G n (next s b) p
    let B:=fieldColumn next a G (n+1) s
    let k:=a s b*branch .root
    change pencil next x a (n+1) s (fun r=>put b branch r+k*B r) q=_
    rw [add_pencil,put_pencil,pencil_scale,base]
    have eq:pencil next x a n (next s b) branch=unit n p:=funext (fun w=>ih (next s b) w)
    rw [eq]
    cases q <;>simp only [spike,unit,put] <;>dsimp only [k] <;>grind

theorem point_pair (n:Nat)(p:V n)(v:V n→K):pair n (unit n p) v=v p:=by
  induction p with
  | root=>simpa only [unit,spike_pair,Semiring.one_mul]
  | @child n b p ih=>
    cases b <;>simp only [unit,pair,total,put,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,
      Semiring.zero_mul,total_zero]
    · have z:=ih (fun q=>v (.child false q));change total n _=_ at z;grind
    · have z:=ih (fun q=>v (.child true q));change total n _=_ at z;grind

/-- Uniqueness for every coordinate (also for a non-root source), based on
the true finite transpose symmetry; no diagonal-only identification. -/
theorem unique (next:S→Bool→S)(x:S→K)(a:S→Bool→K)(G:Nat→S→K)
    (base:∀n s p,pencil next x a n s (fieldColumn next a G n s) p=spike 1 p)
    (n:Nat)(s:S)(u v:V n→K)(eq:∀p,pencil next x a n s u p=pencil next x a n s v p):u=v:=by
  have h(p:V n):pencil next x a n s (entry next a G n s p)=unit n p:=funext (all_rows next x a G base n s p)
  funext p
  rw [←point_pair n p u,←point_pair n p v,←h,transpose,transpose,funext eq]

#print axioms all_rows
#print axioms unique
end LQG.Canonical.AllWordGreen
