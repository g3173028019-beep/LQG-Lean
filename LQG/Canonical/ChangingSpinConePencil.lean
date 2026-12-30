import Std
/-! Exact fraction-free resolvent construction for the actual branching
word cone, retaining each graph state and both creation channels. A graph
vertex is the root, or a point in one of its two depth-one-shorter cones.
The internal label may be twice-spin; no scalar Markov chain is substituted
for the tree. This formulation works even at a pole of an isolated child
cone: it divides by no child denominator. -/
namespace LQG.Canonical.ConePencil
open Lean.Grind
inductive V : Nat→Type
  | root : {n:Nat}→V n
  | child : {n:Nat}→Bool→V n→V (n+1)

/-- Recover the original physical ordering, newest sign at the head. -/
def word : V n→List Bool
  | .root => []
  | .child b p => word p ++ [b]
def spike {K:Type} [OfNat K 0] (v:K) : V n→K
  | .root=>v
  | .child _ _=>0

section Algebra
variable {K S:Type} [CommRing K] (next:S→Bool→S) (x:S→K) (a:S→Bool→K)
/-- The diagonal x is z−D, so pencil is zI−H, with the symmetric physical
edge amplitude a in both directions on each edge. -/
def pencil : (m:Nat)→S→(V m→K)→V m→K
  | 0,s,f,.root => x s*f .root
  | _m+1,s,f,.root => x s*f .root-
      (a s true*f (.child true .root)+a s false*f (.child false .root))
  | m+1,s,f,.child b p => pencil m (next s b) (fun q=>f (.child b q)) p -
      spike (a s b*f .root) p

theorem pencil_scale (m:Nat) (s:S) (k:K) (f:V m→K) (p:V m) :
    pencil next x a m s (fun q=>k*f q) p=k*pencil next x a m s f p := by
  induction m generalizing s with
  | zero => cases p; simp only [pencil];grind
  | succ m ih =>
    cases p with
    | root => simp only [pencil];grind
    | child b p =>
      simp only [pencil];rw [ih]
      cases p <;>simp only [spike] <;>grind

/-- (numerator, denominator) of the rooted cone Green function. Common
factors are intentionally not cancelled and no determinant assumption is
needed for the certificate. -/
def fractions : Nat→S→K×K
  | 0,s=>(1,x s)
  | m+1,s=>
    let (u,U):=fractions m (next s true)
    let (v,V):=fractions m (next s false)
    (U*V,x s*(U*V)-
        ((a s true*a s true)*u*V+(a s false*a s false)*v*U))
abbrev N (m:Nat) (s:S):K:=(fractions next x a m s).1
abbrev D (m:Nat) (s:S):K:=(fractions next x a m s).2
theorem root_N (m:Nat)(s:S):N next x a (m+1) s=D next x a m (next s true)*D next x a m (next s false):=rfl
theorem root_D (m:Nat)(s:S):D next x a (m+1) s=x s*(D next x a m (next s true)*D next x a m (next s false))-
    ((a s true*a s true)*N next x a m (next s true)*D next x a m (next s false)+
     (a s false*a s false)*N next x a m (next s false)*D next x a m (next s true)):=rfl

/-- A concrete unnormalized source solution on every single graph word. -/
def vector : (m:Nat)→S→V m→K
  | m,s,.root=>N next x a m s
  | m+1,s,.child b p=>a s b*D next x a m (next s (!b))*vector m (next s b) p

theorem response (m:Nat) (s:S) (p:V m) :
    pencil next x a m s (vector next x a m s) p=spike (D next x a m s) p := by
  induction m generalizing s with
  | zero => cases p;change x s*1=x s;exact Semiring.mul_one _
  | succ m ih =>
    cases p with
    | root =>
      simp only [pencil,spike,vector,Bool.not_true,Bool.not_false,root_N,root_D]
      grind
    | child b p =>
      simp only [pencil,vector,spike,root_N]
      rw [pencil_scale,ih]
      cases p <;> cases b <;> simp only [spike,Bool.not_true,Bool.not_false] <;>grind

/-- Scaling the certified column by any inverse of D gives a literal
root-source solution, without assuming either child resolvent exists. -/
theorem unit_column (m:Nat) (s:S) (inv:K) (h:inv*D next x a m s=1) (p:V m) :
    pencil next x a m s (fun q=>inv*vector next x a m s q) p=spike 1 p := by
  rw [pencil_scale,response]
  cases p <;>simp only [spike,Semiring.mul_zero,h]
end Algebra
#print axioms response
#print axioms unit_column
end LQG.Canonical.ConePencil
