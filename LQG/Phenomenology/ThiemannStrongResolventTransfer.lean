import Std
/-! Proof of the operator transfer underlying the soft physical
resolvent. Distances can be honest real Hilbert distances, without
requiring the sparse environment to build Mathlib. No assumption of
uniform approximation over all vectors is made. The moving normalized
positive spectral vectors and, when attractive, the one newborn vector
supply the spectral representatives; the negative half-axis supplies
the null subspace. Their convergence itself uses the analytic row proof. -/
namespace LQG.Phenomenology.TRStrongResolventTransfer
open Std Lean.Grind
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {E S:Type}

def converges (d:E→E→R) (u:Nat→E) (x:E) : Prop :=
  ∀ε:R, 0<ε → ∃N:Nat,∀n:Nat,N≤n→d (u n) x<ε

private theorem budget (C ε:R)(hC:0≤C)(hε:0<ε):
    ∃δ:R, 0<δ ∧ (2*C+2)*δ=ε := by
  have zeroone:(0:R)<1:=OrderedRing.zero_lt_one
  have pos:0<2*C+2:=by grind
  have nz:2*C+2≠0:=by grind
  let δ:=ε/(2*C+2)
  have eq:δ*(2*C+2)=ε:=Field.div_mul_cancel nz
  refine ⟨δ,?_,by grind⟩
  by_cases yes : 0<δ
  · exact yes
  · have h:δ≤0:=by grind
    have bad:=OrderedRing.mul_le_mul_of_nonneg_right h (le_of_lt pos)
    grind

/-- On the positive channels the finite-K operator exactly intertwines
the energy multiplier with the changing embedding. Strong convergence
of the embeddings implies convergence when the input is instead held
fixed in the limiting Hilbert space. No onto assumption for J_K. -/
theorem intertwining_channel
    (d:E→E→R)(symm:∀x y,d x y=d y x)(triangle:∀x y z,d x z≤d x y+d y z)
    (A:Nat→E→E)(C:R)(hC:0≤C)(bound:∀n x y,d (A n x) (A n y)≤C*d x y)
    (J:Nat→S→E)(V:S→E)(M:S→S)(moves:∀v,converges d (fun n=>J n v) (V v))
    (intertwine:∀n v,A n (J n v)=J n (M v))(v:S):
    converges d (fun n=>A n (V v)) (V (M v)) := by
  intro ε hε
  obtain ⟨δ,pδ,eq⟩:=budget C ε hC hε
  obtain ⟨N,hN⟩:=moves v δ pδ
  obtain ⟨L,hL⟩:=moves (M v) δ pδ
  refine ⟨max N L,?_⟩
  intro n large
  have nv:=hN n (by omega)
  have nm:=hL n (by omega)
  have g:=bound n (V v) (J n v)
  rw [symm (V v) (J n v)] at g
  have g' := OrderedRing.mul_le_mul_of_nonneg_left (le_of_lt nv) hC
  have tri:=triangle (A n (V v)) (A n (J n v)) (V (M v))
  rw [intertwine] at tri g
  have nonneg:=OrderedRing.mul_nonneg hC (le_of_lt pδ)
  grind

/-- Uniform resolvent bound extends to every test from just the dense
positive/bound/null-channel span. Denseness is in the limiting ambient
Hilbert space, not a false assertion that the positive continuum by
itself fills the attractive Robin theory. -/
theorem from_total_channels
    (d:E→E→R)(symm:∀x y,d x y=d y x)(triangle:∀x y z,d x z≤d x y+d y z)
    (A:Nat→E→E)(B:E→E)(C:R)(hC:0≤C)
    (bound:∀n x y,d (A n x) (A n y)≤C*d x y)
    (limit_bound:∀x y,d (B x) (B y)≤C*d x y)
    (D:S→E)(total:∀x:E,∀δ:R,0<δ→∃s:S,d x (D s)<δ)
    (channels:∀s:S,converges d (fun n=>A n (D s)) (B (D s)))(x:E):
    converges d (fun n=>A n x) (B x) := by
  intro ε hε
  obtain ⟨δ,pδ,eq⟩:=budget C ε hC hε
  obtain ⟨s,approx⟩:=total x δ pδ
  obtain ⟨N,hN⟩:=channels s δ pδ
  refine ⟨N,?_⟩
  intro n hn
  have mid:=hN n hn
  have ap:=OrderedRing.mul_le_mul_of_nonneg_left (le_of_lt approx) hC
  have first:=bound n x (D s)
  have last:=limit_bound (D s) x
  rw [symm (D s) x] at last
  have t₁:=triangle (A n x) (A n (D s)) (B x)
  have t₂:=triangle (A n (D s)) (B (D s)) (B x)
  grind

end LQG.Phenomenology.TRStrongResolventTransfer
#print axioms LQG.Phenomenology.TRStrongResolventTransfer.intertwining_channel
#print axioms LQG.Phenomenology.TRStrongResolventTransfer.from_total_channels
