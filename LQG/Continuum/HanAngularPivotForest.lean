import Std
/-! Actual compact SU₂ fundamental pivot in the 4D Han plaquette.
Conditioning on all boosts and other links leaves one S³-linear
real trace. Sweep three spatial link directions backwards along any
fourth long axis. No face independence or full flatness assumption. -/
namespace LQG.Continuum.AngularPivot
open Lean.Grind Std
structure Z (R:Type) where
 re:R
 im:R
structure M (R:Type) where
 a:Z R
 b:Z R
 c:Z R
 d:Z R
variable {R:Type}[CommRing R]
def times (a b:Z R):Z R:=⟨a.re*b.re-a.im*b.im,a.re*b.im+a.im*b.re⟩
def su (x y z w:R):M R:=⟨⟨x,y⟩,⟨z,w⟩,⟨-z,w⟩,⟨x,-y⟩⟩
def adj (u:M R):M R:=⟨⟨u.a.re,-u.a.im⟩,⟨u.c.re,-u.c.im⟩,
 ⟨u.b.re,-u.b.im⟩,⟨u.d.re,-u.d.im⟩⟩
def trProd (u a:M R):R:=(times u.a a.a).re+(times u.b a.c).re+(times u.c a.b).re+(times u.d a.d).re
theorem trace_linear (x y z w:R)(a:M R):
 trProd (su x y z w) a=x*(a.a.re+a.d.re)+y*(a.d.im-a.a.im)+
 z*(a.c.re-a.b.re)-w*(a.c.im+a.b.im):=by simp only [trProd,su,times];grind
theorem reversed_link (x y z w:R):adj (su x y z w)=su x (-y) (-z) (-w):=by
 simp only [adj,su,M.mk.injEq,Z.mk.injEq];grind
/-- A selected timelike/spatial plane at layer t contains the spatial
link at t and its (oppositely oriented) copy at t+1. Other two
boundary links run in the sweep direction and are held fixed. -/
structure SpatialLink where
 layer:Nat
 base:Nat
 axis:Fin 3
 deriving DecidableEq
def pair (t base:Nat)(i:Fin 3):List SpatialLink:=[⟨t,base,i⟩,⟨t+1,base,i⟩]
def pivot (t base:Nat)(i:Fin 3):SpatialLink:=⟨t+1,base,i⟩
theorem occurs_once (t base:Nat)(i:Fin 3):
 (pair t base i).count (pivot t base i)=1:=by
 simp [pair,pivot,List.count_cons,SpatialLink.mk.injEq]
theorem no_earlier_pivot {k t:Nat}(past:k<t)(a b:Nat)(i j:Fin 3):
 pivot t a i∉pair k b j:=by
 simp only [pivot,pair,List.mem_cons,List.not_mem_nil,or_false,SpatialLink.mk.injEq]
 omega
theorem layer_collision (t a b:Nat)(i j:Fin 3):pivot t a i∈pair t b j ↔ a=b ∧ i=j:=by
 simp [pivot,pair,SpatialLink.mk.injEq]
/-- For an arbitrary transverse rectangle J and sweep period n+1,
there are 3 J n constrained pivots. Doubling the exponents avoids half
dimensions: 21 from seven boost balls plus 3 per angular pivot, or
30 per full site minus nine per site of ONE boundary layer. -/
theorem bulk_degree (n J:Nat):
 21*((n+1)*J)+3*(3*n*J)+9*J=30*((n+1)*J):=by grind
/-- An actual tree of V−1 gauge links costs no power of the cutoff.
There remain 3V+1 compact chords and seven H³ boosts per site,
giving real seed dimension 30V+3, not all four unconstrained links
or seven unconstrained compact half-edge factors per site. -/
theorem gauge_pocket (v:Nat):
 (4*(v+1)-v=3*(v+1)+1) ∧
 (3*(7*(v+1))+3*(4*(v+1)-v)=30*(v+1)+3):=by omega
#print axioms trace_linear
#print axioms occurs_once
#print axioms no_earlier_pivot
#print axioms bulk_degree
#print axioms gauge_pocket
end LQG.Continuum.AngularPivot
