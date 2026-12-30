import Std
/-! Actual elementary 2-surfaces in the induced four-dimensional Z₂
center gauge law. This computes the co-boundary plaquette sets of TWO
distinct signed links, not just the count of geometric drawings. All
cells are lifted to an ordinary Z^4 box around the marked plaquette,
far enough from the mixed-radix chart boundary to avoid identifications. -/
namespace LQG.Continuum.CenterSurface
structure Edge where
 base:Nat
 dir:Nat
 deriving DecidableEq,BEq
structure Face where
 base:Nat
 i:Nat
 j:Nat
 deriving DecidableEq,BEq
def stride (i:Nat):Nat:=7^i
def faces (e:Edge):List Face:=
 ([0,1,2,3]:List Nat).flatMap (fun j=>if j=e.dir then [] else
 let i₀:=min j e.dir
 let i₁:=max j e.dir
 [⟨e.base,i₀,i₁⟩,⟨e.base-stride j,i₀,i₁⟩])
def boundary (p:Face):List Edge:=
 [⟨p.base,p.i⟩,⟨p.base+stride p.j,p.i⟩,
  ⟨p.base,p.j⟩,⟨p.base+stride p.i,p.j⟩]
def idFace (p:Face):Nat:=16*p.base+4*p.i+p.j
def p₀:Face:=⟨3*(1+7+49+343),0,1⟩
def pairs:List (Edge×Edge):=(boundary p₀).flatMap (fun e=>
 (faces e).flatMap (fun p=>(boundary p).filterMap (fun f=>
 if (boundary p₀).contains f then none else some (e,f))))
def put (x:Nat):List Nat→List Nat
 | []=>[x]
 | y::s=>if x≤y then x::y::s else y::put x s
def sort:List Nat→List Nat | []=>[] | x::s=>put x (sort s)
def flux (x:Edge×Edge):List Nat:=
 let a:=faces x.1
 let b:=faces x.2
 sort (((a.filter (fun p=> !(b.contains p)))++(b.filter (fun p=> !(a.contains p)))).map idFace)
def rooted:=pairs.map flux
def size (n:Nat)(s:List Nat):Bool:=s.length==n && s.contains (idFace p₀)
theorem one_edge : (boundary p₀).length=4 ∧ (boundary p₀).all (fun e=>(faces e).length==6)=true:=by decide +kernel
theorem two_edges : pairs.length=60 ∧ rooted.all (size 10)=true ∧ rooted.eraseDups.length=60:=by decide +kernel
theorem geometric_types : (pairs.filter (fun (e,f)=> e.dir==f.dir)).length=20 ∧
 (pairs.filter (fun (e,f)=> !(e.dir==f.dir))).length=40:=by decide +kernel
/-- A unit plaquette has four perpendicular and TWO (not four)
unordered pairs of opposite parallel boundary edges. -/
def boundaryPairs:=((boundary p₀).mapIdx fun i e=>((boundary p₀).drop (i+1)).map fun f=>(e,f)).flatten
theorem tiny_loop_geometry :
 (boundaryPairs.filter (fun (e,f)=>e.dir==f.dir)).length=2 ∧
 (boundaryPairs.filter (fun (e,f)=> !(e.dir==f.dir))).length=4:=by decide +kernel
#print axioms two_edges
end LQG.Continuum.CenterSurface
