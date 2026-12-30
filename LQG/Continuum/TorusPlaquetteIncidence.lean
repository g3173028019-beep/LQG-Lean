import LQG.Continuum.HypercubeStarTopology
import Mathlib.Algebra.Group.Equiv.Basic
/-! Actual elementary plaquette orientation on a four-dimensional periodic
hypercubic lattice. With v fixed the twenty-four incidences (six axis pairs,
four corners) exhaust the signed-direction link K₂,₂,₂,₂ exactly once. -/
namespace LQG.Continuum.CubeStar
open Finset
abbrev Axis:=Fin 4
abbrev Plane:=Fin 6
def firstAxis:Plane→Axis:=![0,0,0,1,1,2]
def secondAxis:Plane→Axis:=![1,2,3,2,3,3]
def half (a:Axis)(neg:Bool):Half:=⟨2*a.val+(if neg then 1 else 0),by split <;>omega⟩
/-- Incoming, outgoing halfedges in the oriented square v,v+i,v+i+j,v+j. -/
def corner (d:Plane):Fin 4→Edge:=
 let i:=firstAxis d;let j:=secondAxis d
 ![(half j false,half i false),(half i true,half j false),
   (half j true,half i true),(half i false,half j true)]
def edgeTable (dk:Plane×Fin 4):Edge:=canon (corner dk.1 dk.2).1 (corner dk.1 dk.2).2
theorem table_mem:∀i,edgeTable i∈edges:=by decide
theorem table_inject:Function.Injective edgeTable:=by decide
theorem table_surject:∀e∈edges,∃i,edgeTable i=e:=by decide
theorem table_product {M:Type*}[CommMonoid M](f:Edge→M):
 (∏d:Plane,∏k:Fin 4,f (edgeTable (d,k)))=∏e∈edges,f e:=by
  classical
  rw [←Fintype.prod_prod_type (fun i:Plane×Fin 4=>f (edgeTable i))]
  apply Finset.prod_bij (fun i _=>edgeTable i) (fun i _=>table_mem i)
     (fun i _ j _ eq=>table_inject eq)
  · intro e he;obtain ⟨i,hi⟩:=table_surject e he;exact ⟨i,mem_univ _,hi⟩
  · intro i _;rfl
variable {V:Type*}[AddCommGroup V]
def siteStep (δ:Axis→V)(d:Plane):Fin 4→V:=
 let i:=δ (firstAxis d);let j:=δ (secondAxis d);![0,i,i+j,j]
/-- Translation by a corner offset only reindexes sites, not independent face
variables. The equality is valid for arbitrary nonconstant local weights. -/
theorem periodic_cover [Fintype V]{M:Type*}[CommMonoid M](δ:Axis→V)(W:V→Edge→M):
 (∏v:V,∏d:Plane,∏k:Fin 4,W (v+siteStep δ d k) (edgeTable (d,k)))=
 ∏v:V,∏e∈edges,W v e:=by
  classical
  calc
    _=∏d:Plane,∏k:Fin 4,∏v:V,W (v+siteStep δ d k) (edgeTable (d,k)):=by
      rw [Finset.prod_comm];apply prod_congr rfl;intro d _;rw [Finset.prod_comm]
    _=∏d:Plane,∏k:Fin 4,∏v:V,W v (edgeTable (d,k)):=by
      apply prod_congr rfl;intro d _;apply prod_congr rfl;intro k _
      exact Equiv.prod_comp (Equiv.addRight (siteStep δ d k)) (fun v=>W v (edgeTable (d,k)))
    _=∏v:V,∏d:Plane,∏k:Fin 4,W v (edgeTable (d,k)):=by
      symm;rw [Finset.prod_comm];apply prod_congr rfl;intro d _;rw [Finset.prod_comm]
    _=_:=by apply prod_congr rfl;intro v _;exact table_product (W v)
#print axioms periodic_cover
end LQG.Continuum.CubeStar
