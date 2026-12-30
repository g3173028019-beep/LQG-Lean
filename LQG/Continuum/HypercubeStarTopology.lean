import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
/-! The link of an interior vertex in the 4-dimensional hypercubic 2-skeleton
is K₂,₂,₂,₂. Its eight signed directions are 0,…,7, opposite pairs 01,23,45,67.
These are three *edge-disjoint spanning paths*, not eight independent stars. -/
namespace LQG.Continuum.CubeStar
open Finset
abbrev Half:=Fin 8
abbrev Edge:=Half×Half
def canon (a b:Half):Edge:=if a≤b then (a,b) else (b,a)
def edges:Finset Edge:=(univ:Finset Edge).filter (fun e=>e.1<e.2 ∧ e.1.val/2≠e.2.val/2)
def order (b:Fin 3):Fin 7→Fin 7:= ![![1,0,2,3,5,4,6],![2,4,0,5,1,6,3],![4,1,3,0,6,2,5]] b
theorem bij :∀b,Function.Bijective (order b):=by decide
noncomputable def perm (b:Fin 3):Equiv.Perm (Fin 7):=Equiv.ofBijective (order b) (bij b)
def route:∀(n:ℕ),Half→(Fin n→Half)→List Edge
 | 0,_,_=>[]
 | n+1,a,y=>canon a (y 0)::route n (y 0) (fun i=>y i.succ)
def chain (b:Fin 3):List Edge:=route 7 0 (fun i=>(order b i).succ)
def remainder:List Edge:=[(0,7),(0,4),(0,6)]
def cover:List Edge:=chain 0++chain 1++chain 2++remainder
theorem cover_all:cover.toFinset=edges:=by decide
theorem no_repetition:cover.Nodup:=by decide
theorem count:edges.card=24:=by decide
theorem factorization {M:Type*}[CommMonoid M](w:Edge→M):
 (∏ e∈edges,w e)=((chain 0).map w).prod*((chain 1).map w).prod*((chain 2).map w).prod*(remainder.map w).prod:=by
  rw [←cover_all,List.prod_toFinset _ no_repetition]
  simp [cover,List.map_append,List.prod_append,mul_assoc]
#print axioms factorization
end LQG.Continuum.CubeStar
