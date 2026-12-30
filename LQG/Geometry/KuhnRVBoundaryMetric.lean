import Std
namespace LQG.Geometry.KuhnRVBoundaryMetric
abbrev A := Fin 3
abbrev V := A → Int
def shift (v : V) (a : A) (s : Int) : V := fun d => if d=a then v d+s else v d
structure Tet where
  v : V
  a : A
  b : A
  c : A
def up (t : Tet) : Tet := ⟨shift t.v t.a 1,t.b,t.c,t.a⟩
def down (t : Tet) : Tet := ⟨shift t.v t.c (-1),t.c,t.a,t.b⟩
def left (t : Tet) : Tet := ⟨t.v,t.b,t.a,t.c⟩
def right (t : Tet) : Tet := ⟨t.v,t.a,t.c,t.b⟩
def lev (v : V) : Int := v 0+v 1+v 2
theorem shift_add (v : V) (a : A) (s t : Int) :
    shift (shift v a s) a t=shift v a (s+t) := by
  funext d
  by_cases h : d=a <;> simp [shift,h] <;> omega
theorem up_bij (t : Tet) : down (up t)=t ∧ up (down t)=t := by
  cases t with
  | mk v a b c =>
    have aux (k : A) : shift v k 0=v := by
      funext d; by_cases h : d=k <;> simp [shift,h]
    simp [up,down,shift_add,aux]
theorem level_shift (v : V) (a : A) (k : Int) : lev (shift v a k)=lev v+k := by
  have q : ∀ j : A, j=0 ∨ j=1 ∨ j=2 := by decide +kernel
  rcases q a with q|q|q <;> subst a <;> simp [lev,shift] <;> omega
theorem four_ports (t : Tet) :
    lev (up t).v=lev t.v+1 ∧ lev (down t).v=lev t.v-1 ∧
    lev (left t).v=lev t.v ∧ lev (right t).v=lev t.v := by
  simp [up,down,left,right,level_shift] <;> omega
section Reading
open Lean.Grind
variable {R : Type} [CommRing R]
/-- A symmetric inverse metric evaluated at a covector. Off-diagonal entries are not doubled. -/
def q (a b c d e f u v w : R) : R :=
  a*u*u+b*v*v+c*w*w+2*(d*u*v+e*u*w+f*v*w)
theorem six_faces (a b c d e f : R) :
  let k:=q a b c d e f
  k 1 0 0=a ∧ k 0 1 0=b ∧ k 0 0 1=c ∧
  k 1 0 0+k 0 1 0-k 1 (-1) 0=2*d ∧
  k 1 0 0+k 0 0 1-k 1 0 (-1)=2*e ∧
  k 0 1 0+k 0 0 1-k 0 1 (-1)=2*f := by
  dsimp [q]; refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> grind
/-- Equality after clearing only the positive volume and volume-normalization factors. -/
theorem volume_ratio (w u v r s z al c : R)
    (h : w*u*v=al*c) (hr:u=z*r) (hs:v=z*s) :
    w*s*u*u=al*c*r := by
  calc
    w*s*u*u=(w*u*v)*r := by rw [hr,hs]; grind
    _=al*c*r := by rw [h]
end Reading
#print axioms up_bij
#print axioms six_faces
end LQG.Geometry.KuhnRVBoundaryMetric
