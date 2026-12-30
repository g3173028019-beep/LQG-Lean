import Std
namespace LQG.SpinFoam.MelonStretchedNetwork
def sat (a b c : Nat) : Prop := a=b+c ∨ b=a+c ∨ c=a+b
theorem classify (m x y z w t : Nat) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (ht : 0 < t) (h1 : m=x+y) (h2 : m=z+w) (h3 : sat x z t) (h4 : sat y w t) : (x=z+t ∧ w=y+t) ∨ (z=x+t ∧ y=w+t) ∨ (x=w ∧ y=z ∧ t=m) := by
  unfold sat at h3 h4
  omega
abbrev V := Fin 4
abbrev E := Fin 6
def ends : E → V × V | 0 => (0,1) | 1 => (0,2) | 2 => (0,3) | 3 => (1,2) | 4 => (1,3) | _ => (2,3)
def load (e : E) : Nat := if e=0 then 0 else if e=5 then 2 else 1
def join (s : V → V) (e : E) (v : V) : V := if s v=s (ends e).2 then s (ends e).1 else s v
def inside (s : V → V) : Nat := let l := fun e => if s (ends e).1=s (ends e).2 then load e else 0; l 0+l 1+l 2+l 3+l 4+l 5
theorem one_merge : ∀ e : E, inside (join id e) ≤ 2 := by decide +kernel
theorem two_merges : ∀ e f : E, inside (join (join id e) f) ≤ 4 := by decide +kernel
theorem full : inside (fun _ => 0)=6 := by decide +kernel
#print axioms classify
#print axioms two_merges
end LQG.SpinFoam.MelonStretchedNetwork
