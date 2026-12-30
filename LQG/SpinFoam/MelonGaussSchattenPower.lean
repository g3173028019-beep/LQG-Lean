import Std

namespace LQG.SpinFoam.MelonGaussSchattenPower
abbrev Vert := Fin 4
abbrev Edge := Fin 6
/-- The chosen three-node nuclear triangle is 01,02,12; all edges ending at 3 are HS spokes. -/
def ends : Edge → Vert × Vert
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (1,2)
  | 3 => (0,3)
  | 4 => (1,3)
  | _ => (2,3)
def load (e : Edge) : Nat := if (ends e).2 = 3 then 1 else 2
def hit (v : Vert) (e : Edge) : Nat := if v=(ends e).1 ∨ v=(ends e).2 then 1 else 0
theorem three_selected_stars : ∀ e : Edge, hit 0 e + hit 1 e + hit 2 e = load e := by decide +kernel

def total (f : Edge → Nat) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5
def join (s : Vert → Vert) (e : Edge) (v : Vert) := if s v = s (ends e).2 then s (ends e).1 else s v
def inside (s : Vert → Vert) : Nat := total (fun e => if s (ends e).1=s (ends e).2 then load e else 0)
theorem full_load : total load = 9 := by decide +kernel
theorem first_merge : ∀ e : Edge, inside (join id e) ≤ 2 := by decide +kernel
theorem second_merge : ∀ e f : Edge, inside (join (join id e) f) ≤ 6 := by decide +kernel
theorem two_merge_critical : ∀ e f : Edge,
    inside (join (join id e) f) = 6 ↔ e ≠ f ∧ load e=2 ∧ load f=2 := by decide +kernel

/-- For dyadic MST shell indices j1=a+b+c,j2=b+c,j3=c, the hyperbolic volume in 3 dimensions leaves a full power a of geometric gain. -/
theorem sector_gain (x y z a b c : Nat) (hx : x ≤ 2) (hxy : x+y ≤ 6) (hxyz : x+y+z ≤ 9) :
    x*(a+b+c)+y*(b+c)+z*c+a ≤ 3*(a+b+c)+3*(b+c)+3*c := by
  have u := Nat.mul_le_mul_right a (show x+1 ≤ 3 by omega)
  have v := Nat.mul_le_mul_right b hxy
  have w := Nat.mul_le_mul_right c hxyz
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at *
  omega
def edgeCount (s : Vert → Vert) : Nat := total (fun e => if s (ends e).1=s (ends e).2 then 1 else 0)
theorem first_count : ∀ e : Edge, edgeCount (join id e) = 1 := by decide +kernel
theorem second_count : ∀ e f : Edge, edgeCount (join (join id e) f) ≤ 3 := by decide +kernel
theorem full_count : total (fun _ => 1) = 6 := by decide +kernel
#print axioms two_merge_critical
#print axioms sector_gain
end LQG.SpinFoam.MelonGaussSchattenPower
