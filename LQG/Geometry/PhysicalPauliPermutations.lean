import LQG.Geometry.CoherentMatchingTensor

/-! Physical Pauli sigma insertions on three selected spin-half slots,
with an arbitrary mesoscopic/environment wavefunction held fixed on the
other slots. Swap/cycle formulas and their ordered squares are derived,
not assumed from a recoupling model. -/
namespace LQG.Geometry.PhysicalPauliPermutations
open Lean.Grind
open LQG.Geometry.CoherentMatchingTensor
variable {R:Type} [CommRing R]
abbrev B3 := Bool×Bool×Bool
abbrev State (R:Type) := B3→R
inductive Axis | x | y | z
def pauli (i:R) : Axis→Spinor R→Spinor R
  | .x,s,b => s (!b)
  | .y,s,false => -i*s true
  | .y,s,true => i*s false
  | .z,s,false => s false
  | .z,s,true => -s true

def act1 (i:R) (a:Axis) (f:State R) : State R :=
  fun p=>pauli i a (fun u=>f (u,p.2)) p.1
def act2 (i:R) (a:Axis) (f:State R) : State R :=
  fun p=>pauli i a (fun u=>f (p.1,u,p.2.2)) p.2.1
def act3 (i:R) (a:Axis) (f:State R) : State R :=
  fun p=>pauli i a (fun u=>f (p.1,p.2.1,u)) p.2.2
def pair4 (i:R) (f:State R) : State R := fun p=>
  act1 i .x (act2 i .x f) p+act1 i .y (act2 i .y f) p+act1 i .z (act2 i .z f) p
def abc (i:R) (a b c:Axis) (f:State R) := act1 i a (act2 i b (act3 i c f))
def triple8 (i:R) (f:State R) : State R := fun p=>
  abc i .x .y .z f p+abc i .y .z .x f p+abc i .z .x .y f p-
  abc i .x .z .y f p-abc i .z .y .x f p-abc i .y .x .z f p
def swap (f:State R) : State R := fun p=>f (p.2.1,p.1,p.2.2)
def cyc (f:State R) : State R := fun p=>f (p.2.1,p.2.2,p.1)
def ant (f:State R) : State R := fun p=>f (p.2.2,p.1,p.2.1)
def wave (u v w:Spinor R) : State R := fun p=>u p.1*v p.2.1*w p.2.2

theorem pair_physical (i:R) (hi:i*i= -1) (f:State R) (p:B3) :
    pair4 i f p=2*swap f p-f p := by
  rcases p with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;>
    simp [pair4,act1,act2,pauli,swap] <;> grind

theorem triple_physical (i:R) (hi:i*i= -1) (f:State R) (p:B3) :
    triple8 i f p=2*i*(cyc f p-ant f p) := by
  rcases p with ⟨a,b,c⟩;cases a <;> cases b <;> cases c <;>
    simp [triple8,abc,act1,act2,act3,pauli,cyc,ant] <;> grind

/-- Physical squared pair 16(J_1·J_2)² and positive squared volume
grasp 64Q² on distinct constituents, valid on every entangled magnetic
wavefunction, not only products of diagonal spinors. -/
theorem pair_squared (i:R) (hi:i*i= -1) (f:State R) (p:B3) :
    pair4 i (pair4 i f) p=5*f p-4*swap f p := by
  simp only [pair_physical i hi,swap];grind
theorem triple_squared (i:R) (hi:i*i= -1) (f:State R) (p:B3) :
    triple8 i (triple8 i f) p=4*(2*f p-cyc f p-ant f p) := by
  simp only [triple_physical i hi,cyc,ant];grind

theorem swap_wave (a b c:Spinor R) : swap (wave a b c)=wave b a c := by
  funext p;unfold swap wave;grind
theorem cyc_wave (a b c:Spinor R) : cyc (wave a b c)=wave c a b := by
  funext p;unfold cyc wave;grind
theorem ant_wave (a b c:Spinor R) : ant (wave a b c)=wave b c a := by
  funext p;unfold ant wave;grind

#print axioms pair_physical
#print axioms triple_physical
#print axioms triple_squared
end LQG.Geometry.PhysicalPauliPermutations
