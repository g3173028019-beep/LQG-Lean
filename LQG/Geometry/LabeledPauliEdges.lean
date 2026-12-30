import LQG.Geometry.PairPairMagneticMoment
/-! Spin-1/2 wavefunction on arbitrary magnetic configurations indexed by
labels (including arbitrarily many spectator labels). Define each doubled
singlet projector by moving the actual two bits, not by a symbolic graph
category with assumed Temperley--Lieb relations. -/
namespace LQG.Geometry.LabeledPauliEdges
open Lean.Grind
open LQG.Geometry.PhysicalPauliPermutations
variable {A R:Type} [DecidableEq A] [CommRing R]
abbrev Config (A:Type) := A→Bool
abbrev Wf (A R:Type) := Config A→R
def flip (a b:A) (s:Config A) : Config A :=
  fun j=>if j=a then s b else if j=b then s a else s j
def anti (a b:A) (f:Wf A R) : Wf A R := fun s=>f s-f (flip a b s)

theorem flip_sym (a b:A) (s:Config A) : flip a b s=flip b a s := by
  funext j;unfold flip;by_cases x:j=a <;> by_cases y:j=b <;> simp [x,y] <;> grind

theorem flip_twice (a b:A) (s:Config A) : flip a b (flip a b s)=s := by
  funext j;unfold flip
  by_cases x:j=a <;> by_cases y:j=b <;> simp [x,y] <;> grind

theorem anti_sym (a b:A) (f:Wf A R) : anti a b f=anti b a f := by
  funext s;unfold anti;rw [flip_sym]
theorem anti_squared (a b:A) (f:Wf A R) (s:Config A) :
    anti a b (anti a b f) s=2*anti a b f s := by simp [anti,flip_twice];grind

theorem flips_disjoint {a b c d:A} (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) (s:Config A) :
    flip a b (flip c d s)=flip c d (flip a b s) := by
  funext j;unfold flip
  by_cases ha:j=a <;> by_cases hb:j=b <;> by_cases hc:j=c <;> by_cases hd:j=d <;>
    simp_all <;> grind
theorem anti_disjoint {a b c d:A} (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) (f:Wf A R) (s:Config A) :
    anti a b (anti c d f) s=anti c d (anti a b f) s := by
  simp only [anti,flips_disjoint hac had hbc hbd];grind

/-- Vary only the three named bits in an otherwise fixed environment. -/
def chart (s:Config A) (a b c:A) (p:B3) : Config A := fun j=>
  if j=a then p.1 else if j=b then p.2.1 else if j=c then p.2.2 else s j
theorem chart_at (s:Config A) (a b c:A) : chart s a b c (s a,s b,s c)=s := by
  funext j;simp [chart];split <;> grind
variable (s:Config A) {a b c:A} (hab:a≠b) (hac:a≠c) (hbc:b≠c)
include hab in
theorem flip12_chart (p:B3) :
    flip a b (chart s a b c p)=chart s a b c (p.2.1,p.1,p.2.2) := by
  funext j;unfold chart flip;by_cases x:j=a <;> by_cases y:j=b <;> simp_all <;> grind
include hab hac hbc in
theorem flip13_chart (p:B3) :
    flip a c (chart s a b c p)=chart s a b c (p.2.2,p.2.1,p.1) := by
  funext j;unfold chart flip;by_cases x:j=a <;> by_cases y:j=b <;> by_cases z:j=c <;> simp_all <;> grind
include hab hac hbc in
theorem flip23_chart (p:B3) :
    flip b c (chart s a b c p)=chart s a b c (p.1,p.2.2,p.2.1) := by
  funext j;unfold chart flip;by_cases x:j=a <;> by_cases y:j=b <;> by_cases z:j=c <;> simp_all <;> grind

include hab hac hbc in
theorem arm_collapse (f:Wf A R) :
    anti a c (anti a b f) s+anti b c (anti a b f) s=anti a b f s := by
  have h (p:B3) : anti a c (anti a b f) (chart s a b c p)+anti b c (anti a b f) (chart s a b c p)=
      anti a b f (chart s a b c p) := by
    simp only [anti,flip12_chart s hab,flip13_chart s hab hac hbc,flip23_chart s hab hac hbc]
    rcases p with ⟨u,v,w⟩;cases u <;> cases v <;> cases w <;> dsimp only <;> grind
  simpa only [chart_at] using h (s a,s b,s c)

#print axioms anti_disjoint
#print axioms arm_collapse
end LQG.Geometry.LabeledPauliEdges
