import LQG.Kinematics.KSFlatLinearADMRigging

/-! Actual compact TT smear construction without nonlocal division
by |k|², and the linear physical AL flux-Gram to metric pairing. -/
namespace LQG.Kinematics.KS.ALMRetardedPhysicalProbe
open Lean.Grind
open LQG.Kinematics.KS.FlatLinearADMRigging
variable {R : Type} [CommRing R]

structure V (R : Type) where
  x : R
  y : R
  z : R
def dot (a b : V R) := a.x*b.x+a.y*b.y+a.z*b.z
def planeK (k a b : V R) :=
  dot k k*dot a b-dot k a*dot k b
def twiceLocalTT (k a b c d : V R) :=
  planeK k a c*planeK k b d+planeK k a d*planeK k b c-
    planeK k a b*planeK k c d

theorem compact_transverse (k a b c : V R) :
    twiceLocalTT k k a b c=0 := by
  simp only [twiceLocalTT,planeK]
  grind only

theorem compact_tracefree (k a b : V R) :
    twiceLocalTT k ⟨1,0,0⟩ ⟨1,0,0⟩ a b+
    twiceLocalTT k ⟨0,1,0⟩ ⟨0,1,0⟩ a b+
    twiceLocalTT k ⟨0,0,1⟩ ⟨0,0,1⟩ a b=0 := by
  cases k
  cases a
  cases b
  simp only [twiceLocalTT,planeK,dot]
  grind only

/-- Linear pairing of the actual Gram variation with a traceless
symmetric metric test; e(q)=tr(q)I−q is the densitized triad. -/
theorem metric_gram_pair (f q : Sym R) (h:tr f=0) :
    2*pairing f (densitized q)= -2*pairing f q := by
  have hf : pairing f (densitized q)=tr f*tr q-pairing f q := by
    cases f
    cases q
    simp only [pairing,densitized,tr]
    grind only
  rw [hf,h]
  grind only

end LQG.Kinematics.KS.ALMRetardedPhysicalProbe
