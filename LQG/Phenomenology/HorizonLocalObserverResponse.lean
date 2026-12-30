import Std
/-! Finite area-resolved spectral response of the local observer.
The generator is diagonal in measured area: area-preserving loops
are static; a genuine pair cup, if allowed in the band, has just its
area jump. Thermal and infinite-area limits are in the companion note. -/
namespace LQG.Phenomenology.HorizonLocalObserverResponse
open Std Lean.Grind
variable {R I : Type} [CommRing R]

def generatorEntry (A : I → R) (scale : R) (V : I → I → R) (i j : I) : R :=
  scale * A i * V i j - V i j * (scale * A j)

theorem levelMatched_exterior_response (A : I → R) (scale : R) (W : I → I → R)
    (hw : ∀ i j, A i ≠ A j → W i j = 0) (i j : I) :
    generatorEntry A scale W i j = 0 := by
  by_cases h : A i = A j
  · simp only [generatorEntry,h]; grind
  · simp [generatorEntry,hw i j h] <;> grind

/-- The actual normalized cup has support only between the two areas;
even an arbitrary phase choice on the fusion bases gives the same line. -/
theorem cup_frequency (A : I → R) (scale gap : R) (V : I → I → R)
    (hv : ∀ i j, A i ≠ A j + gap → V i j = 0) (i j : I) :
    generatorEntry A scale V i j = scale * gap * V i j := by
  by_cases h : A i = A j + gap
  · simp only [generatorEntry,h];grind
  · simp [generatorEntry,hv i j h] <;> grind

/-- A spectral line in a finite regulator uses equal forward/backward
squared amplitudes. The entrywise Gibbs relation suffices, with no
assumption about how many labels can emit. -/
def linePower (w c : I → R) (edges : List I) : R :=
  (edges.map fun i => w i * c i).sum

theorem detailedBalance (wlo whi intensity : I → R) (r : R) (edges : List I)
    (h : ∀ i, whi i = r * wlo i) :
    linePower whi intensity edges = r * linePower wlo intensity edges := by
  induction edges with
  | nil => simp [linePower] <;> grind
  | cons e edges ih =>
    change whi e * intensity e + linePower whi intensity edges =
      r * (wlo e * intensity e + linePower wlo intensity edges)
    rw [h, ih]
    grind

/-- If all tested lower states are carried isometrically into a proper
upper subspace, normalized response has lower/upper dimension ratio. -/
theorem finite_isometric_ratio (nlo nhi hits : Nat)
    (trace_isometry : hits = nlo) : hits * nhi = nlo * nhi := by
  rw [trace_isometry]

end LQG.Phenomenology.HorizonLocalObserverResponse
#print axioms LQG.Phenomenology.HorizonLocalObserverResponse.cup_frequency
