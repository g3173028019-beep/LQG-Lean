import Lean

/-! Exact finite local selection identities for the four physically rotated
volume-bearing plaquette templates. A common phase may be removed from h. -/
namespace LQG.Geometry.HLLActualResolvedVolumePolarization

abbrev Quad := Bool × Bool
def flip (g x : Bool) : Bool := if g then !x else x
def act (g q : Quad) : Quad := (flip g.1 q.1,flip g.2 q.2)

theorem transitiveNormalization (q : Quad) : act q (false,false)=q := by
  rcases q with ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem orbitForcesCommon {A : Type} (f : Quad→A)
    (hf : ∀ g q, f (act g q)=f q) (q : Quad) : f q=f (false,false) := by
  have h:=hf q (false,false)
  simpa only [transitiveNormalization] using h

def sign (g x : Bool) : Int := if g && x then -1 else 1
def char (g q : Quad) : Int := sign g.1 q.1 * sign g.2 q.2
def sum4 (f : Quad→Int) : Int :=
  f (false,false) + f (true,false) + f (false,true) + f (true,true)

theorem quadrantCharacter (g : Quad) : sum4 (char g)=if g=(false,false) then 4 else 0 := by
  rcases g with ⟨x,y⟩
  cases x <;> cases y <;> decide

def raw (h : Int) (b : Quad→Int) := h*sum4 b

theorem threeDarkCharacters (h : Int) (g : Quad) (hg : g≠(false,false)) :
    raw h (char g)=0 := by
  simp [raw,quadrantCharacter,hg]

theorem brightProbability (h : Int) :
    raw h (char (false,false))=4*h ∧ (2*h)^2=4*h^2 := by
  simp only [raw,quadrantCharacter,if_pos rfl]
  grind

theorem sourceFitsPaddedPatch (w v x : Int)
    (hv : w-4≤v ∧ v≤w+4) (hx : v-4≤x ∧ x≤v+4) : w-9<x ∧ x<w+9 := by omega

theorem independentPatches (w z x y : Int) (hz : w+32≤z)
    (hx : w-10≤x ∧ x≤w+10) (hy : z-10≤y ∧ y≤z+10) : x<y := by omega

end LQG.Geometry.HLLActualResolvedVolumePolarization
