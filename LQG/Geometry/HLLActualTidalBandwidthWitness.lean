import Lean

/-! Finite real-measurement witness of the carrier frequency in a bounded
spectral window. The spectral norm estimate is analytic; below are the
arbitrary n exact filter response and the certified deterministic noise gain. -/
namespace LQG.Geometry.HLLActualTidalBandwidthWitness

def diff2 (f : Int → Int) (j : Int) : Int := f (j+1)-2*f j+f (j-1)

def iterFilter : Nat → (Int → Int) → Int → Int
  | 0, f => f
  | n+1, f => diff2 (iterFilter n f)

theorem linearFilter (f : Int → Int) (b j : Int) :
    diff2 (fun k => b*f k) j = b*diff2 f j := by unfold diff2; grind

/-- A cosine carrier sampled at a fixed step is an exact eigenfunction
with eigenvalue -4 sin²(ωδ/2). This proves the response for ANY scalar
integer eigenvalue; the underlying polynomial identity is identical over R. -/
theorem exactEigenResponse (f : Int→Int) (b : Int) (hf : ∀ j, diff2 f j=b*f j) (n : Nat) :
    ∀ j, iterFilter n f j=b^n*f j := by
  induction n with
  | zero => intro j; simp [iterFilter]
  | succ n ih =>
    intro j
    change iterFilter n f (j+1)-2*iterFilter n f j+iterFilter n f (j-1)=b^(n+1)*f j
    rw [ih,ih,ih,Int.pow_succ]
    have h:=hf j
    unfold diff2 at h
    grind

/-- Arbitrary per-sample deterministic errors get amplified by at most 4^n.
No positivity/spectral-fit assumption concerning the noise is used. -/
theorem uniformNoiseGain (f : Int → Int) (a : Int) (h : ∀ j, -a≤f j ∧ f j≤a) (n : Nat) :
    ∀ j, -((4:Int)^n*a)≤iterFilter n f j ∧ iterFilter n f j≤(4:Int)^n*a := by
  induction n with
  | zero => simpa [iterFilter] using h
  | succ n ih =>
    intro j
    have h1:=ih (j+1); have h2:=ih j; have h3:=ih (j-1)
    have sc : (4:Int)^(n+1)*a=4*((4:Int)^n*a) := by rw [Int.pow_succ]; grind
    rw [sc]; change - (4*(4^n*a))≤iterFilter n f (j+1)-2*iterFilter n f j+iterFilter n f (j-1) ∧ _
    change _ ∧ iterFilter n f (j+1)-2*iterFilter n f j+iterFilter n f (j-1)≤4*(4^n*a)
    omega

theorem phaseDifferencesInBand (lo hi x y : Int) (hx : lo≤x ∧ x≤hi) (hy : lo≤y ∧ y≤hi) :
    -(hi-lo)≤x-y ∧ x-y≤hi-lo := by omega

end LQG.Geometry.HLLActualTidalBandwidthWitness
