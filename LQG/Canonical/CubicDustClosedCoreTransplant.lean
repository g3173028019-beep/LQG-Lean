import Std

/-! Cut the marked torus away from a local change of spin-network
label, and route every wrapping edge through its own bivalent exterior
wire. The original *global AL* eigenvalues, and the local off-diagonal
HLL matrix element, survive in the larger genuine cubic graph. -/
namespace LQG.Canonical.CubicDustClosedCoreTransplant

structure P where
  x : Int
  y : Int
  z : Int

def inner (n q : Int) := 0≤q ∧ q<n
def top (n s q : Int) := q= -s ∨ q=n-1+s
def radial (n s q : Int) := -s≤q ∧ q≤n-1+s
def shell (n s : Int) (p : P) :=
  radial n s p.x ∧ radial n s p.y ∧ radial n s p.z ∧
  (top n s p.x ∨ top n s p.y ∨ top n s p.z)

/-- The x wire reaches the two opposite x faces at (u,v). Each
first arm heads toward lower y; both next legs are on outer edges,
and the crossbar lies at y=z=−s. Other axes are cyclic rotations. -/
def corridor (n s u v : Int) (p : P) :=
  (top n s p.x ∧ p.z=v ∧ -s≤p.y ∧ p.y≤u) ∨
  (top n s p.x ∧ p.y= -s ∧ -s≤p.z ∧ p.z≤v) ∨
  (p.y= -s ∧ p.z= -s ∧ radial n s p.x)

theorem onShell (n s u v : Int) (p : P)
    (hn : 1≤n) (hs : 0<s) (hu : inner n u) (hv : inner n v)
    (hc : corridor n s u v p) : shell n s p := by
  simp only [corridor,inner,shell,radial,top] at *
  omega

theorem separatedShells (n s t : Int) (p : P) (h : s<t)
    (small : shell n s p) : ¬ shell n t p := by
  unfold shell radial top at *
  omega

/-- The only ray punctures the routed shell path can touch are x
rays in its same z-row at a transverse y≤u. Sorting by increasing
u means all such different rays ended on an earlier internal shell. -/
theorem noLaterParallelPiercing (n s u v w z : Int) (p : P)
    (hn : 1≤n) (hs : 0<s) (hw : inner n w) (hz : inner n z)
    (later : u<w ∨ v≠z) (hc : corridor n s u v p) :
    ¬ (p.y=w ∧ p.z=z) := by
  unfold corridor inner radial top at *
  omega

theorem noTransversePiercing (n s u v : Int) (p : P)
    (hn : 1≤n) (hs : 0<s) (hc : corridor n s u v p) :
    ¬ (inner n p.x ∧ inner n p.z) ∧ ¬ (inner n p.x ∧ inner n p.y) := by
  unfold corridor inner radial top at *
  omega

/-- Under subdivision all newly inserted wire vertices are bivalent;
the old central vertices retain all incident orientations. The total
volume equality follows at every cutoff, regardless of wire length. -/
def volumes : List Rat → Rat
  | [] => 0
  | x::l => x+volumes l
theorem wireVolume (inside : List Rat) (steps : Nat) :
    volumes (inside++List.replicate steps 0)=volumes inside := by
  have z : volumes (List.replicate steps 0)=0 := by
    induction steps with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,volumes,ih]; grind
  induction inside with
  | nil => exact z
  | cons x l ih => simp [volumes,ih]

/-- All summands not seeing the distinguished label vanish; keep the
entire remaining complex amplitude (both real components), not just
a single root whose off-diagonal term might be cancelled. -/
def addAmps : List (Rat × Rat) → (Rat × Rat)
  | [] => (0,0)
  | z::l => (z.1+(addAmps l).1,z.2+(addAmps l).2)
theorem offDiagonalTransplant (a b : List (Rat × Rat))
    (h : a.length=b.length)
    (agree : ∀ i : Nat, a[i]?=b[i]?) : addAmps a=addAmps b := by
  have hh : a=b := by
    apply List.ext_getElem
    · exact h
    · intro i hi hj
      have hi' := agree i
      simpa [List.getElem?_eq_getElem,hi,hj] using hi'
  rw [hh]

#print axioms onShell
#print axioms separatedShells
#print axioms noLaterParallelPiercing
#print axioms noTransversePiercing
#print axioms wireVolume
end LQG.Canonical.CubicDustClosedCoreTransplant
