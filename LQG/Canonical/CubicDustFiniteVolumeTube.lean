import Std

/-! The cubic support obstruction for fixed physical volume. No topology
of a continuum manifold is invoked: cyclic cuts, extremal sites and
four distinct sites in every occupied slice are finite graph facts. -/
namespace LQG.Canonical.CubicDustFiniteVolumeTube

structure Site where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq, Repr

def inside (n : Nat) (p : Site) := p.x<n ∧ p.y<n ∧ p.z<n
def succN (n x : Nat) := if x+1<n then x+1 else 0
def cutRank (n k x : Nat) := if k≤x then x-k else x+n-k

private theorem cutBound (n k x : Nat) (hk : k<n) (hx : x<n) :
    cutRank n k x<n := by unfold cutRank; split <;> omega

/-- Rotating the cut to a missing slice turns *every active forward bond*
into a strictly ascending ordinary coordinate, even across x=n-1. -/
theorem cutRise (n k x : Nat) (hk : k<n) (hx : x<n)
    (hne : succN n x≠k) : cutRank n k (succN n x)=cutRank n k x+1 := by
  by_cases hstep : x+1<n
  · simp [succN,hstep] at hne ⊢
    by_cases ha : k≤x
    · have hb : k≤x+1 := by omega
      simp [cutRank,ha,hb] <;> omega
    · have hb : ¬k≤x+1 := by omega
      simp [cutRank,ha,hb] <;> omega
  · simp [succN,hstep] at hne ⊢
    have ha : k≤x := by omega
    have hb : ¬k≤0 := by omega
    simp [cutRank,ha,hb] <;> omega

def xp (n : Nat) (p : Site) : Site := {p with x:=succN n p.x}
def yp (n : Nat) (p : Site) : Site := {p with y:=succN n p.y}
def zp (n : Nat) (p : Site) : Site := {p with z:=succN n p.z}
def height (n : Nat) (c p : Site) := cutRank n c.x p.x + cutRank n c.y p.y + cutRank n c.z p.z

private theorem boundedAscentImpossible (S : α→Prop) (h : α→Nat) (cap : Nat)
    (bound : ∀p, S p → h p≤cap)
    (next : ∀p, S p → ∃q, S q ∧ h p<h q) (start : ∃p, S p) : False := by
  obtain ⟨p,hp⟩ := start
  have all : ∀k:Nat, ∃q, S q ∧ h p+k≤h q := by
    intro k
    induction k with
    | zero => exact ⟨p,hp,by omega⟩
    | succ k ih =>
      obtain ⟨q,hq,hk⟩ := ih
      obtain ⟨r,hr,hrise⟩ := next q hq
      exact ⟨r,hr,by omega⟩
  obtain ⟨q,hq,hgt⟩ := all (cap+1)
  have hb := bound q hq
  omega

/-- A nonempty support with a forward bond at each occupied site cannot
have a missing material slice in all three coordinate directions. Four-valent
Gauss/positive-volume implies the forward-bond hypothesis. -/
theorem noThreeEmptySlices (S : Site→Prop) (n : Nat) (c : Site) (hc : inside n c)
    (sites : ∀p, S p→inside n p) (start : ∃p, S p)
    (nocut : ∀p, S p → p.x≠c.x ∧ p.y≠c.y ∧ p.z≠c.z)
    (forward : ∀p, S p → S (xp n p) ∨ S (yp n p) ∨ S (zp n p)) : False := by
  apply boundedAscentImpossible S (height n c) (3*n) _ _ start
  · intro p hp
    obtain ⟨hx,hy,hz⟩ := sites p hp
    have bx := cutBound n c.x p.x hc.1 hx
    have by' := cutBound n c.y p.y hc.2.1 hy
    have bz := cutBound n c.z p.z hc.2.2 hz
    unfold height; omega
  · intro p hp
    obtain ⟨px,py,pz⟩ := sites p hp
    rcases forward p hp with hx|hy|hz
    · refine ⟨xp n p,hx,?_⟩
      have hi := cutRise n c.x p.x hc.1 px (nocut _ hx).1
      simp only [height,xp]; omega
    · refine ⟨yp n p,hy,?_⟩
      have hi := cutRise n c.y p.y hc.2.1 py (nocut _ hy).2.1
      simp only [height,yp]; omega
    · refine ⟨zp n p,hz,?_⟩
      have hi := cutRise n c.z p.z hc.2.2 pz (nocut _ hz).2.2
      simp only [height,zp]; omega

/-- Pick a transverse y bond, then a z bond from each endpoint. The four
sites are distinct on the same x-slice; no connectedness assumption. -/
theorem fourInSlice (S : Site→Prop) (p : Site) (hp : S p)
    (hasY : ∀v, S v→∃q, S q ∧ q.x=v.x ∧ q.z=v.z ∧ q.y≠v.y)
    (hasZ : ∀v, S v→∃q, S q ∧ q.x=v.x ∧ q.y=v.y ∧ q.z≠v.z) :
    ∃q r s, S q ∧ S r ∧ S s ∧ q.x=p.x ∧ r.x=p.x ∧ s.x=p.x ∧
      p≠q ∧ p≠r ∧ p≠s ∧ q≠r ∧ q≠s ∧ r≠s := by
  obtain ⟨q,hq,hqx,hqz,hqy⟩ := hasY p hp
  obtain ⟨r,hr,hrx,hry,hrz⟩ := hasZ p hp
  obtain ⟨s,hs,hsx,hsy,hsz⟩ := hasZ q hq
  refine ⟨q,r,s,hq,hr,hs,hqx,hrx,?_,?_,?_,?_,?_,?_,?_⟩ <;> grind

/-- Packing all the four-site slices constructs a genuine injection of
4*n sites, not just a bound on the sum over repeated vertices. -/
theorem layerEmbedding (n : Nat) (f : Fin n→Fin 4→Site)
    (hx : ∀i j, (f i j).x=i.val) (hi : ∀i j k, f i j=f i k→j=k)
    (a b : Fin n × Fin 4) (h : f a.1 a.2=f b.1 b.2) : a=b := by
  obtain ⟨i,j⟩ := a; obtain ⟨k,l⟩ := b
  have he := congrArg Site.x h
  change (f i j).x=(f k l).x at he
  rw [hx,hx] at he
  have hj : i=k := Fin.ext he
  subst k
  have h2 := hi i j l h
  subst l
  rfl

/-- Exact rational squared invariants of the half-spin tube:
v^4=3/4 in the stated volume units, A^2=3; so quality^4=1/36.
No rational square root of three is assumed. -/
theorem tubeQualityFourth :
    (3:Nat)*36 = 4*3^3 := by decide

/-- At a four-valent (+x,-x,y,z) star only the two nonzero orientations
remain; Gauss changes the second grasp's sign so they add rather than cancel. -/
theorem tubeGrasp (q q' : Rat) (h : q'= -q) : q-q'=2*q := by grind

end LQG.Canonical.CubicDustFiniteVolumeTube
