import Std

/-! Finite compact-graph positive-band, sharp-positive-volume channel.
Planar bouquets store invariant SU(2) recoupling labels. Counting is
done at fixed original edge spins, not at a fictitious local dimension.
The analytic note proves the true-energy band extraction and the
noncompact proper-time response between two sharp AL readings. -/
namespace LQG.Canonical.CubicDustPositiveBandMultiplicity

/-- m and n are twice the two physical spins on a planar bouquet; s is
the integer common spin obtained by coupling each loop to its dual. -/
structure Recoupling where
  m : Nat
  n : Nat
  s : Nat
  hm : s ≤ m
  hn : s ≤ n

structure Free where
  x : Nat
  y : Nat
  s : Nat
deriving DecidableEq

def encode (c : Recoupling) : Free := ⟨c.m-c.s,c.n-c.s,c.s⟩
def decode (f : Free) : Recoupling :=
  ⟨f.x+f.s,f.y+f.s,f.s,by omega,by omega⟩

theorem decodeEncode (c : Recoupling) : decode (encode c)=c := by
  cases c with
  | mk m n s hm hn =>
    simp [decode,encode];omega
theorem encodeDecode (f : Free) : encode (decode f)=f := by
  cases f;simp [decode,encode]
theorem exactWeight (c : Recoupling) :
    c.m+c.n=(encode c).x+(encode c).y+2*(encode c).s := by
  have h:=c.hm;have k:=c.hn;simp [encode];omega

/-- Four links on each square have four times a_j, where
a_j=(a0/2) sqrt(m(m+2)). No continuous replacement of spin labels. -/
theorem casimirBracket (m : Nat) :
    m^2≤m*(m+2) ∧ m*(m+2)<(m+1)^2 := by
  have h : 0≤m := Nat.zero_le _
  constructor <;> grind

theorem spinHalfChannels (s : Nat) : (s≤1 ∧ s≤1) ↔ (s=0 ∨ s=1) := by omega
theorem reciprocalCount (r d e : Rat) :
    (1-r)*d=1 → (1-r*r)*e=1 →
      (1-r)^2*(1-r^2)*(d*d*e)=1 := by grind

/-- Positive-band transfer: separate both ends rather than merely
removing the known zero modes. The high tail uses one energy norm per
preparation. The linear response remains bounded below after both cuts. -/
theorem retainedBand {a g lo hi : Rat}
    (l : lo≤a/4) (h : hi≤a/4) (b : a≤g+lo+hi) :
    a/2≤g := by grind

theorem timeDifference {a u x err : Rat} 
    (b : u*a/2≤x+err) (e : err≤u*a/4) : u*a/4≤x := by grind

/-- If the band filter already leaks toward the other geometry at
launch, a difference amplitude rather than zero-time subtraction of
PROBABILITIES is the experimentally distinguishable quantity. -/
theorem twoPositiveTimes (x y d : Rat) (el : d≤x+y)
    (hx : 0≤x) (hy : 0≤y) (hd : 0≤d) :
    d^2≤2*(x^2+y^2) := by
  have h:=Rat.mul_nonneg (show 0≤x+y-d by grind) (show 0≤x+y+d by grind)
  by_cases hxy : x≤y
  · have hn : 0≤y-x := by grind
    have sq:=Rat.mul_nonneg hn hn
    grind
  · have hn : 0≤x-y := by grind
    have sq:=Rat.mul_nonneg hn hn
    grind

/-- A full transverse layer may be retained instead of sparse bouquets:
two edge labels and one four-leg recoupling label per untouched site. -/
theorem planeExponent (side layers omitted : Nat) (h : layers+omitted=side) :
    3*(layers*side^2)+3*omitted*side^2=3*side^3 := by grind

#print axioms decodeEncode
#print axioms encodeDecode
#print axioms exactWeight
#print axioms casimirBracket
#print axioms reciprocalCount
#print axioms retainedBand
#print axioms twoPositiveTimes
end LQG.Canonical.CubicDustPositiveBandMultiplicity
