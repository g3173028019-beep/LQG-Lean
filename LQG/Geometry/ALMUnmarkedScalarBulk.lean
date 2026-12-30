import Lean

/-! Freeness of physically area-colored graph automorphisms without
individual vertex IDs, and the actual four Kuhn-face areas which
supply local separation. Matter labels need distinguish at most
one unresolved orbital preparation, not every vertex. -/
namespace LQG.Geometry.ALMUnmarkedScalarBulk
open Lean.Grind

inductive Reach {V : Type} (adj : V→V→Prop) : V→V→Prop where
  | refl (a : V) : Reach adj a a
  | step {a b c : V} : Reach adj a b → adj b c → Reach adj a c

theorem fixedNeighbor {V E : Type} (adj : V→V→Prop) (color : V→V→E)
    (g : V→V) (mapA : ∀ u v, adj u v → adj (g u) (g v))
    (mapC : ∀ u v, adj u v → color (g u) (g v)=color u v)
    (localSep : ∀ u v w, adj u v → adj u w → color u v=color u w → v=w)
    {a b : V} (ha : g a=a) (ab : adj a b) : g b=b := by
  have h1:=mapA a b ab
  have h2:=mapC a b ab
  rw [ha] at h1 h2
  exact localSep a (g b) b h1 ab h2

theorem freeOnConnected {V E : Type} (adj : V→V→Prop) (color : V→V→E)
    (g : V→V) (mapA : ∀ u v, adj u v → adj (g u) (g v))
    (mapC : ∀ u v, adj u v → color (g u) (g v)=color u v)
    (localSep : ∀ u v w, adj u v → adj u w → color u v=color u w → v=w)
    {a b : V} (ha : g a=a) (p : Reach adj a b) : g b=b := by
  induction p with
  | refl => exact ha
  | step p ab ih => exact fixedNeighbor adj color g mapA mapC localSep ih ab

/-- A,B,C are the squared physical side stretches of one rectangular
Kuhn chain. These are the squared doubled areas in its two different
pairs. Non-equal endpoint stretches separate both pairs. -/
theorem faceSeparation (A B C : Rat) :
    A*B-B*C=B*(A-C) ∧ A*(B+C)-C*(A+B)=B*(A-C) := by
  constructor <;> grind

theorem faceClassGap (A B C : Rat) (a0 : 1≤A) (b0 : 1≤B)
    (c0 : 1≤C) (a1 : A≤4/3) (b1 : B≤4/3) :
    A*B< C*(A+B) := by
  have h0:=OrderedRing.mul_nonneg (show 0≤4/3-A by grind) (show 0≤B by grind)
  have h1:=OrderedRing.mul_nonneg (show 0≤C-1 by grind) (show 0≤A+B by grind)
  grind

/-- Concentrated middle and two-band mixtures agree in scalar mean;
after averaging away every address the symmetric second moment still
resolves the physical difference. -/
theorem unorderedMatterMoment (a m b p : Rat) (hu : p*a+(1-p)*b=m) :
    p*a^2+(1-p)*b^2-m^2=(m-a)*(b-m) := by
  rw [←hu]
  grind

/-- An invariant orbit sum normalized by 1/sqrt(n) has the original
norm when its n actual components are mutually orthogonal. -/
theorem orbitGram (n c z : Rat) (h : n*c^2=1) : n*(c^2*z)=z := by
  calc n*(c^2*z)=(n*c^2)*z := by grind
       _=_ := by rw [h];grind

end LQG.Geometry.ALMUnmarkedScalarBulk
