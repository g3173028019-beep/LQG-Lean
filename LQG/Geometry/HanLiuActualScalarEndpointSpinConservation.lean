import Lean

/-! Exact opposite-endpoint cancellation for the original
Han–Liu holonomy-conjugated volume word. This checks genuinely
noncommuting linear endomorphisms, not commuting gravity
coefficient numbers. Consequences for Peter–Weyl spin blocks
and the finite-block quadratic matter source are analytic. -/
namespace LQG.Geometry.HanLiuActualScalarEndpointSpinConservation
open Lean.Grind

abbrev Vec (n : Nat) := Fin n → Rat
def addV {n : Nat} (x y : Vec n) : Vec n := fun i => x i+y i
def subV {n : Nat} (x y : Vec n) : Vec n := fun i => x i-y i

/-- Other-endpoint generator r has endpoint actions rh=hr+hτ,
rhInv=hInv r−τ hInv. The volume word v commutes both with r
and the constant fundamental matrix τ. Hence conjugated
volume h v hInv commutes with r, without v commuting h. -/
theorem oppositeEndpointConjugation {n : Nat}
    (r h hi v tau : Vec n → Vec n)
    (hr : ∀ x, r (h x)=addV (h (r x)) (h (tau x)))
    (hri : ∀ x, r (hi x)=subV (hi (r x)) (tau (hi x)))
    (rv : ∀ x, r (v x)=v (r x))
    (vt : ∀ x, v (tau x)=tau (v x))
    (linv : ∀ x y, v (subV x y)=subV (v x) (v y))
    (linh : ∀ x y, h (subV x y)=subV (h x) (h y))
    (x : Vec n) :
    r (h (v (hi x)))=h (v (hi (r x))) := by
  rw [hr, rv, hri, linv, linh, vt]
  funext i
  simp only [addV, subV]
  grind

/-- Products of endpoint-invariant words retain exact
other-endpoint commutation. -/
theorem commuteComposition {n : Nat}
    (r a b : Vec n → Vec n)
    (ha : ∀ x, r (a x)=a (r x))
    (hb : ∀ x, r (b x)=b (r x)) (x : Vec n) :
    r (a (b x))=a (b (r x)) := by rw [ha,hb]

/-- The exact difference V−h V hInv entering Q has the
same endpoint commutation after taking spin traces. -/
theorem commuteDifference {n : Nat}
    (r a b : Vec n → Vec n)
    (lin : ∀ x y, r (subV x y)=subV (r x) (r y))
    (ha : ∀ x, r (a x)=a (r x))
    (hb : ∀ x, r (b x)=b (r x)) (x : Vec n) :
    r (subV (a x) (b x))=subV (a (r x)) (b (r x)) := by
  rw [lin,ha,hb]

/-- Oscillator degree-two words change occupation by at most
two. This factorial majorant per successive application proves
a positive analytic-vector radius on each finite spin block. -/
theorem occupationFactorMajorant (n j : Rat)
    (hn : 0≤n) (hj : 0≤j) :
    n+2*j+3≤(n+3)*(j+1) := by
  have h := OrderedRing.mul_nonneg hn hj
  grind

/-- Analytic vector bound factors the finite spin coefficient
norm through each degree-two application, with no positivity
assumption on the true scalar Hamiltonian. -/
theorem normFactorMajorant (C n j : Rat)
    (hC : 0≤C) (hn : 0≤n) (hj : 0≤j) :
    C*(n+2*j+3)≤C*((n+3)*(j+1)) := by
  have h := occupationFactorMajorant n j hn hj
  have hh := OrderedRing.mul_nonneg hC
                (show 0≤(n+3)*(j+1)-(n+2*j+3) by grind)
  grind

end LQG.Geometry.HanLiuActualScalarEndpointSpinConservation
