import LQG.Kinematics.KnotScreenFiniteContacts
/-! On the *same spatial Clifford torus*, intersections of two primitive
winding supports are parametrized exactly by roots of unity of order
dividing the signed determinant. The zero-determinant case is coincident
support, not infinitely many independent two-curve vertices. At every
actual intersection of nonparallel slopes, the transverse phase
derivative is twice that determinant in the chosen half-angle chart. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Intersection
open Lean.Grind ClosedCarrier ClosedCarrier.Laws RationalContacts
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def det (a b:Slope):Int:=a.first*b.second-a.second*b.first
def obstruction (b:Slope) (v:Phase R×Phase R):Phase R:=
  deckPower v.1 b.second*(deckPower v.2 b.first)⁻¹
private theorem neg_power (x:Phase R) (n:Int):deckPower x (-n)=(deckPower x n)⁻¹:=by
  apply Eq.symm;apply inverse_of_product_one
  rw [←power_add,show n+ -n=0 by omega,power_zero]
theorem character_of_slope (a b:Slope) (t:Phase R):obstruction b (winding a t)=deckPower t (det a b):=by
  dsimp only [obstruction,winding,det];rw [repeated,repeated,←neg_power,←power_add]
  congr 1
theorem detects (b:Slope) (v:Phase R×Phase R):obstruction b v=1 ↔ slopeEq b v:=by
  constructor
  · intro e;have k:=congrArg (fun w=>w*deckPower v.2 b.first) e
    simpa only [slopeEq,obstruction,assoc,inverseL,unitR,unitL] using k
  · intro e;change deckPower v.1 b.second*(deckPower v.2 b.first)⁻¹=1;change deckPower v.1 b.second=deckPower v.2 b.first at e
    rw [e,inverseR]
theorem same_site {l r:R} (h:Radii l r) (a b:Slope) (t:Phase R):
    (∃q:Phase R,spacePoint b l r q=spacePoint a l r t) ↔ deckPower t (det a b)=1:=by
  rw [←character_of_slope,detects,exact_phase]
  constructor
  · rintro ⟨q,e⟩;have p:=congrArg (decode l r) e
    dsimp only [spacePoint] at p;rw [read_phase h,read_phase h] at p
    exact ⟨q,Prod.ext (Subtype.ext (congrArg Prod.fst p)) (Subtype.ext (congrArg Prod.snd p))⟩
  · rintro ⟨q,e⟩;exact ⟨q,congrArg (fun v=>project (pairL l r v)) e⟩
theorem equal_if_parallel {l r:R} (h:Radii l r) (a b:Slope) (z:det a b=0):
    ∀p:Space R,equation a l r p=0 ↔ equation b l r p=0:=by
  have zz:det b a=0:=by dsimp [det] at *;rw [Int.mul_comm b.first a.second,Int.mul_comm b.second a.first];omega
  intro p;rw [zero_eq,zero_eq,true_image h,true_image h]
  constructor
  · rintro ⟨t,rfl⟩;apply (same_site h a b t).mpr;rw [z,power_zero]
  · rintro ⟨t,rfl⟩;apply (same_site h b a t).mpr;rw [zz,power_zero]
/-- This real test is used only locally at an actual crossing where
the phase mismatch is +1; its zero locus alone also includes phase -1. -/
def normal (b:Slope) (l r:R) (p:Space R):R:=
  let z:=decode l r p;((rawInt z.1 b.second).mul (rawInt z.2 b.first).bar).im
theorem normal_on (a b:Slope) {l r:R} (h:Radii l r) (t:Phase R):
    normal b l r (spacePoint a l r t)=(deckPower t (det a b)).val.im:=by
  unfold normal spacePoint;rw [read_phase h]
  rw [←character_of_slope];dsimp only [obstruction];rw [←value_int,←value_int];rfl
theorem crossing_jet (a b:Slope) {l r:R} (h:Radii l r) (t:Phase R)
    (on:∃q:Phase R,spacePoint b l r q=spacePoint a l r t):
    Jet (fun x:R=>normal b l r (spacePoint a l r (t*base x))) 0 (rate (det a b)):=by
  have root:deckPower t (det a b)=1:=(same_site h a b t).mp on
  have same: (fun x:R=>normal b l r (spacePoint a l r (t*base x)))=
      fun x=>(rawInt (base x).val (det a b)).im:=by
    funext x;rw [normal_on _ _ h,power_product,root,unitL,value_int]
  rw [same];exact signed_jet _
#print axioms same_site
#print axioms equal_if_parallel
#print axioms crossing_jet
end LQG.Kinematics.Trefoil.TorusKnot.Intersection
