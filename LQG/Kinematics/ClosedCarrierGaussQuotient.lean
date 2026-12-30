import LQG.Kinematics.ClosedCarrierDeckGroup
/-! A classification of ALL multiplicative transports on arcs of a
circle with recorded winding, not just the endpoint frames used in the
sampling formula. Based representatives split into a frame at every
point and one unconstrained group-valued loop. The full vertex gauge
quotient is exactly the conjugacy classes of that single monodromy. -/
namespace LQG.Kinematics.ClosedCarrier
universe u v
open Laws
variable {G : Type u} [One G] [Mul G] [Inv G] [Laws G] {P : Type v}

/-- Finite lifted paths from x to y on the parametrized circle have an
integer seam crossing count; composing at a point adds signed windings. -/
structure Field (P : Type v) (G : Type u) [One G] [Mul G] where
  hol : P → P → Int → G
  unit : ∀ x,hol x x 0=1
  glue : ∀ x y z n m,hol x y n*hol y z m=hol x z (n+m)

namespace Field
variable (A B : Field P G)
def frame (b x : P) : G := A.hol b x 0
def monodromy (b : P) : G := A.hol b b 1
theorem reverse (x y : P) (n : Int) : (A.hol x y n)⁻¹=A.hol y x (-n) := by
  apply inverse_of_product_one
  rw [A.glue,show n+(-n)=0 by omega,A.unit]
theorem loop_power (b : P) (n : Int) : A.hol b b n=deckPower (A.monodromy b) n := by
  apply steps_determine (A.monodromy b) (f:=fun k=>A.hol b b k) (h:=deckPower _) _ _ (power_step _) n
  · exact A.unit b
  · intro k;exact (A.glue b b b k 1).symm
theorem normal (b x y : P) (n : Int) :
    A.hol x y n=(A.frame b x)⁻¹*deckPower (A.monodromy b) n*A.frame b y := by
  have hx : A.frame b x*A.hol x y n=A.hol b y n := by
    simpa only [frame,Int.zero_add] using A.glue b x y 0 n
  have hy : A.hol b b n*A.frame b y=A.hol b y n := by
    simpa only [frame,Int.add_zero] using A.glue b b y n 0
  rw [←A.loop_power,assoc,hy,←hx,inv_left]

def fromFrames (F : P → G) (M : G) : Field P G where
  hol x y n := (F x)⁻¹*deckPower M n*F y
  unit x:=by rw [power_zero,unitR,inverseL]
  glue x y z n m:=by simp only [power_add,assoc,inv_right]

/-- No local or global constraint sets the monodromy to one. -/
theorem realizes (b : P) (M : G) : (fromFrames (fun _:P=>(1:G)) M).monodromy b=M := by
  simp only [monodromy,fromFrames,power_one,inv_unit,unitL,unitR]

/-- Full vertex gauge, including transformations nontrivial at the base point. -/
def GaugeEq : Prop :=
  ∃g:P→G,∀x y n,B.hol x y n=g x*A.hol x y n*(g y)⁻¹
theorem gauge_class (b : P) :
    A.GaugeEq B ↔ ∃k:G,B.monodromy b=k*A.monodromy b*k⁻¹ := by
  constructor
  · rintro ⟨g,h⟩;exact ⟨g b,h b b 1⟩
  · rintro ⟨k,h⟩
    let g:=fun x=>(B.frame b x)⁻¹*k*A.frame b x
    refine ⟨g,?_⟩
    intro x y n
    rw [A.normal b x y n,B.normal b x y n,h,conjugate_power]
    simp only [g,inv_mul,inv_inv,assoc,inv_right]
theorem based_class (b : P) :
    (∃g:P→G,g b=1 ∧ ∀x y n,B.hol x y n=g x*A.hol x y n*(g y)⁻¹)
     ↔ B.monodromy b=A.monodromy b := by
  constructor
  · rintro ⟨g,gb,h⟩;simpa only [monodromy,gb,inv_unit,unitL,unitR] using h b b 1
  · intro h
    let g:=fun x=>(B.frame b x)⁻¹*A.frame b x
    refine ⟨g,by simp only [g,frame,A.unit,B.unit,inv_unit,unitL],?_⟩
    intro x y n
    rw [A.normal b x y n,B.normal b x y n,h]
    simp only [g,inv_mul,inv_inv,assoc,inv_right]

/-- Moving the basepoint conjugates the same class; it never introduces
a second cycle variable. -/
theorem move_base (b x : P) : A.monodromy x=(A.frame b x)⁻¹*A.monodromy b*A.frame b x := by
  simpa only [monodromy,power_one] using A.normal b x x 1
#print axioms normal
#print axioms realizes
#print axioms gauge_class
#print axioms based_class
end Field
end LQG.Kinematics.ClosedCarrier
