import LQG.SpinFoam.MelonTransportTrichotomy

/-! Exact projective eigenline classification of the full closed
transport, not just a neighborhood of one chosen line. The determinant
of a spinor and its transported copy is a quadratic binary form.
In a regular basis it factors into the two distinct eigenlines; in the
parabolic Jordan basis it is the square of the unique eigenline.
In the scalar stratum the entire projective line is saturated.
Moreover the two actual endpoint determinant expressions are those
used in the regular quadratic and parabolic quartic estimates. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

def combine (z0 z1 : Vec K) (a b : K) : Vec K :=
  vadd (smul a z0) (smul b z1)

def firstCoordinate (z0 z1 z : Vec K) : K :=
  wedge z z1/wedge z0 z1

def secondCoordinate (z0 z1 z : Vec K) : K :=
  wedge z0 z/wedge z0 z1

theorem basis_decompose (z0 z1 z : Vec K) (h : wedge z0 z1≠0) :
    combine z0 z1 (firstCoordinate z0 z1 z) (secondCoordinate z0 z1 z)=z := by
  have D : z0.1*z1.2-z0.2*z1.1≠0 := h
  apply Prod.ext <;>
    simp only [combine,vadd,smul,firstCoordinate,secondCoordinate,wedge] <;> grind

theorem basis_wedge (z0 z1 : Vec K) (a b c d : K) :
    wedge (combine z0 z1 a b) (combine z0 z1 c d)=
      wedge z0 z1*(a*d-b*c) := by
  simp only [combine,vadd,smul,wedge]
  grind

theorem transport_add (M : Mat K) (z w : Vec K) :
    applyMat M (vadd z w)=vadd (applyMat M z) (applyMat M w) := by
  apply Prod.ext <;> simp only [applyMat,vadd] <;> grind

theorem regular_transport_coordinates (M : Mat K) (z0 z1 : Vec K) (r s a b : K)
    (h0 : applyMat M z0=smul r z0) (h1 : applyMat M z1=smul s z1) :
    applyMat M (combine z0 z1 a b)=combine z0 z1 (r*a) (s*b) := by
  unfold combine
  rw [transport_add,transport_linear_scale,transport_linear_scale,h0,h1]
  apply Prod.ext <;> simp only [vadd,smul] <;> grind

theorem parabolic_transport_coordinates (M : Mat K) (z0 z1 : Vec K) (r a b : K)
    (h0 : applyMat M z0=smul r z0)
    (h1 : applyMat M z1=vadd z0 (smul r z1)) :
    applyMat M (combine z0 z1 a b)=combine z0 z1 (r*a+b) (r*b) := by
  unfold combine
  rw [transport_add,transport_linear_scale,transport_linear_scale,h0,h1]
  apply Prod.ext <;> simp only [vadd,smul] <;> grind

theorem regular_face_front_det (z0 z1 : Vec K) (u v : K) :
    wedge (combine z0 z1 1 v) (combine z0 z1 1 u)=wedge z0 z1*(u-v) := by
  rw [basis_wedge];grind

theorem regular_face_back_det (M : Mat K) (z0 z1 : Vec K) (r s u v : K)
    (h0 : applyMat M z0=smul r z0) (h1 : applyMat M z1=smul s z1) :
    wedge (applyMat M (combine z0 z1 1 v)) (combine z0 z1 1 u)=
      wedge z0 z1*(r*u-s*v) := by
  rw [regular_transport_coordinates M z0 z1 r s 1 v h0 h1,basis_wedge];grind

theorem parabolic_face_back_det (M : Mat K) (z0 z1 : Vec K) (r u v : K)
    (h0 : applyMat M z0=smul r z0)
    (h1 : applyMat M z1=vadd z0 (smul r z1)) :
    wedge (applyMat M (combine z0 z1 1 v)) (combine z0 z1 1 u)=
      wedge z0 z1*(r*(u-v)+u*v) := by
  rw [parabolic_transport_coordinates M z0 z1 r 1 v h0 h1,basis_wedge];grind

theorem regular_inverse_coordinate (d r s u v : K) (hd : d≠0) (h : r≠s) :
    let F:=d*(u-v)
    let G:=d*(r*u-s*v)
    u=(G-s*F)/(d*(r-s)) ∧ v=(G-r*F)/(d*(r-s)) := by
  dsimp only
  constructor <;> grind

theorem parabolic_quartic_coordinate (d r u v : K) (hd : d≠0) :
    let α:=u-v
    let F:=d*α
    let G:=d*(r*α+u*v)
    v^2=(G-(r+v)*F)/d := by
  dsimp only
  grind

theorem regular_eigenline_form (M : Mat K) (z0 z1 : Vec K) (r s a b : K)
    (h0 : applyMat M z0=smul r z0) (h1 : applyMat M z1=smul s z1) :
    wedge (combine z0 z1 a b) (applyMat M (combine z0 z1 a b))=
      wedge z0 z1*(s-r)*a*b := by
  rw [regular_transport_coordinates M z0 z1 r s a b h0 h1,basis_wedge];grind

theorem parabolic_eigenline_form (M : Mat K) (z0 z1 : Vec K) (r a b : K)
    (h0 : applyMat M z0=smul r z0)
    (h1 : applyMat M z1=vadd z0 (smul r z1)) :
    wedge (combine z0 z1 a b) (applyMat M (combine z0 z1 a b))=
      -wedge z0 z1*b^2 := by
  rw [parabolic_transport_coordinates M z0 z1 r a b h0 h1,basis_wedge];grind

theorem exactly_two_regular_lines (M : Mat K) (z0 z1 z : Vec K) (r s : K)
    (h : wedge z0 z1≠0) (hrs : r≠s)
    (h0 : applyMat M z0=smul r z0) (h1 : applyMat M z1=smul s z1) :
    wedge z (applyMat M z)=0 ↔
      (∃c:K,z=smul c z0) ∨ (∃c:K,z=smul c z1) := by
  constructor
  · intro H
    have E:=basis_decompose z0 z1 z h
    let a:=firstCoordinate z0 z1 z
    let b:=secondCoordinate z0 z1 z
    change combine z0 z1 a b=z at E
    rw [←E,regular_eigenline_form M z0 z1 r s a b h0 h1] at H
    have S : s-r≠0 := by intro S;apply hrs;grind
    have P : wedge z0 z1*(s-r)≠0 := by
      intro F
      rcases Field.of_mul_eq_zero F with F|F
      · exact h F
      · exact S F
    rcases Field.of_mul_eq_zero H with H|H
    · rcases Field.of_mul_eq_zero H with H|H
      · exact False.elim (P H)
      · apply Or.inr
        refine ⟨b,?_⟩
        rw [←E,H]
        apply Prod.ext <;> simp only [combine,vadd,smul] <;> grind
    · apply Or.inl
      refine ⟨a,?_⟩
      rw [←E,H]
      apply Prod.ext <;> simp only [combine,vadd,smul] <;> grind
  · rintro (⟨c,rfl⟩|⟨c,rfl⟩)
    · rw [transport_linear_scale,h0];simp only [wedge,smul];grind
    · rw [transport_linear_scale,h1];simp only [wedge,smul];grind

theorem exactly_one_parabolic_line (M : Mat K) (z0 z1 z : Vec K) (r : K)
    (h : wedge z0 z1≠0)
    (h0 : applyMat M z0=smul r z0)
    (h1 : applyMat M z1=vadd z0 (smul r z1)) :
    wedge z (applyMat M z)=0 ↔ ∃c:K,z=smul c z0 := by
  constructor
  · intro H
    have E:=basis_decompose z0 z1 z h
    let a:=firstCoordinate z0 z1 z
    let b:=secondCoordinate z0 z1 z
    change combine z0 z1 a b=z at E
    rw [←E,parabolic_eigenline_form M z0 z1 r a b h0 h1] at H
    have T : -wedge z0 z1≠0 := by intro T;apply h;grind
    have B : b^2=0 := (Field.of_mul_eq_zero H).resolve_left T
    have B' : b*b=0 := by grind
    have Z : b=0 := (Field.of_mul_eq_zero B').elim id id
    refine ⟨a,?_⟩
    rw [←E,Z]
    apply Prod.ext <;> simp only [combine,vadd,smul] <;> grind
  · rintro ⟨c,rfl⟩
    rw [transport_linear_scale,h0];simp only [wedge,smul];grind

theorem every_central_line (r : K) (z : Vec K) :
    wedge z (applyMat (scalarMat r) z)=0 := by
  simp only [wedge,applyMat,scalarMat]
  grind

#print axioms basis_decompose
#print axioms regular_face_back_det
#print axioms parabolic_face_back_det
#print axioms regular_inverse_coordinate
#print axioms parabolic_quartic_coordinate
#print axioms exactly_two_regular_lines
#print axioms exactly_one_parabolic_line
#print axioms every_central_line
end LQG.SpinFoam.ClosedTransport
