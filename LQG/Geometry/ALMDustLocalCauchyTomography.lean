import Lean

/-! Finite exact bookkeeping for the shrinking-window estimate on the
actual dust time-difference. The physical covariance estimates and
Sobolev/spectral arguments are in the companion note. -/
namespace LQG.Geometry.ALMDustLocalCauchyTomography
open Lean.Grind

def accum {ι : Type} : List ι → (ι → Rat) → Rat
  | [], _ => 0
  | i::xs, f => f i+accum xs f

theorem accum_mono {ι : Type} (xs : List ι) {f g : ι → Rat}
    (h : ∀ i, f i ≤ g i) : accum xs f ≤ accum xs g := by
  induction xs with
  | nil => simp [accum]
  | cons i xs ih =>
    simp only [accum]
    have hi := h i
    grind

theorem accum_scale {ι : Type} (xs : List ι) (a : Rat) (f : ι → Rat) :
    accum xs (fun i => a*f i)=a*accum xs f := by
  induction xs with
  | nil => simp [accum]
  | cons i xs ih => simp only [accum,ih]; grind

theorem factorDouble {ι : Type} (xs : List ι) (e : Rat) (u : ι→Rat) :
    accum xs (fun i => accum xs (fun j => e*u i*u j)) =
      e*(accum xs u)^2 := by
  have h (i : ι) : accum xs (fun j => e*u i*u j)=(e*u i)*accum xs u :=
    accum_scale xs (e*u i) u
  simp only [h]
  have h' : (fun i => e * u i * accum xs u) =
      (fun i => (e*accum xs u)*u i) := by
    funext i; grind
  rw [h', accum_scale]
  grind

/-- Weighted diagonal and offstar covariance contributions. C and e are
the one-star variance bound and cross-star uniform covariance envelope.
No independence hypothesis is hidden in this estimate. -/
theorem covarianceEnvelope {ι : Type} (sites : List ι)
    (d w u : ι→Rat) (off : ι→ι→Rat) (C e : Rat)
    (hd : ∀ i, d i≤C*(w i)^2)
    (ho : ∀ i j, off i j≤e*u i*u j) :
    accum sites d + accum sites (fun i => accum sites (off i)) ≤
      C*accum sites (fun i => (w i)^2)+e*(accum sites u)^2 := by
  have h1 := accum_mono sites hd
  rw [accum_scale] at h1
  have h2 := accum_mono sites (fun i => accum_mono sites (ho i))
  rw [factorDouble] at h2
  grind

/-- Cubic spatial dimension, h=δ^10: squared centered noise for
an order m window derivative is h/δ^(3+2m), m=0,1,2,3. The worst
order three remains O(δ); H² control then yields C¹ in dimension 3. -/
theorem sobolevPowers (d : Rat) :
    d^3*d^7=d^10 ∧ d^5*d^5=d^10 ∧ d^7*d^3=d^10 ∧ d^9*d=d^10 := by
  repeat' constructor
  all_goals grind

/-- If all six large oriented motif drifts cancel at a cube center,
every common spatial test weight and every derivative of that weight
cancel them as well, before the 1/h proper-clock rescaling. -/
theorem motifCancellation (w p q r : Rat) :
    w*p+w*q+w*r+w*(-p)+w*(-q)+w*(-r)=0 := by grind

/-- Full scalar constraint, not an assumption that off-diagonals are
identically zero before measuring. -/
def ham (a b c l m n : Rat) :=
   (a+b+c)^2-(a^2+b^2+c^2+2*(l^2+m^2+n^2))

theorem hamReadout (a b c l m n : Rat) :
    ham a b c l m n=2*(a*b+b*c+c*a-l^2-m^2-n^2) := by
  simp only [ham]
  grind

theorem gowdyConstraint (f : Rat) :
    ham (1/2+f) (1/2-f) (f^2-1/4) 0 0 0=0 := by
  simp only [ham]
  grind

/-- Three physical magnetic components formed by cyclic curl rows and
the equality forced on the polarized profile by momentum conservation. -/
theorem magneticCurl (fp : Rat) :
    ((0 : Rat)-(-fp))=(fp-0) ∧
    (fp+(-fp))=0 := by constructor <;> grind

end LQG.Geometry.ALMDustLocalCauchyTomography
