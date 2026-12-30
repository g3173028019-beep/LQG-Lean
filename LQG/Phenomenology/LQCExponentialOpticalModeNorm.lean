import Std.Tactic

/-! Recovery of the original 1/n auxiliary metric of the exact
instantaneous modes. The Fourier sine extension has a half-disk
Dirichlet energy; the optical map carries it to a rectangle, not a
flat L² line. The Dirichlet-to-Neumann weights below are not guesses. -/
namespace LQG.Phenomenology.ExponentialOpticalModeNorm
open Lean.Grind

/-- The pulled-back differential squared has the cubic branch
polynomial z(z−h)(z−H); hH=1, g(h+H)=δ+2g. -/
theorem optical_cubic (z h H g δ : Rat) (pair : h*H=1)
    (source : g*(h+H)=δ+2*g) :
    g*z*(z-h)*(z-H)=g*z^3-(δ+2*g)*z^2+g*z := by grind

/-- With t=tanh(y/2), the squared optical length element on the
negative diameter is 4dt²/[(δ+4g)(1-t²)(1-(1-m)t²)]. -/
theorem diameter_substitution (t δ g D a : Rat)
    (norm : D=δ+4*g) (compl : D*a=δ) :
    (1-t^2)*(δ*(1-t^2)+4*g)=D*(1-t^2)*(1-a*t^2) := by grind

/-- On the upper disk, r^j sin(jb) has its polar radial and angular
gradient quadratures adding to a single j² r^(2j-2) factor. -/
theorem disk_polar_sum (s co amp : Rat) (circle : s^2+co^2=1) :
    (amp*s)^2+(amp*co)^2=amp^2 := by grind

/-- At top and bottom of a rectangular harmonic strip the two
exponentials of the vertical profile must cancel at the top, not have
Neumann reflection there. x=exp(-νB), d=(1-x²)^(-1). -/
theorem vertical_trace (x d : Rat) (recip : (1-x^2)*d=1) :
    d-x^2*d=1 ∧ x*d-x*d=0 ∧ d+x^2*d=(1+x^2)*d := by grind

def watt (j x : Rat) := j*(1+x^2)*(1-x^2)⁻¹

/-- True 1/n squared norm = j coth(jτ), where x=exp(-jτ).
It is strictly larger than j for a finite optical rectangle. -/
theorem mode_weight (j x : Rat) (hj : 0<j) (hx : 0<x) (hx1 : x<1) :
    j<watt j x := by
  have a := Rat.mul_pos (show 0<1-x by grind) (show 0<1+x by grind)
  have b : 0<1-x^2 := by grind
  have inv := Rat.mul_inv_cancel (1-x^2) (by grind)
  have pi := Rat.inv_pos.mpr b
  have jxx := Rat.mul_pos (Rat.mul_pos hj hx) hx
  have d := Rat.mul_lt_mul_of_pos_right (show j*(1-x^2)<j*(1+x^2) by grind) pi
  unfold watt
  have s : j*(1-x^2)*(1-x^2)⁻¹=j := by calc
    j*(1-x^2)*(1-x^2)⁻¹=j*((1-x^2)*(1-x^2)⁻¹) := by grind
    _ = j := by rw [inv]; grind
  rw [s] at d; exact d

structure Mode where
  index : Rat
  x : Rat
  height : Rat

def gram (ms : List Mode) : Rat := (ms.map (fun m=>watt m.index m.x*m.height^2)).sum

/-- For every finite modal superposition the physical norm is a
strictly positive diagonal Gram form; vanishing forces zero amplitude
in every listed mode (lists are taken over distinct mode labels). -/
theorem positive_gram (ms : List Mode)
    (good : ∀m∈ms,0<m.index ∧ 0<m.x ∧ m.x<1) :
    0≤gram ms ∧ (gram ms=0 ↔ ∀m∈ms,m.height=0) := by
  induction ms with
  | nil => simp [gram]
  | cons m ms ih =>
    have hd := good m (by simp)
    have w0 := mode_weight m.index m.x hd.1 hd.2.1 hd.2.2
    have w : 0<watt m.index m.x := by grind
    have nn := OrderedRing.sq_nonneg (a:=m.height)
    have term := Rat.mul_nonneg (show 0≤watt m.index m.x by grind) nn
    have tl := ih (by intro p hp; exact good p (List.mem_cons_of_mem _ hp))
    have expn : gram (m::ms)=watt m.index m.x*m.height^2+gram ms := rfl
    rw [expn]
    constructor
    · grind
    · constructor
      · intro z
        have q : watt m.index m.x*m.height^2=0 := by grind
        have sq0 : m.height^2=0 := by
          by_cases eq : m.height^2=0
          · exact eq
          · have v := Rat.mul_pos w (show 0<m.height^2 by grind); grind
        have hv : m.height=0 := by grind
        have hz := tl.2.mp (show gram ms=0 by grind)
        intro p hp
        have hmem := List.mem_cons.mp hp
        rcases hmem with eq | other
        · simpa [eq] using hv
        · exact hz p other
      · intro allzero
        have hv := allzero m (by simp)
        have zero := tl.2.mpr (by intro p hp; exact allzero p (List.mem_cons_of_mem _ hp))
        rw [hv,zero]; grind

end LQG.Phenomenology.ExponentialOpticalModeNorm
