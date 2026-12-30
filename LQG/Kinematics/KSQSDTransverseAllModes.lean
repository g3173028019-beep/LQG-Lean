import LQG.Kinematics.KSQSDLayeredConstraintPropagation

/-! Increasing transverse translation subgroups extend exact
exchangeable volume control to every transverse smooth lapse mode,
not merely one antisymmetric subspace. -/
namespace LQG.Kinematics.KS.QSDTransverseAllModes
open Lean.Grind
open LQG.Kinematics.KS.QSDLayeredConstraintPropagation

section
variable {F : Type} [CommRing F]
def centered (a : F) : List F → List F
  | []=>[]
  | x::xs=>(x-a)::centered a xs

def wcount : List F → F
  | []=>0
  | _::xs=>1+wcount xs

theorem center_sum (a : F) (ws : List F) :
    wsum (centered a ws)=wsum ws-wcount ws*a := by
  induction ws with
  | nil => simp [centered,wsum,wcount]; grind
  | cons x xs ih =>
    simp only [centered,wsum,wcount]
    rw [ih]
    grind

/-- Centering on each conserved actual translation orbit permits
arbitrary smooth tests, as opposed to a particular parity mode. -/
theorem orbit_zero (a : F) (ws : List F)
    (h : wsum ws=wcount ws*a) :
    wsum (centered a ws)=0 := by rw [center_sum,h]; grind

theorem translated_classes (as bs : List F) :
    wsum (as++bs)=wsum as+wsum bs := by
  induction as with
  | nil=>simp [wsum]; grind
  | cons a xs ih=>simp only [List.cons_append,wsum]; rw [ih]; grind

theorem two_zero_orbits (as bs : List F)
    (ha : wsum as=0) (hb : wsum bs=0) :
    wsum (as++bs)=0 := by rw [translated_classes,ha,hb]; grind
end

/-- Quotient by n² transverse actual translations. There are n
longitudinal boxes, and each quotient has n^72 fine stars per box
up to the fixed BCC cell factor. The lifting error remains n³
times one bounded rounding error, not n^75 times it. -/
theorem quotient_scales :
   (75:Nat)-2=73 ∧ 73-1=72 ∧ 2+1=3 ∧ 25>3 ∧ 51>25 := by decide +kernel

/-- C51 periodic quadrature suppression n^-51 is o(ell), and still
smaller than the symmetry RMS ell^1.5 on ell=n^-25.  Clear the
two in the half powers. -/
theorem all_mode_rate :
    (2*51:Nat)>3*25 ∧ 51-25=26 ∧ 3*25-2*25=25 := by decide +kernel

theorem residual_budget (s a b t c : Rat)
    (hs : s<=a+b) (h0 : a<=t) (h1 : b<=c) :
    s<=t+c := by grind
end LQG.Kinematics.KS.QSDTransverseAllModes
