import Std.Tactic

/-! Finite independent cos/sin oscillators for the marked Killing-orbit
lengths of polarized Gowdy. Compute the two separately Wick-normalized
lengths and the neutral pair's Gaussian exponent from actual oscillator
Gram vectors. The second identity is the exact circle cross-ratio
cancellation used to reconstruct the orbit area from continuum measures. -/
namespace LQG.Kinematics.GowdyOrbitMetric
open Lean.Grind
variable {R : Type} [CommRing R]

@[ext] structure Osc (R : Type) where
  c : R
  s : R

def plus (a b : Osc R) : Osc R := ⟨a.c+b.c,a.s+b.s⟩
def minus (a b : Osc R) : Osc R := ⟨a.c-b.c,a.s-b.s⟩
def dot (a b : Osc R) : R := a.c*b.c+a.s*b.s
def nrm (a : Osc R) : R := dot a a
def chord (a b : Osc R) : R := a.c*b.s-a.s*b.c
def shift (c s : R) (a : Osc R) : Osc R := ⟨c*a.c-s*a.s,s*a.c+c*a.s⟩

theorem angle_covariance (c s : R) (unit : c^2+s^2=1) (a b : Osc R) :
    dot (shift c s a) (shift c s b) = dot a b ∧
    chord (shift c s a) (shift c s b) = chord a b := by
  dsimp [dot,chord,shift]; constructor <;> grind

/-- One physical Fourier pair at four positions: a,b comprise the first
nearby pair of opposite metric exponents, e,f the second. w is the
actual equal-time variance per Fourier quadrature. -/
structure Mode (R : Type) where
  w : R
  a : Osc R
  b : Osc R
  e : Osc R
  f : Osc R

def raw (m : Mode R) : R :=
  m.w*(nrm (plus (minus m.a m.b) (minus m.e m.f))-
    (nrm m.a+nrm m.b+nrm m.e+nrm m.f)+2*(dot m.a m.b+dot m.e m.f))
def crossed (m : Mode R) : R :=
  m.w*(dot m.a m.e+dot m.b m.f-dot m.a m.f-dot m.b m.e)
def tot (f : Mode R → R) : List (Mode R) → R
  | [] => 0
  | m :: rest => f m + tot f rest

theorem opposite_pair_exponent (m : Mode R) :
    m.w*(nrm (minus m.a m.b)-nrm m.a-nrm m.b+2*dot m.a m.b)=0 := by
  dsimp [nrm,dot,minus]; grind
theorem four_raw (m : Mode R) : raw m = 2*crossed m := by
  dsimp [raw,crossed,nrm,dot,plus,minus]; grind
theorem cutoff_four (modes : List (Mode R)) :
    tot raw modes = 2*tot crossed modes := by
  induction modes with
  | nil => dsimp [tot]; grind
  | cons m rest ih =>
    simp only [tot,four_raw,ih]
    grind

/-- The exact signed Pluecker relation of the four half-angle circle
vectors. Before absolute values it makes separated neutral dipoles
cancel to order (size of first dipole)*(size of second dipole). -/
theorem separated_dipoles (a b e f : Osc R) :
    chord a f * chord b e - chord a e * chord b f =
    -(chord a b * chord e f) := by dsimp [chord]; grind

theorem chord_type (a b : Osc R) (ha : nrm a=1) (hb : nrm b=1) :
    (chord a b)^2 + (dot a b)^2 = 1 := by
  have h : (chord a b)^2+(dot a b)^2 = nrm a * nrm b := by
    dsimp [chord,dot,nrm]; grind
  rw [h,ha,hb]; grind

#print axioms angle_covariance
#print axioms opposite_pair_exponent
#print axioms cutoff_four
#print axioms separated_dipoles
#print axioms chord_type
end LQG.Kinematics.GowdyOrbitMetric
