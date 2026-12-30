import Std

/-! # The original low-holonomy generator in a moving geometric window
Using the physical n^(-1/2) log-volume sampling weight, the true
midpoint of the source 4n stencil cancels the drift ∂X from spatial
logarithms. The leading Hamiltonian is −∂X², not −(∂X−1/2)².
The resulting signed-density form is positive in the far GR window;
its current obeys the correctly normalized local Friedmann inequality.
The fixed-state scattering, two-wall errors and physical limits are
proved analytically in tr-local-gr-friedmann.md. -/
namespace LQG.Phenomenology.TRLocalFriedmann
open Lean.Grind Std
variable {R:Type} [Field R]

/-- Twice the Taylor jet at X+log(1+r h), with h=1/n and r the
genuine integer shift; its second term contains −v' from the log. -/
def shifted (u v w h r:R) : R := 2*u+2*r*h*v+r^2*h^2*(w-v)
def mid (u v w h r:R) : R := (2+r*h)*shifted u v w h r

/-- All five original bands, scaled by four: for any γ²=g the constant,
first derivative and odd cubic terms disappear. The surviving second
derivative is exactly −1 after restoring the common normalization. -/
theorem true_free_generator (g u v w h:R) :
    2*(1-3*g)*mid u v w h 0 + 4*g*(mid u v w h 1+mid u v w h (-1))
      -(1+g)*(mid u v w h 2+mid u v w h (-2)) = -16*h^2*w := by
  unfold mid shifted; grind

/-- For M=exp(−X) one has [−∂²,M]f=M(2f′−f) with the exact
matching radial-volume prefactors. It is the genuine i[N,D] current.
Here mf₂ denotes (Mf)″ rather than M f″. -/
theorem source_current (M f f₁ f₂ mf₂:R) (leib:mf₂=M*(f₂-2*f₁+f)) :
    -mf₂+M*f₂=M*(2*f₁-f) := by grind

section Bound
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- Finite Born current on arbitrary complex detector bins. The first
pair encodes the gated wave and the second encodes the derivative of
the volume-weighted wave; neither phase nor flux is assumed positive. -/
structure Bin (R:Type) where
  a:R
  b:R
  c:R
  d:R

def lin (f:Bin R→R) : List (Bin R)→R
  | [] => 0
  | j::xs => f j + lin f xs

def normA (j:Bin R) := j.a^2+j.b^2
def normD (j:Bin R) := j.c^2+j.d^2
def current (j:Bin R) := j.a*j.d-j.b*j.c

private theorem positivity (xs:List (Bin R)) (t s:R) :
    0≤t^2*lin normA xs -2*t*s*lin current xs+s^2*lin normD xs := by
  induction xs with
  | nil => simp [lin] <;> grind
  | cons j xs ih =>
    simp only [lin,normA,normD,current]
    have h:=OrderedRing.sq_nonneg (a:=t*j.a-s*j.d)
    have k:=OrderedRing.sq_nonneg (a:=t*j.b+s*j.c)
    grind

private theorem zero_wave (xs:List (Bin R)) (zero:lin normA xs=0) : lin current xs=0 := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have ap:=OrderedRing.sq_nonneg (a:=j.a)
    have bp:=OrderedRing.sq_nonneg (a:=j.b)
    have pp:=positivity xs 1 0
    simp only [lin,normA] at zero
    have az : j.a^2=0 := by grind
    have bz : j.b^2=0 := by grind
    have h:=ih (by grind)
    simp only [lin,current]; grind

/-- Global current versus actual volume-weighted gradient. The version
without division remains valid for a zero detector response. -/
theorem original_current_bound (xs:List (Bin R)) :
    (lin current xs)^2 ≤ lin normA xs * lin normD xs := by
  let a:=lin normA xs; let d:=lin normD xs; let j:=lin current xs
  have ha:0≤a := by have := positivity xs 1 0; change 0≤lin normA xs; grind
  by_cases hz:a=0
  · change j^2≤a*d
    have z : j=0 := zero_wave xs hz
    grind
  · have h:=positivity xs j a
    change 0≤j^2*a-2*j*a*j+a^2*d at h
    have pos:0<a := by grind
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
    change a*j^2≤a*(a*d); grind
end Bound
end LQG.Phenomenology.TRLocalFriedmann
#print axioms LQG.Phenomenology.TRLocalFriedmann.true_free_generator
#print axioms LQG.Phenomenology.TRLocalFriedmann.source_current
#print axioms LQG.Phenomenology.TRLocalFriedmann.original_current_bound
