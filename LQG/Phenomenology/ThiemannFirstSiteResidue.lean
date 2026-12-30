import Std

/-! # From the actual ν=4 contour to extension-dependent dark frequencies

The two b-Haar integrations by parts give C=k(J/H−Y), S=kX;
the single π-high rectangle gives HX=M cos(kℓ), HY−J=M sin(kℓ).
This leaf takes precisely these real/imaginary contour data as inputs;
it does not assume a spectral probability normalization or prove the residue
theorem. Its corollaries expose a necessary obstruction to interpreting the
literal pair of Appendix-D Fourier coordinates as two normalized measurements.
-/
namespace LQG.Phenomenology.TRFirstSite
open Std Lean.Grind

section
variable {R:Type} [Field R]

/-- Denominators of the two translated sech images of the angular primitive. -/
theorem conjugate_denominators {g d C S:R} (h:d*d=1+g*g) (j:C*C-S*S=1):
    (d*C-S)*(d*C+S)=1+(g*C)*(g*C):=by grind

/-- Algebraic part of γ cosh(x)/(1+γ² cosh² x)
 = (sech(x−ℓ)+sech(x+ℓ))/(2 √(1+γ²)), ℓ=arsinh(1/γ).
 The two translated seches are γ/(dC∓S). -/
theorem translated_kernel {g d C S:R} (h:d*d=1+g*g) (j:C*C-S*S=1)
    (n:1+(g*C)*(g*C)≠0) (a:d*C-S≠0) (b:d*C+S≠0)
    (z:2*d≠0):
    g*C/(1+(g*C)*(g*C))=(g/(d*C-S)+g/(d*C+S))/(2*d):=by
  have ab:=conjugate_denominators h j
  have ia:=Field.mul_inv_cancel a
  have ib:=Field.mul_inv_cancel b
  have it:=Field.mul_inv_cancel z
  have iab:=Field.mul_inv_cancel n
  have uv:(d*C-S)⁻¹+(d*C+S)⁻¹=(2*d*C)*(1+(g*C)*(g*C))⁻¹:=by
    calc _=((d*C-S)+(d*C+S))*((d*C-S)⁻¹*(d*C+S)⁻¹):=by grind
         _=(2*d*C)*((d*C-S)⁻¹*(d*C+S)⁻¹):=by grind
         _=_:=by
             have ee:((d*C-S)⁻¹*(d*C+S)⁻¹)*(1+(g*C)*(g*C))=1:=by
               rw [←ab];grind
             have ff:(d*C-S)⁻¹*(d*C+S)⁻¹=(1+(g*C)*(g*C))⁻¹:=by grind
             rw [ff]
  simp only [Field.div_eq_mul_inv]; grind

/-- Actual inputs separate integration by parts from the two residue components. -/
structure MatchedContour (k H M sn cs : R) where
  cosMoment:R
  sinMoment:R
  wallIntegral:R
  realPart:H*cosMoment=M*cs
  imagPart:H*sinMoment-wallIntegral=M*sn

def cosineHaar {k H M sn cs:R}(v:MatchedContour k H M sn cs):R:=
  k*(v.wallIntegral/H-v.sinMoment)
def sineHaar {k H M sn cs:R}(v:MatchedContour k H M sn cs):R:=
  k*v.cosMoment

theorem haar_from_residue {k H M sn cs:R} (n:H≠0) (v:MatchedContour k H M sn cs):
    H*cosineHaar v= -(k*M*sn) ∧ H*sineHaar v=k*M*cs:=by
  have A:=v.realPart
  have B:=v.imagPart
  have C:=Field.div_mul_cancel (x:=v.wallIntegral) n
  unfold cosineHaar sineHaar; constructor <;> grind

/-- This is the original measured positive-volume character p C - q S,
 p=cos(β)/D, q=sin(β)t/D. No assumed dark-node equation. -/
def amplitude {k H M sn cs:R}(v:MatchedContour k H M sn cs)(c s t D:R):R:=
  (c/D)*cosineHaar v - (s*t/D)*sineHaar v

theorem measured_numerator {k H M sn cs:R} (n:H≠0) (v:MatchedContour k H M sn cs)
    (c s t:R) {D:R} (d:D≠0):
    (H*D)*amplitude v c s t D = -(k*M)*(c*sn+s*t*cs):=by
  obtain ⟨h,j⟩:=haar_from_residue n v
  have u:=Field.div_mul_cancel (x:=c) d
  have w:=Field.div_mul_cancel (x:=s*t) d
  unfold amplitude;grind

/-- Horizontal and vertical *separate* extension rows. Pointwise sum of their
 squared (uncalibrated) Haar outputs has no remaining phase oscillation. -/
theorem paired_power {k H M sn cs:R} (n:H≠0) (v:MatchedContour k H M sn cs)
    (unit:sn*sn+cs*cs=1):
    (H*H)*(cosineHaar v*cosineHaar v + sineHaar v*sineHaar v)=(k*M)*(k*M):=by
  obtain ⟨hc,hs⟩:=haar_from_residue n v
  calc _=(H*cosineHaar v)*(H*cosineHaar v)+(H*sineHaar v)*(H*sineHaar v):=by grind
       _=_:=by rw [hc,hs];grind

/-- Coefficients of k³ in sin(ℓk) and tanh(wk) cos(ℓk), multiplied by six.
 Working without divisions keeps the coefficient comparison transparent. -/
def sixCubic (c s ell w:R):R:=
  -(c*ell*ell*ell) + s*(-2*w*w*w - 3*w*ell*ell)

theorem tuned_next_term {c s ell w:R} (tuning:c*ell+s*w=0):
    sixCubic c s ell w = 2*c*ell*(ell*ell+w*w):=by
  unfold sixCubic;grind
end

section
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- At the critical extension cancellation cannot increase the order further. -/
theorem tuned_is_nondegenerate {c s ell w:R}(e:0<ell)(m:0<w)(h:c≠0)
    (t:c*ell+s*w=0): sixCubic c s ell w ≠ 0 :=by
  rw [tuned_next_term t]
  have e2:=OrderedRing.mul_pos e e
  have m2:=OrderedRing.mul_pos m m
  have j:ell*ell+w*w≠0:=by grind
  have ee:ell≠0:=Preorder.ne_of_gt e
  have two:(2:R)≠0:=by grind
  intro bad;grind

/-- At γ=1 the genuine first-site paired integral under the literal printed
 normalization is 64/π². The two putative isometric coordinate norms would
 each be ≤1. Already the elementary bound π<4 contradicts this. -/
theorem incompatible_coordinate_bounds {pi a b:R}(p:0<pi)(q:pi<4)
    (audit:(pi*pi)*(a+b)=64): ¬(a≤1 ∧ b≤1):=by
  intro ⟨h,j⟩
  have t:=OrderedRing.mul_pos p p
  have diff:0<4-pi:=by grind
  have sum:0<4+pi:=by grind
  have pos:=OrderedRing.mul_pos diff sum
  have l:a+b≤2:=by grind
  have n:=OrderedRing.mul_le_mul_of_nonneg_left l (le_of_lt t)
  grind
end
end LQG.Phenomenology.TRFirstSite
#print axioms LQG.Phenomenology.TRFirstSite.translated_kernel
#print axioms LQG.Phenomenology.TRFirstSite.measured_numerator
#print axioms LQG.Phenomenology.TRFirstSite.paired_power
#print axioms LQG.Phenomenology.TRFirstSite.tuned_is_nondegenerate
#print axioms LQG.Phenomenology.TRFirstSite.incompatible_coordinate_bounds
