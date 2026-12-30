import Std

/-! Cleared scalar algebra of the genuine scheme-A transverse pencil.
The analytic upper-half-disc and common-core spectral averaging argument
is in the companion note. No finite matrix is identified with the
uncompressed physical operator. -/
namespace LQG.Phenomenology.GowdySchemeAOrdinarySpectralAverage

/-- If q is a certified positive pencil slope after multiplying by the
positive |z|², then a negative shift y≥-y0 with y0≤q/2 preserves half
of this bound. Integer clearing avoids any unproved operator divisions. -/
theorem shifted_slope (q y y₀ : Int) (hy : -y₀≤y) (hq : 2*y₀≤q) :
    q≤2*(q+y) := by omega

/-- Numerator of the imaginary part of
  (H+y-iε)/(u+iv)+(u+iv)D.
The uniform dissipative comparison uses a positive real part u,
positive imaginary part v, positive shift regularizer e, and the signed
difference h+y-D*(u²+v²). -/
theorem imaginary_numerator (u v h y d e : Int) :
    -(h+y)*v-e*u+d*(u*u+v*v)*v =
    -v*(h+y-d*(u*u+v*v))-e*u := by
  simp [Int.mul_sub, Int.mul_neg, Int.mul_comm,
    Int.mul_left_comm, Int.mul_add] <;> omega

/-- The strict imaginary-part budget preserves the negative slope after the
true nonreal regularizer is included. -/
theorem negative_imaginary_budget (q c u v e : Int)
    (h : c≤q) (hv : 0≤v) (he : 0≤e) (hu : 0≤u) :
    -v*q-e*u≤ -v*c := by
  have hmul := Int.mul_le_mul_of_nonneg_left h hv
  have hp := Int.mul_nonneg he hu
  simp [Int.neg_mul] <;> omega

end LQG.Phenomenology.GowdySchemeAOrdinarySpectralAverage
