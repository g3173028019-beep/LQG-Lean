[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original Schwarzschild interior reciprocal-mass holonomy scheme: two-term analytic shell counting

Primary source: Zhang et al., arXiv:2006.08313v4 (https://arxiv.org/pdf/2006.08313), Eqs.(8)–(12),(17)–(20) and their Fig.1 second scheme δ_b=√Δ/(2|m|). The previous packet proved exact linear shell count for the source's constant δ_b case; here solve the genuinely different asymptotic for its other explicit reciprocal-mass choice. We retain the actual ordering b_b=ε_b=0 and both n∈Z orientation sectors, exactly as the source numerical fibre. The result concerns the quantum mass observable's shell spectrum and regular local rigging, not physical Hawking transitions.

## 1. Actual full fibre, exact Fourier symbol and completion

As in the preceding source packets take κ=γℓ_p²>0 and l=L0γ>0. Set δ(m)=d/m for m>0, d>0 fixed (source d=√Δ/2). The exact operator is

    h_m=B²+2ml B+γ²κ²(d/m)² n²,

on the full lattice n∈Z, whose two orientation branches are invariant in the source's chosen ordering. The original B=β_δ/δ acts on basis n as κ/(2i)[(n+1)|n+1>−n|n−1>]. Fourier transform the complete counting lattice to periodic L²(S¹,dθ/(2π)), basis e^(inθ), D=−i∂θ. This is an ordinary Fourier transform of an actual discrete superselection lattice, not a replacement of the polymer configuration representation by an assumed regular one. Then B/κ is the exact first-order symmetric operator

    L_s=(D e^(iθ)−e^(−iθ)D)/(2i)
       =s D+s/2−i s'/2,
    s=sinθ, s'=cosθ.

Using the opposite cross-term sign of the source displayed Eq.(11) instead simply reverses μ below; the final spectral count is identical by conjugation. Put μ=ml/κ>0 and a=γ d/m>0, and let A(θ)=s²+a². The original form is

    h_m/κ² = L_s² + 2μ L_s + a² D².

Expanding the quadratic form on periodic smooth functions gives exactly

    ∫ [A |D f|²+(s²+2μ s) Re(overline{D f} f)
                    +(s²−1/4+μ s)|f|²] dθ,

with the uniform measure normalization understood. In detail, writing L_s f=s Df+(s/2−i s'/2)f, the mixed real term from the imaginary part of the coefficient integrates to −(s s')'|f|²/2; the constant term is (s²+s'^2)|f|²/4, so for sinθ the combined potential is s²−1/4. The free linear 2μL_s contributes derivative cross and μs exactly.

Complete the magnetic square with W(θ)=(s²/2+μ s)/A. The form becomes

    ∫ A |(D+W)f|² + V(θ)|f|²,
    V=−μ² s²/A + μs a²/A + s²−1/4−s⁴/(4A).

This identity is exact. Under the unitary gauge f=e^(−i∫W)g the magnetic derivative disappears and only a possibly twisted periodic boundary condition remains. The linear correction in V has uniform bound

    |μ s a²/A|≤ μ a/2 = lγd/(2κ),

because |s|a/(s²+a²)≤1/2. The other two bounded-potential terms are uniformly bounded independent of m. Unlike naive freezing of the high-volume five-diagonal stencil where its coefficients grow like n², this completion exposes the uniformly controlled well even as a→0.

## 2. Liouville transform and optical length

Use the actual positive variable coefficient A(θ)>0 for each fixed m and its optical coordinate

    t=∫_0^θ A(ϑ)^(-1/2) dϑ,
    L_m=∫_0^(2π) A(θ)^(-1/2) dθ.

The unitary shape transform g(θ)=A(θ)^(-1/4)u(t) preserves the up-to-constant L² measure. The kinetic term transforms to

    ∫ |u_t−(A'/(4sqrt A))u|² dt.

Here the real coefficient A'/(4sqrt A) has absolute value ≤1/2 uniformly, and its derivative with respect to t equals A''/4−(A')²/(8A), also uniformly bounded, since A'=2s s', A'' is bounded, and (A')²/A≤4. Integrating the cross term gives a potential of bounded magnitude; boundary contributions cancel for the inherited twisted periodic phase because |u| at the two circle endpoints agrees and the coefficient is periodic. Therefore the exact original normalized Hamiltonian is unitarily equivalent to a self-adjoint twisted-periodic Sturm–Liouville operator on the optical circle,

    −∂t² −μ² F_m(t)^2 + R_m(t),
    F_m(t)=|sin θ(t)|/sqrt A(θ(t)),
    ||R_m||_∞≤C,

with C independent of growing m. This also independently exhibits compact resolvent at each finite m. The original c00 Fourier domain gives smooth periodic trigonometric polynomials, a graph core for this elliptic operator for each strictly positive a; the transformation agrees with the original source self-adjoint lattice fibre. No choice of an extension at the large-n endpoint of a degenerate limiting operator is used.

Since sinθ is comparable to distance from a zero on each half-interval and its linear asymptote fixes the log coefficient,

    L_m=4 log(1/a)+O(1)=4 log m+O(1).

For example use symmetry to reduce to four quadrant integrals and compare the small-angle denominator with sqrt(θ²+a²); replacing sinθ by θ changes the integral by a uniformly integrable bounded remainder. Importantly F_m has uniform optical Lipschitz constant ≤1: where s has fixed sign,

    |dF_m/dt|=|cosθ| a²/A≤1,

and the absolute-value corners at its zeros retain Lipschitz continuity.

## 3. Exact two-term negative eigenvalue count by finite bracketing

Let N_−(h_m) count strictly negative eigenvalues of the full original orientation-combined fibre, with multiplicity. Since the scalar factor κ²>0 does not change signs, count the transformed operator.

Partition the optical circle into intervals of length at most η=μ^-1/2 (equal lengths except possibly one remaining interval). The number of intervals is O(L_m/η+1). Standard Dirichlet/Neumann form bracketing (cut at the interfaces, imposing zero values for the lower count and independent interval H¹ form domains for the upper count) applies also to any inherited global twisted-periodic condition: the cut Dirichlet domain is contained in the original domain and the direct Neumann form domain enlarges it. Comparing each interval's potential using the infimum/supremum of F_m and the uniform R bound gives constant-well operators. For a constant depth μ²F²+O(1), the strictly negative count on an interval of length b with Dirichlet or Neumann boundaries differs from b μ F/π by at most O(b+1), uniformly even if F is near zero, using |sqrt(max(0,u²+c))−u|≤sqrt|c| for u≥0. The oscillation of F_m on an interval is ≤η, so replacing extrema by its integral value contributes error bounded by O(μ η b). Summing the bounds yields

    N_−(h_m)
       = (μ/π)∫_0^(L_m) F_m(t) dt
            + O(μ η L_m + L_m/η + L_m +1)
       = (μ/π)∫ F_m dt + O(sqrt μ log m).

This is an elementary analytic bracketing result for the original infinite orientation-combined operator, not a finite oscillator/lattice simulation.

The phase-space integral is explicit:

    ∫ F_m(t) dt
       =∫_0^(2π) |sinθ|/(sin²θ+a²) dθ
       = 4/sqrt(1+a²) · atanh(1/sqrt(1+a²)).

In particular

    N_−(h_m)
      = [4 lm/(πκ sqrt(1+a²))] atanh[1/sqrt(1+a²)]
           +O(sqrt m log m),     a=γd/m.

Using atanh[1/sqrt(1+a²)]=log[(sqrt(1+a²)+1)/a]=log(2/a)+O(a²) and the prefactor expansion, this proves the two-term asymptotic

    N_−(h_m) = C m [log m + log(2/(γ d))] + o(m),
    C=4l/(πκ),

with the physical unit convention of the source fixed. Equivalently avoid separate dimensionful logs by writing C m log[2m/(γd)]+o(m). The count is orientation-combined (both n halves) because the Fourier circle uses the whole original n∈Z lattice; no assumption of exact equality of the two orientation spectra enters.

## 4. Exact mass-shell count, transversal crossings and physical spectrum

The reciprocal-mass scheme has the previously proved small-positive-m gap, by δ_b≥δ_* near zero, despite its divergence at m=0. On each compact positive mass interval its fibres share the original common closed form domain and their coefficients vary analytically, so the eigenvalues have the standard local analytic branches. At an actual zero shell m_*>0 let f be a normalized vector in the zero eigenspace. The exact form identity gives

    2m*l <f,Bf>=−||Bf||²−γ²κ²(d/m*)²||n f||².

The derivative of h_m on that zero kernel is

    <f,h'_m f>=2l<f,Bf>−2γ²κ² d²/m_*³ ||n f||²
       =−[||Bf||²+3γ²κ²(d/m*)²||n f||²]/m_* <0.

Strict negativity follows because both simultaneous zeros would imply f supported at n=0 and annihilated by the genuine B link there, impossible. This holds as a definite quadratic form on any finite-dimensional shell kernel; analytic branch slopes are therefore all negative. Every zero crossing is transversal and increases the negative index. The same regular group-averaging derivative weights as in the constant-length packet apply, giving a positive weighted counting physical shell norm, unitary-equivalent to the source counting presentation after spectral coefficient rescaling.

Starting from the established near-zero gap, the cumulative count of positive mass roots strictly below m, with eigenvalue multiplicity, is exactly N_−(h_m). Compact positive mass intervals contain only finitely many negative modes uniformly (the minimum δ on such an interval is positive), so this crossing count is well defined. Therefore the source's **second explicit scheme** obeys the exact two-term shell counting law above, unlike the fixed-δ linear density. The ordered mass shells satisfy

    m_j ∼ j/[C log j]

at large j in the fixed physical units. Multiplicities are included; a coincidence of orientation shells needs separate analysis if listing distinct mass values only. Individual adjacent spacing convergence is not implied. Neither these shell counts nor the regular rigging specify transition amplitudes under a coupling to Hawking radiation.

## Lean boundary

KSInteriorInverseMassCounting.lean gives finite exact magnetic-square polynomial identity and endpoint derivative algebra. The actual Fourier differential conversion, Liouville optical estimates, finite bracketing argument, asymptotic counting and spectral flow/group-averaging statement are analytic results; no full operator-theoretic Lean verification asserted.
