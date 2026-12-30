[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact positive-energy spectral density and sector-dependent zero-frequency vacuum-site weight of the actual radiation-clock LQC operator

This strengthens radiation-lqc-flux-spectrum.md, which gave an analytic essential self-adjointness and purely absolutely continuous proof for the original Pawłowski–Pierini–Wilson-Ewing radiation-dominated LQC operator [arXiv:1404.4036](https://arxiv.org/html/1404.4036), Phys.Rev.D90.123538, Eqs.34–36. We retain its exact positive semilattice and actual first-site diagonal ordering, derive a limiting-absorption Jost formula for the true spectral density, and find a precise qualitative distinction between superselection sectors at clock momentum zero. Although all sectors have the same simple ac spectrum and same oscillatory WDW large-volume normalization power, the spectral weight of the *actual minimum-volume basis state* has two different threshold laws. This is a genuine spectral observable in the physical radiation clock, not a finite-volume eigenvalue numerical trend or the WDW auxiliary extension.

## 1. Actual weighted operator and scalar resolvent

Recall ν_n=ε+4n with ε∈(0,4], d_n=ν_n^(1/3), w_n=d_n^-2, c_n=(ν_n+2)^(2/3), r_n=c_n^-1 and the actual left diagonal penalty
    c_-1=(max(ε−2,0))^(2/3) = c_b .
Working with the published operator divided by its fixed positive κ₀, the unitary change u_n=d_nψ_n gives the true weighted space ℓ²(w); its spectral parameter is E=ω²/κ₀. The exact recurrence p_n=c_n(u_(n+1)−u_n) is
    p_n=p_(n−1)−E w_n u_n,  u_(n+1)=u_n+r_n p_n,
with boundary p_-1=c_b u₀. The endpoint has already been proved limit point, spectrum nonnegative and no zero eigen. We now explicitly compute the scalar spectral measure μ for the normalized original ℓ² site δ₀ under the scaled self-adjoint operator. Under the unitary change the source vector is d₀ δ₀, with w₀ d₀²=1. This normalization is important when converting the Weyl expression back to the physical gravitational Hilbert space at a particular Maxwell clock slice.

## 2. Exact upper-half-plane outgoing solution by summable mesh defects

Use ζ with Im ζ≥0, E=ζ² (choose ζ positive on positive real E), and formulate the actual complex recurrence in the scaled flux vector
    Y_n=(u_n,p_(n−1)/ζ)^T
for ζ≠0. Its transfer is
    T_n(ζ)=[[1−ζ² r_n w_n, ζ r_n], [−ζ w_n,1]].
Compare to D_n^0=exp(w_n ζ A), A=[[0,1],[-1,0]]. Their exact difference obeys
    ||T_n(ζ)−D_n^0|| ≤ C [|ζ||r_n−w_n| + |ζ|² w_n²]
on any compact ζ set, using r_n≤Cw_n and bounded w_n. This is summable over n by the actual ν fractional powers. More strongly its total sum is O(|ζ|) at ζ→0, a key point that avoids singular unscaled oscillator bases near zero.

Diagonalize A with the constant, ζ-independent matrix P=[[1,1],[i,−i]], which gives eigenvalues ±i. In these coordinates the exact step is
    X_(n+1)=(diag(e^(iζ w_n),e^(−iζ w_n))+R_n(ζ))X_n,
    Σ ||R_n(ζ)||<∞, total O(|ζ|) near zero.
Take S_n=Σ_(j<n)w_j, S₀=0, and seek outgoing solution X_n=e^(iζ S_n) Z_n. Then
    Z_(n+1)=diag(1,e^(−2iζ w_n))Z_n+G_n(ζ)Z_n,
where G_n=e^(−iζ w_n)R_n is again summable on compact sets and its total is O(|ζ|) near zero. The crucial stable outgoing boundary condition Z_n→(1,0)^T is realized by the exact backward Volterra equations:
    (Z_n)_1 =1−Σ_(j≥n)(G_j Z_j)_1,
    (Z_n)_2 =−Σ_(j≥n) exp(2iζ Σ_(l=n)^j w_l)(G_j Z_j)_2 .
For Im ζ≥0 all kernels in these equations have modulus ≤1. Hence on a sufficiently late common tail the bounded-sequence map is a contraction by summability; it has a solution with Z_n→(1,0), and the exact inverse recurrence propagates it to every finite n because det T_n=1. The equations are analytic in ζ in the open upper half-plane and continuous down to a compact real positive interval, by the convergent uniform series and bounded kernel, not an uncontrolled analytic continuation of oscillatory asymptotics. For ζ→0 the full half-line is a contraction since Σ||G||=O(|ζ|), giving Z_n=(1,0)+O(|ζ|) uniformly, without needing a tail index tending to infinity.

Transforming back gives the genuine outgoing Jost solution u_n^+(ζ), p_(n−1)^+(ζ) of the exact original recurrence with
    u_n^+ = e^(iζ S_n)(1+o(1)),
    p_(n−1)^+ = e^(iζ S_n)(iζ+o(1))
as n→∞ for fixed nonzero ζ, and specifically at the first site
    u₀^+(ζ)=1+O(|ζ|), p_-1^+(ζ)=iζ+O(|ζ|²)
as ζ→0 in the closed upper half-plane. The latter follows from S₀=0 and the ζ-independent diagonalizing basis. For Im ζ>0 the full weighted norm of this outgoing solution is finite: Σ w_n e^(−2 Imζ S_n)<∞ by elementary mesh integration, since w_n are the exact increments of S_n and bounded. Thus it is the actual Weyl solution at infinity of the proved limit-point operator. At positive real ζ, the conjugate is its independent incoming partner. Their exact flux Wronskian is constant because det transfer=1, and using the limiting Jost normalization gives
    ū_n^+ p_(n−1)^+ −u_n^+ p̄_(n−1)^+ =2iζ.
In particular the two true boundary values cannot satisfy a common real separated boundary condition at the first site.

## 3. Actual Weyl–Titchmarsh density formula

For ζ² in the upper energy half-plane select the decaying outgoing solution above. Set the actual left boundary residual
    B(ζ)=c_b u₀^+(ζ)−p_-1^+(ζ).
The resolvent vector from the minimum-volume site must be a multiple of u^+ on the whole positive semilattice; applying the n=0 inhomogeneous equation yields that multiplier explicitly. Indeed original scaled H−E in the weighted recurrence acts as (c_b u₀−p₀−Ew₀u₀)/w₀ at n=0; the continuation p_-1=p₀+Ew₀u₀ therefore makes its numerator c_b u₀−p_-1. The transformed δ₀ source is d₀ at that site. Hence the multiplier is w₀ d₀/B. Taking the original ℓ² δ₀ matrix element divides by d₀, and the exact m-function is
    m(E)=<δ₀,(H−E)^-1 δ₀>= w₀ u₀^+(ζ)/B(ζ).
B cannot vanish in the upper energy half-plane because that would be a nonreal eigenvalue of the self-adjoint operator; it also cannot vanish for any real ζ>0 by the conserved nonzero flux (a real c_b times u would give zero flux). By the limiting-absorption continuity proved above, on real positive E the boundary value has
    Im m(E+i0)=w₀ √E/|B(√E)|² .
One direct check is
    Im(u/B)=[u ar B−ar u B]/(2i |B|²)
            =( ar u p−uar p)/(2i |B|²)=ζ/|B|².
This is an exact global spectral density formula in terms of the actual right normalized Jost solution of the original recurrence.

Using the ordinary spectral theorem/Stieltjes inversion, continuity of the boundary value on every compact positive energy interval and bounded convergence of its imaginary part show that the canonical spectral measure there has exactly
    dμ/dE = w₀ √E/(π |B(√E)|²) ∈(0,∞).
The positive compact interval bound is justified by nonzero continuous B and the uniform Volterra construction including the approach from Im E>0. Thus the density is continuous and strictly positive at every positive energy, not only Lebesgue almost everywhere; this also independently proves the absence of singular spectral parts on the positive axis. Nonnegativity and the absence of a zero-energy eigenvector from the prior actual recurrence prove the previously obtained pure ac spectrum. This is a more explicit normalization than transferring WDW delta-functions by assumption.

## 4. Exact threshold laws distinguish two classes of actual superselection offsets

The small-ζ expansions established by the *scaled* true mesh contraction suffice for the threshold. If 0<ε≤2 then c_b=0 and B(ζ)=−iζ+O(ζ²). For positive real energy E→0,
    dμ/dE ∼ w₀/(π √E).
If 2<ε≤4 then c_b>0 and B(ζ)=c_b+O(ζ), so
    dμ/dE ∼ w₀ √E/(π c_b²).
Both are integrable at zero, compatible with the absence of a zero atom, but one diverges and the other vanishes. This precise change occurs because the true source retained a first-site positive diagonal term on the latter offsets, even after decoupling the negative-volume hopping. It is not a chosen self-adjoint extension at infinity (the operator is uniquely self-adjoint in every sector). The Neumann-like versus Dirichlet-penalty threshold is a property of the actual quantum ordering.

In the source's Maxwell clock wave label k, ω²=(16/9)κ₀ k², so ζ=4k/3 and dE/dk=32k/9. The actual minimum-site probability spectral weights are therefore
    dμ/dk → 8 w₀/(3π)              for 0<ε≤2,
    dμ/dk ∼ [128 w₀/(27π c_b²)] k²  for 2<ε≤4.
The first is a nonzero low-clock-frequency density, the second quadratic suppression of that same normalized site in the specified physical radiation-clock spectral representation. In particular a small window 0<k<h has probability proportional to h vs h³. This is a genuine threshold difference between superselection sectors (in this particular local basis observable), despite their common ac spectrum and large-volume WDW behavior. It does not imply a strong discrepancy for large-momentum semiclassical observables or a contradiction of the source's numerically observed semiclassical sector consistency. An individual site vector is very localized in volume rather than a semiclassical cosmological state. No full cosmic-recall phase derivative estimate is claimed.

RadiationLQCWeylDensity.lean checks the exact generic flux transfer scaling and m-function imaginary numerator reduction (real/imaginary field algebra) and the radiation clock conversion coefficient. The exact infinite Volterra construction, Weyl/Stieltjes proof and threshold limits are analytical. No full build, truncated-spectrum fit or numerical extension search.
