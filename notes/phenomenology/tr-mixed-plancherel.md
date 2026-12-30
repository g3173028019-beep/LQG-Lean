[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A direct, onto mixed spectral transform of the original volume tape

**New dependency removal at CP9, not another candidate clock observable.**
In the same original positive 4n ordering and real extension β, the
entire dk positive continuum **and** the discrete negative tower satisfy
an explicit Plancherel formula on the original tape. It is possible to
prove this without using Stone's formula or asserting that a list of
continuum modes is complete. Unlike a diagonal first-site normalization
test this fixes every off-diagonal row and excludes a missing physical
positive channel. It is an alternative proof of the calibrated transform,
not a new value of the model's density of states and not a general LQG
statement. Real formulas below polarize to the complex Hilbert space.

## 1. Test the actual separated eigenfunctions on a total family

Use the radial Hilbert space L²(ds/s), Ue_n from the [original matching
and domain derivation](tr-laguerre-liouville.md), k>0, ν=a+2j, j≥0,
a the representative of 1+2β/π in (0,2]. For p>0 set ℓ=asinh p and
g_p(s)=s exp(-ps). Then ⟨g_p,g_t⟩=(p+t)^(-2). The span of all these
genuine tapes is dense: the Laplace transform of a vector ψ orthogonal
to all of them is zero for p>0; on Re p>0 it is holomorphic by
Cauchy–Schwarz with ds/s, and Fourier uniqueness on one vertical line
implies ψ=0. The same conclusion holds for p in any nonempty open interval.

Write T=−sin(β)/cosh(πk/2)−i cos(β)/sinh(πk/2);
u=T/|T|. The explicit overlaps with the positive standing wave and
normalized negative mode, using the ordinary Bessel Laplace transform, are

    F_+(g_p)(k) = sqrt(2k/sinh πk) Re[u(k) exp(-ikℓ)] / coshℓ,
    F_-(g_p)(j) = sqrt(2ν) exp(-νℓ) / coshℓ.

They define linear maps on the span; equality of inner products below
also establishes that no representation of a test vector is privileged.
The input Bessel solution, endpoint phase and genuine densitized lattice
ordering are as fixed in [Assanioussi et al.](https://arxiv.org/abs/1906.05315)
and the explicit lane domain audit; neither that paper's printed Fourier
amplitude nor its δ-pairing is used as normalization input here.

## 2. Scalar image identity cancels every discrete mode with the right sign

Take S=ℓ+L>0, D=ℓ−L. Product to sum in F_+ gives a direct integral
∫₀∞ k cos(kD)/sinh(πk) dk = sech²(D/2)/4. This follows from the
elementary sine transform or residues, taking D→0 continuously.
The second integral is the actual reflected sine/cosine mixture:

    ∫₀∞ [k/sinh(πk)] Re[R(k) exp(-ikS)] dk
     =  1 / [4 sinh²(S/2)] − 2 Σ_{j≥0} ν_j exp(-ν_j S),
    R(k)=u(k)²=−cosh(πk/2−iβ)/cosh(πk/2+iβ).

Here is a direct derivation. Since R(-k)=conj R(k) on the real axis,
the left side is one half of the full-line integral of the meromorphic
product. Close **downward**; each residue has multiplier -πi. At k=-in,
n≥1, R=(-1)^(n+1), so the residue contribution is +n exp(-nS).
At k=-iν_j, the residue of R is 2i sin(2β)/π while k/sinh(πk)
evaluates to -ν_j/sin(2β); hence the contribution is -2ν_j exp(-ν_j S).
There is no pole of k/sinh(πk) at 0. For generic fixed β choose bottom
edges with heights 2m+d strictly away from both vertical pole lattices.
There |R| is uniformly bounded and |sinh(πk)| is bounded below by a
positive constant times cosh(π Re k). The bottom edge is bounded by
O((1+m)exp(-(2m+d)S)); the vertical edges vanish on first sending their
real parts to infinity. All residue sums converge absolutely for S>0.
Finally Σ n exp(-nS)=1/[4sinh²(S/2)].

At horizontal and vertical β, including a newborn order tending to zero,
take a limit of the **real-axis** integral, dominated by k/sinh(πk)
because |R|=1. The deep sums are uniformly convergent and any newborn
ν exp(-νS) tends to zero. This avoids combining coincident formal
residues or counting the order-zero resonance as a normalizable state.

The actual negative-tower inner product cancels precisely the second sum.
The surviving direct+image kernels satisfy

    coshℓ cosh L / (sinhℓ + sinh L)²
      = 1/[4 cosh²(D/2)] + 1/[4 sinh²(S/2)].

Thus F_+ ⊕ F_- preserves every pair ⟨g_p,g_t⟩, not just norms of an
individual volume label. Its unique extension V is isometric, hence
its range is closed.

## 3. Onto, not just an isometric embedding into a larger spectrum

For each discrete coordinate δ_j, adjointness on the dense Laplace
probes gives V*δ_j = sqrt(2ν_j) J_{ν_j}(s) as an actual L²(ds/s)
function. Its squared norm is exactly 1. The latter follows by taking
μ→ν in the ordinary Bessel Wronskian endpoint integral
∫J_ν J_μ ds/s = (2/π)sin[π(μ−ν)/2]/(μ²−ν²) for ν,μ>0; the near-zero
orders are positive and at infinity the derivative asymptotic is uniform
on a compact order interval. This is a two-solution ODE identity, not
a spectral resolution. Therefore the range projection VV* fixes every
δ_j (its expectation equals 1); there is no residual orthogonal discrete
component.

Now take (h,0) perpendicular to the range. Its pairing with every g_p
says that the Fourier transform of the following ordinary L¹ function
on the full real line is zero for ℓ>0. On k>0 take h(k) times
sqrt(2k/sinhπk)u(k)/2 (conjugate h if using the opposite convention);
on k<0 reflect the positive input h(|k|) times the conjugate u(|k|).
For every 0<r<π/2 this function is integrable with weight exp(r|k|)
by Cauchy–Schwarz, including at k=0. Its Fourier transform is therefore
holomorphic in |Im ℓ|<π/2. Vanishing on ℓ>0 implies vanishing on the
whole real line; Fourier uniqueness and |u(k)|=1 give h=0. The closed
range is all L²(dk)⊕ℓ²(j). Completeness of the positive modes was *not*
assumed. Applying the map to an original domain vector uses the earlier
common-core and endpoint identification; exponential probes have
rapid endpoint falloff and intertwine the differential action by parts.
Equivalently V* maps finite smooth dk packets and the discrete kets to
the separated radial solutions, which obey the endpoint condition. Compact
positive bands away from k=0 and finite discrete sequences are a core
for the spectral multiplier k² ⊕ (−ν_j²); their radial images are in
the given SA domain. Equality of the two SA operators follows. The
negative channel is used for gravity kinematics, not propagated as a
negative scalar frequency in a physical positive solution.

## 4. Return to all four-step lattice sites; verification boundary

For the actual generating tape Σ_{n≥1} √n z^(n-1)e_n, |z|<1 real,
the associated Laguerre generator gives the radial image
−2p g_{p_z}/(1−z)², p=1/γ, p_z=p(1+z)/(1−z).
Thus its mixed spectral reproducing kernel against another such tape is

    4p²/[(1−z)²(1−w)²(p_z+p_w)²] = (1−zw)^(-2).

Independent coefficient extraction returns δ_nm for every pair of
normalized original volume tapes. Pairing only the continuum would
omit the n,m-dependent negative tower term. The all-degree physical
radial Gram can also be obtained directly without importing Laguerre
orthogonality: X^(-h)e^X(d/dX)^r[e^-X X^(h+r)] obeys the elementary
Rodrigues step (h+1+X d/dX−X). Its monomial j-th moment in weight
X^(h+j)e^-X is (-1)^r j-falling-r (h+j)!. This gives 0 for m≠n
and m!(m+1)! for m=n for the unnormalized h=1 rows; normalizing
restores unity. The scalar moment ∫X^n e^-X=n! follows by elementary
integration by parts.

* **Stock Lean 4.37.1:** ThiemannOriginalLaguerrePairing
  a4b2ab85bdf6: actual Rodrigues polynomials, factorial moment pairing,
  all degrees, off-diagonal vanishing and exact diagonal. No spectral
  orthogonality or Gram table is supplied as a hypothesis.
  ThiemannMixedProbeClosure 48065088bb77: exact two image
  contraction, coherent transformation and every Taylor row from the
  geometric kernel recurrence.
* **Analytic, not full Lean:** the Bessel Laplace identity and endpoint
  norm, contour integral, continuous measure, holomorphic uniqueness and
  operator-domain attachment. The last domain identification uses the
  common-core work, not just shape agreement of spectra.
* Reference formulas: [DLMF Bessel endpoint asymptotics](https://dlmf.nist.gov/10.17)
  and [Bessel integrals](https://dlmf.nist.gov/10.22). This argument
  is a reproducible alternative derivation for the chosen model, not a
  claim of priority or a retraction of a paper.
