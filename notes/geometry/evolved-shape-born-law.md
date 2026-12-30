[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Full Born law of the evolving shape, not only a damping of its mean

Continue casimir-clock-and-cancellation.md with H=J_A²/(2k),
Y_k(t)=K(t)·W/k². For a physical dihedral cosine between two single
faces divide in addition by
sqrt[(km_i/2)(km_i/2+1)(km_j/2)(km_j/2+1)]/k²; this normalization
tends to |f_u||f_w|. Raw dot-product readouts and normalized angle
cosines have the corresponding rescaled limits.

## Singular cut F_A=0

For fixed τ the full spectral law of Y_k(√k τ) converges to the law

                 f_w · R_X(τ) f_u,

where X~N(0,S) and R_X(τ)=exp(τ [X]_×) is the same random rotation
for **all faces in the cut**, not one independent rotation per face.
More generally, for any fixed real invariant polynomial in normalized
inside/outside fluxes the limit of every equal-time Born moment uses
the original outside faces and simultaneously rotated inside faces.
At this macroscopic scale ordered products of different bounded
observables yield the same limiting classical joint polynomial.
There is no claim of joint sharp measurements at finite spin.

Proof: let T be an ordered tensor of ℓ normalized inside fluxes, including
repetitions of the same physical face. The component matrices S_a on
(ℝ³)^{⊗ℓ} are infinitesimal Cartesian rotations, summed over its ℓ
indices. On genuine magnetic amplitudes [J_a,T]=−i S_a T by the
operator Leibniz rule. Commuting the Casimir twice without reordering
its input by hand gives exactly

   i[J²/2,T]=Σ_a S_a J_a T + (i/2) Σ_a S_a² T.

The magnetic theorem for arbitrary tensors is FluxTensorExchange.magnetic
(86db81ca), not just a formula checked at ℓ=1 or for commuting factors.
The first generator on t=√k τ is L_k=Σ_a S_a J_a/√k, skew-adjoint.
The second generator contributes an anti-Hermitian tensor-Casimir bounded
in operator norm by C_ℓ/√k. Duhamel therefore bounds its unitary error
by C_ℓ |τ|/√k independently of magnetic dimension. The outside fluxes
commute with J and with H. Repeated inside or outside indices need
not commute; preserve their ordering and use the adjoint-reversed
outside words for bra vectors. Every scalar contraction is a finite
linear combination of invariant bilinear matrix elements of this
tensor propagator (e.g. for Y^ℓ use U_{a_1…a_ℓ}=W_(a_ℓ)…W_(a_1)ψ/k^ℓ
and V_{a_1…a_ℓ}=K_(a_1)…K_(a_ℓ)ψ/k^ℓ). For general contractions
both U,V are covariant rank-ℓ tensors made using invariant δ/ε,
possibly with scalar factors; this ensures U±V,U±iV give invariant
positive spectral measures. The moment-determinacy/polarization
argument of the preceding note now goes through for i L_k with
limit Σ_a i S_a X_a. At fixed ℓ its norm is O_ℓ(|X|), whose Gaussian
exponential moments still determine all positive measures.
At the classical level exp(τ Σ S_a X_a)=R_X(τ)^{⊗ℓ}, since different
Cartesian indices commute. This proves all moments, not merely
the rank-one average. Geometric fluxes divided by k are norm-bounded
at fixed labels, giving convergence in law of a single actual Born
readout. Bounded continuous functions of that readout pass by
polynomial approximation.

**Eight distinct face normals, closed-form observable.** Take two
regular tetrahedral sets of normals, choose a single selected outside
normal antipodal to the selected inside normal, and choose the
remaining relative azimuth generically so no normals coincide. All
eight spins k/2. Then S=I/3. After first k→∞ and then |τ|→∞, the
phase τ|X| modulo 2π approaches a uniform circle angle independent
of the uniformly distributed rotation axis; this follows by the
Fourier transform of the integrable Maxwell radial density at
every nonzero integer frequency. The rotation is NOT Haar on SO(3).
Write U for the cosine between its axis and the inside normal
(uniform on [−1,1]), θ for the uniform phase. Negative of the
readout cosine has distribution X'=U²+(1−U²)cos θ.
For −1<y<1 its density is
 [2π sqrt(1−y)]^(-1) ∫_0^((1+y)/2) ds/[sqrt(s) sqrt(1+y−2s)]
 = 1/[2sqrt(2) sqrt(1−y)].
The physical cosine (antiparallel case) therefore has

   p(c)=1/[2sqrt(2) sqrt(1+c)],      −1<c<1.

It has mean −1/3, second moment 7/15, and P(c<0)=1/sqrt(2),
different both from the static −1 and Haar-random uniform c.
Taking τ→∞ *before* the large-spin limit would be unjustified:
this same eight-valent system has exact recurrence at 2πk.

## Nonzero cut F_A≠0

For a single crossing scalar let p,a,b,r,v be as in the prior note.
Along times t=t0+√k τ whose phases rt mod 2π tend to φ,
the physical Born law of Y_k(t) tends to the law of

              p + a cos(φ+τ Z) + b sin(φ+τ Z),    Z~N(0,v).

Argument: in (Y_k)^ℓ the cut-spin blocks have offsets m=−ℓ,…,+ℓ by
the true nearest-neighbor selection for each factor. Each offset
block is norm-bounded by ||Y_k||^ℓ since its source/target blocks
are mutually orthogonal. Its exact Heisenberg source frequency is
m [B/k+(m+1)/(2k)]. To isolate a chosen offset m use the Lagrange
polynomial through the 2ℓ+1 integers on the normalized commutator
ad_H/r. On the coherent packet its offset error is O(k^(-1/2)) in
norm: on any offset the true normalized frequency differs from its
integer label by an O_packet(k^(-1/2)) variable with bounded fixed
higher moments. Each polynomial commutator is again a fixed-degree
invariant normalized flux polynomial (up to O(1/k) terms).
Its classical symbol is the corresponding Fourier coefficient of
[p+a cos θ+b sin θ]^ℓ at the initial shape, since the classical
|F|²/2 vector field translates θ at speed r. The adjoint is the
opposite offset for this Hermitian power, so test against the actual
source spectral phase by the left-vector argument of the prior
note. Taking the Gaussian characteristic function multiplies each
m harmonic by exp(−m²τ²v/2), exactly the moments of the claimed
random phase. Bounded support determines the Born law. This is a
genuine order-one distribution under shear even from an initially
sharp macroscopic coherent shape, not a universal loss of information.

Scope: finite flux-tensor generator/ordering is checked in stock Lean;
the projected CLT, propagation of its spectral measures, iterated limit
and analytical density evaluation are not single kernel-verified theorems.
