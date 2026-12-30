[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual source undensitized massive homogeneous constraint: unique self-adjointness and large-volume oscillating-scalar regular zero spectral channel

Primary source arXiv:1307.5222v2 (39),(41)–(46). The previous exact massive source volume-clock packet completed its dense initial-data positive physical space and two-slice recovery for the densitized recurrence. Here work with the source's actual **undensitized** homogeneous operator of (41), not a newly selected arbitrary inverse-volume power. It has unique closure on the explicit full geometry/scalar core, and an actual regular zero spectral channel at large volume with finite massive scalar oscillator occupation. This adds a spectral (lapse group-averaging) construction in this controlled source regime, distinct from the volume data assignment and instantaneous scalar clock.

## 1. Exact undensitized source homogeneous operator is essentially self-adjoint

On v=4n, n≥1, V_n=4L n=V_* n, L=2πγG_N√Δ. Let B_n be the actual positive regularized inverse volume from (42). Its explicit difference-of-cube-roots formula with the outer √|p| factor in (42), then cubed, gives B_n=(V_* n)^-1(1+O(n^-2)) with bounded positive factors at all n. For example expanding (v+1)^(1/3)−(v−1)^(1/3) as (2/3)v^-2/3[1+O(v^-2)] in (42) gives this normalization using (39); all derivatives on the positive large-v extension have the corresponding asymptotics. Keep the exact B in the operator.

Divide the undensitized source (41),(43) by the harmless positive overall 8πG_N to write
```
C_und = B^(1/2) [πφ²+m_scalar² V²φ²−a J0] B^(1/2),
a=12πG_N,
(J0 f)_n=2n² f_n−α_n f_(n+1)−α_(n−1) f_(n−1),
α_n=(n+1/2)√(n(n+1)), α_0=0.
```
This is the original homogeneous operator with the actual undensitization of the source, no perturbation Fock term here. Its onsite scalar operator is B_n(πφ²+m_scalar² V_n²φ²)−2a n² B_n, self-adjoint on the true scalar harmonic oscillator graph domain at each n (positive mass). Off-diagonal shifts are bounded scalar identity maps with coefficients a α_n √(B_n B_(n+1))=O(n+1). Therefore the source finite volume×Schwartz symmetric core is essentially self-adjoint by the exact block deficiency argument: testing a single volume gives onsite domain of a defect vector, summing imaginary parts through N forces cumulative squared norm≤C(N+1)||ψ_N||||ψ_(N+1)||, impossible for nonzero ℓ² vector by ∑1/(N+1)=∞. Denote this true unique closure C_und. Neither this proof nor the results below identify all densitized operator extensions or their riggings with the undensitized one.

## 2. Natural physical large-volume coordinate and exact massive scalar readout

At each n make a unitary scalar-coordinate dilation
```
(D_n f)(φ)=V_n^(1/4) f(√V_n φ).
```
Thus y=√V_n φ is the actual rescaled scalar amplitude of an ordinary homogeneous oscillator in an expanding universe. The precise scalar term becomes
D_n* B_n(πφ²+m_scalar² V_n²φ²) D_n
  = B_n V_n (p_y²+m_scalar² y²),
with B_n V_n→1. The source undensitized gravitational hopping coefficients in these variables retain the actual interslice dilation D_n*D_(n±1), not an assumed factorization. Let c=a/V_*. The true upper coefficient is
```
a α_n√(B_n B_(n+1)) = c(n+1/2)[1+O(n^-2)]
```
and lower c(n−1/2)[1+O(n^-2)], diagonal −2cn+O(n^-1). This precise cancellation of sqrt(n(n+1)) with inverse volume square roots is why the new comparison coordinate is x=√n−X, not log n.

Fix smooth f(x,y) compact in x and Schwartz in y. Sample at n large with scalar dilation D_n and volume weight (2√n)^-1/2. The genuine displacement h_±=√(n±1)−√n is ±1/(2√n)−1/(8n^(3/2))+O(n^-5/2). Meanwhile D_n*D_(n±1) acts in y by the unitary dilation with parameter σ_±=(1/2)log((n±1)/n)=±1/(2n)+O(n^-2), generated on Schwartz by y∂_y+1/2. Thus the exact shifted f samples have Taylor expansions with uniform Schwartz graph estimates in y.

The leading row for the gravitational part is c[(n+1/2)g_(n+1)+(n−1/2)g_(n−1)−2n g_n]. After extracting the central weight, the two first-order x-displacements cancel up to O(n^-1/2), and the two scalar-dilation terms ±1/(2n)(y∂_y+1/2) cancel after multiplication by n, with remaining mixed x/dilation error O(n^-1/2) and second dilation error O(n^-1). The second-order x term is n(h_+²+h_-²)∂_x²/2 → (1/4)∂_x². Variations of the weight n^-1/4 have opposite leading differences and only O(n^-1) combined contribution, as can be checked with the same source divergence row identity. The actual B coefficient remainder O(n^-1) also gives norm error tending to zero. These estimates hold on compact x support plus adjacent sites in any fixed y oscillator graph norm. The limiting reference operator is therefore exactly
```
J = (c/4) ∂_x² + p_y² + m_scalar² y².
```
Both signs have the true Lorentzian constraint meaning: the gravitational kinetic term negative in x momentum and positive scalar oscillator. In particular retaining the physical mass oscillator is crucial. This is an actual source large-volume logarithmic-free comparison, not a fixed-background inflaton oscillator: the rescaled scalar amplitude itself is determined by original quantum volume, and neighbor dilation is controlled explicitly.

## 3. Actual isometric-limit sampling, graph convergence and strong spectral preparation

For a precise norm-bounded map from L²(R_x×R_y), use disjoint cells
I_n^X=[√(n−1/2)−X,√(n+1/2)−X),
length ℓ_n∼1/(2√n), n≥1. Define the actual original state map
```
(I_X f)_n= D_n ℓ_n^-1/2 ∫_(I_n^X) f(x,·) dx.
```
It is a contraction by Cauchy–Schwarz. The cells cover [√(1/2)−X,∞); for fixed compact x support their mesh tends to zero as X→∞, and density gives ||I_X f||→||f|| on all reference L². The true source volume supports of compact tests move to infinity. On smooth compact x tests, cell sampling is the point sample with central weight plus a relative O(n^-1) smooth profile (Taylor expansion of endpoints: mean displacement O(n^-3/2), squared length O(n^-1), length ratio correction O(n^-2)); the error has smooth bounded derivatives in x and 1/√n, including any fixed Schwartz y seminorm. Applying the above symmetric divergence row to such a slowly varying profile retains its small order, rather than multiplying by n without cancellation. One may expand its exact neighbor profile to second order as in §2; first difference cancels and residual stays O(n^-1) on compact log-free x support. The scalar term on the correction is also small in graph norm. Thus the exact original sampled row convergence is
```
||C_und I_X f− I_X J f||→0
```
for smooth compact x tensor finite scalar harmonic oscillator test vectors. Their samples have finite original volume support and Schwartz scalar functions, so the exact original operator acts on them. No volume background compression is made.

J is self-adjoint by Fourier transform in x and scalar harmonic decomposition in y. Its test core above is a graph core: decompose scalar oscillator into its actual discrete eigenfunctions and truncate harmonic levels; each fixed level has x-dependent free self-adjoint Laplacian with compact smooth graph core. This covers the full J by spectral/graph truncation, even though its total energy indefinite. The graph convergence and universal resolvent estimate thus yield
```
||(C_und−z)^(-1) I_X f−I_X (J−z)^(-1) f||→0,   Im z≠0,
```
on all reference f by core range approximation. The asymptotic isometric contractions then give true strong spectral comparison, finite-time actual unitary comparison and sharp PVM convergence at continuity sets of the limiting scalar measures. The reference H_y=p_y²+m_scalar² y² has eigenvalues E_k=m_scalar(2k+1), k≥0, and Fourier x momentum p gives J=E_k−c p²/4. The union over all k of its spectral half-lines is the whole real line. Every E∈R therefore has reference normalized smooth-core approximate eigenvectors. Choose X large after each fixed reference choice to make the full actual residual arbitrarily small, while original volume support escapes to infinity. Weyl's criterion proves
```
σ_ess(C_und)=R.
```
This is a theorem about the unique actual undensitized homogeneous source operator, not just a statement about a local symbol or a chosen effective spacetime.

## 4. Regular actual zero spectral channel with massive scalar excitations

For fixed true reference harmonic level k and compact smooth Fourier momentum probes g,h whose supports include either or both of the two roots p_±=±2√(E_k/c), zero is simple, with |J'(p_±)|=√(c E_k)>0. The exact reference raw zero spectral density is
```
ρ_k(g,h;0) =
 [conj(ghat(p_+)) hhat(p_+) + conj(ghat(p_-)) hhat(p_-)]/√(c E_k).
```
Summing any finite harmonic levels produces positive diagonal level pairing and both independent gravitational momentum branches. The conventional normalized lapse group average multiplies this density by 2π; for the unscaled original source one includes its overall 8πG_N lapse factor. The physical comparison norm completes to a direct sum of positive branch amplitudes over all scalar harmonic levels with these weights. This is a concrete large-volume oscillating massive-scalar zero shell, not a solar-time or φ-clock assumption.

The exact actual C_und prepared spectral pairings converge to these reference ones at every fixed sharp zero window with no reference endpoint atoms (and Abel/Gaussian by bounded continuous calculus); hence the iterated limit as the energy resolution shrinks gives the same regular zero pairing. Select X along a sufficiently late diagonal sequence for any finite family of probes and regulators to obtain the true normalized original spectral-window Gram values approaching the formula. Normalize nonzero actual sharp spectral projections to obtain genuine original near-zero states, with residual ≤resolution. These constructions apply to both scalar oscillator excited states and ground state. In original variables, the associated scalar amplitude of the prepared channel scales as V_n^-1/2 times the fixed harmonic position distribution, which is the true quantum massive oscillatory regime, not a frozen scalar field value.

For the actual physical-wave readout of this channel, a normalized regulator r_ε(J) on smooth compact momentum probes converges locally in x to the sum of two zero-frequency plane-wave branch wavefunctions with coefficients \hat g(p_±)/(√(2π)|J'(p_±)|) tensored with the scalar oscillator eigenvector. Dominated approximate-identity convergence follows by changing energy near each simple root on the fixed support. The actual sampling I_X intertwines bounded local x readouts and bounded rescaled scalar y observables by its exact dilation and cell averages; choose X(ε) so the strong spectral comparison error in norm tends to zero at fixed ε before the local limit. This transfers the resulting local zero-shell profile to true original full volume×scalar spectral-filtered preparations. It does not assert a fixed original normalizable probe has this density nor a global equality of the source volume-initial-data rigging and this selected large-volume spectral channel.

## Scope

This closes self-adjointness of the actual undensitized homogeneous source (massive scalar) and proves entire essential spectrum with an explicitly normalized regular zero spectral channel retaining scalar quantum excitation. It is a large-volume regime and not the near-bounce densitized scalar-time extension construction. The full inhomogeneous UV-renormalized constraint and its removal of the full background cutoff were treated separately, not equated with this homogeneous exact submodel. No equation was modified to produce the channel.

Lean boundary: InflatonUndensitizedMassiveSpectralChannel.lean checks the exact source inverse-volume hopping cancellation, divergence-form row, scalar dilation scaling, simple physical zero roots and slope algebra. Full source graph/self-adjointness, precise sampling/error, spectral calculus and physical near-shell comparison are analytic proofs.
