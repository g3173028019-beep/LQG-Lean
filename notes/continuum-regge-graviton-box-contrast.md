[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A normalized whole-graph weak-quantum readout of a curved Regge graviton
Use exactly the periodic transverse-checkerboard family, the nonzero wave
number k=2π, and the two marked Kasner boundaries of
continuum-regge-checkerboard-cross-limit.md. We now integrate, rather
than setting to their stationary values, every original interior
squared-length perturbation. Scope is the quadratic (one-loop/Fresnel)
length theory, not nonlinear Regge or a quantum spin-foam state sum.

## A finite graph measurement for which absolute gauge volumes are irrelevant
Use the real spatial harmonic w=√2 cos(2πz), hence spatial mean w²=1,
and prescribe physical xy angles aw, bw on the two boundaries; any
other prescribed boundary components are exactly their marked lifts
described in the previous note. Write I_R=Σ Aδ and Λ=1/(8πGℏ).
At the finite mesh damp every unmeasured real interior variable
e=δ(length²)/d² with a positive Gaussian
 exp(−ε Σ_edge ν_e e²/2).
Use invariant local weights bounded above and below by uniform
positive multiples of the proper cell four-volume, O(d³h_t).
The checker symmetries and z translations remain exact. Integrate over
all the interior raw lengths, not just the two endpoint amplitudes.
Diagonal damping in the raw variables keeps the co-spherical body null
separate. Any convenient invariant smooth boundary damping is immaterial.

At ε>0 the integrals converge absolutely. Gaussian completion gives a
source-independent nonzero complex prefactor C times exp(iΛ I_eff);
I_eff=(c00 a²+2 d_ε ab+c11 b²)/2, with complex coefficients computed
from the complete damped Schur complement. The real sine/cosine
components are both relaxed. All the other symmetry characters,
including their possible zero eigenvalues, give IDENTICAL factors for
all sources. There is no inference that these sectors have no physical
states or that an individual undamped partition function exists.

Define a phase-cycled measurement R=Z(a,b)Z(−a,−b)/[Z(a,−b)Z(−a,b)],
U=R/|R|. This gives EXACTLY exp[4iΛ Re(d_ε)ab] at fixed mesh, fixed ε.
Arbitrary multiplicative functions depending only on one of the two
boundaries cancel, as do all determinants. This is a double ratio of
physical boundary-shear response arms, not a single-arm transmission
probability. If preparation and detection settings a and b independently
have centered Gaussian jitters σ_a,σ_b, their normalized contrast is
 V=E(U)=[1+16 Λ² Re(d_ε)² σ_a² σ_b²]^(−1/2).
Indeed first integrate over b to produce exp(−8Λ² Re(d_ε)² σ_b² a²),
then over a. One can measure Re(U) instead; the odd part averages out.

## Joint regulator and mesh removal
Normalized to one real spatial harmonic, the proper-volume damping
contributes ε Σ_r O(d)|e_r|², whereas the gravitational form is
Λ d^−1 <e,H e>. Hence the raw shift in H is i(ε/Λ)d² W with uniformly
bounded positive diagonal W. Removing the body null is exact at fixed
ε before changing either cutoff. In the physical/auxiliary lift the
damping changes the lift blocks by bounded local O((ε/Λ)d²) entries
because this lift and its inverse are uniformly bounded local maps.
The two signed auxiliary masses therefore still have bounded inverses.
The Schur physical H_eff, divided by d² in the mass-normalized equation,
changes by O(ε/Λ) in operator norm. In particular this scaling is NOT
the assertion that fixed unnormalised damping on every link is harmless.

At ε=0 the nonconjugacy/compactness proof in the previous note also
bounds the inverse of d^−2 H_eff on homogeneous Dirichlet data equipped
with the l²(d) norm, uniformly over fine meshes. If not, choose unit
vectors with residual tending to zero in the same norm. The discrete
Gårding bound controls their H¹ interpolants; uniform compactness and
the tested smooth time rows give a nonzero continuum Dirichlet null,
contrary to the weighted Poincaré bound. Thus whenever ε/Λ→0 the
damped inverse is likewise bounded by the elementary resolvent
identity. Inhomogeneous marked solutions, after a smooth lift, differ
from their unregulated physical variables by O(ε/Λ) in the mass norm.
Testing against a fixed smooth right extension changes the mixed
traction by o(1): its unregulated interior test rows are O(d²), the
uniform bounded mass factors give O(ε/Λ) under the perturbation, and
endpoint-local terms cancel. No uniform invertibility is needed in
unmeasured characters. This proves a joint, not just iterated, limit
for this family of volume-weighted dampings.

Consequently d_ε → −1/(6 M12), where M transfers (q,η q') through
the independent order-three Bessel equation on η=3T^(1/3) between
T=1 and 1.3. In the physical length units of the previous note this
equals −3.2734502678771062. Fix 4Λ σ_aσ_b=1 in inverse unit area;
the normalized contrast converges to 0.2921595039611006, strictly
between complete decorrelation (0) and the disconnected response (1).
Both level spacings may tend to zero with ℏ provided their product is
scaled as above. This dimensionless finite-box contrast is therefore
nontrivial even when the unnormalized full graph Gaussian has
regulator-dependent factors. It is not a positive graviton probability
or a calculation of the EPRL integration measure.

Source ReggeGravitonBoxContrast.lean, SHA256
3c6072ed41ada3ed619aaf2a2beaee44a0e2c3bd71192652523b4fb7a7674a0f,
kernel-checked the four-arm algebra and physical scaling only.
The Gaussian integrations and uniform estimates are the analytic proof.
