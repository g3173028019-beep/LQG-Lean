[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# All rank-two gauge graph cores: a separating tree edge is physically visible to flux

The two independent electric handles in electric-heat-flat-contact.md are the figure-eight limit. On a general geometric graph the cycles can share an edge, or a tree connector can transport the color frame between disjoint circles. They give different observable contact laws, although all the underlying gauge Hilbert spaces reduce to L²(SU(2)²/Ad). The contact is defined by the logarithm of the true commutator deficit D=(2−tr[U,V])/4, with the same heat and Casimir convention as in that note. All edge weights below are strictly positive except explicitly contracted paths.

## Theta core: three paths A,B,C between the same two branch vertices

Set x=tr(AC⁻¹)/2, y=tr(BC⁻¹)/2 and z=tr(AB⁻¹)/2. They are genuine Gauss Wilson multipliers, and D=1−x²−y²−z²+2xyz in these orientations as well. After reducing C, x,y are two loop traces and z is the *difference* word tr(UV⁻¹)/2, not tr(UV)/2. Taking independent measured kinetic stiffnesses a,b,c on A,B,C gives:
4G_xx=(a+c)(1−x²),  4G_yy=(b+c)(1−y²),  4G_zz=(a+b)(1−z²);
4G_xy=c(z−xy),  4G_xz=a(y−xz),  4G_yz=b(x−yz).
This follows by differentiating the quaternionic products on the actual shared chord; equivalently the Gram of A,B,C as unit four-vectors has x=A·C, y=B·C, z=A·B. Each differentiated factor contributes its tangent projection, e.g. the common C contribution to 4G_xy is c(A·B−(A·C)(B·C)). The mixed entry from the tree-gauge-fixed C does not vanish.

With W=((a+c)x/2,(b+c)y/2,(a+b)z/2) one has G∇D=−DW, div W=T=a+b+c. Therefore the local logarithmic drift in the interior is −T. With signed torus angles U=e^{iθ},V=e^{iφ} representing the commuting locus, the normalized positive singular source in L log D is
    dν_θ/dµ_flat = 1−[b cos2θ+a cos2φ+c cos2(θ−φ)]/T.
Indeed on z=xy±pq with p=sinθ,q=sinφ>0 the outward flux density is [a q²+b p²+c(xq∓yp)²]/π² in unsigned angle charts; then include the Weyl sign of φ. The spin-one Wilson readouts on AC⁻¹, BC⁻¹, AB⁻¹ are (a+c)/T, (b+c)/T, (a+b)/T. All three are <1, sum to 2, and determine the three edge weights up to common scale. The spin-one probe for the other mixed slope AC⁻¹ BC⁻¹ has mean 1. Changes of cycle-basis must act simultaneously on the marked flat torus.

## Barbell core: two cycles U,V joined by a path with holonomy H

Use x=tr U/2, y=tr V/2, z=tr(U H V H⁻¹)/2. A tree gauge makes H=1 in the final orbit coordinates but does NOT make its private-electric Casimir a zero operator. For a generator n, infinitesimal conjugation of Im V produces n×Im V. Consequently at H=1, ∂_n z=n·(Im U×Im V); its squared norm is D. The two circle terms are exactly those of independent cycles, with weights a,b. The bridge of weight c adds only G_zz=cD (on top of the circle terms); it also gives L_bridge z=−2c(z−xy), the genuine spin-one relative orientation eigenvalue. Hence
    W=(ax/2,by/2,(a+b)z/2+2c(z−xy)),    div W=T=a+b+2c.
The normalized flat contact law in this topology instead is
    dν_B/dµ_flat = [2a sin²φ+2b sin²θ+8c sin²θ sin²φ]/T
                 = 1−[(b+2c)cos2θ+(a+2c)cos2φ]/T
                      +(c/T)[cos2(θ+φ)+cos2(θ−φ)] .
In particular the individual adjoint loops have means a/T and b/T whereas BOTH mixed primitive probes have mean 1+c/T>1. The contribution of the bridge is measurable although no closed signed current runs through it. If c dominates, the separated loops' class angles approach their ordinary single-link Weyl distributions independently, with relative axis confined to the two commuting branches. This statement concerns the positive limiting contact measure, not actual finite-energy Brownian visits to the reducible stratum.

## Positive normal approximants, graph completeness, and comparison to electric spectroscopy

For all three topologies L log(D+ε)=−T D/(D+ε)+r_ε, where
    r_ε=−ε (W·∇D)/(D+ε)²=ε Γ(D)/[D(D+ε)²]  (D>0).
The first formula extends boundedly across D=0 for fixed ε, r_ε≥0, and ∫r_ε dµ_AL=T∫D/(D+ε)→T by invariance. Thus the contact is the actual weak limit of the normalized nonnegative AL densities r_ε/∫r_ε, obtainable with the finite-graph Gauss vectors √(r_ε/∫r_ε). Weak convergence for smooth tests follows from the weak divergence of G∇log(D+ε)→−W; positivity and convergence of masses extend to continuous tests. It is not the BF measure ∝K_t([U,V])dµ which has uniform pillowcase limit. The stopping argument using −log D still gives nonhitting from D>0. The distributional source alone is not a time-spent-at-contact local time.

After pruning pendant trees and suppressing degree-two chains, every finite connected graph of first Betti number 2 is figure-eight, theta, or barbell: sum(deg−2)=2 on the core. One degree-four vertex gives the former; two valence-three vertices permit three connecting paths or two loops and one connecting path. Bivalent private-link stiffnesses add by bi-invariance of the Laplacian on a product of sequential holonomies. The formulas therefore classify the measured contact for EVERY such finite graph core. The three marked Fourier patterns are intrinsically distinct even up to GL₂(ℤ) changes of homology coordinates on the flat torus: the figure-eight has just two nonzero negative mode pairs, a strictly positive theta has three negative pairs, and a positive-bridge barbell has two negative *and two positive* pairs. Any fundamental pair in a larger graph with rank-two union has the same formulas on its own supported edges; other graph loops are unobserved. No claim that the entire many-loop heat process is closed on arbitrary dependent Wilson pairs.

Separate check by finite-graph Peter–Weyl: on the figure-eight, two loop spins j,k couple their conjugation spins ℓ=0,1,...,2min(j,k) to a unique singlet for each ℓ. Their same energy is aC_j+bC_k. On a barbell the carried bridge spin is exactly ℓ, and energy acquires c C_ℓ. On a theta the three spins obey the usual parity and triangle conditions, with one singlet at each trivalent end, and energy is aC_{j_A}+bC_{j_B}+cC_{j_C}. Thus both contact and direct spectroscopy see the physically measured tree-link rotor. In the c→0 collapse both spectra recover multiplicity 2min(j,k)+1, not an artificial removal of the remaining quantum states. See wilson-spectroscopy-marked-electric-metric.md for reconstruction of absolute positive length, rather than ratios only, on unrestricted finite graph rank.

**Receipt boundary.** ALRankTwoElectricCore.lean (d45163577d70bf2f7aeb20a130d3083c5122eda69ec0a33f3318dfc10ddb4139) checks the actual conjugation generator, bridge gradient and unit-quaternion commutator, both shared and separating flux currents, both weighted sheet Jacobians, and the observed Fourier/adjoint coefficients. Heat process, Haar weak limits, spectral decomposition and rank-two graph classification here are analytic/combinatorial arguments, not new Mathlib receipts.
