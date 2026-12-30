[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual EPRL physical Gaussian on-cone spectral measure and residue, uniform in the joint small-gamma regime

The genuine native EPRL stationary bulk Gaussian has its two physical graviton poles with true finite-spacing complex damping, already controlled uniformly in every proper direction and arbitrary positive small Immirzi. Pole locations alone do not establish convergence of the **physical weight** carried by an increasingly narrow spectral peak, especially when the real direction-dependent pole splitting can be much larger than the small-gamma damping. Here derive from the actual positive transverse loss and holomorphic inverse matrix an explicitly normalized positive weak spectral measure on each true light cone, without needing to choose individual modal eigenvectors or diagonalize their damped mixing. This concerns the original local consistently oriented geometric Gaussian, not a completed causal/in-out prescription for the full quantum spin amplitude.

## True loss throughout fixed real frequency windows

Use the rescaled original acoustic physical block from EPRLAllDirectionDamping,
 M(s;r,n,gamma)=Q_TT/(i gamma r²)
              = c(1−s²) I_2 + O(r²), c=−1024/729 ,
 with r=h|k| and unit proper direction n. All actual eliminated normal, optical and scalar/vector constraint coordinates are included in this two-TT Schur block. The estimates and holomorphic s derivatives are uniform for small r and all 0<gamma≤gamma_0 (including gamma exponentially small) in fixed complex neighborhoods of s=+1 and s=−1. Choose small fixed radius eta of disjoint such neighborhoods.

The Hermitian real loss of the genuine original Gaussian along its stationary TT lift is exactly the actual nonmetric-coordinate loss, not the real part of a guessed wave operator. In the real s interval |s−1|≤eta, real TT inputs are purely spatial transverse trace-free tensors at leading order, also when the proper frequency is off cone. Their **linear scalar curvature is zero** throughout this interval: both the trace and the p_mu p_nu contraction of their covariant metric perturbation vanish, since the polarization is perpendicular to the spatial wavevector and all time components vanish. Their full Riemann curvature is nevertheless nonzero for every nonzero physical TT input, with a uniform lower component norm since the actual R_0A0B includes one half of s² times its TT tensor and s is bounded away from zero. The same is true near s=−1. The actual optical corrections at order r² are arbitrary complex length-shape coefficients in the five genuine columns, and the four solved acoustic constraint corrections contribute no leading curvature. The verified augmented scalar-flat full-curvature rank of the actual 50-hinge stencil consequently bounds its true projected normal source from below uniformly in each of these **fixed** real frequency windows. This is slightly stronger than restricting to a shrinking O(r²) null neighborhood and follows because scalar-flatness of the leading TT jet was not restricted to on-shell frequencies.

The complete true normal lift is O(gamma r²) with lower bound of this same order on every nonzero TT input, by that rank and the uniform exact physical normal-block inverse. Therefore the exact Schur real-loss identity gives, for all real s in either stated window,
 c1 gamma r² I ≤ Im_H M(s) ≤ c2 gamma r² I ,
 uniform in direction, r and small positive gamma. Here Im_H denotes the Hermitian imaginary part (M−M*)/(2i), and the sign follows from −Re_H Q_TT/(gamma r²). In particular M(s) is invertible on each real window, with no real-frequency pole at nonzero spacing. This estimate uses the original independent area/shape Hessian loss, not a small artificial i-epsilon term inserted by hand.

Define its absorptive physical matrix density (A_{r,gamma}(s)=-operatorname{Im}_H M(s)^{-1}). The exact matrix inverse identity is
 (-operatorname{Im}_H M^{-1} = M^{-*}(operatorname{Im}_H M) M^{-1}).
 This follows from subtracting the matrix inverse from its adjoint and factoring, with no normality requirement. Thus A is a positive definite Hermitian matrix at every real point of those windows. The nonnegative form is an actual local Gaussian spectral density in this phase normalization, not a proof of positivity of a complete Lorentzian EPRL amplitude. For real s away from the appropriate cone point its norm tends uniformly to zero: the true M is uniformly invertible there and its actual imaginary part is O(gamma r²).

## Actual total spectral weight by an analytic half-contour

Near the positive cone the original physical determinant has exactly two roots counting multiplicities, both lying strictly below the real s axis, with displacement O(r²) and true imaginary gap order gamma r² (EPRLAllDirectionDamping). The normalized M is holomorphic on the fixed eta disk; no scalar/optical denominator is singular there by the genuine block inverses. On its upper semicircle s=1+eta exp(i t), t from 0 to pi, the inverse consequently tends uniformly as r→0 to
 M_0(s)^(-1)=[c(1−s²)]^(-1) I .
The closed contour consisting of the real segment [1−eta,1+eta] from left to right plus that upper arc from right to left contains no actual pole of M^-1. The entrywise Cauchy integral theorem therefore gives for each positive r,gamma
 int_real M(s)^(-1) ds = −int_upper_arc M(s)^(-1) ds.
Taking the exact imaginary Hermitian part after this identity is legitimate: the real integration has no poles and the integrals are ordinary finite matrix integrals. Uniform convergence on the fixed arc reduces the limit to the principal rational matrix inverse, independently of how small gamma is relative to r or to the real pole splitting.

The latter has positive residue at s=1
 R_+=1/(-2c)=729/2048=1/V0, V0=2048/729 ,
 and is this residue times (s−1)^-1 plus an analytic real-coefficient term on the disk. The upper arc integral of the simple pole is i pi R_+ I; the extra analytic term's arc integral is the negative of its real-segment integral and hence real. It follows that the total genuine positive spectral mass in the positive-frequency real window tends to
 int_(1−eta)^(1+eta) A_{r,gamma}(s) ds  →  pi (729/2048) I .
This argument treats all physical TT pole splittings/multiplicities together; it does not need an assumption about their individual eigenvalues' residues or polarization independence. Even if gamma shrinks exponentially, the mass cannot disappear into an unresolved anti-Hermitian subleading term. The orientation and exact Schur loss ensure its positive sign.

For the negative cone the actual two poles lie strictly above the real axis. Use the lower semicircle from the positive end of the interval to its negative end, with downward orientation. The real principal residue at s=−1 is R_−=1/(2c)=−729/2048 and its lower arc integral is −i pi R_− I. Thus the real-window absorptive mass is again pi (729/2048) I. Its sign equality is the actual two-orientation-frequency structure of the chosen chirality Gaussian inverse, not a retarded commutator assertion.

## Physical weak convergence and proper-frequency normalization

The A matrices form positive matrix measures on the two real windows. Their total masses are uniformly bounded by the half-contour calculation, while their norms go uniformly to zero on any closed subset away from the appropriate cone point. Therefore for every real continuous test function f supported in the corresponding window their integrals converge weakly to
 positive window:  int f(s) A(s) ds → f(1) pi (729/2048) I ,
 negative window:  int f(s) A(s) ds → f(−1) pi (729/2048) I .
Indeed subtract the value of f at the cone point, use its modulus of continuity in a shrinking fixed neighborhood and the uniform total positive trace bound; outside that neighborhood use the uniform off-pole convergence. The proof applies entrywise and hence as a finite matrix, because positive semidefinite mass bounds control all matrix entries by the trace. Constants and convergence are uniform over the compact sphere of proper propagation directions using the previous finite regular TT chart cover. This is the actual distributional limit of the genuine damped Gaussian inverse spectral weight, not a pointwise limiting pole substitution.

In proper frequency omega=s|k| with fixed |k|>0, one useful physically normalized inverse is
 G_h(omega,k)=i gamma h² Q_TT^(-1) = M(s)^(-1)/|k|².
 Consequently the normalized absorptive measure −Im_H G_h d omega has positive-window limit
 [pi 729/(2048 |k|)] I_2 delta(omega−|k|) d omega ,
 and the same mass at omega=−|k| in the negative window. This is exactly the correct proper-frequency residue factor of the true native Einstein tensor normalization. It is not merely the two algebraic roots; the actual matrix spectral strength and both physical polarizations are preserved as the finite-spacing attenuation width gamma h² |k|³ shrinks. The use of the two equal positive absorptive peaks at opposite frequencies corresponds to this chosen stationary/in-out-like chirality normalization; a retarded commutator would have different frequency-sign prescription. No complete causal prescription, global proof of a Feynman full spin-foam amplitude, or positivity of a general physical Wightman state is inferred. The result is the actual positive on-cone Gaussian spectral weight of the local original branch in the joint classical/refining window, alongside its previously established nonlinear tree and curved stationary response results.

Lean EPRLGaussianSpectralWeight verifies the exact principal factorization, true residues 729/2048 and their proper-frequency normalization, and elementary scalar inverse sign. The genuine full matrix loss, holomorphic half-contour identity and positive-measure weak limit are analytic arguments using the already established original acoustic pole estimates and full-curvature metric rank.
