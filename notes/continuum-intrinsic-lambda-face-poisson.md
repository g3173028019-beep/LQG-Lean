[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The native even-spin face has a quarter-period source: exact Poisson prescription for the improved cosmological foam

This is a formalization of the face response needed for the actual SL(2,C) Chern–Simons foam, not an attempt to overturn the emergence of constant-curvature geometry. It explains how to reproduce the **entire discrete** response while retaining the regular real saddles of the colored ball.

## Discrete identity, with every vertex and gluing weight still present

[Han–Pan, original paper, equations (47),(55),(72),(79),(80),(82a),(103)–(108)](https://arxiv.org/html/2504.06427v2); the [PDF, pp. 11–12, 17 and 21](https://arxiv.org/pdf/2504.06427) confirms the displayed exponents. Level k=8N, m_f=2j_f and allowed spins j_f=0,2,...,4N−2. Set M=2N=k/4 and θ_f=i 2L_f=4π j_f/k on the leading real face line (positive contour angles do not change the discrete label). Thus θ_f=2πr/M with r=0,...,M−1, not a grid of k distinct angles. These conventions agree also with [Pan, equations (41)–(44)](https://arxiv.org/html/2504.06428v1).

For any spinfoam boundary data form the original finite sum/integral with internal source exp(i k Σ_f a_f θ_f), defining Z_k(a). For any vector of integers v one has exactly
 Z_k(a+v/4)=Z_k(a).
Indeed each extra factor on a face is exp(i M v_f θ_f)=exp(2πi v_f r)=1 **pointwise**, before any vertex or tetrahedron integration, independently of complex weights or zeros. In particular the equality is unnormalized and valid even when Z_k(0)=0. It applies independently to all seventy internal faces of the colored ball. It states a universal period, not the least period of every boundary amplitude. The compact spin-generating source is not the real Lorentzian boost deficit. The theorem says nothing about a real boost being defined modulo 1/4.

## Care needed with the displayed Poisson formula

For a smooth periodic continuation F(θ), or a smooth compact local continuation cut away from the endpoints, Poisson gives
 Σ_{r=0}^{M−1} F(2πr/M) = [M/(2π)] Σ_{u∈ℤ} ∫_0^{2π} F(θ) exp(i M u θ) dθ.
Equivalently the exponential in L is exp[−(k/2)u L], not exp(−2k u L) with u running only over integers. A change of the sign of u is immaterial. Equation (82a) of the paper already uses the correct frequency 2N for an index in 4(ℤ/2Nℤ). Equation (103), if its vertex amplitudes are treated as their ordinary *unprojected smooth continuation*, instead displays frequency k=4M. It misses three residue classes, not just an overall normalization. This is a local transcription/convention issue in using (103); it does **not** by itself invalidate the authors' finite definition (80) or the real geometric conclusion.

There is an equivalent reading that reconciles it: (47) and the discussion after (71) explicitly allow zero extension onto the forbidden fine-grid values. On a k-point fine grid labeled by m the requisite projector is
 1_(4 divides m)=(1+i^m+(-1)^m+(-i)^m)/4.
Multiplying the fine comb by this projector shifts its four terms by 0,M,2M,3M, producing the full coarse comb with the correct density. A fine-grid expression is therefore legitimate **with the projector retained**; treating that periodic microscopic selector as a slowly varying smooth prefactor before stationary phase is not. The four-character identity in Lean is exact for arbitrary complex rational pairs and extends componentwise by linearity; the source-period identity does not require a Fourier integral at all.

A sharp positive example uses the model's own permitted face factor p=2. Its smooth continuation is sin²(θ+2π/k)/sin²(2π/k), with only angular harmonics 0,±2. Insert the legitimate first alias exp(iMθ). On the native discrete face measure the normalized result is exactly 1. On the unprojected smooth k-point fine grid it is 0 for N≥2: none of M−2,M,M+2 is 0 modulo k. The denominator is positive in either case. This tests the actual face weight; for the full model the pointwise identity is still exact, without assuming the vertex factors have these three harmonics.

## The physical zero-deficit branch survives

On the regular time-oriented geometric branch, (107) yields the summed twist T_f=−ν ε_f+2π i n_f and its opposite tilde twist, where ν=sgn Λ and n_f is an integer logarithmic lift. Keeping the correct Fourier frequency changes the u term in (105) by the factor 1/4. After canceling the common nonzero complex convention factor, the corrected real and imaginary equations at source a_f are
  ε_f=0,    n_f=u_f/4+a_f .
At zero source each real geometric saddle still exists, now on u_f=4n_f rather than the relabeled n_f of the printed fine-comb formula. At the physically identical insertion a_f=1/4 it is on u_f=4n_f−1. Ignoring the projector falsely drops this real saddle at an insertion that is *the identity on every graph configuration*. In particular no new nonzero-excess Regge saddle appears at zero source, and the twenty placement modes of the colored ball are unaffected. The residual reverse sign conventions just reverse u or a consistently.

Near a fixed compact smooth nondegenerate branch with bounded logarithmic lifts, the other cosets have a nonzero first-derivative mismatch at zero source. On a sufficiently small compact support the leading oscillatory symbol can be integrated by parts in a direction of nonzero gradient for such sectors; large |u| give a growing lower bound. This is a **local** statement. It does not bound uncut noncompact Chern–Simons tails, complex saddles or other singular/disconnected branches. No claim about the full 31-vertex partition function's asymptotic exponent or an overall refutation of the 2025 model is made.
