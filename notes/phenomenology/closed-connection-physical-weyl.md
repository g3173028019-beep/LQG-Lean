[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original k=1 connection-holonomy quantization: essentially self-adjoint physical constraint and two-term quantum Weyl law

CP13 independent established quantization, Corichi–Karami [arXiv:1105.3724](https://arxiv.org/pdf/1105.3724), Eq. (36) actual shift, Eqs. (37)–(38) **actual symmetric ordered** gravitational and scalar constraint, Eq. (40) inverse-volume spectrum, Eq. (45) associated effective Hamiltonian; their Sec. IV-A explicitly leaves a detailed quantum solution analysis for future work. We use the ordered source definition directly (not the sign/weight ambiguity of the printed fully expanded Eq. 43). This is a specific original physical operator, not a newly proposed alternative. Companion Lean verifies finite square/ratio/cutoff identities. The infinite operator proof and Weyl asymptotics are analytical.

## 1. Actual exact operator and its positive curvature square decomposition

Use the source notation S=sin(lambda beta), d=lambda sigma, rho_c=3/(8piG gamma²lambda²)>0, actual volume multiplication V(v)=L |v| with its fixed source L, and actual inverse-volume B(v)=V_reg^-1(v)=B_0 f(v) from Eq. (40), so B(v)=B_0/|v| (1+O(v^-2)), B_0>0. On nonzero-volume sites this gives the original weighted scalar-clock norm sum B(v)|psi(v)|². Densitize its original matter constraint Eq. (38) (hbar=1) to the actual positive-frequency squared generator on the finite-support core:

    Theta_weighted=2 rho_c B^-1 G,
    G=V^(1/4) S V^(1/2) S V^(1/4)
          -2d V^(1/3) S V^(1/3)
          +(1+gamma²)d² V^(1/3).

Under the unitary u=B^(1/2)psi the true symmetric matrix is Theta=2rho_c B^-1/2 G B^-1/2. S is the original bounded Hermitian step-two operator, not an arbitrary finite difference. There is a genuine imaginary conjugate pair of nearest shift entries by Hermiticity of the ordered source, regardless of how an expanded line is typeset. On the exceptional lattice containing zero, positive and negative tails decouple across zero: the outer volume powers and the zero intermediate volume in S V^(1/2) S eliminate all links through v=0, so we may restrict to the genuine positive exceptional tail v=2,4,... and omit the zero B-weight site. On generic lattices with both orientations the following analysis treats each tail and their finite center. No parity invariance of the cross connection term is assumed.

Set X=V^(1/4) S V^(1/4), Y=d V^(1/6), initially on finite support. Then the exact ordered algebra is

    G=(X-Y)²+gamma² Y²+R,
    R=XY+YX-2d V^(1/3) S V^(1/3).

For nonzero neighboring volumes v_i,v_j, the exact coefficient in R is d S_ij (V_i V_j)^(1/3) times

    (V_i/V_j)^(1/12)+(V_j/V_i)^(1/12)-2.

On either large-volume tail this ratio defect is O(n^-2), n=|v|/2, since neighboring volumes differ by a fixed step and the first-order ratio change cancels. Thus R off-diagonal coefficients are O(n^-4/3); after densitization by B^-1/2 on both sides, R_dense=2rho_c B^-1/2 R B^-1/2 is bounded self-adjoint (tail O(n^-1/3), finitely many central entries). Zero sites have no such term. The exact form identity is

    q[u]=||sqrt(2rho_c)(X-Y)B^-1/2 u||²
           +2rho_c gamma² d² ||V^(1/6)B^-1/2 u||²
           +<u,R_dense u>.

Hence the original constraint is semibounded, with q>=c sum n^(4/3)|u_n|² -C||u||² at fixed gamma,d>0. This statement does not silently complete the square as if V commuted with S; the actual bounded ordering error has been identified exactly. No claim that a possible finite number of low central eigenvalues is positive is needed for defining the positive-frequency physical subspace.

## 2. True unique self-adjoint realization and physical discrete spectrum

All original densitized band coefficients are O((1+n)²); the matrix is nearest and next-nearest in the n=v/2 index. We can prove essential self-adjointness of its semibounded finite-support core by a complete logarithmic cutoff, rather than assume it from the flat model.

Let E be a real number strictly below the lower bound by at least one, and suppose (Theta^*-E)u=0 with u in ell². Choose finite cutoff chi_R(n)=chi(log(2+|n|)/R), with a fixed smooth chi equal to one at arguments ≤1 and zero ≥2. Thus chi_R→1 pointwise, neighboring differences over the bandwidth at most C/[R(1+|n|)]. Since chi_R²u is a finite-support test vector, the exact source symmetric matrix satisfies

    <chi_R u, (Theta-E) chi_R u>
      -Re<chi_R² u,(Theta^*-E)u>
      = -(1/2)sum_{ij} (chi_R(i)-chi_R(j))² Re[bar u_i Theta_ij u_j].

This is the finite-edge cutoff identity verified algebraically in the companion (and valid componentwise for complex entries). The second term on the left vanishes, and the absolute value of the right is ≤C R^-2 ||u||² by the actual quadratic growth, finite bandwidth and 2|u_i u_j|≤|u_i|²+|u_j|². The left is ≥||chi_R u||². Let R→∞ to obtain u=0. By the standard semibounded symmetric operator criterion (range of Theta-E dense at a real E below the bound), the original finite-support core is essentially self-adjoint.

The preceding positive curvature bound controls the form norm's n^(2/3) weighted ell² embedding, which is compact; finite central modes are no obstacle. Hence the unique actual self-adjoint physical constraint has compact resolvent. It is semibounded and only finitely many nonpositive levels can occur. The positive projection then has a uniquely specified discrete clock generator sqrt(Theta_+) and actual unitary evolution on each chosen lattice, without an additional boundary choice at infinity. This sharply contrasts with the negative-curvature limit-circle result of the separate open model and supplies missing spectral groundwork for the two-bounce connection quantization.

## 3. Original density-conjugated kinetic factor and genuine discrete phase volume

Continue on one tail, n=|v|/2. Define

    F(n)=sqrt(2rho_c) V^(1/2) B^-1/2,
    J(n)=sqrt(2rho_c) d V^(1/6) B^-1/2,
    D(n)=J(n)/F(n)=d V^(-1/3).

At a shift-two neighbor the relative variation in V^(1/4)B^-1/2 is O(1/n), so the exact first factor sqrt(2rho_c)(X-Y)B^-1/2 equals

    F(n)(S-D(n)) + E_0,

where E_0 is a bounded finite-band operator (coefficient O(1) at large n). The positive confining term is gamma²J². In particular

    q0[u]=||F(S-D)u||²+gamma²||J u||²
    F²~a n², gamma² J²~b n^(4/3), D~const*n^-1/3,
    a=4*(2rho_c L/B_0),
    b=2^(4/3)*(2rho_c gamma² d² L^(1/3)/B_0).

For each small eta>0 the actual form q is between (1±eta)q0 ± C_eta||u||² with C_eta=O(eta^-1) by bounded E_0,R_dense and elementary square comparison. The tail corrections in F and J have smooth asymptotic expansions from exact B(v); their relative errors are O(n^-2). This gives a stable positive comparison that preserves the small-energy cancellation in S-D. Freezing the raw next-nearest matrix entries independently would instead lose O(eta n²) and be inadequate near the upper curvature turn. The calculation below uses the factor form.

For a constant block of length M with periodic ends the original S has discrete eigenvalues sin(2pi j/M) up to an overall sign convention (the sign changes D→-D, leaving its spectral fraction unchanged), so the frozen factor has eigenvalues

    F² (sin(2pi j/M)-D)² + gamma² J².

Its counting fraction for frequency <=w equals, up to an O(1) count discrepancy,

    f_D(r)=(asin(clip(D+r))-asin(clip(D-r)))/pi,
    r=sqrt((w²-gamma² J²)_+)/F,

with clip to [-1,1] and zero count when w²<gamma²J². The O(1) follows because the allowed interval on the sine axis pulls back to at most a fixed number of angular intervals. Replacing periodic ends by the original compressed block changes only finitely many boundary matrix entries, of bounded rank independent of M.

## 4. Rigorous two-term integrated physical Weyl law

We need o(w) error, because the subleading constant carries physical information about the actual discrete two-branch phase dispersion. Remove n≤sqrt(w) (rank/count error O(sqrt w)). The confining bound shows no spectrum below w² on a separated tail n>C w^{3/2} for suitable C; joining it back costs a fixed finite rank. Partition the intervening interval into consecutive geometric blocks with ratio 1+eta, eta=(log w)^-2, hence O(log³ w) joins. Cutting actual bandwidth-two edges, and replacing each compression by its periodic version, cost O(log³ w) counting error by finite-rank interlacing. High-frequency negative finite central levels contribute O(1).

Within a block compare the positive factor to its frozen F,J,D by the exact decomposition above. Specifically F ratios differ by O(eta), and |D(n)-D_block|≤C eta D_block, so the error in F(S-D) is O(eta J_block) plus the relative multiplicative change in F. In the squared norm absorb it using Cauchy and the actual positive gamma²J², yielding relative O(eta) form comparisons of the constant block model, plus the previous additive O(eta^-1). The latter changes w² by O(log² w), negligible at o(w) in the integral asymptotic. This is why the estimate remains valid all the way up to n~w^{3/2} despite the large raw matrix entries. All constants may depend on fixed gamma,d, not on w.

Now the phase shift D can be removed in the integrated count with o(w) error, while retaining the gamma²D² curvature. For n≤C_1 w, D=O(w^-1/6) on the retained range and the clipped arcsin is uniformly Hölder 1/2, so sum of the phase differences is o(w) (for the removed low sites O(sqrt w) was already allowed). For n>C_1 w choose C_1 large enough that r≤1/4; D also small. On this region ordinary symmetric Taylor expansion yields |f_D(r)-f_0(r)|≤C D² r. Indeed f is even in D, its second D derivative is the difference of two arcsin second derivatives, O(r) in the interior compact range. Sum the bound C n^-2/3 w/n to get O(w^{1/3}), again o(w). This remains valid for the fixed O(eta) relative coefficient and spectral-cutoff bounds of the blocks. Thus only the true unshifted periodic sine fraction remains in the two-term integrated asymptotic,

    N_conn,tail(w)=∫_0∞ (2/pi)
       asin(min(1,sqrt((w²-b x^(4/3))_+)/(√a x))) dx + o(w).

Monotonicity of the unshifted fraction in x gives sum-integral error O(1), and the exact a,b can be reinstated because their relative O(eta) bounds change the asymptotic by O(eta w log w)=o(w). This is a property of the actual ordered operator and the physical B-weight, not just of its classical effective Hamiltonian.

Evaluate the integral by x=w y, y_*=(√a)^-1, T=b^-3/4 w^1/2, analogous to the APSV holonomy calculation but with the *periodic two-window* sin(k) density. Subtract the small-angle term 2/(pi√a y) sqrt(1-(y/T)^(4/3)) for y≥y_*. Dominated convergence for the integrable difference gives its exact lower contribution (2/(pi√a))(1+log2); the remaining upper integral is log(T/y_*)+(3/2)(log2−1)+o(1), as before. Thus

    N_conn,tail(w)
        = alpha_conn w[log(w/beta_conn)-1]+o(w),
    alpha_conn=1/(pi√a),
    beta_conn=b^(3/2)/(32 a).

The proof remains valid on every fixed tail; a connected two-ended representative has two such contributions. The zero-volume exceptional sector can be treated as the single positive tail above. No invalid parity identification between two different operators is made.

## 5. Comparison of the two physical quantizations at the same coefficient normalization

For holonomy quantization with the same physical volume/inverse-volume normalizations and curvature coefficient V^{4/3}, its stride is v→v+4 rather than v→v+2. Relative to the present a,b, its large-tail kinetic symbol is 4a n_h² sin²(theta/2), n_h=v/4, and its curvature coefficient is b_h=2^{4/3} b. Independent actual holonomy count as in the APSV packet gives

    alpha_hol=1/(2pi√a), beta_hol=b_h^(3/2)/(128a)
              = b^(3/2)/(32a)=beta_conn.

So at matched physical parameter convention, the actual connection quantized tail has **twice** the integrated high-frequency density of the holonomy tail, yet the same exact logarithmic scale beta at this two-term order. The distinction derives directly from its two periodic sine windows versus a single holonomy half-angle window. This count is consistent with the original connection effective trajectory's two different alternating bounces, but the spectral density alone is not a proof of quantum alternation or a statement about each local level spacing. It also does not claim exact equality of conventions if comparing different area gaps or inverse-volume choices. The analytic work fixes the identical-parameter comparison and the original operator's positive-sector spectral foundations, which were explicitly not developed in the source.

Finite Lean proves only the normalization, exact algebraic ratio defect, square decomposition structure and cutoff-edge identity. Essential self-adjointness, compactness and two-term integrated spectral proof are separate infinite-dimensional analytical statements.
