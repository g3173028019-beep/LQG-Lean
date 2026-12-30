[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine three-dimensional vacuum Weyl geometry at a shrinking exact physical-energy window

**What changes.** The flat isotropic dust seed in the preceding pure-state result has strictly positive dust energy; sending its expansion to zero destroys its electric response. Here an entirely different, nonflat-spacetime **vacuum** Cauchy construction gives a nondegenerate limit. On a sequence of genuine original signed material graphs and positive-pressureless-dust approximants the pure states can be supported *exactly* in arbitrarily narrow energy bands [−η,η], and still give an open ten-dimensional family of marked Weyl expectations of nonvanishing size as η→0. Within each graph they have exactly the same full energy distribution, not merely the same spectral band or expectation. This is a scale-ordered semiclassical statement, **not a normalizable zero-energy eigenstate or a vacuum dust clock**.

## 1. Explicit exact genuine nonlinear vacuum data with waves in all three spatial directions

All initial coordinate periods are one. In geometric time units fix CMC trace τ=1 and a homogeneous Kasner background λ=(−2,3,6)/7, which has both trace and squared norm one. Write Σ₀=diag(λ)−I/3, tracefree, divergence-free for the unit flat torus reference metric, with |Σ₀|²=2/3. Use the five TT cosine waves S of [hll-actual-pure-fixed-energy-local-weyl-orbit.md], with the x-, y-, z-directed frequencies n=1,2,3,4,5 and transverse patterns A_x,C_x,A_y,C_y,A_z+C_z. Let Σ=Σ₀+ε S. Its flat divergence and trace vanish exactly. The actual physical vacuum data are

    q=ψ⁴ δ,    K^i_j=δ^i_j/3+ψ⁻⁶ Σ^i_j,
    −8Δψ−|Σ|² ψ⁻⁷+(2/3)ψ⁵=0.

The conformal divergence identity gives ∇_i(ψ⁻⁶Σ^i_j)=ψ⁻⁶∂_iΣ^i_j=0 for symmetric tracefree Σ; it also follows by inserting the Christoffels of q. The spatial scalar curvature is −8ψ⁻⁵Δψ, so the displayed scalar equation is exactly R(q)+(tr K)²−tr K²=0, not a prescribed matter residual. At ε=0, ψ=1, and the linearization in ψ is −8Δ+8, invertible also on the constant mode. The implicit function theorem from H^{s+2} to H^s for s>3/2 gives the unique positive near-1 solution for small |ε|, differentiable analytically in ε; elliptic bootstrapping and analytic elliptic regularity give analytic spatial data. Equivalently use the same IFT in a sufficiently thin Fourier strip where H^s is an algebra and the inverse constant-coefficient elliptic operator is bounded with its two-derivative gain. These data have **no continuous spatial isometry** for ε≠0: a Killing field of ψ⁴δ on a flat conformal torus is a periodic conformal Killing field of δ. For each nonzero Fourier mode ξ the flat conformal Killing symbol ξ_iX_j+ξ_jX_i−(2/3)δ_ij ξ·X=0 forces X=0 in that mode; thus it is a constant translation. It must preserve ψ and K, hence Σ, whose five nonzero distinguishable waves in all three directions force the translation generator to vanish. Vacuum GR gives an actual smooth nonequilibrium 4D development; no plane-wave truncation or Bianchi evolution is used for its finite-time history.

## 2. True vacuum constraint corrections do not collapse the electric or magnetic Weyl rank

Linearize at the Kasner data, *after* solving the full nonlinear constraint. For one wave P cos(kx_a) write s=|k|² and denote the cos coefficient of δψ by u. Differentiating the actual constraint gives

    u=(Σ₀:P)/[4(s+1)],    L=δK^i_j=P−6uΣ₀ .

In the material orthonormal frame the full linear electric coefficient is

    δE = [ L−diag(λ)L−L diag(λ) ]^TF + 2s u (e_a e_aᵀ−I/3).

Indeed δRic^TF=−2(Hess δψ)^TF. The overall conformal orthonormal frame factors cancel for the mixed extrinsic curvature; background intrinsic Ricci is zero. The unperturbed electric tensor may be nonzero, but is identical at every translated point and disappears in the affine differences. For P=C_a, u=0 and δE=λ_a C_a; none of these three coefficients vanishes. For P=A_a let d=λ_b−λ_c. The *exact*, not large-|k|, plus responses on the two diagonal components (xx,yy) have columns

    A_x: (−3(98s+143), −(49s−104)) / [686(s+1)],
    A_y: (−(343w−33), 8(49w−1)) / [343(w+1)],   w=9s.

The first plus harmonic is k=2π and the third is k=6π. Their determinant simplifies exactly to

    −495s / [98(9s+1)] ≠ 0.

The fifth mixed polarization has cross component λ_z C_z, independent of its simultaneous diagonal part. Consequently the five true vacuum electric symbols are linearly independent.

For the magnetic tensor one must not ignore the metric connection variation when curling the anisotropic background K. Put f=2 log ψ so q=e^{2f}δ. At the constant background, the variation of the lower-index covariant derivative, with its first tensor slot lowered from the mixed K, is

    δ(∇_k K_lj)=∂_k L_lj + δΓ^l_kj (λ_j−λ_l),
    δΓ^l_kj=δ^l_k ∂_j δf+δ^l_j ∂_k δf−δ_kj ∂^l δf.

The background derivative vanishes, so the perturbed metric/epsilon frame multipliers add no other term. For the plus wave A_a the symmetrized bc curl, divided by the same signed derivative of its cosine, is

    [(L_b−L_c)+2u(λ_b−λ_c)]/2 = 1−2d u = 1−d²/[2(s+1)].

For cross C_a it is the usual rotated −A_a since u=0. The three real plus coefficients at their own frequencies are (98s+89)/(98(s+1)), (49s+17)/(49(s+1)), and (98s+73)/(98(s+1)) for a=x,y,z respectively (s in each expression denotes that wave's own squared frequency). All are strictly positive. Therefore the true five magnetic coefficients (with the signed nonzero spatial wave number included) are also independent: the first and third span C_x,C_y; the two pure cross waves supply A_x,A_y; the final A_z+C_z supplies a nonzero C_z. Electric remains cosine, magnetic remains sine. The same eleven marked diagonal translations now have full affine rank after the **vacuum** constraints have been solved. The exact nonlinear initial Weyl vectors differ from their linear targets by O(ε²); fix a sufficiently small nonzero ε. Their determinant stays nonzero in the actual vacuum development at a fixed common sufficiently short positive normal proper time T, by continuity. This result is not an extrapolation of dust response computed on an isotropic FLRW background.

## 3. Exact zero-current dust approximation and an operational energy-band statement

To keep an actual physical reference clock in every graph calculation replace the true vacuum K^i_j by K^i_j+cδ^i_j with *constant* c>0. It leaves q fixed, momentum residual exactly zero, and produces the strictly positive exact density

    2κ_Eρ_c=4τ c+6c².

This is uniform initially even though q/K/Weyl vary spatially. The normal Einstein–irrotational-dust initial-value system on a common short time interval approaches the vacuum normal development as c→0. One can use the regular synchronous unit-lapse equations with density transported by ρ√q=constant on each comoving dust line and the local analytic solution on positive q, which has no inverse density at c=0. Fix T within this common interval and below the first caustic. Material Weyl vectors at the eleven marked worldlines tend to those of the vacuum spacetime; the rank margin does not shrink to zero with c. Initial total signed source energy e(c) is up to time convention −ρ_c∫√q, hence O(c) at fixed ε and finite physical volume. Compact vacuum torus has no asymptotic ADM energy at infinity; this is the signed **material Hamiltonian** energy.

For clarity about the energy cut and the quantifiers, choose any η_i↓0. Take c_i small enough that |e(c_i)|<η_i/4. Fix smooth marked metric/curvature probes at resolving spatial/proper-time differences and smearing scales tending to zero slowly, as in the previous actual Weyl packet. Choose odd graph sizes N_i divisible by 11 sufficiently fine that at this c_i (a) each actual classical Gauss-lifted signed source energy e_μ is inside (−η_i/2,η_i/2); (b) the eleven classical probe vectors are close to the chosen evolving physical solution. The earlier regular full signed-source continuum comparison at fixed positive reference density, and the general midpoint holonomy Gauss lifting in `canonical-dust-general-gauss-lift.md`, apply to this analytic data family. One may choose the refinements, regularity margins and packet widths separately for each c_i; no uniform constants as dust positivity shrinks are assumed here.

At that fixed graph take a localized pure gauge-invariant packet ψ_h in the regular common domain. In addition to bounded detector concentration the signed source has

    ||(Hhat−e_μ)ψ_h||→0       (h→0, μ fixed).

This is a local principal-symbol estimate at *initial time*: on the regular compact microlocal patch the signed gravity and true massless scalar source words have smooth symbols; tested on a microlocal coherent state the principal-symbol residual is O_μ(√h). The tails can be chosen Schwartz/microlocally cut off on the nondegenerate patch, with algebraic-core approximants in the signed graph norm as used in the source propagation. No global positive lower bound or essential-self-adjointness assumption is used; use the translation-compatible full extension. Let Q_i=1_[−η_i,η_i](Hhat). By the spectral theorem

    ||(1−Q_i)ψ_h|| ≤ 2||(Hhat−e_μ)ψ_h||/η_i.

At fixed i choose h small and put φ_i=Q_iψ_h/||Q_iψ_h||. Approximation in Hilbert norm is arbitrarily good, even after testing the finite list of bounded probe matrices on that graph (choose h AFTER their finite norms and η_i are fixed). The exact pure state φ_i, all its translates U^jφ_i and all chirps V(f)φ_i have exact support in [−η_i,η_i]; all V(f)φ_i have the same entire measure *within* that window by exact strong commutation. A spectral cut, not a claim about a probability merely near the window, is essential here.

For each bounded marked Weyl probe at T the eleven-by-eleven branch table of the cut packets can be made arbitrarily close to the diagonal target. This follows by (i) graph packet concentration and branch orthogonality from the preceding actual packet; (ii) the norm estimate for the cut and boundedness of each probe; (iii) convergence of the target branch table to its vacuum value. There are just ten finite matrices. Their entries therefore converge along suitable choices of h_i to the eleven vacuum branch vectors with off-diagonal entries zero. The chirp coefficients c_j(f) are independent of all i and have uniformly bounded first and second derivatives. Hence the *exact pure-state* maps to the ten expectations converge in C² on a small phase ball to the diagonal vacuum-target map. Its derivative at f=0 on mean-zero phases is invertible by the earlier exact Gauss chirp multiplier and the actual vacuum affine rank proved above. The quantitative inverse function theorem (or contraction with the inverse limiting derivative on a sufficiently small ball) gives a **common nonzero ball** around the limiting mean of the eleven vacuum tensors inside the image for all sufficiently large i. It is possible to target a chosen fixed ten-component mean in this ball at every sufficiently late i, not just obtain tiny open sets whose diameter vanishes with η_i.

**Interpret what was and was not proved.** The limit concerns local four-dimensional vacuum curvature and a vanishing signed physical-energy window in a semiclassical resolving sequence. h_i must be chosen small relative to the window and source errors; one cannot freeze h at one microscopic geometry while shrinking η and infer this result. Geometric time is the regular limit of positive comoving-dust clocks, not an observable constructed from absent exact vacuum dust. Balanced pure superpositions need not have sharp Weyl values. No full normalizable zero-energy kernel, full physical Hamiltonian constraint solving, unscaled fixed-Planck continuum, or detector commutativity is claimed. `HLLActualVacuumWeylSpectralWindow.lean` checks the exact Kasner, conformal mass, trace-shift, cross/plus and undegenerated frequency-minor arithmetic. The conformal constraint IFT, actual spectral localization and finite-time continuation are analytic arguments, using the earlier signed-source bridge rather than claiming a new machine proof of general Einstein well-posedness.
