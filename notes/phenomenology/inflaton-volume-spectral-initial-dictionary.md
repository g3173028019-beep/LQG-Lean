[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact original massive inflaton: undensitized AC spectral channels obey the true volume-initial-data recurrence, with smooth scalar slices

Use the actual unique self-adjoint undensitized homogeneous source C and the fixed-vector physical AC wave isometries W_± proved in inflaton-undensitized-physical-wave-channel.md, together with the true densitized volume-initial-data recurrence and two-slice graph domains. Here establish a precise initial-volume dictionary on the wave spectral bundles via the source spectral theorem. It applies almost everywhere in energy, including all scalar oscillator levels near zero; we explain exactly the remaining pointwise regularity issue at the zero constraint. This is a connection of genuine source domains and actual physical spectral modes, not a declaration that two different rigging constructions are already equal.

## 1. The whole exact source has a cyclic initial scalar-volume slice

Write C=C_und in the earlier normalized lapse notation (the literal source operator is 8πG_N times C), on ⊕_(n≥1) L²(φ). Let E_n be coordinate extraction and J_n=E_n* the isometric insertion. The original exact row is
```
(C ψ)_n = t_n ψ_(n+1)+ t_(n-1) ψ_(n-1)+O_n ψ_n,
t_n=a α_n√(B_n B_(n+1))>0, t_0=0,
O_n=B_n(πφ²+m_scalar² V_n² φ²)−2a n² B_n.
```
All off-diagonal entries are scalar identity maps; O_n is the true scalar harmonic oscillator plus scalar shift on its natural graph domain. Let K be the smallest reducing subspace of actual C containing J_1 L². For f Schwartz, J_1 f∈D(C), C J_1 f∈K, and
C J_1 f=J_1 O_1 f+t_1 J_2 f. Since J_1 O_1f∈K and t_1≠0, J_2 f∈K. Induct on n, using O_n Schwartz-preserving and t_n≠0. K contains every finite-volume Schwartz vector and hence is the entire original Hilbert space. Thus the spectral resolution of the true original self-adjoint massive constraint is cyclic over the initial scalar Hilbert fibre, even though no single scalar vector is assumed cyclic.

In particular projecting this generating subspace to either exact reducing wave range W_± preserves spectral cyclicity of its reference channel. Let q_h(E) be the energy-representative of W_±* J_1 h below; its spectral multiplication algebra with all h generates the entire channel. No choice of unphysical scalar eigenstate or instantaneous time clock is made.

## 2. Exact local scalar smoothing on every finite constraint-energy band

Let P_I=1_I(C) with any compact true constraint-energy band. We claim for every fixed n and every integer k≥0,
```
E_n P_I:H_total → H_osc^(2k)
```
is bounded, where H_osc^s is the standard scalar oscillator graph Sobolev scale in φ. Since n fixed, its equivalent scale is also that of O_n shifted by a real d_n so O_n+d_n≥1. At k=0 this is bounded trivially. The true row holds on D(C): if f∈D(C), test C against J_n Schwartz, use bounded neighboring shift maps and self-adjoint O_n to conclude E_n f∈D(O_n) with the actual row identity. Thus for energy-band vectors,
```
(O_n+d_n) E_n P_I
 = E_n P_I C P_I −t_n E_(n+1)P_I −t_(n-1) E_(n-1)P_I + d_n E_n P_I.
```
If all local maps E_j P_I are bounded into H_osc^(2k), then the right side is so by bounded C P_I and the fixed scalar shifts. The inverse of O_n+d_n raises scalar oscillator order by two in these scales, as proved by its fixed harmonic dilation graph equivalence. This gives the induction for all n. Hence an actual finite-energy-band state has smooth, rapidly decaying scalar dependence at **every fixed volume**, though no estimate uniform in n or claim of total scalar smoothness across all volumes follows.

These maps are not merely bounded but Hilbert–Schmidt into any desired fixed scalar graph space: compose the just-proved stronger map into H_osc^(2k+2j) with the compact oscillator embedding into H_osc^(2k), whose singular numbers are O((1+l)^-j), j≥1. Indeed for j≥2 the embedding is trace class. Thus every local energy-band volume readout is a true smoothing compact map even with the full original noncompact scalar Schrödinger sector. This smoothing is a genuine consequence of the source local harmonic row, not an imposed perturbation cutoff.

## 3. Exact energy-resolved scalar volume dictionary on the actual wave channels

Fix a compact energy interval I around zero lying below the lowest scalar oscillator E_0=m_scalar>0. The actual W_± isometries intertwine C with the comparison E=E_k−c p²/4 on p<0 or p>0. By changing p to E on the appropriate sign branch in each k, use the reference energy representation
```
F_±: P_I^ref H_ref → L²(I,dE;ell²(k≥0)),
(F_± u)_k(E)= uhat_k(p_k(E))/√|J_k'(p_k(E))|,
p_k(E)=∓2√((E_k−E)/c).
```
All levels are available on this I. The sign ± labels the corresponding W wave orientation. F_± is unitary by exact change of variables and diagonal scalar harmonic multiplicity. Write W=W_± F_±^-1 from this energy bundle into the actual source; it is an isometry and C W=W E, spectral multiplication. Define actual local scalar-wave maps L_n=E_n W from L²(I;ell²) to H_osc^(2k). By §2 they are Hilbert–Schmidt for every k. The Hilbert–Schmidt integral-kernel theorem for separable Hilbert spaces gives
```
L_n u=∫_I κ_n(E) u(E) dE,
κ_n∈L²(I;HS(ell²,H_osc^(2k))).
```
For fixed n select a measurable version consistent over all integer k, since each stronger graph-space representation agrees with the weaker one as an L² kernel (uniqueness of the Hilbert–Schmidt representation). By countability, for almost every E and all n the kernel maps the channel fibre ell² into the full intersection of oscillator powers, hence into Schwartz, with an operator bound in every fixed graph norm. This is a precise actual energy-resolved smooth scalar wavefunction on each original volume slice, including infinite oscillator multiplicity.

The true exact C row from §2 and W's intertwining give, by uniqueness of the kernels in the appropriate stronger scalar space,
```
t_n κ_(n+1)(E) = (E−O_n) κ_n(E)−t_(n-1)κ_(n-1)(E)
```
for almost every E simultaneously for all n. Thus for each of those energies every scalar fibre vector v∈ell² yields actual source distributional volume solution with slices κ_n(E)v, all Schwartz. The complex spectral measure and the exact quantum scalar shifts, not a fixed classical scalar ansatz, enter the dictionary. Multiplication by B_n^(1/2) on each volume maps these undensitized generalized solutions into the corresponding true densitized spectral equation C_dens Ψ=E B^-1 Ψ (up to the consistent overall scalar normalization), so at zero the algebraic recurrence would reduce exactly to the original initial-data one. This establishes the recurrence connection for the band modes without claiming energy-zero point evaluation yet.

## 4. The true initial-volume dictionary has no fibre kernel almost everywhere

The initial κ_1(E) is injective for almost every E in this wave channel. To see this, L_1*=W*J_1, so the fibre amplitudes of its adjoint are κ_1(E)^*. If a positive-measure set admitted nonzero ker κ_1(E), the measurable orthogonal projection onto that kernel can be formed as the strong limit of (1+j κ_1(E)^*κ_1(E))^-1. Choose a fixed countable-basis vector yielding a nonzero projection on a positive-measure subset, restricting to a subset of finite measure; This gives nonzero u(E)∈L²(I;ell²) in the kernel a.e. Its image Wu is orthogonal to J_1 h even after any bounded source energy multiplier, by the integral identity and intertwining. But §1 proves these generating vectors are cyclic for C, including the restriction to the actual W range. Contradiction. Hence κ_1(E) is a genuinely injective smooth scalar realization of the wave spectral fibre for almost every E; all later data are determined by the actual recurrence.

Since κ_1(E) is Hilbert–Schmidt (indeed smooth-valued), this is not an equivalence with the unweighted L² norm of initial scalar data. The spectral-fibre physical norm ell² pulls back to its range of actual initial scalar wavefunctions, with inverse typically unbounded for the infinitely many oscillator levels. This distinction helps explain why the source initial-volume norm and the undensitized spectral group-averaging norm cannot be equated by simply evaluating a physical spectral mode at minimum volume.

For continuity energies the corresponding two-slice graph dictionary inherits injectivity. Indeed any adjacent pair κ_n(E)v and κ_(n+1)(E)v equal zero implies the initial κ_1(E)v=0 by the exact backwards row and nonzero t coefficients, so v=0 a.e. on the selected channels. Their Hilbert-space pair map S_n(E):ell²→H_φ⊕H_φ is bounded injective compact. Its positive polar isometry extends to a unitary between the fibre and the closure of the true scalar pair range (injectivity ensures the initial space of the polar partial isometry is all ell²). Compression of ordinary pair coordinate/momentum PVMs through this isometry yields positive normalized fibre readouts exactly like the previous volume-pair construction, but with the spectral-channel physical norm. This gives two independently explicit physical norm/readout constructions at regular spectral energies rather than equating them by fiat.

## 5. Exact remaining pointwise zero-energy interface

The fixed original W probes of the preceding packet already have ordinary positive raw zero density because their reference amplitudes are smooth. Here κ_n(E) is only proved L² in E, in arbitrarily strong scalar graph norms. Thus for almost every Lebesgue point E0 of all these kernels and smooth compact spectral amplitude h(E), the usual normalized spectral filters (sharp average, and standard dominated local approximate identities) satisfy the strong scalar local limit
```
E_n r_ε(C−E0) W h
   = ∫ κ_n(E) r_ε(E−E0) h(E) dE
   → κ_n(E0) h(E0)
```
simultaneously on finite sets of original volumes and in their scalar Sobolev/Schwartz seminorms. This supplies actual energy-resolved volume mode wavefunctions and their precise initial data from genuine spectral filters. It does **not** prove that the special constraint energy E0=0 is such a continuity point for every κ_n merely from its L² property. The raw zero-shell physical pairing itself is already proven for W smooth probes by their exact spectral measure, but identification of its fixed initial-volume evaluation with a unique original scalar function and equality to the densitized initial L² norm require precisely that extra pointwise spectral regularity and measure comparison. We do not infer it from a.e. density. Likewise no completeness of W ranges or statement about other original spectral components is made.

## Scope

This establishes exact cyclic initial-volume generation of the whole source symmetric closure, strong scalar smoothing of all true finite-energy-band local slices, and an injective physical scalar volume dictionary for each proved AC reference channel almost everywhere in energy, with actual recurrence, stable physical norm distinction and positive pair readouts. It is a concrete bridge toward the remaining exact E=0 volume-initial-data versus lapse-rigging interface, and does not bypass the unproved pointwise condition or the full inhomogeneous UV constraint interface.

Lean boundary: InflatonVolumeSpectralInitialDictionary.lean checks the exact source spectral row, backwards and initial cyclic reconstruction, third-factor densitization and pair positivity. Actual block graph smoothing, spectral kernels, injectivity and fibre readouts are analytic proofs.
