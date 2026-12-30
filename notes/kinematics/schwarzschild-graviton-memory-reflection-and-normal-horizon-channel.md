[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical infrared memory through the Schwarzschild graviton barrier: reflected disjoint sector, transmitted normal horizon state

Consider the energy-normalized exterior master fields obtained from the signed Barbero/triad data in the preceding two notes. For one fixed ℓ≥2, either parity, send in a finite-energy smooth compact *news* profile from past null infinity and put no incoming excitation on the past-horizon channel. The initial memory displacement can be non-Fock. At the future horizon its transmitted master-field displacement is nevertheless a genuine finite-occupation coherent Fock state with zero zero-frequency news; the outgoing null-infinity channel retains the non-Fock memory up to a parity-independent unit phase in the fixed tortoise partial-wave basis. This separates the normal horizon sector from the boundary memory without assuming that a zero-frequency graviton tunnels with a finite amplitude. It is linear scattering on the exterior, not a theorem about all horizon charges, incoming past-horizon memory, nonlinear memory production or a quantum-gravity S matrix.

## Actual Regge–Wheeler threshold coefficient

Use the odd radial operator H_− from the parity note, x=r+2M log(r/(2M)−1), and normalized plane waves exp(±ikx). Write ρ=r/(2M) and L=ℓ(ℓ+1). At k=0 the horizon-normalized solution solves

    ρ²(ρ−1)U″+ρ U′−(Lρ−3)U=0,     U(1)=1,

with no logarithmic horizon branch. Writing U=ρ³ y(ρ−1), its coefficients at s=ρ−1 obey (j+1)² a_(j+1)=(ℓ−2−j)(ℓ+3+j)a_j, a_0=1. Thus

    U_ℓ(ρ)=ρ³ sum_(j=0)^(ℓ−2) binom(ℓ−2,j) binom(ℓ+2+j,j)(ρ−1)^j.

It is positive and grows as c x^(ℓ+1) at infinity with c=C_ℓ/(2M)^(ℓ+1), C_ℓ=binom(2ℓ,ℓ−2). Here C_ℓ is a binomial coefficient, not the ADM energy normalization in the geometry notes. In particular U_2=ρ³; there is no normalizable static radiating mode.

Let f_−~exp(−ikx) at the horizon and f_+~exp(+ikx) at infinity. At any fixed finite x, f_−→U_ℓ, and k^ℓ f_+ approaches i^ℓ(2ℓ−1)!! times the decaying zero solution u_d~x^−ℓ at +∞, including first derivatives. For an actual inverse-square Schwarzschild tail one should not assume free zero-energy plane-wave matching. This is precisely the two-region Bessel/zero-energy matching justified in [Donninger, Schlag and Soffer, §§4–6 and especially Lemmas 6.1, 6.3, 6.4](https://arxiv.org/abs/0908.4292) for spin σ=−3 and ℓ≥2. Their normalized outgoing Hankel has large argument exp(iz); its leading small-argument coefficient is i^ℓ(2ℓ−1)!! z^−ℓ as follows from i^(ℓ+1) z h_ℓ^(1)(z). The overlapping solution errors have positive-power relative remainder O(k^δ) for some δ>0, sufficient below; we do not assert a differentiated full Taylor series through the asymptotic logarithms. With W(a,b)=ab′−a′b, the Wronskian W(U_ℓ,u_d)=−(2ℓ+1)c follows from the two static powers.

For incidence from +∞, T f_−=conj(f_+)+R f_+. Therefore T=2ik/W(f_−,f_+) and R=−W(f_−,conj(f_+))/W(f_−,f_+). The threshold values are

    T_ℓ(k)=−2 i^(1−ℓ) (2Mk)^(ℓ+1)/[(2ℓ+1)!! C_ℓ] ·[1+O(k^δ)],
    R_ℓ(k)=(−1)^(ℓ+1)+O(k^δ).

In particular |T_2|²~(4/225)(2Mk)^6. The normalized Schwarzschild Darboux map leaves T invariant and multiplies the right-incidence R by (Ω+ik)/(Ω−ik), which tends to one. Thus both physical parities have the *same* limiting channel behavior. Constant phase conventions for individual incoming and outgoing master harmonics should not be confused with a change of geometric supertranslation charge; this statement uses the specified tortoise plane waves and angular basis.

## Normality and detector consequences

For our field normalization energy on a radiation channel is proportional to ∫₀^∞ |Nhat(k)|² dk, whereas coherent occupation norm is proportional to ∫₀^∞ |Nhat(k)|² dk/k. A smooth compact incoming N with M₀=Nhat(0)≠0 has finite energy but fails the second test. The outgoing horizon channel has Nhat_H=T Nhat. Its low-frequency occupation is finite, and in the convention with the common overall Fock prefactor stripped,

    ∫₀^Λ |Nhat_H(k)|² dk/k
       ~ [4 |M₀|² (2M)^(2ℓ+2)/((2ℓ+2)((2ℓ+1)!! C_ℓ)^2)] Λ^(2ℓ+2).

For ℓ=2 the rational coefficient is 2/675. Away from zero, ordinary one-dimensional unitarity |T|≤1 and the smooth incoming profile give finite occupation and energy. A nonzero finite-frequency normal excitation at the horizon is allowed; absence of its zero-frequency master memory is not absence of absorption or all possible gravitational horizon data.

At future null infinity the reflected news Nhat_I=R Nhat has limiting value (−1)^(ℓ+1) M₀ and hence is non-Fock. More strongly, (R−(−1)^(ℓ+1))Nhat has finite coherent occupation by the positive-power threshold error, so the reflected state is a *normal displacement relative to the corresponding memory sector*, not an additional unidentified infrared singularity. The preceding log-window Weyl probes recover this phase-weighted datum and no horizon memory in the respective null master channels (continuity of the Fourier amplitude at zero suffices for their dilations; exact time compactness of the outgoing wave is not asserted). Coherent displacements factor between black-hole horizon and null-infinity radiative channels for this linear passive scatterer and specified input; there is no Bogoliubov pair production in Schwarzschild Killing frequency in this setup. This is not a claim about the Unruh/Hawking state or evaporation. The ordinary radiative metric relation of the master to Bondi waveforms uses the fixed physical angular reconstruction of [Martel and Poisson](https://arxiv.org/abs/gr-qc/0502028). Restrict to even-parity memory when additional asymptotic matching conditions exclude magnetic-parity endpoints.

**Verification.** ALSchwarzschildSoftChannel.lean checks the Schwarzschild static radial operator's exact polynomial transform, coefficient cancellation for every adjacent step, multiple horizon-normalized terminating instances, the threshold Wronskian power factor and quadrupole prefactors. The physical Jost matching uses the cited primary proof; the full spectral scattering and Fock disjointness are analytical, not Lean kernel results.
