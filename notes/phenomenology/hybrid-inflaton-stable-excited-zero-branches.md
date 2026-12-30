[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True normalized leading hybrid inflaton stable spectral sector: exact regular excited zero branches and their accumulation at the real instability boundary

The actual uncompressed massive background coefficient a has whole real essential spectrum by the synchronized source Airy preparation. Its normalized leading UV-renormalized operator is the direct integral of genuine Fock fibres over a. We established a regular radial zero channel on the unstable coefficient region, and a distinct quartic or quadratic stable vacuum zero threshold (depending on the finite subtraction convention). Here characterize the actual **stable leading operator spectral set**, and construct its many genuine *regular excited* zero-shell channels inside rather than beyond the stability boundary. The construction uses the physically balanced actual lowest spatial frequencies and determines the accumulation/jacobian law at the boundary. It does not resolve the whole renormalized constraint with noncommuting terms.

## 1. Actual stable spectrum and reducing finite-excitation sections

Let w=w_min=2π be the smallest nonzero true real torus mode frequency in the source's dimensionless convention, ξ the actual background a spectral value, and ξ_c=w²/2. In the stable region |ξ|<ξ_c all oscillator frequencies
```
Ω_m(ξ)=√(w_m²−4ξ²/w_m²)>0
```
are real. The exact complete ξ-dependent high squeeze with finite-mode extension diagonalizes the self-adjoint true leading source into stable diagonal oscillator energies and the ground energy e(ξ) (either e_4 with all scalar subtractions or e_2 with the stated finite low-mode terms not subtracted). On every compact interval inside this stable region, controlled squeeze is a measurable unitary field, with strong continuity, uniform square-summable tail and the correct original sine/cos translation action.

The ground energy e is continuous and even on the closed stable endpoint |ξ|≤ξ_c, with one-sided endpoint value e_c=e(ξ_c)<0. Indeed the finitely many lowest modes have softening frequency continuously reaching zero; the high-mode corrected shift series is uniformly absolutely convergent up to ξ_c. For e_4 every nonzero summand is negative away from ξ=0 by its exact rationalized shift, and finite extra low-mode no-subtraction terms are nonpositive. Strict decrease for 0<ξ<ξ_c was proved earlier.

The actual lowest spatial lattice representatives have three sine/cos pairs, associated to the three coordinate axes. In ordinary momentum basis a torus translation multiplies the ± wavevector annihilators by inverse phases. The actual stable squeeze of two equal real sine/cos oscillators preserves this rotation and the corresponding balanced pair charges. In the subspace with excitations only in those three lowest ±axis pairs (everything else in the true stable squeezed vacuum), total zero momentum requires equal occupation on the two partners of each independent axis. Thus for triple N_i≥0, N=N_1+N_2+N_3, the actual normalized squeezed occupation section has exact leading energy
```
E_N(ξ)=e(ξ)+2N Ω(ξ), Ω=√(w²−4ξ²/w²).
```
There are d_N=binom(N+2,2) orthogonal such sections including multiplicity in those three lowest pairs (this is a statement about this selected occupation family, not that other higher-frequency occupation branches never coincide in energy). For each finite such triple the isometry of the actual background spectral band into the true ξ-controlled full Fock source via its section intertwines D_lead with multiplication by E_N(a). The original background multiplicity is unrestricted; this is a reducing source subspace, not a classical coefficient approximation.

All stable fibre energies are ≥e(ξ)≥e_c, since all Ω_m>0. Conversely, E_0 continuously spans (e_c,0] as ξ rises to ξ_c, and E_N for N≥1 is continuous strictly decreasing on (0,ξ_c), with E_N(0)=2Nw and endpoint limit e_c. For any intermediate ξ the actual a spectrum fills the entire real line by the true source Airy theorem, so every neighborhood of ξ carries nonzero actual spectral projection. Via the aforementioned exact reducing branch, its energy E_N(ξ) is in the spectrum of the original stable-leading operator (choose true a-supported packets in shrinking neighborhoods). Closure includes e_c; N can be arbitrarily large. Consequently the actual true stable sector (background projection |a|<ξ_c) has exactly
```
σ(D_lead restricted to stable sector)=[e_c,∞).
```
This is the real spectral set; no claim of AC type for all its fixed source probes is made. The earlier unstable sector has genuine absolute continuity on its appropriate selected balanced pair region, not needed for this stable spectral set.

## 2. Nonvacuum exact simple zero shells in the stable region

Every N≥1 starts at strictly positive E_N(0)=2Nw and ends at negative e_c, and its derivative for 0<ξ<ξ_c is strictly negative:
```
E_N'(ξ)=e'(ξ)+2N Ω'(ξ), Ω'(ξ)=−4ξ/(w² Ω(ξ)).
```
Thus exactly one ξ_N∈(0,ξ_c) has E_N(ξ_N)=0, with genuine simple roots ±ξ_N and nonzero derivative magnitude. Unlike the dressed ground branch's quartic/quadratic endpoint density, fixed N excitation gives a regular interior zero root even though no oscillator is unstable. No choice of a hypothetical fixed background parameter is needed: actual a-spectrum has support in every neighborhood of each true ξ_N, with the genuine Airy prepared regular spectral density around arbitrary ξ.

More precisely take the original background prepared probes I_L f,I_L g from the proven Airy source comparison, so that the reference a pairing density ρ_a is continuous near both ±ξ_N. Cut off the actual background a within compact neighborhoods of these roots entirely inside stability, and use any of the exact occupied branch isometries V_N described above. For fixed normalized spectral window r_ε the true spectral pairing of these original leading probes is the actual a pairing with multiplier r_ε(E_N(a)) and the background cutoffs. Use true strong resolvent preparation comparison with fixed window first, then the elementary regular-root change of variables. The resulting exact positive regular zero pairing is
```
ρ_prepared,N(0)
  = [ρ_a(ξ_N)+ρ_a(−ξ_N)] / |E_N'(ξ_N)|
```
when the chosen cutoff is one at both roots (one may select either branch separately). Its value agrees for the original normalized sharp/Abel/Gaussian windows and is nonzero for suitable actual prepared probes; no quartic threshold rescaling is needed here. For multiple different N or different balanced triple occupations, source sectors are fibrewise orthogonal, so their physical prepared regular pairings add with the corresponding genuine background multiplicity amplitudes. This is a statement of real spectral support and a prepared-channel ordinary density, not of unproved fixed-source AC density of a near each ξ_N. The chosen high-volume/occupation source preparation is used exactly as in that theorem.

## 3. Sharp genuine accumulation of zero branches at the stable boundary

As N grows, ξ_N strictly increases: at the root for N+1 the previous E_N is negative, and E_N decreases. For any fixed ξ strictly inside stability, Ω(ξ)>0 and E_N(ξ) grows linearly with N, so ξ_N→ξ_c. Put c=−e_c>0. At the exact roots,
```
2N Ω(ξ_N)=−e(ξ_N)→c.
```
The exact critical frequency identity with Δ_N=ξ_c−ξ_N is
```
Ω(ξ_N)²=4Δ_N−4Δ_N²/w².
```
Consequently the root accumulation law is
```
ξ_c−ξ_N ~ c²/(16 N²).
```
The derivative asymptotic is also sharp. At positive critical endpoint Ω'~−2/Ω. Each of the finitely many soft lowest modes contributes e_m'(ξ)=Ω_m'(ξ)/2 plus the finite counterterm derivative, which is O(1/Ω). All higher modes have frequencies bounded away from zero on this closed endpoint interval, and the corrected derivative tail is uniformly summable; thus e'(ξ_N)=O(N). The actual root derivative is dominated by its high occupation contribution:
```
E_N'(ξ_N) ~ −8 N²/c,
|E_N'(ξ_N)|^-1 ~ c/(8 N²).
```
This quantifies the genuine physical spectral Jacobian for each occupied zero branch, not a numerical scan of near-threshold frequencies. Within the actual three-axis lowest-mode balanced family d_N~N²/2, so d_N/|E_N'|→c/16 at **one** root. This describes the density-weighted growth of distinct orthogonal regular zero channels approaching the instability edge. It does not assign a normalized physical state with equal amplitude in all growing degeneracies, nor assert a total trace of the density is a finite physical observable (a physical state still needs square-summable weighted branch amplitudes).

## Scope

The original normalized leading self-adjoint operator's stable sector now has exact spectral set [e_c,∞), a dressed-vacuum endpoint threshold with its previously established normalization, and infinitely many genuinely regular prepared positive excited zero channels accumulating on the stable boundary with explicit rates. These are actual full-background spectral sections with full stable Fock diagonalization and source-balanced occupations, not a finite-background oscillator toy. They distinguish physically different zero sectors of the true leading source, and are consistent with the actual fixed-probe absolute continuity of a separate unstable balanced radial sector. The full noncommuting renormalized constraint may mix them; no fixed-probe AC assertion for the stable arbitrary a-spectrum, full interacting dynamics, or selected global densitization equivalence follows. Lean checks finite critical-root frequency, accumulation and spectral Jacobian coefficient identities; actual reducing spectra, regular-root preparation and asymptotics are analytical.
