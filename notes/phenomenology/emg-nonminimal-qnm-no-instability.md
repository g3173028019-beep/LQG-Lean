[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact no-growing-mode theorem for the published EMG nonminimal scalar model; a WKB crossing does not trigger white-hole emission

## Primary sources and precise claim

* Bojowald, Duque, Shankaranarayanan, *Scalar quasinormal modes in emergent modified gravity*, Phys. Rev. D **111**, 024051 (21 January 2025), doi:[10.1103/PhysRevD.111.024051](https://doi.org/10.1103/PhysRevD.111.024051), [accepted arXiv:2410.17501v2](https://arxiv.org/pdf/2410.17501v2), dated 20 Dec 2024 (its record explicitly identifies the version accepted by PRD; equations checked in its actual PDF as well as HTML). Its publisher issue/index and abstract confirm the publication and opposite-sign imaginary-frequency claim. Its full publisher PDF was not accessible here; the accepted PDF supplies the equations below. Primary locations: equations (46)–(60), (62)–(66), (72)–(77), Fig. 11(a), IV.3, V, Appendix B.1.
* Belfaqih, Bojowald, Brahma, Duque, *Hawking Evaporation and the Fate of Black Holes in Loop Quantum Gravity*, Phys. Rev. Lett. **135**, 161501 (17 October 2025 issue), doi:[10.1103/t6q4-4l77](https://doi.org/10.1103/t6q4-4l77), actual [published PDF p.5](https://journals.aps.org/prl/pdf/10.1103/t6q4-4l77#page=5) and [published supplement p.5](https://journals.aps.org/prl/supplemental/10.1103/t6q4-4l77/sm.pdf#page=5). Their main text p.5 explicitly cites PRD 111 024051 as reference 18 and uses its scalar QNM critical mass M_c≈0.57√Δ as the gravitational instability initiating white-hole emission; the supplemental Figure 2 repeats the crossing and gives the same mass. Their causal conclusion uses M_r<M_c<M_f. No independent nonperturbative white-hole trigger is established by the cited test-mode WKB calculation.
* Later detailed [arXiv:2602.11828v1](https://arxiv.org/html/2602.11828v1), Eqs. (64)–(69), §6.4 and §7, repeats the same scalar wave system and critical mass claim.

The precise mathematical claim tested is the proposed continuous crossing of Im ω_00 through zero at Δ/(2M)²≈0.77142 with Re ω_00>0 and a resulting exponentially growing near-horizon scalar mode, computed in the static vacuum exterior using third-order WKB. We derive that **no such growing mode with genuine future horizon/infinity radiation boundary conditions exists at any positive M in either of their specified static exterior nonminimal scalar models**. In fact there is also no nonzero real-frequency mode satisfying both radiation conditions, and no nontrivial bounded zero-frequency mode. The result excludes this proposed linear scalar trigger in its own Hamiltonian and is independent of whether the approximate WKB curve was printed from the erroneous transformed potential or its explicit separately printed expression. It does not rule out nonlinear matter interactions, different quantum theories, interior instabilities, modified boundary conditions or an actual full dynamical black-to-white transition. We do not claim that every numerical damped QNM or every other result in these papers is false.

## 1. Original canonical Hamiltonian and correct tortoise variable

Use areal coordinate r in the source's positive-mass exterior r>b=2M, background lapse N=√f (zero shift), f=1−b/r and β=χ²(1+λ(r)² f), χ=(1+λ_∞²)^(-1/2)>0. The actual metric Eq. (31) is ds_metric²=−f dt²+dr²/(βf)+r²dΩ². Its exact tortoise coordinate s=x* is defined by Eq. (33):
    ds/dr=1/(f√β), dr/ds=g=f√β .
For decreasing λ=√Δ/r, χ=1, β=1+Δ f/r². For constant λ=λbar finite, β=1−x_λ/r, with 0≤x_λ<b and β(b)=χ²>0. In both cases, the physical exterior covers s∈R, future black-hole horizon at s→−∞, spatial infinity at s→+∞.

Start not from a chosen effective potential but the original quadratic nonminimal matter Hamiltonian. PRD accepted Eq. (46) has positive P_φ² and (φ')² coefficients in the exterior when χ>0, and Eqs. (47)–(48) explicitly give, for ℓ harmonic and L=ℓ(ℓ+1)≥0,
    φ_t=χ^(-1) β f P_φ/r²,
    (P_φ)_t=χ[(r² f φ_r)_r−L φ].
The angular effective potential is their Eq. (8), V_eff=L φ²/(2r²). These are the Hamilton equations of the actual positive test-field Hamiltonian (up to Fourier harmonic normalization)
    H_scalar=(1/2)∫_b^∞ [χ^(-1) β f |P_φ|²/r²+χ r² f |φ_r|²+χ L |φ|²] dr .
In particular the time-translation energy is positive for every r>b. This is independent of whether the emergent metric minimal Klein–Gordon stress-energy is the correct nonminimal stress; it is the canonical Hamiltonian from which the primary equations are derived. Elimination of P_φ yields exactly the original Eq. (50), equivalent to
    −r²/(β f) φ_tt+(r² f φ_r)_r−L φ=0.
For time Fourier convention φ=e^(−iωt)u(r)/r (their Eq. (52)), this produces their Eq. (53),
    β f² u_rr+β f f_r u_r+(ω²−V_l)u=0,
    V_l=β f [L/r²+b/r³] >0 .
Thus positivity can already be seen directly in radial divergence form after division by β f:
    (f u_r)_r +(ω²/(β f)−L/r²−b/r³)u=0 .
This also derives from the later paper Eq. (64) and published supplement's canonical nonminimal equations, not an alteration of their coupling. The published PRL supplement defines its conserved radial current (36) proportional to i f r²(φ*φ_r−φφ*_r); in u coordinates this is proportional to iβ^(-1/2)(u*u_s−uu*_s). It independently identifies the same positive radial weight that follows below.

## 2. Exact coordinate conversion, all source potential alternatives and explicit formula discrepancies

Calculate with g=f√β:
    β f² u_rr = u_ss−g_r u_s ,
    β f f_r u_r = √β f_r u_s,
    −g_r+√β f_r = −f β_r/(2√β)=−(1/2)(ln β)_s .
Hence the actual tortoise equation is
    u_ss+2ζ_c u_s+(ω²−V_l)u=0,
    ζ_c=−(1/4)(ln β)_s .
The primary Eq. (54)/(56) instead prints ζ_p=−f β_r/(2√β)=−(1/2)(lnβ)_s, twice ζ_c; the coefficient 2ζ_p is therefore twice the actual radial-first-derivative term. This is a coordinate-conversion discrepancy independent of the numerical values. The accepted PDF and later Eq. (66)/(68), as well as published PRL supplement Eq. (21)/(23), show the same factor. The actual first derivative is a spatial derivative, not a time damping or negative energy coefficient.

For any real ζ(s), substitute u=Z S with Z'/Z=−ζ:
    u_ss+2ζu_s = Z[S_ss−(ζ²+ζ_s)S].
Thus the correct Schrödinger potential for this substitution is V_l+ζ² **+ζ_s**, not the minus derivative printed in Eq. (60). The physical transformation, normalized at infinity, is
    Z_c=β^(1/4), S=β^(-1/4)u,
    U_c=V_l+ζ_c²+ζ_c,s .
Source Eq. (70)/(76) and PRL supplement Eq. (42) use Z_p=√β instead. For decreasing case both Z_c and Z_p tend to 1 at both ends; for constant finite λbar the correct horizon limit is χ^(1/2), printed horizon limit χ. Neither changes exponential boundary behavior. The factors remain bounded and bounded away from zero for every fixed finite physical parameter. At decreasing λ, exact global 1≤β≤1+Δ/(27M²); at constant λ, χ²≤β≤1.

A third explicit discrepancy can be checked without any differential algebra software. For decreasing λ let
    A(r)=Δ f/r³ (1−3M/r).
Then printed ζ_p=A/√β and β_r=−2A/f, so
    ζ_p,s = f A_r+ζ_p²,
    f A_r=Δ f/r⁴ (−3+20M/r−30M²/r²).
This agrees with their Eq. (74). Thus their own printed Eq. (60), considered separately as a definition of an alternative potential U_60, gives
    U_60=V_l−f A_r
         = f/r² [L+2M/r +(Δ/r²)(3+L(1−2M/r)−18M/r+26M²/r²)] .
The accepted PDF's separate Eq. (75) omits the −18M/r term, giving
    U_75=U_60+18M Δ f/r⁵ .
Its bracket is strictly positive for r>b (including ℓ=0). We do not presume these print discrepancies reveal exactly what was implemented. The independent single-point WKB computation in §5 diagnoses which explicit expression reproduces the claimed threshold.

The actual Hamiltonian potential is instead
    U_c=V_l+(3/4)ζ_p² + (1/2) f A_r
for decreasing λ. This follows from ζ_c=ζ_p/2 and the above ζ_p derivative identity. The equation and potential discrepancies should not be conflated with the stronger exact spectral obstruction: even if one took *any* of these alternative printed radial systems or potentials as a separate model, they do not support the asserted growing mode under the stated radiation conditions, as shown next.

## 3. Positive operator, true horizon/infinity conditions, no upper-half-plane/real/zero-frequency modes

The actual tortoise equation is in divergence form
    −(w u_s)_s+w V_l u=ω² w u,
    w=β^(-1/2)>0, w_s/w=2ζ_c.
At the decreasing-model horizon/infinity w→1 and at the constant-model endpoints w→χ^(-1),1 respectively. These are finite positive constants for every fixed M>0 and finite λbar; the weights are globally bounded above and below as noted above. Both choices have g~(χ/b)(r−b) near horizon, s~(b/χ)ln(r−b)→−∞, and at infinity g→1, s=r+O(ln r)→+∞. β_s/β decays exponentially at the horizon and as O(r^-2) or faster at infinity. ζ_s derivatives likewise decay, and V_l is positive, exponentially decaying at the horizon, O(r^-2) at infinity (O(r^-3) for ℓ=0). The transformed potentials are smooth bounded and L¹(ds) on R. Thus they have the usual exact two-wave asymptotics for real ω≠0 and exponentially split solutions for complex ω away from the real axis. They are not singular boundary-coordinate weights.

For compactly supported smooth modes,
    ∫_R w u* [−w^(-1)(w u_s)_s+V_lu] ds
       =∫_R w (|u_s|²+V_l|u|²) ds≥0 .
Equivalently in S variables on L²(ds), the operator is
    H_c = −∂_s²+V_l+ζ_c²+ζ_c,s
        = (∂_s+ζ_c)(−∂_s+ζ_c)+V_l
        = Q†Q+V_l, Q=−∂_s+ζ_c .
Here ∂_s†=−∂_s; equality holds first on compactly supported core and then its standard positive form closure. Since the smooth bounded real potential is a bounded multiplication perturbation of −∂², this is the usual self-adjoint whole-line operator with domain H² and positive form. No unstated reflecting wall or artificial regularity condition is introduced.

Now fix source convention e^(−iωt). Physical future-ingoing horizon (advanced t+s) and future-outgoing infinity (retarded t−s) are *precisely* the PRD Eqs. (62)–(63):
    S∼A_H e^(−iωs) as s→−∞,
    S∼A_∞ e^(+iωs) as s→+∞.
The same radiation conditions apply to u, since Z_c and Z_p tend to finite nonzero constants. For Im ω>0 these two prescribed radial waves both decay exponentially at their respective endpoints; their derivatives do as well by the regular short-range ODE. A nontrivial such mode is square integrable in s and in the equivalent original weight; its boundary terms vanish. Integrating the ODE gives
    ω² ∫ w|u|² ds = ∫ w(|u_s|²+V_l|u|²) ds .
The right hand side is real nonnegative and the norm on the left is positive. Write ω=a+i c, c>0. Imaginary part forces 2ac=0, so a=0; then ω²=−c²<0, contradiction. Therefore **no growing QNM exists, including pure-imaginary growing ones.** A purported exponentially growing mode that does not satisfy outgoing boundary conditions and instead is spatially divergent cannot be inferred as a physical instability of this finite-energy exterior problem.

For real nonzero ω, the conserved flux is
    j=w Im(u* u_s).
At horizon it is −ω w_- |A_H|², while at infinity it is +ω w_+ |A_∞|². They have opposite signs for either sign of real ω; equality is impossible for nonzero pure-radiation solution. A vanished radiation amplitude at one end together with no opposite wave implies the solution is zero by standard uniqueness of short-range Jost bases. Hence exact QNMs cannot cross the real axis with nonzero real part. At ω=0, in place of ambiguous zero-frequency radiation phase, any bounded stationary radial mode would have (w u_s)_s=w V_l u with w V_l integrable. Therefore w u_s has finite limits, and bounded u with finite positive endpoint w forces both limits to be zero. Integration by parts on finite intervals and passage to infinite endpoints yields ∫ w(|u_s|²+V_l |u|²)=0, forcing u=0 as V_l>0 throughout the exterior. This excludes a bounded zero-energy threshold resonance of this radial variable as well. The constant physical scalar φ at ℓ=0 corresponds to u=rφ, unbounded at infinity and not a QNM threshold state.

To check every printed alternative explicitly:
* Treat the printed Eq. (54)/(56) with 2ζ_p rather than 2ζ_c as an independent wave model. It is still in positive divergence form, now with w_p=exp(2∫ζ_p)=β^-1, bounded and positive with endpoint limits. The same energy/flux/zero-mode arguments apply.
* Treat printed Eq. (60) as the potential with the wrong derivative sign. Then its exact operator is H_60=(−∂_s+ζ_p)(∂_s+ζ_p)+V_l, again manifestly nonnegative, with ζ_p→0 at endpoints. The same integrated argument applies to S, including bounded zero-frequency solutions using the square factorization and vanishing boundary term.
* Treat the separately printed decreasing Eq. (75) as the model. Its potential is strictly positive pointwise, so all conclusions follow immediately. It additionally equals H_60 plus the positive 18MΔ f/r⁵.
Thus even if a typographical convention or a different implementation of their listed potential were defended, **none** of these three concrete alternatives permits the proposed true growing/radiative real mode. The no-go result does not extend automatically to a different nonminimal coupling with arbitrary additional indefinite matter potential; here free scalar plus nonnegative angular term is exactly the chosen source matter.

For comparison their minimal massless scalar also has a nonnegative operator by the earlier factorization r_ss/r=(r_s/r)' +(r_s/r)² and positive f L/r². There is no growing scalar QNM distinction between these two specific exterior systems, although their damped resonance spectra can differ.

## 4. Frequency-branch and time-convention problems

The PRD Appendix B.1 says taking ±√(ω²) yields two branches satisfying the same radiation conditions, and IV.1/IV.3 use this branch switch to retain a negative imaginary part when the WKB positive-real branch has positive imaginary part. While the differential equation depends on ω², the * radiation conditions depend on ω itself*: if one and the same ODE solution is kept and ω replaced by −ω, its horizon ingoing factor becomes outgoing for the new frequency, and its outgoing infinity factor becomes incoming. The genuine real-coefficient QNM symmetry is
    (ω,S) → (−overline ω, overline S),
because conjugation also conjugates the radiation phases. It preserves Im ω and reverses Re ω. Therefore the globally valid radiation problem does not allow raw ±ω branch gluing based solely on imaginary sign or spatial magnitude. Standard damped QNMs can grow in the spatial radial representation at fixed t; they are resonances, not L² eigenfunctions. Conversely an outgoing mode decaying spatially at infinity and growing temporally is exactly the candidate for an instability, and here the other radiation end also decays so the exact positive-operator theorem excludes it. It does not become a physical unstable mode simply because the source labels it unobservable asymptotically.

PRD explicitly notes in IV.3 that its positive-Im WKB branch fails its definition of observable QNM boundary conditions, then speculates about near-horizon amplification. A positive-Im approximate value without a solution of the global problem cannot be promoted to a physical exponentially growing localized mode; the exact future-radiating test above forbids it. The published PRL supplement uses the opposite Fourier sign e^(+iωt) in its Eq. (24), and after Fig. 2 calls negative Im the growth sign, but prints in Eq. (43) the horizon/infinity radiation factors appropriate to e^(−iωt). To use e^(+iωt) consistently, the future ingoing/outgoing spatial exponents must reverse, which also reverses the frequency-half-plane growth condition. With either consistent convention propagating future radiation with growing time dependence decays spatially at both ends and is excluded by the same positive operator. A nonzero real crossing is excluded independently of that sign inconsistency.

## 5. Independent reproduction of the source WKB crossing and comparison with exact theorem

The companion script emg_nonminimal_qnm_wkb_replay.py reproduces the third-order WKB formula Eq. (64)–(66) of the accepted PRD at its quoted numerical point, not an exact spectral solver. Use dimensionless b=x_H=1, M=1/2, ℓ=n=0, Δ=0.77142 exactly as a rational number. Independently compute the potential maximum and its first six derivatives with respect to the **actual** tortoise s using repeated operator g(r)d/dr. Compare the three explicitly distinguished potentials. At the quoted point the replay gives:

    Potential                     r_max         U_max        Ω+1                  bω_WKB
    Original corrected U_c        1.35514725    .1258020     .555034909          .1939584579−.2740768973i
    From printed Eq.60+74 U_60    1.28597665    .10029756   −4.75777e−7         .1634244243+1.82335e−7i
    Separately printed Eq.75      1.20771128    .56264978    .923527775          .6936082654−.2704109806i

This is a bounded one-point reproducibility computation and exactly identifies the nearly zero imaginary part from the source's Eq. (60)/(74) expression, not from Eq. (75). It strongly suggests their Fig. 11 crossing was computed using U_60, while Eq. (75) is an additional printed inconsistency; we do not claim access to their original source code or a proof of which code path they used. The WKB relation is
    ω²≈U_max+sqrt(−2 U_max^(2)) [Λ−i(n+1/2)(Ω+1)] .
At their quoted ratio, Ω+1 has become nearly zero and slightly negative for U_60, generating the claimed possible sign change in this *truncated approximation*. The positive-operator theorem excludes a true QNM at that value regardless of the algebraic potential choice, so the WKB prediction of crossing is not an actual spectral instability. A vanishing truncated leading plus subleading imaginary correction cannot be regarded as controlled precision when the sign is determined by cancellation. The corrected-potential WKB number above is only an independently checked approximation at one point, not a claimed exact corrected damped QNM. No replacement numerical spectrum or error estimate is inferred from this one replay.

## 6. Implication for PRL argument and proof limits

The published PRL explicitly treats this mode as a mechanism for white-hole emission once M reaches M_c≈0.57√Δ and uses the mass hierarchy M_r<M_c<M_f. Since the actual test scalar exterior Hamiltonian has no such growing mode, M_c is not established by the cited scalar calculation, and the corresponding linear scalar instability mechanism and its mass-hierarchy inference are not valid for the written model and radiation problem. The exact scalar exterior energy cannot be amplified by the proposed stationary spatial derivative pump; it is a self-adjoint positive system. This removes that particular evidence for their physical causal conclusion, **not** a proof that black-to-white transitions are impossible, nor a resolution of their separate quantum horizon-fluctuation argument (M_f), nor of nonlinear backreaction or full quantum dynamics. The claim at the PRL's cited mathematical step is sharp enough to assess independently of the overall speculative endpoint.

The earlier notes additionally show the actual minimal scalar exact greybody asymptotic disagrees with their uncut static thermal remnant extrapolation. That is a separate issue: this note's positive-spectrum contradiction is valid at the finite positive M_c they identify, without requiring any M→0 limit, any thermal integral, or any Planck-scale extrapolation. All statements condition on the specified effective static equations, precisely the premise of their cited QNM calculation. The publisher metadata and targeted public lookup found no explicit correction in the sources checked; no priority or exhaustive literature claim is made.

EMGNonminimalQNMStability.lean verifies exact finite algebra of tortoise conversion, correct Liouville derivative, explicit missing polynomial term, factorization and frequency/flux contradictions. The analytic positivity proof, endpoint estimates, actual radiation conditions and spectral exclusion are exact mathematical arguments. The script is a numerical diagnostic of the source WKB approximation only. None is represented as a full Lean proof of differential geometry or scattering theory; targeted stock checks only.
