[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Transported Dirac zero channels on a rotating dyonic black hole, not just a spherical angular toy

The spherical Wilson/Dirac bridge and the barrier-free magnetic RN calculation raise a precise four-dimensional question: does rotation mix the magnetic zero modes into the radial barrier? **Not for a massless minimally coupled Dirac probe on actual subextremal dyonic Kerr–Newman.** There are exactly |k| zero separation channels at every real frequency; their shapes change, their radial transmission stays unity, and their angular and charge currents can be computed separately. The separated angular operator below is the Carter spinor angular problem; it is not the intrinsic Dirac operator of the generally squashed horizon cross-section.

## True separated equations, polar spin regularity and the transparent radial paths

Let Q,P be electric and magnetic charge and e the signed electric charge of a massless complex four-component Dirac species, k=2eP∈ℤ∖{0}, q=|k|, s=sign k, a=J/M. Use d−ieA, orientation with A_φ→−P cosθ at infinity in the symmetric string gauge. In the usual Carter coframe one can take A=−Qr(dt−a sin²θ dφ)/Σ+P cosθ(a dt−(r²+a²)dφ)/Σ, Σ=r²+a²cos²θ. The standard actual four-dimensional separation is in [Semiz, PRD 46 (1992) 5414](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.46.5414), [Eqs. 30–31, 36–37](https://arxiv.org/pdf/gr-qc/9207010); compare signs by the chosen covariant derivative. The separated angular massless Dirac operator, up to constant spinor unitary conventions, is
−iσ₁(∂θ+cotθ/2)+σ₂ C(θ),   C=m cscθ−aω sinθ+eP cotθ.
Thus the frequency-dependent part is a smooth, global change of the effective unit-sphere monopole connection by aω sin²θ dφ=*d(−aω cosθ). The two *individual* chiral nullities are unchanged for every finite real ω, by the exact multiplier of our angular construction. Explicitly the one nonzero component for each m is proportional to
S_{m,ω}(θ)=e^{s aω cosθ}(sin θ)^{j} [tan(θ/2)]^{s m},    j=(q−1)/2.
Indeed its log derivative is −s aω sinθ+j cotθ+s m cscθ, precisely the uncoupled zero equation. The polar spin frames and monopole patches give nonnegative integer exponents j±m. Therefore m=−j,−j+1,…,j; there is no additional second copy. This is the axial *total* rotation generator including the magnetic lift, not the bare Fourier label in an arbitrary gauge. Smooth patch phases shift a local Fourier label and the horizon connection together. Relying instead on component single-valuedness in a singular polar frame would give the wrong spin parity even for a charge-one monopole.

Put dr_*/dr=(r²+a²)/Δ and use flux-normalized radial spinors. The off-diagonal massless radial mixing is λ√Δ/(r²+a²). At λ=0 the two radial equations are first order, dR_±/dr_* = ±i[ω−am/(r²+a²)−eQr/(r²+a²)]R_±, after harmless spin-frame rescaling. The real bracket never couples the two currents, even when its sign changes. Consequently transmission equals one in Dirac flux normalization at every ω>0. The Coulomb logarithm changes a phase, not a greybody factor. The ingoing and outgoing radial movers form one effective complex 1+1 channel per angular mode. Massive probes have the additional mr coupling and are excluded. The result is not a claim of classical fermion superradiant reflection gain.

## Separate Hawking energy, angular momentum and electric charge currents

Use a stationary subextremal background in the Unruh state, no incoming thermal reservoir or interactions, with T=T_H, Ω=Ω_H=a/(r₊²+a²), Φ=Φ_H=Qr₊/(r₊²+a²). Pair the positive-charge/label m channel with its antiparticle of charge −e and label −m. Their chemical potentials are ±μ_m, μ_m=eΦ+mΩ. For f(x)=1/(exp(x/T)+1),
∫₀^∞ [f(ω−μ)−f(ω+μ)]dω=μ,
∫₀^∞ ω[f(ω−μ)+f(ω+μ)]dω=π²T²/6+μ²/2.
For the first integral differentiate in μ and use f(−μ)+f(μ)=1; the second derivative in the sense of first differentiating the energy integral and integrating by parts gives the first integral, and at zero the standard Fermi integral fixes the constant. Divide by 2π for the radial flux measure. Summing the *actual* monopole weights, Σm=0 and Σm²=q(q²−1)/12. The protected-channel contributions at infinity are therefore
• power: qπT²/12 + q(eΦ)²/(4π) + q(q²−1)Ω²/(48π);
• outward electric charge per unit time: q e²Φ/(2π);
• outward total axial angular momentum per unit time: q(q²−1)Ω/(24π).
These are not merely the temperature-dependent RN term. All other angular channels, interacting or massive species and metric backreaction are outside this formula; in particular a nonzero term of the subextremal T→0 limit is not a definition of a state on an exactly extremal horizon.

**Angle resolved, charge-one purely magnetic case.** For q=1 there is only m=0; Q=0 gives zero *integrated* charge flux and zero axial angular-momentum flux in this band. Nonetheless a nonzero spin a gives oppositely directed charged beams: per frequency the normalized angular probability of charge e is proportional to exp(2s aω cosθ) dΩ and that of its conjugate to exp(−2s aω cosθ) dΩ in the same asymptotic orthonormal frame. If u=cosθ, their respective means are ±s[coth(2aω)−1/(2aω)], with the continuous value at zero. The signed outgoing charge dipole of this band is
d Q̇_dip/dω=(e s/π) f(ω)[coth(2aω)−1/(2aω)].
It vanishes at a=0 but for small |a|T its integral is e s π a T²/18+O(e a³T⁴). Superposing the two charge densities cancels the dipole in energy, not in the *signed charge current*. Reversing the polar orientation reverses the displayed directed sign. This is a frequency- and separation-sector-resolved asymptotic probe, not proof that the total field's other partial waves make no contribution to a measured dipole. For the familiar spherical Landau-channel context see [Maldacena](https://arxiv.org/abs/2004.06084); no priority claim about Kerr literature is made.

**Grade.** Stock source proves arbitrary magnetic-weight sums including exact q(q²−1) moment, patch-invariant horizon frequency and conjugate chemical terms. Spin-bundle regularity, radial scattering and thermal integrals are analytic, grounded in the cited four-dimensional separability result. No Einstein solution with white-noise horizon stress or angular-only numerical greybody fit is used.
