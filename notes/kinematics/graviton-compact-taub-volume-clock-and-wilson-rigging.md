[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# What the compact vacuum time constraint does to a real graviton Wilson readout

The previous torus pair calculation imposed the three spatial translation charges of the TT graviton field. The flat compact background also has a **timelike Killing charge** at second order. It cannot in general be removed while keeping a static homogeneous torus: the homogeneous trace momentum must carry the negative DeWitt kinetic energy. Here that genuine gravitational mode, not an added dust variable or external reference, is kept and quantized. We obtain a singular vacuum channel in ordinary group averaging and a different clock-frequency law for a real SU(2) Wilson pair. These are statements of the quadratic compact GR system, not the complete nonlinear Hamiltonian constraint or an all-orders AL-to-gravity construction.

## Actual compact ADM charges

Use the 2π-periodic flat 3-torus of volume V and 16πG=1. Fix the homogeneous traceless moduli and momenta, retain the homogeneous trace metric perturbation h̄_ab=v δ_ab and trace momentum π̄^{ab}=m δ^{ab}; all nonzero physical modes are TT. To this order these omitted moduli decouple. The ADM symplectic potential gives p_v=3Vm. In charge conventions setting q=h_TT/√2, p=√2 π_TT and X=√(6V) v, P=p_v/√(6V), the constant-lapse time and constant-shift space constraints are

    C=P²-H=0,       H=½∫ (p_ij p_ij + ∂_r q_ij ∂_r q_ij) dx,
    J_i=∫ p_ab ∂_i q_ab dx=0.

The irrelevant overall sign of C was chosen for convenience. X is a canonically normalized linear volume variable: δVol/V=3v/2. Directly, the isotropic contribution to ∫(π_abπ_ab−(tr π)²/2) equals −3Vm²/2=−p_v²/(6V). The TT cross term vanishes. For a two-polarization wave along one unit direction use ds²=dx²+G_AB(x)dy^A dy^B, G=I+u[[a,b],[b,−a]]. With K=G⁻¹G'/2, R=−2(tr K)'−tr(K²)−(tr K)². Integrating on the closed domain gives ∫−√g R = ∫√det(G) [tr(K²)−(tr K)²]. In fact the exact one-dimensional integrand after integration by parts is −det G'/(2√det G)=u²(a'²+b'²)/(2√(1−u²(a²+b²))). Its quadratic term is precisely (1/4)|∂h_TT|². Translation invariance diagonalizes the full quadratic form into Fourier partners k,−k; the principal Fourier symbol is rotation covariant, so this computes both TT polarizations at every nonzero k. Global spatial translations instead yield ∫π∂_i h and cannot be canceled by the homogeneous trace. Compare [Brill and Deser, *Instability of closed spaces in general relativity*](https://www.researchgate.net/publication/38328134_Instability_of_closed_spaces_in_general_relativity) and the project's independent classical actual-branch benchmark notes/canonical-master-torus-graviton.md. No claim about classical sufficiency for an arbitrary nonlinear development is needed here.

## Vacuum and radiative states do not share one regular group-average scale

Normal order H=dΓ(|k|) so that the static flat Fock vacuum remains on the cone tip; a prescribed nonzero vacuum-energy shift is a different constraint. Implement the three spatial charges by compact Haar projection first and use L²(R,dP) for the homogeneous clock. Excitations in the zero-total-momentum subspace have H≥2 (on the 2π torus, with k=0 removed); each H eigenvalue h has finite multiplicity. Through a smooth compactly supported clock test function in each of finitely many occupation channels define the positive Gaussian approximation

    I_T(Ψ)= T/√(2π) Σ_h ∫ exp[−T²(P²−h)²/2] ||Ψ_h(P)||² dP.

For h>0 its limit is (||Ψ_h(√h)||²+||Ψ_h(−√h)||²)/(2√h), by the ordinary change of variable P²−h around the two simple zeros; the complement is exponentially suppressed. The physical positive/negative branches are weighted copies of the momentum-zero excited Fock space. Multiplication by (2√h)^(-1/2) gives the unitary identification with the usual counting norm; the volume-clock generator on the positive branch has frequencies √h. With the convention that plane waves at P>0 are exp(iPX), the X-translation correlation below uses exp(−isP); the opposite sign convention reflects s.

For the vacuum h=0 the constant-lapse Hamiltonian orbit is fixed at P=0. Substituting u=√T P instead yields

    I_T(Ψ_vac)/√T → [2^(-3/4) Γ(1/4)/√(2π)] |Ψ_vac(0)|².

This establishes directly that no single scalar renormalization of this Gaussian group average gives finite, nonzero norms both to generic vacuum tests and to generic regular radiative tests: keeping the finite radiative answer requires a nonzero finite factor, whereas the nonzero vacuum needs order T^(-1/2). The quadratic time gauge fails at the flat stationary state, where its Faddeev–Popov factor 2|P| vanishes; it works on either radiative sheet. One may separately normalize the fixed-point sector or first deparametrize one sheet and extend √H through zero, but that choice is not the result of one common group-average normalization. This does not prove that all possible quantizations have the vacuum as a superselection sector.

## A true Wilson pair needs clock momenta of order ε^(-1/2)

In the normalization of notes/kinematics/graviton-translation-constraint-and-opposite-momentum-wilson-pair.md, let c_ε be the centered normalized fundamental z-winding Wilson trace applied to Ω, projected on exactly two TT gravitons and total spatial momentum zero. The true ordered SU(2) two-slot identity in that note gave ε⁻²||c_ε||²→B=e^(−dL)d² and, under its normalized spectral law, E=εH has density E³ exp(−E²/2)/2 in the limit. We use that result as input; it is not obtained by replacing the trace with a scalar line exponential.

With deparametrized counting norm on the positive sheet, the rescaled volume-clock frequency w=√ε P=√E therefore has limiting density

    w^7 exp(−w^4/2) dw,       w>0.

It integrates to one. Thus the scale for relative gravitational-volume *time* is √ε, rather than ε for the fixed-background proper-time Hamiltonian: the normalized autocorrelation of exp(−is√ε√H) tends to the Fourier transform of this density. In particular the fraction in any fixed bounded clock-momentum range vanishes. This also explains why the sharp ε limit by itself cannot stay inside a fixed small classical perturbative neighbourhood; the asymptotics belong to the specified quantum quadratic benchmark.

For the unreduced kinematical product ψ_ε(P)c_ε with normalized ψ_ε(P)=ε^(1/4)ψ(√ε P), ψ smooth supported in a compact subinterval of (0,∞), the positive-branch group average gives a **different operational normalization**:

    ε⁻³ I_∞(ψ_ε c_ε) → (B/2) ∫₀∞ w^6 exp(−w^4/2) |ψ(w)|² dw.

Indeed the exact Jacobian on each h-shell is |ψ_ε(√h)|²/(2√h)=ε |ψ(√E)|²/(2√E). The ratio is a bounded continuous E-test under the stated support. This directly proves the limit from the earlier Wilson spectral law and avoids an unsupported interchange at h=0. After normalization the right-hand integrand gives the observed conditional frequency density. A fixed smooth compactly supported *unscaled* clock profile gives o(ε²) for the group-averaged norm squared: its test selects bounded h, the regular-shell Jacobian there is bounded by the positive spectral gap, and the limiting E distribution has no atom at zero. The vacuum-root normalization problem is absent for each of these strictly two-particle packets. No inhomogeneous quantum Hamiltonian density, backreaction-resummed spectral limit, or unregulated SU(2) Wilson operator is inferred.

**Native vs analytic.** ALTTCompactTaubClock checks the exact cofactor shape-curvature identity for a nondiagonal torus two-metric, the second-order two-polarization and full DeWitt trace algebra, the actual spatial translation row, the time-shell polynomial, and the Wilson frequency Jacobian polynomial. Spectral group averaging and the limiting probability laws are analytical on the stated model.
