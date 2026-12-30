[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Physical Schwarzschild graviton parity sectors: exact Fock unitary, and the wall that creates an algebraically special instability

**Physical question.** A prospective semiclassical LQG or inner-boundary model should not mistake a regulator artifact for an exterior graviton mode. Here is an exact baseline on an established curved vacuum, rather than a flat TT oscillator analogy: the two energy-normalized physical Schwarzschild master fields are unitarily equivalent on the genuine exterior, but a finite perfectly reflecting inner wall has just two separated real frequency-independent boundary-condition pairings that the standard first-order transformation respects. One is stable; the other introduces an actual, explicitly normalizable exponentially growing odd-parity mode. Its disappearance upon removing the wall is nonuniform on the return time scale. This is not an instability of the Schwarzschild horizon, nor a prediction about a specific LQG boundary.

## Exact exterior operator and physical positive-frequency quantization

For each ℓ≥2 set n=(ℓ−1)(ℓ+2)/2, Ω=n(n+1)/(3M), M>0. Use tortoise x=r+2M log(r/(2M)−1), so dx/dr=1/f, f=1−2M/r, x∈R. The energy-normalized, gauge-invariant odd/even master wave equations are ü+H_±u=0 with H_±=−d_x²+V_±, and

    V_−=f[2(n+1)/r²−6M/r³],
    V_+=f[2n²(n+1)r³+6n²M r²+18nM²r+18M³]/[r³(nr+3M)²].

These are the Regge–Wheeler and Zerilli potentials for propagating exterior gravitational perturbations, not nine free connection components. Define W=Ω+3M f/[r(nr+3M)] and A=∂_x+W. Direct differentiation gives V_−=W²−W′−Ω² and V_+=W²+W′−Ω². This familiar Chandrasekhar–Darboux relation and the algebraically special seed are documented in [Glampedakis, Johnson and Kennefick](https://arxiv.org/abs/1702.06459). The conditions below concern the L² physical self-adjoint dynamics, not the complex quasinormal outgoing boundary problem; compare [Maassen van den Brink](https://arxiv.org/abs/gr-qc/0001032) for that important distinction.

On the full line both smooth bounded real potentials are strictly positive at each finite r>2M, and H_± have the ordinary self-adjoint H² domain. The operators A and A*=−∂_x+W have H¹ domain. Thus A*A=H_−+Ω² and AA*=H_++Ω², both ≥Ω² I. A has closed range and trivial adjoint kernel, so its polar part

    U=A(H_−+Ω²)^(-1/2)

is a genuine unitary L²(dx)→L²(dx), real (commutes with complex conjugation) and U H_− U*=H_+. The naked first-order A multiplies each spectral norm at wave number k by sqrt(k²+Ω²): *A alone* is not a symplectic identification of equally normalized canonical coordinates and momenta. Instead (q,p)→(Uq,Up) preserves the master symplectic form, commutes with the positive-frequency structures by functional calculus, and has zero creation/annihilation mixing. It gives a unitary between the physical Fock spaces via its ordinary second quantization. Initially use a dense common class spectrally away from zero and then energy/one-particle completion; no inverse of H at zero is asserted. This is the real-radiative, linearized metric/extrinsic-curvature sector equally available when using A_Barbero=Γ[E]+γK on the nondegenerate exterior. It is not itself a unitary equivalence to the nonlinear AL representation or an operator recovery of all metric constraints.

There is no hidden bounded zero mode: a bounded distributional zero-energy solution satisfies u''=V u∈L¹ as V∈L¹; u' has finite limits, both zero by boundedness. Multiplying the equation by conjugate u on expanding intervals then gives ∫(|u′|²+V|u|²)=0. The putative algebraically special A-null solution is exactly

    φ(x)=(n+3M/r(x)) exp(−Ω x).

Indeed ∫(W−Ω)dx=log r−log(nr+3M)+constant. It blows up at the genuine horizon x→−∞ and is not a negative-energy graviton eigenstate there. The analogous A*-null solution grows at spatial infinity. For k>0, W→Ω at both ends, so the normalized parity map multiplies the incoming/outgoing plane waves by (Ω±ik)/sqrt(Ω²+k²). Transmission coefficients agree; for unit incidence from the left R_+/R_−=(Ω−ik)/(Ω+ik) wherever R_−≠0, and the reverse phase holds for right incidence. Equality of reflection *probabilities* does not mean equality of the phase or of every marked wavepacket delay.

## Complete separated frequency-independent self-adjoint wall classification

Now retain x≥a with a finite real inner wall. Consider Dirichlet or real Robin q'(a)=b q(a) with b independent of spectral energy E=k², measured in the increasing x coordinate. Write w=W(a). For Q=Aq, the actual odd wave equation gives the exact boundary Cauchy map

    Q(a)=q'(a)+w q(a),
    Q'(a)=w Q(a)−(E+Ω²) q(a).

If the minus input has finite Robin b_−≠−w, the output logarithmic derivative is w−(E+Ω²)/(b_−+w). It cannot be a single fixed plus Robin constant for even two distinct E. The only all-energy pairings are therefore:

* **Minus Dirichlet → plus Robin +w.** Take A with domain H¹₀ on the half-line. A* has unrestricted H¹ domain. Their products give exactly these two wall conditions. The minus Dirichlet form is nonnegative; the plus Robin form gains +w|q(a)|²≥0 and is also nonnegative. There is no kernel of either first-order member: the Dirichlet condition removes A’s null solution and the A*-null solution grows at infinity. The normalized Darboux and Fock unitary survives intact.
* **Minus Robin −w → plus Dirichlet.** Take A on unrestricted H¹, with A* on H¹₀. The exact φ above now *is* square integrable and obeys φ'(a)=−wφ(a). Hence H_−φ=−Ω²φ; its wave coefficient grows as exp(Ωt). This is the single negative eigenstate: after removing ker A, the polar decomposition identifies the rest of H_− with the nonnegative Dirichlet H_+. There cannot be another negative or missing positive state. An ordinary stable positive-frequency odd Fock quantization requires discarding an actual unstable degree of freedom, not silently choosing a different normalization. The even Dirichlet side has no matching unstable oscillator.

Identical Dirichlet walls or generic identical finite Robin walls therefore do *not* preserve the original first-order parity map. This classification is for this Darboux transformation and separated local energy-independent boundaries at the same wall; it does not rule out accidental coincidences at isolated frequencies or other nonlocal boundary dynamics.

## Motion of the actual unstable state as the cutoff is removed

Normalize the unstable mode on x≥a as u_a=c_a(n+3M/r(x)) exp(−Ω(x−a)). For a→−∞, c_a→sqrt(2Ω)/(n+3/2) by dominated convergence in s=x−a. Its Born density in s converges in L¹ to 2Ω exp(−2Ωs) on s≥0. Thus it escapes with the wall; the negative projection extended by zero to the full exterior tends strongly to zero. At any two fixed compactly supported detector profiles f,g the unstable projection contribution to the physical wave response is exactly

    cosh(Ωt) c_a² exp(2Ωa)
      (∫ conjugate(g)(n+3M/r)exp(−Ωx) dx)
      (∫ (n+3M/r)exp(−Ωx) f dx)

once the wall is left of both supports. For fixed t it vanishes. For t=−2a+τ and fixed τ it tends to one half of c_∞² exp(Ωτ) times the displayed two integrals. This last limit describes the unstable *projection term* only; the rest of the wave can interfere and cannot be neglected at arbitrary fixed τ. Nevertheless, the stable complement’s total matrix element is uniformly bounded by ||f|| ||g||, because its spectrum is nonnegative. For detector overlaps both nonzero and t=−2a+s(a) with s(a)→+∞, the magnitude of the **full** response grows without bound. For t before the round-trip scale by a diverging margin the unstable contribution instead vanishes. The factor 2 in the threshold comes from both preparation–wall and wall–detector overlaps. None of this diagnoses an instability of the uncut exterior or of causal horizon boundary conditions.

**Verification boundary.** ALSchwarzschildParityFock.lean checks the actual two denominator-cleared Schwarzschild potential factorizations, algebraically special envelope derivative, reflecting-wall Cauchy map, obstruction to an energy-independent generic Robin pair, and unit-modulus reflection phase. The Hilbert-space domains, Fock polar map, normalized bound-state escape and return-scale estimates are analytical. No claim about an arbitrary black-hole interior, Kerr isospectrality, quasinormal degeneracy at the special frequency, or nonperturbative LQG stability.
