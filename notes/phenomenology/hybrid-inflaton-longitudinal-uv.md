[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original flat hybrid massive-inflaton longitudinal gauge: actual instantaneous Fock constraint UV-domain obstruction

CP13 established source Fernández-Méndez–Mena Marugán–Olmedo [arXiv:1307.5222](https://arxiv.org/pdf/1307.5222), explicit original longitudinal-gauge densitized inhomogeneous constraint Eqs. (51)–(52), original homogeneous quantization Eqs. (43)–(46), actual three-torus mode counting Eqs. (1)–(3). The preceding massive homogeneous packets addressed the scalar-clock slice; this is an independent obstruction in the source's actual coupled Fock **instantaneous** constraint. It does not deny the existence of unitary time-dependent Fock field dynamics, possible algebraic-dual formulations, or a suitably renormalized constraint. Companion Lean is finite pair-amplitude algebra; convergence conclusions are analytic.

## 1. Read the actual ordered mode expression, not a guessed test-field Hamiltonian

Use the original densitized tensor-product initial kinematical representation: homogeneous geometry in the volume basis, scalar field in its ordinary Schrödinger space, and perturbations in the chosen real-mode Fock space. Work on original positive-volume semilattice v=4,8,12,... (or any nonzero original offset). Denote B=widehat(1/V) original inverse volume; B is positive there. The mode label m=(vec n,epsilon) has vec n∈Z³\{0} with first nonzero component positive and sine/cos epsilon=±; its exact dimensionless frequency w_m=tilde omega_n=2pi|vec n|. These two real modes per pair give exactly the same counting as the full nonzero Z³ lattice. All source hats on homogeneous operators refer to the actual chosen ordering.

In the original Eq. (51), the number term has coefficient (8pi G/w) B^-1/3(2w²+F_n^-)B^-1/3 N_m, and the two creation/annihilation terms are

    (4pi G/w) B^-1/3 [
          F_n^+ X_m^+ + i (4pi G/w) G_op X_m^- ] B^-1/3,

where X_m^+=(a_m^dagger)²+a_m², X_m^-=(a_m^dagger)²−a_m², and Eq. (52) gives

    F_n^+= F_infty - C_op/w²,
    F_infty = m_scalar² V^(2/3)
      -(1/2) B^(2/3)[gamma^-2 Omega0²
                       +4pi G(3 pi_phi²+m_scalar² V² phi²)]B^(2/3),
    C_op=4pi G B^(4/3)
         [(2/gamma) Lambda0 pi_phi + m_scalar² V² phi]²
         B^(4/3),
    G_op= -B[(4/gamma) Lambda0 pi_phi²
             +m_scalar² V²(phi pi_phi+pi_phi phi)]B.

The detailed order is exactly the written source; for the norm argument the essential distinction is that C_op is mode-independent before division by w². All these operators act by finite volume shifts and ordinary polynomial/differential scalar field operations on the homogeneous test core. Unlike the other gauge's Eq. (50), this actual longitudinal expression contains no inverse Omega domain requirement. Thus an explicit homogeneous test state supported at a single nonzero v_0 and smooth compact support in phi is in the domain of every **individual** mode operator and all of the indicated homogeneous expressions. The shared standard Fock vacuum is well-defined.

Define the fixed homogeneous coefficient vectors/operators

    A0=B^-1/3 F_infty B^-1/3,
    A1=4pi G B^-1/3 G_op B^-1/3,
    A2=B^-1/3 C_op B^-1/3.

For any single-volume product test background chi=|v_0>⊗f(phi), with v_0 chosen so that the true raising edge v_0+4 exists and f a nonzero smooth compact-support function, we have A0 chi ≠0. Indeed its v_0+4 component comes **only** from the original off-diagonal Omega0² term with nonzero coefficient, multiplied by positive B weights at both ends. Every other leading term is diagonal in volume and cannot cancel this component. This exact simple choice removes any issue about generic nonzero operator estimates or unspecified common domains. All three vectors A_i chi have finite norm.

## 2. Quadratic-mode cutoff action on the actual Fock vacuum

Let |0_F> be the normalized perturbation Fock vacuum; |2_m>=(a_m^dagger)²|0_F>/sqrt2. For each mode, N_m annihilates the vacuum, and X_m^+,X_m^- produce sqrt2 |2_m>. Thus the actual pair-sector output of the source cutoff constraint on chi⊗|0_F> is

    Q_R C (chi⊗|0_F>)
       = sum_{|vec n|≤R,epsilon}
          [sqrt2 (4pi G/w_m)
               (A0 chi + i A1 chi/w_m - A2 chi/w_m²)]⊗|2_m>.

Here the displayed Q_R isolates the created pair output of these cutoff summands; the homogeneous constraint has only vacuum output and is orthogonal to this entire sector. Pair states at distinct real modes are mutually orthogonal, not coherent scalar summands. It follows that the true cutoff norm squared of this component is

    2(4pi G)² sum_m w_m^-2
       ||A0 chi + i A1 chi/w_m - A2 chi/w_m²||².

Since the leading A0 chi is nonzero and the other two are fixed vectors, this already proves infinite norm in the all-mode expression. In fact the leading divergence can be computed exactly. The actual real T³ mode frequency counting gives

    sum_{|vec n|≤R,epsilon} 1/w_m²
       = (1/(4pi²)) sum_{0<|n|≤R, n in Z³}|n|^-2
       = R/pi+O(log(2+R)).

To justify the asymptotic, count lattice points in a ball by unit cubes, `#(0<|n|≤r)=(4pi/3)r³+O(r²+1)`; partial summation of the inverse squares gives the expression and O(log R) error. The cross interference term with A1 is O(sum w^-3)=O(log R), all higher terms absolutely summable. Hence

    ||Q_R C (chi⊗|0_F>)||²
       =32 pi G² ||A0 chi||² R + O_chi(log(2+R)).

If the frequency cutoff is w_m≤Lambda, substitute R=Lambda/(2pi), so the leading coefficient is 16 G² ||A0 chi||² Lambda. The exact numeric coefficient uses the source's original real-mode convention, not an ad hoc degeneracy. This is divergence of the Hilbert norm of the instantaneous action, not of a vacuum expectation value. Normal ordering eliminates a c-number vacuum expectation but leaves these genuine off-diagonal creation states.

The same leading argument applies to any finite perturbative excitation with no occupation in the sufficiently high modes, tensored with such a background chi. High-mode pair excitations remain orthogonal. More generally a finite sum of background/Fock tensors can evade this leading divergence only if its combined A0 vector in the untouched low-mode space vanishes. A natural finite-support geometric/scalar test core times the algebraic finite-mode Fock space, containing the actual example above, therefore is **not** a Hilbert-space operator domain for the infinite instantaneous source constraint as literally summed. This is independent of any small quantum cosmology bounce or clock extension.

This conclusion does not exclude representing the displayed expression as a quadratic form on pairs of finite vectors (each weak matrix element may involve only finitely many created modes), or an algebraic-dual constraint. These are different notions from a symmetric Hilbert-space operator on that core. A self-adjoint completion may need a changed dressed domain/renormalization; the standard Fock Hilbert space itself is not ruled out.

## 3. Why unitary Fock dynamics is compatible with this instantaneous obstruction

A concrete analytic diagnostic, not a substitute for the full coupled background, is to hold the homogeneous coefficients fixed at real classical/frozen values of the original mode formula, with A0≠0 and inverse-volume B positive. High modes then have genuine quadratic oscillator form

    h_m=Omega_m N_m + nu_m (a_m^dagger)² + bar nu_m a_m²,
    Omega_m = 16pi G B^-2/3 w_m+O(w_m^-1),
    nu_m = (4pi G A0)/w_m+O(w_m^-2).

For sufficiently high modes Omega_m>2|nu_m|. The exact one-mode Bogoliubov diagonalization uses tanh(2r_m)=2|nu_m|/Omega_m (phase chosen from nu_m), so its off-diagonal Bogoliubov coefficient obeys |beta_m|~|nu_m|/Omega_m=O(w_m^-2). The sequence is square summable in the actual three spatial dimensions: sum w^-4<∞. Hence this frozen high-mode squeeze is genuinely Fock-unitarily implementable. A finite set of exceptional lower oscillators is irrelevant to this ultraviolet statement.

However the original normal-ordered vacuum energy after this squeeze acquires the exact one-mode constant

    e_m=(sqrt(Omega_m²-4|nu_m|²)-Omega_m)/2
        = -|nu_m|²/Omega_m + lower orders.

Its high-mode leading term is -pi G A0² B^(2/3) w_m^-3. The actual lattice sum ∑_{|n|≤R} w_m^-3=(1/(2pi²))log R+O(1) by the same cube count and partial summation. Consequently the total squeezed ground energy of the original normal-ordered finite-cutoff Hamiltonians diverges logarithmically,

    sum_{|n|≤R} e_m
      = -(G A0² B^(2/3)/(2pi)) log R + O(1).

This is independent of the stronger linear squared-norm divergence of the undressed vacuum action. A scalar c-number subtraction in this *frozen* calculation can give a positive diagonal Hamiltonian up to the finite low modes; the actual coupled background makes the leading coefficient a homogeneous operator and cannot be declared renormalized by that scalar diagnostic. Also the ordinary original vacuum, expressed in the squeezed diagonal basis, has mean diagonal excitation energy ∑ Omega_m |beta_m|² with the same logarithmic ultraviolet divergence. It is a Hilbert-space vector but need not even lie in the energy form domain of the renormalized frozen oscillator sum. Strongly continuous finite-time unitaries and finite instantaneous energy/action domain are genuinely different requirements.

The source's uniqueness argument for Fock representation ensures unitary dynamics in the regime where background can be described effectively; our result does not contradict such a theorem or assume it controls the actual time-zero unbounded full constraint. In field theory it is well known that finite time evolution may gain ultraviolet oscillatory suppression even when a derivative generator acting on one particular vector is not defined. Here the specific coefficients and cutoff divergence have been computed for the actual published hybrid quantum constraint, not just borrowed from a generic free field.

## Status and limits

The concrete original longitudinal operator on a natural finite-support homogeneous background and original Fock vacuum has the above linear squared-norm divergence. A weak algebraic-dual formulation, an alternative dense dressed domain, or a fully renormalized constraint may still be possible; proving or selecting one is separate. The frozen oscillator computation is a diagnostic with unchanged leading original coefficients, explicitly not a derivation of the full quantum background renormalization. No claim that perturbation power spectra, the source volume recursion or all hybrid quantizations fail. The finite Lean module covers exact finite algebraic normalizations only; summability and operator-domain conclusions are analytic.
