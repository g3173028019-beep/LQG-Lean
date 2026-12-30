[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original hybrid inflaton: actual coupled background-dependent logarithmic UV energy contribution from physical one-pair dressing

CP13 followup to `hybrid-inflaton-longitudinal-uv.md`, actual Fernández-Méndez–Mena Marugán–Olmedo longitudinal ordered mode constraint Eqs. (51)–(52), [arXiv:1307.5222](https://arxiv.org/pdf/1307.5222). Unlike the frozen-background oscillator diagnostic, this result uses the original noncommuting quantum homogeneous coefficients acting on their actual finite-support/smooth domain. It derives a quadratic-form ultraviolet obstruction and identifies a positive operator-valued coefficient that any corresponding second-order vacuum-energy subtraction must confront. It does not construct a full renormalized interacting constraint or alter the physical model.

## 1. Actual mode decomposition

Use the same genuine T³ real modes m, w_m=2pi|vec n|, actual homogeneous volume/inverse-volume operators B and source coefficients as in the previous packet. Write for compact notation on the original homogeneous test core

    M=16pi G B^-2/3 (positive),
    A=4pi G A0,
    A0=B^-1/3 F_infty^+ B^-1/3,

where F_infty^+ is precisely the w→∞ leading term of Eq. (52a) with Ω0², pi_phi² and m²V²phi² in the source order. The original number term is w_m M N_m plus O(w_m^-1) on each fixed test vector. Its pair part is

    (1/w_m) A X_m^+ + i(1/w_m²) A_G X_m^-
                      -(1/w_m³) A_C X_m^+,

with exact fixed homogeneous A_G,A_C from Eq. (51)–(52), as already recorded. These are genuine finite volume shifts and scalar multiplication/differentiation on compact-support-in-volume, Schwartz-in-phi backgrounds, not c-number approximations. In particular choose normalized chi in this explicit core with A chi≠0, e.g. a single nonzero volume ket times nonzero smooth compact-support scalar profile. Since the actual M^-1=(16pi G)^-1 B^(2/3) is a positive diagonal multiplication, the vector M^-1 A chi is also in this same core; every original homogeneous and individual mode coefficient can be applied to it.

For bookkeeping introduce real parameter t multiplying the pair terms only, with t=1 the actual published expression. The parameter is only used to isolate the order of the quadratic energy contribution, not to replace the physical theory.

## 2. Genuine norm-convergent dressed states and exact cutoff energy divergence

Let |0> denote original Fock vacuum and |2_m>=(a_m^dagger)^2|0>/sqrt2. For a mode cutoff |vec n|≤R define the actual finite-mode state

    Xi_R(t)=chi⊗|0> + t sum_{|vec n|≤R,epsilon}
                          w_m^-2 eta⊗|2_m>,
    eta=-(1/sqrt2) M^-1 A chi.

This is an explicit background-dependent one-pair dressing; no frozen geometric coefficient is used. Its norm squared is

    Z_R(t)=1+t² ||eta||² sum_m w_m^-4,

which converges to a finite Z_infty(t)>0. In particular Xi_R(t) converges in the genuine Fock⊗background Hilbert norm to a finite-norm vector. Every finite Xi_R is in the natural domain of the finite cutoff source expression (all background vectors in the preceding explicit core).

Compute its **actual** cutoff quadratic expectation <Xi_R,C_R(t) Xi_R>. Only three types of terms contribute to the ultraviolet-leading power.
- The number term w_m M N_m gives 2 t² w_m^-3 <eta,M eta> for each pair component.
- The vacuum↔pair cross term of (t/w_m) A X_m^+ gives 2 sqrt2 t² w_m^-3 Re<eta,A chi>.
- The homogeneous C0 acts separately on orthogonal occupation vectors; its pair contribution is t² sum w_m^-4 <eta,C0 eta>, convergent.

Importantly, the pair-changing source operators have **no pair↔pair matrix elements** between distinct one-pair vectors, or on the same one-pair vector: they either annihilate its two quanta to vacuum, create four quanta in that mode, or create an additional pair in another mode. Thus no unaccounted interference among the existing pair components can cancel the derived term. The subleading original number terms contribute at worst O(sum w^-5); the two subleading pair terms contribute O(sum w^-4)+O(sum w^-5) in the vacuum cross expectation, all absolutely summable by the same T³ count. All background matrix elements are finite on chi and eta; no nontrivial domain assumption is made at this step.

With the actual choice of eta, put

    E_chi=<A chi,M^-1 A chi> >0.

Then <eta,M eta>=E_chi/2 and Re<eta,A chi>=-E_chi/sqrt2. Their exact total coefficient at each high mode is

    2 t² [E_chi/2] + 2 sqrt2 t² [-E_chi/sqrt2]
       = -t² E_chi.

Consequently the expectation is

    <Xi_R(t), C_R(t) Xi_R(t)>
        = - t² E_chi sum_{|vec n|≤R,epsilon} w_m^-3 + O_chi,t(1)
        = - t² E_chi/(2pi²) log R + O_chi,t(1).

Here w_m=2pi|vec n| and the real sine/cos modes give the full Z³ counting, as proved in the previous packet. The original source t=1 already has this exact divergent expectation along a norm-convergent physical kinematical state sequence. Dividing by Z_R(t) gives the corresponding normalized result: coefficient -t² E_chi/[2pi² Z_infty(t)]. This is not merely a diverging vacuum norm or a calculation holding background coefficients fixed.

## 3. Actual operator-valued second-order ultraviolet coefficient

The exact leading number coefficient and pair coefficient give

    A M^-1 A = pi G A0 B^(2/3) A0

as a quadratic form on the original homogeneous test core. No commuting of A0 and B is allowed in this identity. Thus the coefficient of the negative logarithmic energy contribution at second order in the bookkeeping pair amplitude, with normalized dressing, is the genuine background form

    - (G/(2pi)) log R · <chi, A0 B^(2/3) A0 chi>.

One can equivalently obtain it from the leading large-w second-order vacuum-to-one-pair energy denominator 2wM. The actual variational construction above establishes the coefficient without assuming that the full indefinite homogeneous constraint has a uniformly invertible large-w resolvent.

This is not a universal c-number. To see it concretely, choose chi_P=|v0>⊗exp(iP phi)f(phi) with fixed normalized nonzero smooth compactly supported f. From the actual Eq. (52a) leading F^+ contains the explicit nonzero term -6pi G B^(2/3) pi_phi² B^(2/3) (4pi G*(5−2) with the factor -1/2), while all its other leading pieces have no scalar momentum² other than this. After the outer B factors this gives a nonzero coefficient on the same volume ket, proportional to P² f plus O(P) contributions. The fixed m² phi² term and Ω0² volume shifts do not change this leading momentum order. Therefore

    <chi_P,A0 B^(2/3) A0 chi_P> ~ c(v0) P^4, c(v0)>0,

and is manifestly state-dependent and unbounded with P. Merely adding one scalar normal-order energy constant cannot cancel this second-order coefficient on all backgrounds. In frozen scalar backgrounds it reduces to the c-number logarithm calculated in the earlier packet, a separate consistency check.

A background-dependent subtraction proportional to + (G/(2pi)) log R A0 B^(2/3) A0 would cancel this particular second-order vacuum-channel coefficient when evaluated at the unperturbed chi. It is **not** asserted to renormalize the full operator: its action on higher-order dressed sectors and commutators with the noncommuting background Hamiltonian produce additional terms, and at t=1 a one-pair ansatz is not the full many-pair dressing. This packet identifies the precise first unavoidable operator-valued quadratic contribution, not a complete counterterm prescription.

## Scope

The original total hybrid constraint is already indefinite in its homogeneous gravitational part; the fact that the displayed sequence has energy tending to minus infinity is therefore not by itself a contradiction to self-adjoint indefiniteness. The meaningful result is the explicit background-dependent ultraviolet coefficient along a norm-convergent one-pair-dressed sequence, and the impossibility of a state-independent c-number removing it at the indicated order on the entire homogeneous core. It establishes a genuine extra renormalization/domain issue beyond the source normal ordering. An algebraic-dual treatment or renormalized enlarged dressed domain may still be possible; the existence of full time-dependent Fock unitarity or phenomenological perturbation predictions is not refuted. Finite Lean checks exact quadratic/minimization and normalization identities; cutoff summation and coupled expectation are analytic.
