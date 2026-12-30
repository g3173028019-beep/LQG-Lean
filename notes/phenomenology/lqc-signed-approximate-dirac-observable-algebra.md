[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A common two-sided constraint-band representation of physical measurements and preparations

Fix the full original regular A_U and the calibrated physical channel space K (*not* a bare scalar-normalized group average). The [all-channel measured signed Gram](lqc-signed-rigging-unknown-all-volume-profile.md) now gives a representation of the **whole bounded physical observable algebra** by genuine bounded auxiliary operators supported on the actual constraint-energy band. This includes the original scalar-gate volume POVMs derived from the local zero wave, products of noncommuting observables, and unitary state transformations, not just a list of diagonal expectation values.

Use any normalized compact-clock source reference L as earlier and let X_r=Π_r L, G_r=X_r*X_r, Π_r=1_[−r,r](A_U). Define

    Z_r=X_r(G_r+r²I)⁻¹ᐟ²,      B_r=r²(G_r+r²I)⁻¹,
    Φ_r(O)= Z_r O Z_r*.

The single fixed map Z_r:K→Ran Π_r is a contraction, Z_r*Z_r=I−B_r→I strongly, and ||A_U Z_r x||≤r||x||. For every normalized physical input x, Z_r x is a globally normalizable approximate physical realization with norm tending to one. It should **not** be confused with the different raw waveform synthesizer Y_r=X_r(G_r+r²I)⁻¹: that map realizes the unmodified clock/volume zero waveform locally and costs growing auxiliary norm. Z_r represents the chosen physical inner product; it does not assert that the bare auxiliary volume measurement on its output equals the desired geometric statistic.

## Physical effects, compositions and approximate Dirac property

Φ_r is completely positive and contractive. It is subunital: I−Z_r Z_r* is the honest missing-outcome effect if a normalized physical POVM is measured on the full auxiliary space. For fixed O and x,

    ||Φ_r(O) Z_r x−Z_r O x|| ≤ ||O|| ||B_r x|| → 0,
    ||[A_U,Φ_r(O)]|| ≤ 2r ||O||.

The commutator initially on Dom A extends boundedly because both operator legs live in the true signed band. Products differ exactly by −Z_r O B_r Q Z_r*, so on encoded fixed states the product error tends to zero even when O,Q do not commute with the measured Gram. Induction gives arbitrary finite ordered products. Matrix elements converge to the physical ones and ||Φ_r(O)||→||O|| by testing on approximate norming vectors after fixing them. These are statewise convergence statements (and the displayed uniform commutator estimate), not a false uniform all-volume multiplicativity claim. They extend to every fixed normal density matrix by finite-rank approximation and contraction bounds, also with any untouched ancilla. Thus a state entangled with an external reference is not forced to lose its coherences by the signed-band encoding.

In particular choose the **actual gated volume** effects M_J(B)=H_J^{-1/2}V_J*P_B V_J H_J^{-1/2}, where V_J is the full original-wave restriction and H_J=V_J*V_J. Their coded auxiliary probabilities approach the actual original conditional probabilities when the physical input is H_J^{1/2}x/||H_J^{1/2}x||. The summed effect Φ_r(I) can have a nonzero failure on arbitrary auxiliary data, but its failure probability on each fixed encoded state tends to zero. This addresses genuine physical outcomes; setting M_J(B)=P_B by hand on the multiplicity labels would generally yield a different measurement. Products of such effects encode ordered operator correlations; without specifying an instrument they are not automatically joint probabilities.

For bounded self-adjoint h, ordinary auxiliary unitaries exp(it Φ_r(h)) implement the physical exp(ith) on fixed encoded states, uniformly on compact t intervals. Duhamel bounds the error by ||h||∫_0^{|t|} ||B_r exp(±ish)x|| ds; the integrand goes uniformly to zero on this compact norm-continuous orbit. These unitaries act identically outside the signed band, preserve it exactly and have ||[A_U,exp(it Φ_r(h))]||≤2r. A phase shift or a two-volume rotation can therefore be coherently implemented there in this mathematical construction, not only read out as a correlation. This does not specify an engineering procedure for producing arbitrary auxiliary unitary control in a physical universe.

## Independence of the apparatus at finite signed resolution

For two legitimate normalized finite-clock references L,M one has ||Π_r(L−M)||≤C r^{5/4}: the zero mismatch cancels, and the signed analytic projection and upper Gram bound give the extra power of r uniformly over the whole input space. The map X↦X(X*X+r²)^{-1/2} is dimension-independently 1/r-Lipschitz. For a proof, put T_X=[(0,X*);(X,0)]. The lower off-diagonal block of f_r(T_X) for f_r(t)=t/√(t²+r²) is the desired map. The integral

    f_r(t)=(2/π)∫_0^∞ t/(t²+r²+s²) ds

and the two nonreal resolvent representations of its integrand give a difference estimate ≤||T_X−T_Y||/(r²+s²). Integration gives ||X−Y||/r. This works for rectangular operators, no finite minimum singular value and no commutation between the two Grams. It follows that the two normalized Z_r differ by O(r^{1/4}) in operator norm on every volume, and their lifts of O by O(r^{1/4}||O||). Although neither Z_r has a nonzero strong limit in the auxiliary Hilbert space (the energy windows shrink to a non-atom), the *relative* apparatus dependence vanishes in operator norm.

At finite r the lifted operators are approximate, not generally exact elements of the global commutant of A_U. On the calibrated physical limit one obtains the exact chosen observable and its algebra. Nothing here imposes flat normalization of all signed spectral fibers, assumes a unique zero-density measure, or identifies the original ungated volume multiplication as a global Dirac observable.

Lean 4.37.1 LQCExponentialSignedDiracObservableAlgebra.lean checks the noncommuting bias insertion and state-action deficit, signed Gram complement, rectangular-filter resolvent numerator and full measurement normalization with its missing outcome. Spectral calculus, asymptotic operator coding and the actual original relational effects are analytic.
