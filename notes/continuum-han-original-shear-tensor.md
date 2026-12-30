[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A neutral shear tensor with the three-vector stress normalization in the true Han loop data

A tensor-shaped signal is not automatically a graviton. We construct a gauge-neutral, center-blind stress readout using no colored external sources, recover all of its angular tensor two-point coefficients and identify the massless two-constituent continuum in the calculated scaling regime. This is a statement about a specific composite of the original model of [Han](https://arxiv.org/abs/2612.40411v1), not a variation of its partition function under a general background metric or evidence that every field in the full theory is a free vector.

## The actual observables

At fixed cutoff A=3m+1 use the same signed physical boxes, narrow nonzero fugacity band and real gamma as continuum-han-full-compact-gaussian.md. For a fixed based oriented closed path C write U_j(C)=m[1-Re tau_j(C)] for j=1 and U_(1/2)(C)=m[1-|tau_(1/2)(C)|] for the actual compressed spin traces in the two stated representations, normalized by their dimensions. The leading fixed-patch result changes from a single plaquette to an arbitrary fixed concatenated word without treating individual color fields as available observations:
   A(C)=6U_1(C)-8U_(1/2)(C) -> |F(C)|^2.
Indeed the compact part has coefficient j(j+1)/6 on the transported center-removed tangent F(C); the residual Lorentz star loss is (j+1)/6 times the SAME sum (1+gamma^2) sum |y_out-y_in|^2 for both j. Every dressed residual corner has no first derivative. This cancellation therefore works with repeated passages and connector paths too: it does not identify a nonunitary backtrack with the identity. The compact tangent of concatenated loops nevertheless adds to first order in a common tree frame. Removed center signs commute, and changing fixed paths of compact transport only affects the limiting tangents by o(1). The fixed finite-patch signed moment estimates justify any of the fixed-order polynomials used below.

For unit plaquettes alpha,beta based from a common vertex/cap by fixed connectors, form
    B(alpha,beta)=[A(C_alpha C_beta)-A(C_alpha)-A(C_beta)]/2.
Its joint limit is the gauge-neutral color dot F_alpha.F_beta; on a repeated index use A(C_alpha). The true concatenation need not multiply two bare scalar traces. Reversing orientations changes the corresponding signs of the limiting compact fields. All components can thus be constructed from original closed spin words independently of a chosen color frame. Stagger the six oriented plaquettes consistently from the same lattice vertex. At coincident sites the measured cutoff polynomial need not be pointwise positive or rotation invariant; for correlations subtract its own true signed mean.

Set B antisymmetric in the associated oriented face slots by this labelling and use the measured combination
   T_mn=(1/4)[sum_r B(mr,nr) - delta_mn sum_(a,b) B(ab,ab)/4].
Terms with repeated antisymmetric indices vanish by definition. The outer 1/4 is important: the microscopic three independent colors have covariance 4 P_curl, so f=F/2, not F, has the ordinary unit Maxwell covariance. In that microscopic limit T is the canonical Maxwell stress of the three f colors. This comparison is about the measured composite on its own scale. It does not postulate an exact finite-cutoff conservation law or identify a dynamical metric perturbation.

## All angular data and an external, spin-two diagnostic

First take m->infinity at fixed lattice-patch separations, with the original normalized signed functional. Then separate the insertions by integer points r with |r|->infinity and r/|r|->n. For r not a contact the one-color f covariance obeys
   <f_ab(r) f_cd(0)>= [I_ac I_bd-I_ad I_bc]/(pi^2 |r|^4)+O(|r|^-5),
   I_ab=delta_ab-2 n_a n_b,
where for the error use the actual unit vector r/|r|. This follows by taking the two original forward/back curl differences of the scalar lattice Green. Its leading singular symbol gives derivatives of 1/(4 pi^2 |r|^2); fixed plaquette center offsets cost one more power and the next homogeneous Green correction has order |r|^-4 before taking two derivatives. The hypercubic bounds are uniform in directions; see the lattice expansion of [Lüscher and Weisz](https://arxiv.org/abs/hep-lat/9502017). The forward propagator sign is physically relevant: electric-magnetic index placements cannot be assigned all plus signs at a temporal separation.

Wick's rule for the connected, centered four-field measurement now gives, component by component,
  lim |r|^8 lim_m Cov_signed(T_mn(r),T_kl(0)) =
    (12/pi^4) { (I_mk I_nl + I_ml I_nk)/2 - delta_mn delta_kl/4 }.
The 10 by 10 table of the symmetric components along the Euclidean time axis is checked using all 21 distinct quadratic monomials in six physical antisymmetric components. The result for every direction follows by ordinary continuum rotational covariance of the leading expression, not a hypothesis about exact lattice rotations. Equivalently start with a general orthogonal I in the Wick contraction. With this convention the separated leading tensor is conserved and traceless, and its normalization 12/pi^4 equals that of three free Maxwell fields (compare the conventions of [Osborn and Petkou](https://arxiv.org/abs/hep-th/9307010)). It is NOT an independently measured trace anomaly or a global central charge of Han's theory.

For example at (0,0,0,t) the actual unaveraged shear 12 signal has coefficient 6/pi^4 multiplying t^-8. At zero spatial momentum the DIFFERENT limit is
   lim_(t->infty) t^5 sum_(z in Z^3) lim_m Cov_signed(T_12(z,t),T_12(0))
        =9/(20 pi^2).
Indeed the three-dimensional integral of the continuum tensor structure divided by |r|^8 at t=1 is 3 pi^2/80. The angular averages of z1^2+z2^2 and z1^2 z2^2 are 2r_space^2/3 and r_space^4/15. The square of the off-contact uniform one-form curl bound is O((|z|^2+t^2)^(-4)), so the post-cutoff spatial sampling/rescaling is dominated. This is not an unproved interchange with the spatial sum over each *finite physical* box. In the resulting exact scale form the positive-time shear Laplace density is 3 E^4/(160 pi^2), not a one-particle zero-energy atom. Explicitly this tensor composite is normally ordered quadratic in three Gaussian Maxwell tangents and its connected contraction contains two legs. One should therefore not mistake a detected spin-two channel in these particular original spin matrices for a microscopic one-graviton pole. The result neither excludes a graviton elsewhere nor determines a shear viscosity or the long-distance mass spectrum.

As with the previous true microscopic readouts, one can embed any chosen finite sequence of increasingly separated, fixed-aspect local measurements on some slowly growing cutoff diagonal by a diagonal choice of thresholds, keeping a_m |r|->0. There is no prescribed rate in that statement, no arbitrary-order correlation at fixed nonzero physical distance, and no assertion the true normalized signed weight was pointwise a probability. The finite boost-cancellation and 100 exact Wick index checks are kernel calculations; the original signed joint limit, lattice asymptotics and physical interpretation are analytical.