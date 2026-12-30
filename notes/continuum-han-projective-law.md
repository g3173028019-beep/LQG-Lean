[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A unique microscopic projective law of the signed physical Han box

At the parameters in continuum-han-log-pressure.md, for the actual
vacuum in growing even boxes with fixed physical side lengths,
take any fixed rectangular lattice patch (or finitely many observations
inside it). Push each genuine compact SU(2) link to SO(3); keep also
the seven gauge-fixed hyperbolic variables at each measured site.

The local signed expectations converge, on bounded Lipschitz tests,
to the explicit POSITIVE law:
1. pick one root; draw an independent Haar SO(3) frame h_v for each
   other vertex, with h_root=1;
2. output h_v^{-1}h_w on every oriented edge v→w, and the hyperbolic
   origin in every boost slot.

For any fixed Hölder exponent 0<α≤1 the error on the unit bounded
α-Hölder ball is O_ε(m^(−α/2+ε)). In particular the projective law is
not merely *supported* on flat configurations along subsequences: its
finite-patch bounded-Lipschitz limit is uniquely determined on the
whole physical sequence, even for non-gauge-invariant test functions.
Fixing a root is immaterial by Haar invariance; equivalently draw
independent Haar site frames at all vertices and quotient by their
common left translation.

Proof. Use the bi-invariant projective chordal metric
d([u],[v])=min_{σ=±1} ||u−σv||_HS. For genuine compact plaquettes
the transfer_to_link estimate in HanSignedMicroscopicWidth, applied
to the local boosted-face deficit and all four site diameters, gives

    ||d([U_p],1)^a ν_B||_TV = O_ε(m^(−a/2+ε))

for every fixed a>0 and for the marginal of *one common enlarged
patch B containing all terms*. Indeed d²=4(1−|tr U_p/2|), and that is
bounded by a constant times w_p + Σ_v min(D_v,1)². Each boost
distance to its pinned origin is ≤D_v. Higher moments follow from
the same signed width estimates at exponent a/2, not from dividing
a signed expectation or applying Jensen to a signed law.

Use the coordinate tree: path P_x from the lower corner to x uses
the four positive directions in increasing order. These paths form a
rooted tree since the last nonzero coordinate determines each parent.
Put h_x=[U(P_x)]. For edge x→x+i the difference between [U_e] and
h_x^{-1}h_{x+i} equals the projective distance between the rooted
paths P_x followed by i and P_{x+i}. Move the appended i to its
sorted position through the transverse tail of P_x. Each elementary
swap costs exactly the bi-invariant distance of its actual shared-link
plaquette to 1; multiplying by either prefix or suffix preserves it.
Thus the edge error is bounded by a sum of finitely many genuine
plaquette errors. The same estimate covers arbitrary patch shape by
restriction from a bounding box (no torus wrap for large m). Boost
errors use their hyperbolic distance truncated by 1. For bounded
Hölder F, subtract F evaluated at the pure gauge and the origins;
the absolute value of this difference is pointwise bounded by a
constant times the alpha-powers above. Integrate against |ν_B|,
NOT the total variation of the global path integral. This gives the
claimed uniform test error even if global absolute mass is much larger.

Finally extend the finite unwrapped spanning tree to any tree of the
whole connected torus graph. The unnormalized signed Ward identity
HanMeasuredTreeHaar.physical_tree_split with b=false and constant
chord insertion, divided by the actual nonzero even-box Z, gives an
exact product of independent Haar SU(2)'s on those tree links. This
identity already integrates the boosts, as required after replacing
the tested boosts with their origin. Their tree products h_x have
independent Haar SO(3) law: strip a terminal vertex by Haar translation
under its independent last edge, and induct. There are no residual
conditions on any subpatch edge.

Limitations: this is in lattice units (not fixed physical contour
diameter); it discards the unresolved center-sign flux and does not
fix the pressure-compensated vacuum ratio. The finite signed marginal
only has known norm m^o(1); convergence claimed on Hölder/Lipschitz
tests, not automatically on every bounded continuous test. The
existing Mathlib tree-Ward source has not been rebuilt this cycle.
New stock core HanLocalProjectiveLaw (761266cf) checks the nonabelian
strip estimate on arbitrary four-direction paths and the edge-chord
comparison. This is not a claim that all of the analysis was compiled.
