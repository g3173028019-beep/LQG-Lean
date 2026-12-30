[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# True nonlinear four-dimensional vacuum-box solve and a measured longitudinal response

This is **not** another source evaluated on prescribed continuum data.
For a small but nonzero standing contrast on a finite compact periodic
four-dimensional Kasner strip we solve *all* interior independent
length equations in a neighborhood of a nonflat exact background. We
allow every cross-time primitive strut and diagonal independently,
not only the mean ones. A certified inverse and the analytic
implicit-function theorem give actual finite-amplitude solutions; an
interval computation pins their physical quadratic endpoint response.
This is one measured finite strip, not yet convergence of a full
macroscopic-time family of nonlinear gravitating waves.

Use five longitudinal sites, n_y=n_z=5 for example, and one time slab
of quotient mean proper height h=1/4. These numbers here refer to
primitive cell widths, not total circumferences. The baseline widths,
for b=1/4, are L=2+hb, U=2−hb longitudinally and S₀=1−hb, S₁=1+hb
transversely. The three primitive half-slopes are −b,+b,+b and
Xbar=2Sbar exactly. Hence the three true circular deficits entering
the lapse constraint have equal magnitude, signs +,−,− and its
weighted sum vanishes identically. All extra simplicial diagonals
satisfy the earlier true trapezoid cancellation. All spatial primitive
rows are on the fixed-intrinsic-data time boundaries in this one-slab
problem. It is a truly curved vacuum box, not sampled GR.

At the lower boundary keep the original torus metric. At the upper
boundary set transverse rods S₁ exp(±ε cos(2πi/5)), fixing their
product. Sample x at equal intrinsic arclength along the upper slice;
its uniform mean primitive width U(ε), hence its physical circumference,
is an unknown to be measured. The marked periods and lower metric stay
fixed. Prescribe the finite base quotient clock
          2Σ_T Area_base(T) / [5(L+U(ε))] = h.
This is twice the directly measured proper quotient area divided by the
sum of the two marked circumferences, equal to the central proper clock
on the unperturbed frustum. It is not a freely chosen lapse in place
of an original field equation.

In the true triangular-base warped realization, the ten unknown base
cross-links (five strut squares v_i, five diagonals d_i) together with
U give eleven unknowns. Their original corner squares are obtained by
adding the two squared half-transverse changes to the base link.
Schläfli expresses each original cross-link row as its two incident
true timelike base-triangle area gradients times their actual circular
deficits plus the mixed-trapezoid area gradients times their signed
rotations/boosts. No boundary Gibbons angle need be numerically
differentiated: the fixed boundary triangle areas have no derivative
with respect to these links. The contribution from base triangle of
squared sides a,t,u is (a−t−u)/(16A) times its deficit for link a.
For mixed e×Y the proper-area derivative is
 sign(s_e)Ybar/[2√|s_e| R] where R²=1+sign(s_e)(dZ(tangent)/2)².
Its two half-deficits are the ones from the actual 4D normals in
continuum-regge-kasner-graviton.md. This leaves no other unrestricted
interior rows: all subcell diagonals vanish identically along the
arbitrary warped coordinates, and fibers replicate these original
rows by exact translations. Every *element* of each five-site orbit
in x has its own equation.

At ε=0, the uniform direction δv_i=δd_i is an exactly zero lapse
direction at fixed calibrated endpoint widths; varying central h
preserves Xbar=2Sbar and the identical-magnitude cancellation. It
would be wrong to invert only the ten cross-links or to drop one of
their equations. The measured clock and free output U resolve this:
the ten original equations plus the clock have a nonsingular 11×11
Jacobian. A directed 48-decimal interval computation of all entries
shows ||1−P J||∞<1e−40 and ||J⁻¹||∞<52 (P rounded approximate
inverse). Causal margins in face Grams are strict. The analytic IFT
therefore supplies locally unique actual nonlinear solutions in these
coordinates with every original interior Regge equation satisfied.
Exchange of the two transverse directions makes U and all base links
even in ε. Differentiating *those same eleven equations* twice, with
the force enclosed directly by interval jets of the unexpanded angles,
gives the certified coefficient
       3.684356168 < [ε²] U(ε) < 3.684356170 .
The physical end-circumference ratio is
       1 + 1.9016031840... ε² + O(ε⁴)
at fixed marked periods and the stated clock. This is actual metric
backreaction rather than the positive sign of an unevaluated source.
The individual struts are also driven differently; the first two
squared base-strut coefficients are approximately −0.4286314 and
−0.1193696. No all-grid or fixed macroscopic time refinement of this
nonlinear coefficient follows from this finite box alone. Nor should
it be equated to a continuum coefficient without matching boundary
and clock conventions.

Reproducers: continuum-regge-kasner-nonlinear-strip.py (independent
high-precision raw rows and Fourier diagnostics) and
continuum-regge-kasner-strip-enclosure.py (directed interval jets,
matrix preconditioner and residual-to-solution enclosure).
Lean ReggeKasnerNonlinearStrip compiled source
aa0895b4864a8ff8fcdcf40f029037d89128b6d4c5629c146666940c8433cbb0
checks the exact background slope/area ratios and conversion to the
dimensionless interval. The 11×11 interval certificate is Python;
the IFT and original-edge geometry are analytic, not fully Lean verified.

Here “longitudinal circumference” denotes the geometric base (orbit-space)
circumference reconstructed from original lengths and transverse width
changes, not the polygon along a single corner of tilting fiber cells.
