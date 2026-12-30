[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A genuine Lorentzian Regge-to-Einstein initial-value problem

Model: periodic homogeneous Bianchi I rectangular prisms of Gentle,
[A cosmological solution of Regge calculus, arXiv:1208.1502v1](https://arxiv.org/abs/1208.1502),
especially §§3–5. This is a **classical** Regge action; no assumption about
the Han functional integral or an EPRL-to-Regge limit. The q below denote
scale factors (metric coefficients are their squares). None of these
calculations overturns the paper. They are useful because small
residuals evaluated on exact continuum solutions are not by themselves
stability or convergence of lattice solutions.

## Finite slab, including spacelike hinges

Let Q=(X,Y,Z) be full torus circumference and let each axis have n
cells. In one inertial Minkowski block let h be its central proper time.
The half-slopes of the prism walls are b_i=(Q'_i-Q_i)/(2nh);
sum b_i²<1 keeps the struts timelike. Opposite to direction i write
b,c for the two other half-slopes. Their face normals are (b,e_j) and
(c,e_k); the Gram determinant 1-b²-c² is positive. Put

    r = sqrt(1-b²-c²), A=atan(bc/r), η(b)=atanh b.
    F(b,c)=r A-bη(c)-cη(b).

The timelike area is h Qbar_i r/n, its circular deficit is 4A (signed).
A spatial hinge perpendicular to i has area Q_j Q_k/n² and signed boost
defect 2(η_i^+−η_i^-). This follows from its Lorentz wall normal, not a
postulated discretization of an Einstein derivative. Discrete summation
by parts leaves an endpoint term 2 sum A_face η at final and initial
faces; extend by boundary data if a boundary Regge action is used.
Since Δ(Q_j Q_k)=Qbar_j ΔQ_k+Qbar_k ΔQ_j exactly, the remaining action
of n³ periodic prisms per slab is exactly

    h L_s(Qbar,V),    V=(Q'-Q)/h,   s=1/n²,
    L_s(Q,V)=Σ_cyc Q_i (4/s) F(√s V_j/2,√s V_k/2).

Thus the midpoint formula here is an identity for the finite geometric
action, not just a quadrature. This also fixes all relative signs and
factors. Ignoring the spacelike hinges loses the two boost terms.
The finite-step central lapse is a coordinate on strut length when
positions are fixed; temporal stationarity is still a separate
equation. At fixed lapse, matching incoming/outgoing discrete momenta
alone does not imply an exactly constrained finite-step solution.

## Genuine normalized constraint and evolution

In this causal cell, ∂_b A = c/[(1-b²)r]. In differentiating F the
derivative of the angle cancels the derivative of the boost; thus

    F_b = -b A/r - η(c),
    F - b F_b - c F_c = A/r.

Write H_s = L_s−V·∂_V L_s. It is exactly the sum of Q_i times
4 A/(s r), not a surrogate quadratic kinetic constraint. The
zero-lapse equation H_s=0 is the physical timelike-strut equation
(up to a nonzero strut Jacobian and the convention for the overall
action). The free central time continuum limit of the midpoint action
at fixed n is the regular Lagrangian L_s. It can also be obtained
directly by sending both adjacent steps of the incoming/outgoing
Legendre momenta to zero. At fixed central proper time its three
spatial equations are L_Q−d_t L_V=0. Their intersection with H_s=0
is the original whole system: changing from strut to central lapse
does not change stationary points with both variations zero.
d_t H_s = V·(L_Q−d_t L_V) identically, so a genuine lapse-matched
initial state remains exactly matched throughout its regular evolution.

There is a regular analytic extension through s=0: in
r A write r atan(bc/r)=bc−(bc)^3/(3r²)+…; the two artanh terms are odd
convergent power series. Substitution of the half-slopes yields only
integer powers of s after division, uniformly with all derivatives in
Q,V on each fixed compact set for sufficiently small |s|. In particular

    L_s=−Σ Q_i V_j V_k [1 + s(V_j²+V_k²)/12]+O(s²),
    H_s= Σ Q_i V_j V_k [1 + s(V_j²+V_k²)/4]+O(s²).

In the convention E=L_Q−d_t L_V the homogeneous GR acceleration matrix
at s=0 is M=[[0,Z,Y],[Z,0,X],[Y,X,0]] with determinant 2XYZ, and the
inhomogeneous force is (V_y V_z,V_x V_z,V_x V_y). Thus E_x =
Z a_y+Y a_z+V_y V_z and cyclically, in addition to H_0=Σ Q_i V_j V_k.
These are all four diagonal Bianchi-I vacuum equations (the homogeneous
off-diagonal and momentum constraints vanish). No averaging over
different spatial axes. Nonzero determinant holds even with one
negative Kasner exponent. The lapse equation is not one of the three
invertible dynamical equations; it restricts their initial data.

**Compact-time solution comparison (analytic proof).** Fix a physical
Kasner orbit on [T0,T1], T0>0, with strictly positive Q throughout,
and a compact phase tube containing it in its interior. The exact
finite-s acceleration matrix −L_VV is a uniform O(s) perturbation
of M, whose determinant is bounded away from zero on a sufficiently
thin tube. Its inverse and the true finite-s vector field for (Q,V)
are jointly analytic on that tube for |s| sufficiently small. In
particular the velocity fields differ from their s=0 value by Cs,
their phase Lipschitz constants are bounded by the same K, and the
usual local solution exists uniquely there. Suppose data on the true
constraint surface H_s=0 are O(s) close to the given GR data. Up to
first exit the phase difference is bounded by
exp(K(t−T0)) [initial error+C(t−T0)s]. For small s this lies strictly
inside the fixed tube throughout: continuation and uniqueness give
an actual constrained continuous-time finite-n prism solution over
the whole requested compact interval, with O(n⁻²) phase error.
Continuity/Lipschitz of the algebraic acceleration field gives the
same order for accelerations. This proves more than consistency of
sampled continuum fields. Nothing here is uniform at t=0; there is
no claim of stability for arbitrary unsymmetric simplicial lattices.

## Exact constraint-matched nonflat data (not an assumption)

At t=1 take Q=(1,1,1), and V=(-u,v,v) with v=2/3. For m=n² and
d=1−(a²+v²)/(4m), define the genuine pair response
T_m(a,v)=(4m/√d) atan[av/(4m√d)]. It is odd in a and strictly
increasing for nonnegative a inside its causal interval, by
monotonicity of 1/√d, of its positive argument, and of atan.
Then H_s=0 is exactly T_m(v,v)−2T_m(u,v)=0. For EVERY n≥1, the
contracting speed has unique magnitude on the positive causal branch,
and a sharp positive first correction:

    1/3+1/(36n²)  < u_n < 1/3+1/(36n²)+1/(144n⁴).

Proof: 0≤x−atan x≤x³/3 by integrating
0≤x²/(1+x²)≤x². For rational a=p/q>0 let
D=(36m−4)q²−9p². Substitution gives
8pq(3mD−p²)/D² ≤ T_m(p/q,v) ≤ 24mpq/D.
At the lower candidate (p,q)=(12m+1,36m), lower(v,v)−2 upper(p/q,v)
is strictly positive. At the upper candidate (48m²+4m+1,144m²),
2 lower(p/q,v)−upper(v,v) is strictly positive. The integer-cleared
inequalities and the strict positivity of BOTH denominators are
proved in the pinned Lean kernel for every integer m≥1, by their
positive coefficients after shifting m=k+1. The upper candidate is
at most 53/144<2/3 (hence 2v²+u_n²<4m), so the resulting struts are
strictly timelike. IVT and strict monotonicity finish. Thus the data
assumption of the compact-time comparison above is ACTUALLY SATISFIED
in this nonflat sector: the continuum solution is
Q(t)=(t^(−1/3),t^(2/3),t^(2/3)). General nonstationary Kasner data
at t=1 can also be matched by IFT because ∂V_i H_0=1−p_i there:
some derivative is nonzero. The zero-metric singular surface is
not covered by either argument.

Audit, current toolchain: core 8fd9f9de (true Minkowski normals and
affine-time/prism Gram, finite matched-list summation and exact boundary
identity), 95eea5f9 (variational, lapse and invertible Einstein system)
and d9a32316 (strict all-resolution integral sign certificates).
The true real angle/derivative and root attachments require the pinned
Mathlib and are not counted as new receipts. The compact-time IVP result
above uses standard analytic ODE and Grönwall arguments; it is NOT
yet an end-to-end Lean ODE theorem. A subsequent derivation in continuum-kasner-discrete.md closes the
two-parameter analytic theorem for exact, adaptive fully discrete
strut-constrained solutions, with separate stock Lean checks.
