[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Precisely what vanishing real Barbero curvature does imply for vacuum geometry

The flat-A examples distinguish spatial gauge information from spacetime tidal curvature. There is also a positive classification: at a fixed *classical* vacuum initial datum, if two distinct nonzero real Barbero parameters give flat spatial connections, the spatial metric itself determines both Weyl tensors there. For the time-reversed pair at the same |γ|, their simultaneous flatness is equivalent locally to an ordinary scalar-flat hypersurface in Euclidean four-space. This also puts the local intrinsically Euclidean Petrov-I example and Schwarzschild collars in different classes. The comparison does not treat γ as a tunable detector of one quantum theory.

## The actual curvature polynomial and its roots

Work in an oriented orthonormal frame on any smooth vacuum initial slice (q,K), with the same signs as the other kinematics notes. Define Z=cof_q K, σ=tr Z, B_ij=ε_ikl∇_kK_lj and G=Ric(q)−R(q)I/2. Momentum makes B symmetric; symmetry of K makes tr B=0. The magnetic rows of the *full* actual F(Γ+γK) are

    M(γ)=G+γ B+γ² Z=E+γB+(1+γ²)Z.

Indeed curvature of the Levi-Civita spin connection gives the three-dimensional Einstein tensor under the two oriented Hodge identifications: in spatial principal curvature axes, the 11 entry is minus the sectional curvature of the 23-plane; polarization supplies the rest. D_ΓK yields the covariant curl and K∧K the cofactor. The vacuum scalar constraint gives R(q)=−2σ. The vacuum electric tensor E=Ric+(tr K)K−K²=G−Z uses the actual matrix identity (tr K)K−K²=σ I−Z. Consequently any one real flat value gives (1+γ²)σ=0, i.e. σ=R(q)=0 and the Euclidean and Lorentzian scalar kinetic/curvature pieces separately vanish. It does **not** in general give E=B=0.

If M(g)=M(h)=0 for g≠h, subtract the two tensor equations. Exactly

    B=−(g+h)Z,       G=g h Z,       E=(gh−1)Z.

Thus for g,h both nonzero, G=Ric on this scalar-flat slice, and E=(1−1/(gh))Ric, B=−(1/g+1/h)Ric. If q is intrinsically flat then Z=E=B=0, hence rank K≤1. If a third distinct γ gives zero on an open region then the degree-two polynomial vanishes identically, so G=B=Z=0 and the initial hypersurface has vanishing 4D Weyl there. In vacuum the corresponding local domain of dependence is flat (equivalently these rank≤1, flat-q and Codazzi data satisfy the flat ambient Minkowski hypersurface equations). This assumes actual curvature zero for each connection, not a finite collection of equal traces.

## Simultaneous positive and negative real flatness has a classical geometric classification

For h=−g≠0 we have B=0 and G=−g²Z. Equivalently the second fundamental candidate L=gK is Codazzi and q's full Riemann tensor obeys the **positive Gauss equation** of a hypersurface in Euclidean four-space, sec_ij=L_ii L_jj−L_ij² in any orthonormal pair. In three dimensions these sectional curvatures/polarizations completely specify Riemann. The hypersurface existence theorem (Gauss–Codazzi with positive unit normal; equivalently integrate the flat Euclidean orthonormal-frame connection and its closed coframe) furnishes a local Euclidean hypersurface immersion with first form q and second form L. The vacuum scalar restriction makes it scalar-flat. Conversely every such smooth Euclidean scalar-flat hypersurface yields real Lorentzian vacuum initial data (q,±L/g): Gauss gives R=2σ₂(L)=0, so the vacuum scalar constraint holds, and Codazzi implies momentum. Both opposite real connections are flat, but E=(1+g⁻²)Ric and B=0 may have nonzero tidal curvature. The positive Euclidean ambient is an auxiliary immersion theorem, not a substitution of Euclidean spacetime for the true vacuum development.

The Schwarzschild C=1 ingoing/outgoing collar is an instance of this two-root purely electric case. By contrast, the explicit Euclidean-q Petrov-I example has one nonzero real flat value and nonzero B=γE: no second distinct nonzero real parameter can be flat at its full-rank center. The project therefore does not infer a three-metric-only Weyl determination from a single real flat value.

## Local is not global

No complete boundaryless asymptotically Euclidean vacuum initial data retaining exactly Euclidean q globally and usual positive-mass-theorem falloff can realize the intrinsically flat-q curved witness globally: the ADM energy determined by q is zero and the equality rigidity of the spacetime positive mass theorem forces a Minkowski embedding in this setting. For a precise 3D result, see [Hirsch and Zhang, *The case of equality for the spacetime positive mass theorem*](https://arxiv.org/abs/2203.01984). This argument is not imposed on the locally constructed ball, on a region with inner boundary merely observed locally, or on unusual asymptotic falloff.

There is another elementary compact obstruction, without invoking asymptotic mass. On a flat compact torus with fixed global triad, suppose γK is a flat SU(2) connection and det K is nowhere zero. The smooth positive metric h=γ² KᵀK is locally the pullback of the bi-invariant SU(2) metric by the Maurer developing map, because F=0 and its derivative has full rank. Thus h has constant strictly positive sectional curvature. A compact torus with this h would be complete with strictly positive Ricci bounded below, contradicting its infinite fundamental group by Bonnet–Myers. Therefore full rank cannot persist everywhere in such a compact version, even allowing nontrivial global holonomy. The vacuum condition σ₂=0 forces rank≤1 at the resulting singular point. This does not exclude a curved matched open patch with rank defects elsewhere on some different problem.

**Native vs analytic.** ALBarberoFlatRootClassification proves the generic two-, opposite-, and three-root tensor-entry implications and scalar implication exactly over the relevant ring with specified nonzero denominators. The differential-geometric identification, hypersurface existence, positive-mass application and compact completeness obstruction are analytic uses of the stated conventional theorems.
