[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual quantum triangle-foot test of the curved-star cost edge, including the first nonzero volume doublet

The previous area-gap diagnostic used a shape coordinate ξ measured from metric triangles. Here is a specific gauge-invariant **operator** one can insert at the same physical side tetra. It remains defined even when its actual signed-grasp volume vanishes. Its finite-spin assignment to a degenerate tetra is an ordering choice, not a theorem that a degenerate metric has a unique shape. Near the support edge the first positive volume alone is blind to a sizeable two-valued shape splitting. We compute that splitting and its relation to the signed grasp using the actual recoupling matrix, not a fictitious two-level system.

## Define and calibrate the observable

On u_s,u_(s+1),x,y use outward face fluxes A,B,C,D opposite u_(s+1),u_s,x,y respectively; thus the spins (a,b,c,d)=(m_s,m_(s+1),r_y,r_x). Let X_ij=J_i·J_j and C_i=j_i(j_i+1). The exact positive squared-wedge operator is

    H_ij=(J_i×J_j)²=C_i C_j−X_ij(X_ij+1),    G=H_AB.

This is the previously checked magnetic wedge floor in notes/geometry/flat-unclamped-length.md. On spins a,b>0 its minimum on the full product is the smaller of ab(a+b) and min(a,b)(max(a,b)+1)(|a−b|+1), hence strictly positive without any inverse-volume hypothesis. Define the two self-adjoint reduced-foot probes

    F_A = [I+G^(−1/2)(H_AD−H_AC)G^(−1/2)]/2,
    F_B = [I+G^(−1/2)(H_BD−H_BC)G^(−1/2)]/2.

These need not be positive contractions: a triangle foot naturally can fall outside its base segment. Under reversing the base x,y each becomes exactly I−F. No simultaneous sharp measurement of F_A,F_B at arbitrary finite spins is asserted. On a true nonzero classical tetra put x=0,y=e,u_s=u,u_(s+1)=v. Then B×A, A×D, A×C are up to consistent signs the same factor det(e,u,v)/4 times e, u, u−e. Similarly use B×D,B×C for v,v−e. The squared-length polarization identity therefore gives F_A= e·u/|e|² and F_B=e·v/|e|² in the classical flux formula: precisely the prior area-preserving triangle diagram coordinate. Common fixed dimensional constants cancel.

For uniformly nondegenerate closed coherent tetra with all four spins proportional to J, these probes concentrate on those two classical coordinates. To justify the inverse, G is diagonal in the (AB)|(CD) cut s, and its scaled symbol G/J⁴ is bounded away from zero on a fixed neighborhood of the classical cut. Each H_AD or H_AC has bandwidth at most two there, since the single dot changes cut by at most one. Outside that neighborhood, every fixed-power tail of the projected coherent state is smaller than any prescribed inverse power of J: use centered high moments of the two-leg total spin squared on the spin-coherent product, followed by the singlet projector commuting with that Casimir; the norm loss of a closed regular coherent tetra is only polynomial. Polynomial bounds on G^−1/2 from the true floor and the two-step bandwidth absorb these tails even after an insertion. On the good spectral window, fixed-degree scaled flux moments concentrate, the scalar function (G/J⁴)^−1/2 is smooth and changes by O(1/J) on a two-step cut shift. These give mean-square convergence on the specified coherent states. This is a large-spin calibration, not a general reconstruction independent of the chosen finite ordering.

## Exact zero-volume sector, no inverse Q

Suppose b=a+c+d, with a>0. The actual four-leg invariant is one-dimensional; a,c,d form a maximally aligned triple anti-coupled to b. On this state H_AD=ad(a+d), H_AC=ac(a+c), H_BD=d(b+1)(b−d+1), H_BC=c(b+1)(b−c+1), G=a(b+1)(b−a+1). Consequently the scalar insertions on the two slice triangles are exactly

    F_A = [1+(d−c)b/((b+1)(c+d+1))]/2,
    F_B = [1+(d−c)(a+1)/(a(c+d+1))]/2.

Their difference is (d−c)(a+b+1)/[2a(b+1)(c+d+1)]; if all four spins scale proportionally, both tend to r_x/(r_x+r_y) despite V being exactly zero. When both radial spins vanish and a=b>0, both are exactly 1/2. Exchanging the two sides treats b<a. At an exact one-band SU(2) cost minimizer, each of the ten saturated side tets therefore supplies an unambiguous scalar factor in its fixed-spin EPRL component; this statement includes a potentially zero component and is not a probability for this sector.

## Complete fixed-slack law and actual doublet

For bounded nonnegative integer slack g=c+d−(b−a), take a,b,c,d growing with strictly positive limiting ratios a₀,b₀,c₀,d₀, and L=b₀−a₀=c₀+d₀>0. Cut s=b−a+l has l=0,…,g. Put A₀=a(a+1), B₀=b(b+1), C₀=c(c+1), D₀=d(d+1), S=s(s+1), K_s=(S−A₀−B₀)/2, G_s=A₀B₀−K_s(K_s+1). Exact diagonal entries for S>0 are

    (F_A)_ss=1/2+(D₀−C₀)/(2S)*[1+(S−B₀)/G_s],
    (F_B)_ss=1/2+(D₀−C₀)/(2S)*[1+(S−A₀)/G_s].

Indeed on the singlet put D′=A·(D−C). Its diagonal is −(S+A₀−B₀)(D₀−C₀)/(2S) by projecting the vector A onto the total AB angular momentum and D−C onto CD. The exact operator H_AD−H_AC is A₀(D₀−C₀)+(A₀−1)D′+{K,D′}/2, using A·(C+D)=−A₀−K. Likewise B·(D−C)=−D′−(D₀−C₀). For the one-step matrix element (s,s−1), fix the real cut-vector phases by making A·D positive there. Then D′_(s,s−1)=2α_s/s, with α_s the physical Jacobi bond of the signed triple grasp, because |K_s−K_(s−1)|=s and the physical commutator [K,A·D] has magnitude α_s. There are no other off-diagonals in either F after the above cancellation.

Define the real symmetric zero-diagonal (g+1)-matrix R_g by (R_g)_(l,l−1)=√[l(g+1−l)/((2l−1)(2l+1))]. Using G_s/J³→a₀b₀L(2l+1) and the actual α_s/J²→√(a₀b₀c₀d₀)√[l(g+1−l)] proved analytically in threshold-side-tetra-quantum-volume.md, the full finite-dimensional operators converge in norm:

    F_A → (d₀/L)I − [√(a₀b₀c₀d₀)/(b₀L)] R_g,
    F_B → (d₀/L)I − [√(a₀b₀c₀d₀)/(a₀L)] R_g.

Thus the two neighboring face shapes become affine functions of the same nontrivial local Hermitian operator; in particular their commutator tends to zero on these fixed finite blocks. At g=0 this recovers the exact scalar limit above. At g=1 the first nonzero volume doublet of the earlier packet has V/J→(a₀b₀c₀d₀)^(1/4) times identity, while the centered F's are proportional to a real Pauli X. The signed Q/J² is proportional to the imaginary off-diagonal Pauli Y at the SAME two cuts. The two sign and foot eigenbases therefore become mutually unbiased: conditioning on a local signed-grasp eigenstate gives probability 1/2 for each limiting foot level in the ordinary intertwiner Hilbert space. This is not a new Born rule for unreflected EPRL amplitudes.

In the actual one-integer excitation r₂↦r₂+1 at supported edge (2,6), a₀=√(199/1200), b₀=√(839/3900), d₀=0.028, c₀=b₀−a₀−d₀. The two F_A limits are 0.2242866574 and 0.7652392016; F_B gives 0.1866982317 and 0.8028276273. Both are resolved in the same positive V/J=0.1108918625 doublet which the volume magnitude cannot split. At finite spin the two foot matrices need not commute: the independent four-leg magnetic replay includes doubled spins (2,4,1,3) with F_A=[[3/4,−√2/16],[−√2/16,3/4]], F_B=[[5/4,−3√2/16],[−3√2/16,5/6]]. Neither finite nor asymptotic shape selectivity proves that this particular curved packet has a nonzero total contribution from those labels.

QuantumTriangleFoot.lean checks the exact parallel/antiparallel physical wedge factors and cleared recoupling algebra; quantum-triangle-foot-magnetic.py independently constructs the true finite magnetic singlets, angular momenta and both matrices in three small cases. The coherent calibration, full fixed-slack operator limit and its interpretation are analytic.
