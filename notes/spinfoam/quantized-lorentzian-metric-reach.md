[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Quadratically many exact integral Lorentzian length supports with exterior metric rays actually reached by the original full unmeasured transfer

The prior two results were logically independent: (i) the exact all-macro 36/36 regular cap metric family has a proved nonzero original one-band unmeasured transition from the bivalent comparator outside finitely many one-dimensional crossing-polynomial zeros; (ii) a complete 24-cell Lorentzian length geometry with integral internal radial labels exists with such a regular cap at both ends. Here we prove that these results have a LARGE exact intersection, rather than hoping that the radial area quantization does not select precisely the exceptional metric rays. For each large J and each allowed integer b, at least c J² different exact fourteen-radial integer assignments in the constructed genuine Lorentzian support have their regular exterior cap already genuinely reached by the original unmeasured bivalent-to-regular one-band amplitude. We can quantitatively exclude root neighborhoods and give every remaining test a simultaneous amplitude lower c J^(-90) exp(-C J log J). The underlying 4D metric has the curvature and causal-sector type of the previously characterized equal-cap length support; no chosen radial history is being substituted for the full quantum amplitude, nor is that history itself asserted nonzero.

## 1. The actual two-dimensional radial grid

Fix the ordinary original h from its actual symmetric rounded integer macro a_e, and one integer b in [J/128,J/96]. Use the all-acute d=0 regular metric family of uniform-star-lorentzian-strip.md (take an interior axis interval independent of normalized labels). Its exact global geometric parameters u=L² and S=|P-Q|²/4 satisfy the previously derived strict common height margins. All 24 cells remain nondegenerate Lorentzian and all five tetrahedra in each are spacelike, all lengths and spin areas exact. There is one common radial middle area x=r_i and one peripheral area y=r_v given by

    x=sqrt(S(u-S)),
    y=sqrt(S(M-S)),   M=4b²/u+u/4.

The physical areas x,y are positive, and the chosen region has S>u/2 and S<M/2. Fix a normalized interior center u/J and the midpoint of the strict actual S interval. By the previously established nonzero area Jacobian at an acute root and the uniform inverse function theorem, the normalized area coordinate map (u/J,S/J) -> (x/J,y/J) maps a sufficiently small length neighborhood onto a region containing a disk of fixed positive radius. Its inverse is smooth with controlled derivatives. Choose the disk smaller if needed so the inverse stays in a compact interior regular subset with uniform derivative and height margins. These statements are uniform in the actual compact positive spin ratio family and finite choice of actual a_e classes.

Consequently for each J there are >=cJ² distinct integer pairs (x,y) in the physical area image of this disk, by the elementary integer grid count on the inscribed square, with rho constants independent of J and of every b/J in its box. There are at most CJ² given the finite area ratio box. Each pair is a different actual full longitudinal spin assignment on the fourteen vertices (the six middle labels all x, the eight peripheral all y), and the inverse supplies an exact common set of lengths and regular cap shape for that assignment, with all areas *integral* and no nearest-integer metric error. We still need to ensure that the actual regular cap at this particular quantized u value is genuinely among the reached quantum rays. A finite exceptional set of u values is not enough without controlling its multiplicity in the two-dimensional radial grid.

## 2. Exact convex-lattice fibre bound on integer radial assignments at one fixed cap

Fix u temporarily and vary S on the chosen regular interior. For any A>0 denote r_A(S)=sqrt(S(A-S)). Direct differentiation gives

    r_A'(S)=(A-2S)/(2 r_A),
    r_A''(S)=-A²/(4 r_A³)<0.

The second formula follows from (A-2S)²+4r_A²=A². In particular x'<0, y'>0, x'',y''<0 in the stated region because x=r_u and y=r_M. The graph y=f_u(x), using the unique S>u/2 branch, is a strictly decreasing strictly concave smooth real graph:

    d²y/dx² = (y'' x' - y' x'')/(x')³ < 0.

The numerator is strictly positive, with cleared expression

    8 x³ y³ (y'' x' - y' x'')
       = M²(2S-u)x² + u²(M-2S)y² > 0.

Its normalized graph form y/J=f_U(x/J) for U=u/J has a strictly negative graph second derivative uniformly bounded away from zero on a fixed slightly enlarged compact regular neighborhood, by the actual strict margins and the explicit formula. Its slope is strictly negative uniformly away from zero there. These uniform statements hold with b/J varying in its fixed compact box. One can extend the graph smoothly by using V=(U+sqrt(U²-4(x/J)²))/2 on the slightly enlarged region, where the radical is bounded away from zero, and the same for the positive y formula. The derivative in U of its normalized f_U is bounded there.

A simple lattice-chain argument now shows that at most C J^(2/3) integer pairs (x,y) in the physical disk correspond to this SAME u value. Sort these integer points by increasing x. They have distinct x, decreasing y, and the slopes of the successive chords strictly decrease by strict concavity. Thus each successive directed integer increment v_k=(delta x,-delta y) has two positive integer components, and all are distinct (equal vectors would have equal slopes). Their L1 lengths sum to the total horizontal plus vertical range of the curve, at most CJ. There are at most R² positive integer vectors of L1 length <=R. If there are n successive distinct increments, choose R=floor(sqrt(n)/2) for n sufficiently large; at most n/4 of them have length <=R, so the sum of their lengths is >= c n^(3/2). This proves n<=C'J^(2/3), and adding one handles the number of points and small n. The bound is not obtained from an unproved generic arithmetic property of the spin labels.

## 3. Uniform near-fibre count for removing small neighborhoods of all crossing roots

The same bound remains valid if U ranges over an interval of width C_0 J^-4, with any fixed C_0. This is useful for a quantitative amplitude lower, rather than only excluding exact zeros. Take any center U_0 of that interval. Every counted integer point (x,y) is within vertical error C_1 J^-3 of the physical graph y_0(x)=J f_(U_0)(x/J), by the smooth normalized U derivative bound. The actual physical graph curvature satisfies y_0''(x)<=-c/J, since its normalized second derivative is uniformly strictly negative. The graph is defined on the needed slightly enlarged x domain. Two different integer y values cannot occur at one x when the vertical error is less than 1/2. For any three points with integer x_1<x_2<x_3, the two adjacent chord slopes of the exact graph differ (first minus second) by at least

    c(x_3-x_1)/(2J) >= c/J.

This follows directly from concavity of y_0+c*x²/(2J) (or its first-derivative integral). The perturbation to each slope from the near-fibre error is at most 2C_1 J^-3 because the x increments are at least one. Thus for sufficiently large J the successive chord slopes of the counted lattice points remain strictly decreasing. They also remain negative since the physical graph slope is uniformly negative. Their L1 increment total is still <=CJ, and distinctness again gives the same C J^(2/3) bound. This is a uniform count even for tiny intervals centered at unknown L values depending on J or on the local analytic kernel.

## 4. Quantitative actual full nonzero intersection at the EXACT integral length metrics

The earlier full uniform-middle-star propagation proof supplies, at each of the seven actual matched edges of the R disk, a normalized nonzero crossing vector v_e and its nonzero invariant polynomial p_e(z) of degree <=2b in the canonical cross ratio of the four face rays. The true regular metric family d=0 has a cross-ratio map z_e(l), l=L/sqrt(J), with a uniformly Lipschitz inverse on the compact regular domain, as proved there from compact closure rigidity and actual intrinsic reconstruction. The same physical spinor homogeneous scalars are bounded per degree above and below, and the previous separated coherent finite frame proof supplies some z_0, |z_0|<=M_0, with |p_e(z_0)|>=exp(-C J), uniformly for these true kernels. Increase M_0 to bound all the geometric cross ratios themselves.

For any one complex root r of any such p_e, the physical l parameters for which |z_e(l)-r|<J^-4 have diameter <=C J^-4 by that inverse bound. Since U=l² in its fixed compact positive interval, their U parameters lie in an interval of width <=C'J^-4. Section 3 gives at most C''J^(2/3) exact integer radial assignments from the genuine radial disk in this root neighborhood. There are at most 7*(2b)=O(J) such roots across the real half edges, with multiplicities harmless for this count. Hence excluding the union of ALL these small root neighborhoods costs at most C J^(5/3) of the >=cJ² distinct integer assignments. For sufficiently large J the remaining set has >=c'J² members, uniformly in b. In particular they include at least c'' J^(4/3) DISTINCT cap axis lengths, by the exact fibre bound. A linear list of possible polynomial zeros cannot remove the whole physical radial grid.

For every remaining actual integer assignment, all its relevant physical |z_e(l)-r| are >=J^-4. Use the earlier lower on |p_e(z_0)| and factor its actual polynomial over complex roots. Roots |r|<=2M_0+1 lose at most C+4 log J in the log ratio of the factor at z_e(l) versus z_0. Roots outside this radius lose at most a fixed constant since both z arguments remain within M_0. There are O(J) factors, so

    |p_e(z_e(l))| >= exp(-C J log J).

The original coherent spinor normalization factors cost at most exp(CJ) by their uniform bounded bases and total degrees O(J). The compact projected normalization cannot decrease the relevant modulus below the raw overlap of a unit invariant, exactly as in the previous proof. Accordingly each of the seven genuine local crossing pairings at the quantized cap is bounded below by exp(-C'J log J). Evaluating the earlier actual positive minimum-cut half formula on these SAME regular metric rays (the five double occurrences and two single occurrences of the seven edges), and using its genuine uniform noncompact norm lower, supplies

    < z_cap, T_h u_biv > >= c_gamma J^-90 exp(-C_gamma J log J) > 0.

This is the full original one-band coefficient with all unmeasured radial spins and noncompact integrations from the original bivalent source. Crucially, z_cap is exactly the regular exterior metric of the corresponding now fully integral, true four-dimensional Lorentzian length support of the original strip with both caps equal. We have not approximated its shape by a neighboring generic ray after area quantization. All the exact full cap external colors are unchanged. The actual nonzero full amplitudes also allow the earlier genuine repeated even-depth regular metric return result for these same rays. Across the Theta(J) distinct allowed integer b values, the combined positive-support/radial-label family has at least c J³ distinct actual (b,x,y) assignments.

## 5. Scope of this intersection theorem

For each selected exact regular exterior metric, the two established facts are simultaneous: the original full unmeasured quantum propagation reaches this boundary ray from its bivalent source, AND that cap admits a true complete four-dimensional Lorentzian length support with exact physical integral internal radial labels and all spacelike tetrahedra. The selected length filling is the equal-regular-cap strip, not the bivalent-to-regular strip (whose bivalent boundary is degenerate). Its computed radial holonomies and causal cone arrangement are as in uniform-strip-radial-holonomy.md. Neither an individual spectral component of the full unmeasured sum nor the equal-regular-cap one-band coefficient has been replaced by this one length configuration; the local noncompact crossed tensor nonzero question from macro-seam-frozen-interior.md remains open. This result instead proves an extensive true overlap of geometrically admissible exterior state support with the already demonstrated actual quantum propagation, including rigorous integer area compatibility and a quantitative original whole-amplitude lower.

The analytic proof above uses only the original complete amplitude and exact local coherent polynomial theorem already established, the positive geometric inverse-area map, and a direct elementary lattice-chain count. QuantizedLorentzianMetricReach.lean covers the actual area derivative identity, strict concavity numerator and exact count power comparison, pending the usual stock Lean target verification. No additional noncompact integration, full build, numerical radial cutoff, model change or external paper-correction was used.
