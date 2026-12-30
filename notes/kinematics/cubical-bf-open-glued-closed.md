[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The positive BF cylinder on spatial T³: exact gluing, a nonconstant rigging factor, and a closed-trace trap

This uses the actual compact SU(2) cubical faces from [the T³/T⁴ analysis](cubical-bf-tori-singular-rigging.md). It is a bounded-time heat-regularized **4D topological BF** cylinder, not Lorentzian EPRL or proof of a continuum limit of gravitational spin foams. Bruno–Colafranceschi–Mele–Rovelli [2026, v2](https://arxiv.org/abs/2603.16999) distinguish distributional convergence on tests from the compatibility needed to glue continuum amplitudes. The example below shows concretely what goes wrong if one keeps just positivity, normalization and individual weak limits and omits that compatibility; it is not a counterexample to their theorem.

## Open transfer versus the actual closure of the very same cylinder

Write \(g=(g_1,g_2,g_3)\), \(dg\) product normalized Haar, \(F_s(g)=\prod_{i<j\le3}K_s([g_i,g_j])\), \(\Pi\) the projector for simultaneous vertex SU(2) conjugation, \(P_\tau\) product of the three group heat semigroups. Both commute with \(\Pi\). On kinematic graph L² take the genuine positive trace-class operator
\[
 T_{t;\alpha,\kappa}=M_{\sqrt{F_{t/\alpha}}}P_{\kappa t}\Pi M_{\sqrt{F_{t/\alpha}}},\qquad \alpha,\kappa>0.
\]
The temporal Haar q in \(\Pi\) gives three actual mixed plaquettes \(h_i^{-1}qg_iq^{-1}\); the three spatial faces are symmetrically split between the endpoints so the cylinder is positive. If no spatial factor is inserted at a seam, temporal heat kernels compose by the ordinary group semigroup: the plaquette of the combined strip is the outer temporal plaquette times the transported inner one, without assuming the two commute.

For one open slab normalize its positive form on continuous gauge-invariant tests by \(\langle1,T1\rangle\). In the t↓0 limit it is \(\int\bar f g\,d\nu_1\), where along a flat commuting tuple \(D=\sum_{i=1}^3\sin^2\theta_i\),
\[
             d\nu_1\ \propto\ \frac{d^3\theta}{D(1+\alpha\kappa D)^2}
\]
with the same common axis/Weyl convention as in the earlier spatial calculation. Thus the boundary can see continuous noncentral angles.

Instead close the very same positive cylinder **at finite t**, by identifying h=g and integrating, i.e. take \(\operatorname{Tr}(T M_f)/\operatorname{Tr} T\). The three temporal plaquettes are then commutators with one additional true Haar handle q. Their traces are those of the ordinary T⁴ cubical faces, and the three remaining faces give \(F_{t/\alpha}(g)\). This trace has the 16 central atoms of the previous note, including for positive \(\alpha,\kappa\ne1\). Consequently the continuous spatial test \(D(g)=\sum_i[1-(\mathrm{tr}g_i/2)^2]\) has **strictly positive** mean in the open normalized form and **zero** limit in the closed normalized trace. There is no right to infer the open physical Hilbert space from this closed partition. The continuum open identity need not have a finite normal trace.

For a magnetic root of spin j use the combined gauge projector acting on \(L^2(G^3,V_j)\). Equivariant boundary tests see the same open angular law; the generic U(1) stabilizer has a 1-dimensional fixed subspace for every integer j, no fixed vectors at half-integral j. For j odd the neutral-weight line is odd under simultaneous Weyl inversion, not a second copy of an unrestricted scalar. Upon closing the trace, however, the **actual magnetic factor** is \(\chi_j(q)\). A half-integral trace vanishes identically already at finite t by \(q\mapsto-q\), as does its gauge projector. For integer j the ratio to the neutral closed trace tends to **\(2j+1\)**, since every central q has that character. This ratio is not the dimension of the generic open magnetic fiber. The smooth equivariant adjoint \(u_i=\operatorname{Im}g_i\) gives an explicit open norm surviving even though its value is zero at every closed central tuple.

## n actual temporal gluings

Fix n first and compose n copies of T, each with the same \(\alpha,\kappa\); there are n−1 full new spatial F factors at the interior boundaries. Along the regular flat spatial triples the normal space is dimension four. In orthonormal transverse variables y, \(\sum_{i<j}|x_i y_j-x_jy_i|^2=D|y|^2\) (the axis-tangent component is removed). Relative to the identity flat tuple at a given angle, \(P_{\kappa t}\) has Gaussian \(\exp[-|\Delta y|^2/(\kappa t)]\). Scale \(y_j=\sqrt t\,z_j\); tangent Gaussian integration is normalized. For each of four independent normal components the precision exponent is exactly
\[
 \kappa^{-1}\sum_{j=0}^{n-1}(z_{j+1}-z_j)^2+
 2\alpha D(z_0^2+z_n^2)+4\alpha D\sum_{j=1}^{n-1}z_j^2 .
\]
The volume of the shared axis contributes \(D\,d^3\theta\,d\Omega\). For the dimensionless precision matrix \(B=\kappa A\), put \(q=\alpha\kappa\), \(a=1+2qD\): its endpoints have diagonal a, interior 2a, and off-diagonal −1. Cofactor recursion gives
\[
 \det B=(a^2-1)U_{n-1}(a)=\sinh h\,\sinh(nh),\qquad
 h=\operatorname{arcosh}(1+2qD)=2\operatorname{arsinh}\sqrt{qD}.
\]
The four normal dimensions produce \((\det B)^{-2}\), and after cancelling constants the normalized open law for fixed n is
\[
       d\nu_{n,q}\ \propto\
       \big[(1+qD)\sinh^2(2n\,\operatorname{arsinh}\sqrt{qD})\big]^{-1}d^3\theta .
\]
At D=0 the density behaves like constant/D, which is integrable in three angle variables. Weak convergence for all continuous equivariant tests follows from local Gaussian normal coordinates, not a formal path determinant alone. On compact regular sets the actual compact heat asymptotic is uniform; outside tubes it is exponentially small. For fixed n, remove a central neighbourhood at any slice at a uniform pre-exponential cost \(O(\epsilon t^2)\): divide F by its global \(K_{t/\alpha}(1)^3\) bound so all factors are ≤1, drop the other factors, integrate the Markov kernels with that slice fixed, then use the spatial central estimate for one F (or \(\sqrt F\) at the endpoint, halving the Gaussian coefficient). This is negligible against the fixed-n leading \(t^2\) after restoring the n common prefactors. The uniform kernel on compact regular tubes integrates all tangential increments to one; the remaining n+1 coordinates per normal are the precision matrix above.

In particular, splitting one temporal heat time \(\kappa t\) into two halves while reapplying the same spatial flatness packet changes the normalized measure. The two-slab/single-slab density ratio is a constant times \((1+qD/2)^{-2}\). Thus \(\mathbb E_2[D]<\mathbb E_1[D]\) strictly, not just a normalization shift. Even allowing an arbitrary positive time/stiffness for identical double slabs cannot make their two nonconstant linear factors equal (up to constants) to the single linear factor for every D unless a factor is removed. This does not forbid a genuine renormalized gluing rule.

## Controlled successive limit: refinement can select three different open laws

Now take t↓0 for each **fixed** n first, then let n grow; the results below do not silently assert uniformity in a simultaneous n(t) limit. Let \(q_n=\alpha_n\kappa_n\). For \(n^2 q_n\to0\), the normalized angular law tends in total variation to the bare T³ law \(d^3\theta/D\). For \(n^2q_n\to\lambda\in(0,\infty)\), it tends in total variation to \(d^3\theta/\sinh^2(2\sqrt{\lambda D})\), normalized. Taylor expansion away from the single zero set and the bound by constant/D after taking out a scalar give dominated convergence. For example, splitting the total temporal time into n, **and at the same time reducing the raw spatial stiffness per step by 1/n**, gives this second, noncollapsed law. Holding just the total temporal time fixed while repeatedly imposing the original full spatial packet does not.

For \(n^2 q_n\to\infty\) the law collapses onto the eight spatial centres, each with probability 1/8. Write δθ as the signed angular differences to the nearest central point. Then \(X=2n\sqrt{q_n}\,\delta\theta\) tends to density proportional to \(1/\sinh^2|X|\) in \(\mathbb R^3\), hence the normalized radius law is \((6/\pi^2)r^2/\sinh^2r\,dr\) and
\[
                   \mathbb E_{\nu_{n,q_n}}D\sim\frac{\pi^2}{20n^2 q_n}.
\]
Indeed \(D\asymp|\delta\theta|^2\) on each centre's half-angle cube, \(D/|\delta\theta|^2\to1\), and \(2n\,\operatorname{arsinh}(c|X|/n)\) increases to \(2c|X|\); fixing n≥4 in this last expression gives a uniform integrable polynomial tail also for the second moment, and the \(r^{-2}\) origin is harmless in 3D. The integrals \(\int r^2/\sinh^2r\,dr=\pi^2/6\), \(\int r^4/\sinh^2r\,dr=\pi^4/30\) on \(r\ge0\) follow from the exponential series. With a fixed per-cell heat ratio the collapse scale is 1/n in the angles; with fixed total temporal diffusion but unchanged spatial stiffness, it is \(1/\sqrt n\). The quotient magnetic line then loses its ordinary continuous central evaluation for any nontrivial integer charge. Recovering rescaled derivative channels is a different test and is not asserted here.

**Checks.** ALCubicalBFCylinderPrecision (stock SHA prefix 7fa2c9b7) proves the endpoint precision determinant at all n, root formula, exact one/two-slab factors. ALCubicalBFOpenClosedWords (789c1c5d) proves temporal-strip composition and closure using genuine noncommutative words and the character's half/integer behaviour at both centres. The analytic Gaussian reduction, normalizations, Hilbert-space and iterated limits are the written proof above rather than a completed Mathlib continuum theorem.
