[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual positive radial moments and finite quantum area fluctuation in the original reflected zero-cut channel

The complete unmeasured twelve-cell refined kernel has a positive reflected cut Gram representation. Its zero-exterior/zero-cut half amplitude has a genuine positive radial expansion in one common actual internal label j. We strengthen this special physical channel from merely nonzero to a uniform algebraic **moment bound** and a nonzero finite area variance. These are moments of a specified true positive radial observable functional in the zero-cut sector of the original reflected kernel; they are not a probability measure for all arbitrary original Lorentzian histories or a nonperturbative continuum statement.

## The original active triangle gets an absolute j^-3/2 bound

Recall the actual half complex has six simplices, five unmeasured free internal labels all forced equal to j, and all exterior and cut labels zero. Every actual nontrivial tetrahedral invariant has its two nonzero spin slots paired by the normalized bivalent identity. Thus each genuine vertex contains the actual active triangle loop
 d_j^(-3/2) Tr[T_ab T_bc T_ca],
 multiplied by its seven genuine j=0 link kernels phi. The preceding positive projection averaging argument proved its full actual vertex value A_j strictly positive for every real gamma and half-integer j.

Use now the actual global magnetic Hilbert-Schmidt envelope of the projected minimal transfer:
 ||T_j(R)||_HS ≤ C phi(R) J(R), J(R)=1+1_(R≤1)/R ,
 uniformly in j and real gamma. This follows from the genuine CP¹ Cartan beta contraction and nuclear bounds (at low spins their exact integral gives the same estimate). The true operator envelope is ||T_j(R)||_op≤C phi(R). The exact cyclic trace hence satisfies
 |Tr(T_ab T_bc T_ca)| ≤ ||T_ab||_HS ||T_bc||_HS ||T_ca||_op
 ≤ C phi(R_ab)phi(R_bc)phi(R_ca) J(R_ab)J(R_bc).
The two selected inverse-distance factors form a **path**, not a triangle requiring an unproved extra product at coincident nodes. Multiplying the seven inactive phi kernels gives the complete ordinary K5 envelope W times these two factors. Its integral over the full real gauge-fixed group nodes is uniformly finite: use the actual unit-net Voronoi product-cell comparison for W from the earlier all-Cartan proof, integrate the actual two-edge path by successive leaves on each bounded product cell (each inverse radius is integrable against the H³ radial volume), and sum the finite global W cell weights. This includes nested collisions and full Lorentz infinity. Consequently
 0<A_j≤ C (2j+1)^(-3/2)
 with C independent of j and real gamma. The power comes from the exact three normalized bivalent intertwiners per actual vertex, not a guessed spin asymptotic. It is an upper bound, not a claim of a sharp large-j asymptotic; the positivity is from the separate integrated projection trace argument, not this absolute estimate.

## True half-amplitude radial weights and positive conditional moments

In this specified physical cut/exterior channel define
 q_j=d_j^5 A_j^6 ,
 where five is the count of actual free half face weights and six the actual vertex count. These are strictly positive exact original sewn coefficients. The just-proved bound gives
 0<q_j≤C' d_j^(-4).
Thus their sum Z_0=V_0(cut=0) is finite with a uniform upper bound, and bounded below by its strictly positive trivial term A_0^6. The genuine half radial tail is bounded by C(1+K)^(-3), much stronger than the conservative full all-spin tail for arbitrary labels/geometries. For every real moment degree q<3 with q≥0,
 sum_(j>K) (1+j)^q q_j ≤ C_q (1+K)^(q−3);
 in particular the internal label has finite first and second moments, uniformly on compact real gamma intervals (indeed the upper moment estimates are absolute and uniform in real gamma). The third moment is not established by this estimate: its upper envelope is only harmonic, not a lower bound or divergence proof.

We distinguish the meaning of these positive quantities. The complete original zero-exterior reflected kernel diagonal is K_f(0,0)=sum_s |V_0(s)|², so the true orthonormal **cut** labels have a normalized Born distribution in its genuine cut vector V_0/||V_0||. The all-zero cut event has positive probability |Z_0|²/K_f(0,0), bounded below by a positive constant from A_0^12 and the established exterior-uniform full coefficient bound at B=1. No cut projector was inserted to prove the complete amplitude's existence or the lower diagonal inequality. Conditioning on this physical cut event yields the positive expansion of its half amplitude just classified.

One can define actual internal radial observable insertions in that conditional reflected sector: multiply the true single representative free spin label in the left half by a bounded scalar function f(j); equality of its five labels on that channel makes the representative immaterial. Its exact conditional reflected insertion normalized by the no-insertion coefficient is
 omega(f) = [sum_j f(j) q_j]/Z_0 .
This is a positive normalized functional on the commutative bounded functions of the actual common half spin label, justified by absolute summation of the genuine physical vertex products. It is not a Born probability for an arbitrary single unreflected half-history measurement. It is a positive radial observable functional of the stated reflected cut-conditioned sector; if insertions are made in both actual halves, the exact reflected coefficient factorizes here into the product omega(f)omega(g). No positivity of path coefficients off this special channel is asserted. The stronger radial tail proves that the indicated unbounded first/second moment insertions also converge there.

In the ordinary area convention the genuine constituent internal triangle area is proportional to sqrt(j(j+1)), with its specified physical area unit (A_* = 8pi |gamma| l_P²). For nonzero gamma this is a nonnegative increasing function with a positive value at j=1/2. The exact normalized j=0 and j=1/2 weights are both strictly positive: the former A_0^6, the latter 32 A_(1/2)^6. The uniform quantitative adjacent term lower bound from the previous true physical projection argument and the just-proved uniform Z_0 upper bound give positive lower bounds on their two normalized weights p0,p1 for gamma in any fixed compact real interval. Thus the genuine channel spin mean is ≥p1/2>0, its variance satisfies
 Var(j)=1/2 sum_(i,j) p_i p_j (i−j)^2 ≥p0 p1/4>0 ,
 and both finite. The actual triangle-area mean is ≥p1 A_* sqrt(3)/2, its variance ≥p0 p1 (3/4) A_*², and both finite by the same q<3 moment bound. (At gamma=0 the conventional area unit vanishes, not the spin probability or spin variance.) This is a controlled nonvanishing quantum radial fluctuation of the actual unmeasured positive reflected kernel in a real finite physical sector, not a semiclassically forced classical Regge length or a proof of analogous full-volume metric moments.

Lean EPRLReflectedHalfMoments checks the actual five-weight/six-vertex/three-bivalent exponent −4, finite-degree threshold and true variance lower term. The original operator/HS trace bound on the complete K5 Haar integral and the reflected cut observable normalization are analytic derivations using the established physical triangle positivity and absolute sums.
