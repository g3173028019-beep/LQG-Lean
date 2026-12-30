[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# From genuine thin surface fluxes to the AL electric heat: a weak-limit trichotomy

**Setup.** Fix one real embedded SU(2) graph Γ. At new distinct interior points p₁,…,p_N of a primitive arc e, place small transverse disks carrying a deterministic non-Abelian flux rotation g_m, with half-eigenangle β_m. Disks can be chosen private, piercing only the assigned arc of the finite test graph. Crossing signs are absorbed in g_m. The ordinary exponentiated surface flux is an actual unitary on the full AL Haar Hilbert space. No random external axes are chosen. Smooth Gauge invariance at the newly inserted points alone gives the noise law below; for AL it also gives a weak operator limit on the *full* embedded-graph Hilbert space. This is a representation-theoretic heat semigroup, not proper-time evolution.

## Exact conditional law and compression on every finite graph

Let H_m be the **original** prefix holonomy from the source of e to p_m and U its full holonomy. The new relative holonomy is the ordered product

    U_kicked U⁻¹ = ∏_(m increasing) H_m g_m H_m⁻¹.

Each independent rotation k_m at the fresh point sends H_m to H_m k_m⁻¹ and fixes the full old coarse coordinates, including all other H_i with i≠m. Smooth gauge rotations suffice because arbitrary prescribed finite values can be interpolated by a smooth gauge transformation. In any gauge-invariant probability measure on generalized connections, integrate over these compact rotations. For each fixed underlying sample the relative rotations are now independent and each is uniform on the conjugacy class of its corresponding g_m; conjugation by fixed H_m has no effect on this law. Thus the conditional distribution of U_kicked U⁻¹ relative to the **original coarse graph data** is the convolution of these class measures, and is independent of that data. Relative kicks on distinct primitive edges are independent as long as their new points are distinct. No claim of independence given the fine prefix variables themselves is involved.

The exact conditional multiplier in the doubled-spin d (=2j) sector is

    ∏_m r_d(β_m),    r_d(β)=sin[(d+1)β]/[(d+1)sin β]

with the usual continuous endpoint interpretation. This follows by Schur orthogonality or central averaging of the actual spin-j matrix. For instance the exact mean-square quaternion chord displacement on e is 2[1−∏_m cosβ_m]. In the genuine AL Hilbert space this conditional expectation is exactly P_Γ W P_Γ on each old Peter–Weyl block, with W the actual fine product of disk Weyl unitaries; on multiple old edges take the product of their multipliers. The formula also applies if the tested old functions carry endpoint color and are not singlets, since the averaged gauge transformations fix all old vertex data. For an arbitrary gauge-invariant probability one obtains the conditional cylinder law, **not** automatic unitarity of W in that representation.

The magnetic levels are −d,−d+2,…,d, so for a fixed d, writing c=d(d+2),

    log r_d(β) = −c β²/6 − c(c+2) β⁴/180 + O_d(β⁶).

For a sufficiently fine mesh the multipliers in each *fixed* spin sector are positive, so this branch of log is legitimate. The finite-size correction is controlled by Σβ⁴, not the number of arbitrary graph subdivisions. It also has a direct physical test: compare fundamental and adjoint attenuation. For a genuine heat time r_2³=r_1⁸. For a single sufficiently small nonzero kick, with x=cos²β,

    27x⁴−(4x−1)³=(1−x)²(27x²−10x+1)>0.

The last factor is positive since 27 times it equals (27x−5)²+2. Therefore any finite collection containing such a nontrivial kick, with all r_2>0 and no large angles, gives strictly smaller total r_2³ than r_1⁸, even when r_1 by itself has been matched to a heat time. The gap disappears at the expected quartic rate under critical refinement.

## Three physically distinct limits

Let the largest |β| tend to zero on each tested edge. Then

* If Σβ²→0, the coarse holonomy is asymptotically unchanged in mean square. In particular a volume-smearing rule with bounded local h, β_m=O(mesh interval), disappears in the bare gauge-invariant law. This includes a nonzero fixed smooth external color direction: no random directions in the prescription are needed. It does not hold for Abelian U(1), where conjugation cannot erase the direction.
* If Σβ²→σ∈(0,∞), the relative kick converges to the **ordinary SU(2) heat kernel** k_(2σ/3). Its jth multiplier is exp[−(2σ/3)j(j+1)]. The compact-group convergence follows on all finite representative functions, then on all continuous ones by density. The whole-edge orientation and endpoint gauge conventions commute with this result.
* If Σβ²→∞, every nontrivial fixed-spin multiplier tends to zero since its small-β logarithm has a strictly negative quadratic term. The limiting relative holonomy is Haar. It is not a rotation of finite angle.

For the ordinary full AL representation these are operator limits of bona fide products of the physical flux unitaries. Fix a positive background metric q and t>0. Direct the construction by (finite sets of test graphs, allowed maximum kick tending to zero); take a common adapted refinement at every stage. On each primitive edge distribute kicks at new private points with exact squared-angle sum (3/2)t length_q(e). Additional faces/disks miss all other tested primitive arcs. For a previously fixed coarse edge its later subdivisions have additive length; the spin label on a pulled-back coarse matrix coefficient is unchanged on each of its subdivisions. Hence the product along it has quadratic sum exactly the original target and log error bounded by C_d (max β²) t length_q(e), independent of how many subedges now occur.

On the dense finite Peter–Weyl cylinders, testing a pair on a common old graph yields convergence of all matrix elements to those of

    exp(−t H_q),    H_q acting by Σ_e length_q(e) j_e(j_e+1).

Every approximant is unitary, so the net converges in the weak operator topology on the full, possibly nonseparable embedded AL Hilbert space. The net, rather than an arbitrarily chosen countable lattice, is essential: it tests an arbitrary preassigned continuum graph. The convergence is not strong on any vector whose heat changes its norm. The construction is compatible with covariant transport of (q,Γ); a fixed q is not a diffeomorphism-invariant dynamical metric. For the subcritical variant let the intensity on every tested arc tend to zero uniformly relative to its length: the weak limit is I and unitary norm preservation then gives **strong** convergence to I. For the supercritical version use an intensity tending to ∞ times length, while continuing to force the maximum β→0: the weak limit is the projection onto the constant AL vacuum. It is again not a strong limit outside that line.

The result connects the standard cylindrical metric Laplacians of [Ashtekar–Lewandowski](https://arxiv.org/abs/hep-th/9412073) to genuine deterministic weakly scaled surface-flux operations. It differs from independently postulating Brownian edge holonomies. It also explains why the three-dimensional smooth-smearing action on the *framed* Gaussian mixture of regular-volume-triads-and-sharp-sheet-limit.md cannot be carried over with the same nonzero coherent drift to a bare local-Gauss-invariant vacuum. A color reference transforming at the insertion points changes which rotations are averaged.

**Native parts and boundary.** LQG.Kinematics.ALTrueFluxMeshHeat, SHA 2a0d18ef5430efcbb420b93f495ba92b8be4ecb61536e50ae79e3d51d44e3be0, proves the true doubled-spin magnetic second and fourth moment sums at all spins, plus the finite fundamental/adjoint defect polynomial. Existing finite graph tools provide genuine private punctures, path holonomy covariance and SU(2) Haar/character inputs. The conditional disintegration and nonseparable weak-limit proof are analytic as stated above, not represented as finished Mathlib proofs.
