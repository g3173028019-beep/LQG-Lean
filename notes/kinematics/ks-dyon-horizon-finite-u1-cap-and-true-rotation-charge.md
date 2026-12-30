[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# A finite Maxwell cap measures dyonic Kerr–Newman rotation; the gravitational surface charge alone misses a definite share

Use the actual asymptotically flat, nonextremal Einstein–Maxwell Kerr–Newman solution, not a generic isolated horizon. Fix time orientation and a north-pole/period-2π axis marking. Geometric electromagnetic charges are q=(4π)⁻¹∫★F and p=(4π)⁻¹∫F; put s=q²+p²>0. Write r=r₊, x=a/r, B=A_H/(4π)=r²+a² and M for the mass in length units. For the actual parameters B+s=2Mr, J_total=Ma/G. As context see [Newman et al., original solution](https://doi.org/10.1063/1.1704351) and [Ashtekar–Beetle–Lewandowski, rotating isolated horizons](https://arxiv.org/abs/gr-qc/0103026). This finite measurement resolves the electromagnetic part excluded in the earlier vacuum-only Kerr discussion.

## Two finite fluxes, no magnetic-monopole potential patch

Measure the fluxes Φ_E(u)=∫_cap ★F, Φ_B(u)=∫_cap F for a marked northern cap down to latitude u=cos θ, 0≤u<1. This latitude is defined by its measured fraction of the horizon area, (1−u)/2, so Boyer–Lindquist coordinate values need not be supplied. For a purely electric seed the regular azimuthal potential is A_φ=qra(1−u²)/(r²+a²u²). Stokes gives its magnetic cap flux. The electric pullback has density qB(r²−a²u²) sinθ/(r²+a²u²)²; integrate the derivative of u/(r²+a²u²) to get its cap flux. A real electromagnetic duality rotation then gives for arbitrary q,p, with ★²=−1,
Φ_E/(2π)=q L−p T,       Φ_B/(2π)=p L+q T,
L=1−u(1+x²)/(1+x²u²),      T=x(1−u²)/(1+x²u²).
These are fluxes of global smooth two-forms, not evaluations of a single globally defined monopole potential. In the chosen convention F→F cosχ+★F sinχ rotates (q,p) in the usual positive orientation. With a south cap or reversed axial orientation the sign convention must be changed consistently.

The combination z=(qΦ_B−pΦ_E)/(2πs)=T removes **all** even monopole contribution. At the hemisphere u=0, z is exactly signed x. At any marked 0≤u<1 its derivative is (1−u²)(1−x²u²)/(1+x²u²)²>0 for the physical |x|<1, so the physical root is unique. This gives
r²=B/(1+x²),    a=xr,    M=(B+s)/(2r),    J_total=x(B+s)/(2G).
The strict subextreme margin is x²<(B−s)/(B+s), equivalent to B²>4(GJ_total)²+s². This is a finite mixed matter-area recovery of the exact charge for this solution family, not a universal inverse theorem for arbitrary distorted electrovac horizons. It is ill-conditioned as s→0, where the earlier vacuum equatorial Barbero method rather than division by charge is relevant.

## If the magnetic observable is a compact U(1) Wilson, not a real logarithm

A probe of charge e on the cap boundary returns only exp(i e Φ_B); a large equator need not resolve the correct logarithm. With measured q,p one can select **one finite cap in advance**, not fit a winding integer afterwards: choose 0<u<1 with 2|e|(|q|+|p|)(1−u²)<1. Indeed 0≤L=(1−u)(1−x²u)/(1+x²u²)≤1−u and |T|≤1−u², giving |eΦ_B|<π for every allowed x. Its principal phase is then the actual flux, and the true electric cap flux gives z as above. On a nontrivial U(1) bundle the cap is a disk and the Wilson–curvature relation is well defined with the usual allowed probe charge; no global gauge potential is needed. Smaller caps improve branch safety but degrade precision by the displayed derivative, so this is not an infinite-sensitivity claim.

## Actual Maxwell contribution to the horizon rotation generator

For the pure electric seed the standard Hamiltonian electromagnetic term, in geometric Maxwell normalization, is J_EM=(4πG)⁻¹∫_H A_φ ★F with the axisymmetric regular gauge A_φ=0 on the poles. Direct substitution gives
J_EM=[q² x(1+x²)/(2G)] ∫_{−1}^{1} (1−v²)(1−x²v²)/(1+x²v²)³ dv
     =[q²/(4G)] [(1+x²)² arctan(x)/x² − (1−x²)/x],
with continuous value zero at x=0. For the second equality integrate by parts against d[v/(1+x²v²)]; the endpoints vanish and the integral becomes 2(1+x²)∫v²/(1+x²v²)³ dv. The substitution xv=tan y gives the displayed expression. The first formula makes its sign transparent: it is strictly the sign of x for q≠0 and x≠0. For small x, J_EM=(2q²/(3G))x+O(x³). In the dyonic case the **difference between total and geometric normal-bundle charge** is the same expression with q²→s: rotation of the Maxwell field leaves the metric, total J and geometric contribution invariant. This avoids introducing a spurious string-dependent split by integrating a global A that does not exist for p≠0. Thus repeating the vacuum horizon normal-bundle/Barbero angular-momentum formula alone undercounts the signed total by a concrete, nonzero amount for a charged rotating hole; the finite Maxwell cap reconstruction measures the total instead.

**Grade.** Stock Lean checks the duality cancellation, true finite-latitude divided difference, electric flux primitive, extremality factorization and Maxwell integration-by-parts numerator. Stationary Maxwell geometry, normalized integrals, compact-holonomy unwrapping and surface charge are analytic. These are classical electrovac observables compatible with flux/holonomy variables, not an isolated-horizon microstate count or a quantum prediction.