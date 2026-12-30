[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Genuine unpolarized Gowdy normal-mode metric backreaction: conserved target charge cancels the naive leading singular energy

The cross-polarization Fock result found powerful canonical particle growth at generic Kasner velocity, and physical shape growth even when canonical particle count is zero. One cannot infer the backreaction on the physical longitudinal metric from its coordinate Q kinetic energy alone. Using the actual hyperbolic wave-map target in Fermi coordinates and fixing its exact conserved longitudinal charge, we obtain a quadratic cancellation of the entire leading singular normal-mode energy in the spatially averaged λ equation. At the special conformal Kasner velocity, the charge-fixed quadratic response of each positive-frequency normal vacuum mode is constant even while its physical orbit-shape variance diverges. This is a true geometric metric-response distinction, not a calculation in an unrelated scalar model.

## Actual target Fermi coordinates and exact field equations

For the vacuum unpolarized Gowdy areal metric, the target metric is dP²+e^(2P)dQ² = (dY²+dQ²)/Y² with Y=e^(−P). Around its vertical homogeneous geodesic use Fermi variables
       P=u+log cosh w,    Q=e^(−u) tanh w .
The actual differentials are dP=du+tanh(w)dw and e^P dQ=−sinh(w)du+sech(w)dw, whose squared sum equals
       dw²+cosh²(w)du² .
The exact finite algebra is verified in Lean from cosh²−sinh²=1. The normal coordinate w at linear order is the invariant orthogonal target displacement e^P δQ from the previous cross-polarization analysis. The background is u₀=v log t+P₀,w=0, λ₀=v² log t+const.

The real vacuum wave-map action in these coordinates (overall fixed factor suppressed) is t[ w_t²−w_x²+cosh² w (u_t²−u_x²)]. In particular u is an exact Killing coordinate, and
        ∂_t(t cosh² w u_t)−∂_x(t cosh² w u_x)=0 .
The spatially integrated target charge is conserved, with background value v times the period. The actual metric Einstein quadratures become
 λ_t=t[w_t²+w_x²+cosh² w(u_t²+u_x²)],
 λ_x=2t[w_t w_x+cosh² w u_t u_x] .
There is no external scalar matter here: these are both genuine unpolarized gravitational modes, and λ reconstructs the quotient metric.

Consider a pure first-order normal perturbation w=εW+O(ε³) and longitudinal response u=u₀+ε² Z+O(ε³), choosing no independent first-order longitudinal mode. The leading W obeys the real cross-mode equation W_tt+t⁻¹W_t−W_xx−v² W/t²=0, matching ξ=√t W potential 1/4−v². At quadratic order the exact conserved charge says
       t <Z_t> + v <W²> = C,
where <> denotes normalized spatial average and C is a constant fixed by the second-order initial longitudinal momentum choice. Setting C=0 fixes the perturbed target charge to the background value at this order, not an arbitrary deletion of a metric term. The actual averaged quadratic λ response is
 <δλ_t>₂ = 2v<Z_t> + t <W_t²+W_x²> + (v²/t)<W²>
          = t<W_t²+W_x²> − (v²/t)<W²> + 2v C/t .
The sign reversal of the curvature term is the actual backreaction of the longitudinal field enforcing charge conservation. The second equality (cleared by t) is exactly verified in Lean. Computing the positive cross-mode contribution with u artificially frozen would miss it. The physical spatial periodicity condition on λ_x is the remaining total momentum; for standing waves or the translation-neutral paired Fock packets it vanishes exactly at this order (the integrated Z_x term is absent).

## Exact residual per physical normal Fourier mode

For a nonzero spatial Fourier mode k write ν=|v|>0 and the complex normalized normal solution W_k=u_k/√t from the previous positive-frequency oscillator. In the fixed-charge C=0 averaged response use, up to the fixed common Fourier/quantum mode normalization,
        L_k(t)= t (|W'_k|²+k²|W_k|²) − (ν²/t)|W_k|² .
The earlier physical shape growth W=A t^(−ν)+… appears to produce a large positive kinetic contribution ν²|A|² t^(−1−2ν), but the last term cancels it identically. The next orders can be derived without an energy-sign assumption.

For ν≠1 the first singular Frobenius correction is
 W=A t^(−ν)(1+c t²+…)+B t^ν(1+…),    4(1−ν)c=−k²,
with logs in subordinate terms at integer resonances. The leading residual in the singular branch is (k²−4νc)|A|² t^(1−2ν)=k²|A|² t^(1−2ν)/(1−ν). The interference between the two leading branches is −4ν² Re(A* B) t⁻¹. Consequently:
 * if ν>1, L_k(t)~−k² |A|² t^(1−2ν)/(ν−1), a negative quadratic correction at fixed charge (not a negative total nonlinear Gowdy energy);
 * if 0<ν<1 and Re(A*B)≠0, the t⁻¹ interference is leading; if that real part vanishes, the displayed t^(1−2ν) singular-branch residual is leading. The regular branch's analogous leading derivative and curvature contributions cancel as well;
 * at ν=1 the singular correction is c t log t with c=−k²/2, yielding leading 2k² |A|² t⁻¹ log t (plus O(t⁻¹)). Here use the exact resonance role, not the divergent 1/(1−ν) expression.
The derivative coefficient and residual identity are elementary: Lean verifies (1−ν)(k²−4ν c)=k² under the actual Frobenius relation. Other less singular terms at integer resonances cannot upset the ν>1 leading order, and the Wronskian normalization guarantees the leading A≠0 as in the preceding Fock result. These are per-mode quadratic asymptotics, valid for every fixed nonzero k until perturbation theory itself becomes unreliable near t=0.

The physically illuminating conformal case ν=1/2 has u_k=e^(−i|k|t)/sqrt(2|k|) exactly (up to fixed phase), W_k=t^(-1/2)u_k. Then
 t|W'_k|²=(1/(2|k|))(1/(4t²)+k²),
 t k²|W_k|²=|k|/2,
 (ν²/t)|W_k|²=1/(8|k|t²),
and hence L_k=|k| exactly at all t. The normal target-shape variance still grows as t⁻¹/(2|k|), while this true charge-fixed averaged metric-response contribution in the positive-frequency state is constant and canonical particle count is exactly zero. One cannot read any one of these three quantities as an equivalent measure of dynamical backreaction or singularity resolution.

## Quantum and physical scope

For every finite mode cutoff, the same quadratic field equations and averaged identities hold in symmetrized operator expectations (or with one consistent reference normal-ordering subtraction throughout); the conserved target charge determines the longitudinal zero-mode response, not an independent assumed q-only contribution. The translation-neutral physical pair states obey the required periodic metric constraint. The displayed constant-mode/vacuum contribution can be normal ordered away consistently in the conformal benchmark, though shape fluctuations remain. A full cutoff-independent quadratic metric operator near t=0 requires renormalizing the sum of ultraviolet normal-mode contributions with the same charge prescription; we do not sum the fixed-k asymptotic blindly or infer continuum nonlinear quantum wave-map dynamics. Likewise the formal negative correction in one regime does not imply the total positive exact λ_t changes sign: the perturbation series eventually ceases to be uniform as ε W grows.

This is an actual invariant second-order Einstein metric reconstruction effect of the two-polarization vacuum system. It provides a stronger target for LQG polarization observables than a simple particle-energy proxy, while leaving scalar-Hamiltonian quantization and complete nonlinear singularity behavior open.

**Grade:** exact hyperbolic target Fermi metric, charge-eliminated λ response and residual coefficient arithmetic checked in Lean; perturbative field equations, mode asymptotics and finite-cutoff physical interpretation analytical.
