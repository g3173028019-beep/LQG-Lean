[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual covariant effective electrovac with nontrivial EM coupling: exact first law, shifted extremality and local AdS2 threshold

Primary Yang, Zhang and Ma, [arXiv:2503.15157v3](https://arxiv.org/html/2503.15157v3), 18 Sep 2025, Phys. Rev. D **112**, 064049, doi:[10.1103/rvm2-hwx9](https://doi.org/10.1103/rvm2-hwx9). We select their model II with genuine nontrivial electromagnetic coupling X(μ)=1, Y(μ)=μ (Sec. III.4.2) and asymptotically flat Λ=0, not the trivial Y=1 models used in our previous Aretakis result. Start directly from the original Hamiltonian gauge/EOM relations (94b), (95), (96), (115), (117) and (124). Obtain a physical thermodynamic law, exact shifted mass-charge extremality, chemical potential and near-horizon charged scalar threshold. We use the lapse ratio itself, not an ambiguous intermediate exponent label in the evaluated expressions: in the general line element (119) its time-metric factor is the square of the lapse ratio. This follows directly from (94b). No new literature-correction claim is needed for the derivations.

## 1. Exact Hamiltonian-selected metric, mass equation and vector potential

Take Q>0, G fixed, quantum length ζ≥0. Denote the effective mass function by m(r) (source M_eff,II, distinct from its ADM integration constant M), and
    f=1−2Gm(r)/r, μ=1+ζ² f/r²,
    a=ζ²GQ², L(r)=N/√f .
The source's Schwarzschild gauge E²=r/√f and Hamiltonian Eqs. (95), (94b), (96) give respectively
    m_r = Q² μ/(2r²)
        = Q²/(2r²)+ζ² Q²/(2r⁴)−a m/r⁵,
    (ln L)_r = − Q² Y_M/(2r²) = a/r⁵, Y_M=−2ζ²G/r³,
    (A_t)_r=−Q L μ/r² .
Asymptotic time normalization L(∞)=1 and potential gauge A_t(∞)=0 therefore determine
    L(r)=exp[−a/(4r⁴)], A_t(r)=Q∫_r^∞ L(s) μ(s)/s² ds,
    ds²=−L² f dt²+ dr²/(μ f)+r² dΩ² .
All specific results here use these first-order Hamiltonian equations and this asymptotic normalization. In terms of the source's metric label e^g in (119) one sets e^g=L²; the proof does not require a separate evaluated g symbol. The integrating factor for the mass equation coincides exactly with physical lapse ratio:
    (L m)_r = L [Q²/(2r²)+ζ² Q²/(2r⁴)] .
As r→∞, L=1+O(r^-4), μ=1+O(r^-2), m→M and f=1−2GM/r+O(r^-2), so M is the asymptotic mass charge in the ADM metric (the quantum terms do not modify its 1/r coefficient). Q is the constant canonical EM flux from Gauss (87) and the leading Coulomb charge at infinity.

Specify a candidate outer horizon radius R>0 by m(R)=R/(2G). The exact ADM mass of that solution on r≥R is
    M(R,Q,ζ)=L(R) R/(2G)+∫_R^∞ L(r)[Q²/(2r²)+ζ² Q²/(2r⁴)]dr .
It is the unique exterior solution with that horizon radius by linear ODE uniqueness and asymptotic normalization. It is not obtained by inserting a guessed corrected RN potential.

## 2. Exact outer horizon criterion and thermodynamic area first law

Direct differentiation of f and the mass equation at f=0 gives
    f_r(R)=(1−GQ²/R²)/R .
Let r0=√G Q. For R>r0 this is a simple outer root with f positive immediately outside; for R=r0 it is double with
    f_rr(r0)=2/r0² .
The double-root sign follows by differentiating the exact equation
    f_r=(1−f)/r−(GQ²/r³)(1+ζ² f/r²).
For any r>r0 with f=0, the derivative is strictly positive, hence once f has become positive immediately outside R≥r0, it cannot first return to zero at larger radius (the derivative at such a first zero from the positive side would be nonpositive). Thus f>0 for all r>R and μ≥1 there, so this is a well-defined static exterior. The horizon in regular advanced coordinates has Killing surface gravity normalized at infinity
    κ = (1/2)L(R) √μ(R) f_r(R)
      = L(R)(1−GQ²/R²)/(2R) .
Here μ(R)=1 exactly, the Hawking geometrical temperature is T=κ/(2π).

Differentiate the exact mass representation at fixed Q,ζ. Using L_r=a L/r⁵,
    ∂_R M = L(R)/(2G)+L(R)a/(2G R⁴)
            −L(R)[Q²/(2R²)+ζ²Q²/(2R⁴)]
          = L(R)/(2G)(1−GQ²/R²) = κ R/G .
The two explicitly quantum derivative terms cancel exactly. Hence the horizon-radius part of the first law is κ dA/(8πG)=T dS with A=4πR², S=A/(4G).

For the charge term, use the primary mass ODE rather than attempting to differentiate its special-function closed form. Put u=∂_Q m|_R,ζ. With the horizon value held fixed u(R)=0, linear differentiation yields
    u_r = −a u/r⁵ + Q μ/r² .
Indeed the derivative of m_r at fixed m is Q μ/r², since μ only depends on m,r,ζ. The same integrating factor gives
    ∂_Q M = ∫_R^∞ L Q μ/r² dr = A_t(R)−A_t(∞)=:Φ_H.
For our sign convention Q>0 and A_t=positive Coulomb potential, Φ_H is the positive potential difference; its sign in a charged particle coupling follows the chosen gauge and charge conventions. This is the exact potential determined by the original electromagnetic Hamilton equation, not a postulated RN chemical potential.

Similarly at fixed Q,R allow ζ variation as a family of effective Hamiltonians. v=∂_ζ m has v(R)=0 and
    v_r=−a v/r⁵+ζ Q² f/r⁴.
Thus
    Ξ=∂_ζ M=∫_R^∞ L ζ Q² f/r⁴ dr>0
for ζ>0, nonzero Q. The strict sign uses the proved exterior f>0. Consequently the exact one-form identity
    dM=κ/(8πG) dA+Φ_H dQ+Ξ dζ
holds throughout this branch. At fixed ζ this gives the area entropy first law in the usual Hawking geometric normalization; it is not a microscopic counting claim. Because ζ appears in the effective Hamiltonian, the last term denotes comparison between theories with different ζ, not ordinary dynamical work within one fixed theory. Under positive length scaling R,Q,ζ→λ(R,Q,ζ) with G fixed, M→λM by the exact integral (Q measured in geometric charge units with G fixed). Euler's theorem gives the exact generalized Smarr relation
    M=2TS+Q Φ_H+ζ Ξ.
The strict positive last term distinguishes the actual nontrivial matter coupling from the classical relation. It also proves M increases with ζ at fixed R,Q.

## 3. Extremal mass shift: exact global branch, small/large quantum parameter

On R≥r0, ∂_R M is strictly positive for R>r0 and zero at r0, and M→∞ with R. Hence M_ext=M(r0,Q,ζ) is the minimum ADM mass on the outer-horizon branch. Conversely for any solution of the same asymptotically flat mass equation with a positive horizon, its largest positive root must have nonnegative derivative f_r, hence R≥r0 and M≥M_ext. The maximal root exists if there is any positive root because f→1 at infinity and the functions are continuous for r>0. Conversely every M≥M_ext is realized by the continuous monotone horizon-radius map. Thus this is an actual extremal threshold, not a formal local extremality condition.

Compare the extremal effective solution on r≥r0 to classical extremal RN m_cl(r)=Q/√G−Q²/(2r). Both match m(r0)=r0/(2G), but
    m_r−(m_cl)_r = ζ² Q² f/(2r⁴)>0
for ζ>0,r>r0. Integrating proves the strict exact result
    M_ext(Q,ζ)>Q/√G,
even though the degenerate horizon radius r0=√G Q is unchanged. An equivalent monotonicity proof is Ξ>0 at fixed r0 and Q. This is a shift of the ADM mass-charge threshold in the exact Hamiltonian family, not just a coordinate or horizon-radius correction.

Set s=ζ²/(4GQ²)>0 and u=r0/r. The exact dimensionless function is
    M_ext=(Q/√G) F(s),
    F(s)=(1/2)[exp(−s)+∫_0^1(1+4s u²)exp(−s u⁴)du].
The compact integral is uniformly regular for s≥0. Expanding its ordinary convergent small-s series gives
    F(s)=1+s/15−s²/126+O(s³).
For example the first coefficient is [−1+4/3−1/5]/2 and the second [1/2+1/18−4/7]/2, both independently exact finite rational calculations. Thus the leading shift is +ζ²/(60G^(3/2)Q) in ADM mass. Formal large-s behavior within this same effective family, changing variable t=s^(1/4)u and using the gamma integral, gives
    F(s)=(Γ(3/4)/2) s^(1/4)+(Γ(1/4)/8) s^(-1/4)+O(e^(-s) times polynomial in s).
This follows exactly by incomplete gamma tail estimates; no claim that the resulting tiny-charge/Planck-scale formal model is physically reliable.

## 4. Chemical potential differs even though local extremal throat does not

Because ∂_R M=0 at extremality, differentiating M_ext with respect to Q at fixed ζ gives the horizon chemical potential by the exact first law:
    Φ_ext=(1/√G)[F(s)−2s F'(s)].
The small-s expansion is
    √G Φ_ext=1−s/15+s²/42+O(s³).
In particular **mass to charge ratio increases while the extremal chemical potential initially decreases** relative to RN. The ordinary RN equality M_ext/Q=Φ_ext is replaced by
    M_ext−Q Φ_ext=ζ Ξ_ext>0,
as follows from the positive Smarr correction at T=0. The large-s expansion gives √G Φ_ext∼(Γ(3/4)/4)s^(1/4), which eventually exceeds 1; continuity implies at least one crossing of the classical potential level along the formal extended parameter family. No uniqueness of that crossing or actual Planck-scale prediction is asserted.

There is a complementary local charged-wave result. At the exact degenerate horizon R=r0, μ=1, f''=2/r0², L_h>0 finite. Take r=r0+λ r0 ρ, t=r0 T/(L_h λ) and gauge A_t→A_t−Φ_ext. The near-horizon limit λ→0 is precisely
    ds²_NH=r0²(−ρ² dT²+dρ²/ρ²+dΩ²),
    A_NH=−Qρ dT ,
because A_t,r at the horizon is −Q L_h/r0². Thus the local AdS2 and sphere radii and electric field in the normalized AdS2 throat are unchanged from extremal RN, although the global mass and potential difference at infinity have shifted. For a *test* scalar of mass μ_s and electric coupling e in this fixed near-horizon geometry, using either consistent charge sign convention, its effective AdS2 radial boundary exponents are
    h_±=1/2±sqrt(1/4+μ_s² r0²+l(l+1)−e²Q²).
This follows directly from the charged wave operator: the constant asymptotic electric contribution to the dimensionless AdS2 effective mass is −e²Q². Its local AdS2 BF threshold is therefore the same as extremal RN. This is not a proof of a global charged instability or discharge rate, and does not claim an independently derived nonspherical coupled effective constraint. It clarifies that the global quantum shifts in extremal mass and electrostatic chemical potential do not arise through a change of the local leading AdS2 electric invariant in this actual matter coupling. In particular one must not identify a global electrostatic threshold inferred from A_t(R) with its local near-horizon gradient.

## Proof status

CovariantElectrovacExtremalFirstLaw.lean checks the finite exact cancellation and dimensionless coefficient identities. The linear ODE mass formula, ADM relation, horizon criterion, canonical first-law integrating-factor proof, global comparison, asymptotics, and near-horizon charged scalar reduction are analytical. These are exact properties of the specified covariant effective electrovac Hamiltonian; no full quantum entropy counting, microscopic Schwinger rate, exterior charged mode stability or nonlinear backreaction claimed.
