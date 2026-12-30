[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# An exact off-center matter flow: two genuine dust clocks approach local Milne geometry with different transverse ruler speeds

This is a nonlinear noncentral solution of both original Einstein reference-matter prescriptions at Λ=0. On the finite-tilt positive-density family established below, their common initial gravitational geometry does not select a common asymptotic transverse expansion rate. For a weak signed gradient q the dimensional difference is (16/27)H|q|³+o(H|q|³). The initial markings of the transverse torus are fixed; this is not a comparison between unrelated unnormalized Milne coordinates.

## Similarity family without a reflection plane

Use the flat spatial metric and K_ij=−H(r)δ_ij with H=h/(1−qhr)>0, so H'=qH², on its open radial half-line, h>0 and 0<|q|<3/2. The same initial constraints give gE=3H² and gj=2qH², g=8πG, and the corresponding Brown drift 2q/3 is timelike. This exact nonperiodic family is a smooth spacetime on compact interior material tubes, not a claim that its singular spatial endpoint extends to global regular periodic data. Transverse coordinates may be periodically identified.

In the Gaussian material metric −dτ²+A²dr²+B²(dy²+dz²), write s=H(r)τ, B'=v, A'=l, where primes now denote d/ds. Set W=B_r/A=qH F. The full plane Einstein components derived in canonical-dust-plane-shell-mass.md and the angular equation give the REGULAR system
    B'=v,       2Bv'=−v²+q²F²,       F'=1/(A² B),
    A'=l,       B l'=−lv−Av'+q²(F+sF'),
    A(0)=B(0)=v(0)=l(0)=1,          F(0)=0.
Here the angular derivative really is W_r/H²=q²(F+sF'); it is not a center truncation. Let Z=s v−A F. Direct differentiation with these equations gives B Z''+v Z'+v'Z=0 and Z(0)=Z'(0)=0. Thus the required full spatial identity W=B_r/A holds identically. The remaining time Einstein constraint defines the normal energy; its conservation follows from Bianchi and the displayed radial momentum conservation. All launch constraints have the prescribed values. Smooth local ODE existence is immediate at s=0; dividing by F is used only later, for s>0.

Let p=Bv². Then p'=q²vF², so p=1+q²∫₁ᴮ F² dB≥1 on the expanding branch and v cannot turn over through zero. Also F'=F²/(s² p) and F=s−3s²/2+O(s³) at launch, giving
    1/F(s)=1/s+3/2+I(s),   I(s)=∫₀ˢ [1−1/p(t)] dt/t² .
Therefore 0<F≤s/(1+3s/2)<2/3. From p≤1+(4q²/9)(B−1), D=(1+3s/2)^(2/3), we obtain
    1/√B≤v≤1,     D≤B≤1+s,     A=s v/F ≥(1+3s/2)/√(1+s)>0.
On each finite interval away from zero F is bounded below, A is bounded above, and the derivative of AF=s v bounds l there. The original regular system consequently extends for ALL s≥0 with positive A,B on each fixed material line. The coordinate half-line caveat still applies; this is not a global geodesic completeness theorem.

## Positive late speed, genuine clocks, and the marked Milne kinematics

F increases to a strictly positive F∞<2/3 (the inequality is strict since q≠0). Cesàro averaging p=1+q²∫₁ᴮ F² dB gives
    lim B'_G=|q| F∞,      B_G/s→|q| F∞,      A_G/s→|q|.
In contrast boost to the orthogonal comoving Brown frame, with ζ=(2q/3)/√(1−4q²/9), Γ=√(1+ζ²). Its initial orthogonal time T₀(r) satisfies T₀'=−ζ, W_B=ζ H is conserved, and m_B=H²/2 by the all-shell mass identity. In its elapsed proper time s=H(r)(T−T₀(r)), the exact Brown solution is
    B_B=f(s),     f'=(1/f+ζ²)^(1/2),     f(0)=1,
    A_B=f'(s)(q s+ζ)/ζ
with A_B the orthogonal comoving radial coefficient. Its formula follows by differentiating f at fixed T, not at fixed elapsed proper time. It stays positive, its rest density 2m_B'/(g B_B² ∂_r B_B) is positive, and
    lim B'_B=|ζ| > 2|q|/3 > |q| F∞,       A_B/s→|q|.
Thus there is an exact, nonperturbative strict difference of the transverse proper velocities normalized by their common initial H. It is retained even when a constant rescaling of unmarked transverse coordinates would make the asymptotic metric look identical.

A reality check matters: for large initial q the Gaussian signed normal energy is NOT assumed positive forever just because its rulers stay regular. For the explicit physical family 0<|q|≤1/10 it is positive throughout, so the solution never changes the Gaussian absolute-scalar Hamiltonian sheet. With ρ=g E A B², normal stress conservation gives exactly
    ρ/H²=3−2q² [s/A²+∫₀ˢ dt/A(t)²].
Indeed ∂τρ=−2∂_r(H'/A²), and integrating its similarity form gives this identity. Bounds sufficient to avoid any numerical integration are as follows. From v≤D^(-1/2)+2|q|/3 one obtains B≤D+2|q|s/3. Consequently A^(-2)≤(1+3s/2)^(-4/3)+(2|q|/3)s/(1+3s/2)². For |q|≤1, p−1≤q²s³/3 for 0<s<1 and I∞≤q²/6+1. Hence F(1)≥3/11; for s≥5, B≥4, B(1)≤2 and the p-integral gives v≥|q|/6. Then A≥|q|s/4. Split the A^(-2) integral at |q|^(-3): it is at most
    2+(8|q|/27) log(1+3|q|^(-3)/2)+16|q| <3.85  (0<|q|≤1/10).
Here |q| log(1+1.5|q|^(-3)) is increasing on that small interval. Also s/A²≤2/3+8|q|/27. Thus ρ/H²>2.9, and the normal momentum magnitude satisfies 2|j_orth|/E=4|q|H²/(Aρ)<1. These are genuinely regular positive-density, timelike configurations of both original dust descriptions. Ruler solutions and their speed inequality algebraically extend to all |q|<3/2; outside the indicated positive range we do not infer a global ordinary Gaussian-clock sheet solely from the ODE.

On fixed compact radial tubes, divide the spatial metrics by τ² and use ρ_r as a new radial coordinate with dρ_r=|q|H(r)dr. Then H/h=exp[sgn(q)ρ_r]. A constant transverse normalization makes the limit dρ_r²+exp[2sgn(q)ρ_r](dỹ²+dz̃²), the horospherical metric of curvature −1. The Brown time offset changes the shift by a bounded function, not this leading metric. The Gaussian equations give s v'/v→0 and sF'/F→0, so s A'/A→1; the angular equation then gives s² A''/A→0, and s² B''/B→0. The Brown explicit ODE gives the same proper-rate limits. These statements on compact tubes justify the twice-spatially-differentiated rescaled metric and the asymptotically isotropic proper expansion: the late geometry is locally Milne in that precise leading sense, not exactly flat at finite time. The Brown/Gaussian limiting B/τ values still differ when measuring area of a fixed initially marked orbit.

## Weak tilt: a computed cubic memory rather than just a qualitative inequality

At q=0, B=D, v=(1+3s/2)^(-1/3), F=s/(1+3s/2). On every compact s-interval the regular ODE and smooth dependence give the q² coefficient of I(s). It persists after s→∞: for s≥1, p−1≤Cq²(s^(2/3)+|q|s), from the uniform bound on v and F. Split the omitted tail at |q|^(-3). Above that split, ∫[1−1/p]ds/(q²s²)≤|q|. From fixed S up to the split it is at most C S^(-1/3)+C|q| log(|q|^(-3)/S). Near zero the cubic p−1 bound above is integrable. Thus the compact coefficient can legitimately be integrated to infinity. Using p'=q²vF² and exchanging nonnegative integrals at zero tilt,
    lim_(q→0) I∞/q²
        =∫₀^∞ t(1+3t/2)^(-7/3)dt
        =(4/3)∫₀¹(1−x³)dx=1,     x=(1+3t/2)^(-1/3).
It follows that F∞=2/3−4q²/9+o(q²); |ζ|=2|q|/3+4|q|³/27+o(|q|³). Therefore the difference of the two true late transverse proper velocities is
    (dB_B/dτ)_∞−(dB_G/dτ)_∞ = H(r) [(16/27)|q|³+o(|q|³)] .
The signed gradient can be reversed without changing this speed memory. This is a controlled comparison of two solutions of the established reference-matter equations, not a new gravitational Hamiltonian.

## Remaining mass and absence of a marginal orbit on this genuine family

A separate radial constraint fixes whether the declining Gaussian shell mass can actually reach zero in this solution. At Λ=0 the normal Hamiltonian and radial momentum equations give 2∂_r m=g B²(E B_r+j_r Ḃ). Directly differentiate m=B(Ḃ²−W²)/2, replace Ḃ_r−ȦB_r/A by gB j_r/2 and use the normal scalar constraint for the remaining curvature and expansion terms. For M=2m/H², N=ρ/H², the similarity identity and the previously established proper-time mass flux give
    M+sM'/2=v/A+N F/2,             M'=−2q² F³/(s²v²)<0 .
As s→∞, v/A=F/s→0 and s²M'→−2F∞. The charge conservation formula gives N∞=3−2q²∫₀^∞A^(-2)ds>2.9 in the stated positive branch. Hence M∞=N∞F∞/2>0 and M=M∞+2F∞/s+o(1/s). Every regular Gaussian line here loses orbit mass but never crosses marginality; the Brown line retains M=1. For q→0 the integral of A^(-2) tends to ∫D^(-2)ds=2: the compact ODE limit is uniform, and the tail bound used above from S up to |q|^(-3) is O(S^(-1/3))+O(|q|log(1/|q|)), with remaining tail O(|q|). Thus M∞=1−2q²+o(q²): a definite quadratic missing fraction of the initial marked orbit mass, distinct from the cubic memory in speed. This is not loss of the conserved total reduced Hamiltonian.

There is also a nonvanishing local CURVATURE diagnostic beneath the leading Milne metric. For Brown, the radial mass constraint gives R_B=gE_rest=2qH²/[B_B² f'(q s+ζ)]; thus R_B∼2H²/(c_B³s³). For Gaussian the trace gives R_G=gE=H²N/(A B²); since N∞=2M∞/F∞, R_G∼2H² M∞/(c_G³s³). The ratio of these actual curvature scalars at equal late proper ages tends to M∞(c_B/c_G)³=1+(2/3)q²+o(q²) at weak tilt. In either spacetime the transverse orthonormal Riemann sectional component is 2m/B³, and the spherical/planar warped-product trace decomposition gives C_yzyz=2m/B³−R/3 (indices orthonormal). Indeed both transverse Ricci components are R/2, including for the Gaussian momentum-carrying stress. The isotropic two-dimensional orbit forces the 4D warped-product Weyl tensor to have only its one electric scalar, with C_abcd C^abcd=12 C_yzyz² by trace-freeness and sectional multiplicities. Since 2m/B³∼R/2, each clock has lim_(s→∞)(C_abcd C^abcd/R²)=1/3 at every fixed 0<|q|≤1/10. In contrast q→0 first gives exactly the flat FLRW geometry and identically zero Weyl invariant. Both curvatures decay in absolute units; the two orders of limits differ for this normalized tidal fraction. This is distinct from an optical normalization effect.

The true [HLL graph](https://arxiv.org/html/2005.00883v3#S2.SS2) short-time jet benchmark and its regular ordered semiclassical/refinement meaning are given in canonical-dust-plane-shell-mass.md. The exact half-line similarity coefficients at any interior label can be matched by smooth local initial jets. This note does not claim one finite graph follows the nonlinear exact solution to infinite proper time, or that a smooth periodic extension equals the full similarity spacetime at all late times. Lean verifies the angular-equation constraint propagation, exact p/F identities, transformed integral and cubic coefficient; the global ODE, positivity and asymptotic limit are analytic.
