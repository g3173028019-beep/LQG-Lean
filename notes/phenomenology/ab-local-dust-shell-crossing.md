[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Sharp shell-crossing criterion and a smooth, low-curvature untrapped counterexample in the actual 2025 covariant spherical dust collapse model

This is a distinct **local nonhomogeneous** canonical theory, not AOS. Use Alonso-Bardaji, [Formation of nonsingular spherical black holes with holonomy corrections, arXiv:2410.20529v2 (2025-06-04)](https://arxiv.org/html/2410.20529v2), published PRD 111, 084023. It constructs an anomaly-free local covariant Hamiltonian (5),(11),(12), identifies the structure function with the inverse radial spatial metric, and fixes a conformal factor from the accepted Darmois matching plus regularity prescription. The paper explicitly leaves shell crossings r'=0 to future work (§IV.A). We derive an exact all-time shell-crossing criterion in its actual marginally bound solution and construct smooth genuine constraint initial data that exhibit a Ricci scalar singularity at finite time while still far outside the apparent horizon. This does not contradict its avoidance of the different shell-focusing boundary r=2\barλm; it bounds the applicability of that singularity-resolution mechanism to real nonhomogeneous dust profiles.

**Result.** Fix b=\barλ=λ²/(1+λ²)∈(0,1), κ=0 and positive increasing local mass m(x) and initially monotone radius r₀(x). Let y₀=r₀/(2m)>b; write
    F(y)=(y−b)y^(−3/2),    I'(y)=1/F(y),    J(y)=y/F(y)−I(y).
If y₀>3b, a shell remains strictly ordered through its entire formal collapsing evolution iff
    J(3b)+I(y₀)+(m/m')I'(y₀)y₀' > 0 .
Equality gives a tangential zero of r' and still a physical divergence when m'>0; strict negativity yields a first crossing at y>3b and another zero later in the formal (already singular) continuation. If y₀≤3b initial strict ordering suffices. In the initial areal gauge r₀=x (or scaled dimensionless x) and p=x m'/m>0, for y₀>3b the criterion is exactly
    p < p_crit(y₀) := y₀/[F(y₀)(J(y₀)−J(3b))],
with p_crit>3 and tending to 3 as y₀/b→∞. Thus a nonincreasing initial mean density (p≤3) is a clean sufficient condition in this sector, but initially smooth positive density alone is not. 

A specific finite-mass cloud with all initial spheres regular/untrapped and the precise accepted vacuum matching conditions violates this criterion at an interior shell: introduce an arbitrary length L, comoving x∈[0,2], physical initial r₀=L x and m(x)=L x³(1+x²)/200, b=1/2. At x=1 the shell first crosses at y∈(18,49/2), hence r/(2m) is between 18 and 24.5, entirely **outside** its trapping horizon y=1. Here the actual invariant matter density and scalar curvature diverge. L can be arbitrarily macroscopic, so this is not an initial Planck-curvature artifact.

## 1. Actual original constraint system and reduction, not an assumed LTB metric

Use precisely the local pairs (K_x,E^x),(K_φ,E^φ),(φ,P_φ) of (4),(10), vacuum diffeomorphism (5a) D_g=−E^{x'}K_x+E^φ K_φ', Hamiltonian density (5b), with holonomy sin²(λK_φ) and mixed sin(2λK_φ), and local matter (11) D_m=φ' P_φ, H_m=P_φ√(1+F_str φ'^2). The mass function (6) reads
    2m/r = 1+sin²(λK_φ)/λ² − (E^{x'}/(2E^φ))² cos²(λK_φ),
    r²=E^x .
Its exactly closed structure function (8) is
    F_str=Ω²(1−2b m/r) E^x/(E^φ)² .
This F_str (unlike the shorthand F(y) below) is the true inverse radial metric and characterizes the Lorentzian sector. We retain the paper's matching choice (35) Ω=√(1−2b m/r); hence F_str≥0 and no signature change is introduced in the domain. The matter time gauge φ=τ gives N=1, time-independent m(x) fixes N^x=0 when m'>0. The actual independent scalar κ from (17) satisfies (37b), and κ=0 is invariant, not a frozen non-solution. Equation (37a) then yields the exact collapsing branch ε=+1 of the paper:
    ṙ=−√(1−b) (1−2b m/r) √(2m/r),  ṁ=0 .
The metric (36) on this selected branch is
    ds²=−dτ²+(r')²(1−2b m/r)^(-3) dx²+r²dΩ² .
The true matter density is Eq.(39), ρ=√(1−b)(1−2b m/r)^(3/2)m'/(r² r'). The actual apparent-horizon invariant from Eq.(26) is
    (∇r)² = (1−2m/r)(1−2b m/r)² .
It is positive for y>1, zero at y=1, negative on b<y<1. In particular r'=0 need not be in a trapped region.

For initial κ=0 and regular monotone r, solve the two constraint variables explicitly. Set R=(r r'/E^φ)². Definition (17) gives R=1−b/y. Thus E^φ=r r'/√(1−b/y). The mass relation above then gives sin²(λ K_φ)=b(1−b)/(y−b²), strictly between zero and one for y>b. Choose the collapsing sign λ sin(2λK_φ)<0. The diffeomorphism constraint gives K_x=E^φ K_φ'/E^{x'}, and the matter Hamiltonian equation (13) reduces to P_φ=√(1−b)m', with the matter density positive. These fields satisfy the actual local D and H constraints using the mass-gradient identity (13) (the coefficient of H_g in that identity is nonzero here), so there is no artificial freedom in the shell example. They are initially finite and smooth on any fixed shell away from x=0; at the center m~x³, y₀~x⁻², K_φ=O(x), E^φ∼r r'~x, K_x=O(1), P_φ=O(x²); the ordinary smooth polar regularity and finite density hold.

## 2. Exact criterion from the continuous collapse equation

Fix one shell m>0, ε=1. Set y=r/(2m)>b and define
    F(y)=(y−b)y^(−3/2),
    I(y)=(2/3)y^(3/2)+2b√y
                         + b^(3/2) log[(√y−√b)/(√y+√b)] ,
so I'=1/F, I increases from −∞ at b to +∞. Direct integration of the actual ODE gives
    τ= (2m/√(1−b)) [I(y₀)−I(y)] .
This is Eq.(38) with the integration function chosen to specify r(0,x)=r₀(x). The shell decreases monotonically from y₀ towards b, reaching each strict intervening y at finite dust proper time but never the radius 2bm at finite time. 

Differentiate the exact time relation with respect to x at **fixed** dust proper time (not along one shell) and use r=2my:
    r'/(2m' F(y)) = J(y)+B_x,
    J(y)=y/F(y)−I(y),        B_x=I(y₀)+(m/m') I'(y₀) y₀' .
This equation is exact wherever m'>0, and extends by continuity up to the first zero of r'. The onset of shell crossing is an ordering problem between neighboring actual matter geodesics; differentiating solely along one collapsing shell would miss it entirely. Its full classification follows from
    J'(y)=−y F'(y)/F(y)²,
    F'(y)=(3b−y)/(2 y^(5/2)).
Therefore J decreases on (b,3b), increases on (3b,∞), and diverges at both ends: at b because y/F has a pole exceeding the logarithm in I, at infinity because J~(1/3)y^(3/2). It has exactly one strict minimum. The criterion in the first paragraph now follows by positive initial r' and the full monotone y evolution. In the equality case at y=3b, r' has a second-order zero in time (since J' vanishes, J''>0 and ydot≠0), not a benign non-crossing because the actual density denominator still vanishes.

For r₀=Lx, define p=x m'/m. Calculating y₀'=(1−p)y₀/x gives
    B_x=−J(y₀)+y₀/[p F(y₀)] .
This yields the stated p_crit if y₀>3b. To prove p_crit>3 for every y₀>3b, put H(y)=y/(3F)−J(y)+J(3b). Then H(3b)>0 and
    H'(y)=[F+2y F']/(3F²)=2b y^(-3/2)/(3F²)>0 .
The explicit asymptotic J~(1/3)y^(3/2), y/F~y^(3/2) yields p_crit→3 from above. This is an exact sharp quantitative criterion, not just a sufficient profile restriction. In particular initially nonincreasing mean density m/r₀³ (p≤3) suffices in this marginal sector for all future finite times, including the late approach to the shell-focusing boundary. This does not assert the same criterion for nonzero κ or a nonmonotone mass.

## 3. Explicit smooth cloud with untrapped curvature singularity, including accepted star matching

Choose b=1/2 (constant underlying λ=1) and m(x)=L x³(1+x²)/200 for 0≤x≤2 with r₀=Lx. Then 2m/r₀=x²(1+x²)/100≤1/5, so the entire initial cloud is strictly outside its trapping horizon. Its matter density is positive and finite even at the center, with m~x³ and regular radius r₀~x; initial curvature scales as L^-2 on compact subsets of the regular cloud. This is a physically admissible density increasing sufficiently rapidly in the chosen interior shell neighborhood, not a negative-energy artifact. At x=1, m=L/100, m'=L/25, p=4, y₀=50 and dimensionless z₀=y₀/b=100.

Under y=b z the functions y/F and I,J each acquire the common factor b^(3/2); use
    j(z)=z^(5/2)/(z−1)−(2/3)z^(3/2)−2√z−log[(√z−1)/(√z+1)] .
The first strictly monotone decreasing y branch's crossing condition is j(z)=j(100)−[100^(5/2)/99]/4. For √z=10,6,7 (z=100,36,49), the positive last-log magnitude lies strictly between 0 and 1, since (√z+1)/(√z−1)<2 and ln2<1. The rational lower/upper brackets checked in ABDustShellCrossing imply
    j(36) < j(100)−100000/(4·99) < j(49).
Since j increases for z>3, the first crossing is unique in this interval as the shell collapses from z₀=100. Thus y=b z lies in (18,24.5), strictly untrapped, and r_cross∈(0.36L,0.49L), far above 2m=L/50. It is reached in finite τ and is transverse (J' strictly positive there, ydot<0). As the first r' zero is approached on this shell from the regular chart, r'∼positive constant×(τ_cross−τ). Another shell might cross even earlier in the complete cloud; that would only make global regular continuation break down sooner. For the chosen shell the exact local evolution loses smoothness at the stated proper time if no earlier breakdown preempts it. The example never needed to push the regular dust solution through a prior crossing to establish that such a smooth global continuation cannot exist.

The boundary x=2 is a comoving star surface with fixed mass m(2)=L/5 and κ=0 everywhere. Match it to the **same** published vacuum theory with mass L/5 and b=1/2. The exact matching conditions (28),(33),(35) are satisfied; along the boundary the induced forms are explicitly h=−dτ²+r²dΩ² and k=r(1−2b m/r)^(3/2)dΩ² (Eq.(34)). Equivalently the boundary is the vacuum radial free-fall worldline of unit conserved energy in the corresponding metric; the induced radius and its normal derivative agree, and its normal proper acceleration vanishes in both charts. Thus no thin shell is being used to generate an interior crossing. The matching is valid wherever the pre-crossing dust spacetime is regular, and the centre and boundary are initially well defined. A finite density jump from positive dust to vacuum on the star surface is permitted by Darmois; if preferred one can smooth the mass profile near x=2 so m' vanishes there without changing the interior x≈1 construction.

## 4. Physical density and curvature divergence, not a mere radial coordinate artefact

The exact (39) gives ρ→+∞ on approach to the first shell crossing, since m'>0, r>2bm, and r'→0^+. To check curvature independently, derive the spacetime Ricci scalar directly from the true metric. Write Q=1−2bm/r, f(r,m)=−Q√(2(1−b)m/r), a=r'/Q^(3/2). Then
    R₄=2 ä/a + 2/r²[1+(ṙ)²−Q³] −4 Box₂ r/r,
    Box₂ r=−r̈−(ȧ/a) ṙ + (1/a)∂_x(r'/a).
The domain is r'>0, Q>0. Use ṙ=f, ṙ'=f_r r'+f_m m', r̈'= (f_{rr} f+f_r²)r'+(f_{rm} f+f_r f_m)m', and differentiate Q in proper time (m constant per shell). The resulting scalar is
    R₄ = 6 b m²/r⁴ [3+b−16 b m/(3r)]
        +(m'/r²r') [2+10b−12 z(1+3b−4z)],    z=b m/r .
This agrees with the actual **PDF** Eq.(40) at κ=0 (the arXiv HTML text rendering has omitted the factor b in one of its terms; PDF equation has it). We also independently derived the identity as above and the companion SymPy replay differentiates the complete physical metric rather than reading its sign off a rendered equation.

At a first marginal crossing y≥3b we have 0<z≤1/6. The bracket is strictly positive: ignoring the positive 48 z² term, 12z(1+3b)≤2(1+3b) leaves at least 4b>0. The remaining first term is finite because r is finite and nonzero. Hence R₄→+∞ at the first shell crossing with m'>0, including the threshold equality case y=3b. This is a genuine invariant curvature divergence, not merely a coordinate chart singularity. Since the specific smooth example crosses at y>18, its holonomy scale correction b/y is tiny there; the singular behavior is the familiar physical shell intersection not precluded by the model's large-curvature shell-focusing regularization. No smooth regular continuation of that original dust metric through this caustic can be inferred without additional matter dynamics. This does not refute a nonsingular solution for a restricted no-crossing mass profile, but it shows smooth initial data, covariance, positive metric structure and the accepted vacuum junction conditions alone do not ensure that all collapsing stars of the model form an everywhere regular spacetime.

Stock ABDustShellCrossing verifies the velocity derivative/margin algebra, exact mass profile derivative, rational first-root bracket and strict invariant coefficient sign. Local Hamiltonian solution, integral shell-crossing iff classification, positivity and curvature of actual spacetime are analytical, with independent symbolic differentiation of the original metric as support.
