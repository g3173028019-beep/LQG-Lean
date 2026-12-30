[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual AOS exterior: three inequivalent mass readouts, polynomial orbital crossover and no massive escape to infinity

Use the exact matched AOS metric and notation of aos-radial-null-energy-budget.md, from [arXiv:1806.02406v4](https://arxiv.org/html/1806.02406v4) Eqs.(5.13)–(5.18). Compare the authors' clarification [Ashtekar–Olmedo 2020, arXiv:2005.02309v3](https://arxiv.org/html/2005.02309v3) §IV.C: they deliberately define an asymptotic energy for the **unbounded-lapse** exact Killing field and acknowledge the unit asymptotic translation charge is zero. We distinguish that generalized energy from ordinary spatial ADM, usual local Komar mass and actual geodesic measurements. This is not a claim that they used a unit-lapse mass definition or that the entire AOS effective interior is invalid.

For every finite nonzero d=γ²δ_b² with b₀=√(1+d) sufficiently close to one (the macroscopic prescription), and q=γL₀δ_c/(8m)<1, define ε=b₀−1. Actual areal radius r=√p_c and Killing norm squared F as before. Concrete results:

* Ordinary geometric Misner–Sharp mass and the unit-lapse spatial ADM surface integral both tend to **zero** on the same asymptotic slice, while the Killing-lapse weighted mass tends to precisely m/G, in agreement with the authors' specified generalized energy. The ordinary Komar mass of the exact Killing field instead diverges positively, with magnitude ∼ const·r^(1+ε). All three are finite and nearly the usual m/G near the horizon or on any fixed r/m macroscopic band; their distinctions are nonuniform large-radius physics. None is merely a coordinate-component convention.
* There is a much earlier, **polynomial** physical orbital crossover than the exponential scale needed for order-one deviations in the metric/redshift. In the double scaling x=ε r/(2m)>0 fixed as m→∞ with the published area-gap parameters, the squared speed of a circular timelike orbit measured by a local static observer obeys
      v_c²/ε→1+1/(2x),      v_c²/[m/(r−2m)]→1+2x .
  This uses the same areal radius and a local velocity observable, so an exponentially large coordinate-distance redshift estimate does not bound *relative* errors in arbitrarily weak gravitational acceleration.
* The exact stationary lapse F increases strictly from zero to infinity throughout the exterior. **No massive particle of finite conserved Killing energy can reach this infinity**, in marked contrast to Schwarzschild. Every finite-energy outward radial timelike geodesic has a unique outer turning point, finite at fixed d. The energy e=1 (the classical marginal escape value in the nearly normalized finite exterior) turns already at r/(2m)∼[2ε log(1/ε)]⁻¹, polynomial in mass up to a log. At e>1 fixed the turning distance is exponentially large instead. These are actual trajectories of the effective metric, not an assertion about observationally large corrections on ordinary astrophysical scales.
* For fixed 0<ε<1 the total angular sweep of a null scattering ray whose turning areal radius tends to infinity approaches π/(1−ε), an excess πε/(1−ε), rather than the flat/Schwarzschild limit π. This is an invariant angle defined from symmetry spheres and ray directions in the optical geometry, not a standard asymptotically flat impact-parameter convention.

## 1. Exact exterior areal geometry and mass calibrations

Let u=C²−1>0, D=b₀²−C²=d−u. In the black exterior T>0, h=tanh[2(T−T_*)]>0 because q<1. Then dr/dT=r h and the actual areal metric is
    ds²=−F dx²+f⁻¹ dr²+r²dΩ²,
    f=g^{ab}∂_a r∂_b r=(u/d) h²,
    F=4m² d u/(r²D²).
The Misner–Sharp geometrized mass is exactly
    m_MS=G M_MS=r(1−f)/2 = r[D+u(1−h²)]/(2d).
At the horizon this is r_h/2, and at the transition also r/2 (where h=0 though not a Killing horizon). Throughout the interior f≤0 and thus m_MS≥r/2. In the static exterior 0<f<1 and m_MS>0. Its far asymptotic limit for any fixed d>0 is zero: D decays as e^(−b₀T), 1−h²=O(e^(−4T)), r∼2m e^T, b₀>1.

The ordinary spatial slice uses q_ij=δ_ij+(f⁻¹−1)n_i n_j in areal Cartesian coordinates. Its unit-lapse ADM integrand (the usual spatial derivative surface integral) gives m_spatial(r)=r(f⁻¹−1)/2=m_MS/f, tending to zero; the derivative falloff is O(r^(-2−ε)) in these coordinates, more than sufficient for this spatial surface limit. This does not imply that the exact lapse approaches one or that the original metric is standard asymptotically flat as a spacetime. A unit local-observer Brown–York subtraction against the round sphere in flat space also gives geometrized mass m_BY=r(1−√f)=2m_MS/(1+√f), tending to zero. These formulas are spherical geometric surface readouts and independent of the name of the coordinate r.

For the actual Killing lapse N_K=√F, the exact weighted Misner–Sharp mass is
    N_K m_MS = m√(u/d)[1+(u/D)(1−h²)] → m
whenever b₀<4 (as in the published macroscopic prescription). Similarly N_K m_BY→m. This reproduces the leading finite lapse-weighted derivative-of-spatial-metric integrand of the authors' Eq.(4.21)/(4.22) in the 2020 paper. To see the equivalence at infinity, the q contractions differ from their flat values by O(f⁻¹−1)→0 and the lapse derivative correction antisymmetrizes two radial factors, hence vanishes on spherical data as those authors also find. Their coordinate r=2m e^T differs from areal r by relative O(e^−4T), which cannot contribute to that weighted limit for b₀<4. Thus the generalized charge m/G is perfectly compatible with the ordinary unit-translation surface energy tending to zero. The 2020 paper explicitly notes this distinction in §V Remark 2. For the spatial Ricci version, using sign convention calibrated to Schwarzschild, its weighted asymptotic magnitude is r² N_K f'/2→b₀ m, as in their Eq.(4.25), since the dominant 1−f falls as r^(-b₀). These lapse-weighted quantities are not a proof of a standard unit-normalized asymptotic Killing time.

For the ordinary Komar integral of the exact static Killing vector ∂_x, use geometrized mass
    m_K= r² F_T/(2√(FG)) = r² D F_T/(4m d)
        = m [C+2(u/D)(C−h)] ,
since C'=D/2, D'=-CD, u'=CD and F_T/F=C D/u−2h+2C. At the BH horizon F_T(0)=4m²/r_h² and √(FG)=2m, giving m_K=m exactly with this Killing normalization; surface gravity is κ_H=m/r_h². On the white horizon the consistently oriented outward mass is also m for the corresponding reflected Killing normalization (and the two horizon surface gravities scale inversely with their areas). At the far black exterior u→d, C−h→ε>0, so m_K grows as 2m ε d/D, proportional to r^(1+ε), for every fixed nonzero d. This divergence is not a contradiction of the authors' finite weighted spatial or spatial-Ricci expression: a usual Komar stress-energy relation need not agree with those modified definitions when the lapse is unbounded and effective pressure tails fall slowly. The exact comparison identifies precisely which masslike readout has which limit.

## 2. The invariant nonuniform mass and velocity limit

Set t₀=(b₀−1)/(b₀+1)=d/(b₀+1)². The original solution gives
    D/d = c_d e^(-b₀T)/(1+t₀e^(-b₀T))²,       c_d=4b₀²/(b₀+1)².
As d→0, c_d=1+O(d), t₀=O(d). Also r/(2m)=e^T√(1+q²e^(-4T)). In the macroscopic area-gap family q~d²/16, hence, uniformly for all T≥0, the exact mass obeys
    m_MS/m = e^(−εT)[1+O(d+q²)] + O(q²e^(−3T)).
Indeed the two terms are exactly rD/(2md) and r u(1−h²)/(2md); the latter is bounded by O(q²e^−3T) since 0≤u/d≤1. For b₀<4 this remainder relative to the leading exponential is O(q²). Thus for the logarithmically scaled geometric radius ξ=ε log(r/(2m)) fixed, m_MS/m→e^(-ξ). On any fixed original r/m scale we recover Schwarzschild's m, but at fixed nonzero d and r→∞ we get zero. This explicit double limit quantifies the noncommutation. Likewise
    F = (1−D/d) e^(2εT) (1+t₀e^(-b₀T))^4/[c_d²(1+q² e^(-4T))].
For ξ>0 fixed we get F→e^(2ξ). This is the usual exponentially distant order-one lapse deviation (made concrete as a redshift between finite normalized observers). The following acceleration comparison has a different scale.

For circular timelike geodesics of a general static spherical metric, a local static observer reads v_c² = r∂_r F/(2F). This follows directly by setting radial acceleration to zero: Γ^r_xx (dx/ds)²+Γ^r_ϕϕ(dϕ/ds)²=0, and v²=r²(dϕ/dx)²/F. In our exact solution,
    v_c² = C/h−1 + C D/(2h u).
The timelike condition is 0<v_c²<1. At large r and fixed d<3 (ε<1), v_c²→ε; hence such far massive circular orbits do exist and are stable sufficiently far out (the squared angular momentum is r² v²/(1−v²), whose derivative is ultimately positive by the differentiated expansion). This plateau is not the Schwarzschild decay v²=m/(r−2m)→0.

Take instead x=ε r/(2m)>0 fixed as ε→0. Then T=log(x/ε)+o(1), εT→0, D/d=(ε/x)(1+o(1)), u/d→1, h=1+o(ε) and C=1+ε+o(ε) (because b₀−C=D/(b₀+C)=O(dε)). Plugging into the exact local speed gives v_c²/ε→1+1/(2x). The classical comparison v_Schw²=m/(r−2m) has v_Schw²/ε→1/(2x), proving the ratio 1+2x. On this polynomial scale F→1 and the *absolute* velocity itself tends to zero; what becomes order one is the relative velocity-squared/gravitational-force error. Thus an estimate that the redshift differs only at radii exp(const/ε) cannot be applied uniformly to all geodesic dynamics. This is an operationally defined weak-field applicability limitation, not an assertion that large corrections arise at fixed observational radius for a given macroscopic m.

## 3. No finite-energy massive escape and a sharp marginal radial turning scale

Because C≥1 and h<1 at all T>0, F_T/F=C D/u+2(C−h)>0 strictly. F(0)=0 and F→∞. For a timelike geodesic of specific Killing energy e and specific angular momentum ℓ, the actual normalization and conserved quantities give
    (dr/ds)²=f[e²/F−1−ℓ²/r²] .
Here s is proper time. This is independent of arbitrary radial coordinate changes. For any finite e, the right side is negative at all sufficiently large r; no finite-energy massive trajectory reaches the asymptotic end. For radial motion ℓ=0 there is exactly one outer turning point F(r_t)=e² for every e>0. It is reached in finite proper time from nearby below because its root is simple (F_T>0, f>0). No general statements about nonradial turning multiplicity or interior proper-time continuation are inferred.

Compare the classical marginal escape energy e=1 in the finite Killing normalization fixed by the near-Schwarzschild region (changing this normalization by O(ε) smoothly does not alter the leading scale below). Put y=r/(2m). For y on the range y=x/[2ε log(1/ε)] with x in a fixed compact subinterval of (0,∞), the exact lapse expression gives
    log F=−1/y + 2ε log y + O(ε+1/y²)+o(ε log(1/ε)).
Indeed D/d∼e^(−b₀T) there; log(1−D/d)=−1/y+o(ε log(1/ε)), and c_d,t₀,q corrections are O(ε), while r/(2m)=e^T(1+o(ε)). Divide by 2ε log(1/ε). The limit is 1−1/x. Since F monotone, a sign squeeze at any x<1 and x>1 proves y_t∼1/[2ε log(1/ε)]. This is a concrete physical turn at a much smaller scale than the exponentially large lapse deviation. With e>1 fixed, log F=2 log e at its large turning point, and the above exact expression gives ε log y_t→log e instead. Such a particle can travel to exponentially large distance but still cannot escape. For e<1 fixed the outer turning tends after scaling by m to the standard finite Schwarzschild one. This says nothing about actual astrophysical acceleration accuracy within the original finite-mass domain, and uses the effective exterior where it has been specified.

## 4. True optical angular sweep at remote turning radii

At fixed d with 0<ε<1 (macroscopic), consider null geodesics with large radial turning radius r_t>r_h in this exterior. Define J=ℓ/e, the angular-momentum/Killing-energy ratio. The physical angular equation is
    dϕ/dr = J√F/[r²√f √(1−J²F/r²)],
and the actual turning condition is J²=r_t²/F(r_t). Locally on sufficiently large radii (d log(F/r²)/d log r→2ε−2<0), so there is no further remote turning and the outward ray reaches the null end. For the total angular sweep use x=r/r_t; half of it is the integral on x∈[1,∞) of
    √[F(r_tx)/F(r_t)]/[x²√f(r_t x)√(1−x⁻²F(r_tx)/F(r_t))] .
As r_t→∞, f→1 and F is regularly varying with power 2ε, by the exact metric, so the integral pointwise tends to x^(ε−2)/√(1−x^(2ε−2)). Dominated convergence follows near x=1 from the uniform strictly negative derivative of log(F/r²), bounding the singularity by C/√(x−1); far out the exact asymptotics or the logarithmic derivative bound with small η>0 (ε+η<1) give C x^(ε+η−2), integrable. The half-angle is thus
    ∫₁∞ x^(ε−2)/√(1−x^(2ε−2)) dx = π/[2(1−ε)]
using y=x^(−(1−ε)). The complete angular sweep is π/(1−ε), so its excess over a flat straight line is πε/(1−ε). Equivalently the static optical two-metric at infinity has proper radial scale ρ∼r^(1−ε)/(1−ε) times a positive normalization constant, and angular circumference radius ∼(1−ε)ρ; the limiting cone shows the same angle excess. This is not a standard asymptotically-flat lens calibration using a unit timelike Killing field: it is an original metric angular scattering measurement between null ends. At small ε the angle is small but does not decay with arbitrarily distant turning radius at fixed d. The order of limits matters again.

Stock AOSPhysicalMassAndOrbit checks the finite Misner–Sharp rearrangement, lapse derivative, Komar and relative orbital algebra. The geometric definitions, area-normalized limiting arguments, timelike turning and optical scattering integral are analytic. There is no claim of refuting the 2020 authors' expressly weighted finite energy or the validity of their near-horizon macroscopic spacetime. The result separates the actual effective metric's global limitations from its local agreement with GR.
