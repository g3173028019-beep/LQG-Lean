[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Asymmetric Thiemann-inspired local LTB dust: exact all-time crossing threshold and an untrapped post-bounce caustic near a smooth stellar edge

Continue the actual class II∩III asymmetric bounce of Giesel–Liu–Singh–Weigl [arXiv:2405.03554v1](https://arxiv.org/html/2405.03554), §4.1.2, and [APS accepted manuscript](https://link.aps.org/accepted/10.1103/PhysRevD.111.064064), PRD 111,064064 (2025). Use the conserved mass relation and corrected radial normalization explicitly derived in giesel-asymmetric-vacuum-mass-normalization-tidal-strength.md; the original F(b) and time primitive are unchanged. Source Eq.(77) describes the crossing denominator but leaves its general physical realization and weak solutions for further work. Here obtain an exact global strict shell-order test for this asymmetric nonmarginal-*time* trajectory (the LTB shells remain energy-marginal throughout; the asymmetry is in the bounce), classify its late expanding endpoint relative to finite extrema, and prove a sharp local post-bounce crossing asymptotic for smooth compact-support positive-density stellar edges. This does not try to evolve a shell-crossed metric as a smooth dust solution; no full shock theory is assumed.

## 1. Exact extrema of the physical signed areal expansion across the original asymmetric bounce

Let a=α_Δ>0, γ>0, A=1+γ², D=1+2γ², and w=sin²(aγ b) in the actual trajectory with 0<w<1/A. The original polymerization is
    F(w)=w(1−Aw)/(a²γ²),    R³ F=2G_N M(x).
Each positive M shell has R(t,x)=(2G_N M(x))^(1/3) W(z), z=s(x)−t, with the same analytic shape W(z) of the corrected source solution. In physical dust time,
    Ṙ/R=−F'(b)/2,     h(z)=R_z/R=F'(b)/2
          =√[w(1−w)](1−2Aw)/(aγ) .
Here w increases monotonically from zero to 1/A as t increases; at the bounce w_B=1/(2A), h=0 and R_B³=4a²γ² A·2G_N M. The positive h on w<w_B characterizes collapse, negative h on w>w_B expansion. Both endpoints correspond to infinite comoving times; the expanding end gives h→−1/(aA), rather than the zero expansion-rate limit of the symmetric LQC bounce. This difference is a genuinely physical consequence of the original asymmetric polymerization, not just replacing a sign in symmetric collapse.

The exact derivative numerator is
    dh/dw = [1−(2+6A)w+8Aw²]/[2aγ√(w(1−w))] .
The two real roots
    w_±=[1+3A ±√(9A²−2A+1)]/(8A)
classify the positive maximum and negative minimum globally. Since the numerator is positive at 0 and negative at w_B, the unique positive maximum is at w_-∈(0,w_B); put h_max=h(w_-)>0. At w=1/A the derivative numerator has sign of (6−5A)/A. Therefore:
* If 1<A<6/5 (γ²<1/5), w_+∈(w_B,1/A) and the strictly negative global minimum h_min=h(w_+) is attained at a finite expanding time. It lies below the future limiting value −1/(aA). The physical commonly used γ≈0.2375 is in this regime.
* If A≥6/5, the derivative remains negative on the open expanding interval (with a boundary zero for equality). Its infimum h_inf=−1/(aA) is approached only in infinite future time and is not attained in the finite physical trajectory.
These statements use the exact critical polynomial, not a grid or time-integrator search.

## 2. Sharp neighboring-shell criterion for every finite proper time

For differentiable M>0 with M'>0 and time function s(x), differentiate the exact separated solution at fixed t:
    R'/R = L(z)=M'/(3M)+s' h(z) .
On a given shell before the first crossing the physical metric is −dt²+R'²dx²+R²dΩ² and initial strict ordering means R'>0. Define m_x=M'/(3M)>0. The full smooth independent-shell trajectory remains strictly ordered at that x at every finite t iff:
* s'=0: automatic.
* s'<0: m_x+s' h_max>0, since the maximum is attained at finite time.
* s'>0 and γ²<1/5: m_x+s' h_min>0, since the minimum is attained at finite time.
* s'>0 and γ²≥1/5: m_x+s' h_inf≥0 is necessary and sufficient for positivity at every finite time; equality only approaches a zero relative ordering coefficient in the infinite expanding limit. No conclusion about completeness or uniform-in-time positivity in the equality case is asserted.
Whenever an attained minimum reaches equality, R'=0 at a finite time even if the minimum is tangential. Strict violation produces at least one crossing; the analytic independent-shell continuation is not proposed as a regular overlapping fluid. This sharp test also covers profiles with s'<0, whose first crossing may occur during collapse, instead of assuming the sign of s'. The source general caution about shell crossing is thereby made quantitative.

## 3. Smooth finite stellar edge gives a post-bounce crossing arbitrarily close to the minimum and outside the trapping region

Consider an initially regular finite dust cloud in areal initial gauge R(0,x)=x, 0<x<x_b, with positive mass derivative approaching zero continuously along a sequence of shells near the surface: M(x)→M_b>0, M'(x)>0 in the chosen interior sequence and M'(x)→0. This includes smooth positive density inside a compact-support cloud that tends to zero at its edge (take M'/(4πx²) as mass density per initial proper volume). Require the initial edge shell to be strictly on the collapsing portion of the original branch, not at its bounce: x_b³>4a²γ² A·2G_N M_b, and choose collapse direction. Then by continuity its initial h_0 at x_b is finite and strictly positive, and all sufficiently near-edge shells have the same regime. The original common mass convention and exact time primitive determine their initial s(x) by R(0,x)=x; differentiating this identity gives
    s'(x)= [1/x−m_x]/h(s(x)) → s'_b=1/[x_b h(s(x_b))]>0 .
Thus this family has genuine increasing collapse-time profile near the edge, not an imposed impossible independent s. Initial physical curvature is finite because R'=1 and the model velocities/functions are smooth in the strict initial collapse region. No special rapidly varying velocity bump is needed at the edge.

On a chosen sufficiently near-edge shell, L(z)≥m_x>0 throughout the collapsing segment, and at its own bounce L=m_x>0. After the bounce the exact h becomes negative. Its slope at the bounce as a function of z is strictly positive,
    h_z(B)=R_zz(z_B)/R_B=3D/(8 a²γ² A²)>0,
and h_{zz}(B)=R_zzz(z_B)/R_B=−27√D/(32 a³γ A³)<0
from the direct corrected vacuum calculation; these logarithmic shape derivatives apply to all shells since the mass factor is multiplicative. Put H₁=h_z(B)>0 and H₂=h_zz(B)<0. The first post-bounce crossing of each such independent shell therefore occurs at the unique nearby simple root
    h(z_c)=−m_x/s',
    z_c−z_B=−m_x/(s'H₁)+O(m_x²).
The implicit-function remainder is uniform as s' stays bounded above and away from zero and the common z-shape is fixed. In physical proper time t_B=s−z_B, t_c=s−z_c, this gives
    t_c−t_B = m_x/(s'H₁)+O(m_x²) →0⁺ .
The crossed radius satisfies
    R_c−R_B = R_B m_x²/[2(s')² H₁]+O(m_x³) .
This follows from the first nonzero R_z derivative at the actual minimum; it is a quantitative near-edge law for the first local crossing after each shell's own bounce, not a generic assertion about the whole star's chronological first singularity.

Crucially, on the pre-crossing regular side of the actual metric the invariant trapping diagnostic is
    (∇R)²=1−Ṙ²=1−R² h² ,
since the outward unit spatial normal has derivative +1 on ordered marginally bound shells. At the crossing approach this gives 1−R_c²(m_x/s')²→1 as x→x_b. Thus every sufficiently near-edge such first local crossing is **untrapped** and arbitrarily close to its shell's minimum radius, even if the cloud mass is large. This does not imply that the ray can escape all the way to a common exterior observer; global event-horizon visibility is a distinct problem. If another shell crosses earlier than the chosen one in the complete cloud, the smooth global dust solution already fails earlier; the criterion concerns the actual possibility of ordered shell evolution and cannot be evaded by that prior breakdown.

## 4. Genuine physical curvature divergence at these crossings, with sign

In the actual marginally bound LTB metric on the ordered branch set B=R'=R L. Its spatial slices are intrinsically flat wherever B>0. The direct 3+1 or warped-product curvature identity gives
    R_4=2 B̈/B+4 R̈/R+4 (Ḃ/B)(Ṙ/R)+2 (Ṙ/R)² .
Use Ṙ/R=−h, L̇=−s'h_z, L̈=s'h_{zz}. The singular contribution as L→0⁺ at a first crossing is exactly
    [2s'(h_{zz}+4h h_z)]/L ,
while terms at the fixed positive shell radius with no L denominator are finite. At the near-edge crossings of §3, h(z_c)→0 and h_{zz}(z_c)→H₂<0, while s' remains strictly positive. Hence for each sufficiently near-edge chosen shell that reaches its first crossing, this coefficient is strictly negative and nonzero in a neighborhood of that event. Also L̇→−s'H₁<0, so the crossing is transverse. Thus the true metric Ricci scalar diverges to −∞ as the actual regular LTB region approaches this crossing. The magnitude of the ordinary local mass density M'/(4πR²R') (with the original positive mass profile) diverges at each fixed chosen shell M'>0. This establishes a geometric curvature singularity regardless of how the coordinate chart is interpreted. It is distinct from the vacuum M'=0 asymmetric minimum, whose signed curvature and weak-strength classification were established earlier.

This result gives exact circumstances where the asymmetric bounded polymerization's finite per-shell areal radius does not regularize actual inhomogeneous dust dynamics. The source recognizes general shell crossing and the need for weak continuation; we provide a sharp all-time test, quantify the near-boundary first post-bounce crossing and show it is untrapped with a real Ricci pole for a broad regular stellar edge class. We do not assert no other crossings can occur, nor present a shock prescription or a global nakedness result for arbitrary stars.

Proof status: stock GieselAsymmetricDustCrossingThreshold checks finite polynomial extrema and curvature-coefficient identities. The mass-conserved trajectory, exact extrema/root comparison, shell-order iff, physical initial profile reconstruction, small-edge implicit asymptotic, and invariant curvature calculation are analytical. No parameter sweep or numerical time integration was used.
