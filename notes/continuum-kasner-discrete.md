[Research notes · CP18](../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact strut stationarity and convergence of actual adaptive Regge solutions

Continuation of continuum-kasner-action.md for **the same original 4D
Lorentzian homogeneous periodic rectangular prism Regge model**, not a
change of theory. Reference: [A. P. Gentle, arXiv:1208.1502](https://arxiv.org/abs/1208.1502),
§§3–5. There is no whole-triangulation or quantum dynamics assertion.
The result below is an analytic project proof with selected stock Lean
kernel checks, not an end-to-end kernel certificate.

**Result.** On any fixed compact nonsingular expanding Kasner time
interval [T₀,T₁] with any nonflat Kasner exponents, all sufficiently fine
n and sufficiently small initial central step h₀ admit a positive-step
solution of *both* the three spatial matching equations and the
timelike strut equation at every slab of the homogeneous prism model.
At its actual central clock readings the canonical phase error vs the
continuum GR solution is O(n⁻²+h₀²). The adaptive steps remain between
two positive constants times h₀ on that interval. There is no
assumption h₀ ≈ 1/n. The discrete initial momenta are calibrated; fixed
prescribed central times at every slice are not asserted. One may
straddle the requested final T₁, or interpolate phase there; arbitrarily
truncating the last lapse would not preserve its equation. General
existence/uniqueness outside this regular physical branch is not claimed.

### 1. Exact reduced stationary equations

Write the *actual* per-volume Lagrangian L_s(q,v)=q·l_s(v) from the
finite-slab identity (s=n⁻²), q_*=(q₀+q₁)/2, v=(q₁−q₀)/h.
The two central-time canonical endpoint momenta are
p_±=L_v(q_*,v) ± h l_s(v)/2. Stationarity in a spatial level q_i
is p_+ from the previous segment = p_- for the next. At each free
strut its stationarity in h at fixed endpoints is exactly
E=L_s(q_*,v)−v·L_v(q_*,v)=0. Because the map from central duration
to strut-length-squared at fixed endpoint positions is regular for h>0
(m²=−h²+|Δq|²/(4n²)), these are equivalent to the homogeneous
physical strut and spatial equations. If the endpoint data for the
original action rather than the boundary-adjusted action are desired,
fix outer boosts as well, or add the usual boundary term. No internal
stationarity equation is changed by this endpoint bookkeeping.

Crucially, at EITHER endpoint (q,p) of this same slab one has

    E = L_s(q,v) − p·v =: f(q,p,v).

Its two expressions agree because L is exactly affine (linear) in q.
On the left, for a given regular canonical phase point solve
p=L_v(q+h v/2,v)−h l_s(v)/2 for v=V(q,p,h) near v₀=V(q,p,0).
Invertibility of L_vv gives this solution analytically in all variables
and s (the actual function has a regular power-series extension at s=0).
The right endpoint uses exactly V(q,p,−h). Define

    U(q,p,h)=f(q,p,V(q,p,h)).

Then the true previous energy at an internal level is U(q,p,−h_old),
and the true next energy is U(q,p,h_new). Setting those equal propagates
the zero strut equation, but h_new=−h_old is the spurious backwards
solution and must be excluded. A fixed positive step is in general not
a solution of this energy-matching equation.

### 2. Why the required *other*, forward solution actually exists

At h=0, f_v=0, hence U_h(q,p,0)=0 identically. Differentiate the
implicit momentum equation once. If a_s is the continuous-time
physical acceleration from the Euler–Lagrange equations, then

    2 V_h(q,p,0)=a_s,
    4 U_hh(q,p,0)= a_sᵀ L_vv a_s.

In particular no unknown second derivative V_hh remains here.
For the nonflat Kasner solution Q_i=t^pi, Σpi=Σpi²=1 this expression
has the strict, physical sign

    aᵀ L₀,vv a = −2 p₁p₂p₃ / t³  > 0.

Indeed L₀,vv has off-diagonals −Q_k, diagonal zero. After putting
a_i=p_i(p_i−1)t^{pi−2}, the needed sum of the three pairwise products
of p_i(p_i−1) equals p₁p₂p₃. All nonflat triples have one negative
and two positive exponents: if any exponent is zero, the constraints
force the flat permutation (1,0,0); if all were nonnegative their
vanishing pair sum would do the same. The sum excludes all negative,
and two negative would force the positive one >1, contrary to Σpi²=1.
For the orbit (−1/3,2/3,2/3) the coefficient is 8/(27 t³).
Under constant positive factor changes Q_i=c_i t^pi multiply the
coefficient by c₁c₂c₃, preserving its sign.

On a compact phase tube about this orbit the coefficient stays bounded
away from zero for sufficiently small s, uniformly. Factor analytically
U(h)−U(0)=h² B(h). B(0)>0, so ψ(h)=h sqrt(B(h)) is a regular local
coordinate increasing through zero. The **unique forward/small**
solution of the matching is exactly

    h_new = ψ⁻¹(−ψ(−h_old)) = h_old + O(h_old²).

This is not a posteriori constraint projection: with this h_new we use
the original midpoint stationary step and the previous exact energy.
All remainders are uniform on a common compact tube. The n→∞,
h_old→0 LRS limit gives h_new=h_old+h_old²/t+O(h_old³) on the
exact GR phase (see step 5). At finite s its smooth coefficient has
an O(s) change uniformly on the tube.

### 3. Exactly constrained initial data with second-order phase accuracy

Choose finite-s continuous-time constrained initial (q₀,p_s) O(s)
close to the GR phase. This was constructed explicitly for LRS in
continuum-kasner-action.md and for a nonflat general Kasner orbit
follows by IFT in a velocity component with nonzero lapse derivative
(at t=1, q=(1,1,1), these derivatives are 1−p_i). Time/rescalings
give the same regularity at the chosen T₀. Equivalently the phase
constraint gradient in momentum coordinates is −v≠0. Since
U(q,p_s,0)=U_h(q,p_s,0)=0, the initial U(q₀,p_s,h₀) is O(h₀²).
Its derivative with respect to one initial momentum component remains
nonzero (equals −v_i at h=0). An analytic O(h₀²) correction to that
component therefore puts U(q₀,p₀,h₀) at **exactly** zero. Starting
the true step with (q₀,p₀,h₀) produces the first exactly constrained
slab. Step 2 inductively gives all subsequent constrained slabs;
there is no accumulated lapse residual.

### 4. Long enough evolution and accuracy

p_avg=L_v(q_*,v), p_+−p_-=h l_s(v), q₁−q₀=h v, hence the spatial
map for fixed h is EXACTLY the implicit midpoint step for the smooth
finite-s Legendre Hamiltonian at (q_avg,p_avg). Its local phase error
is O(h³) uniformly on the compact tube. One proof: insert the exact
Hamilton flow; its endpoint difference is h X evaluated at the time
midpoint plus O(h³). The time midpoint state and the arithmetic mean
of the endpoints differ by O(h²). The implicit derivative I−h DX/2
has uniformly bounded inverse for small h. Thus, relative to the
actual continuous GR flow, the error at one step from any point in
the tube is ≤C(h³+s h). The flow's phase Lipschitz factor is exp(Kh).

The clock itself cannot collapse or jump out of the chosen small-step
neighborhood: |h_new/h_old−1|≤C h_old gives
|log(h_new/h_old)|≤2C h_old. Until first exit and finite elapsed
proper time T, h₀ exp(−2CT) ≤ h_i ≤ h₀ exp(2CT). Thus no Zeno
accumulation occurs at positive distance from the endpoint. Comparison
at the ACTUAL clock times gives by the uniform one-step estimate and
discrete Grönwall
max phase error ≤ exp(KT)[C(s+h₀²)+CT(s+max_i h_i²)].
For sufficiently small s,h₀ this is less than the fixed tube margin,
precluding phase exit before T₁. This is convergence of a family of
actual constrained four-dimensional discrete solutions, not merely a
small residual on a continuum sample. It proves no limit through t=0,
no convergence of all lattice branches, and no quantum-to-classical
theorem.

### 5. Independent check: exactly solvable finite-time endpoint at s=0

For the space-refined, still time-discrete action take fixed Cayley
increments a_i=δ p_i, K_i=(1+a_i)/(1−a_i)>0, R=K_x K_y K_z.
Choose q_i(k+1)=K_i q_i(k), h(k+1)=R h(k). Actual midpoint
velocities obey h v_i=2 qbar_i a_i. The true lapse constraint is
then proportional to Σ_{i<j} a_i a_j=0. At an x endpoint the
incoming and outgoing momenta are proportional to
b+c−bc and b+c+bc respectively (b=a_y,c=a_z). The same null
constraint gives b+c±bc=(b+c)(1∓a_x). Thus all three momenta match
at adjacent levels with exactly R=K_xK_yK_z; the factor K_x comes
from the *normal dynamics*, not just growth of the transverse face
area. This gives explicit exact solutions of all four discrete
equations for this s=0 action, with physical volume proportional to
time when h₀=(R−1)t₀. At its actual clock nodes,
q_i=q_i(0)(t/t₀)^{logK_i/logR}. The apparent exponents sum to one
and approach p_i as O(δ²). This exact auxiliary check does not replace
the finite-n exact-strut result of steps 1–4.

For completeness, let M=L₀,vv(q), l_i(v)=−v_j v_k, v_h=v+hb+h²c.
The left-momentum equation is p=M v_h+(h/2) l(v_h).
Thus b=a/2 and M c=−Dl(v)b/2. At fixed phase f is quadratic, and
U(h)=U(0)+e₂ h²+e₃ h³+…, with e₂=bᵀ M b/2, e₃=bᵀ M c.
The other branch has h_new=h−(e₃/e₂)h²+O(h³).
Here −e₃/e₂=aᵀM(v)a/(aᵀM(q)a)=1/t on a nonflat Kasner orbit;
the numerator is −2p₁p₂p₃/t⁴. This explains the geometric clock
independently of an exact ansatz.

**Audit:** Core Lean receipts 3539612b (left/right lapse and midpoint
maps, critical speed jet, pqr coefficient), 6495e830 (all three
exact momentum matches, lapse, true endpoint factors/geometric clock,
drift coefficient). The proof for real elementary angles, inverse
function, and ODE/integration error uses standard analysis and remains
not wholly kernel-checked. This is not an originality claim.
