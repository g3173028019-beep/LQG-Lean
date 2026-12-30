[Research notes · CP18](../../docs/guide.md) · [Geometry correction and restricted recovery](../../docs/guide.md#geometry) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# The full original scalar-clock branch on tilted slices: nonzero gravitational momentum, ADM lapse and shift

Previously the strictly positive ALM quantum shell used the term retained on the diffeomorphism-solved uniform-scalar branch. The independently evolved smooth Einstein–scalar geometries allow a more stringent classical check: on their AREAL slices the scalar is not spatially constant. Now the original C_a^gr contribution is nonzero. Both ADM sources can be evaluated from the metric alone; their full nonlinear scalar-clock root gives the right charge and its two partial derivatives reproduce the true material lapse and shift. Working in fixed coordinates while simply discarding C_a^gr would not do this.

## 1. Gravity-only C and C_x directly from the spatial metric

Use [Assanioussi, Lewandowski and Mäkinen, (I.6)–(I.10) and footnote 4](https://arxiv.org/pdf/1702.01688) for the original scalar deparametrization and where the quantum simplification is made. Use the exact polarized Einstein–massless-scalar developments and conventions of alm-scalar-packets-exact-einstein-gowdy-two-family-development.md. At a later areal time write kappa=8 pi G, l=c/t, omega=ln N, f=phi_T, g=phi_x, p=P_T, q=P_x. The spatial metric on x,y,z is diag(N²,t exp(P),t exp(-P)), the spatial volume density is w=Nt, and the principal extrinsic expansion rates for K=(1/2)L_n q are
   omega_T/N,      (l+p)/(2N),      (l-p)/(2N).
At fixed t the spatial scalar curvature is R3=-q²/(2N²). Indeed, in x proper distance the two log warps have opposite derivatives, their Hessian sum vanishes, and the remaining fibre derivative squares give precisely this term. The difference of the momentum divergences is
   D_j K^j_x-D_x tr K=(l omega_x-pq/2)/N .
Here the derivative of the trace of the two fibre rates contributes l omega_x/N, and their two distinct spatial logarithmic radii contribute -pq/(2N). Off-axis momentum divergences vanish.

With ADM densities C= -w[R3+(tr K)²-|K|²]/(2 kappa), C_x= -w[D_j K^j_x-D_x tr K]/kappa this gives
   C= -t[ l lambda_T-(p²+q²)]/(4 kappa N),
   C_x= -t[ l lambda_x-2pq]/(4 kappa) .
Only NOW use the actual Einstein equations for lambda to obtain
   C= -t(f²+g²)/(2N),               C_x= -t f g .                              (1)
Thus the right-hand sides have not been inserted as gravity densities by the scalar constraint one wished to test. On an initial nonconstant positive u profile, g(0,x)=0 but partial_T g(0,x)=u'(x)/sqrt(k). In particular for a smooth transition with u' nonzero, open portions of genuine later slices have C_x nonzero. Initial equality in the untilted gauge alone would not pass this comparison.

## 2. The positive root and material lapse/shift, independently reconstructed

Let D=sqrt(C²-C_x²/N²). On the uniform common timelike interval previously derived, f>|g|. Therefore
   D=t(f²-g²)/(2N)>0 .
The original plus branch h²=w(-C+D) now gives h=t f>0 exactly, the independently measured canonical scalar charge pi=w n(phi). The second root w(-C-D) is t²g², strictly less than pi²; it is not the negative orientation of the same root. The unit-timelike condition, the branch of the inner square root and the sign on pi have all been used. The scalar-tilt ratio |g/f| and squared branch separation t²(f²-g²) are independently measurable on this solution. In terms of the original ADM data the positive root is not sqrt(-2w C) when g differs from zero.

At fixed spatial metric, the partial derivatives of this SAME h with respect to its gravitational scalar and covector densities are
   h_C = w(-1+C/D)/(2h) = -N f/(f²-g²),
   h_Cx= -w C_x/(2 h N² D) = g/(f²-g²).                                     (2)
These determine lapse and shift, not just the value of the constraint. The independently integrated material coordinate of alm-scalar-material-tube-charge-and-fixed-clock-action.md obeys Z_x proportional to t f and Z_T proportional to t g. Its future chart evolution increasing tau=phi at fixed Z has coordinate vector
   partial_tau|Z=[f partial_T-g partial_x]/(f²-g²).
The ADM lapse and tangential shift relative to this AREAL slice are consequently
   N_tau=N f/(f²-g²)=-h_C,     N_tau^x=-g/(f²-g²)=-h_Cx .                    (3)
Indeed its action on phi is one and on Z is zero; reversing the clock orientation reverses both coefficients. The signs in (3) follow from choosing the canonical representative pi-h with scalar increasing toward the future, together with our explicit positive expansion convention. They do not rely on relabeling an unobserved source sign. Positivity of f±g is necessary: near a null clock one cannot use an unbounded lapse to claim a uniformly good calibration. In the weak-matter high-spin family both f and g are O(k^-1/2), so the lapse at fixed scalar increment scales naturally like sqrt(k).

## 3. Averaging the original partial sources before taking the root is physically detectable

There is a quantitative consequence for the smooth high-frequency actual families. At every original areal slice, the period integral of C_x is exactly zero: by the scalar wave equation integral t f g dx is conserved and it vanishes initially. This does not make C_x zero pointwise. In the weak metric limit N->N_* uniformly and the previous independent full wave propagation gives
   k integral (f²+g²) dx -> m²/t²+(M-m²)/t
with m the common normalized scalar momentum mean and M the initial second moment of u. Hence applying the same h to the averaged ADM DENSITIES and the limiting metric yields
   lim sqrt(k) h(q_*, <C>, <C_x>)=sqrt(m²+t(M-m²)).
By contrast, pointwise application of the full branch (1) then spatial averaging gives
   sqrt(k) <h(q,C,C_x)>=sqrt(k) integral t f dx=m_n ->m
EXACTLY by the original Klein–Gordon charge. Both statements may be tested with smooth macroscopic windows since the fields have shrinking period and the normalized cell integrals are bounded. In the single middle-band family M=m² so these two operations agree; in the binary family M-m²=(m-a)(b-m)>0. This is NOT an assertion that the Hamiltonian density constructed from the weak metric and weak extrinsic curvature equals the averaged microscopic ADM density: the latter contains the actual gravitational-wave contribution. It is specifically the observable bias of averaging the separate microscopic SOURCES before applying the nonlinear root. The N in (1) has been retained until justified by uniform convergence.

The quantum scalar band studied previously correctly measures the averaged *local* positive charge on the initial uniform-phase configurations. Its exact per-material-cell charges can be evaluated also for unequal local scalar readings. The full mechanism (1)–(3) on a nonuniform clock slice is independently solved here on the genuine classical developments. We have not quantized all nonzero spatial-diffeomorphism constraint densities as self-adjoint local operators or identified their algebra with the reduced ALM charge at arbitrary tilted quantum slices. That remaining refoliation/geometry test is now well specified: match nonzero C_x as well as C, and test the lapse AND shift generated by the nonlinear root.

**Verification.** ALMScalarTiltedBranch.lean certifies the local ADM contractions after substitution, discriminant and both different roots, timelike gap, derivatives producing lapse and shift, inverse material-Jacobian identity and coarse-source separation. The smooth metric construction and analytic averaging are inherited from the explicitly solved Gowdy family; the quantum comparison has the stated restricted scope.
