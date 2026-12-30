[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Original full coupled signed hybrid constraint: exact finite graph Cayley interpolation, selected real signed spectral convergence and genuine zero-window interface

Use the actual full uncompressed renormalized longitudinal massive hybrid inflaton source arXiv:1307.5222v2 Eqs. (51)–(52), with all noncommuting coefficients, fixed UV prescription, original unbounded densitization and its established compact spectral finite-input graph core. Earlier work constructed its minimal positive residual master and generalized positive cutoff spectral completions, and proved genuine equal-deficiency real signed realizations in the original Hilbert space and actual frequency-shell radial sectors. Here construct **finite-dimensional signed source graph interpolations** of any specified such real signed realization, preserving the exact actual moving cutoff source actions on all tested vectors and converging to its genuine signed spectral measure on the original Hilbert space. This is not a square/master replacement, does not require the chosen signed source to be semibounded, and does not claim that a full original cutoff extension automatically converges to a physically preferred realization. Its choice of signed domain remains transparent.

## 1. Actual source input/output pairs and the signed partial Cayley isometry

Let S denote the true original undensitized minimal closed symmetric graph, H its actual original Hilbert space (or a fixed real radial sector of the previous full shell decomposition). Its dense graph core consists of actual vectors f=M^-1/2 Uψ with compact spectral finite-input ψ as previously proved. Choose an increasing family F_L of finite-dimensional real core subspaces with graph-dense union, possible by separability of its closed graph and real structure. Choose a real basis f_1,…,f_N of each finite F_L. The actual corresponding finite profile lifts are f_(R,j)=M^-1/2 U_R ψ_j. Let g_j=S f_j and g_(R,j)=C_R^ren f_(R,j) be the actual full original moving source action, computed before any signed extension selection or spectral Galerkin interpolation. The proven graph convergence gives f_(R,j)→f_j and g_(R,j)→g_j simultaneously in the true original H. The finite sets are complex-linearly extended; coefficients may be real because all true original graphs and profile lifts are real. For large R, linear independence of the finite inputs is preserved.

The actual finite tested signed graph determines the two finite subspaces

```
E_R=span{g_(R,j)−i f_(R,j)},   F_R=span{g_(R,j)+i f_(R,j)},
E=span{g_j−i f_j},             F=span{g_j+i f_j}.
```

By the actual symmetric finite-cutoff source action on these specific vectors, for any f,h in the tested finite input subspace the Gram identity holds:

```
⟨(C_R−i)f,(C_R−i)h⟩
=⟨C_R f,C_R h⟩+⟨f,h⟩
=⟨(C_R+i)f,(C_R+i)h⟩.
```

The mixed terms cancel by symmetry. In particular E_R and F_R have equal dimension and the map V_(R,test):(C_R−i)f↦(C_R+i)f is an isometry onto F_R. It is determined by the **actual original signed source action**, not by the positive residual Gram alone. Similarly V_test:E→F arises from S. The common positive definite finite Gram matrix is real in these bases since the original graph and chosen vectors are real, and its positive inverse square root defines paired orthonormal frames. The R frames converge in norm to those of E and F (all operations are finite and the limiting Gram is positive definite). If J is the actual conjugation on H then F_R=J E_R, F=J E, and J exchanges paired incoming/outgoing frames. This keeps signed reality exactly, not just after the limit.

## 2. Specify a real signed realization and exact source-compatible full Cayley approximants

Let A be **any specified real self-adjoint extension** of the genuine S on H. Such signed realizations were proved to exist from the actual real structure; for the whole physical translation-invariant space one may use the earlier direct-sum radial extensions preserving all physical angular multiplets. This construction is conditional on that choice of A, not a new proof of its uniqueness or of physically preferred extension data. Its true signed Cayley transform is

```
V_A=(A+i)(A−i)^−1=I+2i(A−i)^−1.
```

It is unitary; J V_A J=V_A* and it has no nonzero fixed vector because (A−i)^−1 is injective. Since A extends S, V_A restricts to the exactly tested partial isometry V_test.

For fixed finite F_L and sufficiently large R construct a unitary Q_R near the identity mapping the paired orthonormal incoming frame of E onto the moving one of E_R exactly. One explicit procedure is the polar factor of P_(E_R)P_E+(1−P_(E_R))(1−P_E), which is invertible when the two finite orthogonal projections are sufficiently near in norm, maps the old subspace to the new one, and tends in norm to the identity. Follow it by the finite-dimensional unitary frame alignment inside E_R, identity on its perpendicular complement; that too tends to I because the frames converge. Thus ||Q_R−I||→0. The conjugate JQ_RJ maps the old outgoing frame onto the moving outgoing frame exactly. Consequently

```
V_R^0=(J Q_R J) V_A Q_R*
```

is a full unitary on H which extends the actual finite R tested graph Cayley map, satisfies J V_R^0 J=(V_R^0)*, and ||V_R^0−V_A||≤2||Q_R−I||→0. This controls the signed spectral approximants using actual source input/output graph convergence.

One subtlety is that V_R^0 could have a fixed point and then would not be the Cayley transform of a densely defined self-adjoint operator. It can be corrected without changing any actual tested source map or its reality. For a real phase θ set

```
V_R(θ)=V_R^0 [P_(E_R)+e^(iθ)(1−P_(E_R))].
```

This still agrees with the exact tested map, is unitary, and J V_R(θ) J=V_R(θ)* because J P_(E_R) J=P_(F_R)=V_R^0 P_(E_R)(V_R^0)*. If V_R(θ)x=x with x≠0, its component in E_R^⊥ is nonzero: otherwise the exact graph map would send (C_R−i)f to itself and hence 2i f=0. For distinct phases θ,θ′ and respective fixed vectors x,y, the equality ⟨x,y⟩=⟨V_R(θ)x,V_R(θ′)y⟩ and unitarity of V_R^0 force

```
(e^(i(θ′−θ))−1)⟨P_(E_R^⊥)x,P_(E_R^⊥)y⟩=0.
```

Thus their nonzero perpendicular components are orthogonal for distinct phases modulo 2π. Separability implies only countably many bad phases. Choose θ as close to zero as desired avoiding them. The resulting V_R is real Cayley symmetric, extends the exact finite R source test map and has no nonzero fixed vector; ||V_R−V_A|| can be made arbitrarily small for large enough R. This eliminates a possible infinite-energy isolated relation, rather than silently accepting an improper Cayley inverse. Its actual densely defined self-adjoint inverse is i(V_R+I)(V_R−I)^−1 with domain ran(V_R−I). At any tested pair, (V_R−I)(g_R−if_R)=2i f_R, so f_R belongs to its domain and the signed output is exactly g_R. The approximate signed realization therefore interpolates the true raw source actions on the tested finite graph, not only their residual norms or inner products.

## 3. Truly finite-dimensional signed test operators with explicit spectral approximation

The previous unitary is full H and need not be finite dimensional. To obtain actual finite matrix spectral test operators while keeping exact finite source data, fix also finitely many arbitrary target Hilbert probe vectors w_1,…,w_q. They can be chosen from a fixed countable dense set, or the specific resolvent probes required by a stated physical spectral readout. Use any corrected V_R without fixed point from §2, and let C=J V_R. Because V_R is reality symmetric, C is an antiunitary involution (conjugation) on H. It preserves E_R exactly since V_R sends E_R onto J E_R. Let

```
E'_R=span(E_R, w_j, Cw_j for j≤q),
H_R=E'_R+J E'_R.
```

These are finite-dimensional subspaces; C preserves E'_R and J preserves H_R. Extend C restricted to E'_R to an antiunitary involution C_fin on H_R by choosing any conjugation on the orthogonal complement H_R⊖E'_R, for example coefficientwise conjugation in a finite orthonormal basis. On H_R let V_fin^0=J C_fin. Then V_fin^0 is unitary and reality symmetric, and agrees with V_R on E'_R, hence both on actual source Cayley test inputs and the target probes w_j.

If it has a fixed point, use exactly the same complement phase procedure as above with E'_R inside H_R, preserving all prescribed input maps. No fixed vector can be in E'_R itself (V_R has none), and different bad phases again require mutually orthogonal nonzero components in its finite-dimensional complement. Thus finitely many bad phases can be avoided arbitrarily near zero. The resulting V_fin is a real finite-dimensional unitary without a fixed vector and agrees exactly with V_R on E'_R. Its inverse Cayley matrix A_fin=i(V_fin+I)(V_fin−I)^−1 is a true finite-dimensional real signed self-adjoint operator on H_R. On H_R^⊥ define the test operator to equal a positive scalar b_L>0, e.g. b_L=L+1 (this complement is explicitly untested and avoids adding artificial zero eigenspaces). This is equivalent to assigning Cayley phase (b_L+i)/(b_L−i)≠1 there. The result A_(R,L) is a genuine bounded self-adjoint signed test operator on the original whole H, consisting of a finite matrix and specified scalar complement. It satisfies the **exact actual source interpolation**

```
A_(R,L) f_(R,j) = C_R^ren f_(R,j) = g_(R,j)   for every tested input f_(R,j).
```

This follows directly from its exact tested Cayley map as above; no uncontrolled projection of the true source output was needed, because the finite H_R was constructed to contain all actual input and output vectors. In its orthonormal frame the finite operator can be computed by finite linear algebra from the paired source frames, the chosen boundary Cayley probe data and the finite complement completion. In particular its signed eigenvalues and any finite spectral window are genuine self-adjoint matrix quantities, rather than signed inferences from a positive residual Gram matrix.

Choose at stage L a finite part of a countable dense probe set, exhausting it. Choose actual R(L) large enough that very same finite source frames are sufficiently converged and V_R(L) from §2 satisfies ||V_R(L)−V_A||≤1/L. In §3 apply its finite interpolation to the selected probes; its resulting full Cayley transform agrees with V_R(L) on all of them. Thus the finite signed test Cayley unitaries tend strongly to V_A on the entire H by density and uniform norm 1. Their adjoints also converge strongly, since for unitaries U_L→U strongly, ||U_L* f−U* f||=||f−U_L U* f||→0. The exact relation between Cayley unitary and resolvent yields

```
(A_(R(L),L)−i)^−1 → (A−i)^−1 strongly.
```

This is actual strong resolvent convergence to the chosen original signed realization A. Consequently bounded continuous spectral measurements, real unitary time evolution at each fixed time (indeed uniformly on compact times), and spectral projection readouts at continuity windows of the selected A converge strongly. For unitary compact-time uniformity use tightness of each fixed scalar spectral measure from strong resolvent convergence and uniform phase continuity on compact energy intervals. Relative to the original source this is a signed spectral interpolation procedure with exact source compatibility on increasingly graph-dense actual tests. It is deliberately not identified with selecting whole cutoff extensions of C_R outside the tested graph; that separate full cutoff convergence is still unknown.

All constructions preserve the actual residual angular structure if desired: apply the above real construction separately in each radial sector of hybrid-inflaton-full-frequency-shell-signed-domains.md, tensor its finite matrices and scalar complement with the identity on the finite angular carrier (or its original torus-weight-zero space), and exhaust the countably many radial labels along with the probe sets. The true moving source graph stays in each sector and the same construction applies to original normalized or original undensitized graph independently; here the displayed inputs f_(R,j)=M^-1/2 U_Rψ_j specifically give the latter. At each stage only finitely many angular sectors are needed; assign their same positive complement scalar on other sectors so the finite genuine signed part remains finite dimensional. Strong convergence on the dense finite-sector vectors extends to the full physical residual Hilbert space. No angular multiplicity is lost or spuriously split by finite truncation.

## 4. Exact ordinary physical zero-window interface for a selected signed realization

The strong-resolvent convergence so far suffices for every fixed positive spectral resolution; ordinary physical zero rigging furthermore requires a quantitative diagonal limit as resolution tends to zero. This can be imposed directly in the finite Cayley interpolation on finitely many chosen Hilbert probes, with a simple explicit error bound. Let z=iε for 0<ε≤1. For a unitary Cayley U with no fixed vector representing B, define

```
F_ε(U)=i[(1−ε)U+(1+ε) I],
(B−iε)^−1=(U−I) F_ε(U)^−1,
||F_ε(U)^−1||≤1/(2ε).
```

The inverse bound is immediate from the unitary spectrum on the unit circle: |(1−ε)e^(iθ)+(1+ε)|≥2ε. For any other such V representing A, a direct ordered resolvent identity gives

```
(B−iε)^−1−(A−iε)^−1
 =2i F_ε(U)^−1 (U−V) F_ε(V)^−1.
```

To check this without commuting U and V, write each Cayley resolvent as [I−(c+d)F^-1]/c, where c=i(1−ε), d=i(1+ε); use the ordinary inverse difference identity F_U^-1−F_V^-1=−F_U^-1 c(U−V)F_V^-1, noting c,d scalars. At ε=1 the identity is immediate. A similar conjugate formula holds at negative imaginary energy; for positive diagonal spectral pairings one only needs the imaginary part of the upper resolvent.

For a fixed Hilbert probe f in the actual original physical residual sector, add w=F_ε(V_A)^−1 f to the target-probe collection when performing §3 (along with its required conjugation closure). The true finite signed matrix Cayley transform U then agrees with V_R on this particular vector. With ||V_R−V_A||≤δ it follows directly

```
||(A_(R,L)−iε)^−1 f−(A−iε)^−1 f||
 ≤ (δ/ε)||F_ε(V_A)^−1 f|| ≤ δ ||f||/(2 ε²).
```

The actual ordinary Abel window is r_ε(B)=ε/[π(B²+ε²)]=(1/π) Im(B−iε)^−1. Hence on diagonal f the difference in genuine positive raw zero-window measures is bounded by δ||f||²/(2π ε²). For a prescribed finite family of pairings apply this to the necessary sums and imaginary sums of probes and polarization. This gives an explicit diagonal design: as ε→0 let δ=o(ε²), and place the corresponding finite chosen resolvent-target probe vectors into the interpolation at each stage. The actual finite source Gram frame convergence of §1–2 allows such δ by sufficiently large R; its bound is checked from the actual finite input/output changes and norm of the near-identity frame alignment, plus chosen phase correction. If using approximate target vector w′ the error gains at most 2||w′−w||/ε from unitary contractions; it is also enough to verify the selected V_A resolvent equation F_ε(V_A)w′≈f (error divided by 2ε controls ||w′−w||). The target vectors use the **specified** selected signed realization data. They are not magically known from the true source alone if that domain choice is unsolved; this construction is a verified conditional route for any selected realization.

It follows that if that actual selected source sector has a finite continuous spectral density at zero for those probes, their ordinary physical Abel rigging pairings are converged by the actual signed finite matrix graph interpolation along the stated diagonal. If the selected A has a genuine strong Hilbert zero eigensector, the positive zero-atom filter ε²/(A²+ε²)=επ r_ε(A) converges strongly to its projection; the same diagonal has vanishing error (indeed a weaker tolerance δ=o(ε) suffices for the diagonal expectation). There is no assumption that an ordinary finite density or nonzero zero eigenspace actually exists in the full interacting source. The choice of normalization distinguishes continuous raw physical rigging from the zero-atom projection, and neither is inferred from the canonical minimal positive residual master.

## Scope

The actual original uncompressed signed renormalized source now has an explicit finite-dimensional **signed** graph interpolation procedure that retains exact true source actions on increasingly graph-dense moving finite cutoff preparations. For any specified real signed original realization, including one preserving the genuine physical angular symmetry, the finite signed matrices can converge strongly in resolvent to that realization on the true original Hilbert space. An Abel zero-window diagonal can preserve its selected genuine ordinary physical pairings if the appropriate density exists, with explicit error control, without using the positive square/master as a substitute. The construction does not decide the physically preferred signed extension, prove full source essential self-adjointness, show entire untested cutoff domains converge, or assert the existence of ordinary zero density or nonzero zero eigenspace in the actual full coupled radial theory. Exact finite Cayley and Gram coefficient identities are checked in Lean; Hilbert frame alignment, real unitary interpolation, true spectral convergence and Abel readout bounds are analytic.
