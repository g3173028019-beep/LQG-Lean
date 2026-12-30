[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Exact group-average equivalence of the ordinary homogeneous scalar unit-lapse constraint and its selected densitized frequency

The correct moving-volume proper comparison includes the original kinetic scalar term. More fundamentally the selected densitized frequency and the ordinary unit-lapse homogeneous scalar constraint are related by a real two-sided noncommuting volume congruence. Multiplying a quantum constraint by a noncommuting operator does not generally preserve its group-average Hilbert space without a new measure. In this particular quadratic scalar model the relation can be proved exactly on each genuine original finite positive-global-volume chart, including the true ordinary Lorentzian words and arbitrary noncommuting volumes. There is also a spectral-measure proof for an infinite chart whenever the actual congruence factor is bounded and boundedly invertible with the stated self-adjoint domain. The original raw unbounded infinite-history volume need not meet that latter hypothesis; its full undensitized equivalence is not asserted.

## Use the actual ordinary unit-lapse homogeneous scalar expression

On any true finite old-star/radial-history chart let H be the original ordinary symmetrized E/T gravity and V total true AL volume. At fixed global nonzero scalar momentum restrict to the true global volume range Q=1_(V>0). The physical positive branch of the densitized constraint is already inside this Q; H is compressed to its actual Q H Q there. The previous raw-range algebra explicitly identified its possible extra global extinction boundary. This compression is part of the present nonzero-volume unit-lapse domain choice, not a claim that an arbitrary undensitized zero-volume sector is physically equivalent.

On Q put W=sqrt(V), M=V^-1. For the auxiliary homogeneous scalar momentum variable p (Lebesgue spectral parameter), the ordinary unit-lapse coupled constraint and the selected densitized one are respectively
     
    D(p)=H+p² M/2,             C(p)=p²−Theta ,
    Theta=−2 W H W ,
     
where p commutes with every actual gravitational variable. Exactly
     
    C(p)=2 W D(p) W
     
on the same Q chart. Even when H and V do not commute this is a two-sided congruence with the genuine fractional-volume wings. At finite dimension W is positive invertible on Q. In particular for a given nonzero p a zero-mode solution of C(p) is mapped to a true zero-mode solution of D(p) by multiplication by W (inverse maps back). This is not a kinematic equality of the operators' spectral resolutions or the identity of their raw test-state norms.

## The exact finite physical shell product including degeneracy

Let lambda_r>0 be any eigenvalue of the true finite Theta with spectral projection P_r (degeneracy retained), and p_r=−sqrt(lambda_r) the chosen scalar branch. The standard genuine C group-average physical product is
     
    (f|g)_C = sum_r < f(p_r),P_r g(p_r) >/(2|p_r|) .
     
Use compact smooth test amplitudes in p<0 away from zero. The D(p) nullspace at the SAME root is E_r=W Ran P_r, with orthogonal projection Q_r in the genuine gravitational inner product. Other eigenvalues of D(p_r) are nonzero on its orthogonal complement. On E_r the derivative is the strictly negative definite Hermitian form
     
    Q_r D'(p_r) Q_r = p_r Q_r V^-1 Q_r .
     
Its absolute Jacobian is |p_r| Q_r V^-1 Q_r, not |p_r| times the identity or its expectation. This is why it is unsafe to replace the coupled unit-lapse matter term by a mean volume on coherent energy-degenerate states.

The Abel group average may be written as the operator approximate delta eps/[pi(eps²+D(p)²)]. Near p_r the spectral cluster of D(p) through zero can be smoothly transported back to E_r by its actual finite Hermitian spectral projection. Its matrix at p_r+t is t L_r+O(t²), L_r=p_r Q_r V^-1 Q_r, which is definite and invertible. Substituting t=eps s in the group average, the cluster contribution tends to
     
    (1/pi) integral (1+s² L_r²)^−1 ds=|L_r|^-1 .
     
Dominated convergence follows from the uniform lower bound of the cluster eigenvalue magnitudes by c|t| in that neighborhood; other clusters stay separated from zero and contribute no delta. This direct argument includes degenerate roots, requires no selected eigenbasis across the crossing, and handles the actual noncommuting matrix derivative.

Let T_r:Ran P_r→E_r be W restricted to the input eigenspace. Its inverse on this range exists, and its measured metric relation is T_r^*(Q_r V^-1 Q_r)T_r=1 on Ran P_r. Hence the inverse Jacobian on E_r transported back to gravitational space is exactly
   
    Q_r (Q_r V^-1 Q_r)^-1 Q_r = W P_r W .
   
Proof: the restriction T_r is a bijection onto E_r, so the middle inverse is T_r T_r^* there, extended by zero. The full actual undensitized group-averaged form is therefore
     
    (f|g)_D = sum_r < f(p_r),W P_r W g(p_r) > / |p_r|
             = (sqrt(2) W f | sqrt(2) W g)_C .
     
Multiplication by sqrt(2) W on the auxiliary test amplitudes is the exact isometry after the respective null quotients and completions. It is not generally a kinematic unitary, and f_D=f_C without this dressing is not the equality. The factor sqrt(2) follows from the actual two-volume congruence; a common overall convention for the two averaging parameters may change a common normalization. This proves the two constraint choices define exactly the same selected physical branch Hilbert in the actual finite nonzero-volume sector even when p-root degeneracies are present and the values of the ordinary volume vary. The zero scalar root p=0 remains excluded; its derivative is singular.

## Spectral-measure derivation valid also in the boundedly invertible-volume infinite setting

There is a useful proof which does not rely on discrete eigenvalues. Suppose Theta is a self-adjoint chosen operator and W is a bounded positive, boundedly invertible volume-root factor on the gravitational Hilbert space, with D(p)=W^-1(p²−Theta)W^-1/2 defined on the congruence domain W D(Theta) (this is self-adjoint for bounded invertible congruence; take adjoints explicitly). This includes every finite Q chart just used, and compatible bounded regular-volume infinite charts. It must NOT be silently applied to the arbitrary actual unbounded raw W of the full infinite history chart without domain work.

For e>0 the exact resolvent congruence is
     
    (D(p)−i e)^-1 = 2 W [p²−Theta−2 i e V]^-1 W .
     
The imaginary regulator inside is the actual noncommuting positive V, not simply e. Set x=p², B=2V bounded positive and bounded below. The operator (Theta+i e B) is a bounded dissipative perturbation of the self-adjoint Theta in the upper half-plane. Its sign convention makes the semigroup exp(i t Theta−e t B) a contraction with decay at least exp(−e b_min t), t>=0. This follows first on the operator domain by differentiating squared norm, then by semigroup closure (bounded perturbation of the unitary generator). For real x
     
    (x−Theta−i e B)^-1
        = i integral_0^infty exp(−i t x) exp(i t Theta−e t B) dt .
     
Although Theta and B need not commute, the semigroup is of the combined generator; it is NOT split into separate unitary and damping factors. At fixed t it tends strongly to exp(i t Theta) by bounded Duhamel as e decreases. Its norm is bounded by one. For a smooth compact scalar test (arphi(x)), insert its absolutely integrable rapid Fourier transform into this resolvent expression and its adjoint. Dominated convergence therefore gives the weak operator-valued distributional limit
     
    lim_(e→0+) ∫ (1/pi) varphi(x) Im[(x−Theta−i e B)^-1] dx
          = varphi(Theta) .
     
The limit on the right is ordinary spectral calculus; one can verify it first with scalar eigenvalues using the Fourier inversion of their distributional delta, and the spectral theorem then proves it for arbitrary continuous/mixed spectrum. The damping B disappears in the limit without having been assumed commuting. This is the rigorous reason the non-scalar imaginary regulator inside the congruence gives the same spectral measure.

For compact scalar negative-root tests and gravitational components, change x=p², retain dp=dx/(2sqrt(x)) and the two exterior W factors in the above resolvent. Product scalar/gravitational tests give exactly the same weighted shell equality as the finite formula, now with the full spectral integral of Theta. Finite sums and completion give the same physical isometry f_D→sqrt(2)W f_D on test vectors. This is a useful infinite-volume-GUARDED statement whenever that actual congruence factor is bounded and invertible; imposing a bounded regular extension of W to prove it is not a theorem for the original unrestricted fractional volume operator.

## Complete observables and the interpretation of proper time

Under the physical isometry the D-representative kernel wavefunctions are W times the C-representative wavefunctions. Their raw kinematic inner products at one scalar reading need not be the same because W is not unitary and does not commute with the frequency. The correct physical representative is instead the normalized shell Hilbert of the previous actual scalar rigging. For example the normalized gravitational solution on C's positive spectral subspace evolves by the real square root K=√Theta; the corresponding D-representative solution is the W-dressed distribution, with exactly the induced physical inner product. Its wavefunctions may also have the standard scalar shell normalization factors; the above isometry already fixes them. True physical complete observables should be transported by this isometry as well. A kinematic gravitational operator on one representative's wavefunction is not necessarily the same unweighted matrix on the other. In particular an off-diagonal energy geometric probe cannot be compared by just assigning one scalar Jacobian to the entire state.

The exact finite physical equivalence of these two constraint densities does not make the ordinary unit-lapse unitary exp(−it D(p)) an observable proper-time trajectory on the constrained kernel; it is the constraint group being averaged. Conditional geometry at specified scalar readings is the corresponding physical complete-observable algebra. Nor does it prove the same density equivalence after arbitrary raw continuum inverse-volume domain choices or for independent inhomogeneous lapse constraints. The newly proved result concerns the original ordinary E/T + one homogeneous scalar on the actual nonzero-global-volume charts and explicitly chosen ordering, with no new matter dynamics or proxy replacement in the finite result. Lean checks the congruence, actual volume-dressed kernel, noncommuting imaginary-regulator algebra and shell factor; the true finite degenerate-root and infinite bounded-volume spectral-measure results are analytical.
