[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Fast-frequency averaged slow-current closure instead of instantaneous closure for the actual regular QSD physical path

The moving variance criterion reduced genuine full ordinary-QSD physical dynamics to integrated second-moment concentration of the actual slow geometry variables, for which a small local drift residual was sufficient. But the desired geometric derivative may carry rapid angular oscillations even if its physical mean evolution is smooth. Requiring its instantaneous norm residual to vanish would suppress harmless fast current components. Here allow fast commutator oscillations, absorb their primitive in a small corrected slow observable, and reduce the condition to genuinely averaged current closure. The result retains the full actual angular ordinary E/T reference and works with continuous angular spectrum; no four-mode projection or preselected isolated spectral band is needed to define the averaging. It supplies a different, weaker and physically meaningful target for proving the remaining actual slow geometry concentration.

## Corrected slow observables, without modifying the physical operator

Use the true bounded regular ordinary-QSD reference K_j(s)=g(B_j(s)) of the moving-collar packet, with actual time-ordered wave i ∂_s ψ=j K_j(s) ψ. Here K_j is the compact positive-root extension used for comparison; the original target remains the time-independent actual raw positive frequency with its selected homogeneous scalar. All norms here are at a fixed physical mesh; the physical scaling j is precisely ell²/eta as before.

Let O_i be the genuine commuting normalized current-total-spin/signed-volume guard observables on the actual chart, clipped boundedly when necessary outside their regular range (choose the clipping equal to the measured guard in the required collar, with smooth slow-functional calculus). Their actual current D_i(s)=i j[K_j(s),O_i] is uniformly bounded at fixed mesh by the earlier genuine ad_(j O_i) reference coefficient estimates. Suppose z'=F(z) is a candidate compact nondegenerate moving geometry law. F_i(O) uses the commuting guard spectral calculus and a bounded smooth Lipschitz extension on the guard range. Define the actual residual

    R_i(s)=D_i(s)−F_i(O).

Assume an actual decomposition

    R_i(s)=R_i^slow(s)+i[K_j(s),Y_i(s)]

with bounded Hermitian correctors Y_i(s); the corrector need not be an actual commuting geometric observable. Its physical role is just a proof primitive of the rapid residual. For the modified comparison readout O_i−Y_i(s)/j, its true reference Heisenberg derivative is exactly

    F_i(O)+R_i^slow(s)−(∂_s Y_i(s))/j.

No change to the reference dynamics, and certainly no change to the original ordinary QSD constraint, has been made. Its difference from the genuine original measured geometry O_i is bounded by ||Y_i||/j. Use the actual commuting spectral Lipschitz inequality for the UNCORRECTED slow O_i in F(O). Then the same integral centered-norm propagation gives, with E(s)=(sum_i||(O_i−z_i(s))ψ(s)||²)^1/2,

    E(s) <= e^(L|s|) [
       E(0) + (2 sup||Y||+integral||∂_s Y||)/j
             + integral (sum_i ||R_i^slow(s)ψ(s)||²)^1/2 ds ].

Here norms of Y mean the corresponding finite-component Euclidean operator-norm budget; constants can be kept at the fixed physical mesh. One may derive this by directly integrating the uncorrected equation and integrating the commutator primitive in its actual moving-reference interaction picture; the two endpoint terms account for the factor two. Thus an instantaneous residual of order one can be harmless if it oscillates with the actual fast generator and has a sufficiently small normalized primitive. No assertion that arbitrary order-one angular fluctuations average out is made.

## A gap-free exact finite-window current primitive on the actual full angular spectrum

For every fixed s freeze the actual reference K=K_j(s), and choose a fast averaging length τ>0. This is not a second physical evolution; it is an auxiliary integral over the actual complete reference spectral calculus at that instant. Define the genuine averaged operator and Hermitian weighted primitive

    A_τ(R)= (1/τ) integral_0^τ exp(iuK) R exp(−iuK) du,
    Y_τ(R)=−integral_0^τ (1−u/τ) exp(iuK) R exp(−iuK) du.

Direct integration by parts, using derivative i[K,exp(iuK)R exp(−iuK)], gives the EXACT identity

    R−A_τ(R) = i[K,Y_τ(R)].

In particular ||Y_τ(R)||<=τ ||R||/2, and ||A_τ(R)||<=||R||. This uses all actual retained angular modes and all reference eigenvalues, including continuous spectrum. There is no isolated-band assumption. Taking R_i^slow=A_τ(R_i) supplies precisely the decomposition above.

For the moving reference assume the bounded time derivative estimates ||∂_s K_j|| and ||∂_s R_i|| are uniform at the fixed mesh. For the chosen explicitly smooth moving cap families the latter follows from the corresponding time-differentiated slow-word commutator estimates (and can instead be separately checked); no claim is made for an arbitrary rapidly varying external fitting function. Differentiate the frozen auxiliary evolution by ordinary bounded Duhamel: ||∂_s exp(iuK)||<=u||∂_s K||. Thus

    ||∂_s Y_τ(R_i)|| <= (τ/2)||∂_s R_i||
                            +(τ²/3)||∂_s K|| ||R_i||.

Choose an increasing τ_j=o(sqrt(j)), e.g. j^(1/3), in the fixed-mesh high-spin sequence. The endpoint and time-derivative corrector contributions divided by j vanish. For a static reference even the larger range τ_j=o(j) is admissible. The remaining sufficient concentration condition in the moving proper geometry comparison is therefore

    integral_(−T)^T (sum_i ||A_(τ_j)(R_i(s)) ψ(s)||²)^1/2 ds ->0,

in place of the old instantaneous current residual norm condition. If the actual slow geometry current is concentrated only after these genuine fast oscillation averages, the same second-moment/regularity argument and genuine raw smooth-intertwiner dynamics follow.

## Difference-quotient measurement of actual averaged geometric currents

The averaged current itself has a simple physically useful identity:

    A_τ(D_i(s))
        = (j/τ)[ exp(iτ K_j(s)) O_i exp(−iτ K_j(s))−O_i ].

It is the actual reference finite-displacement slow geometry rate over the fast time window τ, whose physical width τ/j goes to zero but still samples increasingly many microscopic angular steps. This is NOT a derivative fitted at the initial event: it is evaluated at every elapsed physical s on the actual evolving reference wave. For a smooth bounded F_i of the commuting slow variables whose commutator satisfies ||[K_j,F_i(O)]||<=C/j (as follows by the established slow commutators and fixed smooth Fourier representation of F on its compact range), the ordinary integral bound gives

    ||A_τ(F_i(O))−F_i(O)|| <= C τ/j.

Thus to test the foregoing averaged closure one can instead compare this actual symmetric finite-displacement current with F_i(O) on the evolving reference state, integrating the norm through the physical interval. The true time-independent raw dynamics, including the earlier measured proper duration and actual generalized rigging, is subsequently compared by the smooth-cutoff argument; it is not replaced by the frozen auxiliary integral.

## Separated actual frequency blocks: what the average removes exactly

For any two actual spectral subspaces of K with ordered energies separated by a fixed d>0, let P and Q be their projections with upper block Q above lower P. The exact Sylvester equation for a QP block R_QP gives bounded corrector

    Z = integral_0^infty exp(−s(K_Q−c)) R_QP exp(s(K_P−c)) ds,
    K_Q Z−Z K_P=R_QP,

where c lies in the gap. Norm <=||R_QP||/d. Hence the averaged QP block obeys

    ||A_τ(R_QP)|| <= 2 ||R_QP||/(τ d).

This follows by expressing its auxiliary time rotation as the derivative of exp(iu K_Q) Z exp(−iu K_P) and integrating. Add the Hermitian adjoint block for a Hermitian physical residual. No discrete-spectrum assumption is involved. Thus truly separated actual spectral transitions contribute vanishing averaged drift even if their instantaneous local current is O(1); diagonal or near-resonant current components remain the hard dynamical test. The finite-window primitive already works without picking blocks and without assuming gaps; this observation specifies which genuine spectral parts are suppressed.

This result permits genuine fast graph-changing angular current fluctuations while testing a candidate finite physical slow trajectory. It narrows the remaining full original dynamics task to actual averaged slow-current closure (especially its resonant/diagonal parts) and measured regular centers, not instantaneous suppression of every angular mode. It does not prove such averaged closure for the desired nonuniform fixed-scale initial family, or derive the Einstein local evolution merely from matching initial derivatives. Lean checks the true corrected-current algebra and an independently exact discrete triangular summation identity. The continuous averaging primitives, Sylvester separation, derivative and Gronwall comparison are analytic.

