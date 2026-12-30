[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Ordinary γ: a single unengineered volume pings both signs; the adjacent volume is dark

Take the fixed integer-limit Bessel wall u=−1 on both arms of tr-open-soft-line-and-ordinary-density.md. This selects one separated physical wall family on the true fractional tapes. At the ordinary γ=19/80, small positive offset a=ε/4 and original positive projection P, use the **bare single volume** on just one outer arm, j=+2 (or j=−2). Its |v| tends to 8, not zero. Its probability of passing the physical scalar filter tends to **0.8233643**, and conditional on a pass it gives each exceptional density eigenvalue with probability **0.2437946**. In ρ_c units the two eigenvalues are asymptotic to **±0.07138555 a^(−1/4)**; all other density spectrum is uniformly bounded. In contrast the adjacent single site j=+1 (or −1), |v|→4, gives vanishing limiting probability to either exceptional outcome even though its positive-filter throughput is nonzero. The distinction is an exact cancellation in the signed physical density port, not a cutoff-dependent pattern. These are a→0 probabilities for this wall, not numbers from a chosen finite-offset simulation or a statement about all cosmological states.

## 1. Obtain the limiting nonzero port probability analytically

Use t=1+g, s=√t, r=γ/(1+s), x=r²=(s−1)/(s+1), g=γ². Per limiting integer arm the first two ordinary sites η₁=2y exp(−y), η₂=√2 η₁' (y=e^τ' in the affine chart, unrelated to scalar time) have Bessel overlaps
    E₁(ν)=2r^ν/s,       E₂(ν)=2√2 r^ν(g−sν)/s³ .
The D probe is w_(±1)=g/2, w_(±2)=−(1+g)/(4√2); its one-arm transform is W(ν)=r^ν(g+sν)/(2s) as proved in the earlier note. The integer u=−1 negative bound states have precisely κ=1,3,5,… on each arm with modes √(2κ)J_κ(γ y); there is no zero atom or negative continuous component. For normalization, differentiate the Bessel equation (H_B+κ²)J_κ=0 in κ and integrate Green's boundary form against J_κ: t→−∞ contributes zero for κ>0, and the unit sine/cosine phase derivative at t→+∞ contributes −1. Thus ∫|J_κ|²dt=1/(2κ), independently of γ. Equivalently this is [the classical Bessel square integral](https://dlmf.nist.gov/10.22). Other positive powers or a continuum of negative orders would give the wrong throughputs.

Subtract these negative contributions from the actual finite site inner products; both arms are present for w. Define S_j=(x∂_x)^j[x/(1−x²)]=Σ_(κ≥1 odd)κ^j x^κ. The elementary derivatives give
    S₁=g(t+1)/(8t),   S₂=g(t²+1)/(8s³),   S₃=g(t+1)(3t²−4t+3)/(16t²).
For limiting P₀ on the integer exterior arms,
    b²=||P₀w||²= (9g²+2g+1)/16 − (g² S₁+2g s S₂+t S₃)/t = 1/(16t²).
At subcritical γ<1 with A=(1−g)/2 this evaluates the earlier physical density asymptote exactly:
    ρ_±/ρ_c ∼ ± 1/[16(1+g)(aA)^(1/4)].
For supercritical γ>1 and the same nonresonant wall, the formula instead gives ρ_±/ρ_c∼±1/[16(1+g)√a]. The adjusted factor at γ=1 is given in the companion critical-clock note. The raw four-site w/||w|| is itself accepted with asymptotic probability 1/[t²(9g²+2g+1)], namely 0.7850226 at 19/80, and either sign on the accepted state has probability 1/2.

## 2. The operational single-volume distinction

Fix j=+1 or +2, on just one arm; the other arm gives the same result. With the above outer overlaps,
    ||P₀ e₁||²=1−8 S₁/t=1/t² ,
    <e₁,P₀w>=g/2−2(g S₁+s S₂)/t=0 .
Therefore the first site's projected state is orthogonal to the outer endpoint of the singular detector. For site 2, direct subtraction gives
    ||P₀ e₂||²=1−16(g² S₁−2g s S₂+t S₃)/t³
               =(1+8g²)/t⁴ .
By symmetry and the just-proved site-1 cancellation,
    <e₂,P₀w>=−2√2 b²/t=−√2/(8t³).
These are physical positive-filter quantities for the limiting original Bessel arms, not an inner product in an auxiliary two-mode fit.

For fixed outer sites u with no limiting zero spectral mass, the small-a positive projected Pu converges strongly to P₀u in the matched carrier basis by the earlier strong-resolvent result. Its normalized overlap with the low-energy endpoint ζ_a=Pe/||Pe|| tends to zero by splitting energy at a fixed small δ, since the latter is spectrally concentrated at zero. The two diverging physical density eigenvectors are asymptotically equal-amplitude ± combinations of ζ_a and P_aw/||P_aw||. Thus in a normalized accepted single site the limiting probability of each outcome is
    |<u,P₀w>|² / [2 b² ||P₀u||²].
This gives zero on e₁, and 1/[4(1+8g²)] on e₂. The site-2 **joint** probability per raw preparation for both passing AND seeing a given sign tends to 1/[4(1+g)^4]; conditional and unconditional rates are different. These single-volume tests do not require a coherent four-site source or a rapidly vanishing positive pass probability. They concern the infinite sequence of legitimate near-zero-offset sectors, not a bound violated at a particular stated finite a or a proof about the publication's ε=4 bounce.

Stock ThiemannPhysicalDensityPortCalibration verifies the exact cancellations after the odd-κ geometric series are summed and the numerical lower bounds as exact rationals. The true spectra and limiting measurement law are analytical; the earlier exact matching proof/finiteness conditions still apply.
