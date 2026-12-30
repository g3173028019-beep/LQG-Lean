[Research notes · CP18](../../docs/guide.md) · Companion analysis, separate from the Lean proofs. Historical references may point to scripts in the original archive.

# Actual null/near-null trivalent packet has a nonlocal radial limit
Let G_{a,b,c}(R)=⟨Ξ_y,Ξ_x⟩, R=d(x,y), for the normalized actual three-spin singlet packet Ξ=(E^a⊗E^b⊗E^c)ι. Set c=a+b−2s, fixed integer s≥0, min(a,b)→∞; no fixed ratio a/b required. This is a true Lorentz transfer used inside the graph, not the entire graph. For p=(cosh R+iγ sinh R)^−1, every fixed R>0 has
```
lim (c+1) G_{a,b,c}(R) = 2 |p|²/(1−|p|²) Re[e^(iγsR) p^(s+1)].
```
Both Weyl poles survive; in particular at exact maximal coupling s=0 the nonzero positive limit is 2 cosh R /{(1+γ²)sinh²R [1+(1+γ²)sinh²R]}. Unlike the strict-triangle packet, it is not concentrated only near coincident frames.

Proof: compact frame rotations leave ι invariant. At fixed third magnetic index c−k its conditional squared CG weights times d_c sum to 1 by the scalar single-leg reduced state. They are supported exactly where i+j=k+s for the first two magnetic offsets by magnetic conservation. The true Cartan Weyl relation turns the third transfer into conjugate(t_k^c). For fixed k the two remaining indices range over a fixed finite set as dimensions grow. The proved magnetic pole limits t_i^a exp(−iγaR/2)→p^{i+1} and the analogues for b,c give the same limit p^{s+1}|p|^{2(k+1)} for every term in this conditional average; the exact leftover phase is exp(iγsR). No separate factorial asymptotic of CG coefficients is needed. Reflecting k→c−k conjugates the north result. For dominated summation in k use |t_a|,|t_b|≤1 and |t_k^c|≤q^{k+1}+q^{c−k+1}, q=(2cosh(R/2)−1)^−1<1. This proves the stated formula. It is dominated after multiplication by d_c over all H³: retain the two op bounds Cφ(R), and the third nuclear bound Cφ(R)[1+1_{R≤1}/R²]. This is integrable in H³. In curvature−1 normalization the exact integrated limit is
```
lim d_c ∫_{H³}G dx = 4π 2^s e^(γs arctanγ) |Γ((s+1+iγs)/2)|²
                      / [(1+γ²)^((s+3)/2) Γ(s+1)] > 0.
```
Indeed |p|²/(1−|p|²)=1/[(1+γ²)sinh²R], cancel the radial density, join the two conjugate half-lines, shift cosh(R+i arctanγ) back to the real axis (no pole crossed), and substitute u=e^{2R} to get the beta integral. At s=0 this is 4π²/(1+γ²)^{3/2}. Here γ real is fixed; this is neither a universal scalar prefactor for all spin foams nor the complete melon coefficient.

Core receipt MelonDegenerateCGOffset f125ff0856bf1fea36bef3714a3ba712f79465443beab563d951667923a76c04 verifies magnetic offset and pole algebra, not full analytic limit.
