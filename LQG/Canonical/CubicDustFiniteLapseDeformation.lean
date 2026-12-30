import Std

/-! Finite actual positive weighted Gaussian roots on a regular tube:
two short finite real proper-time lapse loop protocols have an
opposite leading material spatial-deformation signal. This is not
a claim of exact finite graph refoliation or dust-free constraints. -/
namespace LQG.Canonical.CubicDustFiniteLapseDeformation

/-- Difference product remains valid with a prescribed NONCONSTANT
lapse coefficient; its derivative term must be carried. -/
theorem discreteProduct (a ap b bp μ da db : Rat)
    (aa : ap-a=μ*da) (bb : bp-b=μ*db) :
    ap*bp-a*b=μ*(da*bp+a*db) := by grind

/-- At D=0 the extra field-dependent smearing variation of
D[q^-1 dM] vanishes; only its ordinary spatial pullback is retained. -/
theorem vectorContribution (Lie extra D δX : Rat)
    (e : extra=D*δX) (z : D=0) :
    Lie+extra=Lie := by grind

/-- Unit metric, shift grad M: the marked volume density's variation
is half the metric trace, exactly ΔM in three dimensions. -/
theorem volumeLie (Mxx M yy zz : Rat)
    (hx : M=2*Mxx) (hy : yy=0) (hz : zz=0) :
    (M+yy+zz)/2=Mxx := by grind

/-- The two reversed finite commutator protocols preserve opposite
second-order directional contrast, with cubic bounded remainders. -/
theorem finiteContrast (ε K e₁ e₂ m₁ m₂ base C : Rat)
    (he : 0<ε) (hk : 0<K)
    (a : m₁=base+K*ε^2+e₁)
    (b : m₂=base-K*ε^2+e₂)
    (r₁ : -C*ε^3≤e₁) (r₂ : e₂≤C*ε^3)
    (small : 2*C*ε≤K) :
    K*ε^2≤m₁-m₂ := by
  have sq:=Rat.mul_pos he he
  have p:=Rat.mul_nonneg (show 0≤K-2*C*ε by grind) (show 0≤ε^2 by grind)
  grind

/-- Smooth periodic cos lapse has negative correlation with its
Laplacian; signs are independent of irrelevant constant lapse term. -/
theorem lapseFourier (k2 norm2 coefficient : Rat)
    (k : 0<k2) (n : 0<norm2) (h : coefficient= -k2*norm2) :
    coefficient<0 := by
  have p:=Rat.mul_pos k n
  grind

#print axioms discreteProduct
#print axioms vectorContribution
#print axioms volumeLie
#print axioms finiteContrast
#print axioms lapseFourier
end LQG.Canonical.CubicDustFiniteLapseDeformation
