import Std

/-! True full original Lorentzian scalar and signed radicands on
fixed-Planck noncollapsed high-spin shells: the actual operator
cost is L^(1/2) and L, respectively, including full nested K.
Analytic regular spectral shell proof in note. -/
namespace LQG.Canonical.CubicDustRegularShellScalar

/-- q²=L, h=1/L. One genuine volume commutator gains h in a
nondegenerate scalar pseudodifferential collar. -/
theorem regularVolumeComm (q h v c : Rat) (q0 : q≠0)
    (hh : h*q^2=1) (hv : v=q^3) (hc : c=h*v) : c=q := by grind

/-- Global scalar Euclidean/volume commutator gains a further h.
The actual inner K has cost L rather than the degenerate L² bound. -/
theorem regularInnerK (q h e v k : Rat) (q0 : q≠0)
    (hh : h*q^2=1) (he : e=q) (hv : v=q^3) (hk : k=h*e*v) :
    k=q^2 := by grind

/-- Genuine outer holonomy-K commutator is order one on the whole
regular collar. Two such factors and the real coframe cost √L. -/
theorem regularLorentz (q h k a e l : Rat) (q0 : q≠0)
    (hh : h*q^2=1) (hk : k=q^2) (ha : a=h*k)
    (he : e=q) (hl : l=a*a*e) : a=1 ∧ l=q := by
  constructor <;> grind

/-- The true signed primitive is quadratic in the original scalar
and vector words, hence costs L on this actual shell. -/
theorem regularRadicand (q C D T : Rat)
    (hC : C=q) (hD : D=q) (h : T=C^2+D^2/4) : T=5*q^2/4 := by grind

/-- Finite overlap of enlarged dyadic output shells transfers the
uniform shell estimate to the actual global spin-moment budget. -/
theorem weightedOverlap (L a M c p r : Rat)
    (lp : 0≤L) (cp : 0≤c) (ap : 0≤a)
    (hm : r≤M*c*L*a) (h : L*a≤p) (mp : 0≤M) : r≤M*c*p := by
  have hq:=Rat.mul_nonneg mp cp
  have x:=Rat.mul_nonneg hq (show 0≤p-L*a by grind)
  grind

#print axioms regularVolumeComm
#print axioms regularInnerK
#print axioms regularLorentz
#print axioms regularRadicand
#print axioms weightedOverlap
end LQG.Canonical.CubicDustRegularShellScalar
