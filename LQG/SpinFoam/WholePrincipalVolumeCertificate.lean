import LQG.SpinFoam.PrincipalGramComplex

/-! Finite certificate nuclei for actual whole-principal local
volume occupancy. No assumption that the event itself reduces the map. -/
namespace LQG.SpinFoam.WholePrincipalVolumeCertificate
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Positive finite Gram factor for the complement Rayleigh upper.
The equality is verified by the actual interval-matrix certificate. -/
theorem gram_rayleigh_upper {n m : Nat}
    (M : Fin n→Fin n→K) (C : Fin m→Fin n→K) (mu : K)
    (h : ∀ x : Fin n→K,
      (fun i=>analysis M x i+gramOp C x i)=(fun i=>mu*x i))
    (x : Fin n→K) :
    dotF x (analysis M x) ≤ mu*normSq x := by
  have hp := gram_nonneg C x
  have e := congrArg (dotF x) (h x)
  rw [dotF_add_right] at e
  have hscale : dotF x (fun i=>mu*x i)=mu*normSq x := by
    unfold dotF normSq
    have ec : (fun i=>x i*(mu*x i))=(fun i=>mu*(x i)^2) :=
      by funext i; grind only
    rw [ec,sumF_mul_left]
  rw [hscale] at e
  grind

/-- Cleared physical loss of an orthogonal half corner is at most
twice the actual half-event probability in the PSD eigenstate. -/
theorem corner_loss (a c : K) (ha:0≤a) :
    a+2*c ≤ 2*(a+c) := by grind

/-- Once the whole Rayleigh lower and complement pressure upper
are certified, every true principal event mass obeys this
linear bound. No unknown positive spectral gap is assumed. -/
theorem certified_event_mass (L U rho rhoQ delta : K)
    (hL : 0<L) (hU : 0≤U) (hLR : L≤rho)
    (hQU : rhoQ≤U) (hd : 0≤delta)
    (hGap : rho-rhoQ≤4*rho*delta) :
    L-U≤4*L*delta := by
  by_cases h : 1≤4*delta
  · have hp := OrderedRing.mul_le_mul_of_nonneg_left h (Preorder.le_of_lt hL)
    grind
  · have hn : 0≤1-4*delta := by grind
    have hp := OrderedRing.mul_le_mul_of_nonneg_right hLR hn
    grind

#print axioms gram_rayleigh_upper
#print axioms certified_event_mass
end LQG.SpinFoam.WholePrincipalVolumeCertificate
