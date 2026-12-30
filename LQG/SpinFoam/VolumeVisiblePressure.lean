import LQG.SpinFoam.PrincipalSpectralFrame

/- Weighted true spectral moment nuclei and faithful support
pairing for the volume-visible principal sector. The compact
infinite-operator/physical state proof is analytic. -/
namespace LQG.SpinFoam.VolumeVisiblePressure
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def evenMoment {n : Nat} (l w : Fin n→K) (k : Nat) : K :=
  sumF n (fun i => (w i)^2*((l i)^k)^2)

/-- True weighted even moments have monotone adjacent ratios after
clearing positive denominators. All finite spectral coefficients
are admitted, not just a selected leading eigenspace. -/
theorem even_moment_convex {n : Nat} (l w : Fin n→K) (k : Nat) :
    (evenMoment l w (k+1))^2 ≤
      evenMoment l w k * evenMoment l w (k+2) := by
  let x : Fin n→K := fun i=>w i*(l i)^k
  let y : Fin n→K := fun i=>w i*(l i)^(k+2)
  have h := finite_cauchy x y
  have hx : normSq x = evenMoment l w k := by
    unfold normSq evenMoment x
    apply congrArg (sumF n)
    funext i
    grind only
  have hy : normSq y = evenMoment l w (k+2) := by
    unfold normSq evenMoment y
    apply congrArg (sumF n)
    funext i
    grind only
  have hxy : dotF x y = evenMoment l w (k+1) := by
    unfold dotF evenMoment x y
    apply congrArg (sumF n)
    funext i
    have hp : (l i)^(k+2)=(l i)^k*l i*l i := by
      rw [show k+2=(k+1)+1 by omega, Semiring.pow_succ, Semiring.pow_succ]
    rw [hp,Semiring.pow_succ]
    grind only
  rw [hxy,hx,hy] at h
  exact h

/-- Positive faithful diagonal weights have strictly positive
pairing with every nonzero positive diagonal distribution. -/
theorem faithful_pairing_pos {n : Nat} (w p : Fin n→K)
    (hw : ∀ i,0<w i) (hp : ∀ i,0≤p i)
    (hn : ∃ i,0<p i) :
    0<sumF n (fun i=>w i*p i) := by
  have hnn : ∀ i,0≤w i*p i := fun i=>
    OrderedRing.mul_nonneg (Preorder.le_of_lt (hw i)) (hp i)
  have hsum := sumF_nonneg n _ hnn
  by_cases hzero : sumF n (fun i=>w i*p i)=0
  · have hall := (sumF_eq_zero_iff n _ hnn).mp hzero
    obtain ⟨i,hi⟩ := hn
    have hpos := OrderedRing.mul_pos (hw i) hi
    have hzi := hall i
    grind
  · grind

#print axioms even_moment_convex
#print axioms faithful_pairing_pos
end LQG.SpinFoam.VolumeVisiblePressure
