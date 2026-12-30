import LQG.SpinFoam.PrincipalGramComplex

/-! Finite realified duality nucleus for the actual Perron-normalized
channel. The infinite bounded/trace-class sandwich and spectral limits
are established analytically using the same physical half operators. -/
namespace LQG.SpinFoam.PerronPredualConvergence
open Lean.Grind Std
open LQG.SpinFoam.PrincipalGramAlgebra
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- If the observable embedding intertwines E with a self-adjoint
physical transfer S, then its adjoint embedding intertwines the
predual adjoint E^* with exactly the same S. -/
theorem predual_intertwine {m n : Nat}
    (G : Fin m→Fin n→K) (E : Fin n→Fin n→K) (S : Fin m→Fin m→K)
    (hI : ∀ x, analysis G (analysis E x)=analysis S (analysis G x))
    (hS : ∀ x y, dotF (analysis S x) y=dotF x (analysis S y))
    (y : Fin m→K) :
    adjoint E (adjoint G y)=adjoint G (analysis S y) := by
  have hp : ∀ x, dotF x (adjoint E (adjoint G y)) =
      dotF x (adjoint G (analysis S y)) := by
    intro x
    calc
      _ = dotF (analysis E x) (adjoint G y) := adjoint_pair E x _
      _ = dotF (analysis G (analysis E x)) y := adjoint_pair G _ y
      _ = dotF (analysis S (analysis G x)) y := by rw [hI]
      _ = dotF (analysis G x) (analysis S y) := hS _ _
      _ = _ := (adjoint_pair G x _).symm
  let a := adjoint E (adjoint G y)
  let b := adjoint G (analysis S y)
  let z : Fin n→K := fun i=>a i-b i
  have hpair : dotF z a=dotF z b := hp z
  have hzero : dotF z z=0 := by
    change dotF z (fun i=>a i-b i)=0
    rw [dotF_sub_right,hpair]
    grind
  rw [dot_self] at hzero
  have hz := (normSq_zero_iff z).mp hzero
  funext i
  have hi := congrArg (fun f=>f i) hz
  change a i-b i=0 at hi
  change a i=b i
  grind

#print axioms predual_intertwine
end LQG.SpinFoam.PerronPredualConvergence
