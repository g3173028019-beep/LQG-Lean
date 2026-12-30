import LQG.Canonical.NiehYan
import LQG.Canonical.HolstTorsion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Do not silently equate coordinate indices with internal orthonormal ones:
the Cartan equation applied to the reciprocal tetrad converts coordinates to
the coframe used in the purely algebraic torsion theorem. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section
abbrev TMat := Matrix Idx Idx ℝ
abbrev TorF := Idx→Idx→V

def rows (e : Idx→V) : TMat := Matrix.of e
def dual (e : Idx→V) (i : Idx) : V := fun k=>(rows e)⁻¹ k i

theorem dual_frame (e : Idx→V) (hu : IsUnit (rows e).det) (i j : Idx) :
    dual e i ⬝ᵥ e j= if i=j then 1 else 0 := by
  calc
    _ = ((rows e)*(rows e)⁻¹) j i := by
      simp only [dotProduct,dual,Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun k _=>mul_comm _ _)
    _ = _ := by rw [Matrix.mul_nonsing_inv _ hu]; simp [Matrix.one_apply,eq_comm]

/-- Components of (u_I Tᴵ)∧(v_J eᴶ), for arbitrary constant internal probes. -/
def scalarWedge (T : TorF) (e : Idx→V) (u v : V) (a b c : Idx) :=
  (u ⬝ᵥ T a b)*(v ⬝ᵥ e c)+(u ⬝ᵥ T b c)*(v ⬝ᵥ e a)+(u ⬝ᵥ T c a)*(v ⬝ᵥ e b)
def cartanEq (T : TorF) (e : Idx→V) :=
  ∀ u v a b c,scalarWedge T e u v a b c=scalarWedge T e v u a b c

theorem cartan_eq_iff (T : TorF) (e : Idx→V) (hu : IsUnit (rows e).det)
    (hs : ∀ a b,T b a= -T a b) : cartanEq T e ↔ ∀ a b,T a b=0 := by
  constructor
  · intro h
    let TI : TorsionComponents := fun i a b=>dual e i ⬝ᵥ T a b
    have ti_sk (i a b : Idx) : TI i a b= -TI i b a := by
      change dual e i ⬝ᵥ T a b = - (dual e i ⬝ᵥ T b a); rw [hs a b,dotProduct_neg,neg_neg]
    have ti_cartan : CartanVacuum TI := by
      intro i j a b c
      have z:=h (dual e i) (dual e j) a b c
      simp only [scalarWedge,dual_frame e hu] at z
      exact z
    have z:=(cartanVacuum_iff_zero TI ti_sk).mp ti_cartan
    intro a b
    have hm : (T a b) ᵥ* (rows e)⁻¹=0 := by
      funext i
      have hh:=congrFun (congrFun (congrFun z i) a) b
      change (dual e i ⬝ᵥ T a b)=0 at hh
      change (T a b) ⬝ᵥ (dual e i)=0; rw [dotProduct_comm]; exact hh
    have iz:=congrArg (fun v:V=>v ᵥ* rows e) hm
    simpa only [vecMul_vecMul,nonsing_inv_mul _ hu,vecMul_one,zero_vecMul] using iz
  · intro h u v a b c; simp [scalarWedge,h]

theorem holst_zero_of_cartan (W : Conn) (e : EField) (x : V)
    (hw : ∀ i,DifferentiableAt ℝ (W i) x) (he : ∀ i,ContDiff ℝ 2 (e i))
    (hn : ∀ y,IsUnit (rows (fun i=>e i y)).det)
    (hc : ∀ y,cartanEq (fun a b=>tor W e a b y) (fun a=>e a y)) (a b c d : Idx) :
    holst4 W e x a b c d=0 := by
  apply holst4_zero_of_no_torsion W e x hw he _ a b c d
  intro i j
  funext y
  exact ((cartan_eq_iff _ _ (hn y) (fun a b=>tor_skew W e a b y)).mp (hc y)) i j

#print axioms cartan_eq_iff
#print axioms holst_zero_of_cartan
end
end LQG.Canonical.Cartan4
