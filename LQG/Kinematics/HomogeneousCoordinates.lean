import LQG.Kinematics.SpinNetworkHaar
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Polynomial degree bookkeeping for the SU(2) Peter–Weyl basis. Functions
are restrictions to the *actual* determinant-one matrices; distinct abstract
monomials need not be independent. All dimension inequalities are one-way
until orthogonality supplies the matching lower bound. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.PW
open MeasureTheory
open scoped Matrix
abbrev Coord := Fin 2 × Fin 2
abbrev FunSpace := C(SU2,ℂ)
def entry (c : Coord) : FunSpace := ⟨fun u => u.val c.1 c.2,continuous_subtypeVal.matrix_elem _ _⟩
def mon (s : Multiset Coord) : FunSpace := (s.map entry).prod
def symMon {n : ℕ} (s : Sym Coord n) : FunSpace := mon s.val
def degree (n : ℕ) : Submodule ℂ FunSpace := Submodule.span ℂ (Set.range (@symMon n))
instance degree_finite (n : ℕ) : Module.Finite ℂ (degree n) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem raw_mem {n : ℕ} (s : Multiset Coord) (h : s.card = n) : mon s ∈ degree n :=
  Submodule.subset_span ⟨⟨s,h⟩,rfl⟩

theorem dim_bound (n : ℕ) : Module.finrank ℂ (degree n) ≤ (n+3).choose 3 := by
  have h := finrank_range_le_card (R := ℂ) (@symMon n)
  rw [Sym.card_sym_eq_choose, Fintype.card_prod, Fintype.card_fin] at h
  have eq : (2*2+n-1).choose n = (n+3).choose 3 := by
    have hh : 2*2+n-1 = n+3 := by omega
    rw [hh, ← Nat.choose_symm (show n ≤ n+3 by omega)]
    simp
  exact h.trans_eq eq

/-- Multiplication by det(U)=U00 U11−U01 U10 raises the chosen homogeneous
degree by two *without changing the function on SU(2)*. -/
theorem degree_raise (n : ℕ) : degree n ≤ degree (n+2) := by
  apply Submodule.span_le.mpr
  rintro f ⟨d,rfl⟩
  let s : Multiset Coord := (0,0) ::ₘ (1,1) ::ₘ d.val
  let t : Multiset Coord := (0,1) ::ₘ (1,0) ::ₘ d.val
  have hs : s.card = n+2 := by simp [s,d.2]
  have ht : t.card = n+2 := by simp [t,d.2]
  have idet : symMon d = mon s - mon t := by
    ext u
    have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp u.property).2
    rw [Matrix.det_fin_two] at hdet
    change mon d.val u = (mon s - mon t) u
    simp only [s,t,mon,Multiset.map_cons,Multiset.prod_cons,ContinuousMap.sub_apply,ContinuousMap.mul_apply]
    change mon d.val u = u.val 0 0 * (u.val 1 1 * mon d.val u) - u.val 0 1 * (u.val 1 0 * mon d.val u)
    linear_combination -(mon d.val u) * hdet
  rw [idet]; exact (degree _).sub_mem (raw_mem s hs) (raw_mem t ht)

def raw {n : ℕ} (c : Fin n → Coord) : FunSpace := ∏ i, entry (c i)
theorem ordered_mem {n : ℕ} (c : Fin n → Coord) : raw c ∈ degree n := by
  let s : Multiset Coord := (List.ofFn c : List Coord)
  have h : s.card = n := by simp [s]
  have hx : mon s = raw c := by simp [mon,s,raw,List.map_ofFn, List.prod_ofFn]
  rw [← hx]; exact raw_mem s h

def coefficientC (s : Label) : FunSpace :=
  ⟨coefficient s, (Dc s.twiceJ).matrix_elem s.src s.tgt⟩

theorem spin_mem (n : ℕ) (i j : I n) : coefficientC ⟨n,i,j⟩ ∈ degree n := by
  let e := Lightlike.SU2.emb n
  let val (s t : Lightlike.SU2.Str n) := raw (fun a => (s a,t a))
  have hex : coefficientC ⟨n,i,j⟩ = ∑ s, ∑ t, (star (e s i) * e t j) • val s t := by
    ext u
    change Lightlike.SU2.spinMat n u.val i j = _
    simp only [Lightlike.SU2.spinMat, Matrix.mul_apply,Matrix.conjTranspose_apply,
      Lightlike.SU2.kron_apply, Finset.sum_mul,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      smul_eq_mul,val,raw,ContinuousMap.prod_apply,entry,ContinuousMap.coe_mk,Function.comp_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro t _
    dsimp only [e]; ring
  rw [hex]
  exact (degree n).sum_mem (fun s _ => (degree n).sum_mem
    (fun t _ => (degree n).smul_mem _ (ordered_mem _)))

#print axioms dim_bound
#print axioms degree_raise
#print axioms spin_mem
end LQG.Kinematics.Graph.Spin.PW
