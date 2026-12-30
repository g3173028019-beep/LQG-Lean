import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Complex.Basic
import Lean.Elab.Tactic.Omega

/-! Weight-level Clebsch–Gordan rule: explicitly decompose the whole rectangle
of magnetic pairs into strings of n+m−2k+1 weights, with no choice of phases. -/
namespace LQG.SpinFoam.Edge
open Complex Finset
open scoped BigOperators
noncomputable section

def PairIndex (a b : ℕ) := Fin (a+1) × Fin (b+1)
abbrev Channel (a b : ℕ) := Fin (min a b + 1)
def sizeAt (a b : ℕ) (k : Channel a b) := a+b-2*(k:ℕ)
abbrev Coupled (a b : ℕ) := Σ k : Channel a b, Fin (sizeAt a b k+1)

def pack (a b : ℕ) (x : PairIndex a b) : Coupled a b :=
  let i:=x.1.val
  let j:=x.2.val
  let k:=min i (b-j)
  have hi : i ≤ a := Nat.le_of_lt_succ x.1.isLt
  have hj : j ≤ b := Nat.le_of_lt_succ x.2.isLt
  let kd : Channel a b := ⟨k,by dsimp [k];omega⟩
  ⟨kd,⟨i+j-k,by dsimp [sizeAt,kd,k];omega⟩⟩

def unpack (a b : ℕ) (y : Coupled a b) : PairIndex a b :=
  let k:=y.1.val
  let l:=y.2.val
  have hk : k<min a b+1 := y.1.isLt
  have hl : l<a+b-2*k+1 := y.2.isLt
  let j:=min l (b-k)
  (⟨k+l-j,by dsimp [j];omega⟩,⟨j,by dsimp [j];omega⟩)

theorem pack_unpack (a b : ℕ) (y : Coupled a b) : pack a b (unpack a b y)=y := by
  rcases y with ⟨⟨k,hk⟩,⟨l,hl⟩⟩
  change l<a+b-2*k+1 at hl
  have hk' : (pack a b (unpack a b ⟨⟨k,hk⟩,⟨l,hl⟩⟩)).1=⟨k,hk⟩ := by
    apply Fin.ext;change min (k+l-min l (b-k)) (b-min l (b-k))=k;omega
  apply Sigma.ext hk'
  apply (Fin.heq_ext_iff (congrArg (fun k => sizeAt a b k+1) hk')).mpr
  change k+l-min l (b-k)+min l (b-k)-min (k+l-min l (b-k)) (b-min l (b-k))=l
  omega

theorem unpack_pack (a b : ℕ) (x : PairIndex a b) : unpack a b (pack a b x)=x := by
  rcases x with ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  apply Prod.ext <;> apply Fin.ext <;> simp only [pack,unpack] <;> omega

def magneticCoupling (a b : ℕ) : (Fin (a+1) × Fin (b+1)) ≃ Coupled a b :=
  ⟨pack a b,unpack a b,unpack_pack a b,pack_unpack a b⟩

def characterWeight (n : ℕ) (m : Fin (n+1)) : ℤ := (n:ℤ)-2*(m:ℕ)

theorem weight_preserved (a b : ℕ) (x : Fin (a+1)×Fin (b+1)) :
    characterWeight a x.1+characterWeight b x.2 =
    characterWeight (sizeAt a b (pack a b x).1) (pack a b x).2 := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := x
  simp only [characterWeight,pack,sizeAt];omega

def charLaurent (z : ℂ) (n : ℕ) : ℂ := ∑ i:Fin (n+1),z^characterWeight n i

theorem laurent_fusion (z : ℂ) (hz:z≠0) (a b:ℕ) :
    charLaurent z a*charLaurent z b=∑ k:Channel a b,charLaurent z (sizeAt a b k) := by
  simp only [charLaurent,Finset.sum_mul,Finset.mul_sum,←zpow_add₀ hz]
  rw [Finset.sum_comm]
  rw [←Fintype.sum_prod_type (f:=fun p:Fin (a+1)×Fin (b+1) => z^(characterWeight a p.1 + characterWeight b p.2)),←Fintype.sum_sigma']
  exact Fintype.sum_equiv (magneticCoupling a b) _ _ (fun x => congrArg (fun t:ℤ => z^t) (weight_preserved _ _ x))

#print axioms laurent_fusion
end
end LQG.SpinFoam.Edge
