import LQG.Geometry.PauliGrasp
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace LQG.Geometry.ALFinite
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp
variable {ι : Type} {m : Type} [Fintype m] [DecidableEq m]
abbrev Mat (m : Type) := Matrix m m ℂ
abbrev Legs (ι m : Type) := ι → Axis → Mat m
abbrev Triple (ι : Type) := ι × ι × ι

def grasp (J : Legs ι m) (t : Triple ι) : Mat m :=
  J t.1 .x * J t.2.1 .y * J t.2.2 .z +
  J t.1 .y * J t.2.1 .z * J t.2.2 .x +
  J t.1 .z * J t.2.1 .x * J t.2.2 .y -
  J t.1 .x * J t.2.1 .z * J t.2.2 .y -
  J t.1 .z * J t.2.1 .y * J t.2.2 .x -
  J t.1 .y * J t.2.1 .x * J t.2.2 .z
def distinct (t : Triple ι) : Prop := t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2

theorem herm_product3 (A B C : Mat m)
    (ha : Aᴴ=A) (hb : Bᴴ=B) (hc : Cᴴ=C)
    (hab : A*B=B*A) (hac : A*C=C*A) (hbc : B*C=C*B) :
    (A*B*C)ᴴ = A*B*C := by
  rw [conjTranspose_mul,conjTranspose_mul,ha,hb,hc]
  calc
    C*(B*A) = C*(A*B) := by rw [hab]
    _ = (C*A)*B := by rw [mul_assoc]
    _ = (A*C)*B := by rw [hac]
    _ = A*(C*B) := by rw [mul_assoc]
    _ = A*(B*C) := by rw [hbc]
    _ = A*B*C := by rw [mul_assoc]

theorem grasp_hermitian (J : Legs ι m) (t : Triple ι) (hd : distinct t)
    (hJ : ∀ i a, (J i a)ᴴ=J i a)
    (hcomm : ∀ i k, i≠k → ∀ a b, J i a * J k b=J k b*J i a) :
    (grasp J t)ᴴ=grasp J t := by
  have hh (a b c : Axis) :
      (J t.1 a * J t.2.1 b * J t.2.2 c)ᴴ=J t.1 a * J t.2.1 b * J t.2.2 c :=
    herm_product3 _ _ _ (hJ _ _) (hJ _ _) (hJ _ _)
      (hcomm _ _ hd.1 _ _) (hcomm _ _ hd.2.1 _ _) (hcomm _ _ hd.2.2 _ _)
  simp only [grasp,conjTranspose_add,conjTranspose_sub,hh]

abbrev cjM : Mat m →+* Mat m := (starRingEnd ℂ).mapMatrix
def cjV (v : m → ℂ) : m → ℂ := fun i => starRingEnd ℂ (v i)

theorem grasp_is_imaginary (J : Legs ι m) (t : Triple ι)
    (hx : ∀ i, cjM (J i .x)=J i .x)
    (hy : ∀ i, cjM (J i .y)=-J i .y)
    (hz : ∀ i, cjM (J i .z)=J i .z) :
    cjM (grasp J t) = -grasp J t := by
  simp only [grasp,map_add,map_sub,map_mul,hx,hy,hz]
  noncomm_ring

def raw (J : Legs ι m) (S : Finset (Triple ι)) (w : Triple ι → ℝ) : Mat m :=
  ∑ t ∈ S, ((w t : ℝ) : ℂ) • grasp J t

theorem raw_hermitian (J : Legs ι m) (S : Finset (Triple ι)) (w : Triple ι → ℝ)
    (hDistinct : ∀ t∈S, distinct t)
    (hJ : ∀ i a, (J i a)ᴴ=J i a)
    (hcomm : ∀ i k, i≠k → ∀ a b, J i a * J k b=J k b*J i a) :
    (raw J S w)ᴴ=raw J S w := by
  rw [raw,conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [conjTranspose_smul,grasp_hermitian J t (hDistinct t ht) hJ hcomm]
  simp

theorem cj_smul_real (r : ℝ) (A : Mat m) : cjM ((r : ℂ) • A)=(r : ℂ) • cjM A := by
  ext i j
  change starRingEnd ℂ ((r:ℂ)*A i j) = (r:ℂ)*starRingEnd ℂ (A i j)
  simp

theorem raw_is_imaginary (J : Legs ι m) (S : Finset (Triple ι)) (w : Triple ι → ℝ)
    (hx : ∀ i, cjM (J i .x)=J i .x)
    (hy : ∀ i, cjM (J i .y)=-J i .y)
    (hz : ∀ i, cjM (J i .z)=J i .z) :
    cjM (raw J S w) = -raw J S w := by
  simp only [raw,map_sum,cj_smul_real,grasp_is_imaginary J _ hx hy hz,smul_neg,Finset.sum_neg_distrib]

theorem cj_eigen (A : Mat m) (v : m → ℂ) (r : ℝ) (h : A*ᵥv=(r:ℂ) • v) :
    cjM A *ᵥ cjV v = (r:ℂ) • cjV v := by
  funext i
  change (A.map (starRingEnd ℂ) *ᵥ ((starRingEnd ℂ) ∘ v)) i = (r:ℂ)*starRingEnd ℂ (v i)
  have hi := congrArg (fun w : m → ℂ => starRingEnd ℂ (w i)) h
  simpa [Matrix.mulVec, Matrix.map_apply, Function.comp_apply, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul] using hi

theorem orientation_partner (A : Mat m) (hA : cjM A=-A) (v : m → ℂ) (r : ℝ)
    (h : A*ᵥv=(r:ℂ) • v) (hv : v≠0) :
    A*ᵥcjV v=((-r:ℝ):ℂ) • cjV v ∧ cjV v≠0 := by
  have he := cj_eigen A v r h
  rw [hA,neg_mulVec] at he
  constructor
  · have ee := congrArg Neg.neg he
    simpa [neg_smul] using ee
  · intro hz
    apply hv
    funext i
    have e := congrFun hz i
    have e' := congrArg (starRingEnd ℂ) e
    simpa [cjV] using e'

variable [Fintype ι]
def gauss (J : Legs ι m) (v : m → ℂ) : Prop := ∀ a, (∑ i, J i a)*ᵥv=0
theorem partner_gauss (J : Legs ι m)
    (hx : ∀ i, cjM (J i .x)=J i .x)
    (hy : ∀ i, cjM (J i .y)=-J i .y)
    (hz : ∀ i, cjM (J i .z)=J i .z)
    (v : m→ℂ) (hv : gauss J v) : gauss J (cjV v) := by
  intro a
  have he := cj_eigen (∑ i, J i a) v 0 (by simpa using hv a)
  rw [map_sum] at he
  cases a with
  | x => simpa only [hx,Complex.ofReal_zero,zero_smul] using he
  | z => simpa only [hz,Complex.ofReal_zero,zero_smul] using he
  | y => simpa only [hy,Finset.sum_neg_distrib,neg_mulVec,Complex.ofReal_zero,zero_smul,neg_eq_zero] using he

#print axioms grasp_hermitian
#print axioms grasp_is_imaginary
#print axioms raw_hermitian
#print axioms raw_is_imaginary
#print axioms orientation_partner
#print axioms partner_gauss
end
end LQG.Geometry.ALFinite
