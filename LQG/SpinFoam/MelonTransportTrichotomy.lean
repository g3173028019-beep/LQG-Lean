import LQG.SpinFoam.MelonClosedTransportAlgebra

/-! Complete algebraic trichotomy of a determinant-one matrix over a
field where the quadratic characteristic polynomial splits, as it
does for the actual complex SL₂ closed transport. The only external
input is the existence of a square root of the discriminant and
characteristic ≠2. All basis constructions and distinctions between
regular, parabolic and scalar strata are kernel-checked. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

def discriminant (M : Mat K) : K := tr M^2-4*det M

def regRoot (M : Mat K) (δ : K) : K := (tr M+δ)/2
def oppRoot (M : Mat K) (δ : K) : K := (tr M-δ)/2

theorem two_quadratic_roots (M : Mat K) (δ : K)
    (h2 : (2:K)≠0) (hδ : δ^2=discriminant M) :
    (regRoot M δ)^2-tr M*regRoot M δ+det M=0 ∧
      (oppRoot M δ)^2-tr M*oppRoot M δ+det M=0 := by
  unfold regRoot oppRoot
  unfold discriminant at hδ
  constructor <;> grind

theorem root_sum_product (M : Mat K) (δ : K) (h2 : (2:K)≠0)
    (hδ : δ^2=discriminant M) :
    regRoot M δ+oppRoot M δ=tr M ∧ regRoot M δ*oppRoot M δ=det M := by
  unfold regRoot oppRoot
  unfold discriminant at hδ
  constructor <;> grind

theorem root_distinct_iff (M : Mat K) (δ : K) (h2 : (2:K)≠0) :
    regRoot M δ≠oppRoot M δ ↔ δ≠0 := by
  unfold regRoot oppRoot
  constructor <;> intro H J <;> apply H <;> grind

def Regular (M : Mat K) : Prop :=
  ∃r s:K, r≠s ∧ r*s=1 ∧ ∃z w:Vec K,wedge z w≠0 ∧
    applyMat M z=smul r z ∧ applyMat M w=smul s w

def Parabolic (M : Mat K) : Prop :=
  ∃r:K,(r=1 ∨ r= -1) ∧ ∃z w:Vec K,wedge z w≠0 ∧
    applyMat M z=smul r z ∧ applyMat M w=vadd z (smul r w)

def Central (M : Mat K) : Prop := M=scalarMat 1 ∨ M=scalarMat (-1)

theorem split_SL2_trichotomy (M : Mat K) (δ : K)
    (hd : det M=1) (h2 : (2:K)≠0) (hδ : δ^2=discriminant M) :
    Regular M ∨ Parabolic M ∨ Central M := by
  let r:=regRoot M δ
  let s:=oppRoot M δ
  obtain ⟨hr,hs⟩ := two_quadratic_roots M δ h2 hδ
  obtain ⟨sum,prod⟩ := root_sum_product M δ h2 hδ
  change r+s=tr M at sum
  change r*s=det M at prod
  by_cases h : δ=0
  · have rs : r=s := by unfold r s regRoot oppRoot;grind
    rw [←rs] at sum prod
    have htr : tr M=r+r := sum.symm
    have hdet : det M=r*r := prod.symm
    have sign := repeated_SL2_root_sign M r hd hdet
    by_cases H : M=scalarMat r
    · apply Or.inr
      apply Or.inr
      rcases sign with sign|sign
      · exact Or.inl (sign ▸ H)
      · exact Or.inr (sign ▸ H)
    · exact Or.inr (Or.inl ⟨r,sign,parabolic_basis M r htr hdet H⟩)
  · have h' : r≠s := (root_distinct_iff M δ h2).mpr h
    exact Or.inl ⟨r,s,h',prod.trans hd,split_regular_basis M r s h' hr hs⟩

/-- Characteristic polynomial of a matrix with two given eigenvectors,
derived from its action on the genuine determinant-one change of
basis, not merely from its trace in an assumed diagonal basis. -/
theorem trace_from_basis (M : Mat K) (z w : Vec K) (r s : K)
    (hw : wedge z w≠0) (h : applyMat M z=smul r z) (H : applyMat M w=smul s w) :
    tr M=r+s := by
  have z0:=congrArg Prod.fst h
  have z1:=congrArg Prod.snd h
  have w0:=congrArg Prod.fst H
  have w1:=congrArg Prod.snd H
  simp only [applyMat,smul] at z0 z1 w0 w1
  have E : (tr M-r-s)*wedge z w=0 := by
    simp only [tr,wedge]
    grind
  rcases Field.of_mul_eq_zero E with F|F
  · grind
  · exact False.elim (hw F)

theorem trace_from_jordan_basis (M : Mat K) (z w : Vec K) (r : K)
    (hw : wedge z w≠0) (h : applyMat M z=smul r z)
    (H : applyMat M w=vadd z (smul r w)) : tr M=r+r := by
  have z0:=congrArg Prod.fst h
  have z1:=congrArg Prod.snd h
  have w0:=congrArg Prod.fst H
  have w1:=congrArg Prod.snd H
  simp only [applyMat,smul,vadd] at z0 z1 w0 w1
  have E : (tr M-r-r)*wedge z w=0 := by
    simp only [tr,wedge]
    grind
  rcases Field.of_mul_eq_zero E with F|F
  · grind
  · exact False.elim (hw F)

theorem regular_discriminant_nonzero (M : Mat K) (hd : det M=1)
    (H : Regular M) : discriminant M≠0 := by
  obtain ⟨r,s,hrs,prod,z,w,hzw,h,H⟩:=H
  have T:=trace_from_basis M z w r s hzw h H
  have E : discriminant M=(r-s)^2 := by
    unfold discriminant;grind
  rw [E]
  intro F
  have G : (r-s)*(r-s)=0 := by grind
  rcases Field.of_mul_eq_zero G with G|G <;> apply hrs <;> grind

theorem parabolic_discriminant_zero (M : Mat K) (hd : det M=1)
    (H : Parabolic M) : discriminant M=0 := by
  obtain ⟨r,sign,z,w,hzw,h,H⟩:=H
  have T:=trace_from_jordan_basis M z w r hzw h H
  unfold discriminant
  rcases sign with rfl|rfl <;> grind

theorem central_discriminant_zero (M : Mat K) (H : Central M) :
    discriminant M=0 := by
  rcases H with rfl|rfl <;> simp only [discriminant,tr,det,scalarMat] <;> grind

theorem parabolic_not_scalar (M : Mat K) (H : Parabolic M) (q : K) :
    M≠scalarMat q := by
  obtain ⟨r,_,z,w,hzw,h,H⟩:=H
  intro E
  rw [E] at h H
  have h0:=congrArg Prod.fst h
  have h1:=congrArg Prod.snd h
  have H0:=congrArg Prod.fst H
  have H1:=congrArg Prod.snd H
  simp only [applyMat,scalarMat,smul,vadd] at h0 h1 H0 H1
  have L : wedge z w=0 := by simp only [wedge];grind
  exact hzw L

theorem trichotomy_disjoint (M : Mat K) (hd : det M=1) :
    (Regular M→¬Parabolic M ∧ ¬Central M) ∧
      (Parabolic M→¬Central M) := by
  constructor
  · intro H
    have h:=regular_discriminant_nonzero M hd H
    exact ⟨fun P=>h (parabolic_discriminant_zero M hd P),fun C=>h (central_discriminant_zero M C)⟩
  · intro H C
    rcases C with C|C
    · exact parabolic_not_scalar M H 1 C
    · exact parabolic_not_scalar M H (-1) C

#print axioms two_quadratic_roots
#print axioms split_SL2_trichotomy
#print axioms regular_discriminant_nonzero
#print axioms parabolic_not_scalar
#print axioms trichotomy_disjoint
end LQG.SpinFoam.ClosedTransport
