import LQG.Kinematics.SharedKnotFullALReadout
/-! All-spin Gram kernel for two genuine mixed words with common
carrier conjugacy-class data. The diagonal is exactly character
orthogonality; the off-site matrix is diagonal in spin but suppressed
by dimension squared. The proof uses the real Haar law and actual
SU(2) matrix characters of symmetric powers, not a dimension-count
surrogate. The finite projection gives 7/16 at spin 1/2 and 1/3 at
spin 1 on the four-contact graph. -/
noncomputable section
namespace LQG.Kinematics.Graph.SharedKnotHaar
open MeasureTheory MeasureTheory.Measure Spin
open scoped ComplexConjugate
def dimC (j:ℕ):ℂ:=j+1
def sewn (j:ℕ) (m k:SU2):ℂ:=(character j k/dimC j)*character j m
theorem conditional (j:ℕ) (m k:SU2):(∫r:SU2,mixedChar j m k r ∂H)=sewn j m k:=
  HiddenSchur.spectral j k m
theorem same (i j:ℕ) (k r:SU2):
    (∫m:SU2,mixedChar i m k r*star (mixedChar j m k r) ∂H)=if i=j then 1 else 0:=by
  let f:=fun m:SU2=>character i m*star (character j m)
  change (∫m:SU2,f ((r*k*r⁻¹)*m) ∂H)=_
  rw [integral_mul_left_eq_self (μ:=H) f];exact character_orthonormal ..
theorem two_marks_cond (i j:ℕ) (m k:SU2):
    (∫a:SU2,∫b:SU2,mixedChar i m k a*star (mixedChar j m k b) ∂H ∂H)=
      sewn i m k*star (sewn j m k):=by
  have conjmean:(∫b:SU2,star (mixedChar j m k b) ∂H)=star (sewn j m k):=by
    change (∫b:SU2,conj (mixedChar j m k b) ∂H)=_
    rw [integral_conj,conditional];rfl
  simp_rw [integral_const_mul,conjmean,integral_mul_const,conditional]
theorem two_marks (i j:ℕ):
    (∫k:SU2,∫m:SU2,∫a:SU2,∫b:SU2,mixedChar i m k a*star (mixedChar j m k b) ∂H ∂H ∂H ∂H)=
      if i=j then (dimC i)⁻¹^2 else 0:=by
  simp_rw [two_marks_cond]
  have reald (t:ℕ):star (dimC t)=dimC t:=by simp [dimC]
  have expr (k m:SU2):sewn i m k*star (sewn j m k)=
      ((dimC i)⁻¹*(dimC j)⁻¹*(character i k*star (character j k)))*
        (character i m*star (character j m)):=by simp [sewn,reald,div_eq_mul_inv];ring
  simp_rw [expr,integral_const_mul,character_orthonormal]
  by_cases e:i=j
  · subst j;simp [integral_const_mul,character_orthonormal,pow_two]
  · simp [e]
/-- Sum all ordered pairs in a finite cyclic stabilizer average. -/
def gram (j:ℕ) {n:ℕ} (a b:Fin n):ℂ:=if a=b then 1 else (dimC j)⁻¹^2
theorem row (j n:ℕ) (a:Fin n):
    ∑b:Fin n,gram j a b=1+((n:ℂ)-1)*(dimC j)⁻¹^2:=by
  have eq (b:Fin n):gram j a b=(dimC j)⁻¹^2+(if a=b then 1-(dimC j)⁻¹^2 else 0):=by
    by_cases h:a=b <;> simp [gram,h]
  simp_rw [eq];rw [Finset.sum_add_distrib];simp [Finset.sum_ite_eq,nsmul_eq_mul];ring
theorem projected (j n:ℕ) (hn:n≠0):
    ((n:ℂ)⁻¹)^2*(∑a:Fin n,∑b:Fin n,gram j a b)=
      ((1+((n:ℂ)-1)*(dimC j)⁻¹^2)/(n:ℂ)):=by
  simp_rw [row];simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have nz:(n:ℂ)≠0:=by exact_mod_cast hn
  field_simp
#print axioms two_marks
#print axioms projected
end LQG.Kinematics.Graph.SharedKnotHaar
