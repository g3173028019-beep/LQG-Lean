import Std
/-! Positive raw quadratic group averaging produces the k^{-1/2} shell
half-density in the unit dk physical representation. A finite volume
moment would give H(k)=sqrt(2 c k) exp(-itk) V(k) with smooth raw finite-
tape germ H and a nonzero analytic germ V. After squaring, these imply
the impossible all-orders Taylor-coefficient identity H²=C k B², with B
the nonflat analytic clock-times-volume numerator. This verifies the
formal-germ obstruction in arbitrary order, including flat raw Taylor
jets, not just the first threshold coefficient. Analytic identification
of the actual positive volume transform is separate. -/
namespace LQG.Phenomenology.TRRawRiggingGerm
open Std Lean.Grind
variable {R:Type} [Field R]

def firstSum (f:Nat→R) : Nat→R
| 0=>0
| n+1=>firstSum f n+f n

private theorem allzero (f:Nat→R)(n:Nat)(h:∀i<n,f i=0):firstSum f n=0:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have z:=ih (fun i hi=>h i (by omega))
    have v:=h n (by omega)
    rw [firstSum,z,v];grind

private theorem one_term (f:Nat→R)(n k:Nat)(hk:k<n)
    (h:∀i<n,i≠k→f i=0):firstSum f n=f k:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases e:k=n
    · subst k
      have z:=allzero f n (fun i hi=>h i (by omega) (by omega))
      rw [firstSum,z];grind
    · have prev:=ih (by omega) (fun i hi=>h i (by omega))
      have z:=h n (by omega) (by omega)
      rw [firstSum,prev,z];grind

/-- Normalized Taylor jets use coefficients /n!, hence ordinary Cauchy
multiplication also for one-sided smooth germs. -/
def product (A B:Nat→R)(n:Nat):R:=firstSum (fun i=>A i*B (n-i)) (n+1)

theorem product_before (A B:Nat→R)(j k n:Nat)
    (a:∀i<j,A i=0)(b:∀i<k,B i=0)(small:n<j+k):
    product A B n=0:=by
  apply allzero
  intro i hi
  by_cases c:i<j
  · rw [a i c];grind
  · rw [b (n-i) (by omega)];grind

theorem product_leading (A B:Nat→R)(j k:Nat)
    (a:∀i<j,A i=0)(b:∀i<k,B i=0):
    product A B (j+k)=A j*B k:=by
  unfold product
  have one:=one_term (fun i=>A i*B (j+k-i)) (j+k+1) j (by omega)
  have h:∀i<j+k+1,i≠j→A i*B (j+k-i)=0:=by
    intro i hi ne
    by_cases c:i<j
    · rw [a i c];grind
    · rw [b (j+k-i) (by omega)];grind
  simpa only [Nat.add_sub_cancel_left] using one h

def shifted (C:R)(B:Nat→R):Nat→R
| 0=>0
| n+1=>C*B n

private theorem cut_induct (A:Nat→R)(n:Nat)
    (step:∀ j<n,(∀i<j,A i=0)→A j=0):∀i<n,A i=0:=by
  induction n with
  | zero=>intro i hi;omega
  | succ n ih=>
    have prev:=ih (fun j hj=>step j (by omega))
    intro i hi
    by_cases eq:i=n
    · subst i;exact step n (by omega) prev
    · exact prev i (by omega)

/-- B has a first nonzero Taylor coefficient m. No degree assumption is
made on H: the proof forces all H₀,...,H_m to zero by induction, then
contradicts equality of the two sides at degree 2m+1. -/
theorem no_raw_smooth_square (H B:Nat→R)(C:R)(hc:C≠0)(m:Nat)
    (before:∀i<m,B i=0)(lead:B m≠0):
    ¬∀n,product H H n=shifted C (product B B) n:=by
  intro eq
  have z (j:Nat)(lt:j<m+m+1):shifted C (product B B) j=0:=by
    cases j with
    | zero=>rfl
    | succ v=>
      rw [shifted,product_before B B m m v before before (by omega)]
      grind
  have raw0:∀i<m+1,H i=0:=by
    apply cut_induct
    intro j hj prev
    have a:=product_leading H H j j prev prev
    have b:=eq (j+j)
    have c:=z (j+j) (by omega)
    grind
  have lhs:=product_before H H (m+1) (m+1) (m+m+1) raw0 raw0 (by omega)
  have rhs:=product_leading B B m m before before
  have top:=eq (m+m+1)
  rw [shifted,rhs,lhs] at top
  grind

end LQG.Phenomenology.TRRawRiggingGerm
#print axioms LQG.Phenomenology.TRRawRiggingGerm.product_leading
#print axioms LQG.Phenomenology.TRRawRiggingGerm.no_raw_smooth_square
