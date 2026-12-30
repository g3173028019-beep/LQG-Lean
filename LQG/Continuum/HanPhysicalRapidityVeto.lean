import Std
/-! Finite cancellation and error for hard rapidity truncation in
Han's signed integral. The real estimates for the physical moment are
attached in continuum-han-compact-cutoff.md. In particular one cannot
replace the following calculation by a probability union bound. -/
namespace LQG.Continuum.RapidityVeto
open Lean.Grind Std
variable {R:Type}[CommRing R]
def prod (f:α→R):List α→R
 | []=>1
 | i::s=>f i*prod f s
/-- Inclusion-exclusion on arbitrary sites with extra, already
marked sites 'a'. H is the mixed signed joint moment. -/
def exclude (H:List α→R)(a:List α) : List α→R
 | []=>H a
 | i::s=>exclude H a s-exclude H (i::a) s
theorem realized_product (F:α→R)(a s:List α):
 exclude (prod F) a s=prod F a *prod (fun i=>1-F i) s:=by
 induction s generalizing a with
 | nil=>simp only [exclude,prod,Semiring.mul_one]
 | cons i s ih=>simp only [exclude,prod,ih];grind
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
/-- Require the bound ONLY at actual subsets of the distinct
physical sites in the input list, never at repeated sites. -/
def onSelections (P:List α→Prop)(a:List α) : List α→Prop
 | []=>P a
 | i::s=>onSelections P a s ∧ onSelections P (i::a) s
/-- Strong uniformity: every k-fold moment costs d^k for any arrangement
of the k sites. No cardinality or density factor may be inserted into
each individual bound. -/
theorem both_bounds (H:List α→R)(d:R)(a s:List α)
 (mixed:onSelections (fun l=> -d^l.length≤H l ∧ H l≤d^l.length) a s):
 (-d^a.length*(1+d)^s.length≤exclude H a s ∧ exclude H a s≤d^a.length*(1+d)^s.length) ∧
 (-d^a.length*((1+d)^s.length-1)≤exclude H a s-H a ∧
 exclude H a s-H a≤d^a.length*((1+d)^s.length-1)):=by
 induction s generalizing a with
 | nil=>
   simp only [exclude,List.length_nil,Semiring.pow_zero,Semiring.mul_one]
   have B: -d^a.length≤H a ∧ H a≤d^a.length:=mixed;grind
 | cons i s ih=>
   have A:=ih a mixed.1;have B:=ih (i::a) mixed.2
   simp only [List.length_cons,Semiring.pow_succ] at B ⊢
   simp only [exclude]
   rcases A with ⟨⟨A₁,A₂⟩,⟨A₃,A₄⟩⟩
   rcases B with ⟨⟨B₁,B₂⟩,⟨_,_⟩⟩
   grind
/-- Error in the new partition normalized by its original signed
partition. One may substitute an expected conditional error epsilon
only *after* verifying the true fully disseminated moment. -/
theorem partition_error (H:List α→R)(d:R)(vac:H []=1)(s:List α)
 (mixed:onSelections (fun l=> -d^l.length≤H l ∧ H l≤d^l.length) [] s):
 1-((1+d)^s.length-1)≤exclude H [] s ∧
 exclude H [] s≤1+((1+d)^s.length-1):=by
 have C:=(both_bounds H d [] s mixed).2
 simp only [vac,List.length_nil,Semiring.pow_zero] at C
 grind
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Polar Haar integral for e^(−T r) sinh²r, multiplied by 4π³.
These algebraic pole coefficients are the ones left after elementary
integration; the genuine convergence threshold then is T>2. -/
theorem radial_poles {T a b c:R}(minus:(T-2)*a=1)(plus:(T+2)*b=1)(middle:T*c=1):
 T*(T^2-4)*(a+b-2*c)=8:=by grind
#print axioms realized_product
#print axioms partition_error
#print axioms radial_poles
end LQG.Continuum.RapidityVeto
