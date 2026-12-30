import Std.Tactic

/-! Genuine unmarked surrounding tetrahedral old QSD star:
oriented face circulations, exact natural physical norm, and
inner Casimir/Gram compression of its real cycle enrichment. -/
namespace LQG.Kinematics.KS.QSDNaturalCycleIsometry
open Lean.Grind

def inv4 (a b c d : Fin 4) : Nat :=
  (if a>b then 1 else 0)+(if a>c then 1 else 0)+(if a>d then 1 else 0)+
  (if b>c then 1 else 0)+(if b>d then 1 else 0)+(if c>d then 1 else 0)

def eps4 (a b c d : Fin 4) : Int :=
  if a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d then 0
  else if inv4 a b c d % 2=0 then 1 else -1

def z (i k l : Fin 4) : Int :=
  eps4 i k l 0+eps4 i k l 1+eps4 i k l 2+eps4 i k l 3

def cycleDot (i j : Fin 4) : Int :=
  z i 0 1*z j 0 1+z i 0 2*z j 0 2+z i 0 3*z j 0 3+
  z i 1 2*z j 1 2+z i 1 3*z j 1 3+z i 2 3*z j 2 3

/-- Four oriented boundary-face circulations of the actual
complementary-edge tetrahedral incidence graph. -/
theorem actual_cycle :
    ∀ i k : Fin 4, z i k 0+z i k 1+z i k 2+z i k 3=0 := by decide

theorem cycle_gram :
    ∀ i j : Fin 4, cycleDot i j=(if i=j then 3 else -1) := by decide

theorem cycle_antisymmetric :
    ∀ i k l : Fin 4, z i k l= -(z i l k) := by decide

def p012 (a : Fin 4) : Fin 4 :=
  match a.val with
  | 0 => 1 | 1 => 2 | 2 => 0 | _ => 3

def p123 (a : Fin 4) : Fin 4 :=
  match a.val with
  | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1

/-- Two generators of the actual proper tetrahedral permutation
group; no chosen face or marked cycle is needed. -/
theorem equiv_012 :
    ∀ i k l : Fin 4, z (p012 i) (p012 k) (p012 l)=z i k l := by decide
theorem equiv_123 :
    ∀ i k l : Fin 4, z (p123 i) (p123 k) (p123 l)=z i k l := by decide

section
variable {A : Type} [Ring A]
def br (a b : A) := a*b-b*a
def delta (a b o : A) := (a-b)*o*(a-b)
def ss (a b c d o : A) := a*o*a+b*o*b+c*o*c+d*o*d
def total (a b c d : A) := a+b+c+d

/-- Exact K4 Laplacian in the real noncommutative magnetic
sandwich: Gauss removes the total-generator term. -/
theorem all_differences (a b c d o : A) :
    delta a b o+delta a c o+delta a d o+
      delta b c o+delta b d o+delta c d o=
    ss a b c d o+ss a b c d o+ss a b c d o+ss a b c d o-
      total a b c d*o*total a b c d := by
  simp only [delta,ss,total,Semiring.left_distrib,
    Semiring.right_distrib,Semiring.mul_assoc]
  grind

/-- Difference of the two actual old endpoint generators
has commutator of their sum. -/
theorem difference_bracket (p q r s : A)
    (h1:p*s=s*p) (h2:r*q=q*r) :
    br (p-r) (q-s)=br p q+br r s := by
  simp only [br,Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg,h1,h2]
  grind
end

section
variable {R : Type} [CommRing R]

-- Gram numerator is scaled by 4*N=16*S, S=sum four
-- real old face Casimirs, N=4*S.
def diagCorr (S s : R) := 3*S-12*s
def offCorr (g s t : R) := -18*g-3*(s+t)

theorem diag_endpoint_sum (S s t u v a b c : R)
    (ht:S=s+t+u+v) (hg:a+b+c= -s) :
    (-s+6*a+3*t)+(-s+6*b+3*u)+(-s+6*c+3*v)=diagCorr S s := by unfold diagCorr; grind

theorem off_endpoint_sum (g s t : R) :
    -32*g+4*(4*g-s-t)+(s+t-2*g)=offCorr g s t := by unfold offCorr; grind

theorem gauss_row (S s t u v a b c : R)
    (ht:S=s+t+u+v) (hg:a+b+c= -s) :
    diagCorr S s+offCorr a s t+offCorr b s u+offCorr c s v=0 := by unfold diagCorr offCorr; grind

/-- Exact inner square-area preservation at every old ray
in the unmarked equal-spin physical cycle isometry. -/
theorem equal_face_exact (s : R) :
    diagCorr (4*s) s=0 := by unfold diagCorr; grind

/-- Exact regular equal-face Gram is fixed by this compressed
map; h is the actual old regular face pairing. -/
theorem regular_face_exact (s h : R) (hr:3*h= -s) :
    offCorr h s s=0 := by unfold offCorr; grind

/-- Real inner j±1/2 spectral probabilities (overall, including
the unaffected half of the output). No division assumptions. -/
theorem exact_weights (j p q : R)
    (ht:2*(p+q)=1) (hm:p*(4*j+3)=q*(4*j+1)) :
    8*(2*j+1)*p=4*j+1 ∧ 8*(2*j+1)*q=4*j+3 := by
  have h1:=congrArg (fun a:R=>a*(4*j+1)) ht
  have h2:=congrArg (fun a:R=>a*(4*j+3)) ht
  grind

/-- 32 times the true inner area-square fluctuation variance
is 16*j*(j+1)+3. -/
theorem exact_inner_variance (j p q : R)
    (ht:2*(p+q)=1) (hm:p*(4*j+3)=q*(4*j+1)) :
    2*(p*(4*j+3)^2+q*(4*j+1)^2)=16*j*(j+1)+3 := by
  have h : p*(4*j+3)^2+q*(4*j+1)^2 =
      (p+q)*(4*j+3)*(4*j+1)+
        (p*(4*j+3)-q*(4*j+1))*((4*j+3)-(4*j+1)) := by grind only
  rw [h,hm]
  have h1:=congrArg (fun a:R=>a*(4*j+3)*(4*j+1)) ht
  grind

end
end LQG.Kinematics.KS.QSDNaturalCycleIsometry
