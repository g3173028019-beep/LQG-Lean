import LQG.SpinFoam.MelonQuadraticLossBounds

/-! Exact preservation of the physical quadratic loss under phase
derivatives holding the adapted projective coordinates fixed. A
smooth parameter change (including replacing six relative traces
by cycle phase coordinates) changes the coefficients of the
quadratic form but not its degree in the frozen angular variables.
The abstract differential/evaluation theorem below proves the
required derivative-loss bound for every positive derivative order,
once the coefficient derivative bound and physical coercivity are
provided. -/
namespace LQG.SpinFoam.DampedDerivative
open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem DiffLaw.neg (D : DiffLaw R) (x:R) : D.D (-x)= -D.D x := by
  have H:=D.add x (-x)
  have E:x+(-x)=0 := by grind
  rw [E,D.zero] at H
  grind

theorem DiffLaw.sub (D : DiffLaw R) (x y : R) : D.D (x-y)=D.D x-D.D y := by
  have E:x-y=x+(-y) := by grind
  rw [E,D.add,D.neg]
  grind

theorem iterates_add (D : DiffLaw R) (x y : R) (k : Nat) :
    iterates D (x+y) k=iterates D x k+iterates D y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterates,ih,D.add]

theorem iterates_sub (D : DiffLaw R) (x y : R) (k : Nat) :
    iterates D (x-y) k=iterates D x k-iterates D y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterates,ih,D.sub]

theorem iterates_mul_constant (D : DiffLaw R) (x c : R) (hc:D.D c=0) (k : Nat) :
    iterates D (x*c) k=iterates D x k*c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterates,ih,D.mul,hc,Semiring.mul_zero,Semiring.add_zero]

theorem iterates_one_positive_order (D : DiffLaw R) (k : Nat) (hk:0<k) :
    iterates D (1:R) k=0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases E:k=0
    · subst k;exact D.one
    · rw [iterates,ih (by omega),D.zero]

def sumFourRing (f : Fin 4→R) : R := f 0+f 1+f 2+f 3

def quadraticFourRing (a : Fin 4→Fin 4→R) (x : Fin 4→R) : R :=
  sumFourRing (fun i=>sumFourRing (fun j=>a i j*x i*x j))

theorem iterates_sum_four (D : DiffLaw R) (f : Fin 4→R) (k : Nat) :
    iterates D (sumFourRing f) k=sumFourRing (fun i=>iterates D (f i) k) := by
  simp only [sumFourRing,iterates_add]

theorem iterates_quadratic_four (D : DiffLaw R) (a : Fin 4→Fin 4→R) (x : Fin 4→R)
    (hx:∀i,D.D (x i)=0) (k : Nat) :
    iterates D (quadraticFourRing a x) k=
      quadraticFourRing (fun i j=>iterates D (a i j) k) x := by
  unfold quadraticFourRing
  rw [iterates_sum_four]
  congr 1
  funext i
  rw [iterates_sum_four]
  congr 1
  funext j
  rw [iterates_mul_constant D _ _ (hx j),iterates_mul_constant D _ _ (hx i)]

theorem differentiated_quadratic_loss (D : DiffLaw R) (r : R) (a : Fin 4→Fin 4→R)
    (x : Fin 4→R) (hx:∀i,D.D (x i)=0) (H:1-r=quadraticFourRing a x)
    (k : Nat) (hk:0<k) :
    iterates D r k= -quadraticFourRing (fun i j=>iterates D (a i j) k) x := by
  have E:=congrArg (fun v=>iterates D v k) H
  rw [iterates_sub,iterates_one_positive_order D k hk,iterates_quadratic_four D a x hx] at E
  grind

variable {S : Type} [Field S] [LE S] [LT S] [LawfulOrderLT S] [IsLinearOrder S] [OrderedRing S]

structure RealEvaluation (R S : Type) [CommRing R] [Field S] where
  value : R→S
  zero : value 0=0
  one : value 1=1
  add : ∀x y,value (x+y)=value x+value y
  mul : ∀x y,value (x*y)=value x*value y

theorem RealEvaluation.neg (E:RealEvaluation R S) (x:R) : E.value (-x)= -E.value x := by
  have H:=E.add x (-x)
  have J:x+(-x)=0 := by grind
  rw [J,E.zero] at H
  grind

theorem eval_sum_four (E:RealEvaluation R S) (f:Fin 4→R) :
    E.value (sumFourRing f)=sumFour (fun i=>E.value (f i)) := by
  simp only [sumFourRing,sumFour,E.add]

theorem eval_quadratic (E:RealEvaluation R S) (a:Fin 4→Fin 4→R) (x:Fin 4→R) :
    E.value (quadraticFourRing a x)=quadraticFour (fun i j=>E.value (a i j)) (fun i=>E.value (x i)) := by
  unfold quadraticFourRing quadraticFour
  rw [eval_sum_four]
  congr 1
  funext i
  rw [eval_sum_four]
  congr 1
  funext j
  rw [E.mul,E.mul]

/-- Physical regular-face loss derivative condition, reduced to
uniform coefficient derivatives and exactly the local angular
coercivity. No separate modulus gap is required. -/
theorem quadratic_loss_jet_comparable (D : DiffLaw R) (E : RealEvaluation R S)
    (r:R) (a:Fin 4→Fin 4→R) (x:Fin 4→R)
    (hx:∀i,D.D (x i)=0) (loss:1-r=quadraticFourRing a x)
    (k:Nat) (hk:0<k) (K c : S) (K0:0≤K) (c0:0<c)
    (coeff : ∀i j,-K≤E.value (iterates D (a i j) k) ∧ E.value (iterates D (a i j) k)≤K)
    (coercive:c*fourNormSq (fun i=>E.value (x i))≤1-E.value r) :
    -(4*K/c*(1-E.value r))≤E.value (iterates D r k) ∧
      E.value (iterates D r k)≤4*K/c*(1-E.value r) := by
  rw [differentiated_quadratic_loss D r a x hx loss k hk,E.neg,eval_quadratic]
  have H:=quadratic_coercive_derivative_budget
    (fun i j=>E.value (iterates D (a i j) k)) (fun i=>E.value (x i)) K c (1-E.value r)
    K0 c0 coeff coercive
  constructor <;> grind

#print axioms iterates_quadratic_four
#print axioms differentiated_quadratic_loss
#print axioms quadratic_loss_jet_comparable
end LQG.SpinFoam.DampedDerivative
