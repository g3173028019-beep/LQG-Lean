import LQG.Phenomenology.RotatingHorizonAllColorImages

/-! # Actual all-colour character width in a physical fixed-area shell
This does not assume a Gaussian law. The exact summed magnetic variance
of an arbitrary labelled colour list gives the curvature used in the
conditional finite-level angular analysis. The separate quartic
coefficient controls the remainder. -/
namespace LQG.Phenomenology.RotatingMagneticVariance
open LQG.Phenomenology.RotatingAllImages

def multiplet (f : Int→Int) (a : Nat) := sum2 f (-(a:Int)) (a+1)

theorem extend_two (f : Int→Int) (a : Nat) :
    multiplet f (a+2)=f (-((a:Int)+2)) + multiplet f a + f ((a:Int)+2) := by
  unfold multiplet
  change f (-((a+2:Nat):Int)) + sum2 f (-((a+2:Nat):Int)+2) ((a+1)+1)=_
  have s : -((a+2:Nat):Int)+2= -(a:Int) := by omega
  rw [s,sum2_last]
  have e : -(a:Int)+2*((a+1:Nat):Int)=(a:Int)+2 := by omega
  rw [e]; push_cast; grind

def first (x : Int) := x
def second (x : Int) := x*x
def fourth (x : Int) := x*x*x*x

theorem true_moments : ∀ a : Nat,
    multiplet first a=0 ∧
    3*multiplet second a=((a:Int)+1)*(a:Int)*((a:Int)+2) ∧
    15*multiplet fourth a=((a:Int)+1)*(a:Int)*((a:Int)+2)*
      (3*(a:Int)*(a:Int)+6*(a:Int)-4)
  | 0 => by decide
  | 1 => by decide
  | a+2 => by
    have h:=true_moments a
    rw [extend_two,extend_two,extend_two]
    simp only [first,second,fourth]
    push_cast; constructor
    · omega
    · constructor <;> grind

def words : List Nat → (Int→Int) → Int → Int
  | [], f, j => f j
  | a::as, f, j => multiplet (fun m=>words as f (j+m)) a

def dimensions : List Nat → Int
  | [] => 1
  | a::as => ((a:Int)+1)*dimensions as

def tripleVariance : List Nat → Int
  | [] => 0
  | a::as => (a:Int)*((a:Int)+2)+tripleVariance as

theorem polynomial_sum (f : Int→Int) (C p q r : Int)
    (h : ∀ m, C*f m=p+q*m+r*m*m) (s : Int) (n : Nat) :
    C*sum2 f s n=p*(n:Int)+q*sum2 first s n+r*sum2 second s n := by
  induction n generalizing s with
  | zero => simp [sum2]
  | succ n ih =>
    have hh:=h s; have ht:=ih (s+2)
    simp only [sum2,first,second]
    push_cast; grind

/-- Every actual magnetic word at every starting offset. Dividing by
the product of complete multiplet dimensions gives exactly
Σ a_i(a_i+2)/3, including mixed colours and arbitrary order. -/
theorem actual_list_variance (w : List Nat) (j : Int) :
    3*words w second j=dimensions w*(3*j*j+tripleVariance w) := by
  induction w generalizing j with
  | nil => simp [words,dimensions,tripleVariance,second]; grind
  | cons a as ih =>
    let D:=dimensions as
    let V:=tripleVariance as
    let f:=fun m=>words as second (j+m)
    have row : ∀m, 3*f m=D*(3*j*j+V)+(6*D*j)*m+(3*D)*m*m := by
      intro m; have h:=ih (j+m)
      dsimp [f,D,V]; grind
    have p:=polynomial_sum f 3 (D*(3*j*j+V)) (6*D*j) (3*D) row (-(a:Int)) (a+1)
    have m:=true_moments a
    change 3*sum2 f (-(a:Int)) (a+1)=((a:Int)+1)*D*(3*j*j+((a:Int)*((a:Int)+2)+V))
    unfold multiplet at m
    push_cast at p
    grind

end LQG.Phenomenology.RotatingMagneticVariance
#print axioms LQG.Phenomenology.RotatingMagneticVariance.true_moments
#print axioms LQG.Phenomenology.RotatingMagneticVariance.actual_list_variance
