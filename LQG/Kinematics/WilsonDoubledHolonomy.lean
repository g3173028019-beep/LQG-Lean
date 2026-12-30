import LQG.Kinematics.WilsonGraphFrame
/-! Squaring an actual unit holonomy is not the same as drawing another
Haar holonomy. The spin-n/2 Wilson polynomial of g² is an alternating
sum of the even-spin-label characters of g. Consequently any normalized
SU(2) class average killing the nontrivial irreducible characters gives
Frobenius--Schur indicator (-1)^n. This is all n, not a low-spin table.
The polynomial identity is over a commutative ring and uses no
diagonalization, eigenvalue branch, or trigonometric division. -/
namespace LQG.Kinematics.PetalOrientation.Doubled
universe u
variable {R:Type u} [Lean.Grind.CommRing R]
def char (z:R):Nat→R
  | 0=>1
  | 1=>z
  | n+2=>z*char z (n+1)-char z n
theorem four_step (z:R) (n:Nat):
    char z (n+4)=(z*z-2)*char z (n+2)-char z n:=by
  have h0:char z (n+2)=z*char z (n+1)-char z n:=rfl
  have h1:char z (n+3)=z*char z (n+2)-char z (n+1):=rfl
  have h2:char z (n+4)=z*char z (n+3)-char z (n+2):=rfl
  grind
theorem doubles (z:R) (n:Nat):char z (2*n+2)=
    char (z*z-2) (n+1)+char (z*z-2) n:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    match n with
    | 0=>change z*z-1=(z*z-2)+1;grind
    | 1=>dsimp [char];grind
    | k+2=>
      have l:=ih k (by omega)
      have h:=ih (k+1) (by omega)
      have e:=four_step z (2*k+2)
      have d:char (z*z-2) (k+2)=(z*z-2)*char (z*z-2) (k+1)-char (z*z-2) k:=rfl
      have u:char (z*z-2) (k+3)=(z*z-2)*char (z*z-2) (k+2)-char (z*z-2) (k+1):=rfl
      rw [show 2*(k+2)+2=2*k+2+4 by omega,show 2*(k+1)+2=2*k+2+2 by omega] at *
      grind
def alternating (z:R):Nat→R
  | 0=>1
  | k+1=>char z (2*k+2)-alternating z k
theorem alternating_character (z:R) (n:Nat):char (z*z-2) n=alternating z n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>have q:=doubles z n;change _=char z (2*n+2)-alternating z n;grind
theorem trace_square (g:Spin R):(g*g).val.tr=g.val.tr*g.val.tr-2:=by
  have n:=g.property
  change (g.val.prod g.val).tr=_
  dsimp [Q.prod,Q.norm,Q.tr,V.dot] at n ⊢;grind
theorem actual_character (g:Spin R) (n:Nat):
    char (g*g).val.tr n=alternating g.val.tr n:=by rw [trace_square,alternating_character]

/-- The only integration rules needed: normalization, character
orthogonality to the vacuum, and subtraction for this finite character
span. No invariant extension to arbitrary nonintegrable functions is used. -/
theorem indicator (mean:(Spin R→R)→R)
    (one:mean (fun _=>1)=1)
    (orth:∀k,mean (fun g=>char g.val.tr (2*k+2))=0)
    (diff:∀k,mean (fun g=>char g.val.tr (2*k+2)-alternating g.val.tr k)=
      mean (fun g=>char g.val.tr (2*k+2))-mean (fun g=>alternating g.val.tr k))
    (n:Nat):mean (fun g=>char (g*g).val.tr n)=(-1:R)^n:=by
  have eq:(fun g:Spin R=>char (g*g).val.tr n)=fun g=>alternating g.val.tr n:=funext fun g=>actual_character g n
  rw [eq]
  clear eq
  induction n with
  | zero=>change mean (fun _=>1)=_;grind
  | succ n ih=>
    change mean (fun g=>char g.val.tr (2*n+2)-alternating g.val.tr n)=_
    rw [diff,orth,ih,Lean.Grind.Semiring.pow_succ];grind
#print axioms actual_character
#print axioms indicator
end LQG.Kinematics.PetalOrientation.Doubled
