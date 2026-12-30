import LQG.Kinematics.ALCollarAreaCasimir
/-! A shrinking analytic sphere centred on marked magnetic matter
is eventually transverse to every incident analytic germ.
The exact first two eigenvalues of the resulting Casimir sum
require strict discrete concavity, not an asymptotic estimate.
Doubled spins are natural numbers; f n = sqrt(n(n+2)). -/
namespace LQG.Kinematics.MarkedSphere
open Lean.Grind
open LQG.Kinematics.CollarArea
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def count:Nat→R | 0=>0 | n+1=>count n+1
theorem count_nonneg (n:Nat):0≤(count n:R):=by
 induction n with | zero=>dsimp [count];grind | succ n ih=>dsimp [count];grind
omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem count_plus (n m:Nat):(count (n+m):R)=count n+count m:=by
 induction m with | zero=>dsimp [count];grind | succ m ih=>dsimp [count];rw [ih];grind
structure SpinSpectrum (R:Type)[Field R][LE R] where
 f:Nat→R
 good:∀n,0≤f n
 square:∀n,f n*f n=count n*(count n+2)
def SpinSpectrum.mag (S:SpinSpectrum R)(n:Nat):Magnitude (count n:R):=⟨S.f n,S.good n,S.square n⟩
private theorem square_lt {x y:R}(hx:0≤x)(hy:0≤y)(cmp:x*x<y*y):x<y:=by
 apply Classical.byContradiction;intro e
 have p:=OrderedRing.mul_nonneg (show 0≤x-y by grind) (show 0≤x+y by grind)
 grind
theorem inc (S:SpinSpectrum R)(n:Nat):S.f n < S.f (n+1):=by
 apply square_lt (S.good n) (S.good (n+1))
 rw [S.square,S.square];simp only [count];have h:=count_nonneg (R:=R) n;grind
theorem monotone (S:SpinSpectrum R){n m:Nat}(h:n≤m):S.f n≤S.f m:=by
 induction h with | refl=>grind | @step m hm ih=>have z:=inc S m;grind
/-- z=n+2 gives f(n)²=z(z−2), f(n+1)²=z²−1,
 f(n+2)²=z(z+2). The crucial radicand difference is exactly 4. -/
theorem concave (S:SpinSpectrum R)(n:Nat):
 S.f (n+2)-S.f (n+1)<S.f (n+1)-S.f n:=by
 let z:R:=count n+2
 let a:=S.f n;let b:=S.f (n+1);let c:=S.f (n+2)
 have nn:=count_nonneg (R:=R) n;have zp:2≤z:=by dsimp [z];grind
 have aa:a*a=z*(z-2):=by dsimp [a,z];rw [S.square];grind
 have bb:b*b=z*z-1:=by dsimp [b,z];rw [S.square];simp only [count];grind
 have cc:c*c=z*(z+2):=by dsimp [c,z];rw [S.square];simp only [count];grind
 have p:=OrderedRing.mul_nonneg (show 0≤z-2 by grind) (show 0≤z+2 by grind)
 have ac:=OrderedRing.mul_nonneg (S.good n) (S.good (n+2))
 have x:=congrArg (fun t:R=>t*(c*c)) aa
 have y:=congrArg (fun t:R=>z*(z-2)*t) cc
 have norm:(z*z-2)*(z*z-2)-(a*c)*(a*c)=4:=by grind
 have k:=square_lt (show 0≤a*c from ac) (show 0≤z*z-2 by grind)
   (show (a*c)*(a*c)<(z*z-2)*(z*z-2) by grind)
 have g:=square_lt (show 0≤a+c by have a':0≤a:=S.good n;have c':0≤c:=S.good (n+2);grind)
     (show 0≤2*b by have b':0≤b:=S.good (n+1);grind) (show (a+c)*(a+c)<(2*b)*(2*b) by grind)
 change c-b<b-a;grind
theorem increments (S:SpinSpectrum R){i j:Nat}(h:i≤j):
 S.f (j+1)-S.f j≤S.f (i+1)-S.f i:=by
 induction h with | refl=>grind | @step m hm ih=>have z:=concave S m;grind
theorem concentrate (S:SpinSpectrum R)(a b:Nat):
 S.f 1+S.f (a+b+1)≤S.f (a+1)+S.f (b+1):=by
 induction a with
 | zero=>simp
 | succ a ih=>
  have z:=increments S (show a+1≤a+b+1 by omega)
  rw [Nat.succ_add]
  grind
theorem subadd (S:SpinSpectrum R)(a b:Nat):
 S.f (a+b)≤S.f a+S.f b:=by
 let F:Magnitude ((count a:R)+count b):=⟨S.f (a+b),S.good (a+b),by rw [S.square,count_plus (R:=R)]⟩
 exact magnitude_subadditive (S.mag a) (S.mag b) F (count_nonneg a) (count_nonneg b)
def reading (S:SpinSpectrum R):List Nat→R | []=>0 | n::xs=>S.f n+reading S xs
def doubled:List Nat→Nat | []=>0 | n::xs=>n+doubled xs
theorem floor (S:SpinSpectrum R)(xs:List Nat):S.f (doubled xs)≤reading S xs:=by
 induction xs with
 | nil=>
  have eq:=S.square 0;dsimp [count] at eq
  have h:=S.good 0
  by_cases e:S.f 0=0
  · dsimp [doubled,reading];grind
  · have p:=OrderedRing.mul_pos (show 0<S.f 0 by grind) (show 0<S.f 0 by grind);grind
 | cons x xs ih=>have z:=subadd S x (doubled xs);dsimp [doubled,reading];grind
theorem second (S:SpinSpectrum R)(s a b:Nat)(xs:List Nat)(sa:s≤a+1+(b+1+doubled xs)):
 S.f 1+S.f (s-1)≤reading S ((a+1)::(b+1)::xs):=by
 have h:=floor S ((b+1)::xs)
 have z:=concentrate S a (b+doubled xs)
 have mon:=monotone S (show s-1≤a+(b+doubled xs)+1 by omega)
 have eq:b+1+doubled xs=b+doubled xs+1:=by omega
 dsimp only [doubled,reading] at *
 rw [eq] at h
 grind
theorem actual_spinor_gap (S:SpinSpectrum R)(a b:Nat)(xs:List Nat)
 (gauss:(a+1+(b+1+doubled xs))%2=1):
 S.f 1+S.f 2≤reading S ((a+1)::(b+1)::xs):=by
 exact second S 3 a b xs (by omega)
theorem uniform_isolation (S:SpinSpectrum R)(n:Nat)(large:2≤n):
 S.f 1+S.f 1-S.f 2≤S.f 1+S.f (n-1)-S.f n:=by
 have h:=increments S (show 1≤n-1 by omega)
 have e:n-1+1=n:=by omega
 rw [e] at h;grind
#print axioms concave
#print axioms second
#print axioms actual_spinor_gap
#print axioms uniform_isolation
end LQG.Kinematics.MarkedSphere
