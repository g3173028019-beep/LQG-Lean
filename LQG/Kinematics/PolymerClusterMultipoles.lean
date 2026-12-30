import LQG.Kinematics.PolymerFixedGraphUV
import LQG.Kinematics.PolymerDyadicSeparation
/-! Multipole cancellation for a whole spatial cluster of gravitational
vertices approaching one another. Signed input charges really enter the
entire Gaussian double covariance form; for the first surviving order L,
only the L,L moments survive in the joint binomial expansion. -/
namespace LQG.Kinematics.Polymer.Spatial.Cluster
open Lean.Grind Matter.Detours.Rig Heat
variable {T R:Type} [CommRing R]
abbrev powr (x:R)(n:Nat):R:=Detector.power x n
def moment (l:List T)(q z:T→R)(n:Nat):R:=fold l (fun x=>q x*powr (z x) n)
theorem power_neg (x:R)(n:Nat):powr (-x) n=powr (-1) n*powr x n:=by
 induction n with
 | zero=>dsimp [powr,Detector.power];grind
 | succ n ih=>change powr (-x) n * -x=(powr (-1) n * -1)*(powr x n*x);rw [ih];grind
theorem neg_moment (l:List T)(q z:T→R)(n:Nat):
 moment l q (fun x=> -z x) n=powr (-1) n*moment l q z n:=by
 unfold moment;rw [←fold_mul];apply congr_fold;intro x _;rw [power_neg];grind
def double (l:List T)(f:T→T→R):R:=fold l (fun x=>fold l (f x))
theorem double_congr (l:List T)(f g:T→T→R)(h:∀x y,f x y=g x y):double l f=double l g:=by
 apply congr_fold;intro x _;apply congr_fold;intro y _;exact h x y
theorem double_plus (l:List T)(f g:T→T→R):double l (fun x y=>f x y+g x y)=double l f+double l g:=by
 simp only [double,fold_add]
theorem separate (l:List T)(f g:T→R):double l (fun x y=>f x*g y)=fold l f*fold l g:=by
 unfold double;simp only [fold_mul]
 rw [congr_fold l _ (fun a=>fold l g*f a) (fun _ _=>by grind),fold_mul];grind
def mixed (l:List T)(q z:T→R)(i j n:Nat):R:=double l (fun a b=>
 (q a*powr (z a) i)*(q b*powr (-z b) j)*powr (z a-z b) n)
theorem zero_tail (l:List T)(q z:T→R)(i j:Nat):mixed l q z i j 0=
 moment l q z i*(powr (-1) j*moment l q z j):=by
 unfold mixed;rw [double_congr _ _ (fun a b=>(q a*powr (z a) i)*(q b*powr (-z b) j))
   (fun x y=>by dsimp [powr,Detector.power];grind),separate,←neg_moment];rfl
theorem step (l:List T)(q z:T→R)(i j n:Nat):
 mixed l q z i j (n+1)=mixed l q z (i+1) j n + mixed l q z i (j+1) n:=by
 unfold mixed;rw [←double_plus];apply double_congr;intro a b
 change _*(powr (z a-z b) n*(z a-z b))=
  (q a*(powr (z a) i*z a))*(q b*powr (-z b) j)*powr (z a-z b) n+
  (q a*powr (z a) i)*(q b*(powr (-z b) j* -z b))*powr (z a-z b) n
 grind
/-- Number of left/right multiplication words ending at the requested
moment in both legs. Starting at (0,0), n=2L gives binom(2L,L). -/
def paths (L:Nat):Nat→Nat→Nat→R
 | i,j,0=>if i=L ∧ j=L then 1 else 0
 | i,j,n+1=>paths L (i+1) j n+paths L i (j+1) n
theorem too_short (L i j n:Nat)(cut:i+j+n<2*L):paths (R:=R) L i j n=0:=by
 induction n generalizing i j with
 | zero=>have h:¬(i=L∧j=L):=by omega
         simp [paths,h]
 | succ n ih=>simp only [paths];rw [ih (i+1) j (by omega),ih i (j+1) (by omega)];grind
theorem survivor (l:List T)(q z:T→R)(L:Nat)(lower:∀n,n<L→moment l q z n=0)
 (i j n:Nat)(cut:i+j+n≤2*L):mixed l q z i j n=
 paths L i j n*(moment l q z L*(powr (-1) L*moment l q z L)):=by
 induction n generalizing i j with
 | zero=>rw [zero_tail];unfold paths
         by_cases eq:i=L ∧ j=L
         · obtain ⟨rfl,rfl⟩:=eq;simp only [and_self,if_true];grind
         · rw [if_neg eq];by_cases u:i<L
           · rw [lower _ u];grind
           · have v:j<L:=by omega
             rw [lower _ v];grind
 | succ n ih=>rw [step,ih (i+1) j (by omega),ih i (j+1) (by omega)];dsimp [paths];grind
theorem disappears (l:List T)(q z:T→R)(L n:Nat)(hl:∀j,j<L→moment l q z j=0)(short:n<2*L):
 mixed l q z 0 0 n=0:=by
 rw [survivor l q z L hl 0 0 n (by omega),too_short L 0 0 n (by omega)];grind
#print axioms survivor
#print axioms disappears
end LQG.Kinematics.Polymer.Spatial.Cluster
