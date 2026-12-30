import LQG.Geometry.PairedPhysicalTransfer
import LQG.Geometry.PairedVolumeColumns
/-! Which angle observations can *not* distinguish the two signed-volume
orientations? Every real polynomial measurement branch in two actual
Schwinger operators is blind to complex conjugation, even after ordered,
noncommuting projections. This differs from measuring an explicitly
imaginary Hermitian commutator quadrature. -/
namespace LQG.Geometry.HandednessBlindProtocols
open Lean.Grind LQG.Geometry.PairedPhysicalTransfer LQG.Geometry.PairedVolumeColumns
open LQG.Geometry.LegendreSchwingerChart LQG.Geometry.FourFaceFiniteTransform
set_option maxHeartbeats 1450000
variable {R:Type} [CommRing R]
attribute [local instance] Semiring.natCast
abbrev Wave (R:Type):=Nat→R
def negative (f:Wave R):Wave R:=fun k=> -f k
def X (m p:Nat) (f:Wave R) (k:Nat):R :=
 (((m+p:Nat):R)-k)*(((m+p:Nat):R)+k+1)*f k+((k:R)+1)^2*f (k+1)
def T (m p:Nat) (f:Wave R) : Wave R
 | 0=>0 | k+1=>((k:R)+1)*(2*(m:R)+p-k)*f (k+1)+((m:R)-k)*((m:R)+p-k)*f k
def K (m p:Nat) (f:Wave R) (k:Nat) := X m p (T m p f) k-T m p (X m p f) k
theorem actual_pair (m p:Nat) (f:Wave Rat) (k:Nat) :
 X m p f k=xApply (m+p) f k ∧ T m p f k=Y m p f k := by
 constructor
 · rfl
 · cases k <;> rfl
theorem actual_orientation (m p:Nat) (f:Wave Rat) (k:Nat) : K m p f k=skew m p f k := by
 have e (g:Wave Rat):X m p g=xApply (m+p) g:=funext (fun i=>(actual_pair m p g i).1)
 have t (g:Wave Rat):T m p g=Y m p g:=funext (fun i=>(actual_pair m p g i).2)
 unfold K skew;rw [e,t,t,e]
inductive RealWord (R:Type) where
 | one | angle01 | angle02
 | sc (a:R) (w:RealWord R) | add (w t:RealWord R) | seq (later first:RealWord R)
def applyW (m p:Nat) : RealWord R→Wave R→Wave R
 | .one,f=>f | .angle01,f=>X m p f | .angle02,f=>T m p f
 | .sc a w,f=>fun k=>a*applyW m p w f k
 | .add w t,f=>fun k=>applyW m p w f k+applyW m p t f k
 | .seq w t,f=>applyW m p w (applyW m p t f)
theorem real_action (m p:Nat) (w:RealWord R) (f:Wave R) :
 applyW m p w (negative f)=negative (applyW m p w f) := by
 induction w generalizing f with
 | one=>rfl
 | angle01=>funext k;simp only [applyW,negative,X];grind
 | angle02=>funext k;cases k <;> simp only [applyW,negative,T] <;> grind
 | sc a w ih=>funext k;simp only [applyW,ih,negative];grind
 | add w t ih it=>funext k;simp only [applyW,ih,it,negative];grind
 | seq w t iw it=>simp only [applyW,it,iw]

def sumR : Nat→(Nat→R)→R | 0,_=>0 | n+1,g=>sumR n g+g n
theorem sum_eq (n:Nat) (f g:Nat→R) (h:∀k,k<n→f k=g k):sumR n f=sumR n g := by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [sumR,sumR,ih (fun k hk=>h k (by omega)),h n (by omega)]
def square (m:Nat) (G:Nat→Nat→R) (f:Wave R) :=
 sumR (m+1) (fun j=>sumR (m+1) (fun k=>G j k*f k*f j))
def branch (m p:Nat) (G:Nat→Nat→R) (w:RealWord R) (r i:Wave R) :=
 square m G (applyW m p w r)+square m G (applyW m p w i)
theorem same_square (m:Nat) (G:Nat→Nat→R) (f:Wave R):square m G (negative f)=square m G f := by
 unfold square;apply sum_eq;intro j _;apply sum_eq;intro k _;unfold negative;grind
theorem all_branches (m p:Nat) (G:Nat→Nat→R) (w:RealWord R) (r i:Wave R) :
 branch m p G w r (negative i)=branch m p G w r i := by
 unfold branch;rw [real_action,same_square]

theorem skew_negative (m p:Nat) (f:Wave R) (k:Nat) : K m p (negative f) k= -K m p f k := by
 have a:=congrFun (real_action m p (.seq .angle01 .angle02) f) k
 have b:=congrFun (real_action m p (.seq .angle02 .angle01) f) k
 simp only [applyW,negative] at a b;unfold K;grind

/-- 4Q=−iK in the original *real* spinor polynomial coordinates. -/
def orientation (m p:Nat) (x:R) (r i:Wave R) :=
 ∀k,k≤m→K m p i k=x*r k ∧ -(K m p r k)=x*i k
theorem reflected_state (m p:Nat) (x:R) (r i:Wave R) (state:orientation m p x r i) :
 orientation m p (-x) r (negative i) ∧
 ∀(G:Nat→Nat→R) (w:RealWord R),branch m p G w r (negative i)=branch m p G w r i := by
 constructor
 · intro k hk;have s:=state k hk;rw [skew_negative];unfold negative;grind
 · exact fun G w=>all_branches m p G w r i
#print axioms all_branches
#print axioms reflected_state
end LQG.Geometry.HandednessBlindProtocols
