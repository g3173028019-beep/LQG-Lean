import LQG.Geometry.UnequalBidiagonalGrasps
import LQG.Geometry.FourFaceVolumeTrace
/-! A physical cut-spin eigenpolynomial for arbitrary asymmetries. Its
constant coefficient is 1 and its terminating degree is exactly b.
These constructive magnetic coefficient recurrences have no 6j input. -/
namespace LQG.Geometry.UnequalJacobiWaves
open Lean.Grind Std
open LQG.Geometry.FourFaceVolumeTrace (divide)
open LQG.Geometry.LegendreSchwingerChart (cancel)
def den (c:Nat) (r:Nat):Rat:=((r:Rat)+1)*((r:Rat)+(c:Rat)+1)
def P (c:Nat) (g k:Rat):Nat→Rat
 | 0=>1 | r+1=> -(k-(r:Rat))*(k+g+(r:Rat)+1)*P c g k r/den c r
theorem pos (c r:Nat):0<den c r:=by
 have a:=OrderedRing.natCast_nonneg (R:=Rat) (a:=r);have b:=OrderedRing.natCast_nonneg (R:=Rat) (a:=c)
 exact OrderedRing.mul_pos (by grind) (by grind)
theorem step (c:Nat) (g k:Rat) (r:Nat):
 den c r*P c g k (r+1)= -(k-(r:Rat))*(k+g+(r:Rat)+1)*P c g k r :=divide _ _ (by have h:=pos c r;grind)

theorem contiguous (c:Nat) (g k:Rat) (r:Nat):
 (k+1-(r:Rat))*(k+g+1)*P c g (k+1) r=(k+1)*(k+g+1+(r:Rat))*P c g k r:=by
 induction r with
 | zero=>simp [P];grind
 | succ r ih=>
   apply cancel _ _ (den c r) (by have q:=pos c r;grind)
   simp only [Semiring.natCast_succ]
   calc _=(k-(r:Rat))*(k+g+1)*(den c r*P c g (k+1) (r+1)):=by grind
        _= -((k-(r:Rat))*(k+g+2+(r:Rat)))*((k+1-(r:Rat))*(k+g+1)*P c g (k+1) r):=by rw [step];grind
        _=(k+1)*(k+g+1+((r:Rat)+1))*(den c r*P c g k (r+1)):=by rw [ih,step];grind
        _=_:=by grind

theorem up (c:Nat) (g k:Rat) (r:Nat):
 (k+g+1)*(den c r*P c g (k+1) (r+1))=
 -(k+1)*(k+g+(r:Rat)+2)*(k+g+(r:Rat)+1)*P c g k r:=by
 rw [step]
 calc _= -(k+g+(r:Rat)+2)*((k+1-(r:Rat))*(k+g+1)*P c g (k+1) r):=by grind
      _=_:=by rw [contiguous];grind
theorem dn (c:Nat) (g k:Rat) (r:Nat):
 k*(den c r*P c g (k-1) (r+1))= -(k+g)*(k-(r:Rat))*(k-(r:Rat)-1)*P c g k r:=by
 have q:=contiguous c g (k-1) r
 rw [show k-1+1=k by grind] at q
 have q':k*(k+g+(r:Rat))*P c g (k-1) r=(k-(r:Rat))*(k+g)*P c g k r:=by grind
 rw [step]
 calc _= -(k-(r:Rat)-1)*(k*(k+g+(r:Rat))*P c g (k-1) r):=by grind
      _=_:=by rw [q'];grind

theorem support (c k:Nat) (g:Rat) (r:Nat) (above:k<r):P c g (k:Rat) r=0:=by
 induction r with
 | zero=>omega
 | succ r ih=>
   apply cancel _ _ (den c r) (by have h:=pos c r;grind);rw [step]
   by_cases eq:k=r
   · subst r;grind
   · rw [ih (by omega)];grind
theorem leading (c k r:Nat) (g:Rat) (gp:0≤g) (le:r≤k):P c g (k:Rat) r≠0:=by
 induction r with
 | zero=>change (1:Rat)≠0;decide
 | succ r ih=>
   have pk:0<(k:Rat)-(r:Rat):=by have h:=Rat.natCast_lt_natCast.mpr (show r<k by omega);grind
   have h:=OrderedRing.natCast_nonneg (R:=Rat) (a:=r)
   have w:=OrderedRing.mul_pos pk (show 0<(k:Rat)+g+(r:Rat)+1 by grind)
   have old:=ih (by omega);have nxt:=step c g (k:Rat) r
   intro z;rw [z] at nxt
   have nz:(k-(r:Rat))*(k+g+(r:Rat)+1)≠0:=by grind
   apply old;apply cancel _ _ _ nz;grind

def X (c:Nat) (g:Rat) (v:Nat→Rat) (r:Nat):Rat:=(2*(r:Rat)+g)*(2*(r:Rat)+g+2)*v r-4*den c r*v (r+1)
theorem actual_cut (c:Nat) (g k:Rat) (r:Nat):X c g (P c g k) r=(2*k+g)*(2*k+g+2)*P c g k r:=by
 change _-4*den c r*P c g k (r+1)=_
 rw [show 4*den c r*P c g k (r+1)=4*(den c r*P c g k (r+1)) by grind,step];grind
#print axioms actual_cut
#print axioms contiguous
#print axioms leading
end LQG.Geometry.UnequalJacobiWaves
