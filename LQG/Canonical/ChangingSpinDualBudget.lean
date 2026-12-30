import LQG.Canonical.ChangingSpinExactPivots
/-! Dual certificate on a finite set of spin TYPES. Its incidence
entries are the actual two edge amplitudes squared. A backwards charge
can be bounded without constructing huge depth-by-type tables: a fixed
strict deficit in a nonnegative weighted sum of pivots repeats at every
depth and forces an impossible negative value. -/
namespace LQG.Canonical.ConeCriterion.Dual
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {R:Type}[Field R]
def sum (f:Nat→R):Nat→R | 0=>0 | n+1=>sum f n+f n
theorem sum_add(f h:Nat→R)(n:Nat):sum (fun i=>f i+h i) n=sum f n+sum h n:=by
  induction n with | zero=>simp only [sum];grind | succ n ih=>simp only [sum,ih];grind
theorem sum_sub(f h:Nat→R)(n:Nat):sum (fun i=>f i-h i) n=sum f n-sum h n:=by
  induction n with | zero=>simp only [sum];grind | succ n ih=>simp only [sum,ih];grind
theorem sum_mul(k:R)(f:Nat→R)(n:Nat):sum (fun i=>k*f i) n=k*sum f n:=by
  induction n with | zero=>simp only [sum];grind | succ n ih=>simp only [sum,ih];grind
theorem sum_congr (f h:Nat→R)(n:Nat)(eq:∀i,i<n→f i=h i):sum f n=sum h n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [sum,sum,ih (fun i hi=>eq i (by omega)),eq n (by omega)]
theorem sum_zero (n:Nat):sum (fun _=>(0:R)) n=0:=by induction n <;>simp_all [sum,AddCommMonoid.add_zero]
theorem swap (f:Nat→Nat→R)(n m:Nat):
    sum (fun i=>sum (fun j=>f i j) m) n=sum (fun j=>sum (fun i=>f i j) n) m:=by
  induction n with
  | zero=>simp only [sum,sum_zero]
  | succ n ih=>simp only [sum,sum_add,ih]
theorem sum_sel(k n:Nat)(f:Nat→R):
    sum (fun i=>if i=k then f i else 0) n=if k<n then f k else 0:=by
  induction n with
  | zero=>simp [sum]
  | succ n ih=>rw [sum,ih];by_cases a:n=k
               · subst k;simp;grind
               · by_cases l:k<n <;>simp [a,l,show (k<n+1)↔k<n by omega] <;>grind
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem sum_le(f h:Nat→R)(n:Nat)(le:∀i,i<n→f i≤h i):sum f n≤sum h n:=by
  induction n with
  | zero=>exact Std.le_refl _
  | succ n ih=>exact OrderedAdd.add_le_add (ih (fun i hi=>le i (by omega))) (le n (by omega))
theorem sum_nn(f:Nat→R)(n:Nat)(h:∀i,i<n→0≤f i):0≤sum f n:=by
  have a:=sum_le (fun _=>(0:R)) f n h;rwa [sum_zero] at a
def K {J:RatLift R}(Q:Roots J)(i j:Nat):R:=
  (if j=nextT i true then (signed Q i true)^2 else 0)+(if j=nextT i false then (signed Q i false)^2 else 0)
def flow {J:RatLift R}(Q:Roots J)(w:Nat→R)(len j:Nat):R:=sum (fun i=>w i*K Q i j) len
theorem row_cut {J:RatLift R}(Q:Roots J)(v:Nat→R)(vp:∀i,0≤v i)(n i:Nat):
    sum (fun j=>K Q i j*v j) n≤(signed Q i true)^2*v (nextT i true)+(signed Q i false)^2*v (nextT i false):=by
  let A:=fun b j=> if j=nextT i b then (signed Q i b)^2*v j else 0
  have eq(j:Nat):K Q i j*v j=A true j+A false j:=by
    dsimp only [K,A];split <;>split <;>grind
  rw [sum_congr _ _ n (fun j _=>eq j),sum_add]
  have e(b:Bool):sum (A b) n≤(signed Q i b)^2*v (nextT i b):=by
    dsimp only [A];rw [sum_sel];split
    · exact Std.le_refl _
    · exact OrderedRing.mul_nonneg OrderedRing.sq_nonneg (vp _)
  exact OrderedAdd.add_le_add (e true) (e false)
theorem flow_balance {J:RatLift R}(Q:Roots J)(w v:Nat→R)(n:Nat):
    sum (fun j=>flow Q w n j*v j) n=sum (fun i=>w i*sum (fun j=>K Q i j*v j) n) n:=by
  let F:=fun j i=>v j*(w i*K Q i j)
  have l(j:Nat):flow Q w n j*v j=sum (F j) n:=by rw [show sum (F j) n=v j*flow Q w n j from sum_mul _ _ _];grind
  have r(i:Nat):sum (fun j=>F j i) n=w i*sum (fun j=>K Q i j*v j) n:=by
    rw [←sum_mul];apply sum_congr;intro j _;dsimp only [F];grind
  rw [sum_congr _ _ n (fun j _=>l j),swap]
  exact sum_congr _ _ n (fun i _=>r i)

/-- AM–GM lower charge, in squared-certificate form over any ordered field. -/
theorem dual_square (w z b x:R)(wp:0≤w)(zp:0≤z)(bp:0≤b)(xp:0<x)(cert:b^2≤w*z):
    2*b≤w*x+z*x⁻¹:=by
  have inv:=Field.mul_inv_cancel (Preorder.ne_of_gt xp)
  by_cases nz:w=0
  · rw [nz,Semiring.zero_mul] at cert
    have bz:b=0:=by apply Classical.byContradiction;intro ne;have pos:=OrderedRing.sq_pos ne;grind
    have p:=OrderedRing.mul_nonneg zp (Std.le_of_lt (inv_pos _ xp));rw [bz,nz];grind
  · have w0:0<w:=by grind
    have sq:0≤(w*x-b)^2:=OrderedRing.sq_nonneg
    have er:=congrArg (fun q:R=>w*z*q) inv
    apply Classical.byContradiction;intro no
    have bad:=OrderedRing.mul_lt_mul_of_pos_left (show w*x+z*x⁻¹<2*b by grind) (OrderedRing.mul_pos w0 xp)
    grind
#print axioms flow_balance
#print axioms dual_square
end LQG.Canonical.ConeCriterion.Dual
