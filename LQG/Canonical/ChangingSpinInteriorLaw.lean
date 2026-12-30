import LQG.Canonical.ChangingSpinInteriorEstimate
/-! Remove numerical/cutoff choices from the full all-raising word
law. For every tolerance all sufficiently high physical raising words,
with all further cutoffs exceeding a fixed margin, see the normalized
three-neighbor tree Stieltjes value, strictly distinct from the
forward cavity. No full-spectrum convergence in operator norm and no
claim for arbitrary history sequences with bounded spin. -/
namespace LQG.Canonical.BulkSpin
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {K R:Type}[CommRing K][Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
def coeffA(G h:R):R:=4*(1+8*h^2)*h^2*(G+3*h)+14*h^3
def coeffB(h:R):R:=4*(1+8*h^2)*h+3*h
theorem interior_rate {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (value L p)^2=size p)
    (g G v:R)(hg:-G≤g ∧ g≤G)(vp:0<v)(small:4*v≤1)(i d k:Nat)(high:2*k+1≤i)
    (wide:(k+1)*(2*k+1)≤i+2):
    let h:=(v⁻¹-v)⁻¹
    ((k:R)+1)*N.norm (actualRay L Q g g (v⁻¹-v) i (d+k)-interior L v)≤coeffA G h+coeffB h:=by
  let T:=rayT i;let h:=(v⁻¹-v)⁻¹;let q:=4*h^2;let e:=variation (R:=R) (2*k) T
  have td:T=i+1:=by cases i <;>simp [rayT,T] <;>omega
  have b:=interior_estimate L N Q embed coords g G v hg vp small i d k high
  have lin:N.norm (actualRay L Q g g (v⁻¹-v) i (d+k)-interior L v)≤coeffA G h*e+coeffB h*q^k:=by
    change _≤2*((1+8*h^2)*(2*h^2*(G*e+3*e*h)+2*h*q^k)+7*e*h^3)+3*h*q^k at b
    unfold coeffA coeffB;grind
  obtain ⟨yp,fr,_,_⟩:=branch_value L N embed v vp small
  have hn:0≤h:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr yp)
  have s:0≤h^2:=OrderedRing.sq_nonneg
  have e1:=geometric q (by dsimp only [q];grind) (by dsimp only [q,h];grind) k
  have t0:0≤(T:R):=OrderedRing.natCast_nonneg;have tp:0<(T:R)+1:=by grind
  have safe:=J_mono J _ _ (Rat.natCast_le_natCast.mpr (show (k+1)*(2*k+1)≤T+1 by omega))
  rw [J_nat,J_nat,Semiring.natCast_mul,Semiring.natCast_succ,Semiring.natCast_succ,Semiring.natCast_succ] at safe
  have d:=OrderedRing.mul_le_mul_of_nonneg_right safe (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr tp))
  have unit:=Field.mul_inv_cancel (Preorder.ne_of_gt tp)
  have e2:((k:R)+1)*e≤1:=by dsimp only [e,variation];grind
  have z:0≤G+3*h:=by grind
  have c1:0≤coeffA G h:=by
    have a:=OrderedRing.mul_nonneg (show 0≤1+8*h^2 by grind) s
    have b:=OrderedRing.mul_nonneg a z;have c:=OrderedRing.mul_nonneg s hn
    dsimp only [coeffA];grind
  have c2:0≤coeffB h:=by have a:=OrderedRing.mul_nonneg (show 0≤1+8*h^2 by grind) hn;dsimp only [coeffB];grind
  have r:=OrderedRing.mul_le_mul_of_nonneg_left e2 c1
  have t:=OrderedRing.mul_le_mul_of_nonneg_left e1 c2
  have kn:0≤(k:R):=OrderedRing.natCast_nonneg
  have res:=OrderedRing.mul_le_mul_of_nonneg_left lin (show 0≤(k:R)+1 by grind)
  change _≤coeffA G h+coeffB h;grind

theorem full_word_law {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (value L p)^2=size p)
    (arch:archimedean R)(g G v:R)(hg:-G≤g ∧ g≤G)(vp:0<v)(small:4*v≤1)(ε:R)(pos:0<ε):
    ∃k i₀:Nat,∀i:Nat,i₀≤i→∀d:Nat,
      N.norm (actualRay L Q g g (v⁻¹-v) i (d+k)-interior L v)<ε:=by
  let h:=(v⁻¹-v)⁻¹;let C:=coeffA G h+coeffB h
  obtain ⟨k,sk⟩:=arch (C*ε⁻¹)
  let i₀:=2*k+1+(k+1)*(2*k+1)
  refine ⟨k,i₀,?_⟩
  intro i hi d
  have s:=interior_rate L N Q embed coords g G v hg vp small i d k
    (by dsimp only [i₀] at hi;omega) (by dsimp only [i₀] at hi;omega)
  change ((k:R)+1)*_≤C at s
  have gt:=OrderedRing.mul_lt_mul_of_pos_right sk pos
  have u:=Field.inv_mul_cancel (Preorder.ne_of_gt pos);have cv:=congrArg (fun a:R=>C*a) u
  apply Classical.byContradiction;intro no
  have tn:0≤(k:R):=OrderedRing.natCast_nonneg
  have cmp:ε≤N.norm (actualRay L Q g g (v⁻¹-v) i (d+k)-interior L v):=by grind
  have bad:=OrderedRing.mul_le_mul_of_nonneg_left cmp (show 0≤(k:R)+1 by grind);grind

theorem not_forward (L:Lift R K)(N:Magnitude K R)(embed:∀r:R,0≤r→N.norm (L.f r)=r)(v:R)(vp:0<v):
    N.norm (interior L v)<N.norm (branch L v):=by
  let a:=2+v^2;let b:=2*v*a⁻¹
  have sp:=OrderedRing.sq_pos (Preorder.ne_of_gt vp)
  have ap:0<a:=by dsimp only [a];grind
  have bp:0<b:=OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr ap)
  have can:=Field.mul_inv_cancel (Preorder.ne_of_gt ap)
  have bd:b*a=2*v:=by have e:=congrArg (fun p:R=>2*v*p) can;dsimp only [b];grind
  have strict:b<v:=by
    apply Classical.byContradiction;intro no
    have m:=OrderedRing.mul_le_mul_of_nonneg_right (show v≤b by grind) (Preorder.le_of_lt ap)
    have n:=OrderedRing.mul_pos vp sp;dsimp only [a] at m bd;grind
  change N.norm (branch L b)<N.norm (branch L v)
  simp only [branch,N.neg,N.product,norm_i L N embed,Semiring.one_mul,embed _ (Preorder.le_of_lt vp),embed _ (Preorder.le_of_lt bp)]
  exact strict
#print axioms interior_rate
#print axioms full_word_law
#print axioms not_forward
end LQG.Canonical.BulkSpin
