import LQG.Canonical.ChangingSpinConeGraft
import LQG.Canonical.ChangingSpinWallKrein
import LQG.Canonical.ChangingSpinWallWindow
/-! Parent dressing involves *complex squared* Green values, not their
absolute squares. The child restriction of the full parent source has
exactly one root input. This identifies the actual diagonal from a
cut-cone Green function and the already dressed parent diagonal. -/
namespace LQG.Canonical.ConeGraft
open Lean.Grind Std WallTransfer
variable {K:Type}[CommRing K]

theorem restricted (d:Nat→K)(a:Nat→Bool→K)(s:Nat)(p:W)(b:Bool)(z:K)(v:W→K)(t:W):
    pencil d a (label s (b::p)) z (fun q=>v (q++(b::p))) t=
      pencil d a s z v (t++(b::p))+spike (a (label s p) b*v p) t:=by
  cases t with
  | nil=>simp only [pencil,H,HistoryPower.row,HistoryPower.incoming,label,List.nil_append,spike];grind
  | cons j t=>simp only [pencil,H,HistoryPower.row,HistoryPower.incoming,List.cons_append,spike,
      inherited,label];grind

theorem parent_trace (d:Nat→K)(a:Nat→Bool→K)(s:Nat)(p:W)(b:Bool)(z:K)(v u:W→K)
    (E:(W→K)→Prop)
    (has:E (fun q=>v (q++(b::p))))(mult:E (fun q=>a (label s p) b*v p*u q))
    (unq:∀f h,E f→E h→(∀q,pencil d a (label s (b::p)) z f q=
      pencil d a (label s (b::p)) z h q)→f=h)
    (cut:∀q,pencil d a (label s (b::p)) z u q=spike 1 q)
    (parent:∀q,pencil d a s z v q=ket p q):
    v (b::p)=a (label s p) b*v p*u []:=by
  let k:=a (label s p) b*v p
  have linear(q:W):pencil d a (label s (b::p)) z (fun w=>k*u w) q=
      k*pencil d a (label s (b::p)) z u q:=by
    cases q <;>simp only [pencil,H,HistoryPower.row,HistoryPower.incoming] <;>grind
  have t:(fun q=>v (q++(b::p)))=fun q=>k*u q:=by
    apply unq _ _ has mult
    intro q;rw [restricted,linear,cut,parent]
    have ne:p≠q++(b::p):=fun e=>parent_out p b ⟨q,e.symm⟩
    have zero:ket (K:=K) p (q++(b::p))=0:=ite_eq_right ne
    rw [zero];cases q <;>simp only [spike] <;>grind
  exact congrFun t []

/-- This is the doubled 'round trip' across the physical edge. The
spin-wall transfer handles the first term, but does not dispense with the
second term; the latter need not be small. -/
theorem dressed_diagonal (p:W)(b:Bool)(a:K)(u v:W→K)(tail:v (b::p)=a*v p*u []):
    pad (b::p) u (b::p)+a*u []*v (b::p)=u []+a^2*(u [])^2*v p:=by
  rw [show pad (b::p) u (b::p)=u [] from inside (b::p) u [],tail];grind

/-- A cutoff-independent bound on the *true vertex* given a uniform
bound on the parent diagonal, requiring no independent assertion of
absolute continuity of the child's spectral measure. -/
theorem true_norm_bound {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R](B:ConeHP.Magnitude K R)(a m v k:K)
    (L P:R)(hm:B.norm m≤L)(hv:B.norm v≤P)(rel:k=m+(a*a)*(m*m)*v):
    B.norm k≤L+(B.norm a*B.norm a)*(L*L)*P:=by
  have h0:=B.triangle m ((a*a)*(m*m)*v)
  simp only [B.product] at h0
  have l0:=Std.le_trans (B.nn _) hm
  have q₁:=OrderedRing.mul_le_mul_of_nonneg_right hm (B.nn m)
  have q₂:=OrderedRing.mul_le_mul_of_nonneg_left hm l0
  have q:=OrderedRing.mul_le_mul_of_nonneg_left (Std.le_trans q₁ q₂)
    (OrderedRing.mul_nonneg (B.nn a) (B.nn a))
  have rat:=OrderedRing.mul_nonneg l0 l0
  have pos:=OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (B.nn a) (B.nn a)) rat
  have big:=OrderedRing.mul_le_mul_of_nonneg_right q (B.nn v)
  have bigger:=OrderedRing.mul_le_mul_of_nonneg_left hv pos
  rw [rel];grind

#print axioms restricted
#print axioms parent_trace
#print axioms dressed_diagonal
#print axioms true_norm_bound
end LQG.Canonical.ConeGraft
