import LQG.Canonical.ChangingSpinBulkImaginary
/-! A joint, cutoff-uniform high-spin limit, not an iterated finite-ball
analogy: for every tolerance, ALL larger spins and ALL additional shell
depths give the same semicircular Stieltjes value on a continuum of
nonreal energies. For k² of order the starting j, an explicit O(1/k)
certificate needs only the first k local generations. We do not infer
a real-axis density of states for an unscaled fixed spin. -/
namespace LQG.Canonical.BulkSpin
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {K R:Type}[CommRing K][Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
private theorem pos_pow (q:R)(h:0≤q)(k:Nat):0≤q^k:=by
  induction k with | zero=>rw [Semiring.pow_zero];grind | succ k ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih h
theorem geometric (q:R)(qp:0≤q)(cap:2*q≤1)(k:Nat):((k:R)+1)*q^k≤1:=by
  induction k with
  | zero=>rw [Semiring.natCast_zero,Semiring.pow_zero];grind
  | succ k ih=>
    have n:0≤(k:R):=OrderedRing.natCast_nonneg
    have b:=OrderedRing.mul_le_mul_of_nonneg_left (show q≤1 by grind) n
    have s:((k:R)+2)*q≤(k:R)+1:=by grind
    have m:=OrderedRing.mul_le_mul_of_nonneg_right s (pos_pow q qp k)
    rw [Semiring.natCast_succ,Semiring.pow_succ];grind

theorem uniform_rate {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (value L p)^2=size p)
    (g G v:R)(hg:-G≤g ∧ g≤G)(vp:0<v)(small:4*v≤1)(k T d:Nat)
    (high:k+1≤T)(wide:(k+1)*(k+1)≤T+1):
    let h:=(v⁻¹-v)⁻¹
    ((k:R)+1)*N.norm (greenScaled L Q T g g (v⁻¹-v) (d+k) T-branch L v)≤2*h^2*(G+3*h)+2*h:=by
  let h:=(v⁻¹-v)⁻¹;let q:=4*h^2;let e:=variation (R:=R) k T;let C:=2*h^2*(G+3*h)
  have z:=vertical_compare L N Q embed coords g G v hg vp small d k T high
  change _≤2*h^2*(G*e+3*e*h)+2*h*q^k at z
  obtain ⟨yp,fr,_,_⟩:=branch_value L N embed v vp small
  have hn:0≤h:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr yp)
  have sq:0≤h^2:=OrderedRing.sq_nonneg
  have qp:0≤q:=by dsimp only [q];grind
  have qc:2*q≤1:=by dsimp only [q,h];grind
  have pow:=geometric q qp qc k
  have safe:=J_mono J _ _ (Rat.natCast_le_natCast.mpr wide)
  rw [J_nat,J_nat,Semiring.natCast_mul,Semiring.natCast_succ,Semiring.natCast_succ] at safe
  have t0:0≤(T:R):=OrderedRing.natCast_nonneg
  have tNN:0<(T:R)+1:=by grind
  have hInv:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr tNN)
  have maxe:=OrderedRing.mul_le_mul_of_nonneg_right safe hInv
  have cancel:=Field.mul_inv_cancel (Preorder.ne_of_gt tNN)
  have e_small:((k:R)+1)*e≤1:=by dsimp only [e,variation];grind
  have kn:0≤(k:R):=OrderedRing.natCast_nonneg
  have coarse:=OrderedRing.mul_le_mul_of_nonneg_left z (show 0≤(k:R)+1 by grind)
  have C0:0≤C:=OrderedRing.mul_nonneg (by grind) (by grind)
  have drift:=OrderedRing.mul_le_mul_of_nonneg_left e_small C0
  have tail:=OrderedRing.mul_le_mul_of_nonneg_left pow (show 0≤2*h by grind)
  change _≤C+2*h;dsimp only [C] at *;grind

/-- Uniform epsilon statement giving the high-spin limit (before
taking, and hence compatible with, any larger principal cutoff). -/
theorem forward_law {J:RatLift R}(L:Lift R K)(N:Magnitude K R)(Q:Roots J)
    (embed:∀r:R,0≤r→N.norm (L.f r)=r)(coords:∀p,N.norm (value L p)^2=size p)
    (arch:archimedean R)(g G v:R)(hg:-G≤g ∧ g≤G)(vp:0<v)(small:4*v≤1)(ε:R)(positive:0<ε):
    ∃k T₀:Nat,∀T:Nat,T₀≤T→∀d:Nat,
      N.norm (greenScaled L Q T g g (v⁻¹-v) (d+k) T-branch L v)<ε:=by
  let h:=(v⁻¹-v)⁻¹;let C:=2*h^2*(G+3*h)+2*h
  obtain ⟨k,sk⟩:=arch (C*ε⁻¹)
  let T₀:=(k+1)*(k+1)+k+1
  refine ⟨k,T₀,?_⟩
  intro T hT d
  have a:k+1≤T:=by dsimp only [T₀] at hT;omega
  have w:(k+1)*(k+1)≤T+1:=by dsimp only [T₀] at hT;omega
  have b:=uniform_rate L N Q embed coords g G v hg vp small k T d a w
  change ((k:R)+1)*_≤C at b
  have can:=Field.inv_mul_cancel (Preorder.ne_of_gt positive)
  have sc:=OrderedRing.mul_lt_mul_of_pos_right sk positive
  have fix:=congrArg (fun x:R=>C*x) can
  apply Classical.byContradiction;intro no
  have kpos:0≤(k:R):=OrderedRing.natCast_nonneg
  have order:ε≤N.norm (greenScaled L Q T g g (v⁻¹-v) (d+k) T-branch L v):=by grind
  have last:=OrderedRing.mul_le_mul_of_nonneg_left order (show 0≤(k:R)+1 by grind);grind
#print axioms uniform_rate
#print axioms forward_law
end LQG.Canonical.BulkSpin
