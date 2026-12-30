import LQG.Canonical.ChangingSpinWallCavity
/-! Exact inverse sweep at a fixed upper-half-plane frequency. The
depth-indexed *bare* scalar response suffices to reconstruct every
positive-spin forward cone; no diagonalization and no equal-spin state
identification. Positive imaginary regulator is essential for the
divisions. This is an exact identity, not a numerical conditioning claim. -/
namespace LQG.Canonical.InverseSweep
open Lean.Grind Std ConeHP
variable {K:Type}[Field K]
/-- s=1 is twice-spin one, j=1/2; s=0 is deliberately unused.
For s≥2 the original geometry increments/decrements s by one. -/
def replay (w:Nat→K)(a b:Nat→K)(bare:Nat→K):(s:Nat)→Nat→K
  | 0,_=>0
  | 1,h=>bare h
  | 2,h=>bare h*(16+(w 2-16*w 1)*bare h)⁻¹
  | s+3,h=>(w (s+2)-(replay w a b bare (s+2) (h+1))⁻¹
      -b (s+2)*replay w a b bare (s+1) h)*(a (s+2))⁻¹

private theorem eq_inverse (u v:K)(h:u*v=1):u=v⁻¹:=by
  have v0:v≠0:=by intro e;rw [e,Semiring.mul_zero] at h;grind
  calc
    _=u*(v*v⁻¹):=by rw [Field.mul_inv_cancel v0,Semiring.mul_one]
    _=_:=by rw [←Semiring.mul_assoc,h,Semiring.one_mul]

theorem correct (w:Nat→K)(a b:Nat→K)(G:Nat→Nat→K)
    (nonzero:∀h s,0<s→G h s≠0)(up:∀s,2≤s→a s≠0)
    (wall:∀h,(16+(w 2-16*w 1)*G h 1)*G h 2=G h 1)
    (step:∀h s,(w (s+2)-(a (s+2)*G h (s+3)+b (s+2)*G h (s+1)))*G (h+1) (s+2)=1)
    (s h:Nat)(hs:0<s):
    replay w a b (fun k=>G k 1) s h=G h s:=by
  induction s using Nat.strongRecOn generalizing h with
  | ind s ih=>
    match s with
    | 0=>omega
    | 1=>rfl
    | 2=>
      let D:=16+(w 2-16*w 1)*G h 1
      have e:D*G h 2=G h 1:=wall h
      have d0:D≠0:=by intro z;rw [z,Semiring.zero_mul] at e;exact nonzero h 1 (by decide) e.symm
      change G h 1*D⁻¹=G h 2
      rw [←e];calc
        _=(D⁻¹*D)*G h 2:=by grind
        _=G h 2:=by rw [Field.inv_mul_cancel d0,Semiring.one_mul]
    | s+3=>
      rw [replay,ih (s+2) (by omega) (h+1) (by omega),ih (s+1) (by omega) h (by omega)]
      have d:=eq_inverse _ _ (step h s)
      rw [←d]
      calc
        _=(a (s+2)*(a (s+2))⁻¹)*G h (s+3):=by grind
        _=_:=by rw [Field.mul_inv_cancel (up (s+2) (by omega)),Semiring.one_mul]

/-- Precise finite look-ahead, useful when only rolling bare scalar values
are archived. For s≥2 exactly the inclusive window h,...,h+s−2 is enough.
This statement gives a sufficient width; it does not assert optimality. -/
theorem local_data (w:Nat→K)(a b:Nat→K)(u v:Nat→K)(s h:Nat)
    (agree:∀j,h≤j→j≤h+(s-2)→u j=v j):
    replay w a b u s h=replay w a b v s h:=by
  induction s using Nat.strongRecOn generalizing h with
  | ind s ih=>
    match s with
    | 0=>rfl
    | 1=>exact agree h (by omega) (by omega)
    | 2=>simp only [replay,agree h (by omega) (by omega)]
    | s+3=>
      rw [replay,replay,
        ih (s+2) (by omega) (h+1) (fun j l k=>agree j (by omega) (by omega)),
        ih (s+1) (by omega) h (fun j l k=>agree j l (by omega))]
#print axioms correct
#print axioms local_data
end LQG.Canonical.InverseSweep
