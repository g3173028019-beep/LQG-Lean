import LQG.Canonical.ChangingSpinShellRates
/-! Independent rational derivation of the squared hopping rates directly
from the three factors in the original Hamiltonian. Squaring before any
evaluation is exact: η is positive, ζ²=η(η+1)/[4(2η+1)], then multiply
by ω² times η or η+1. This audit does not replace the pending bridge to
Mathlib's real square-root and infinite-volume Hilbert-space objects. -/
namespace LQG.Canonical.ShellRates
def eta (s:Nat):Rat:= if s<2 then 1 else (s:Rat)/2
def omega (s:Nat):Rat:= if s<2 then -1/2 else -2
def zetaSq (s:Nat):Rat:= eta s*(eta s+1)/(4*(2*eta s+1))
def factorSquares (s:Nat) (b:Bool):Rat:= zetaSq s*(omega s)^2*(if b then eta s else eta s+1)

private theorem cancel (a b t:Rat) (ht:t≠0) (h:a*t=b*t) : a=b := by
  have v:=congrArg (fun x:Rat=>x/t) h
  simpa only [Rat.mul_div_cancel ht] using v

private theorem cancelFactors (q j z u v:Rat) (hj:j*2=q) (hu:u*2=v)
    (hz:z*(4*(2*j+1))=j*(j+1)) :
    z*(-2)^2*u*(8*(q+1))=q*(q+2)*v := by
  rw [←hj,←hu]
  calc
    _ = (z*(4*(2*j+1)))*(8*u) := by grind
    _ = _ := by rw [hz];grind

theorem factor_check (s:Nat) (b:Bool) : factorSquares s b=rate s b := by
  by_cases hs:s<2
  · unfold factorSquares zetaSq omega eta rate N D
    simp only [ite_eq_left hs]
    cases b <;> decide +kernel
  · let q:Rat:=(s:Rat)
    let j:Rat:=q/2
    let u:Rat:=if b then j else j+1
    let v:Rat:=if b then q else q+2
    let z:Rat:=j*(j+1)/(4*(2*j+1))
    have q0:0≤q:=Rat.natCast_nonneg
    have hj:j*2=q:=Rat.div_mul_cancel (by decide : (2:Rat)≠0)
    have h0:4*(2*j+1)≠0:=by grind
    have h1:8*(q+1)≠0:=by grind
    have hz:z*(4*(2*j+1))=j*(j+1):=Rat.div_mul_cancel h0
    have hu:u*2=v:=by cases b <;>dsimp [u,v] <;>grind
    have raw:factorSquares s b=z*(-2)^2*u:=by simp [z,u,j,q,factorSquares,zetaSq,eta,omega,hs]
    have rd:rate s b=q*(q+2)*v/(8*(q+1)):=by
      cases b <;>simp [rate,N,D,q,v,hs,Rat.natCast_mul,Rat.natCast_add]
    rw [raw,rd]
    apply cancel _ _ (8*(q+1)) h1
    rw [Rat.div_mul_cancel h1]
    exact cancelFactors q j z u v hj hu hz

/-- Sum of the ENERGIES' squared upward/downward matrix elements (not
including the diagonal or the incoming/annihilation edge). It jumps
from 1/8 at the root spin to the exact Casimir j(j+1) for j≥1. -/
theorem local_total (s:Nat) : rate s true + rate s false =
    if s<2 then 1/8 else ((s:Rat)*((s:Rat)+2))/4 := by
  by_cases hs:s<2
  · simp only [rate,N,D,ite_eq_left hs,ite_true,ite_false]
    decide +kernel
  · rw [ite_eq_right hs]
    let q:Rat:=(s:Rat)
    let Z:=8*(q+1)
    have h0:0≤q:=Rat.natCast_nonneg
    have hz:Z≠0:=by dsimp [Z];grind
    have l:rate s true=q*(q+2)*q/Z:=by simp [rate,N,D,q,Z,hs,Rat.natCast_mul,Rat.natCast_add]
    have r:rate s false=q*(q+2)*(q+2)/Z:=by simp [rate,N,D,q,Z,hs,Rat.natCast_mul,Rat.natCast_add]
    have e := Rat.div_mul_cancel (a:=q*(q+2)) (by decide:(4:Rat)≠0)
    rw [l,r]
    change _ = q*(q+2)/4
    apply cancel _ _ Z hz
    rw [Rat.add_mul,Rat.div_mul_cancel hz,Rat.div_mul_cancel hz]
    have h : (q*(q+2)/4)*Z = ((q*(q+2)/4)*4)*(2*(q+1)) := by dsimp [Z];grind
    rw [h,e];grind
#print axioms factor_check
#print axioms local_total
end LQG.Canonical.ShellRates
