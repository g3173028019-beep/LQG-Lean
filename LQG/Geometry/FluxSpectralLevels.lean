import LQG.Geometry.AllOrderFluxMoments
/-! Arithmetic for realizing complete, separated Casimir channels of a
partial flux. Distinctness is derived for the range r≤m/2; extending
beyond this range would introduce duplicate spectral labels. -/
namespace LQG.Geometry.FluxSpectralLevels
open Lean.Grind
open LQG.Geometry.CutSingletPolynomial
variable {R:Type} [Field R]
attribute [local instance] Semiring.natCast

def natLevel (k m:Nat) := k*(m+1-k)
theorem nat_order {j k m:Nat} (h:j<k) (hw:k+k≤m) : natLevel j m<natLevel k m := by
  let d:=m-(j+k)
  have h1:m+1-j=k+(d+1):=by dsimp [d];omega
  have h2:m+1-k=j+(d+1):=by dsimp [d];omega
  have hx:j*(d+1)<k*(d+1):=Nat.mul_lt_mul_of_pos_right h (by omega)
  unfold natLevel;rw [h1,h2];grind

theorem level_cast {j m:Nat} (h:j≤m+1) : (level j m:R)=(natLevel j m:R) := by
  have hn:m+1-j+j=m+1:=by omega
  have hc:=congrArg (fun (q:Nat)=>(q:R)) hn
  simp only [Semiring.natCast_add] at hc
  simp only [level,natLevel,Semiring.natCast_mul];grind

theorem level_distinct (inj:Function.Injective (fun (a:Nat)=>(a:R))) {j k m:Nat}
    (h:j<k) (hw:k+k≤m) : (level j m:R)≠level k m := by
  rw [level_cast (by omega : j≤m+1),level_cast (by omega : k≤m+1)]
  exact fun he=>Nat.ne_of_lt (nat_order h hw) (inj he)

def diagonal (m k:Nat) : R := spectralPoly m (level k m) k

theorem neverzero (inj:Function.Injective (fun (a:Nat)=>(a:R))) {k m j:Nat}
    (h:j≤k) (hw:k+k≤m) : spectralPoly m (level k m:R) j≠0 := by
  induction j with
  | zero => simp only [spectralPoly];exact Ne.symm Field.zero_ne_one
  | succ j ih =>
    have h1:(level k m:R)-level j m≠0 := by
      have hd:=level_distinct inj (by omega:j<k) hw
      intro he;apply hd;grind
    have h2:=ih (by omega)
    intro hz;rw [spectralPoly] at hz
    have h3:=Field.mul_inv_cancel h1
    have h4:=Field.mul_inv_cancel h2
    have h5:=Field.zero_ne_one (α:=R);grind

theorem diag_nonzero (inj:Function.Injective (fun (a:Nat)=>(a:R))) {k m:Nat} (hw:k+k≤m) :
    diagonal (R:=R) m k≠0 := neverzero inj (Nat.le_refl _) hw
#print axioms diag_nonzero
end LQG.Geometry.FluxSpectralLevels
