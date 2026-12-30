import Std
/-! Original mLQC-I extension angles: gamma-ratio residues, beta moments and normalized sufficient off-axis density threshold. -/
namespace LQG.Phenomenology.TRExtensionPrincipalAngles
open Lean.Grind Std

private theorem cancel (x l r:Rat) (hx:x≠0) (eq:x*l=x*r) : l=r := by
  have v:=Rat.mul_inv_cancel x hx
  calc
    l=(x⁻¹*x)*l:=by grind
    _=x⁻¹*(x*l):=by grind
    _=x⁻¹*(x*r):=by rw [eq]
    _=r:=by grind

private theorem ratio_chain (x y z:Rat) (hy:y≠0) (hz:z≠0) :
    (x/y)*(y/z)=x/z := by
  have e:=Rat.div_mul_cancel (a:=x) hy
  have f:=Rat.div_mul_cancel (a:=y) hz
  have g:=Rat.div_mul_cancel (a:=x) hz
  apply cancel z _ _ hz
  calc
    z*((x/y)*(y/z))=(x/y)*((y/z)*z):=by grind
    _=x:=by rw [f,e]
    _=z*(x/z):=by grind

/-- Exact normalized gamma shifts (x)_j/(y)_j, independent of leading constants. -/
def shift (x y:Rat):Nat→Rat
| 0=>1
| j+1=>((x+(j:Rat))/(y+(j:Rat)))*shift x y j

private theorem chain (x y z:Rat) (hy:0<y) (hz:0<z) (j:Nat):
    shift x y j*shift y z j=shift x z j:=by
  induction j with
  | zero=>simp only [shift];grind
  | succ j ih=>
    have hn:0≤(j:Rat):=Rat.natCast_nonneg
    have e:=ratio_chain (x+(j:Rat)) (y+(j:Rat)) (z+(j:Rat)) (by grind) (by grind)
    simp only [shift]
    calc
      _=(((x+(j:Rat))/(y+(j:Rat)))*((y+(j:Rat))/(z+(j:Rat))))*(shift x y j*shift y z j):=by grind
      _=_:=by rw [e,ih]

/-- Multiplying each physical exponential residue by its own beta integral gives the ACTUAL output packet's binomial series at every degree. -/
theorem full_packet_binding (u p:Rat) (hu:0<u) (hp:p<u+1) (j:Nat):
    (shift p 1 j*shift (u+1-p) u j)*shift u (u+1-p) j=shift p 1 j := by
  have hq:0<u+1-p:=by grind
  have e:=chain (u+1-p) u (u+1-p) hu hq j
  have ident (x:Rat) (hx:0<x) (n:Nat):shift x x n=1:=by
    induction n with
    | zero=>rfl
    | succ n ih=>
      have hn:0≤(n:Rat):=Rat.natCast_nonneg
      have hd:x+(n:Rat)≠0:=by grind
      have v:=Rat.div_mul_cancel (a:=x+(n:Rat)) hd
      have q:(x+(n:Rat))/(x+(n:Rat))=1:=by apply cancel (x+(n:Rat)) _ _ hd;grind
      rw [shift,q,ih];grind
  calc
    _=shift p 1 j*(shift (u+1-p) u j*shift u (u+1-p) j):=by grind
    _=_:=by rw [e,ident _ hq];grind

theorem schur_ratio_step (u p j:Rat) (hp:1≤2*p) (hq:1≤2*(u+1-p)):
    (2*j+1)*(2*j+2*u+1) ≤ 4*(j+p)*(j+u+1-p) := by
  have v:=OrderedRing.mul_nonneg (show 0≤2*p-1 by grind) (show 0≤2*(u+1-p)-1 by grind)
  grind

theorem discrete_channels (a b d s:Rat) (ha:0<a) (hd:2*d=b-a) (hs:2*s=a+b):
    (2*(1-d)<1 ↔ 1<b-a) ∧ (2*s<1 ↔ a+b<1) ∧ ¬(1<b-a ∧ a+b<1):=by grind

theorem pure_characteristic (c s x:Rat) (unit:c^2+s^2=1):
    (x-(1-c^2))*(x+s^2)-(c*s)^2=x^2-s^2:=by grind

theorem conventional_robustness :
    ((-1861539516:Rat)/1000000000000+((361:Rat)/6400+1600/6761)/160 < -1/35000) ∧
    ((1:Rat)-(1/160)^2=25599/25600) := by decide +kernel
end LQG.Phenomenology.TRExtensionPrincipalAngles
#print axioms LQG.Phenomenology.TRExtensionPrincipalAngles.full_packet_binding
#print axioms LQG.Phenomenology.TRExtensionPrincipalAngles.pure_characteristic
#print axioms LQG.Phenomenology.TRExtensionPrincipalAngles.conventional_robustness
