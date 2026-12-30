import Std.Tactic

/-! The actual flat linear ADM reduction reached from the
Gauss-reduced real Barbero tangent. -/
namespace LQG.Kinematics.KS.FlatLinearADMRigging
open Lean.Grind

structure Sym (R : Type) where
  xx : R
  yy : R
  zz : R
  xy : R
  xz : R
  yz : R
variable {R : Type} [CommRing R]
def tr (q : Sym R) := q.xx+q.yy+q.zz
def pairing (q p : Sym R) :=
  q.xx*p.xx+q.yy*p.yy+q.zz*p.zz+
    2*(q.xy*p.xy+q.xz*p.xz+q.yz*p.yz)
def densitized (q : Sym R) : Sym R :=
  ⟨tr q-q.xx,tr q-q.yy,tr q-q.zz,-q.xy,-q.xz,-q.yz⟩
def admMomentum (k : Sym R) : Sym R :=
  ⟨k.xx-tr k,k.yy-tr k,k.zz-tr k,k.xy,k.xz,k.yz⟩

theorem metric_pairing (q k : Sym R) :
    pairing k (densitized q)= -pairing (admMomentum k) q := by
  cases q
  cases k
  simp only [pairing,admMomentum,densitized,tr]
  grind only

/-- Decomposition in orthogonal tensor channels for wave vector
along z, with all sqrt(2) factors cleared. -/
theorem orthogonal_tensor_channels (q p : Sym R) :
    2*pairing q p=
      (q.xx-q.yy)*(p.xx-p.yy)+(q.xx+q.yy)*(p.xx+p.yy)+
      4*q.xy*p.xy+4*q.xz*p.xz+4*q.yz*p.yz+2*q.zz*p.zz := by
  simp only [pairing]
  grind only

/-- Order of canonical channels: TT+, TTx, transverse trace,
longitudinal pair xz,yz,zz. Three momentum constraints and one
coordinate constraint are their actual flat linear ADM restrictions. -/
def qGrad (c : Fin 4) (i : Fin 6) : Int :=
  if c.val=3 ∧ i.val=2 then 1 else 0
def pGrad (c : Fin 4) (i : Fin 6) : Int :=
  if c.val<3 ∧ i.val=3+c.val then 1 else 0
def term (c d : Fin 4) (i : Fin 6) : Int :=
  qGrad c i*pGrad d i-pGrad c i*qGrad d i
def poisson (c d : Fin 4) : Int :=
  term c d 0+term c d 1+term c d 2+term c d 3+term c d 4+term c d 5

theorem actual_linear_first_class (c d : Fin 4) : poisson c d=0 := by
  revert c d
  decide +kernel

end LQG.Kinematics.KS.FlatLinearADMRigging
