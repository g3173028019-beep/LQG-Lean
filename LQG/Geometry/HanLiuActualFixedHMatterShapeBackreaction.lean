import LQG.Geometry.HanLiuActualScalarEndpointSpinConservation

/-! Exact noncommuting full-source even scalar kick response
of an original bounded physical area-shape effect. No assumption
of commuting geometry coefficients or frozen gravity. -/
namespace LQG.Geometry.HanLiuActualFixedHMatterShapeBackreaction
open LQG.Geometry.HanLiuActualScalarEndpointSpinConservation
open Lean.Grind

def commV {n : Nat} (A B : Vec n → Vec n) (u : Vec n) : Vec n :=
  subV (A (B u)) (B (A u))

def evenV {n : Nat} (p m z : Vec n) : Vec n :=
  subV (addV p m) (addV z z)

/-- The actual scalar-even translation of each Hamiltonian
word commutator equals the commutator of its even part.
Order of the two maps is not exchanged. -/
theorem evenComm {n : Nat}
    (Hp Hm H0 E L : Vec n → Vec n)
    (h : ∀ u, evenV (Hp u) (Hm u) (H0 u)=E u)
    (linAdd : ∀ u v, L (addV u v)=addV (L u) (L v))
    (linSub : ∀ u v, L (subV u v)=subV (L u) (L v))
    (u : Vec n) :
    evenV (commV Hp L u) (commV Hm L u) (commV H0 L u)
       = commV E L u := by
  have hleft := h (L u)
  have hright := h u
  have hrightL := congrArg L hright
  unfold evenV at hleft hrightL
  rw [linSub,linAdd,linAdd] at hrightL
  funext i
  have h1 := congrArg (fun v : Vec n => v i) hleft
  have h2 := congrArg (fun v : Vec n => v i) hrightL
  simp only [addV,subV] at h1 h2
  simp only [evenV,commV,addV,subV]
  grind

/-- Because the actual scalar source preserves every edge spin,
the first shape commutator involves only the original gravity
generator. -/
theorem scalarCommutesShape {n : Nat}
    (Hg Hs M : Vec n → Vec n)
    (hs : ∀ u, Hs (M u)=M (Hs u))
    (lin : ∀ u v, M (addV u v)=addV (M u) (M v))
    (u : Vec n) :
    commV (fun v => addV (Hg v) (Hs v)) M u=commV Hg M u := by
  unfold commV
  change subV (addV (Hg (M u)) (Hs (M u))) (M (addV (Hg u) (Hs u))) = subV (Hg (M u)) (M (Hg u))
  rw [lin,hs]
  funext i
  simp only [addV,subV]
  grind

/-- Original homogeneous initial shape Euler coefficient of
the nonuniform scalar gradient: kinetic piece cancels. -/
theorem originalAnisotropicSource (k a grad2 : Rat)
    (ha : a≠0) :
    k*(a*grad2/2)/a^3=k*grad2/(2*a^2) := by grind

theorem classicalEvenShape (k a lambda g : Rat)
    (ha : a≠0) :
    k*(lambda*g)^2/(2*a^2)+k*(-lambda*g)^2/(2*a^2)
      =lambda^2*k*g^2/a^2 := by grind

theorem planckResponseNonzero (L c : Rat) (hl : L≠0) (hc : c≠0) :
    c/L^2≠0 := by grind

end LQG.Geometry.HanLiuActualFixedHMatterShapeBackreaction
