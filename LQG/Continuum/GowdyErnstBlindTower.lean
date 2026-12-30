import Init.Grind
/-! Finite identities for four-dimensional Gowdy–Ernst vacuum and scalar
backreaction. PDE propagation, bundle / periodicity and the areal-clock
interpretation are proved analytically in the accompanying note. -/
namespace LQG.Continuum.GowdyErnstBlindTower

structure Form where
  yy : Rat
  yz : Rat
  zz : Rat
  deriving DecidableEq

def read (h : Form) (m n : Rat) := h.yy*m^2+2*h.yz*m*n+h.zz*n^2
def det (h : Form) := h.yy*h.zz-h.yz^2
def recover (a b c : Rat) : Form := ⟨a,(c-a-b)/2,b⟩

theorem three_massless_probes (h : Form) :
  recover (read h 1 0) (read h 0 1) (read h 1 1)=h := by
  cases h with
  | mk u v w => simp only [read,recover,Form.mk.injEq]; grind

theorem fibre_inversion_quotient (a f d r : Rat) (hr : d*r=1) :
  (a*d)*(f*r)=a*f := by
  calc (a*d)*(f*r) = (a*f)*(d*r) := by grind
       _ = a*f := by rw [hr]; grind

theorem twist_norm_differential (f w u v : Rat) :
 (((w^2-f^2)*u-2*f*w*v)^2+((f^2-w^2)*v-2*f*w*u)^2)
    = (f^2+w^2)^2*(u^2+v^2) := by grind

def charge (b e ei q m n : Rat) := b*(ei*m^2+e*(n-q*m)^2)

theorem exchanged_marked_charge (b e ei q n : Rat) :
 charge b e ei q n 0 = b*(ei+e*q^2)*n^2 := by
 unfold charge
 grind

theorem charge_determinant (b e ei q : Rat) (hp : e*ei=1) :
 det ⟨b*(ei+e*q^2),-(b*e*q),b*e⟩=b^2 := by
 unfold det
 calc _ = b^2*(e*ei) := by grind
      _ = _ := by rw [hp]; grind

theorem mass_separates (a m d : Rat) :
 (m^2*(a*d)-m^2*a)=m^2*a*(d-1) := by grind

theorem backreacting_kasner_constraint (v s : Rat) :
 ((v^2+s+3)^2-(v^2+s-1)^2-
 (2*(1-v))^2-(2*(1+v))^2)=8*s := by grind

#print axioms three_massless_probes
#print axioms twist_norm_differential
#print axioms charge_determinant
end LQG.Continuum.GowdyErnstBlindTower
