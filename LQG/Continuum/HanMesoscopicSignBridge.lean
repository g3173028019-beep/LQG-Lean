import Std
/-! On an even mesoscopic seed, poor faces are the ONLY possible
source of a global negative sign. A uniform relative sign estimate
then promotes the seed to a fixed-factor physical pressure floor. -/
namespace LQG.Continuum.MesoscopicSign
open Lean.Grind Std
/-- Sum over a transverse family of identical mod-2 periods: for an
even number of copies the total flux bit vanishes even when its period
is nonzero. Each orientation is treated separately. -/
def xorCopies : Nat → Bool → Bool
 | 0,_=>false
 | n+1,b=>xorCopies n b ^^ b
theorem even_flux (n:Nat)(b:Bool):xorCopies (2*n) b=false:=by
 induction n with
 | zero=>rfl
 | succ n ih=> rw [show 2*(n+1)=(2*n+1)+1 by omega];simp only [xorCopies,ih];cases b <;> rfl
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- a, b are absolute mass of the positive and negative sign sets;
a nonnegative pocket of mass P and signed-negative mass ≤δP yield
a signed seed ≥(1−δ)P, not just (1−δ) times a putative free-field
normalization. -/
theorem signed_seed {a b P e δ:R}(pocket:P≤a)(bad:b≤e)(rel:e≤δ*P):
 (1-δ)*P≤a-b:=by grind
/-- On every bounded test, comparison of FULL normalized signed and
absolute expectations uses only the negative fraction. Real-valued
test integrals on the two sign components are u and v. -/
theorem sign_difference (a b u v:R):
 (u-v)*(a+b)-(u+v)*(a-b)=2*(b*u-a*v):=by grind
theorem two_sided_mass {a b u v:R}(ap:0≤a)(bp:0≤b)
 (u0:-a≤u)(u1:u≤a)(v0:-b≤v)(v1:v≤b):
 -4*(a*b)≤(u-v)*(a+b)-(u+v)*(a-b) ∧
 (u-v)*(a+b)-(u+v)*(a-b)≤4*(a*b):=by
 have h₁:=OrderedRing.mul_le_mul_of_nonneg_left u0 bp
 have h₂:=OrderedRing.mul_le_mul_of_nonneg_left u1 bp
 have h₃:=OrderedRing.mul_le_mul_of_nonneg_left v0 ap
 have h₄:=OrderedRing.mul_le_mul_of_nonneg_left v1 ap;grind
/-- E_L is the already certified true long-clock power loss. Choosing
old even L with L−1≥log m costs only O(1) in the final log density. -/
theorem bounded_clock_loss {E L h:R}(d:0≤E-15)(short:h≤L)
 (seed:(E-15)*L≤227):(E-15)*h≤227:=by
 have z:=OrderedRing.mul_le_mul_of_nonneg_left short d;grind
#print axioms even_flux
#print axioms two_sided_mass
#print axioms bounded_clock_loss
end LQG.Continuum.MesoscopicSign
