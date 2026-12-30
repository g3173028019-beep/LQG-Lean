import LQG.Kinematics.KSSemianalyticMatterCut
/-! Fourier polynomial of an actual analytic rank-one torus gauge
that leaves every finite charged site untouched. Multiplication by
(z-z_v) is exact; the spin-test factor z²+1 retains two separate
unit-modulus Fourier coefficients whatever the marked longitudes. -/
namespace LQG.Kinematics.KS.OneRank.Torus
open Lean.Grind
variable {R:Type}[CommRing R]
abbrev C (R:Type):=R×R
def one:C R:=(1,0)
def zero:C R:=(0,0)
def plus (a b:C R):C R:=(a.1+b.1,a.2+b.2)
def neg (a:C R):C R:=(-a.1,-a.2)
def mul (a b:C R):C R:=(a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def n2 (a:C R):R:=a.1*a.1+a.2*a.2
theorem length_mul (a b:C R):n2 (mul a b)=n2 a*n2 b:=by dsimp [n2,mul];grind
theorem length_neg (a:C R):n2 (neg a)=n2 a:=by dsimp [n2,neg];grind
def coefficients:List (C R)→Nat→C R
 | [],0=>one | [],_+1=>zero
 | z::zs,0=>mul (neg z) (coefficients zs 0)
 | z::zs,k+1=>plus (coefficients zs k) (mul (neg z) (coefficients zs (k+1)))
theorem past (zs:List (C R)){k:Nat}(h:zs.length<k):coefficients zs k=zero:=by
 induction zs generalizing k with
 | nil=>cases k <;> simp_all [coefficients]
 | cons z zs ih=>
   cases k with
   | zero=>simp at h
   | succ k=>have hz:zs.length<k:=by simpa using h
             rw [coefficients,ih hz,ih (by omega:zs.length<k+1)]
             apply Prod.ext <;> dsimp [plus,mul,zero] <;> grind
theorem last (zs:List (C R)):coefficients zs zs.length=one:=by
 induction zs with
 | nil=>rfl
 | cons z zs ih=>change plus (coefficients zs zs.length) (mul (neg z) (coefficients zs (zs.length+1)))=one
                 rw [ih,past _ (by omega)];apply Prod.ext <;> dsimp [one,zero,mul,plus] <;> grind
theorem first (zs:List (C R))(u:∀z∈zs,n2 z=1):n2 (coefficients zs 0)=1:=by
 induction zs with
 | nil=>dsimp [coefficients,n2,one];grind
 | cons z zs ih=>rw [coefficients,length_mul,length_neg,u z (by simp),ih (fun a h=>u a (by simp [h]))];grind
/-- The polynomial for cos² times the squared notch product has the
Hilbert norm of (z²+1)P divided by four. -/
def shifted (zs:List (C R)):Nat→C R
 | 0=>coefficients zs 0 | 1=>coefficients zs 1 | k+2=>plus (coefficients zs (k+2)) (coefficients zs k)
theorem ends (zs:List (C R))(u:∀z∈zs,n2 z=1):
 n2 (shifted zs 0)=1 ∧ n2 (shifted zs (zs.length+2))=1:=by
 constructor
 · exact first _ u
 · change n2 (plus (coefficients zs (zs.length+2)) (coefficients zs zs.length))=1
   rw [past _ (by omega),last];dsimp [n2,one,zero,plus];grind
#print axioms ends
end LQG.Kinematics.KS.OneRank.Torus
