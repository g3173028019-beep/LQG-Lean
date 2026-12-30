/- Exact magnetic shift and finite-band cutoff ingredients of the analytic
deficiency-index proof on the infinite physical optional-graph sector. -/
namespace LQG.Geometry.QSDPhysicalCompositeCutoff
open Lean.Grind
def c4 (n:Int) := n*(n+2)
theorem raise_casimir (n:Int) :
 c4 (n+1)-c4 n=2*n+3 := by simp [c4]; grind
theorem lower_casimir (n:Int) :
 c4 (n-1)-c4 n=-(2*n+1) := by simp [c4]; grind
theorem shift_bound (n N:Int) (h0:0≤n) (h:n≤N) :
 c4 (n+1)-c4 n≤2*N+3 ∧
 -(c4 (n-1)-c4 n)≤2*N+3 := by
 rw [raise_casimir,lower_casimir]
 omega
-- A squared taper of old total spin supported below 2R. The functions
-- are scaled by R, avoiding division in the exact integer certificate.
def taper (R n:Int) := max 0 (min R (2*R-n))
theorem taper_core (R n:Int) (h:0≤R) (hn:n≤R) :
 taper R n=R := by simp [taper]; omega
theorem taper_tail (R n:Int) (h:0≤R) (hn:2*R≤n) :
 taper R n=0 := by simp [taper]; omega
theorem taper_lipschitz (R m n d:Int) (hR:0≤R) (hd:0≤d)
 (h1:m-n≤d) (h2:n-m≤d) :
 taper R m - taper R n≤d ∧ taper R n - taper R m≤d := by
 simp [taper]
 omega
theorem nonzero_taper_band (R m n d:Int) (hR:0≤R) (hd:0≤d)
 (h1:m-n≤d) (h2:n-m≤d) (hne:taper R m≠taper R n) :
 R-d≤m ∧ m≤2*R+d ∧ R-d≤n ∧ n≤2*R+d := by
 simp [taper] at hne
 omega
-- At the optional valence-five endpoint, Gauss bounds the doubled new
-- color by the sum of doubled old incident colors. Consequently an
-- old total-color cutoff also bounds the new graph color.
theorem optional_color_cutoff (ell a b c d N:Nat)
 (h:ell≤a+b+c+d) (hN:a+b+c+d≤N) : ell≤N := by omega
#print axioms raise_casimir
#print axioms lower_casimir
#print axioms taper_lipschitz
#print axioms nonzero_taper_band
#print axioms optional_color_cutoff
end LQG.Geometry.QSDPhysicalCompositeCutoff
