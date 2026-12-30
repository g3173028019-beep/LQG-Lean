import LQG.Geometry.VolumeEdgeLimit
/-! Rigidity beyond matching two extremal values. A near-maximal volume
state pays a positive energy cost both for wandering away from the
classical recoupling label and for phase-gauged differences between
neighbors. Exact finite-spin estimates, rational, in the full path. -/
namespace LQG.Geometry.VolumeEdgeRigidity
open Lean.Grind LQG.Geometry.EqualSpinVolumeChain LQG.Geometry.VolumeRayleighForm
open LQG.Geometry.VolumeClassicalEnvelope LQG.Geometry.VolumeDiscreteCrest
open LQG.Geometry.VolumeSharpEdge LQG.Geometry.FourFaceVolumeTrace LQG.Geometry.FourFaceFiniteTransform
set_option maxHeartbeats 1600000

def mass (k:Nat) (f:Nat→Rat) := wt k*(f k)^2
def potential (n m:Nat) (f:Nat→Rat) :=
 sums (n+1) (fun k=>(cell n m-cell n k)*mass k f)
def dirichlet (n:Nat) (f:Nat→Rat) :=
 sums n (fun k=>W n (k+1)*(f (k+1)-f k)^2)
def disorder (n:Nat) (f:Nat→Rat) :=
 sums (n+1) (fun k=>((A n)^2-3*(k:Rat)^2)^2*mass k f)
theorem mass_nonneg (f:Nat→Rat) (k:Nat) : 0≤mass k f := by
 have h:=wtPos k;exact OrderedRing.mul_nonneg (by grind) (nn_sq _)

theorem path_identity (n:Nat) (f:Nat→Rat) : dirichlet n f+quad n f f=
 sums (n+1) (fun k=>(W n k+W n (k+1))*(f k)^2) := by
 rw [edges,←diag_weights n (fun k=>(f k)^2)];unfold dirichlet;rw [←sum_add]
 apply sum_congr;intro k _;grind

theorem terms_nonneg (n m:Nat) (e:isCrest n m) (f:Nat→Rat) :
 0≤potential n m f ∧ 0≤dirichlet n f := by
 constructor
 · apply nonnegative_sum;intro k _;have h:=biggest n m k e
   exact OrderedRing.mul_nonneg (by grind) (mass_nonneg f k)
 · apply nonnegative_sum;intro k hk
   exact OrderedRing.mul_nonneg (w_nonneg n _ (by omega)) (nn_sq _)

theorem local_row (n k:Nat) :
 W n k+W n (k+1)≤((A n)^2+cell n k)*wt k := by
 have k0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have s:=nn_sq (k:Rat);have t:=OrderedRing.mul_nonneg k0 s
 have q:=OrderedRing.mul_nonneg k0 (nn_sq (A n))
 simp only [wt,W,cell,Semiring.natCast_succ];grind

theorem budget_all (n m:Nat) (f:Nat→Rat) :
 potential n m f+(dirichlet n f+quad n f f)≤(cell n m+(A n)^2)*norm n f := by
 rw [path_identity];unfold potential norm;rw [←sum_add,←sum_scale]
 apply mono;intro k _
 have s:=OrderedRing.mul_le_mul_of_nonneg_right (local_row n k) (nn_sq (f k))
 unfold mass;grind

/-- δ is the shortage of the raw 4Q energy from the true discrete classical crest. -/
theorem energy_budget (n m:Nat) (f:Nat→Rat) (δ:Rat)
 (he:(cell n m-δ)*norm n f≤quad n f f) :
 potential n m f+dirichlet n f≤(δ+(A n)^2)*norm n f := by
 have h:=budget_all n m f;grind

theorem site_distance (n m k:Nat) (hm:m≤n) (hk:k≤n) (e:isCrest n m) :
 ((A n)^2-3*(k:Rat)^2)^2 ≤ 4*(3*A n+1)^2+54*A n*(cell n m-cell n k) := by
 let a:=A n;let c:=cell n m;let x:=cell n k;let d:=a^2-3*(k:Rat)^2
 have k0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have n0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n)
 have a0:0<a:=by dsimp [a,A];grind
 have k1:(k:Rat)≤a:=by have h:=Rat.natCast_le_natCast.mpr hk;dsimp [a,A];grind
 have rad:=sqmon k0 k1
 have z:=OrderedRing.mul_nonneg (nn_sq d) rad
 have eq:4*a^6-27*x^2=d^2*(4*a^2-3*(k:Rat)^2) := by dsimp [d,x,cell,a];grind
 have cc:=crest_error n m hm e
 change _ ∧ 4*a^6-27*c^2≤4*a^2*(3*a+1)^2 at cc
 have xc:x≤c:=biggest n m k e
 have b1:c≤a^3:=scale3 n m hm
 have b2:x≤a^3:=scale3 n k hk
 have b:=OrderedRing.mul_nonneg (show 0≤c-x by grind) (show 0≤2*a^3-(c+x) by grind)
 have pos:=OrderedRing.mul_pos a0 a0
 change d^2≤4*(3*a+1)^2+54*a*(c-x)
 apply le_cancel (b:=a*a) pos;grind

theorem disorder_budget (n m:Nat) (hm:m≤n) (e:isCrest n m) (f:Nat→Rat) :
 disorder n f≤4*(3*A n+1)^2*norm n f+54*A n*potential n m f := by
 unfold disorder norm potential
 rw [←sum_scale,←sum_scale,←sum_add]
 apply mono;intro k hk
 have s:=OrderedRing.mul_le_mul_of_nonneg_right (site_distance n m k hm (by omega) e) (mass_nonneg f k)
 dsimp only [mass] at *;grind

/-- A single observable: weighted mean square distance of the genuine
intermediate-spin label from its regular classical shape. -/
theorem localized (n m:Nat) (hm:m≤n) (e:isCrest n m) (f:Nat→Rat) (δ:Rat)
 (he:(cell n m-δ)*norm n f≤quad n f f) :
 disorder n f≤(4*(3*A n+1)^2+54*A n*(δ+(A n)^2))*norm n f := by
 have pre:=disorder_budget n m hm e f
 have en:=energy_budget n m f δ he;have nn:=(terms_nonneg n m e f).2
 have a0:0≤54*A n:=by dsimp [A];have z:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n);grind
 have eb:potential n m f≤(δ+(A n)^2)*norm n f:=by grind
 have s:=OrderedRing.mul_le_mul_of_nonneg_left eb a0;grind
#print axioms path_identity
#print axioms localized
end LQG.Geometry.VolumeEdgeRigidity
