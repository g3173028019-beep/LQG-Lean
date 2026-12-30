import LQG.Geometry.VolumeEdgeRigidity
/-! Direct tail bound for a physical angle measurement, not just the value
of the spectral maximum. The two real amplitude arrays are the real and
imaginary parts of a general phase-adjusted packet. The same bound applies
at the opposite spectral edge by the alternating orientation gauge. -/
namespace LQG.Geometry.VolumeAngleConcentration
open Lean.Grind LQG.Geometry.EqualSpinVolumeChain LQG.Geometry.VolumeRayleighForm
open LQG.Geometry.VolumeClassicalEnvelope LQG.Geometry.VolumeDiscreteCrest
open LQG.Geometry.VolumeEdgeRigidity LQG.Geometry.FourFaceVolumeTrace LQG.Geometry.FourFaceFiniteTransform
open LQG.Geometry.EqualSpinVolumeColumns
set_option maxHeartbeats 1900000

/-- Six times the 01 dot plus twice the one-face Casimir. In the
diagonal Schwinger basis, four times the dot is n²−2 eig. -/
def defect (n k:Nat) := 3*(k:Rat)*((k:Rat)+1)-((A n)^2-1)
theorem physical_angle (n k:Nat) :
 2*defect n k=3*((n:Rat)^2-2*eig n k)+((A n)^2-1) := by
 unfold defect eig A;grind

def angleSpread (n:Nat) (f:Nat→Rat) := sums (n+1) (fun k=>(defect n k)^2*mass k f)
def bad (n:Nat) (η:Rat) (k:Nat) := η^2*((A n)^2-1)^2≤4*(defect n k)^2
instance (n:Nat) (η:Rat) (k:Nat): Decidable (bad n η k) := inferInstanceAs (Decidable (_≤_))
def outside (n:Nat) (η:Rat) (f:Nat→Rat) :=
 sums (n+1) (fun k=>if bad n η k then mass k f else 0)

theorem angular_site (n k:Nat) (hk:k≤n) :
 (defect n k)^2≤2*((A n)^2-3*(k:Rat)^2)^2+2*(3*A n+1)^2 := by
 let t:=(A n)^2-3*(k:Rat)^2
 let s:=3*(k:Rat)+1
 have e:defect n k=s-t:=by dsimp [s,t,defect];grind
 have q:=nn_sq (s+t)
 have k0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=k)
 have kr:=Rat.natCast_le_natCast.mpr hk
 have s0:0≤s:=by dsimp [s];grind
 have le:s≤3*A n+1:=by dsimp [s,A];grind
 have g:=sqmon s0 le
 change _≤2*t^2+_;rw [e];grind

theorem angular_disorder (n:Nat) (f:Nat→Rat) :
 angleSpread n f≤2*disorder n f+2*(3*A n+1)^2*norm n f := by
 unfold angleSpread disorder norm;rw [←sum_scale,←sum_scale,←sum_add]
 apply mono;intro k hk
 have p:=OrderedRing.mul_le_mul_of_nonneg_right (angular_site n k (by omega)) (mass_nonneg f k)
 unfold mass at *;grind

theorem chebyshev (n:Nat) (η:Rat) (f:Nat→Rat) :
 η^2*((A n)^2-1)^2*outside n η f≤4*angleSpread n f := by
 unfold outside angleSpread;rw [←sum_scale,←sum_scale]
 apply mono;intro k _
 by_cases h:bad n η k
 · rw [if_pos h];unfold bad at h
   have s:=OrderedRing.mul_le_mul_of_nonneg_right h (mass_nonneg f k);grind
 · rw [if_neg h];have s:=OrderedRing.mul_nonneg (nn_sq (defect n k)) (mass_nonneg f k);grind

/-- For physical j>0, outside measures exactly |3 cos θ_01+1|≥η
when η≥0, θ_01 defined by J0·J1/[j(j+1)]. At relative volume deficit
o((n+1)^3) this puts all the face-angle mass at the regular tetrahedral
value. No assumption that the packet is an eigenvector or real. -/
theorem complex_tail (n m:Nat) (hm:m≤n) (ec:isCrest n m) (f g:Nat→Rat) (δ η:Rat)
 (he:(cell n m-δ)*(norm n f+norm n g)≤quad n f f+quad n g g) :
 η^2*((A n)^2-1)^2*(outside n η f+outside n η g) ≤
 (40*(3*A n+1)^2+432*A n*(δ+(A n)^2))*(norm n f+norm n g) := by
 let a:=A n
 have b1:=budget_all n m f;have b2:=budget_all n m g
 have d1:=(terms_nonneg n m ec f).2;have d2:=(terms_nonneg n m ec g).2
 have p:potential n m f+potential n m g≤(δ+a^2)*(norm n f+norm n g) := by dsimp [a];grind
 have a0:0≤54*a:=by dsimp [a,A];have z:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n);grind
 have cap:=OrderedRing.mul_le_mul_of_nonneg_left p a0
 have t1:=disorder_budget n m hm ec f;have t2:=disorder_budget n m hm ec g
 have a1:=angular_disorder n f;have a2:=angular_disorder n g
 have c1:=chebyshev n η f;have c2:=chebyshev n η g
 dsimp only [a] at *;grind

def reflected (f:Nat→Rat) (k:Nat) := (-1:Rat)^k*f k
theorem sign_unit (k:Nat) : ((-1:Rat)^k)^2=1 := by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [Semiring.pow_succ];grind
theorem reflect_mass (f:Nat→Rat) (k:Nat) : mass k (reflected f)=mass k f := by
 have p:=sign_unit k;unfold mass reflected;grind
theorem opposite (n:Nat) (f:Nat→Rat) (η:Rat) :
 norm n (reflected f)=norm n f ∧ quad n (reflected f) (reflected f)= -quad n f f ∧
 outside n η (reflected f)=outside n η f := by
 constructor
 · apply sum_congr;intro k _;exact reflect_mass f k
 constructor
 · rw [edges,edges];rw [show -sums n (fun k=>W n (k+1)*(f k*f (k+1)+f (k+1)*f k)) =
      (-1:Rat)*sums n (fun k=>W n (k+1)*(f k*f (k+1)+f (k+1)*f k)) by grind,←sum_scale]
   apply sum_congr;intro k _;have h:=sign_unit k
   simp only [reflected,Semiring.pow_succ];grind
 · apply sum_congr;intro k _;simp only [reflect_mass]
theorem both_edges (n m:Nat) (hm:m≤n) (ec:isCrest n m) (f g:Nat→Rat) (δ η:Rat)
 (he:(cell n m-δ)*(norm n f+norm n g)≤quad n f f+quad n g g ∨
 (cell n m-δ)*(norm n f+norm n g)≤ -(quad n f f+quad n g g)) :
 η^2*((A n)^2-1)^2*(outside n η f+outside n η g) ≤
 (40*(3*A n+1)^2+432*A n*(δ+(A n)^2))*(norm n f+norm n g) := by
 rcases he with he|he
 · exact complex_tail n m hm ec f g δ η he
 · obtain ⟨a,b,c⟩:=opposite n f η;obtain ⟨d,e,t⟩:=opposite n g η
   have z:=complex_tail n m hm ec (reflected f) (reflected g) δ η (by rw [a,b,d,e];grind)
   simpa only [a,c,d,t] using z
#print axioms physical_angle
#print axioms both_edges
end LQG.Geometry.VolumeAngleConcentration
