import LQG.Geometry.ProjectedLocalReadout
/-! Exact signed and squared flux-grasp readings in finite valence
coherent Gauss packets (three distinct selected spin-half constituents).
Ratios are obtained by dividing by the uninserted norm and by 4,8,16,64
for dot, oriented triple and their squares. The external spectator state
need not factorize to obtain these insertion identities. -/
namespace LQG.Geometry.GeneralGeometricMoments
open Lean.Grind
open LQG.Geometry.AllHalfMagneticProjector
open LQG.Geometry.GeneralSpinorGaussNorm
open LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.PhysicalPauliPermutations
open LQG.Geometry.ProjectedLocalReadout
variable {R:Type} [CommRing R]

/-- K is invariant under simultaneously relabeling any tensor positions
in the magnetic bra and ket. This is the permutation symmetry needed to
move the Gauss projection through permutations of physical constituents. -/
theorem entry_relabel (n:Nat) {u v:Word} (h:u.Perm v) : entry n u=entry n v := by
  have hz:∀ p,occ p u=occ p v := h.count_eq
  have hb:balanced n u ↔ balanced n v := by simp only [balanced,left,right,l,hz,h.length_eq]
  by_cases hu:balanced n u
  · simp [entry,hu,hb.mp hu,l,hz]
  · have hv:¬balanced n v:=fun hh=>hu (hb.mpr hh)
    simp [entry,hu,hv]

/-- <A|K P12|B>=<A|P12 K|B>, with the rest of the two magnetic words
arbitrary. -/
theorem swap_commutes (n:Nat) (a b c d:Bool) (rest:Word) :
    entry n ((a,d)::(b,c)::rest)=entry n ((b,c)::(a,d)::rest) :=
  entry_relabel _ (List.Perm.swap _ _ _)

/-- P123 commutes as well. Permuting spectators first lets these be any
three distinct constituent positions. -/
theorem cycle_commutes (n:Nat) (a b c d e f:Bool) (rest:Word) :
    entry n ((a,e)::(b,f)::(c,d)::rest)=entry n ((c,d)::(a,e)::(b,f)::rest) := by
  apply entry_relabel
  exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)

variable (n:Nat) (ds:List (Site R)) (u v w a b c:Spinor R) (i:R) (hi:i*i= -1)
include hi
/-- 4 times the numerator of the postprojection pair dot. -/
theorem pair_first :
    read3 n ds u v w (pair4 i (wave a b c)) =
      2*amp n ds u v w b a c-amp n ds u v w a b c := by
  have h:pair4 i (wave a b c)=combine 2 (-1) (swap (wave a b c)) (wave a b c) := by
    funext p;rw [pair_physical i hi];unfold combine;grind
  rw [h,read3_lin,swap_wave,read3_wave,read3_wave];grind

/-- 8 times the numerator of the postprojection oriented triple. -/
theorem triple_first :
    read3 n ds u v w (triple8 i (wave a b c))=
      2*i*(amp n ds u v w c a b-amp n ds u v w b c a) := by
  have h:triple8 i (wave a b c)=combine (2*i) (-2*i) (cyc (wave a b c)) (ant (wave a b c)) := by
    funext p;rw [triple_physical i hi];unfold combine;grind
  rw [h,read3_lin,cyc_wave,ant_wave,read3_wave,read3_wave];grind

theorem pair_second :
    read3 n ds u v w (pair4 i (pair4 i (wave a b c)))=
      5*amp n ds u v w a b c-4*amp n ds u v w b a c := by
  have h:pair4 i (pair4 i (wave a b c))=combine 5 (-4) (wave a b c) (swap (wave a b c)) := by
    funext p;rw [pair_squared i hi];unfold combine;grind
  rw [h,read3_lin,swap_wave,read3_wave,read3_wave];grind

theorem triple_second :
    read3 n ds u v w (triple8 i (triple8 i (wave a b c)))=
      4*(2*amp n ds u v w a b c-amp n ds u v w c a b-amp n ds u v w b c a) := by
  have h:triple8 i (triple8 i (wave a b c))=
      combine 8 (-4) (wave a b c) (combine 1 1 (cyc (wave a b c)) (ant (wave a b c))) := by
    funext p;rw [triple_squared i hi];unfold combine;grind
  rw [h,read3_lin,read3_lin,cyc_wave,ant_wave,read3_wave,read3_wave,read3_wave];grind

#print axioms entry_relabel
#print axioms triple_first
#print axioms triple_second
end LQG.Geometry.GeneralGeometricMoments
