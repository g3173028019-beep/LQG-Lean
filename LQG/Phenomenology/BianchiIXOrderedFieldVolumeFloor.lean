import Std

/-! The exact physical diagonal IX volume-floor inequality, now stated
over an arbitrary linear ordered field (not just test Rat values).
The original Hamiltonian supplies the constraint identity and S≤3. -/
namespace LQG.Phenomenology.BianchiIXOrderedFieldVolumeFloor
open Lean.Grind Std
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem product_one_sum_floor (x y z : R)
    (hx:0<x) (hy:0<y) (hz:0<z) (hprod:x*y*z=1) :
    3≤x+y+z := by
  have hs:=OrderedRing.sq_nonneg (a:=x-y)
  have hxy : 0≤(x+y)^2-4*x*y := by grind
  have hm:=OrderedRing.mul_nonneg (show 0≤z by grind) hxy
  have hfloor : 4≤z*(x+y)^2 := by grind
  by_cases h:3≤x+y+z
  · exact h
  · have hd : 0<3-z-(x+y) := by grind
    have hh : 0<3-z+x+y := by grind
    have hp:=OrderedRing.mul_pos hd hh
    have hdif : 0<(3-z)^2-(x+y)^2 := by grind
    have hp2:=OrderedRing.mul_pos hz hdif
    have hf : 4<z*(3-z)^2 := by grind
    have hs2:=OrderedRing.sq_nonneg (a:=z-1)
    have h4:0≤4-z := by grind
    have hp3:=OrderedRing.mul_nonneg hs2 h4
    have hb : z*(3-z)^2≤4 := by grind
    grind

def schur (x y z : R) : R :=
    (x+y+z)^3+9*x*y*z-4*(x+y+z)*(x*y+x*z+y*z)

theorem schur_ordered (x y z : R)
    (hz:0≤z) (hzy:z≤y) (hyx:y≤x) : 0≤schur x y z := by
  have hs := OrderedRing.sq_nonneg (a:=x-y)
  have hsum : 0≤x+y-z := by grind
  have h1:=OrderedRing.mul_nonneg hs hsum
  have h2 := OrderedRing.mul_nonneg
      (OrderedRing.mul_nonneg hz (show 0≤x-z by grind)) (show 0≤y-z by grind)
  have he : schur x y z =
      (x-y)^2*(x+y-z)+z*(x-z)*(y-z) := by
    unfold schur
    grind
  rw [he]
  grind

theorem schur_nonnegative (x y z : R)
    (hx:0≤x) (hy:0≤y) (hz:0≤z) : 0≤schur x y z := by
  by_cases hxy:x≤y
  · by_cases hyz:y≤z
    · have h:=schur_ordered z y x hx hxy hyz
      unfold schur at *
      grind
    · by_cases hxz:x≤z
      · have h:=schur_ordered y z x hx hxz (show z≤y by grind)
        unfold schur at *
        grind
      · have h:=schur_ordered y x z hz (show z≤x by grind) hxy
        unfold schur at *
        grind
  · by_cases hxz:x≤z
    · have h:=schur_ordered z x y hy (show y≤x by grind) hxz
      unfold schur at *
      grind
    · by_cases hyz:y≤z
      · have h:=schur_ordered x z y hy hyz (show z≤x by grind)
        unfold schur at *
        grind
      · have h:=schur_ordered x y z hz (show z≤y by grind) (show y≤x by grind)
        unfold schur at *
        grind

def ixPotential (x y z : R) : R :=
    x*x+y*y+z*z-2*(x*y+x*z+y*z)

theorem sharp_ix_shape_floor (x y z : R)
    (hx:0<x) (hy:0<y) (hz:0<z) (hprod:x*y*z=1) :
    -3≤ixPotential x y z := by
  let p:=x+y+z
  let q:=x*y+x*z+y*z
  have hp:3≤p := product_one_sum_floor x y z hx hy hz hprod
  have hs:=schur_nonnegative x y z (show 0≤x by grind) (show 0≤y by grind)
    (show 0≤z by grind)
  have hs' : 0≤p^3+9-4*p*q := by
    unfold p q
    unfold schur at hs
    grind
  have he : ixPotential x y z=p*p-4*q := by
    unfold ixPotential p q
    grind
  rw [he]
  by_cases hh : -(3:R)≤p*p-4*q
  · exact hh
  · have hd : 0< -3-(p*p-4*q) := by grind
    have hpos:0<p := by grind
    have hmul:=OrderedRing.mul_pos hpos hd
    grind

/-- In every ordered field, the exact original Bianchi IX effective
constraint and physical nonnegative scales imply the true volume bound.
No numerical comparison or assumption of the potential inequality:
it is derived above for all unimodular positive shape triples. -/
theorem physical_constraint_volume_bound
    (x y z a mu kap P S : R)
    (hx:0<x) (hy:0<y) (hz:0<z) (hp:x*y*z=1)
    (ha:0<a) (hm:0<mu) (hS:S≤3)
    (hC:a^6*S=kap*mu^2*P^2/2+mu^2*a^4*ixPotential x y z/4) :
    kap*mu^2*P^2/2 ≤ 3*a^6+3*mu^2*a^4/4 := by
  have hpot:=sharp_ix_shape_floor x y z hx hy hz hp
  have h3:=OrderedRing.sq_nonneg (a:=a^3)
  have h6 : 0≤a^6 := by grind
  have hleft:=OrderedRing.mul_le_mul_of_nonneg_left hS h6
  have hmu:=OrderedRing.sq_nonneg (a:=mu)
  have h4s:=OrderedRing.sq_nonneg (a:=a^2)
  have h4 : 0≤a^4 := by grind
  have hn:=OrderedRing.mul_nonneg hmu h4
  have hweight : 0≤mu^2*a^4/4 := by
    have hq : 0≤(1/4:R) := by grind
    have hprod:=OrderedRing.mul_nonneg hn hq
    grind
  have hright:=OrderedRing.mul_le_mul_of_nonneg_left hpot hweight
  grind

theorem isotropic_attains_floor : ixPotential (1:R) 1 1= -3 := by
  unfold ixPotential
  grind

end LQG.Phenomenology.BianchiIXOrderedFieldVolumeFloor
#print axioms LQG.Phenomenology.BianchiIXOrderedFieldVolumeFloor.product_one_sum_floor
#print axioms LQG.Phenomenology.BianchiIXOrderedFieldVolumeFloor.sharp_ix_shape_floor
#print axioms LQG.Phenomenology.BianchiIXOrderedFieldVolumeFloor.physical_constraint_volume_bound
