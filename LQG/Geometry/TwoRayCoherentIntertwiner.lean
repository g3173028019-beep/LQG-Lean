import LQG.Geometry.HermitianSpinorCriterion
/-! A degenerate classical two-ray family is not covered by a noncollinear
three-dimensional Gaussian saddle. The all-spin answer is exact here:
when n copies on each of two rays occur, the probability is the nth power
of the squared spinor bracket divided by n+1. This distinguishes a
polynomially small antipodal norm from a generically exponential one. -/
namespace LQG.Geometry.TwoRayCoherentIntertwiner
open Lean.Grind
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.GeneralSpinorGaussNorm
open LQG.Geometry.AllHalfMagneticProjector LQG.Geometry.AllHalfMatchingResolution
open LQG.Geometry.AllHalfProjectorCoefficients
variable {R:Type} [CommRing R]
def copyBit (b:Bool) : BitPair := (b,b)
theorem double_bits (v:List Bool) :
    l (v.map copyBit)=v.count true ∧ occ (true,false) (v.map copyBit)=0 ∧
    occ (false,true) (v.map copyBit)=0 := by
  induction v with
  | nil => decide
  | cons h t ih => cases h <;> simp [l,occ,copyBit] at * <;> omega

def crossOnly (p q:Bool) : R := if p=q then 0 else 1
attribute [local instance] Ring.intCast
theorem unit_colors (n:Nat) (v:List Bool) :
    haf (crossOnly (R:=R)) n v=
      (if v.length=n+n ∧ v.count true=n then (fac n:R) else 0) := by
  have h:=basis_value (R:=R) n (v.map copyBit)
  simp only [haf_map,List.map_map,Function.comp_def] at h
  have cells:(fun p q=>bond (basis (copyBit p):Site R) (basis (copyBit q)))=crossOnly := by
    funext p q;cases p <;> cases q <;> rw [basis_bond] <;> rfl
  rw [cells,←entry_eq] at h
  have hd:=double_bits v
  have hb:balanced n (v.map copyBit) ↔ v.length=n+n ∧ v.count true=n := by
    simp only [balanced,left,right,List.length_map,hd.1,hd.2.1,hd.2.2,Nat.add_zero,and_self]
  by_cases hv:v.length=n+n ∧ v.count true=n
  · simp [entry,hb.mpr hv,hd.1,hv.2,diagonal] at h
    simp [hv,h]
  · have hnot:¬balanced n (v.map copyBit):=fun e=>hv (hb.mp e)
    simp [entry,hnot] at h
    simp [hv,h];grind

theorem sum_out_factor {A:Type} (v:List A) (f:A→R) (a:R) :
    (v.map (fun x=>a*f x)).sum=a*(v.map f).sum := by
  induction v with
  | nil => simp;grind
  | cons h t ih => simp [ih];grind

theorem haf_scale {A:Type} (n:Nat) (v:List A) (f:A→A→R) (a:R) :
    haf (fun p q=>a*f p q) n v=a^n*haf f n v := by
  induction n generalizing v with
  | zero => cases v <;> simp [haf] <;> grind
  | succ n ih =>
    cases v with
    | nil => simp [haf];grind
    | cons h t =>
      simp only [haf,ih]
      have he:(fun g:A×List A=>a*f h g.1*(a^n*haf f n g.2))=
        fun g=>a^(n+1)*(f h g.1*haf f n g.2) := by
        funext g;rw [Semiring.pow_succ];grind
      rw [he,sum_out_factor]

/-- Rank-one saturated coherent spin-j dipole overlap, including
off-diagonal complex packets. v may interleave labels arbitrarily. -/
theorem arbitrary_two_ray (n:Nat) (v:List Bool) (u w:Bool→Spinor R) :
    magneticElement n [] (v.map (fun b=>tensor (u b) (w b))) =
    if v.length=n+n ∧ v.count true=n then
      (fac n:R)*(bracket (u false) (u true)*bracket (w false) (w true))^n else 0 := by
  let a:=bracket (u false) (u true)*bracket (w false) (w true)
  have hb:(fun p q=>bracket (u p) (u q)*bracket (w p) (w q)) =
      fun p q=>a*crossOnly p q := by
    funext p q;cases p <;> cases q <;> simp [a,bracket,crossOnly] <;> grind
  have h:=arbitrary_spinor_element n (v.map (fun b=>(u b,w b)))
  simp only [List.map_map,Function.comp_def,haf_map] at h
  rw [hb,haf_scale,unit_colors] at h
  change _ = if _ then (fac n:R)*a^n else 0
  by_cases e:v.length=n+n ∧ v.count true=n <;> simp [e] at h ⊢ <;> grind

#print axioms unit_colors
#print axioms arbitrary_two_ray
end LQG.Geometry.TwoRayCoherentIntertwiner
