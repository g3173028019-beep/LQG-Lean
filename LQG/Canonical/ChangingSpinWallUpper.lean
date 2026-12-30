import LQG.Canonical.ChangingSpinWallWard
/-! The apparent real-axis resonance of the spin wall cannot move into
the upper half-plane. A quantitative Ward inequality suffices everywhere,
including outside the disk in which we have uniform boundary control. -/
namespace LQG.Canonical.WallTransfer
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem wall_numerator_pos (x y a l:R)(hp:0<l)(W:y*(a^2+l^2)≤l):
    0<dre x y a l*l+dim x y a l*a:=by
  have eq:dre x y a l*l+dim x y a l*a=16*l-15*y*(a^2+l^2):=by unfold dre dim;grind
  rw [eq];grind

theorem upper_no_pole (x y a l:R)(hp:0<l)(W:y*(a^2+l^2)≤l):
    0<modD x y a l:=by
  have h:=wall_numerator_pos x y a l hp W
  have rpos:0≤(dre x y a l)^2:=OrderedRing.sq_nonneg
  have ipos:0≤(dim x y a l)^2:=OrderedRing.sq_nonneg
  dsimp only [modD]
  apply Classical.byContradiction;intro h0
  have e:(dre x y a l)^2=0:=by grind
  have f:(dim x y a l)^2=0:=by grind
  have d:dre x y a l=0:=by grind
  have i:dim x y a l=0:=by grind
  rw [d,i] at h;grind

/-- The two real coordinates of m/(16−15tm); signs are for (z−H)⁻¹. -/
def wallPoint(x y a l:R):ConeHP.Point R:=
  ⟨(dre x y a l*a-dim x y a l*l)*(modD x y a l)⁻¹,
    (dre x y a l*l+dim x y a l*a)*(modD x y a l)⁻¹⟩

theorem wallPoint_satisfies (x y a l:R)(hp:0<l)(W:y*(a^2+l^2)≤l):
    let v:=wallPoint x y a l
    dre x y a l*v.re+dim x y a l*v.loss=a ∧
    dre x y a l*v.loss-dim x y a l*v.re=l:=by
  have nz:modD x y a l≠0:=Preorder.ne_of_gt (upper_no_pole x y a l hp W)
  have unit:=Field.mul_inv_cancel nz
  dsimp only [wallPoint]
  constructor
  · calc
      _=a*(modD x y a l*(modD x y a l)⁻¹):=by dsimp only [modD];grind
      _=a:=by rw [unit];grind
  · calc
      _=l*(modD x y a l*(modD x y a l)⁻¹):=by dsimp only [modD];grind
      _=l:=by rw [unit];grind

theorem wallPoint_ward (x y a l:R)(ypos:0≤y)(hp:0<l)(W:y*(a^2+l^2)≤l):
    let v:=wallPoint x y a l
    0<v.loss ∧ y*(v.re^2+v.loss^2)≤v.loss:=by
  let v:=wallPoint x y a l
  obtain ⟨r,i⟩:=wallPoint_satisfies x y a l hp W
  have p:=upper_no_pole x y a l hp W
  have U:=off_root_transport x y a l v.re v.loss r i
  have lower:0≤16*(l-y*(a^2+l^2)):=by grind
  have nc:=loss_compare x y a l v.re v.loss ypos W r i
  change 0<v.loss ∧ y*(v.re^2+v.loss^2)≤v.loss
  constructor
  · apply Classical.byContradiction;intro hn
    have hn':v.loss≤0:=by grind
    have z:=OrderedRing.mul_le_mul_of_nonneg_left hn' (Preorder.le_of_lt p)
    grind
  · apply Classical.byContradiction;intro hn
    have neg:v.loss-y*(v.re^2+v.loss^2)<0:=by grind
    have bad:=OrderedRing.mul_lt_mul_of_pos_left neg p
    grind

#print axioms upper_no_pole
#print axioms wallPoint_satisfies
#print axioms wallPoint_ward
end LQG.Canonical.WallTransfer
