import LQG.SpinFoam.NormalGeometry

/-! Derive the Lorentzian area/volume input on a spacelike triangle. Take
adapted Minkowski coordinates (t,x,y,z) so the common face is in the xy
plane. Its edges need not be orthogonal, and the two other vertices have
arbitrary in-plane projections. No Regge area formula is assumed. -/
namespace LQG.SpinFoam.ReggeArea
open Matrix Benchmark
noncomputable section

structure FaceChart where
  u : ℝ × ℝ
  v : ℝ × ℝ
  c : Four
  d : Four

namespace FaceChart

def plane (v : ℝ × ℝ) : Four := (0,v.1,v.2,0)
def wedge (C : FaceChart) := C.u.1*C.v.2-C.u.2*C.v.1
def projectedNorm (c : Four) := c.2.2.2^2-c.1^2
def crossTZ (c d : Four) := c.1*d.2.2.2-c.2.2.2*d.1
def dualNormal (c : Four) : Four := (c.2.2.2,0,0,c.1)

theorem dual_is_normal (c : Four) (v : ℝ×ℝ) :
    mink (dualNormal c) c=0 ∧ mink (dualNormal c) (plane v)=0 ∧ mink (dualNormal c) (dualNormal c)= -projectedNorm c := by
  simp [mink,eu,dualNormal,plane,projectedNorm];constructor <;> ring

def gram₃ (C : FaceChart) (w : Four) : Matrix (Fin 3) (Fin 3) ℝ :=
  let e : Fin 3→Four := ![plane C.u,plane C.v,w]
  Matrix.of (fun i j => mink (e i) (e j))

theorem detGram₃ (C : FaceChart) (w : Four) : (gram₃ C w).det=(C.wedge)^2*projectedNorm w := by
  simp [gram₃,det_fin_three,mink,eu,plane,wedge,projectedNorm]
  ring

/-- Columns are the four actual edges in order x,y,t,z for the rows. -/
def edges₄ (C : FaceChart) : Matrix (Fin 2⊕Fin 2) (Fin 2⊕Fin 2) ℝ :=
  Matrix.fromBlocks !![C.u.1,C.v.1;C.u.2,C.v.2] !![C.c.2.1,C.d.2.1;C.c.2.2.1,C.d.2.2.1]
    0 !![C.c.1,C.d.1;C.c.2.2.2,C.d.2.2.2]

theorem detEdges₄ (C : FaceChart) : C.edges₄.det=C.wedge*crossTZ C.c C.d := by
  rw [edges₄,det_fromBlocks_zero₂₁];simp [det_fin_two_of,wedge,crossTZ];ring

def triArea (C : FaceChart) : ℝ := Real.sqrt (triangleSq (plane C.u) (plane C.v))
def tetraVolume (C : FaceChart) (v : Four) : ℝ := Real.sqrt (gram₃ C v).det/6
def fourVolume (C : FaceChart) : ℝ := |C.edges₄.det|/24

theorem area_value (C : FaceChart) : C.triArea=|C.wedge|/2 := by
  have h : triangleSq (plane C.u) (plane C.v)=(C.wedge/2)^2 := by
    unfold wedge triangleSq mink eu plane;ring_nf
  rw [triArea,h,Real.sqrt_sq_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]

theorem tetra_value (C : FaceChart) (w : Four) (_hw : 0<projectedNorm w) :
    C.tetraVolume w=|C.wedge| *Real.sqrt (projectedNorm w)/6 := by
  rw [tetraVolume,detGram₃,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

def coshTheta (c d : Four) : ℝ := |mink (dualNormal c) (dualNormal d)|/
    (Real.sqrt (projectedNorm c)*Real.sqrt (projectedNorm d))

theorem normal_minor (c d : Four) :
    mink (dualNormal c) (dualNormal d)^2-projectedNorm c*projectedNorm d=(crossTZ c d)^2 := by
  simp [mink,eu,dualNormal,projectedNorm,crossTZ];ring

theorem sinh_magn (c d : Four) (hc : 0<projectedNorm c) (hd : 0<projectedNorm d) :
    Real.sqrt (coshTheta c d^2-1)=|crossTZ c d|/(Real.sqrt (projectedNorm c)*Real.sqrt (projectedNorm d)) := by
  have hp := mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hd)
  have e : coshTheta c d^2-1=(crossTZ c d/(Real.sqrt (projectedNorm c)*Real.sqrt (projectedNorm d)))^2 := by
    unfold coshTheta
    rw [div_pow,div_pow,sq_abs,mul_pow,Real.sq_sqrt hc.le,Real.sq_sqrt hd.le]
    field_simp [hc.ne',hd.ne']
    linear_combination normal_minor c d
  rw [e,Real.sqrt_sq_eq_abs,abs_div,abs_of_pos hp]

/-- With nonzero four-volume, the actual area equals
(3/4) V(c) V(d) sinh Θ / V4. A product form also handles degenerate limits. -/
theorem volume_area_relation (C : FaceChart) (hc : 0<projectedNorm C.c) (hd : 0<projectedNorm C.d) :
    3*C.tetraVolume C.c*C.tetraVolume C.d*Real.sqrt (coshTheta C.c C.d^2-1)=4*C.fourVolume*C.triArea := by
  rw [tetra_value _ _ hc,tetra_value _ _ hd,sinh_magn _ _ hc hd,fourVolume,detEdges₄,abs_mul,area_value]
  field_simp [(Real.sqrt_pos.mpr hc).ne',(Real.sqrt_pos.mpr hd).ne']
  ring

#print axioms detGram₃
#print axioms volume_area_relation
end FaceChart
end
end LQG.SpinFoam.ReggeArea
