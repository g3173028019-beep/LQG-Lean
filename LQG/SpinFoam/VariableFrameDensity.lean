import LQG.SpinFoam.PhysicalFaceReturn

/-! Joint measurability of the true chart integral with the relative frame
variable. Factoring through its two transported spinors prevents the two-row
matrix and the repeated denominators from being unfolded at every occurrence. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Laplace
noncomputable section

def spinorPairKernel (γ:ℝ)(n:ℕ)(ξ η:Spinor)(s:Spinor × Spinor):ℂ:=
  coherentKernel n (γ*((n:ℝ)/2)) s.1 s.2 ξ η/(↑(sizeSq s.1*sizeSq s.2):ℂ)

theorem pair_kernel_meas (γ:ℝ)(n:ℕ)(ξ η:Spinor):Measurable (spinorPairKernel γ n ξ η):=by
  unfold spinorPairKernel coherentKernel angular sizeSq herm antipode;fun_prop

/-- Reuse the already measured actual two-frame edge of a gauge-fixed simplex.
This specialization does not insert the remaining nine face factors. -/
theorem relative_kernel_meas (γ:ℝ)(n:ℕ)(ξ η:Spinor)(hx:sizeSq ξ=1)(hy:sizeSq η=1):Measurable (fun G:Frame=>physicalFace γ n 1 G ξ η):=by
  let D:Boundary:=⟨fun _=>n,fun _=>ξ,fun _=>η,fun _=>hx,fun _=>hy⟩
  let frames(G:Frame)(i:Fin 4):Frame:=if i=0 then 1 else G
  have c:Continuous frames:=by
    apply continuous_pi;intro i;by_cases h:i=0
    · simp only [frames,h,↓reduceIte];exact continuous_const
    · simp only [frames,h,↓reduceIte];fun_prop
  have A(G:Frame):fixLast (frames G) (0:Fin 4).castSucc=1:=by rw [fixLast,Fin.lastCases_castSucc];simp [frames]
  have B(G:Frame):fixLast (frames G) (1:Fin 4).castSucc=G:=by rw [fixLast,Fin.lastCases_castSucc];simp [frames]
  have eval(G:Frame):propagator γ D (frames G) (Edge.leg 0)=physicalFace γ n 1 G ξ η:=by
    rw [←groupFace_fixed];unfold groupFace physicalFace
    change _*(∫z:ℂ,chartDensity γ n (fixLast (frames G) (0:Fin 4).castSucc) (fixLast (frames G) (1:Fin 4).castSucc) ξ η z)=_
    rw [A,B]
  simpa only [Function.comp_def,eval] using (propagator_measurable γ D (Edge.leg 0)).comp c.measurable
#print axioms relative_kernel_meas
end
end LQG.SpinFoam.Magnetic
