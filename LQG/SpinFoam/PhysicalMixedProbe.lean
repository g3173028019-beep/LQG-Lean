import LQG.SpinFoam.SharedNodeCharts

/-! Measure the genuine imaginary logarithmic CP¹ derivative of the
physical wedge on moving group matrices. Its variation is invariant
under first-jet contact of the two frame curves (the probe is transported
too, not held artificially fixed in the two local spin frames). -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Filter
open scoped Topology
noncomputable section

def observed(F G:ℝ→Mat2)(P:Frame)(w η:ℂ)(t s:ℝ):Ends:=
  (act (F t) (sharedRay P w η t s),act (G t) (sharedRay P w η t s))
def physicalTest(K:Ends→ℂ)(F G:ℝ→Mat2)(P:Frame)(w η:ℂ)(t:ℝ):ℝ:=
  ((deriv (fun s=>K (observed F G P w η t s)) 0)/K (observed F G P w η t 0)).im

theorem spin_slope(z v:Spinor):HasDerivAt (spinLine z v) v 0:=by
  have T:=Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))
  have row(a b:ℂ):HasDerivAt (fun t:ℝ=>a+(t:ℂ)*b) b 0:=by simpa using! (T.mul_const b).const_add a
  exact (row z.1 v.1).prodMk (row z.2 v.2)
theorem act_line (M:Mat2)(z v:Spinor)(s:ℝ):act M (spinLine z v s)=spinLine (act M z) (act M v) s:=by
  apply Prod.ext <;> simp [act,spinLine] <;>ring
theorem observed_zero(F G:ℝ→Mat2)(P:Frame)(w η:ℂ)(t:ℝ):
    observed F G P w η t 0=endPath F G (cutRay P w) t:=by simp [observed,ray_split,endPath]

theorem observed_slope(F G:ℝ→Mat2)(P:Frame)(w η:ℂ)(t:ℝ):
  HasDerivAt (observed F G P w η t) (endPath F G (fun _=>cutProbe P η) t) 0:=by
  have eq:observed F G P w η t=(fun s=>(spinLine (act (F t) (cutRay P w t)) (act (F t) (cutProbe P η)) s,
      spinLine (act (G t) (cutRay P w t)) (act (G t) (cutProbe P η)) s)):=by
    funext s;rw [observed,ray_split,act_line,act_line]
  rw [eq];exact (spin_slope _ _).prodMk (spin_slope _ _)

theorem point_probe {K:Ends→ℂ}(F G:ℝ→Mat2)(P:Frame)(w η:ℂ)(t:ℝ)
    (D:DifferentiableAt ℝ K (endPath F G (cutRay P w) t)):
  physicalTest K F G P w η t=movingProbe K (endPath F G (cutRay P w) t,endPath F G (fun _=>cutProbe P η) t):=by
  have h:DifferentiableAt ℝ K (observed F G P w η t 0):=by rw [observed_zero];exact D
  have v:=h.hasFDerivAt.comp_hasDerivAt 0 (observed_slope F G P w η t)
  unfold physicalTest movingProbe
  change ((deriv (K ∘ observed F G P w η t) 0)/_).im=_
  rw [v.deriv,observed_zero]

theorem probe_transfer {K:Ends→ℂ}{F G F' G':ℝ→Mat2}(f:MatrixMatch F F')(g:MatrixMatch G G')
    (P:Frame)(w η:ℂ)(D:ContDiffAt ℝ 2 K (endPath F G (cutRay P w) 0))(nz:K (endPath F G (cutRay P w) 0)≠0):
  deriv (physicalTest K F G P w η) 0=deriv (physicalTest K F' G' P w η) 0:=by
  let z:=cutRay P w;let r:=fun _:ℝ=>cutProbe P η
  have M:=ends_match f g (cut_smooth P w) (cut_tangent P w)
  have N:=ends_match f g (contDiff_const (c:=cutProbe P η)) (hasDerivAt_const 0 (cutProbe P η))
  have d:ContDiffAt ℝ 2 K (endPath F' G' z 0):=M.same ▸ D
  have l:physicalTest K F G P w η =ᶠ[𝓝 0] (fun t=>movingProbe K (endPath F G z t,endPath F G r t)):=by
    filter_upwards [M.left.continuousAt.tendsto.eventually (D.eventually (by decide))] with t ht
    exact point_probe _ _ _ _ _ _ (ht.differentiableAt (by decide))
  have k:physicalTest K F' G' P w η =ᶠ[𝓝 0] (fun t=>movingProbe K (endPath F' G' z t,endPath F' G' r t)):=by
    filter_upwards [M.right.continuousAt.tendsto.eventually (d.eventually (by decide))] with t ht
    exact point_probe _ _ _ _ _ _ (ht.differentiableAt (by decide))
  exact l.deriv_eq.trans ((moving_probe_contact M N D nz).trans k.deriv_eq.symm)

#print axioms point_probe
#print axioms probe_transfer
end
end LQG.SpinFoam.GroupHessian
