import LQG.Geometry.HanLiuActualNonuniformScalarAllModeEnergy

/-! Exact opposite-center probability covariance cancellation for
the actual positive massless scalar displacement ensemble. Only
the common scalar reference stress cancels; absolute vacuum
renormalization is not inferred. -/
namespace LQG.Geometry.HanLiuActualNonuniformRelativeScalarStress
open Lean.Grind

theorem oppositeMean (weight radius u : Rat) :
    weight/2*(radius*u)+weight/2*(-radius*u)=0 := by grind

theorem displacementCovariance (weight radius x y : Rat) :
    weight/2*(radius*x)*(radius*y)
      +weight/2*(-radius*x)*(-radius*y)=weight*radius^2*x*y := by grind

/-- A translated common scalar state retains its original
covariance except for the genuine opposite displacement term. -/
theorem relativeCovariance (base mx my weight dx dy : Rat) :
    weight/2*(base+mx*dy+my*dx+dx*dy)
      +weight/2*(base-mx*dy-my*dx+dx*dy)-weight*base
      =weight*dx*dy := by grind

theorem normalizedEnergyWeight (s total radius : Rat)
    (ht : total≠0) (hr : radius^2=total) :
    (s/total)*radius^2=s := by
  rw [hr]; grind

theorem sourceBilinearSplit (k x y g u v l even1 even2 : Rat) :
    (k*(x+y)^2+g*(u+v)^2+l*(even1+even2)^2)/2
    +(k*(x-y)^2+g*(u-v)^2+l*(even1-even2)^2)/2
    -(k*x^2+g*u^2+l*even1^2)
    =k*y^2+g*v^2+l*even2^2 := by grind

theorem actualCurrentSplit (p phi dp dphi : Rat) :
    ((p+dp)*(phi+dphi)+(p-dp)*(phi-dphi))/2-p*phi
    =dp*dphi := by grind

theorem scalarStressTailFinite
    (xs : List (Rat × Rat)) (K : Rat)
    (hb : ∀ z ∈ xs, -K*z.1≤z.2 ∧ z.2≤K*z.1) :
    -K*(xs.map Prod.fst).sum ≤ (xs.map Prod.snd).sum ∧
    (xs.map Prod.snd).sum ≤ K*(xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := hb a (by simp)
    have hh : ∀ z ∈ as, -K*z.1≤z.2 ∧ z.2≤K*z.1 := by
      intro z hz
      exact hb z (by simp [hz])
    obtain ⟨hl,hu⟩ := ih hh
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Stable positive covariance tails control signed differences
of stress readouts at every clock, including those not positive. -/
theorem signedCovarianceTail (a b tailA tailB K : Rat)
    (ha : -K*tailA≤a) (ha' : a≤K*tailA)
    (hb : -K*tailB≤b) (hb' : b≤K*tailB) :
    -K*(tailA+tailB)≤a-b ∧ a-b≤K*(tailA+tailB) := by grind

end LQG.Geometry.HanLiuActualNonuniformRelativeScalarStress
