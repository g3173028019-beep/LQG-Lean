import LQG.Kinematics.RepairQSDHistoryGraphNorm
/-! The exact original finite-core support of the recoupled history
representation, without any bound on total numbers of graph histories. -/
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
variable {Hist:Type*} (cut:Hist→Cut)

theorem finiteCore_coord (u:finiteCore cut) (i:Index cut) :
    (u:Space cut) i=(finiteBasis cut).repr u i := by
  classical
  let A: finiteCore cut→ₗ[ℂ]ℂ := (lp.evalₗ (p:=2) (E:=fun _ : Index cut => ℂ) i).comp (finiteCore cut).subtype
  let B: finiteCore cut→ₗ[ℂ]ℂ := (Finsupp.lapply i).comp (finiteBasis cut).repr.toLinearMap
  have hh : A=B := by
    apply (finiteBasis cut).ext
    intro j
    change ((finiteBasis cut j:finiteCore cut):Space cut) i =
      (finiteBasis cut).repr (finiteBasis cut j) i
    rw [finiteBasis_coe,Module.Basis.repr_self]
    have hb := (b cut).repr_self j
    change b cut j=lp.single 2 j 1 at hb
    rw [hb,lp.single_apply,Finsupp.single_apply]
    split_ifs <;> simp_all
  exact DFunLike.congr_fun hh u

def historySupport [DecidableEq Hist] (u:finiteCore cut) : Finset Hist :=
  ((finiteBasis cut).repr u).support.image Sigma.fst

theorem historySupport_zero [DecidableEq Hist] (u:finiteCore cut) (i:Hist)
    (hi:i∉historySupport cut u) : historyVector cut (u:Space cut) i=0 := by
  apply WithLp.ofLp_injective
  funext k
  change (u:Space cut) ⟨i,k⟩=0
  rw [finiteCore_coord]
  apply Finsupp.notMem_support_iff.mp
  intro h
  exact hi (Finset.mem_image.mpr ⟨⟨i,k⟩,h,rfl⟩)

theorem historySupport_grade [DecidableEq Hist] (grade:Hist→ℕ) (N:ℕ)
    (u:finiteCore cut) (hu:gradeSupported cut grade N u) :
    ∀ i∈historySupport cut u,grade i≤N := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  by_contra! h
  have hz := hu a h
  rw [finiteCore_coord] at hz
  exact (Finsupp.mem_support_iff.mp ha) hz

#print axioms finiteCore_coord
#print axioms historySupport_zero
#print axioms historySupport_grade
end LQG.Kinematics.HeronPhysicalBand
