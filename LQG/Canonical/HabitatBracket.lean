import LQG.Canonical.HabitatDifference

/-! The two finite graph-move operators act on real AL Wilson packets,
not an abstract representation fabricated from the limiting bracket.
Their transposed commutator has a nonzero weak limit on vertex-smooth
covectors, even though each difference typically diverges in AL norm. -/
namespace LQG.Canonical.WilsonHabitat
open LQG.Kinematics.Graph.PL.Wilson
open Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

def cDiff (e:ℝ) (N:ℝ→ℝ) (f:ℕ→ℝ→ℂ) (n:ℕ) (z:ℝ) :=
    ((N z/e:ℝ):ℂ)*(f n (z+e)-f n z)
def complexify (f:ℕ→ℝ→ℝ) (n:ℕ) (z:ℝ) : ℂ :=f n z
def comm (e d:ℝ) (N M:ℝ→ℝ) : Packet →ₗ[ℂ] Packet :=
    (reg d M).comp (reg e N)-(reg e N).comp (reg d M)

theorem duality (e:ℝ) (N:ℝ→ℝ) (f:ℕ→ℝ→ℂ) (u:Packet) :
    dist f (reg e N u)= dist (cDiff e N f) u :=by
  have eq : (dist f).comp (reg e N)=dist (cDiff e N f) := by
    apply Finsupp.lhom_ext;rintro ⟨n,z⟩ b
    simp [dist,reg,ket,cDiff,smul_eq_mul,mul_assoc]
  exact LinearMap.congr_fun eq u

theorem dist_sub (f g:ℕ→ℝ→ℂ) (u:Packet) :
    dist f u-dist g u=dist (fun n z=>f n z-g n z) u :=by
  simp [dist,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]

theorem lower_real (e:ℝ) (N:ℝ→ℝ) (f:ℕ→ℝ→ℝ) :
    cDiff e N (complexify f)=complexify (fun n=>diff e N (f n)) :=by
  funext n z;simp [cDiff,diff,dq,complexify];ring

theorem comm_pair (f:ℕ→ℝ→ℝ) (N M:ℝ→ℝ) (e d:ℝ) (u:Packet) :
    dist (complexify f) (comm e d N M u)=
      dist (complexify (fun n z=>diff e N (diff d M (f n)) z-diff d M (diff e N (f n)) z)) u :=by
  simp only [comm,LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
  simp_rw [duality,lower_real]
  rw [dist_sub];apply congrArg (fun w=>dist w u);funext n z;exact (Complex.ofReal_sub _ _).symm

theorem weak_constraint (f:ℕ→ℝ→ℝ) (hf:∀n,ContDiff ℝ 1 (f n))
    (N M:ℝ→ℝ) (hn:ContDiff ℝ 1 N) (hm:ContDiff ℝ 1 M)
    {ι:Type*} {l:Filter ι} {e d:ι→ℝ} (he:Tendsto e l (𝓝 0)) (hd:Tendsto d l (𝓝 0))
    (en:∀ᶠ i in l,e i≠0) (dn:∀ᶠ i in l,d i≠0) (u:Packet) :
    Tendsto (fun i=>dist (complexify f) (comm (e i) (d i) N M u)) l
      (𝓝 (dist (complexify (fun n z=>lie N M z*deriv (f n) z)) u)) :=by
  simp_rw [comm_pair]
  simp only [dist,Finsupp.linearCombination_apply,Finsupp.sum,complexify,smul_eq_mul]
  apply tendsto_finsetSum u.support;intro i _
  exact ((Complex.continuous_ofReal.tendsto _).comp
    (distinct_regulator_limit hn.contDiffAt hm.contDiffAt (hf i.1).contDiffAt he hd en dn)).const_mul (u i)

theorem nonzero_test (e d:ℝ) (he:e≠0) (hd:d≠0) (n:ℕ) (z:ℝ) :
    dist (complexify (fun _ t=>t)) (comm e d (fun _=>1) id (ket n z))=1 :=by
  rw [comm_pair,distribution];simp only [complexify,two_steps,dq,id_eq];push_cast;field_simp;ring

#print axioms weak_constraint
#print axioms nonzero_test
end
end LQG.Canonical.WilsonHabitat
