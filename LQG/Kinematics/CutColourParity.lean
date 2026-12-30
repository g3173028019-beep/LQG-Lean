import LQG.Kinematics.CentralSurfacePeriod
import LQG.Kinematics.InvariantSpinBasis
/-! SU(2) centre and the actual Gauss Hilbert space: a colour sector with
odd total twice-spin crossing *any* vertex partition has zero orthogonal
projection. Incoming, outgoing and self-loop edges are all included. The
criterion does not assert sufficiency of even parity for nonzero multiplicity. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.Cut
open MeasureTheory Finset PW Block PL.Surface
open scoped InnerProductSpace
variable {V E : Type*} [Fintype V] [Fintype E]
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false

theorem central_D (n:ℕ) : D n centre=(-1:ℂ)^n • (1:Matrix (I n) (I n) ℂ) := by
  have eq : centre=Lightlike.SU2.negOne := Subtype.ext (centre_val.trans Lightlike.SU2.negOne_coe.symm)
  rw [eq]; exact Lightlike.SU2.spinMat_negOne

theorem coeff_centre (s:Label) (u:SU2) : coefficient s (centre*u)=(-1:ℂ)^s.twiceJ*coefficient s u := by
  simp [coefficient,Dmul,central_D,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
def partition (Γ:Graph V E) (b:V→Bool) : Finset E := univ.filter (fun e=> b (Γ.source e) ≠ b (Γ.target e))
def charge (b:V→Bool) (v:V) : SU2 := if b v then centre else 1

theorem edge (Γ:Graph V E) (b:V→Bool) (a:E→SU2) (e:E) :
    Γ.gauge (charge b) a e = if e∈partition Γ b then centre*a e else a e := by
  cases s:b (Γ.source e) <;> cases t:b (Γ.target e) <;>
    simp [Graph.gauge,charge,partition,s,t,centre_inv,centre_comm (a e),mul_assoc,centre_sq]

def degree (Γ:Graph V E) (b:V→Bool) (n:E→ℕ) := ∑ e ∈ partition Γ b,n e

theorem raw (Γ:Graph V E) (b:V→Bool) (s:E→Label) (a:E→SU2) :
    tensorCoefficient s (Γ.gauge (charge b) a)=(-1:ℂ)^(degree Γ b (fun e=>(s e).twiceJ))*tensorCoefficient s a := by
  have atEdge (e:E) : coefficient (s e) (Γ.gauge (charge b) a e)=
        (if e∈partition Γ b then (-1:ℂ)^(s e).twiceJ else 1)*coefficient (s e) (a e) := by
    rw [edge]; split_ifs <;> simp [coeff_centre]
  simp only [tensorCoefficient,atEdge,prod_mul_distrib,Fintype.prod_ite_mem,prod_pow_eq_pow_sum,degree]

theorem state_response (Γ:Graph V E) (b:V→Bool) (s:E→Label) :
    Γ.gaugeL2 (charge b) (state E s)=(-1:ℂ)^(degree Γ b (fun e=>(s e).twiceJ)) • state E s := by
  let c:ℂ := (-1:ℂ)^(degree Γ b (fun e=>(s e).twiceJ))
  have h : Γ.orbit (graphCoefficient E s) (charge b)=c • graphCoefficient E s := by
    ext a; exact raw Γ b s a
  change Γ.gaugeL2 _ (scale E s • embed _) = c • (scale E s • embed _)
  rw [map_smul,Γ.gaugeL2_embed,h,map_smul,smul_comm]

theorem odd_projection (Γ:Graph V E) (b:V→Bool) (n:E→ℕ) (hn:Odd (degree Γ b n)) (p:Indices n) :
    projected Γ n p=0 := by
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
  intro u hu
  let U:=Γ.gaugeL2 (charge b)
  have act : U (mode n p)=-(mode n p) := by
    simpa only [U,mode,labels,hn.neg_one_pow,neg_one_smul] using state_response Γ b (labels n p)
  have eq := U.inner_map_map u (mode n p)
  rw [act,show U u=u from hu (charge b),inner_neg_right] at eq
  linear_combination -eq/2

theorem odd_sector (Γ:Graph V E) (b:V→Bool) (n:E→ℕ) (hn:Odd (degree Γ b n)) :
    sector Γ n=⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr; rintro _ ⟨p,rfl⟩
  rw [odd_projection Γ b n hn]; exact zero_mem _

theorem physical_even (Γ:Graph V E) (b:V→Bool) (i:Index Γ) : Even (degree Γ b i.1) := by
  by_contra hn
  have odd := Nat.not_even_iff_odd.mp hn
  have zero := odd_sector Γ b i.1 odd
  have hi := i.2.isLt
  change i.2.val < Module.finrank ℂ (sector Γ i.1) at hi
  have rankZero : Module.finrank ℂ (sector Γ i.1)=0 := by rw [zero,finrank_bot]
  omega

#print axioms raw
#print axioms odd_sector
#print axioms physical_even
end LQG.Kinematics.Graph.Spin.Cut
