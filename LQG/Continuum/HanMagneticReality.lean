import LQG.Continuum.OrientedHanCompression
import LQG.SpinFoam.MagneticWeylReflection
import LQG.Geometry.SpinDual
/-! The physical oriented compressed Lorentzian operator has a real
(integer spin) or quaternionic (half spin) structure. Compact factors and
the genuine magnetic boost coefficients share *one* intertwiner, at every
rapidity and shift. This concerns closed traces, not unsigned local weights. -/
noncomputable section
open Complex Matrix Finset
open scoped ComplexConjugate
namespace LQG.Continuum.HanPolar
open LQG.Geometry.SpinDual Lightlike.SU2 LQG.SpinFoam LQG.SpinFoam.Magnetic
open LQG.SpinFoam.Edge LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.SpinFoam.LightlikePort
abbrev MSpin(n:ℕ):=Matrix (MagIx n) (MagIx n) ℂ
def realStructure {n:ℕ}(P:MSpin n):Prop:=P*convertDual n=convertDual n*P.map conj
theorem magnetic_dual_support {n:ℕ}(i j:MagIx n)(h:n-i.val≠j.val):convertDual n i j=0:=by
  let a:Fin 2→ℂ:=![2,1]
  let b:Fin 2→ℂ:=![1,2]
  have e:diagonal a*epsilon=epsilon*diagonal b:=by
    ext u v;fin_cases u <;> fin_cases v <;>norm_num [a,b,epsilon,diagonal_mul,mul_diagonal]
  have p:spinMat n (diagonal a)*convertDual n=convertDual n*spinMat n (diagonal b):=by
    simp only [convertDual,←spinMat_mul,e]
  rw [spinMat_diagonal,spinMat_diagonal] at p
  have v:=congrFun (congrFun p i) j
  have h2:(2:ℂ)^(n-i.val)*convertDual n i j=convertDual n i j*(2:ℂ)^j.val:=by
    simpa [a,b,diagonal_mul,mul_diagonal] using v
  by_contra nz
  rw [mul_comm (convertDual n i j)] at h2
  have eq:=mul_right_cancel₀ nz h2
  have er:(2:ℝ)^(n-i.val)=(2:ℝ)^j.val:=by exact_mod_cast eq
  exact h ((_root_.pow_right_strictMono₀ (by norm_num:1<(2:ℝ))).injective er)
theorem boost_real_structure (g r:ℝ)(n:ℕ):realStructure (boostMatrix g r n):=by
  unfold realStructure boostMatrix
  ext i j
  rw [diagonal_mul,Matrix.diagonal_map (map_zero (starRingEnd ℂ)),mul_diagonal]
  by_cases h:n-j.val=i.val
  · have E:=conjugate_magnetic_weights g r (n:=n) (k:=j.val) (Nat.lt_succ_iff.mp j.isLt)
    rw [h] at E;rw [E,mul_comm]
  · have N:=magnetic_dual_support i j (by have:=i.isLt;have:=j.isLt;omega)
    simp [N]
theorem compact_structure (n:ℕ)(u:SU2):realStructure (Spin.D n u):=arbitrary_dual n u
theorem multiply_structure {n:ℕ}{T S:MSpin n}(h:realStructure T)(k:realStructure S):
 realStructure (T*S):=by
  unfold realStructure at *
  simp only [Matrix.map_mul,Matrix.mul_assoc,k,←Matrix.mul_assoc T,h,Matrix.mul_assoc]
theorem phi_real_structure (g:ℝ)(n:ℕ)(G:Frame):realStructure (phi g n G):=by
  obtain ⟨u,v,r,K⟩:=exists_cartan G
  rw [cartan_bridge] at K
  have e:G=embed u*cartanFrame (2*(r/2))*embed v:=by simpa only [show 2*(r/2)=r by ring] using K
  rw [oriented_kak _ _ _ _ _ _ e]
  exact multiply_structure (multiply_structure (compact_structure _ _) (boost_real_structure (BoostJet.rhoHan g n/n) (r/2) n)) (compact_structure _ _)
theorem closed_trace_real {n:ℕ}{T:MSpin n}(h:realStructure T):conj T.trace=T.trace:=by
  have p:convertDual n*T.map conj*(convertDual n)ᴴ=T:=by
    rw [←h,Matrix.mul_assoc,dual_unitary_right,Matrix.mul_one]
  have z:=congrArg Matrix.trace p
  rw [Matrix.trace_mul_cycle,(show (convertDual n)ᴴ*convertDual n=1 from dual_unitary_left _),Matrix.one_mul] at z
  simpa [Matrix.trace,Matrix.diag,Matrix.map_apply] using z
#print axioms magnetic_dual_support
#print axioms phi_real_structure
#print axioms closed_trace_real
end LQG.Continuum.HanPolar

