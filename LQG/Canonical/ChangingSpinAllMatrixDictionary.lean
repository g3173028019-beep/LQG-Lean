import LQG.Canonical.ChangingSpinSweepFullLimit
import LQG.Canonical.ChangingSpinFullWordLimit
/-! Full original Hilbert-space word-to-word resolvent matrix at a fixed
positive imaginary frequency from one scalar bare Green input. Each pair
of words is finite; there is no projected uniform operator-norm claim.
This analytic tie needs the pinned Mathlib checkout. -/
namespace LQG.Canonical.ChangingSpinTree.WordCavity
noncomputable section
open Filter HilbertCavity InverseSweep
open scoped Topology InnerProductSpace

def sequences:SeqRules ℂ ℝ magn where
  tends f u:=Tendsto f atTop (𝓝 u)
  c:=fun _=>tendsto_const_nhds
  plus:=fun h k=>h.add k
  minus:=fun h k=>h.sub k
  times:=fun h k=>h.mul k
  inv:=fun nz h=>h.inv₀ nz
  later:=fun h=>h.comp (tendsto_atTop.2 fun b=>eventually_atTop.2 ⟨b,by intro n hn;omega⟩)
  separates:=by
    intro f u L h bound
    have lim:Tendsto (fun n=>L*‖f n‖) atTop (𝓝 (L*‖u‖)):=tendsto_const_nhds.mul h.norm
    have e:1≤L*‖u‖:=le_of_tendsto_of_tendsto' tendsto_const_nhds lim bound
    intro z;rw [z,norm_zero,mul_zero] at e;norm_num at e

private theorem initial (g x y:ℝ)(hy:0<y):
    Tendsto (fun n=>GG g x y n 1) atTop (𝓝 (HilbertWall.bare g x y hy)):=by
  let u:=SpineGreen.operator g x y hy (ket [])
  have lim:=fixed_word_limit g x y hy [] [] u (SpineGreen.operator_graph g x y hy (ket []))
  have succ:Tendsto (fun n=>GG g x y (n+1) 1) atTop (𝓝 (HilbertWall.bare g x y hy)):=
    lim.congr' (Eventually.of_forall (fun n=>(HilbertCavity.finite_identification g x y hy n).symm))
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp succ

def spinValue (g x y:ℝ)(hy:0<y):Nat→ℂ:=
  stationary (fun s=>ConeHP.upper L (shift g x s) y)
    (fun s=>ConeHP.kw L rates s true) (fun s=>ConeHP.kw L rates s false) (HilbertWall.bare g x y hy)

theorem actual_every_pair (g x y:ℝ)(hy:0<y)(n:ℕ)(p q:ConePencil.V n)(u:H)
    (hu:(u,spectralZ x y •u+ket (ConePencil.word p))∈ChangingSpinTree.G g):
    AllWordGreen.entry ShellRates.next complexHop (fun _ s=>spinValue g x y hy s) n 1 p q=
      -(u (ConePencil.word q)):=by
  let mat:=fun N=>G g x y (N+n) 1 (extend N p) (extend N q)
  have calculated:Tendsto mat atTop (𝓝 (AllWordGreen.entry ShellRates.next complexHop
      (fun _ s=>spinValue g x y hy s) n 1 p q)):=
    physical_entries magn sequences J L (shift g x) y hy norm_value magnitude_rates
      (by simp [magn]) (HilbertWall.bare g x y hy) (initial g x y hy) complexHop n 1 p q (by norm_num)
  have actual:=fixed_word_limit g x y hy (ConePencil.word p) (ConePencil.word q) u hu
  have along:Tendsto (fun N=>mat (N+1)) atTop (𝓝 (-(u (ConePencil.word q)))):=by
    have seq:=actual.comp (tendsto_atTop.2 fun b=>eventually_atTop.2 ⟨b,by intro k hk;show b≤k+n;omega⟩)
    apply seq.congr'
    apply Eventually.of_forall;intro k
    let s:ConePencil.V ((k+n)+1):=Nat.succ_add k n ▸ extend (k+1) p
    let t:ConePencil.V ((k+n)+1):=Nat.succ_add k n ▸ extend (k+1) q
    have ks:ConePencil.word s=ConePencil.word p:=by dsimp only [s];generalize_proofs h;cases h;exact extend_word _ _ _
    have kt:ConePencil.word t=ConePencil.word q:=by dsimp only [t];generalize_proofs h;cases h;exact extend_word _ _ _
    have e:=finite_identification g x y hy (k+n) s t
    rw [ks,kt] at e
    change _=G g x y ((k+1)+n) 1 (extend (k+1) p) (extend (k+1) q)
    rw [←e];dsimp only [s,t];generalize_proofs h;cases h;rfl
  have shift:=calculated.comp (tendsto_atTop.2 fun b=>eventually_atTop.2 ⟨b,by intro N hN;show b≤N+1;omega⟩)
  exact tendsto_nhds_unique shift along

#print axioms sequences
#print axioms actual_every_pair
end
end LQG.Canonical.ChangingSpinTree.WordCavity
