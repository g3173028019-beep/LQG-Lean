import LQG.Phenomenology.SolvableClockWDWPacketDomain

/-! # Exact triangle inequality for the two Wheeler–DeWitt wave packets
The log-momentum spread controls the change of the log-volume spread over
the physical unitary reflection. No narrow-band or semiclassical hypothesis.
Compare Kamiński–Pawłowski 1001.2663, §V.1 (not the extra weighted strong
lattice-to-WDW convergence result in their §V.2). -/
namespace LQG.Phenomenology.ClockReturn.WDW
open MeasureTheory Set Complex
open scoped ENNReal
noncomputable section

private theorem seminorm_major {μ:Measure Momentum}{A B L:Momentum→ℂ}
    (hB:MemLp B 2 μ)(hL:MemLp L 2 μ)
    (h:∀k,‖A k‖≤‖B k‖+2*‖L k‖):
    lpNorm A 2 μ≤lpNorm B 2 μ+2*lpNorm L 2 μ:=by
  let U:Momentum→ℝ:=fun k=>‖B k‖
  let V:Momentum→ℝ:=fun k=>2*‖L k‖
  have a:MemLp U 2 μ:=hB.norm
  have b:MemLp V 2 μ:=hL.norm.const_mul _
  calc lpNorm A 2 μ≤lpNorm (U+V) 2 μ:=lpNorm_mono_real (a.add b) h
       _≤lpNorm U 2 μ+lpNorm V 2 μ:=lpNorm_add_le a (by norm_num)
       _= _:=by
         have h2:lpNorm V 2 μ=2*lpNorm (fun k=>‖L k‖) 2 μ:=by
           simpa only [V,Nat.cast_ofNat] using lpNorm_fun_natCast_mul 2 (fun k=>‖L k‖) 2 μ
         rw [h2];dsimp [U];rw [lpNorm_norm hB.aestronglyMeasurable,lpNorm_norm hL.aestronglyMeasurable]

private theorem optimize {μ:Measure Momentum}{f q:ℝ→ℂ}{g l:ℝ→ℂ}{C:ℝ}
    (h:∀a b:ℝ,C≤cost μ f q a+2*cost μ g l b):
    C≤width μ f q+2*width μ g l:=by
  have e(b:ℝ):C-2*cost μ g l b≤width μ f q:=
    le_width (fun a=>by linarith [h a b])
  have t:(C-width μ f q)/2≤width μ g l:=le_width fun b=>by linarith [e b]
  linarith

theorem cosmic_recall {μ:Measure Momentum}{f:ℝ→ℂ}
    (hD:∀k:Momentum,DifferentiableAt ℝ f k.1)(hf:MemLp (restrictPacket f) 2 μ)
    (hQ:MemLp (restrictPacket (position f)) 2 μ)(hL:MemLp (restrictPacket (logRead f)) 2 μ):
    |width μ (scatter f) (position (scatter f))-width μ f (position f)|≤
       2*width μ f (logRead f):=by
  have ho:=scatter_packet_mem hf;have hO:=scatter_position_mem hD hf hQ hL
  have upper:width μ (scatter f) (position (scatter f))≤width μ f (position f)+2*width μ f (logRead f):=by
    apply optimize;intro a b
    apply (width_le _ _ _ (a+2*delayPhase (Real.exp b))).trans
    exact seminorm_major (residual_mem hf hQ a) (residual_mem hf hL b) fun k=>(centered_comparison (hD k) a b).1
  have lower:width μ f (position f)≤width μ (scatter f) (position (scatter f))+2*width μ f (logRead f):=by
    apply optimize;intro a b
    let s:=a-2*delayPhase (Real.exp b)
    apply (width_le _ _ _ s).trans
    apply seminorm_major (residual_mem ho hO a) (residual_mem hf hL b)
    intro k;have h:=(centered_comparison (hD k) s b).2
    rwa [show s+2*delayPhase (Real.exp b)=a by dsimp [s];ring] at h
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- For a normalized incident physical WDW packet, the norm in momentum dk
also equals that of the outgoing one. -/
theorem scatter_preserves_weight {μ:Measure Momentum}{f:ℝ→ℂ}(hf:MemLp (restrictPacket f) 2 μ):
    lpNorm (restrictPacket (scatter f)) 2 μ=lpNorm (restrictPacket f) 2 μ:=by
  rw [←lpNorm_norm (scatter_packet_mem hf).aestronglyMeasurable,←lpNorm_norm hf.aestronglyMeasurable]
  have h:(fun k:Momentum=>‖restrictPacket (scatter f) k‖)=fun k=>‖restrictPacket f k‖:=by
    funext k;simp [restrictPacket,scatter,reflect_unit]
  rw [h]

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.cosmic_recall
#print axioms LQG.Phenomenology.ClockReturn.WDW.scatter_preserves_weight
