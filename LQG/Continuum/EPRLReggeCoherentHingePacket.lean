import Init
namespace LQG.Continuum.EPRLReggeCoherentHingePacket
/-- Four unit vertices, one face factor, square-root band size,
    and inverse fourth-root normalization of a unit square-summable packet. -/
theorem unitPacketPower : 4*71-4-2+1=279 := by decide
theorem hardBandPower : 4*71-4-4=276 := by decide
theorem physicalFrequency (n : Nat) : n*n*n=n^3 := by
  simp [Nat.pow_succ]
end LQG.Continuum.EPRLReggeCoherentHingePacket
