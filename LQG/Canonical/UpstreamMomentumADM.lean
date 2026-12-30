/-
Copyright 2026 The Lightlike contributors. SPDX-License-Identifier: Apache-2.0.
Selective transfer of momentumDivergence from LightLikeProject/lightlike v0.3.0,
943fc92b27b97bf6ec0eee15532bb900c412a3f6, Lightlike/Canonical/ADM.lean (L118).
See notes/lane-canonical.md for full license and provenance. Local change:
namespaced alongside the actual earlier transfer, narrow import for Lean 4.37.1.
-/
import LQG.Canonical.UpstreamMetricADM

namespace LQG.Canonical.Vendor.Lightlike.Canonical
noncomputable section
variable {d : ℕ}
/-- Contravariant divergence for a symmetric rank-two density of weight +1. -/
def momentumDivergence (h π : TensorField d) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  ∑ k, Lightlike.pd k (fun y => π y i k) x + ∑ k, ∑ l, Lightlike.christoffel h i k l x * π x k l
end
end LQG.Canonical.Vendor.Lightlike.Canonical
