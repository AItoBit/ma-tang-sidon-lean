/-
Copyright 2026 The Open Problems Lab authors.
Licensed under Apache-2.0; see LICENSE in this directory.
Integration changes: module header, import paths and dependency packaging.
-/
module

public import SidonPaper.Vendor.HenningYeo.Claim5

@[expose] public section

/-!
# Structure of the hypergraphs `H₁₀`, `H₁₀'`: facts about the templates (by `decide`)
-/

namespace OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

/-- Valid parameters of the template. -/
def GValid (l : Fin 5) (a b : Fin 7) : Prop := a ∈ F7L l ∧ b ∈ F7L l ∧ a ≠ b

instance (l : Fin 5) (a b : Fin 7) : Decidable (GValid l a b) := by unfold GValid; infer_instance

/-! ### Template facts -/

end OpenProblemsLab.HY
