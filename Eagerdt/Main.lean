import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

namespace Main

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : G.Term α)
variable (φ ψ : G.Formula α)
variable (Γ : G.Theory)
variable {M: Type w}

def rewrite (Γ: L.Theory): L.Theory := sorry

theorem equisatisfiability (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Structure M, struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Structure M, struct.containsDatatypes ϕ ∧ struct ⊨ Γ)
  := sorry

end Main
