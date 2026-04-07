import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

namespace R5_0_Embed

variable {L L' : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Theory)
variable {M: Type w}

theorem equisatisfiability (Γ: L'.Theory) (ϕ: (QF_DT.Language L) →ᴸ L'):
  (∃ struct: L'.Dup.Structure M,
    struct.containsDatatypes (FirstOrder.Language.Dup.lift ϕ)
    ∧ struct ⊨ (FirstOrder.Language.Dup.lift (FirstOrder.Language.LHom.id L')).onTheory Γ) ↔
  (∃ struct: L'.Structure M,
    struct.containsDatatypes ϕ ∧ struct ⊨ Γ)
  := sorry

end R5_0_Embed
