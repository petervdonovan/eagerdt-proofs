import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

namespace R5_A_Constructors

variable {L L' : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Theory)
variable {M: Type w}

-- quantifier-free is only needed to guarantee we reach a normal form, not to guarantee equisatisfiability
def rewrite_sentence (γ: L.Anf.Sentence): L.Anf.Theory := sorry

theorem equisatisfiability (Γ: L'.Anf.Theory) (ϕ: L →ᴸ L'.Anf):
  (∃ struct: L'.Anf.Structure M,
    struct ⊨ ⋃ γ ∈ Γ, rewrite_sentence γ) ↔
  (∃ struct': L'.Anf.Structure M,
    struct'.containsTermModel ϕ ∧ struct' ⊨ Γ)
  := sorry

end R5_A_Constructors
