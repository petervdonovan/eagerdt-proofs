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

def ϕ' (ϕ: L →ᴸ L'): L →ᴸ L'.Dup := {
  onFunction _ f := Sum.inl (ϕ.onFunction f)
  onRelation _ R := Sum.inl (ϕ.onRelation R)
}

theorem equisatisfiability (Γ: L'.Theory) (ϕ: L →ᴸ L'):
  (∃ struct: L'.Dup.Structure M,
    struct.containsTermModel (ϕ' ϕ) ∧ struct ⊨ (ϕ' (FirstOrder.Language.LHom.id L')).onTheory Γ) ↔
  (∃ struct: L'.Structure M,
    struct.containsTermModel ϕ ∧ struct ⊨ Γ)
  := sorry

end R5_0_Embed
