import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

namespace R5_0_Embed

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : G.Term α)
variable (φ ψ : G.Formula α)
variable (Γ : G.Theory)
variable {M: Type w}

def lift_lhom (ϕ: (QF_DT.Language G) →ᴸ L) := (ϕ |> FirstOrder.Language.Dup.lift |> FirstOrder.Language.Anf.lift)

def lift_theory := (FirstOrder.Language.LHom.id L |> FirstOrder.Language.Dup.lift |> FirstOrder.Language.Anf.lift).onTheory

theorem equisatisfiability (Γ: L.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes (lift_lhom ϕ) ∧ struct ⊨ lift_theory Γ) ↔
  (∃ struct: L.Structure M,
    struct.containsDatatypes ϕ ∧ struct ⊨ Γ)
  := sorry

end R5_0_Embed
