import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.Freeness

namespace R6_2_2_Reduct

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Dup.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L.Dup.Anf)
variable {M: Type w}

def rewriteSentence (γ: L.Dup.Anf.Sentence): L.Anf.Theory := sorry

def rewrite (Γ: L.Dup.Anf.Theory) := ⋃ γ ∈ Γ, rewriteSentence γ

theorem equisatisfiabilityNoEmbedding (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L.Dup.Anf):
  (∃ struct: L.Dup.Anf.Structure M,
    Freeness.infinitelyAcyclic ϕ struct ∧ struct ⊨ Γ) ↔
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ ∧ Freeness.infinitelyAcyclic ϕ struct ∧ struct ⊨ Γ)
  := sorry

def reduct (struct: L.Dup.Anf.Structure M): L.Anf.Structure M := sorry

theorem equisatisfiabilityForReduct (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Anf.Structure M,
    Freeness.infinitelyAcyclic (ϕ |> FirstOrder.Language.Anf.lift) struct ∧ struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Dup.Anf.Structure M,
    Freeness.infinitelyAcyclic (ϕ |> FirstOrder.Language.Dup.lift |> FirstOrder.Language.Anf.lift) struct ∧ struct ⊨ Γ)
  := sorry

end R6_2_2_Reduct
