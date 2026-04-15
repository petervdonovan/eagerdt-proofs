import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.Freeness

namespace R6_3_Acyclicality

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Dup.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L.Dup.Anf)
variable {M: Type w}

-- These need to be the constants that the input query "says something about" that are the roots from which we instantiate the acyclicality axioms. Not made precise yet.
def relevantConstants (Γ: L.Dup.Anf.Theory): Set L.GroundTerm := sorry

def rewriteSentence (γ: L.Dup.Anf.Sentence): L.Dup.Anf.Theory := sorry

def rewrite (Γ: L.Dup.Anf.Theory) := ⋃ γ ∈ Γ, rewriteSentence γ

theorem equisatisfiabilityForFiniteAcyclicality (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L.Dup.Anf):
  (∃ struct: L.Dup.Anf.Structure M,
    Freeness.acyclicToDepthK (relevantConstants Γ) struct ∧ struct ⊨ Γ) ↔
  (∃ struct: L.Dup.Anf.Structure M,
    Freeness.infinitelyAcyclic struct ∧ struct ⊨ Γ)
  := sorry

theorem equisatisfiabilityForRewrite (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L.Dup.Anf):
  (∃ struct: L.Dup.Anf.Structure M,
    struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Dup.Anf.Structure M,
    Freeness.acyclicToDepthK (relevantConstants Γ) struct ∧ struct ⊨ Γ)
  := sorry

end R6_3_Acyclicality
