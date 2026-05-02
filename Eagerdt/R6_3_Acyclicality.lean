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
variable (Γ : L.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

-- These need to be the constants that the input query "says something about" that are the roots from which we instantiate the acyclicality axioms. Not made precise yet.
def relevantConstants (Γ: L.Anf.Theory): Set L.GroundTerm := sorry

def rewriteSentence (γ: L.Anf.Sentence): L.Anf.Theory := sorry

def rewrite (Γ: L.Anf.Theory) := ⋃ γ ∈ Γ, rewriteSentence γ

-- TODO: to prove these it will be necessary to add a "stably infinite" hypothesis
-- and reason about changing the carrier; strong equisatisfiability does not hold here.
theorem equisatisfiabilityForFiniteAcyclicality (Γ: L.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
      Freeness.acyclicToDepthK (relevantConstants Γ) struct ∧ struct ⊨ Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
      Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ Γ) :=
  sorry

theorem equisatisfiabilityForRewrite (Γ: L.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
      struct ⊨ rewrite Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
      Freeness.acyclicToDepthK (relevantConstants Γ) struct ∧ struct ⊨ Γ) :=
  sorry

end R6_3_Acyclicality
