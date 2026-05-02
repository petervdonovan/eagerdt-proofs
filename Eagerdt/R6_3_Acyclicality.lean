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
variable (ϕ: (QF_DT.Language G) →ᴸ L.Anf)
variable {M: Type w}

-- These need to be the constants that the input query "says something about" that are the roots from which we instantiate the acyclicality axioms. Not made precise yet.
def relevantConstants (Γ: L.Anf.Theory): Set L.GroundTerm := sorry

def rewriteSentence (γ: L.Anf.Sentence): L.Anf.Theory := sorry

def rewrite (Γ: L.Anf.Theory) := ⋃ γ ∈ Γ, rewriteSentence γ

-- TODO: to prove this it will be necessary to add a "stably infinite" hypothesis
theorem strongEquisatisfiabilityForFiniteAcyclicality (Γ: L.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L.Anf):
  (∃ struct: L.Anf.Structure M,
    Freeness.acyclicToDepthK (relevantConstants Γ) struct ∧ struct ⊨ Γ) ↔
  (∃ struct: L.Anf.Structure M,
    Freeness.infinitelyAcyclic ϕ struct ∧ struct ⊨ Γ)
  := sorry

theorem strongEquisatisfiabilityForRewrite (Γ: L.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L.Anf):
  (∃ struct: L.Anf.Structure M,
    struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Anf.Structure M,
    Freeness.acyclicToDepthK (relevantConstants Γ) struct ∧ struct ⊨ Γ)
  := sorry

theorem equisatisfiabilityForFiniteAcyclicality (Γ: L.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L.Anf):
    (∃ (M1: Type w) (_: Nonempty M1) (struct: L.Anf.Structure M),
      Freeness.acyclicToDepthK (relevantConstants Γ) struct ∧ struct ⊨ Γ) ↔
    (∃ (M1: Type w) (_: Nonempty M1) (struct: L.Anf.Structure M),
      Freeness.infinitelyAcyclic ϕ struct ∧ struct ⊨ Γ) :=
  exists_congr (fun _ => exists_congr (fun _ => strongEquisatisfiabilityForFiniteAcyclicality Γ ϕ))

theorem equisatisfiabilityForRewrite (Γ: L.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L.Anf):
    (∃ (M1: Type w) (_: Nonempty M1) (struct: L.Anf.Structure M),
      struct ⊨ rewrite Γ) ↔
    (∃ (M1: Type w) (_: Nonempty M1) (struct: L.Anf.Structure M),
      Freeness.acyclicToDepthK (relevantConstants Γ) struct ∧ struct ⊨ Γ) :=
  exists_congr (fun _ => exists_congr (fun _ => strongEquisatisfiabilityForRewrite Γ ϕ))

end R6_3_Acyclicality
