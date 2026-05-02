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
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

def rewriteSentence (γ: L.Dup.Anf.Sentence): L.Anf.Theory := sorry

def rewrite (Γ: L.Dup.Anf.Theory) := ⋃ γ ∈ Γ, rewriteSentence γ

theorem strongEquisatisfiabilityNoEmbedding (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Dup.Anf.Structure M,
    Freeness.infinitelyAcyclic ϕ.dupL.anf struct ∧ struct ⊨ Γ) ↔
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ.dupL.anf ∧ Freeness.infinitelyAcyclic ϕ.dupL.anf struct ∧ struct ⊨ Γ)
  := sorry

def reduct (struct: L.Dup.Anf.Structure M): L.Anf.Structure M := sorry

theorem strongEquisatisfiabilityForReduct (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Anf.Structure M,
    Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Dup.Anf.Structure M,
    Freeness.infinitelyAcyclic ϕ.dupL.anf struct ∧ struct ⊨ Γ)
  := sorry

theorem equisatisfiabilityNoEmbedding (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      Freeness.infinitelyAcyclic ϕ.dupL.anf struct ∧ struct ⊨ Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      struct.containsDatatypes ϕ.dupL.anf ∧ Freeness.infinitelyAcyclic ϕ.dupL.anf struct ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiabilityNoEmbedding Γ ϕ

theorem equisatisfiabilityForReduct (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
      Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      Freeness.infinitelyAcyclic ϕ.dupL.anf struct ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiabilityForReduct Γ ϕ

end R6_2_2_Reduct
