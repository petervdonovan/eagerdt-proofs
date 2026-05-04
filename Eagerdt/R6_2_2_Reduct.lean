import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.Freeness
import Eagerdt.Dup

namespace R6_2_2_Reduct

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Anf.Dup.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

def rewriteSentence (γ: L.Anf.Dup.Sentence): L.Anf.Theory := sorry

def rewrite (Γ: L.Anf.Dup.Theory) := ⋃ γ ∈ Γ, rewriteSentence γ

def reduct (struct: L.Anf.Dup.Structure M): L.Anf.Structure M := {
  funMap := fun f xs => struct.funMap (.inl f) xs
  RelMap := fun R xs => struct.RelMap (.inl R) xs
}

axiom strongEquisatisfiabilityNoEmbedding (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Anf.Dup.Structure M,
    Freeness.infinitelyAcyclic ϕ.anf (reduct struct) ∧ struct ⊨ Γ) ↔
  (∃ struct: L.Anf.Dup.Structure M,
    Dup.containsDatatypesAnfWellSorted ϕ struct ∧
      Freeness.infinitelyAcyclic ϕ.anf (reduct struct) ∧ struct ⊨ Γ)

axiom strongEquisatisfiabilityForReduct (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Anf.Structure M,
    Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Anf.Dup.Structure M,
    Freeness.infinitelyAcyclic ϕ.anf (reduct struct) ∧ struct ⊨ Γ)

theorem equisatisfiabilityNoEmbedding (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Freeness.infinitelyAcyclic ϕ.anf (reduct struct) ∧ struct ⊨ Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Dup.containsDatatypesAnfWellSorted ϕ struct ∧
        Freeness.infinitelyAcyclic ϕ.anf (reduct struct) ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiabilityNoEmbedding Γ ϕ

theorem equisatisfiabilityForReduct (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
      Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Freeness.infinitelyAcyclic ϕ.anf (reduct struct) ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiabilityForReduct Γ ϕ

end R6_2_2_Reduct
