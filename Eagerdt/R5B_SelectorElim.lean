import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.Dup

namespace R5_B_SelectorElim

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Dup.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

def involvesSelectorsFlatSentence (γ: L.Dup.Anf.Sentence): Prop :=
  match γ with
  | .equal _const t => match t with
    | @FirstOrder.Language.func _ _ 1 f _ => ∃ f': QF_DT.Selector G, ϕ.dupL.anf.onFunction (.inr f') = f
    | _ => False
  | _ => False

def involvesSelectors (Γ: L.Dup.Anf.Theory): Prop :=
  ∃ γ ∈ Γ, involvesSelectorsFlatSentence ϕ γ

def rewriteSentence (γ: L.Dup.Anf.Sentence): L.Dup.Anf.Theory := sorry

def rewrite (Γ: L.Dup.Anf.Theory) := ⋃ γ ∈ Γ, rewriteSentence γ

theorem selectorElimination: ¬ involvesSelectors ϕ Γ := sorry

theorem preserves_consistentLhs_imp_consistentRhs (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  Dup.models_imp_dupModels Γ ϕ → Dup.models_imp_dupModels (rewrite Γ) ϕ := sorry

theorem strongEquisatisfiability (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L) (hconsistent: Dup.models_imp_dupModels Γ ϕ):
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ Γ)
  := sorry

theorem equisatisfiability (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L) (hconsistent: Dup.models_imp_dupModels Γ ϕ):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ rewrite Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiability Γ ϕ hconsistent

end R5_B_SelectorElim
