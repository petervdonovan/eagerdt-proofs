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
variable (Γ : L.Anf.Dup.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

def involvesSelectorsFlatSentence (γ: L.Anf.Dup.Sentence): Prop :=
  match γ with
  | .equal _const t => match t with
    | @FirstOrder.Language.func _ _ 1 f _ => ∃ f': QF_DT.Selector G, (ϕ.anf).dupL.onFunction (.inr f') = f
    | _ => False
  | _ => False

def involvesSelectors (Γ: L.Anf.Dup.Theory): Prop :=
  ∃ γ ∈ Γ, involvesSelectorsFlatSentence ϕ γ

noncomputable def selectorPreimage?
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (f : L.Functions 1) : Option (QF_DT.Selector G) := by
  by_cases h : ∃ selector: QF_DT.Selector G, ϕ.onFunction selector.embed = f
  . exact some (Classical.choose h)
  . exact none

noncomputable def rewriteSentence
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (γ : L.Anf.Dup.Sentence) : L.Anf.Dup.Theory :=
  match γ with
  | .equal tk (@FirstOrder.Language.Term.func _ _ 1 (.inl (.inl f)) t) =>
      match selectorPreimage? ϕ f with
      | some ⟨ l, selector ⟩ =>
          {
            .equal tk (.func ((ϕ.anf).dupR.onFunction (QF_DT.Selector.embed ⟨l, selector⟩)) t)
          }
      | none => {γ}
  | _ => {γ}

def rewrite (Γ: L.Anf.Dup.Theory) := ⋃ γ ∈ Γ, rewriteSentence ϕ γ

lemma selectorElimination: ¬ involvesSelectors ϕ Γ := sorry

-- I don't think this lemma is even true, so it is commented out. It also probably will not be needed in its current form.
-- lemma preserves_consistentLhs_imp_consistentRhs (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
--   Dup.models_imp Γ ϕ → Dup.models_imp (rewrite Γ) ϕ := sorry

-- in order to construct a model for before the rewrite, we may need an assumption that the universe of the intended model is infinite. But maybe not.
lemma strongEquisatisfiability (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L) (hconsistent: Dup.models_imp Γ ϕ):
  (∃ struct: L.Anf.Dup.Structure M,
    Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ rewrite ϕ Γ) ↔
  (∃ struct: L.Anf.Dup.Structure M,
    Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γ) := sorry

theorem equisatisfiability (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L) (hconsistent: Dup.models_imp Γ ϕ):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ rewrite ϕ Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiability Γ ϕ hconsistent

end R5_B_SelectorElim
