import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.Freeness
import Eagerdt.Dup
import Eagerdt.R6_2_2_Reduct


namespace R6_1_6_2_TesterElim

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Anf.Dup.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

def involvesTestersFlatSentence (γ: L.Anf.Dup.Sentence): Prop :=
  match γ with
  | .equal _const t => match t with
    | @FirstOrder.Language.func _ _ 1 f _ => ∃ f': QF_DT.Selector G, (ϕ.anf).dupL.onFunction (.inr f') = f
    | _ => False
  | _ => False

def involvesTesters (Γ: L.Anf.Dup.Theory): Prop :=
  ∃ γ ∈ Γ, involvesTestersFlatSentence ϕ γ

def rewriteSentence (γ: L.Anf.Dup.Sentence): L.Anf.Dup.Theory := {γ}

def rewrite (Γ: L.Anf.Dup.Theory) := ⋃ γ ∈ Γ, rewriteSentence γ

theorem testerElimination: ¬ involvesTesters ϕ Γ := sorry

theorem strongEquisatisfiability (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L) (hconsistent: Dup.models_imp Γ ϕ):
  (∃ struct: L.Anf.Dup.Structure M,
    Dup.containsDatatypesAnfWellSorted ϕ struct ∧
      Freeness.infinitelyAcyclic ϕ.anf (R6_2_2_Reduct.reduct struct) ∧ struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Anf.Dup.Structure M,
    Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γ) := sorry

theorem equisatisfiability (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L) (hconsistent: Dup.models_imp Γ ϕ):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Dup.containsDatatypesAnfWellSorted ϕ struct ∧
        Freeness.infinitelyAcyclic ϕ.anf (R6_2_2_Reduct.reduct struct) ∧ struct ⊨ rewrite Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Dup.containsDatatypesAnfWellSorted ϕ struct ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiability Γ ϕ hconsistent

end R6_1_6_2_TesterElim
