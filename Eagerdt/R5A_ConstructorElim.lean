import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

namespace R5_A_ConstructorElim

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Dup.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

def involvesConstructorsFlatSentence (γ: L.Dup.Anf.Sentence): Prop :=
  match γ with
  | .equal _const t => match t with
    | @FirstOrder.Language.func _ _ l f _ => ∃ f': G.Functions l, ϕ.dupL.anf.onFunction (.inl f') = f
    | _ => False
  | _ => False

def involvesConstructors (Γ: L.Dup.Anf.Theory): Prop :=
  ∃ γ ∈ Γ, involvesConstructorsFlatSentence ϕ γ

def rewriteSentence (γ: L.Dup.Anf.Sentence): L.Dup.Anf.Theory :=
  match γ with
  | .equal _const t => match t with
    | @FirstOrder.Language.func _ _ l f _ => {
sorry
    }
    | _ => {γ}
  | _ => {γ}

def rewrite (Γ: L.Dup.Anf.Theory) := ⋃ γ ∈ Γ, rewriteSentence γ

theorem constructorElimination: ¬ involvesConstructors ϕ (rewrite Γ) := sorry

theorem strongEquisatisfiability (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ Γ)
  := sorry

theorem equisatisfiability (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ rewrite Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Dup.Anf.Structure M,
      struct.containsDatatypes ϕ.dupL.anf ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiability Γ ϕ

end R5_A_ConstructorElim
