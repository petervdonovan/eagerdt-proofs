import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT

namespace R6_B_TesterElim

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Dup.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L.Dup.Anf)
variable {M: Type w}

def involvesTestersFlatSentence (γ: L.Dup.Anf.Sentence): Prop :=
  match γ with
  | .equal _const t => match t with
    | @FirstOrder.Language.func _ _ 1 f _ => ∃ f': QF_DT.Selector G, ϕ.onFunction (.inr f') = f
    | _ => False
  | _ => False

def involvesTesters (Γ: L.Dup.Anf.Theory): Prop :=
  ∃ γ ∈ Γ, involvesTestersFlatSentence ϕ γ

def rewriteSentence (γ: L.Dup.Anf.Sentence): L.Dup.Anf.Theory := sorry

def rewrite (Γ: L.Dup.Anf.Theory) := ⋃ γ ∈ Γ, rewriteSentence γ

theorem testerElimination: ¬ involvesTesters ϕ Γ := sorry

-- def SatisfiesDagShapedAxiomScheme (ϕ: (QF_DT.Language G) →ᴸ L.Dup.Anf) (struct: L.Dup.Anf.Structure M) :=
--   ∀ (a b: M), a = b ↔ ∃ (l: ℕ) (f: G.Functions l) (xs: Fin l → M), a = struct.funMap f xs = struct.funMap

theorem equisatisfiability (Γ: L.Dup.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L.Dup.Anf):
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ ∧ struct ⊨ rewrite Γ) ↔
  (∃ struct: L.Dup.Anf.Structure M,
    struct.containsDatatypes ϕ ∧ struct ⊨ Γ)
  := sorry

end R6_B_TesterElim
