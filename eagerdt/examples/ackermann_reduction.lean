import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics

namespace FirstOrder.Language
def GroundTerm (L: FirstOrder.Language) := L.Term Empty
def Ackermannfication (L: FirstOrder.Language) := (L.withConstants (L.GroundTerm))
end FirstOrder.Language

namespace AckermannsReduction

variable {L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Theory)

def embed_term: L.Term α → L.Ackermannfication.Term α
  | .var a => .var a
  | .func f ts => .func (.inl f) (λ i ↦ embed_term (ts i))

def embed_formula {l: ℕ}: L.BoundedFormula α l → L.Ackermannfication.BoundedFormula α l
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (embed_term t₁) (embed_term t₂)
  | .rel R ts => .rel (.inl R) (embed_term ∘ ts)
  | .imp φ₁ φ₂ => .imp (embed_formula φ₁) (embed_formula φ₂)
  | .all φ' => .all (embed_formula φ')

def rm_app_term (t: L.GroundTerm): L.Ackermannfication.GroundTerm :=
  .func ((.inr t): L.Ackermannfication.Functions 0) default

def rm_app_term' (t: L.Term (Empty ⊕ Fin 0)): L.Ackermannfication.Term (Empty ⊕ Fin 0) :=
  (rm_app_term (t.relabel (λ α ↦ (by cases α with
  | inl val => exact val
  | inr val => cases val with
  | mk val isLt => contradiction
  )))).relabel (λ α ↦ .inl α)

def rm_app: L.Sentence → L.Ackermannfication.Sentence
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (rm_app_term' t₁) (rm_app_term' t₂)
  | .rel R ts => .rel (.inl R) (λ i ↦ rm_app_term' (ts i))
  | .imp φ₁ φ₂ => .imp (rm_app φ₁) (rm_app φ₂)
  | .all φ' => .all (embed_formula φ')

-- def functional_consistency_at_point: {n: ℕ} → L.Functions n → (Fin n → L.GroundTerm) → L.Ackermannfication.Sentence
--   | 0, f, _ => .equal (rm_app_term' (.func f default)) (rm_app_term' (.func f default))
--   | k + 1, f, ts => .imp

-- def apply_functional_consistency_term: L.GroundTerm → L.Ackermannfication.Theory
--   | .func f ts =>
--     {functional_consistency_at_point f ts}
--     ∪ ⋃ i, apply_functional_consistency_term (ts i)

-- def apply_functional_consistency_term: L.Ackermannfication.GroundTerm → L.Ackermannfication.Theory
--   | .func (.inl f) ts => {}
--   | @FirstOrder.Language.Term.func _ _ l (.inr f') _ =>
--     by
--       simp at f'
--       split at f'
--       . cases f' with
--         | var _ => contradiction
--         | @func n f ts => exact {functional_consistency_at_point f ts} ∪ ⋃ i: Fin n, apply_functional_consistency_term (ts i |> rm_app_term)
--       . contradiction

  -- {functional_consistency f} ⋃ apply_functional_consistency_term t

def apply_functional_consistency_sentence: L.Ackermannfication.Sentence → Set L.Ackermannfication.Sentence
  | .falsum => {}
  | .equal t₁ t₂ => {}
  | .rel R ts => {}
  | .imp φ₁ φ₂ => {}
  | .all φ' => {}

def apply_functional_consistency: L.Ackermannfication.Theory → L.Ackermannfication.Theory :=
  λ Γ ↦ ⋃ γ ∈ Γ, apply_functional_consistency_sentence γ

def reduction (Γ: L.Theory): L.Ackermannfication.Theory :=
  {rm_app γ | γ ∈ Γ} |> apply_functional_consistency

theorem equisatisfiability {L: FirstOrder.Language} (Γ: L.Theory): Γ.IsSatisfiable ↔ (reduction Γ).IsSatisfiable := by
  constructor
  . intro hsat
    have model := Classical.choice hsat
    constructor
    refine {Carrier := model.Carrier, struc := ?_, is_model := ?_, nonempty' := ?_}
    . constructor
      . intro n f' points
        cases f' with
        | inl f => exact model.struc.funMap f points
        | inr t =>
          simp at t
          split at t
          . exact t.realize (λ e ↦ by cases e)
          . contradiction
      . intro n r' points
        cases r' with
        | inl r => exact model.struc.RelMap r points
        | inr t =>
          simp at t
          cases t
    . sorry
    . exact model.nonempty'
  . sorry

end AckermannsReduction
