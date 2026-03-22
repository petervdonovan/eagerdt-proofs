import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics

namespace AckermannsReduction

variable {L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Theory)

def Ackermannfication (L: FirstOrder.Language) := (L.withConstants (L.Term Empty))

def embed_term: L.Term α → (Ackermannfication L).Term α
  | .var a => .var a
  | .func f ts => .func (.inl f) (λ i ↦ embed_term (ts i))

def embed_formula {l: ℕ}: L.BoundedFormula α l → (Ackermannfication L).BoundedFormula α l
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (embed_term t₁) (embed_term t₂)
  | .rel R ts => .rel (.inl R) (embed_term ∘ ts)
  | .imp φ₁ φ₂ => .imp (embed_formula φ₁) (embed_formula φ₂)
  | .all φ' => .all (embed_formula φ')

def rm_app_term (t: L.Term Empty): (Ackermannfication L).Term Empty :=
  .func ((.inr t): (Ackermannfication L).Functions 0) default

def rm_app_term' (t: L.Term (Empty ⊕ Fin 0)): (Ackermannfication L).Term (Empty ⊕ Fin 0) :=
  (rm_app_term (t.relabel (λ α ↦ (by cases α with
  | inl val => exact val
  | inr val => cases val with
  | mk val isLt => aesop
  )))).relabel (λ α ↦ .inl α)

def rm_app: L.Sentence → (Ackermannfication L).Sentence
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (rm_app_term' t₁) (rm_app_term' t₂)
  | .rel R ts => .rel (.inl R) (λ i ↦ rm_app_term' (ts i))
  | .imp φ₁ φ₂ => .imp (rm_app φ₁) (rm_app φ₂)
  | .all φ' => .all (embed_formula φ')

def reduction (Γ: L.Theory): (L.withConstants (L.Term Empty)).Theory :=
  {rm_app γ | γ ∈ Γ}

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
          . aesop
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
