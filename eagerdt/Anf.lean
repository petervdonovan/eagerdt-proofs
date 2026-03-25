import Mathlib.ModelTheory.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics
import eagerdt.Reduct

namespace FirstOrder.Language
def GroundTerm (L: FirstOrder.Language) := L.Term Empty
def Anf (L: FirstOrder.Language) := (L.withConstants (L.GroundTerm))
end FirstOrder.Language

namespace Anf

variable {L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Theory)

def toGroundTerm (t: L.Term (Empty ⊕ Fin 0)): L.GroundTerm := t.relabel (λ α ↦ (by cases α with
  | inl val => exact val
  | inr val => cases val with
    | mk val isLt => contradiction))

def fromGroundTerm (t: L.GroundTerm): L.Term (Empty ⊕ Fin 0) := t.relabel (λ a ↦ .inl a)

def asConst (t: L.GroundTerm): L.Anf.GroundTerm := (.func ((.inr t): L.Anf.Functions 0) default)

def asConst': L.Term (Empty ⊕ Fin 0) → L.Anf.Term (Empty ⊕ Fin 0) :=
  fromGroundTerm ∘ asConst ∘ toGroundTerm

def embed_term: L.Term α → L.Anf.Term α
  | .var a => .var a
  | .func f ts => .func (.inl f) (λ i ↦ embed_term (ts i))

def embed_formula {l: ℕ}: L.BoundedFormula α l → L.Anf.BoundedFormula α l
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (embed_term t₁) (embed_term t₂)
  | .rel R ts => .rel (.inl R) (embed_term ∘ ts)
  | .imp φ₁ φ₂ => .imp (embed_formula φ₁) (embed_formula φ₂)
  | .all φ' => .all (embed_formula φ')

def flatten_term (t: L.Term Empty): Set L.Anf.Sentence := match t with
  | @FirstOrder.Language.Term.func _ _ l f ts =>
    let t' := FirstOrder.Language.Term.func ((.inl f): L.Anf.Functions l) (λ i ↦ i |> ts |> asConst)
    {.equal (t |> asConst |> fromGroundTerm) (t' |> fromGroundTerm)}
    ∪ ⋃ i, flatten_term (ts i)

def flatten_sentence: L.Sentence → L.Anf.Sentence × Set L.Anf.Sentence
  | .falsum => (.falsum, {})
  | .equal t₁ t₂ => (
    .equal (asConst' t₁) (asConst' t₂),
    flatten_term (toGroundTerm t₁) ∪ flatten_term (toGroundTerm t₂))
  | @FirstOrder.Language.BoundedFormula.rel _ _ _ l R ts => (
    .rel ((.inl R): L.Anf.Relations l) (λ i ↦ ts i |> asConst'),
    ⋃ i, flatten_term (ts i |> toGroundTerm))
  | .imp φ₁ φ₂ =>
    let ⟨ ⟨ φ₁', Γ₁⟩, ⟨ φ₂', Γ₂ ⟩ ⟩ := (flatten_sentence φ₁, flatten_sentence φ₂)
    (.imp φ₁' φ₂', Γ₁ ∪ Γ₂)
  | .all φ =>
    (.all (embed_formula φ), {})

def rewrite_sentence (γ: L.Sentence): L.Anf.Theory :=
  let ⟨ γ', Γγ ⟩ := flatten_sentence γ
  {γ'} ∪ Γγ

def rewrite (Γ : L.Theory): L.Anf.Theory :=
  ⋃ γ ∈ Γ, rewrite_sentence γ

def canonicalEmbedding : L →ᴸ L.Anf := {
  onFunction := λ _ f ↦ .inl f
  onRelation := λ _ R ↦ .inl R
}

theorem equisatisfiability
  (γ: L.Sentence):
    (∃ (M: Type u) (_: Inhabited M), ∃ _struct': L.Anf.Structure M,
      M ⊨ (rewrite_sentence γ)) ↔
    (∃ (M: Type u) (_: Inhabited M), ∃ _struct: L.Structure M,
      M ⊨ γ) := match γ with
  | .falsum => by
    constructor
    . intro hexists_m
      rcases hexists_m with ⟨ M, hinhabited, struct' ⟩
      simp [rewrite_sentence, flatten_sentence] at struct'
      apply False.elim
      aesop
    . intro hexists_m
      rcases hexists_m with ⟨ M, hinhabited, struct' ⟩
      apply False.elim
      aesop
  | .equal t₁ t₂ => sorry
  | @FirstOrder.Language.BoundedFormula.rel _ _ _ l R ts => sorry
  | .imp φ₁ φ₂ => sorry
  | .all φ =>
    have heq: rewrite_sentence γ = {canonicalEmbedding.onBoundedFormula γ} := sorry
    sorry

end Anf
