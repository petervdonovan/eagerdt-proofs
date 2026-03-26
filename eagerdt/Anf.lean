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

-- def embed_term: L.Term α → L.Anf.Term α
--   | .var a => .var a
--   | .func f ts => .func (.inl f) (λ i ↦ embed_term (ts i))

-- def embed_formula {l: ℕ}: L.BoundedFormula α l → L.Anf.BoundedFormula α l
--   | .falsum => .falsum
--   | .equal t₁ t₂ => .equal (embed_term t₁) (embed_term t₂)
--   | .rel R ts => .rel (.inl R) (embed_term ∘ ts)
--   | .imp φ₁ φ₂ => .imp (embed_formula φ₁) (embed_formula φ₂)
--   | .all φ' => .all (embed_formula φ')

def canonicalEmbedding : L →ᴸ L.Anf := {
  onFunction := λ _ f ↦ .inl f
  onRelation := λ _ R ↦ .inl R
}

def flatten_term (t: L.GroundTerm): Set L.Anf.Sentence := match t with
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
    (.all (canonicalEmbedding.onBoundedFormula φ), {})

def rewrite_sentence (γ: L.Sentence): L.Anf.Theory :=
  let ⟨ γ', Γγ ⟩ := flatten_sentence γ
  {γ'} ∪ Γγ

def rewrite (Γ : L.Theory): L.Anf.Theory :=
  ⋃ γ ∈ Γ, rewrite_sentence γ

variable {M: Type u}
variable (struct: L.Structure M) (struct': L.Anf.Structure M)

def model2AnfModel: L.Anf.Structure M :=
  {
    funMap := λ {n} f xs ↦ match n with
        | .zero =>
          -- simp [FirstOrder.Language.Anf, FirstOrder.Language.withConstants, FirstOrder.Language.sum] at f
          match f with
          | .inl f => struct.funMap f xs
          | .inr f => f.realize default
        | .succ n =>
          -- simp [FirstOrder.Language.Anf, FirstOrder.Language.withConstants, FirstOrder.Language.sum] at f
          match f with
          | .inl f => struct.funMap f xs
          | .inr f => by contradiction
    RelMap := λ f xs ↦
      -- simp [FirstOrder.Language.Anf, FirstOrder.Language.withConstants, FirstOrder.Language.sum] at f
      match f with
      | .inl f => struct.RelMap f xs
      | .inr f => by contradiction
  }

def anfModel2Model (struct': L.Anf.Structure M): L.Structure M :=
  {
    funMap := λ f xs ↦ struct'.funMap (.inl f) xs
    RelMap := λ f xs ↦ struct'.RelMap (.inl f) xs
  }

def anfModel2Model_model2AnfModel:
  anfModel2Model (model2AnfModel struct) = struct := by
  simp [anfModel2Model]
  ext n f xs
  . rw [FirstOrder.Language.Structure.funMap]
    cases n with
    | zero =>
      rw [FirstOrder.Language.Structure.funMap]
      simp
      rw [model2AnfModel]
    | succ n => simp_all only [model2AnfModel]
  . simp_all only [model2AnfModel]


def Empty0.{u'} {C : Sort u'}: Empty ⊕ Fin 0 → C
  | .inl val => by contradiction
  | .inr val => by cases val with
    | mk val isLt => contradiction

@[simp]
lemma Empty0Vars: @Sum.elim Empty (Fin 0) M default default = default := by
  unfold Sum.elim
  funext nope
  exact Empty0 nope

syntax (name := expand_realize) "expand_realize" ("at" Lean.Parser.Tactic.locationHyp)? : tactic

macro_rules
  | `(tactic| expand_realize) =>
      `(tactic| simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.Realize, FirstOrder.Language.Term.realize]; try simp only [Empty0Vars])
  | `(tactic| expand_realize at $target) =>
      `(tactic| simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.Realize, FirstOrder.Language.Term.realize] at $target; try simp only [Empty0Vars] at $target)
@[simp]
lemma realize_relabel_empty
  (struct : L.Structure M)
  (t: L.GroundTerm):
  (fromGroundTerm t).realize (default: Empty ⊕ Fin 0 → M) = t.realize (default: Empty → M) := match t with
  | @FirstOrder.Language.Term.func _ _ l f ts =>
    have ih: ∀ i, (fromGroundTerm (ts i)).realize default = (ts i).realize default := λ i ↦ realize_relabel_empty struct (ts i)
    by
      simp_all only [fromGroundTerm, FirstOrder.Language.Term.relabel, FirstOrder.Language.Term.realize]
  | .var _ => by contradiction
@[simp]
lemma toGroundTerm_fromGroundTerm (t: L.GroundTerm):
  toGroundTerm (fromGroundTerm t) = t := by
  rw [toGroundTerm, fromGroundTerm]
  simp only [FirstOrder.Language.Term.relabel_relabel]
  conv =>
    lhs; lhs; enter [a]; simp
  change FirstOrder.Language.Term.relabel id t = t
  rw [FirstOrder.Language.Term.relabel_id]
@[simp]
lemma fromGroundTerm_toGroundTerm (t: L.Term (Empty ⊕ Fin 0)):
  fromGroundTerm (toGroundTerm t) = t := by
  rw [toGroundTerm, fromGroundTerm]
  simp only [FirstOrder.Language.Term.relabel_relabel]
  conv =>
    lhs; lhs; enter [a]; exact (Empty0 a)
  change FirstOrder.Language.Term.relabel id t = t
  rw [FirstOrder.Language.Term.relabel_id]

lemma realize_relabel_empty'
  (struct : L.Structure M)
  (t: L.Term (Empty ⊕ Fin 0)):
    t.realize (default: Empty ⊕ Fin 0 → M) = (toGroundTerm t).realize (default: Empty → M) := by
  rw [←(fromGroundTerm_toGroundTerm t)]
  have result := realize_relabel_empty struct (toGroundTerm t)
  simp at result
  simpa

theorem flattenTerm_sameInterpretationUnderModel
  {struct': L.Anf.Structure M} {t: L.GroundTerm}
  (hsat: M ⊨ flatten_term t):
    letI := anfModel2Model struct'
    t.realize (default: _ → M) = (asConst t).realize default :=
  letI struct := anfModel2Model struct'
  match hmatch: t with
  | @FirstOrder.Language.Term.func _ _ l f ts => by
    simp [flatten_term] at hsat
    have ih0: ∀ i, M ⊨ flatten_term (ts i) := by aesop
    have ih: ∀ i, (ts i).realize (default: _ → M) = (asConst (ts i)).realize default :=
      λ i ↦ flattenTerm_sameInterpretationUnderModel (ih0 i)
    rw [FirstOrder.Language.Term.realize]
    conv =>
      lhs; rhs; enter [i]; rw [ih i]
    have heq: (fromGroundTerm (asConst (FirstOrder.Language.func f ts))).realize (default: _ → M) =
      (fromGroundTerm (FirstOrder.Language.func (Sum.inl f) fun i => asConst (ts i))).realize (default: _ → M) := by
        have hsat0 := hsat.left
        expand_realize at hsat0
        subst hmatch
        simp_all only [FirstOrder.Language.Theory.model_iff, FirstOrder.Language.constantsOn_Functions,
          FirstOrder.Language.constantsOnFunc, struct]
    have heq2: (asConst (FirstOrder.Language.func f ts)).realize (default: _ → M) =
      (FirstOrder.Language.func (Sum.inl f) fun i => asConst (ts i)).realize default := by
      repeat' rw [realize_relabel_empty struct'] at heq
      assumption
    rw [heq2]
    aesop
  | .var _ => by contradiction

syntax "expand_rewriteSentence" term ("at" Lean.Parser.Tactic.locationHyp)? : tactic
macro_rules
  | `(tactic| expand_rewriteSentence $struct' at $target) => `(tactic|
    simp [rewrite_sentence, flatten_sentence] at $target;
    expand_realize at $target;
    rw [realize_relabel_empty' $struct'] at $target;
    rw [asConst'] at $target;
    simp at $target;
  )

theorem logicalEquivalenceInCorrespondingModel
  (γ: L.Sentence):
    letI := model2AnfModel struct
    M ⊨ rewrite_sentence γ ↔ M ⊨ γ := ⟨
  by
  intro sat
  let struct' := model2AnfModel struct
  exact match γ with
  | .falsum => by
    expand_realize
    simp [rewrite_sentence, flatten_sentence] at sat
    apply False.elim
    exact sat
  | .equal t₁ t₂ => by
    expand_realize
    expand_rewriteSentence struct' at sat
    have ⟨ satmain, satside ⟩ := sat
    have models_t1_flat: M ⊨ flatten_term (toGroundTerm t₁) := by
      simp only [FirstOrder.Language.Theory.model_iff]
      intro φ intheory
      exact satside φ (.inl intheory)
    have models_t2_flat: M ⊨ flatten_term (toGroundTerm t₂) := by
      simp only [FirstOrder.Language.Theory.model_iff]
      intro φ intheory
      exact satside φ (.inr intheory)
    have flateq1 := flattenTerm_sameInterpretationUnderModel models_t1_flat
    have flateq2 := flattenTerm_sameInterpretationUnderModel models_t2_flat
    rw [←flateq1, ←flateq2, ←realize_relabel_empty', ←realize_relabel_empty', anfModel2Model_model2AnfModel] at satmain
    exact satmain
  | @FirstOrder.Language.BoundedFormula.rel _ _ _ l R ts => by
    expand_realize
    simp [rewrite_sentence, flatten_sentence] at sat
    expand_realize at sat
    let ⟨ satMain, satSide ⟩ := sat
    have modelsFlat: ∀ i, M ⊨ flatten_term (toGroundTerm (ts i)) := by
      intro i
      simp_all only [true_and, FirstOrder.Language.Theory.model_iff]
      intro φ intheory
      apply satSide φ i intheory
    have flateqs := λ i ↦ flattenTerm_sameInterpretationUnderModel (modelsFlat i)
    have heq: struct'.RelMap (Sum.inl R) = struct.RelMap R := by
      simp_all only [true_and, FirstOrder.Language.Theory.model_iff, FirstOrder.Language.constantsOn_Relations, struct']
      rfl
    conv at satMain =>
      rhs; enter [i];
      rw [realize_relabel_empty' struct']
      rw [asConst']
      simp
      rw [←(flateqs i), ←realize_relabel_empty']
      simp
    rw [heq, anfModel2Model_model2AnfModel] at satMain
    simp_all only [FirstOrder.Language.Theory.model_iff]
  | .imp φ₁ φ₂ => by
    expand_realize
    simp [rewrite_sentence, flatten_sentence] at sat
    expand_realize at sat
    have ⟨ satmain, satside ⟩ := sat
    have iff1': FirstOrder.Language.BoundedFormula.Realize (flatten_sentence φ₁).1 (@default (Empty → M) Unique.instInhabited) (@default _ Unique.instInhabited) ↔ M ⊨ (rewrite_sentence φ₁) := by
      simp [rewrite_sentence]
      have ht: (∀ a ∈ (flatten_sentence φ₁).2, M ⊨ a) := by
        intro a a_1
        apply satside
        simp_all only [true_or]
      simp_all only [implies_true, and_self, and_true, struct']
      rfl
    have iff2': FirstOrder.Language.BoundedFormula.Realize (flatten_sentence φ₂).1 (@default (Empty → M) Unique.instInhabited) (@default _ Unique.instInhabited) ↔ M ⊨ (rewrite_sentence φ₂) := by
      simp [rewrite_sentence]
      have ht: (∀ a ∈ (flatten_sentence φ₂).2, M ⊨ a) := by
        intro a a_1
        apply satside
        simp_all only [or_true]
      simp_all only [implies_true, and_self, and_true, struct']
      rfl
    have iff1: FirstOrder.Language.BoundedFormula.Realize (flatten_sentence φ₁).1 (@default (Empty → M) Unique.instInhabited) (@default _ Unique.instInhabited) ↔ M ⊨ φ₁ := by
      rw [iff1']
      apply logicalEquivalenceInCorrespondingModel
    have iff2: FirstOrder.Language.BoundedFormula.Realize (flatten_sentence φ₂).1 (@default (Empty → M) Unique.instInhabited) (@default _ Unique.instInhabited) ↔ M ⊨ φ₂ := by
      rw [iff2']
      apply logicalEquivalenceInCorrespondingModel
    rw [iff1, iff2] at satmain
    apply satmain
  | .all φ => by
    have heq: rewrite_sentence φ.all = {canonicalEmbedding.onBoundedFormula φ.all} := by
      simp [rewrite_sentence, flatten_sentence]
    rw [heq] at sat
    rw [←anfModel2Model_model2AnfModel struct]
    rw [←Reduct.same_carrier_satisfiability canonicalEmbedding φ.all M]
    simp_all only [FirstOrder.Language.LHom.onBoundedFormula, Nat.reduceAdd,
      FirstOrder.Language.Theory.model_singleton_iff, struct']
,
  match γ with
  | .falsum => by
    apply False.elim
  | .equal t₁ t₂ => by
    sorry
  | @FirstOrder.Language.BoundedFormula.rel _ _ _ l R ts => sorry
  | .imp φ₁ φ₂ => sorry
  | .all φ =>
    have heq: rewrite_sentence γ = {canonicalEmbedding.onBoundedFormula γ} := sorry
    sorry
  ⟩

theorem equisatisfiability
  (γ: L.Sentence):
    (∃ (M: Type u) (_: Inhabited M), ∃ _struct': L.Anf.Structure M,
      M ⊨ (rewrite_sentence γ)) ↔
    (∃ (M: Type u) (_: Inhabited M), ∃ _struct: L.Structure M,
      M ⊨ γ) := by sorry

end Anf
