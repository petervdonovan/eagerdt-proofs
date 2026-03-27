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
          match f with
          | .inl f => struct.funMap f xs
          | .inr f => f.realize default
        | .succ n =>
          match f with
          | .inl f => struct.funMap f xs
          | .inr f => by contradiction
    RelMap := λ f xs ↦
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

lemma anfModel_RelMap {n: ℕ} {R: L.Relations n}: (model2AnfModel struct).RelMap (Sum.inl R) = struct.RelMap R := by
      simp_all only [FirstOrder.Language.constantsOn_Relations, model2AnfModel]

@[simp]
lemma models_rewrite_sentence_iff
    (γ : L.Sentence) :
    M ⊨ rewrite_sentence γ ↔
      (M ⊨ (flatten_sentence γ).1 ∧
       ∀ a ∈ (flatten_sentence γ).2, M ⊨ a) := by
  expand_realize
  simp [rewrite_sentence]
  rfl

lemma flatten_sentence_equal_side_left_mem
    (t₁ t₂ : L.Term (Empty ⊕ Fin 0)) :
    flatten_term (toGroundTerm t₁) ⊆ (rewrite_sentence (.equal t₁ t₂)) := by
  rw [rewrite_sentence, flatten_sentence]
  intro γ contained
  simp_all only [Set.mem_union, true_or, or_true]

lemma flatten_sentence_equal_side_right_mem
    (t₁ t₂ : L.Term (Empty ⊕ Fin 0)) :
    flatten_term (toGroundTerm t₂) ⊆ (rewrite_sentence (.equal t₁ t₂)) := by
  rw [rewrite_sentence, flatten_sentence]
  intro γ contained
  simp_all only [Set.mem_union, or_true]

lemma anfStructureSatisfiesFlattenTerm {γ: L.Anf.Sentence} {t: L.GroundTerm} (hγ: γ ∈ @flatten_term L t):
  letI := model2AnfModel struct
  M ⊨ γ := by
  let struct' := model2AnfModel struct
  refine (FirstOrder.Language.Theory.model_iff (@flatten_term L t)).mp ?_ γ hγ
  -- rw [←FirstOrder.Language.Theory.model_iff]
  cases t with
  | var _ => contradiction
  | func t ts =>
    rw [flatten_term, FirstOrder.Language.Theory.model_iff]
    intro γ hγ
    cases hγ with
    | inl h => cases h with
      | refl =>
        simp only [asConst, fromGroundTerm, model2AnfModel]
        expand_realize
        aesop
    | inr h =>
      simp_all only [Set.mem_iUnion]
      obtain ⟨i, h⟩ := h
      exact anfStructureSatisfiesFlattenTerm h


lemma eq_logicalEquivalenceInCorrespondingModel (t₁ t₂: L.Term (Empty ⊕ Fin 0)) :
    letI := model2AnfModel struct
    M ⊨ rewrite_sentence (.equal t₁ t₂) ↔ M ⊨ (.equal t₁ t₂) :=

  let struct' := model2AnfModel struct
⟨
  by
  intro sat
  have models_t1_flat: M ⊨ flatten_term (toGroundTerm t₁) := FirstOrder.Language.Theory.Model.mono sat (flatten_sentence_equal_side_left_mem t₁ t₂)
  have models_t2_flat: M ⊨ flatten_term (toGroundTerm t₂) := FirstOrder.Language.Theory.Model.mono sat (flatten_sentence_equal_side_right_mem t₁ t₂)
  have flateq1 := flattenTerm_sameInterpretationUnderModel models_t1_flat
  have flateq2 := flattenTerm_sameInterpretationUnderModel models_t2_flat
  expand_realize
  dsimp [rewrite_sentence, flatten_sentence] at sat
  expand_rewriteSentence struct' at sat
  have ⟨ satmain, satside ⟩ := sat
  rw [←flateq1, ←flateq2, ←realize_relabel_empty', ←realize_relabel_empty', anfModel2Model_model2AnfModel] at satmain
  exact satmain
,
  by
  rw [rewrite_sentence, flatten_sentence]
  expand_realize
  intro sat
  simp [FirstOrder.Language.Theory.model_iff]
  constructor
  . expand_realize
    . simp [asConst', asConst, model2AnfModel]
      simp only [realize_relabel_empty'] at sat
      simp_all only
  . intro γ inflatten
    cases inflatten with
    | inl h => exact anfStructureSatisfiesFlattenTerm struct h
    | inr h => exact anfStructureSatisfiesFlattenTerm struct h
⟩

lemma modelsRelImpliesModelsFlattenedTerms
  {n: ℕ} {R: L.Relations n} {ts: Fin n → L.Term (Empty ⊕ Fin 0)}
  (sat: M ⊨ rewrite_sentence (FirstOrder.Language.BoundedFormula.rel R ts)):
  ∀ i, M ⊨ flatten_term (toGroundTerm (ts i)) := by
  intro i
  simp [rewrite_sentence, flatten_sentence] at sat
  expand_realize at sat
  let ⟨ satMain, satSide ⟩ := sat
  simp_all only [true_and, FirstOrder.Language.Theory.model_iff]
  intro φ intheory
  apply satSide φ i intheory

lemma modelsRelMainImpliesModelsRel
  {n: ℕ} {R: L.Relations n} {ts: Fin n → L.Term (Empty ⊕ Fin 0)}
  :
  letI := model2AnfModel struct
  M ⊨ rewrite_sentence (FirstOrder.Language.BoundedFormula.rel R ts) →
  FirstOrder.Language.Structure.RelMap R fun i => FirstOrder.Language.Term.realize (default: Empty ⊕ Fin 0 → M) (ts i) := by
  intro sat
  let struct' := model2AnfModel struct
  have modelsFlat := modelsRelImpliesModelsFlattenedTerms struct' sat
  have flateqs := λ i ↦ flattenTerm_sameInterpretationUnderModel (modelsFlat i)
  simp [rewrite_sentence, flatten_sentence] at sat
  expand_realize at sat
  let ⟨ satMain, satSide ⟩ := sat

  conv at satMain =>
    rhs; enter [i];
    rw [realize_relabel_empty' struct']
    rw [asConst']
    simp
    rw [←(flateqs i), ←realize_relabel_empty']
    simp
  rwa [anfModel_RelMap, anfModel2Model_model2AnfModel] at satMain

lemma rel_logicalEquivalenceInCorrespondingModel {n: ℕ} (R: L.Relations n) (ts: Fin _ → L.Term (Empty ⊕ Fin 0)) :
    letI := model2AnfModel struct
    M ⊨ rewrite_sentence (.rel R ts) ↔ M ⊨ (.rel R ts) := ⟨
  by
  let struct' := model2AnfModel struct
  intro sat
  have modelsRel := modelsRelMainImpliesModelsRel struct sat
  expand_realize
  simp_all only [FirstOrder.Language.Theory.model_iff]
  ,
  by
  intro sat
  simp_all only [FirstOrder.Language.Theory.model_iff]
  sorry
⟩

lemma satImpMainIffSatImp {φ₁ φ₂ : L.Formula Empty}
  (sat: M ⊨ rewrite_sentence (φ₁.imp φ₂))
  :
  (M ⊨ (flatten_sentence φ₁).1 ↔ M ⊨ (@rewrite_sentence L φ₁))
  ∧ (M ⊨ (flatten_sentence φ₂).1 ↔ M ⊨ (@rewrite_sentence L φ₂)) := by
  simp [rewrite_sentence, flatten_sentence] at sat
  expand_realize at sat
  have ⟨ satmain, satside ⟩ := sat
  simp [rewrite_sentence]
  have ht: (∀ a ∈ (flatten_sentence φ₁).2, M ⊨ a) := by
    intro a a_1
    apply satside
    simp_all only [true_or]
  have htt: (∀ a ∈ (flatten_sentence φ₂).2, M ⊨ a) := by
    intro a a_1
    apply satside
    simp_all only [or_true]
  simp_all only [implies_true, and_self]

theorem logicalEquivalenceInCorrespondingModel
  (γ: L.Sentence):
    letI := model2AnfModel struct
    M ⊨ rewrite_sentence γ ↔ M ⊨ γ := ⟨
  by
  let struct' := model2AnfModel struct
  intro sat
  exact match γ with
  | .falsum => by
    expand_realize
    simp [rewrite_sentence, flatten_sentence] at sat
    cases sat
  | .equal t₁ t₂ => (eq_logicalEquivalenceInCorrespondingModel struct t₁ t₂).mp sat
  | .rel R ts => (rel_logicalEquivalenceInCorrespondingModel struct R ts).mp sat
  | .imp φ₁ φ₂ => by
    obtain ⟨iff1', iff2'⟩ := satImpMainIffSatImp struct' sat
    expand_realize
    simp [rewrite_sentence, flatten_sentence] at sat
    expand_realize at sat
    have ⟨ satmain, satside ⟩ := sat
    expand_realize at iff1'
    expand_realize at iff2'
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
  by
  let struct' := model2AnfModel struct
  intro sat
  exact match γ with
  | .falsum => sat.elim
  | .equal t₁ t₂ => (eq_logicalEquivalenceInCorrespondingModel struct t₁ t₂).mpr sat
  | .rel R ts => (rel_logicalEquivalenceInCorrespondingModel struct R ts).mpr sat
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
