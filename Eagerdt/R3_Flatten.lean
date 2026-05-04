import Eagerdt.Reduct
import Eagerdt.Basic

namespace FirstOrder.Language

def Anf (L: FirstOrder.Language) := L[[L.GroundTerm]]

namespace LHom
def anf {L L' : FirstOrder.Language} (ϕ: L →ᴸ L'): L →ᴸ L'.Anf := {
  onFunction _ f := Sum.inl (ϕ.onFunction f)
  onRelation _ R := Sum.inl (ϕ.onRelation R)
}
end LHom

end FirstOrder.Language

namespace Anf

variable {L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Theory)

def Empty0.{u'} {C : Sort u'}: Empty ⊕ Fin 0 → C
  | .inl val => by contradiction
  | .inr val => by cases val with
    | mk val isLt => contradiction

@[simp]
lemma Empty0Vars {M}: @Sum.elim Empty (Fin 0) M default default = default := by
  unfold Sum.elim
  funext nope
  exact Empty0 nope

syntax (name := expand_realize) "expand_realize" ("at" Lean.Parser.Tactic.locationHyp)? : tactic

macro_rules
  | `(tactic| expand_realize) =>
      `(tactic| simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.Realize, FirstOrder.Language.Term.realize]; try simp only [Empty0Vars])
  | `(tactic| expand_realize at $target) =>
      `(tactic| simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.Realize, FirstOrder.Language.Term.realize] at $target; try simp only [Empty0Vars] at $target)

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

/-! ### ANF-shape predicate (R3 output)

Captures the shape of equations produced by `flatten_term`/`flatten_sentence`:
each side-condition equation has an ANF constant on the left and either an ANF
constant or an L-function applied to ANF constants on the right. The
constructor-elimination phase (R5A) also needs the duplicated-language analogue
of this invariant after lifting through `dupL`; both levels live here because
they are generic pipeline infrastructure. -/

/-- An ANF constant: `.func (.inr c) default` for some L-ground term `c`. -/
def isAnfConst (t : L.Anf.Term (Empty ⊕ Fin 0)) : Prop :=
  ∃ c : L.GroundTerm,
    t = .func (.inr c : L.Anf.Functions 0) default

/-- A sentence is "ANF-shaped" if every constructor-application equation it
    carries has ANF constants on both sides.  At the L.Anf level the
    constructor head is `.inl f` (rather than the L.Anf.Dup `.inl (.inl f)`). -/
def isAnfShapedSentence (γ : L.Anf.Sentence) : Prop :=
  match γ with
  | .equal const (.func (.inl _) ts) =>
      isAnfConst const ∧ ∀ i, isAnfConst (ts i)
  | _ => True

def isAnfShapedTheory (Γ : L.Anf.Theory) : Prop :=
  ∀ γ ∈ Γ, isAnfShapedSentence (L := L) γ

/-- Helper: `fromGroundTerm (asConst t)` is in the canonical ANF-constant form. -/
lemma isAnfConst_fromGroundTerm_asConst (t : L.GroundTerm) :
    isAnfConst (fromGroundTerm (asConst t)) := by
  refine ⟨t, ?_⟩
  -- `asConst t = .func (.inr t) default` (in `L.Anf.GroundTerm = L.Anf.Term Empty`).
  -- `fromGroundTerm` relabels via `.inl : Empty → Empty ⊕ Fin 0`.  For a function
  -- application the relabel just propagates inside the children; here the children
  -- are indexed by `Fin 0` (empty), so the resulting child function is `default`.
  unfold fromGroundTerm asConst
  simp [FirstOrder.Language.Term.relabel]
  funext i
  exact i.elim0

/-- The side-condition equations produced by `flatten_term` are ANF-shaped. -/
theorem flatten_term_isAnfShaped (t : L.GroundTerm) :
    isAnfShapedTheory (L := L) (flatten_term t) := by
  classical
  induction t with
  | var v => exact v.elim
  | @func l f ts ih =>
    intro γ hγ
    -- `flatten_term (func f ts)` is `{equal (asConst (func f ts) |> fromGroundTerm)
    --   (.func (.inl f) (fun i => asConst (ts i)) |> fromGroundTerm)} ∪ ⋃ i, flatten_term (ts i)`.
    simp only [flatten_term, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion] at hγ
    rcases hγ with heq | ⟨i, hγi⟩
    · -- The single new equation: ANF-shape directly from the construction.
      subst heq
      -- The RHS of the equation has head `.inl f` and arguments
      -- `fun i => fromGroundTerm (asConst (ts i))`, each of which is an ANF constant.
      have hlhs := isAnfConst_fromGroundTerm_asConst (L := L)
        (FirstOrder.Language.Term.func f ts)
      have hrhs : ∀ i,
          isAnfConst (fromGroundTerm (asConst (ts i))) := fun i =>
        isAnfConst_fromGroundTerm_asConst (L := L) (ts i)
      -- The sentence has the form `.equal lhs (.func (.inl f) (fun i => ...))`.
      -- We need `isAnfShapedSentence` to fire on this constructor pattern.
      simp only [fromGroundTerm, FirstOrder.Language.Term.relabel,
        isAnfShapedSentence]
      refine ⟨?_, ?_⟩
      · -- LHS is ANF constant
        unfold fromGroundTerm asConst at hlhs
        simpa [FirstOrder.Language.Term.relabel] using hlhs
      · intro i
        have h := hrhs i
        unfold fromGroundTerm asConst at h
        simpa [FirstOrder.Language.Term.relabel] using h
    · -- Recursive case: by induction hypothesis on the i-th subterm.
      exact ih i γ hγi

/-- The head sentence produced by `flatten_sentence` is ANF-shaped: it never has
    the constructor pattern `.equal _ (.func (.inl _) _)` since equality cases
    flatten to `.equal anfConst anfConst` (RHS head is `.inr`, not `.inl`). -/
theorem flatten_sentence_head_isAnfShaped (γ : L.Sentence) :
    isAnfShapedSentence (L := L) (flatten_sentence γ).1 := by
  cases γ with
  | falsum => simp [flatten_sentence, isAnfShapedSentence]
  | equal t₁ t₂ =>
    -- head = `.equal (asConst' t₁) (asConst' t₂)`, both are ANF constants.
    -- The RHS head is `.inr _` (an ANF constant), not `.inl _`, so the
    -- constructor pattern of `isAnfShapedSentence` does not fire.
    simp [flatten_sentence, asConst', asConst, fromGroundTerm,
      FirstOrder.Language.Term.relabel, isAnfShapedSentence]
  | rel R ts => simp [flatten_sentence, isAnfShapedSentence]
  | imp φ ψ => simp [flatten_sentence, isAnfShapedSentence]
  | all φ => simp [flatten_sentence, isAnfShapedSentence]

theorem rewrite_sentence_isAnfShaped (γ : L.Sentence) :
    isAnfShapedTheory (L := L) (rewrite_sentence γ) := by
  intro γ' hγ'
  simp only [rewrite_sentence, Set.mem_union, Set.mem_singleton_iff] at hγ'
  rcases hγ' with hhead | hside
  · subst hhead; exact flatten_sentence_head_isAnfShaped γ
  · -- `hside : γ' ∈ (flatten_sentence γ).2`.  Each case of `flatten_sentence`
    -- builds the side-condition set as a union of `flatten_term`s.
    cases γ with
    | falsum =>
      simp [flatten_sentence] at hside
    | equal t₁ t₂ =>
      simp only [flatten_sentence, Set.mem_union] at hside
      rcases hside with h | h
      · exact flatten_term_isAnfShaped (L := L) (toGroundTerm t₁) γ' h
      · exact flatten_term_isAnfShaped (L := L) (toGroundTerm t₂) γ' h
    | rel R ts =>
      simp only [flatten_sentence, Set.mem_iUnion] at hside
      rcases hside with ⟨i, h⟩
      exact flatten_term_isAnfShaped (L := L) (toGroundTerm (ts i)) γ' h
    | imp φ ψ =>
      -- Side conditions of `imp` come from each subformula's side conditions.
      -- This requires structural induction over `flatten_sentence`; we recurse
      -- via `rewrite_sentence_isAnfShaped` on each branch.
      simp only [flatten_sentence, Set.mem_union] at hside
      rcases hside with h | h
      · exact rewrite_sentence_isAnfShaped φ γ' (by
          simp [rewrite_sentence]; right; exact h)
      · exact rewrite_sentence_isAnfShaped ψ γ' (by
          simp [rewrite_sentence]; right; exact h)
    | all φ =>
      simp [flatten_sentence] at hside

theorem rewrite_isAnfShaped (Γ : L.Theory) :
    isAnfShapedTheory (L := L) (rewrite Γ) := by
  intro γ' hγ'
  simp only [rewrite, Set.mem_iUnion] at hγ'
  rcases hγ' with ⟨γ, _, hγ'⟩
  exact rewrite_sentence_isAnfShaped γ γ' hγ'

namespace Dup

/-- A duplicated-language ANF constant: `.func (.inl (.inr c)) default` for some
    L-ground term `c`. -/
def isAnfConst (t : L.Anf.Dup.Term (Empty ⊕ Fin 0)) : Prop :=
  ∃ c : L.GroundTerm,
    t = .func (.inl (.inr c) : L.Anf.Dup.Functions 0) default

/-- The duplicated-language analogue of `Anf.isAnfShapedSentence`. -/
def isAnfShapedSentence (γ : L.Anf.Dup.Sentence) : Prop :=
  match γ with
  | .equal const (.func (.inl (.inl _)) ts) =>
      isAnfConst const ∧ ∀ i, isAnfConst (ts i)
  | _ => True

def isAnfShapedTheory (Γ : L.Anf.Dup.Theory) : Prop :=
  ∀ γ ∈ Γ, isAnfShapedSentence (L := L) γ

lemma dupL_preserves_isAnfConst
  {t : L.Anf.Term (Empty ⊕ Fin 0)}
  (h : Anf.isAnfConst (L := L) t) :
  isAnfConst (L := L) (((FirstOrder.Language.LHom.id L.Anf).dupL).onTerm t) := by
  rcases h with ⟨c, rfl⟩
  refine ⟨c, ?_⟩
  simp [FirstOrder.Language.LHom.onTerm,
    FirstOrder.Language.LHom.dupL,
    FirstOrder.Language.LHom.id]
  funext i
  exact i.elim0

lemma dupL_preserves_isAnfShapedSentence
  (γ : L.Anf.Sentence)
  (hshape : Anf.isAnfShapedSentence (L := L) γ) :
  isAnfShapedSentence (L := L) (((FirstOrder.Language.LHom.id L.Anf).dupL).onSentence γ) := by
  classical
  cases γ with
  | falsum =>
      simpa [Anf.isAnfShapedSentence, isAnfShapedSentence,
        FirstOrder.Language.LHom.onSentence,
        FirstOrder.Language.LHom.onFormula,
        FirstOrder.Language.LHom.onBoundedFormula,
        FirstOrder.Language.LHom.dupL,
        FirstOrder.Language.LHom.id] using hshape
  | rel R ts =>
      simpa [Anf.isAnfShapedSentence, isAnfShapedSentence,
        FirstOrder.Language.LHom.onSentence,
        FirstOrder.Language.LHom.onFormula,
        FirstOrder.Language.LHom.onBoundedFormula,
        FirstOrder.Language.LHom.dupL,
        FirstOrder.Language.LHom.id] using hshape
  | imp φ ψ =>
      simpa [Anf.isAnfShapedSentence, isAnfShapedSentence,
        FirstOrder.Language.LHom.onSentence,
        FirstOrder.Language.LHom.onFormula,
        FirstOrder.Language.LHom.onBoundedFormula,
        FirstOrder.Language.LHom.dupL,
        FirstOrder.Language.LHom.id] using hshape
  | all φ =>
      simpa [Anf.isAnfShapedSentence, isAnfShapedSentence,
        FirstOrder.Language.LHom.onSentence,
        FirstOrder.Language.LHom.onFormula,
        FirstOrder.Language.LHom.onBoundedFormula,
        FirstOrder.Language.LHom.dupL,
        FirstOrder.Language.LHom.id] using hshape
  | equal const t =>
      cases t with
      | var v =>
          simpa [Anf.isAnfShapedSentence, isAnfShapedSentence,
            FirstOrder.Language.LHom.onSentence,
            FirstOrder.Language.LHom.onFormula,
            FirstOrder.Language.LHom.onBoundedFormula,
            FirstOrder.Language.LHom.dupL,
            FirstOrder.Language.LHom.id] using hshape
      | func f ts =>
          cases f with
          | inl f =>
              have hshape' : Anf.isAnfConst (L := L) const ∧
                  ∀ i, Anf.isAnfConst (L := L) (ts i) := by
                simpa [Anf.isAnfShapedSentence] using hshape
              refine And.intro ?_ ?_
              · exact dupL_preserves_isAnfConst (L := L) hshape'.1
              · intro i
                exact dupL_preserves_isAnfConst (L := L) (hshape'.2 i)
          | inr c =>
              simpa [Anf.isAnfShapedSentence, isAnfShapedSentence,
                FirstOrder.Language.LHom.onSentence,
                FirstOrder.Language.LHom.onFormula,
                FirstOrder.Language.LHom.onBoundedFormula,
                FirstOrder.Language.LHom.dupL,
                FirstOrder.Language.LHom.id] using hshape

theorem dupL_preserves_isAnfShapedTheory
  (Γ : L.Anf.Theory)
  (hshape : Anf.isAnfShapedTheory (L := L) Γ) :
  isAnfShapedTheory (L := L) (((FirstOrder.Language.LHom.id L.Anf).dupL).onTheory Γ) := by
  intro γ hγ
  rcases (FirstOrder.Language.LHom.mem_onTheory).1 hγ with ⟨γ0, hγ0, rfl⟩
  exact dupL_preserves_isAnfShapedSentence (L := L) γ0 (hshape γ0 hγ0)

theorem rewrite_dupL_isAnfShaped (Γ : L.Theory) :
    isAnfShapedTheory (L := L)
      (((FirstOrder.Language.LHom.id L.Anf).dupL).onTheory (rewrite Γ)) := by
  exact dupL_preserves_isAnfShapedTheory (L := L) (Γ := rewrite Γ)
    (rewrite_isAnfShaped (L := L) Γ)

end Dup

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

lemma anfModel_RelMap {n: ℕ} {R: L.Relations n}: (model2AnfModel struct).RelMap (Sum.inl R) = struct.RelMap R := by
      simp_all only [FirstOrder.Language.constantsOn_Relations, model2AnfModel]

lemma anfModel2Model_model2AnfModel:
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

syntax "expand_rewriteSentence" ("at" Lean.Parser.Tactic.locationHyp)? : tactic
macro_rules
  | `(tactic| expand_rewriteSentence at $target) => `(tactic|
    (try rw [rewrite_sentence] at $target);
    (try rw [flatten_sentence] at $target);
    (try dsimp at $target);
    (try rw [@FirstOrder.Language.Theory.model_insert_iff] at $target);
    (try rw [@FirstOrder.Language.Theory.model_union_iff] at $target);
    (try rw [asConst'] at $target);
    (try dsimp at $target);
    (try expand_realize at $target);
    (try simp at $target);
  )
  | `(tactic| expand_rewriteSentence) => `(tactic|
    expand_rewriteSentence at ⊢
  )

@[simp]
lemma models_rewrite_sentence_iff
    (γ : L.Sentence) :
    (struct' ⊨ rewrite_sentence γ) ↔
      ((struct' ⊨ (flatten_sentence γ).1) ∧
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

@[aesop unsafe 50% apply]
lemma anfStructureSatisfiesFlattenTerm {γ: L.Anf.Sentence} {t: L.GroundTerm} (hγ: γ ∈ @flatten_term L t):
  letI := model2AnfModel struct
  M ⊨ γ := by
  let struct' := model2AnfModel struct
  refine (FirstOrder.Language.Theory.model_iff (@flatten_term L t)).mp ?_ γ hγ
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

@[aesop unsafe 50% apply]
lemma anfStructureSatisfiesFlattenTerm' (t: L.GroundTerm):
  letI := model2AnfModel struct
  M ⊨ @flatten_term L t := by
  let struct' := model2AnfModel struct
  rw [FirstOrder.Language.Theory.model_iff]
  intro γ hγ
  exact anfStructureSatisfiesFlattenTerm struct hγ

lemma anfStructureSatisfiesFlattenSentenceSide (γ: L.Sentence):
  letI := model2AnfModel struct
  M ⊨ (@flatten_sentence L γ).2 := by
  cases γ with
  | falsum =>
    expand_rewriteSentence
  | equal t₁ t₂ =>
    rw [flatten_sentence]
    expand_realize
    rw [@FirstOrder.Language.Theory.model_union_iff]
    simp_all only [FirstOrder.Language.Theory.model_iff]
    apply And.intro
    · intro φ a
      exact Anf.anfStructureSatisfiesFlattenTerm struct a
    · intro φ a
      exact Anf.anfStructureSatisfiesFlattenTerm struct a
  | rel R ts =>
    rw [flatten_sentence]
    expand_realize
    simp_all only [FirstOrder.Language.Theory.model_iff, Set.mem_iUnion, forall_exists_index]
    intro φ x h
    apply Anf.anfStructureSatisfiesFlattenTerm
    · exact h
  | imp f₁ f₂ =>
    rw [flatten_sentence]
    dsimp
    rw [@FirstOrder.Language.Theory.model_union_iff]
    constructor
    . apply anfStructureSatisfiesFlattenSentenceSide
    . apply anfStructureSatisfiesFlattenSentenceSide
  | all f =>
    expand_rewriteSentence

lemma anfStructureSatisfiesSideConditions
  (φ₁ : L.Formula Empty):
  letI := model2AnfModel struct
  (∀ γ ∈ (@flatten_sentence L φ₁).2, M ⊨ γ) := by
    let struct' := model2AnfModel struct
    intro γ hγ
    cases φ₁ with
    | falsum => simp [flatten_sentence] at hγ
    | equal t₁ t₂ =>
      simp [flatten_sentence] at hγ
      cases hγ with
      | inl h =>
        apply Anf.anfStructureSatisfiesFlattenTerm
        · exact h
      | inr h =>
        apply Anf.anfStructureSatisfiesFlattenTerm
        · exact h
    | rel R ts =>
      simp [flatten_sentence] at hγ
      obtain ⟨w, h⟩ := hγ
      apply Anf.anfStructureSatisfiesFlattenTerm
      · exact h
    | imp f₁ f₂ =>
      simp [flatten_sentence] at hγ
      cases hγ with
      | inl h => exact Anf.anfStructureSatisfiesSideConditions f₁ γ h
      | inr h => exact Anf.anfStructureSatisfiesSideConditions f₂ γ h
    | all f =>
      simp [flatten_sentence] at hγ

lemma eq_logicalEquivalenceInCorrespondingModel (t₁ t₂: L.Term (Empty ⊕ Fin 0)) :
    (model2AnfModel struct ⊨ rewrite_sentence (.equal t₁ t₂)) ↔ (struct ⊨ .equal t₁ t₂) :=

  let struct' := model2AnfModel struct
  have models_t1_flat: M ⊨ flatten_term (toGroundTerm t₁) :=
    anfStructureSatisfiesFlattenTerm' struct (toGroundTerm t₁)
  have models_t2_flat: M ⊨ flatten_term (toGroundTerm t₂) :=
    anfStructureSatisfiesFlattenTerm' struct (toGroundTerm t₂)
  have flateq1 := flattenTerm_sameInterpretationUnderModel models_t1_flat
  have flateq2 := flattenTerm_sameInterpretationUnderModel models_t2_flat
  by
    expand_realize
    expand_rewriteSentence
    simp only [←flateq1, ←flateq2, ←realize_relabel_empty', ←realize_relabel_empty']
    have flatsat: (∀ (γ : L.Anf.Sentence),
      γ ∈ flatten_term (toGroundTerm t₁) ∨ γ ∈ flatten_term (toGroundTerm t₂) →
        FirstOrder.Language.BoundedFormula.Realize γ (default: Empty → M) default) := by
        intro γ hγ
        simp_all only [FirstOrder.Language.Theory.model_iff, struct']
        cases hγ with
        | inl h =>
          apply models_t1_flat
          simp_all only
        | inr h_1 =>
          apply models_t2_flat
          simp_all only
    rw [anfModel2Model_model2AnfModel]
    simp_all only [FirstOrder.Language.Theory.model_iff, implies_true, and_self, and_true, struct']

lemma rel_logicalEquivalenceInCorrespondingModel {n: ℕ} (R: L.Relations n) (ts: Fin _ → L.Term (Empty ⊕ Fin 0)) :
    (model2AnfModel struct ⊨ rewrite_sentence (.rel R ts)) ↔ struct ⊨ (.rel R ts) := by
  let struct' := model2AnfModel struct
  have modelsFlat := λ i ↦ anfStructureSatisfiesFlattenTerm' struct (toGroundTerm (ts i))
  have flateqs := λ i ↦ flattenTerm_sameInterpretationUnderModel (modelsFlat i)
  simp [rewrite_sentence, flatten_sentence]
  conv =>
    lhs; lhs; simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.Realize, FirstOrder.Language.Term.realize]; rhs; enter [i]; simp [asConst']; rw [←flateqs i, ←realize_relabel_empty]; simp
  have modelsFlat' := modelsFlat
  conv at modelsFlat' =>
    enter[i]; rw [FirstOrder.Language.Theory.model_iff]
  conv =>
    lhs; rhs; intro γ i hγ; simp [Iff.intro (λ _ ↦ trivial) (λ _ ↦ modelsFlat' i γ hγ)]
  simp only [implies_true, and_true, anfModel_RelMap struct, anfModel2Model_model2AnfModel]
  expand_realize

lemma imp_satMainIffSatFlatten (φ₁ φ₂ : L.Formula Empty)
  :
  ((model2AnfModel struct ⊨ (@rewrite_sentence L φ₁)) ↔ model2AnfModel struct ⊨ (flatten_sentence φ₁).1)
  ∧ ((model2AnfModel struct ⊨ (@rewrite_sentence L φ₂)) ↔ model2AnfModel struct ⊨ (flatten_sentence φ₂).1) := by
  let struct' := model2AnfModel struct
  have ht1 := anfStructureSatisfiesSideConditions struct φ₁
  have ht2 := anfStructureSatisfiesSideConditions struct φ₂
  simp_all only [models_rewrite_sentence_iff, implies_true, and_true, and_self]

lemma all_logicalEquivalenceInCorrespondingModel (φ: L.BoundedFormula Empty 1):
  (model2AnfModel struct ⊨ rewrite_sentence (.all φ)) ↔ struct ⊨ (.all φ) := by
  let struct' := model2AnfModel struct
  have heq: rewrite_sentence φ.all = {canonicalEmbedding.onBoundedFormula φ.all} := by
      simp [rewrite_sentence, flatten_sentence]
  rw [heq]
  simp only [FirstOrder.Language.LHom.onBoundedFormula, Nat.reduceAdd,
    FirstOrder.Language.Theory.model_singleton_iff]
  rw [←anfModel2Model_model2AnfModel struct]
  rw [←Reduct.same_carrier_satisfiability canonicalEmbedding φ.all]
  rw [anfModel2Model_model2AnfModel]
  rfl

theorem logicalEquivalenceInCorrespondingModel
  (γ: L.Sentence):
    (model2AnfModel struct ⊨ rewrite_sentence γ) ↔ struct ⊨ γ :=
  let struct' := model2AnfModel struct
  match γ with
  | .falsum => by
    expand_realize
    simp only [models_rewrite_sentence_iff, iff_false, not_and, not_forall, flatten_sentence]
    intro sat
    cases sat
  | .equal t₁ t₂ => eq_logicalEquivalenceInCorrespondingModel struct t₁ t₂
  | .rel R ts => rel_logicalEquivalenceInCorrespondingModel struct R ts
  | .imp φ₁ φ₂ => by
    obtain ⟨iff1', iff2'⟩ := imp_satMainIffSatFlatten struct φ₁ φ₂
    expand_realize at iff1'
    expand_realize at iff2'
    have iff1: FirstOrder.Language.BoundedFormula.Realize (flatten_sentence φ₁).1 (@default (Empty → M) Unique.instInhabited) (@default _ Unique.instInhabited) ↔ M ⊨ φ₁ := by
      rw [←iff1']
      apply logicalEquivalenceInCorrespondingModel
    have iff2: FirstOrder.Language.BoundedFormula.Realize (flatten_sentence φ₂).1 (@default (Empty → M) Unique.instInhabited) (@default _ Unique.instInhabited) ↔ M ⊨ φ₂ := by
      rw [←iff2']
      apply logicalEquivalenceInCorrespondingModel
    expand_realize
    simp [rewrite_sentence, flatten_sentence]
    expand_realize
    constructor
    . intro sat
      have ⟨ satmain, satside ⟩ := sat
      rw [iff1, iff2] at satmain
      apply satmain
    . intro sat
      rw [iff1, iff2]
      have sat': (struct ⊨ φ₁) → (struct ⊨ φ₂) := sat
      rw [Iff.intro (λ _ ↦ trivial) (λ _ ↦ sat'), true_and]
      intro γ hγ
      cases hγ with
      | inl h => exact anfStructureSatisfiesSideConditions struct φ₁ γ h
      | inr h => exact anfStructureSatisfiesSideConditions struct φ₂ γ h
  | .all φ => all_logicalEquivalenceInCorrespondingModel struct φ

lemma equal_satImpliesFlattenTerm (t₁ t₂: L.Term (Empty ⊕ Fin 0)):
  (struct' ⊨ rewrite_sentence (FirstOrder.Language.BoundedFormula.equal t₁ t₂)) → ((struct' ⊨ flatten_term (toGroundTerm t₁)) ∧ struct' ⊨ flatten_term (toGroundTerm t₂)) := by
  intro sat
  rw [rewrite_sentence, flatten_sentence] at sat
  simp at sat
  let sat := sat.2
  simp_all only [FirstOrder.Language.Theory.model_iff, true_or, implies_true, or_true, and_self]

lemma rel_satImpliesFlattenTerm {l: ℕ} {R : L.Relations l} {ts: Fin l → L.Term (Empty ⊕ Fin 0)}:
  (struct' ⊨ rewrite_sentence (@FirstOrder.Language.BoundedFormula.rel _ _ _ l R ts)) → ∀ i, struct' ⊨ flatten_term (toGroundTerm (ts i)) := by
  intro sat
  rw [rewrite_sentence, flatten_sentence] at sat
  simp at sat
  simp_all only [FirstOrder.Language.Theory.model_iff]
  intro i φ hφ
  exact sat.2 φ i hφ


lemma flatsat_termeq_model2AnfModel_anfModel2Model
  {t: L.GroundTerm}
:
  (struct' ⊨ (flatten_term t)) →
  @FirstOrder.Language.Term.realize L.Anf M struct' _ default (asConst t) =
  @FirstOrder.Language.Term.realize L.Anf M (model2AnfModel (anfModel2Model (struct'))) _ default (asConst t) := by
  intro flatsat
  have same := flattenTerm_sameInterpretationUnderModel flatsat
  have models_t_flat: (model2AnfModel (anfModel2Model struct')) ⊨(flatten_term t) :=
      anfStructureSatisfiesFlattenTerm' (anfModel2Model struct') t
  have flateq := flattenTerm_sameInterpretationUnderModel models_t_flat
  rw [←flateq, ←same, anfModel2Model_model2AnfModel]

lemma term_canonical_embedding_model2AnfModel_anfModel2Model
  {l: ℕ}
  (xs: (Empty ⊕ Fin l) → M)
  (t: L.Term (Empty ⊕ Fin l))
  (struct'1: L.Anf.Structure M)
:
  @FirstOrder.Language.Term.realize L.Anf M struct'1 (Empty ⊕ Fin l) xs (canonicalEmbedding.onTerm t) =
  @FirstOrder.Language.Term.realize L.Anf M (model2AnfModel (anfModel2Model struct'1)) (Empty ⊕ Fin l) xs (canonicalEmbedding.onTerm t) := by
  cases t with
  | var v => simp_all only [FirstOrder.Language.LHom.onTerm, FirstOrder.Language.Term.realize_var]
  | func f ts =>
    rw [canonicalEmbedding, FirstOrder.Language.LHom.onTerm]
    dsimp
    conv =>
      lhs; rhs; enter [i]; rw [←canonicalEmbedding, term_canonical_embedding_model2AnfModel_anfModel2Model xs (ts i) struct'1]
    have heq:  @FirstOrder.Language.Structure.funMap L.Anf M struct'1 _ (Sum.inl f) =  @FirstOrder.Language.Structure.funMap L.Anf M (model2AnfModel (anfModel2Model struct'1)) _ (Sum.inl f) := by
      simp_all only [FirstOrder.Language.constantsOn_Functions, FirstOrder.Language.constantsOnFunc]
      simp [anfModel2Model, model2AnfModel]
      aesop
    simp_all only [FirstOrder.Language.constantsOn_Functions, FirstOrder.Language.constantsOnFunc]
    rfl


lemma canonical_embedding_model2AnfModel_anfModel2Model
  {l: ℕ}
  (xs : Fin l → M)
  (γ: L.BoundedFormula Empty l)
  (struct'1: L.Anf.Structure M)
:
  @FirstOrder.Language.BoundedFormula.Realize L.Anf M
    struct'1 Empty l (canonicalEmbedding.onBoundedFormula γ) default xs ↔
  @FirstOrder.Language.BoundedFormula.Realize L.Anf M
    (model2AnfModel (anfModel2Model struct'1)) Empty l  (canonicalEmbedding.onBoundedFormula γ) default xs := by
  let struct'2 := (model2AnfModel (anfModel2Model struct'1))
  cases γ with
  | falsum =>
    simp_all only [FirstOrder.Language.LHom.onBoundedFormula]
    rfl
  | equal t₁ t₂ =>
    simp
    rw [term_canonical_embedding_model2AnfModel_anfModel2Model (Sum.elim default xs) t₁ struct'1]
    rw [term_canonical_embedding_model2AnfModel_anfModel2Model (Sum.elim default xs) t₂ struct'1]
  | rel R ts =>
    simp
    conv =>
      lhs; rhs; enter [i]; rw [term_canonical_embedding_model2AnfModel_anfModel2Model (Sum.elim default xs) (ts i) struct'1]
    have same_R: @FirstOrder.Language.Structure.RelMap L.Anf _ struct'1 _ (canonicalEmbedding.onRelation R) = @FirstOrder.Language.Structure.RelMap L.Anf _ (model2AnfModel (anfModel2Model struct'1)) _ (canonicalEmbedding.onRelation R) := by
      simp [model2AnfModel, anfModel2Model, canonicalEmbedding]
    rw [same_R]
  | imp f₁ f₂ =>
    rw [FirstOrder.Language.LHom.onBoundedFormula]
    have hiff1 := canonical_embedding_model2AnfModel_anfModel2Model xs f₁ struct'1
    have hiff2 := canonical_embedding_model2AnfModel_anfModel2Model xs f₂ struct'1
    expand_realize at hiff1
    expand_realize at hiff2
    expand_realize
    rw [hiff1, hiff2]
  | all f =>
    dsimp
    expand_realize
    conv =>
      lhs; enter [x]; rw [canonical_embedding_model2AnfModel_anfModel2Model (Fin.snoc xs x) f struct'1]


lemma flatsat_equisat_model2AnfModel_anfModel2Model
  {γ: L.Sentence}
  {struct'1: L.Anf.Structure M}
  (flatsat1: struct'1 ⊨ (flatten_sentence γ).2)
:
  (struct'1 ⊨ (flatten_sentence γ).1) ↔
    model2AnfModel (anfModel2Model struct'1) ⊨ (flatten_sentence γ).1 := by
  let struct'2 := (model2AnfModel (anfModel2Model struct'1))
  cases γ with
  | falsum =>
    expand_realize
    rw [flatten_sentence]
    simp
    simp_all only [FirstOrder.Language.Theory.model_iff]
    rfl
  | equal t₁ t₂ =>
    rw [flatten_sentence, @FirstOrder.Language.Theory.model_union_iff] at flatsat1
    have same1 := flatsat_termeq_model2AnfModel_anfModel2Model struct'1 flatsat1.1
    have same2 := flatsat_termeq_model2AnfModel_anfModel2Model struct'1 flatsat1.2
    rw [flatten_sentence, asConst']
    simp
    expand_rewriteSentence
    rw [same1, same2]
  | rel R ts =>
    rw [flatten_sentence] at flatsat1
    expand_realize at flatsat1
    simp only [FirstOrder.Language.Theory.model_iff, Set.mem_iUnion] at flatsat1
    have flatsat1': ∀ i, struct'1 ⊨ (flatten_term (toGroundTerm (ts i))) := by
      intro i
      rw [@FirstOrder.Language.Theory.model_iff]
      intro φ hφ
      exact flatsat1 φ ⟨ i, hφ ⟩
    have same := λ i ↦ flatsat_termeq_model2AnfModel_anfModel2Model struct'1 (flatsat1' i)
    rw [flatten_sentence, asConst']
    simp
    expand_rewriteSentence
    conv =>
      lhs; rhs; enter [i]; rw [same i]
    simp_all only [forall_exists_index, FirstOrder.Language.Theory.model_iff]
    rfl
  | imp f₁ f₂ =>
    rw [flatten_sentence] at flatsat1
    expand_realize at flatsat1
    simp only [FirstOrder.Language.Theory.model_union_iff] at flatsat1
    have iff1 := flatsat_equisat_model2AnfModel_anfModel2Model flatsat1.1
    have iff2 := flatsat_equisat_model2AnfModel_anfModel2Model flatsat1.2
    simp only [flatten_sentence]
    expand_realize
    expand_realize at iff1
    expand_realize at iff2
    rw [iff1, iff2]
  | all f =>
    simp_all only [flatten_sentence]
    have heq: (canonicalEmbedding.onBoundedFormula f).all = (canonicalEmbedding.onBoundedFormula f.all) := by
      simp_all only [Nat.reduceAdd, FirstOrder.Language.LHom.onBoundedFormula]
    rw [heq]
    expand_realize
    rw [@canonical_embedding_model2AnfModel_anfModel2Model L M 0 (@default (Fin 0 → M) Unique.instInhabited) f.all struct'1]

lemma model2AnfModel_anfModel2Model
  (γ: L.Sentence)
:
  (struct' ⊨ (rewrite_sentence γ)) →
    model2AnfModel (anfModel2Model struct') ⊨ rewrite_sentence γ := by
  intro sat
  have sidesat: struct' ⊨ (flatten_sentence γ).2 := by
    simp_all
  have mainsat: struct' ⊨ (flatten_sentence γ).1 := by
    simp_all
  cases γ with
  | falsum =>
    simp [rewrite_sentence, flatten_sentence] at sat
    expand_realize at sat
  | equal t₁ t₂ =>
    rw [rewrite_sentence]
    simp
    have main := (flatsat_equisat_model2AnfModel_anfModel2Model sidesat).mp mainsat
    refine ⟨ main, ?_⟩
    intro γ hγ
    rw [flatten_sentence] at hγ
    cases hγ with
    | inl h => exact Anf.anfStructureSatisfiesFlattenTerm (anfModel2Model struct') h
    | inr h => exact Anf.anfStructureSatisfiesFlattenTerm (anfModel2Model struct') h
  | rel R ts =>
    have flatsat := rel_satImpliesFlattenTerm struct' sat
    have same := λ i ↦ flatsat_termeq_model2AnfModel_anfModel2Model struct' (flatsat i)
    expand_rewriteSentence
    expand_rewriteSentence at sat
    simp [←same]
    simp_all only [FirstOrder.Language.Theory.model_iff]
    obtain ⟨left, right⟩ := sat
    apply And.intro
    · exact left
    · intro φ_1 x h
      apply Anf.anfStructureSatisfiesFlattenTerm
      · exact h
  | imp f₁ f₂ =>
    expand_rewriteSentence at sidesat
    obtain ⟨ flatsat1, flatsat2 ⟩ := sidesat
    rw [←FirstOrder.Language.Theory.model_iff] at flatsat1
    rw [←FirstOrder.Language.Theory.model_iff] at flatsat2
    have equisat1 := flatsat_equisat_model2AnfModel_anfModel2Model flatsat1
    have equisat2 := flatsat_equisat_model2AnfModel_anfModel2Model flatsat2
    expand_rewriteSentence
    expand_rewriteSentence at equisat1
    expand_rewriteSentence at equisat2
    rw [←equisat1, ←equisat2]
    refine ⟨ ?_, ?_, ?_ ⟩
    . intro h
      expand_realize at mainsat
      expand_rewriteSentence at mainsat
      exact mainsat h
    . intro γ hγ
      have sidesat := anfStructureSatisfiesFlattenSentenceSide (anfModel2Model struct') f₁
      simp_all only [FirstOrder.Language.Theory.model_iff]
    . intro γ hγ
      have sidesat := anfStructureSatisfiesFlattenSentenceSide (anfModel2Model struct') f₂
      simp_all only [FirstOrder.Language.Theory.model_iff]
  | all f =>
    rw [all_logicalEquivalenceInCorrespondingModel]
    simp [rewrite_sentence, flatten_sentence] at sat
    have heq: (canonicalEmbedding.onBoundedFormula f).all = (canonicalEmbedding.onBoundedFormula f.all) := by
      simp_all only [Nat.reduceAdd, FirstOrder.Language.LHom.onBoundedFormula]
    rwa [heq, Reduct.same_carrier_satisfiability canonicalEmbedding f.all] at sat


theorem strongEquisatisfiability_sentence
  (γ: L.Sentence):
    (∃ struct': L.Anf.Structure M,
      struct' ⊨ (rewrite_sentence γ)) ↔
    (∃ struct: L.Structure M,
      struct ⊨ γ) := by
  constructor
  . intro hexists
    obtain ⟨ struct', sat ⟩ := hexists
    let struct := anfModel2Model struct'
    refine ⟨ struct, ?_ ⟩
    have sat' := model2AnfModel_anfModel2Model struct' γ sat
    exact (logicalEquivalenceInCorrespondingModel struct γ).mp sat'
  . intro hexists
    obtain ⟨struct, sat ⟩ := hexists
    let struct' := model2AnfModel struct
    refine ⟨ struct', ?_ ⟩
    exact (logicalEquivalenceInCorrespondingModel struct γ).mpr sat

theorem strongEquisatisfiability
  (Γ: L.Theory):
    (∃ struct': L.Anf.Structure M,
      struct' ⊨ ⋃ γ ∈ Γ, rewrite_sentence γ) ↔
    (∃ struct: L.Structure M,
      struct ⊨ Γ) := by
  constructor
  . intro hexists
    obtain ⟨ struct', sat ⟩ := hexists
    let struct := anfModel2Model struct'
    refine ⟨ struct, ?_ ⟩
    rw [FirstOrder.Language.Theory.model_iff]
    intro γ hγ
    have sat': M ⊨ rewrite_sentence γ := by
      rw [FirstOrder.Language.Theory.model_iff]
      intro φ hφ
      exact (FirstOrder.Language.Theory.model_iff _).mp sat φ (Set.mem_iUnion₂.mpr ⟨γ, hγ, hφ⟩)
    have sat' := model2AnfModel_anfModel2Model struct' γ sat'
    exact (logicalEquivalenceInCorrespondingModel struct γ).mp sat'
  . intro hexists
    obtain ⟨struct, sat ⟩ := hexists
    let struct' := model2AnfModel struct
    refine ⟨ struct', ?_ ⟩
    rw [FirstOrder.Language.Theory.model_iff]
    intro φ hφ
    simp only [Set.mem_iUnion] at hφ
    obtain ⟨γ, hγ, hφ'⟩ := hφ
    have sat_γ : struct ⊨ γ := (FirstOrder.Language.Theory.model_iff _).mp sat γ hγ
    exact (FirstOrder.Language.Theory.model_iff _).mp
      ((logicalEquivalenceInCorrespondingModel struct γ).mpr sat_γ) φ hφ'

theorem equisatisfiability
  (Γ: L.Theory):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct' : L.Anf.Structure M,
      struct' ⊨ ⋃ γ ∈ Γ, rewrite_sentence γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Structure M,
      struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiability Γ

/-- The ANF-generated constant symbol for ground term `t` is interpreted as the realization
    of `t` under the L-reduct of `struct'`.  This is exactly what `model2AnfModel` enforces
    by construction; `hasIntendedInterpretation` characterises the same property for an
    arbitrary `L.Anf.Structure`. -/
def hasIntendedInterpretation {M : Type u} (struct' : L.Anf.Structure M) : Prop :=
  ∀ (t : L.GroundTerm),
    struct'.funMap ((.inr t : L.Anf.Functions 0)) default =
      (anfModel2Model struct').realize default t

theorem dup_flatten_iff
    {M : Type u}
    (Γ : L.Theory)
    (struct : L.Anf.Dup.Structure M)
    (hconst : ∀ (t : L.GroundTerm),
      struct.funMap ((.inl (.inr t : L.Anf.Functions 0) : L.Anf.Dup.Functions 0)) default =
        @FirstOrder.Language.Term.realize L M
          { funMap := fun f xs => struct.funMap (.inl (.inl f)) xs
            RelMap := fun R xs => struct.RelMap (.inl (.inl R)) xs }
          Empty default t) :
    (struct ⊨ (((FirstOrder.Language.LHom.id L.Anf).dupL).onTheory (rewrite Γ))) ↔
      (struct ⊨ (((FirstOrder.Language.LHom.id L).anf).dupL.onTheory Γ)) := by
  let lhomAnf : L.Anf →ᴸ L.Anf.Dup := (FirstOrder.Language.LHom.id L.Anf).dupL
  let lhom : L →ᴸ L.Anf.Dup := (FirstOrder.Language.LHom.id L).anf.dupL
  let leftRed : L.Anf.Structure M := @FirstOrder.Language.LHom.reduct L.Anf L.Anf.Dup lhomAnf M struct
  let base : L.Structure M := @FirstOrder.Language.LHom.reduct L L.Anf.Dup lhom M struct
  have hleftModel : leftRed = model2AnfModel base := by
    ext n f xs
    · cases n with
      | zero =>
          cases f with
          | inl f =>
              change struct.funMap (.inl (.inl f)) xs = base.funMap f xs
              rfl
          | inr t =>
              have hxs : xs = default := by
                funext i
                exact i.elim0
              subst xs
              change struct.funMap (.inl (.inr t : L.Anf.Functions 0)) default =
                @FirstOrder.Language.Term.realize L M base Empty default t
              simpa [base, lhom, FirstOrder.Language.LHom.reduct,
                FirstOrder.Language.LHom.dupL, FirstOrder.Language.LHom.anf,
                FirstOrder.Language.LHom.id] using hconst t
      | succ n =>
          cases f with
          | inl f =>
              change struct.funMap (.inl (.inl f)) xs = base.funMap f xs
              rfl
          | inr t =>
              cases t
    · cases f with
      | inl f =>
          change struct.RelMap (.inl (.inl f)) xs ↔ base.RelMap f xs
          rfl
      | inr f =>
          cases f
  constructor
  · intro h
    have hleft : leftRed ⊨ rewrite Γ := by
      rw [@FirstOrder.Language.Theory.model_iff]
      rw [@FirstOrder.Language.Theory.model_iff] at h
      intro γ hγ
      exact (Reduct.same_carrier_satisfiability lhomAnf γ).mp (h _ ⟨γ, hγ, rfl⟩)
    rw [@FirstOrder.Language.Theory.model_iff]
    intro γ' hγ'
    rcases hγ' with ⟨γ, hγ, rfl⟩
    have hrewrite : leftRed ⊨ rewrite_sentence γ := by
      rw [@FirstOrder.Language.Theory.model_iff]
      intro φ hφ
      exact (FirstOrder.Language.Theory.model_iff _).mp hleft φ (Set.mem_iUnion₂.mpr ⟨γ, hγ, hφ⟩)
    have hrewrite' : model2AnfModel base ⊨ rewrite_sentence γ := by
      simpa [hleftModel] using hrewrite
    exact (Reduct.same_carrier_satisfiability lhom γ).mpr
      ((logicalEquivalenceInCorrespondingModel (struct := base) γ).mp hrewrite')
  · intro h
    have hbase : base ⊨ Γ := by
      rw [@FirstOrder.Language.Theory.model_iff]
      rw [@FirstOrder.Language.Theory.model_iff] at h
      intro γ hγ
      exact (Reduct.same_carrier_satisfiability lhom γ).mp (h _ ⟨γ, hγ, rfl⟩)
    have hleft : leftRed ⊨ rewrite Γ := by
      rw [@FirstOrder.Language.Theory.model_iff]
      intro γ hγ
      rcases (by simpa [rewrite] using hγ) with ⟨γ0, hγ0, hγ'⟩
      have hrewrite : model2AnfModel base ⊨ rewrite_sentence γ0 :=
        (logicalEquivalenceInCorrespondingModel (struct := base) γ0).mpr
          ((FirstOrder.Language.Theory.model_iff _).mp hbase γ0 hγ0)
      have hrewrite' : leftRed ⊨ rewrite_sentence γ0 := by
        simpa [hleftModel] using hrewrite
      exact (FirstOrder.Language.Theory.model_iff _).mp hrewrite' _ hγ'
    rw [@FirstOrder.Language.Theory.model_iff]
    intro γ' hγ'
    rcases hγ' with ⟨γ, hγ, rfl⟩
    exact (Reduct.same_carrier_satisfiability lhomAnf γ).mpr
      ((FirstOrder.Language.Theory.model_iff _).mp hleft γ hγ)

end Anf
