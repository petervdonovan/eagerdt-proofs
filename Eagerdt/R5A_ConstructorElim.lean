import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.Dup

namespace R5_A_ConstructorElim

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Anf.Dup.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

def involvesConstructorsFlatTerm (t : L.Anf.Dup.Term α) : Prop :=
  match t with
  | @FirstOrder.Language.func _ _ l f _ => ∃ f' : G.Functions l, (ϕ.anf).dupL.onFunction (.inl f') = f
  | _ => False

def involvesConstructorsFlatTerm' (t : L.Anf.Dup.Term α) : Prop :=
  match t with
  | @FirstOrder.Language.func _ _ l (.inl (.inl f)) _ => ∃ f' : G.Functions l, ϕ.onFunction (.inl f') = f
  | _ => False

def involvesConstructorsFlatSentence (γ: L.Anf.Dup.Sentence): Prop :=
  match γ with
  | .equal _const t => involvesConstructorsFlatTerm ϕ t
  | _ => False

def involvesConstructorsFlatSentence' (γ: L.Anf.Dup.Sentence): Prop :=
  match γ with
  | .equal _const t => involvesConstructorsFlatTerm' ϕ t
  | _ => False

lemma involvesConstructorsFlatTerm_equiv (t : L.Anf.Dup.Term l) :
    involvesConstructorsFlatTerm ϕ t ↔
      involvesConstructorsFlatTerm' ϕ t := by
  cases t with
  | var x =>
      simp [involvesConstructorsFlatTerm,
            involvesConstructorsFlatTerm']
  | func f ts =>
    cases f with
    | inl val =>
      simp [involvesConstructorsFlatTerm,
              involvesConstructorsFlatTerm',
              FirstOrder.Language.LHom.dupL,
              FirstOrder.Language.LHom.anf]
      cases val with
      | inl val =>
        constructor
        . intro hexists
          simp
          apply hexists.elim
          intro f hf
          refine ⟨ f, ?_ ⟩
          cases hf
          rfl
        . intro h
          simp_all only
          obtain ⟨w, h⟩ := h
          subst h
          simp_all only [exists_apply_eq_apply]
      | inr val =>
        simp
        intro f hf
        cases hf
    | inr val =>
      simp [involvesConstructorsFlatTerm,
              involvesConstructorsFlatTerm',
              FirstOrder.Language.LHom.dupL,
              FirstOrder.Language.LHom.anf]


lemma involvesConstructorsFlatSentence_equiv (γ: L.Anf.Dup.Sentence):
  involvesConstructorsFlatSentence ϕ γ ↔ involvesConstructorsFlatSentence' ϕ γ := by
  cases γ with
  | falsum =>
    simp [involvesConstructorsFlatSentence, involvesConstructorsFlatSentence']
  | equal t₁ t₂ =>
    simp [involvesConstructorsFlatSentence, involvesConstructorsFlatSentence', involvesConstructorsFlatTerm_equiv]
  | rel R ts => simp [involvesConstructorsFlatSentence,
    involvesConstructorsFlatSentence']
  | imp f₁ f₂ => simp [involvesConstructorsFlatSentence,
    involvesConstructorsFlatSentence']
  | all f => simp [involvesConstructorsFlatSentence,
    involvesConstructorsFlatSentence']

def involvesConstructors (Γ: L.Anf.Dup.Theory): Prop :=
  ∃ γ ∈ Γ, involvesConstructorsFlatSentence ϕ γ

noncomputable def constructorPreimage?
    (ϕ : (QF_DT.Language G) →ᴸ L)
    {l : Nat}
    (f : L.Functions l) : Option (G.Functions l) := by
  by_cases h : ∃ f' : G.Functions l, ϕ.onFunction (.inl f') = f
  . exact some (Classical.choose h)
  . exact none

noncomputable def rewriteSentence
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (γ : L.Anf.Dup.Sentence) : L.Anf.Dup.Theory :=
  match γ with
  | .equal const (.func (.inl (.inl f)) ts) =>
      match constructorPreimage? ϕ f with
      | some f' =>
          {
            .rel ((ϕ.anf).dupL.onRelation (QF_DT.embedTester ⟨_, f'⟩))
              (fun _ => const),
            .equal const (.func ((ϕ.anf).dupR.onFunction (.inl f')) ts)
          } ∪
          { γ' | ∃ i : Fin _, γ' =
              .equal (ts i)
                (.func
                  ((ϕ.anf).dupR.onFunction
                    (QF_DT.embedSelector ⟨_, f', i⟩))
                  (fun _ => const)) }
      | none => {γ}
  | _ => {γ}

def rewrite (Γ: L.Anf.Dup.Theory) := ⋃ γ ∈ Γ, rewriteSentence ϕ γ

theorem constructorElimination: ¬ involvesConstructors ϕ (rewrite ϕ Γ) := sorry

/-! ### ANF-shape predicates

The R5A constructor-elimination phase needs to invoke condition (b) of
`Dup.containsDatatypesAnf` (the intended interpretation of left-copy ANF constants)
to discharge the `←` direction of `copied_model_rewriteSentence_constructor_iff`.
Condition (b) only constrains symbols of the form `.inl (.inr c)` (ANF constants),
so the relevant equation must already be in ANF: both sides built from ANF constants.

`isAnfConst t` says `t = .func (.inl (.inr c)) default` for some L-ground term `c`.
`isAnfShapedSentence γ` requires the constructor case of `γ` (the only case
`rewriteSentence` actually rewrites) to have ANF constants on both sides.
`isAnfShapedTheory Γ` lifts this pointwise.

NOTE: deriving the tester/selector clauses on the `←` direction additionally requires
that the underlying ground terms `c, cs i` lie in the image of `ϕ` (the G-fragment),
since `containsDatatypes` only relates QF_DT.Structure G with the ϕ-image reduct.
That stronger predicate is left as future work; the current weaker form is enough
to make the theorem signatures and pipeline plumbing correct. -/

/-- An ANF constant: a 0-ary function symbol `.inl (.inr t : L.Anf.Functions 0)`. -/
def isAnfConst (t : L.Anf.Dup.Term (Empty ⊕ Fin 0)) : Prop :=
  ∃ c : L.GroundTerm,
    t = .func (.inl (.inr c) : L.Anf.Dup.Functions 0) default

/-- A sentence is "ANF-shaped" if every constructor-application equation it carries
    has ANF constants on both sides.  Sentence forms that `rewriteSentence` does
    not rewrite (`falsum`, `rel`, `imp`, `all`, and `equal`-cases not headed by a
    base function symbol) are vacuously ANF-shaped. -/
def isAnfShapedSentence (γ : L.Anf.Dup.Sentence) : Prop :=
  match γ with
  | .equal const (.func (.inl (.inl _)) ts) =>
      isAnfConst const ∧ ∀ i, isAnfConst (ts i)
  | _ => True

def isAnfShapedTheory (Γ : L.Anf.Dup.Theory) : Prop :=
  ∀ γ ∈ Γ, isAnfShapedSentence (L := L) γ


@[simp]
lemma copyLeftToRight_funMap_dupR
  (struct : L.Anf.Dup.Structure M)
  {n : ℕ} (f : (QF_DT.Language G).Functions n) (xs : Fin n → M) :
  (Dup.copyLeftToRight struct).funMap ((ϕ.anf).dupR.onFunction f) xs =
    struct.funMap ((ϕ.anf).dupL.onFunction f) xs := by
  simp [FirstOrder.Language.LHom.dupR, FirstOrder.Language.LHom.dupL,
    FirstOrder.Language.LHom.anf]

@[simp]
lemma copyLeftToRight_relMap_dupR
  (struct : L.Anf.Dup.Structure M)
  {n : ℕ} (R : (QF_DT.Language G).Relations n) (xs : Fin n → M) :
  (Dup.copyLeftToRight struct).RelMap ((ϕ.anf).dupR.onRelation R) xs =
    struct.RelMap ((ϕ.anf).dupL.onRelation R) xs := by
  simp [FirstOrder.Language.LHom.dupR, FirstOrder.Language.LHom.dupL,
    FirstOrder.Language.LHom.anf]

lemma copyLeftToRight_containsDatatypes
  (struct : L.Anf.Dup.Structure M)
  (hleft : Dup.containsDatatypesAnf ϕ struct) :
  Dup.containsDatatypesAnf ϕ (Dup.copyLeftToRight struct) := by
  classical
  have hreduct :
      @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Anf.Dup
        ((ϕ.anf).dupL) M (Dup.copyLeftToRight struct) =
      @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Anf.Dup
        ((ϕ.anf).dupL) M struct := by
    ext n f xs <;>
      cases n <;>
      simp [FirstOrder.Language.LHom.reduct, FirstOrder.Language.LHom.dupL,
        FirstOrder.Language.LHom.anf, Dup.copyLeftToRight]
  constructor
  · -- condition (a): containsDatatypes preserved by copyLeftToRight
    rcases hleft.1 with ⟨emb⟩
    exact ⟨by simpa [hreduct] using emb⟩
  · -- condition (b): ANF constant interpretation preserved by copyLeftToRight.
    -- `copyLeftToRight` is the identity on every `.inl _` symbol (both for funMap and
    -- RelMap), and the inline L-reduct in `containsDatatypesAnf` only inspects
    -- `.inl (.inl ·)` symbols. So the goal reduces literally to `hleft.2 t`.
    intro t
    have h := hleft.2 t
    simpa using h

@[simp]
lemma copyLeftToRight_realize_dupR
  (struct : L.Anf.Dup.Structure M)
  {n : ℕ} (f : (QF_DT.Language G).Functions n)
  (ts : Fin n → L.Anf.Dup.Term (Empty ⊕ Fin 0)) :
  FirstOrder.Language.Structure.realize (struct := Dup.copyLeftToRight struct)
      (v := default) (.func ((ϕ.anf).dupR.onFunction f) ts) =
    FirstOrder.Language.Structure.realize (struct := Dup.copyLeftToRight struct)
      (v := default) (.func ((ϕ.anf).dupL.onFunction f) ts) := by
  unfold FirstOrder.Language.Structure.realize
  simp [FirstOrder.Language.Term.realize, FirstOrder.Language.LHom.dupL,
    FirstOrder.Language.LHom.dupR, FirstOrder.Language.LHom.anf]

@[simp]
lemma copyLeftToRight_models_dupR_eq
  (struct : L.Anf.Dup.Structure M)
  (const : L.Anf.Dup.Term (Empty ⊕ Fin 0))
  {n : ℕ} (f : (QF_DT.Language G).Functions n)
  (ts : Fin n → L.Anf.Dup.Term (Empty ⊕ Fin 0)) :
  (Dup.copyLeftToRight struct ⊨ .equal const (.func ((ϕ.anf).dupR.onFunction f) ts)) ↔
    Dup.copyLeftToRight struct ⊨ .equal const (.func ((ϕ.anf).dupL.onFunction f) ts) := by
  classical
  cases n <;>
    simp [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize, FirstOrder.Language.Term.realize,
      FirstOrder.Language.LHom.dupL, FirstOrder.Language.LHom.dupR,
      FirstOrder.Language.LHom.anf, Dup.copyLeftToRight, Anf.Empty0Vars]

theorem copied_model_rewriteSentence_constructor_to
  (struct : L.Anf.Dup.Structure M)
  {l : Nat}
  (const : L.Anf.Dup.Term (Empty ⊕ Fin 0))
  (f : L.Functions l)
  (ts : Fin l → L.Anf.Dup.Term (Empty ⊕ Fin 0))
  (f' : G.Functions l)
  (hpre : constructorPreimage? ϕ f = some f') :
  (Dup.copyLeftToRight struct ⊨
    rewriteSentence ϕ (.equal const (.func (.inl (.inl f)) ts))) →
  (Dup.copyLeftToRight struct ⊨ (.equal const (.func (.inl (.inl f)) ts) : L.Anf.Dup.Sentence)) := by
  classical
  intro h
  -- Step 1: extract `ϕ.onFunction (.inl f') = f` from `hpre`.
  have hϕf' : ϕ.onFunction (.inl f') = f := by
    have hp : constructorPreimage? ϕ f = some f' := hpre
    unfold constructorPreimage? at hp
    by_cases hex : ∃ g : G.Functions l, ϕ.onFunction (.inl g) = f
    · simp [hex] at hp
      have hspec := Classical.choose_spec hex
      rw [← hp]
      exact hspec
    · simp [hex] at hp
  -- Step 2: dupL.anf of `(.inl f')` simplifies to `.inl (.inl (ϕ.onFunction (.inl f')))`,
  --         which by `hϕf'` equals `.inl (.inl f)`.
  have heqf :
      ((ϕ.anf).dupL.onFunction (.inl f') : L.Anf.Dup.Functions l) =
      .inl (.inl f) := by
    simp [FirstOrder.Language.LHom.dupL, FirstOrder.Language.LHom.anf, hϕf']
  -- Step 3: simp the rewritten-sentence model into a conjunction.  The @[simp] lemma
  -- `copyLeftToRight_models_dupR_eq` rewrites the dupR clause into a dupL one, and
  -- `Theory.Model` of a finite union of sentences becomes a conjunction.
  simp only [rewriteSentence, hpre, FirstOrder.Language.Theory.model_iff,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq] at h
  -- After simp, `h` is a `∀ φ, (φ = tester ∨ φ = ctor ∨ ∃ i, φ = sel_i) → ⊨ φ`.
  -- Apply it to the constructor clause.
  have hdupR : Dup.copyLeftToRight struct ⊨
      (.equal const (.func ((ϕ.anf).dupR.onFunction (.inl f')) ts)
        : L.Anf.Dup.Sentence) :=
    h _ (Or.inl (Or.inr rfl))
  -- Convert dupR → dupL via the @[simp] lemma `copyLeftToRight_models_dupR_eq`.
  have hdupL : Dup.copyLeftToRight struct ⊨
      (.equal const (.func ((ϕ.anf).dupL.onFunction (.inl f')) ts)
        : L.Anf.Dup.Sentence) :=
    (copyLeftToRight_models_dupR_eq (ϕ := ϕ) (struct := struct)
      (const := const) (f := .inl f') (ts := ts)).1 hdupR
  rw [heqf] at hdupL
  exact hdupL

/-- The hard `←` direction of the constructor-elimination iff.

    Even with the ANF-shape hypothesis (`hconst`/`hts`), this requires deriving
    the tester clause `RelMap (Tester f') const`, the right-copy constructor clause
    `.equal const (right-copy f' ts)`, and the selector clauses
    `.equal (ts i) (selector_i const)` from the single original equation
    `const = func (.inl (.inl f)) ts`.

    The reasoning sketch: by `hconst`/`hts` the values of `const` and each `ts i`
    are realizations of L-ground terms; by condition (b) of `containsDatatypesAnf`
    these realizations equal the corresponding values in the L-reduct; and by
    `containsDatatypes` the QF_DT structure embeds into that reduct.  The tester
    holds because the QF_DT structure interprets `Tester f'` as "is in the image
    of `Constructor f'`" (true here by the equation), and selectors then recover
    the components.

    Discharging the obligation requires the additional fact that the underlying
    ground terms `c` (in `hconst : const = anfConst c`) and each `cs i` (in
    `hts i : ts i = anfConst (cs i)`) are themselves in the ϕ-image (i.e., are
    G-fragment ground terms).  The issue is not that condition (b) leaves the
    LHS value unconstrained: it identifies the values of `const` and `ts i` with
    realizations of specific L-ground terms.  The missing step is that
    `containsDatatypes` only controls the reduct on tuples already lying in the
    image of the QF_DT embedding.  If some `ts i` denotes an element outside that
    image, the equation

      `const = func (.inl (.inl f)) ts`

    is evaluated on an off-image tuple, and the reduct may send such a tuple to
    an arbitrary element (possibly even one in the image).  So from the equation
    alone we cannot conclude that `const` is the image of a `Constructor f'`
    application, nor that the selector clauses recover the `ts i` values.

    Currently left as a single sorry pending the design of the strengthened
    G-fragment ANF-shape predicate (see plan file). -/
theorem copied_model_rewriteSentence_constructor_from
  (struct : L.Anf.Dup.Structure M)
  (hleft : Dup.containsDatatypesAnf ϕ struct)
  {l : Nat}
  (const : L.Anf.Dup.Term (Empty ⊕ Fin 0))
  (f : L.Functions l)
  (ts : Fin l → L.Anf.Dup.Term (Empty ⊕ Fin 0))
  (f' : G.Functions l)
  (hpre : constructorPreimage? ϕ f = some f')
  (hconst : isAnfConst const)
  (hts : ∀ i, isAnfConst (ts i)) :
  (Dup.copyLeftToRight struct ⊨ (.equal const (.func (.inl (.inl f)) ts) : L.Anf.Dup.Sentence)) →
  (Dup.copyLeftToRight struct ⊨
    rewriteSentence ϕ (.equal const (.func (.inl (.inl f)) ts))) := by
  sorry

theorem copied_model_rewriteSentence_constructor_iff
  (struct : L.Anf.Dup.Structure M)
  (hleft : Dup.containsDatatypesAnf ϕ struct)
  {l : Nat}
  (const : L.Anf.Dup.Term (Empty ⊕ Fin 0))
  (f : L.Functions l)
  (ts : Fin l → L.Anf.Dup.Term (Empty ⊕ Fin 0))
  (f' : G.Functions l)
  (hpre : constructorPreimage? ϕ f = some f')
  (hconst : isAnfConst const)
  (hts : ∀ i, isAnfConst (ts i)) :
  (Dup.copyLeftToRight struct ⊨
    rewriteSentence ϕ (.equal const (.func (.inl (.inl f)) ts))) ↔
    Dup.copyLeftToRight struct ⊨ .equal const (.func (.inl (.inl f)) ts) := by
  refine ⟨?_, ?_⟩
  · exact copied_model_rewriteSentence_constructor_to (ϕ := ϕ)
      (struct := struct) (const := const) (f := f) (ts := ts)
      (f' := f') hpre
  · exact copied_model_rewriteSentence_constructor_from (ϕ := ϕ)
      (struct := struct) (hleft := hleft) (const := const) (f := f) (ts := ts)
      (f' := f') hpre hconst hts

theorem copied_model_rewriteSentence_iff
  (struct : L.Anf.Dup.Structure M)
  (hleft : Dup.containsDatatypesAnf ϕ struct)
  (γ : L.Anf.Dup.Sentence)
  (hshape : isAnfShapedSentence (L := L) γ) :
  (Dup.copyLeftToRight struct ⊨ rewriteSentence ϕ γ) ↔
    Dup.copyLeftToRight struct ⊨ γ := by
  classical
  cases γ with
  | falsum =>
    simp [rewriteSentence]
  | rel R ts =>
    simp [rewriteSentence]
  | imp φ ψ =>
    simp [rewriteSentence]
  | all φ =>
    simp [rewriteSentence]
  | equal const t =>
    cases t with
    | var v =>
        simp [rewriteSentence]
    | func f ts =>
        cases f with
        | inl f =>
            cases f with
            | inl f =>
                cases hpre : constructorPreimage? ϕ f with
                | some f' =>
                    have hshape' : isAnfConst const ∧ ∀ i, isAnfConst (ts i) := by
                      simpa [isAnfShapedSentence] using hshape
                    exact copied_model_rewriteSentence_constructor_iff
                      (ϕ := ϕ) (struct := struct) (hleft := hleft)
                      (const := const) (f := f) (ts := ts) (f' := f') hpre
                      hshape'.1 hshape'.2
                | none =>
                    simp [rewriteSentence, hpre]
            | inr f =>
                simp [rewriteSentence]
        | inr f =>
            simp [rewriteSentence]

theorem copied_model_rewrite_iff
  (struct : L.Anf.Dup.Structure M)
  (hleft : Dup.containsDatatypesAnf ϕ struct)
  (hshape : isAnfShapedTheory (L := L) Γ) :
  (Dup.copyLeftToRight struct ⊨ rewrite ϕ Γ) ↔ Dup.copyLeftToRight struct ⊨ Γ := by
  classical
  letI : L.Anf.Dup.Structure M := Dup.copyLeftToRight struct
  constructor
  · intro h
    have h' :=
      (FirstOrder.Language.Theory.model_iff (T := rewrite ϕ Γ)).1 (by simpa using h)
    refine (FirstOrder.Language.Theory.model_iff (T := Γ)).2 ?_
    intro γ hγ
    have hrewrite : Dup.copyLeftToRight struct ⊨ rewriteSentence ϕ γ := by
      refine (FirstOrder.Language.Theory.model_iff (T := rewriteSentence ϕ γ)).2 ?_
      intro γ' hγ'
      exact h' _ (Set.mem_iUnion₂.mpr ⟨γ, hγ, hγ'⟩)
    exact (copied_model_rewriteSentence_iff (ϕ := ϕ)
      (struct := struct) (hleft := hleft) γ (hshape γ hγ)).1 hrewrite
  · intro h
    have h' :=
      (FirstOrder.Language.Theory.model_iff (T := Γ)).1 (by simpa using h)
    refine (FirstOrder.Language.Theory.model_iff (T := rewrite ϕ Γ)).2 ?_
    intro γ hγ
    rcases (by simpa [rewrite] using hγ) with ⟨γ0, hγ0, hγ'⟩
    have hrewrite : Dup.copyLeftToRight struct ⊨ rewriteSentence ϕ γ0 :=
      (copied_model_rewriteSentence_iff (ϕ := ϕ)
        (struct := struct) (hleft := hleft) γ0 (hshape γ0 hγ0)).2 (h' γ0 hγ0)
    exact (FirstOrder.Language.Theory.model_iff (T := rewriteSentence ϕ γ0)).1 hrewrite _ hγ'

/-- The `rewrite` operation preserves ANF-shape of the theory.

    Each clause produced by `rewriteSentence` is either the original clause (in
    pass-through cases), a tester relation, a right-copy constructor equation
    (still ANF-shaped), or a selector equation `(ts i) = selector(const)` whose
    LHS is already an ANF constant by `hshape` and whose RHS is a function
    application to an ANF constant — also ANF-shaped.

    The proof is structural on `rewriteSentence`; left as a focused obligation
    pending stabilization of the `isAnfShapedSentence` predicate. -/
theorem rewrite_preserves_anfShape
  (Γ : L.Anf.Dup.Theory)
  (hshape : isAnfShapedTheory (L := L) Γ) :
  isAnfShapedTheory (L := L) (rewrite ϕ Γ) := by
  classical
  intro γ' hγ'
  rcases (by simpa [rewrite] using hγ') with ⟨γ, hγ, hmem⟩
  -- Inspect the structure of γ to determine what rewriteSentence produced.
  -- The only non-trivial case is `.equal const (.func (.inl (.inl f)) ts)` with
  -- `constructorPreimage? ϕ f = some f'`, which produces tester/dupR-equal/selector
  -- sentences — none of which match the `.func (.inl (.inl _))` head pattern of
  -- `isAnfShapedSentence`, so they are vacuously ANF-shaped.  All other cases pass
  -- the original sentence through unchanged.
  cases γ with
  | falsum =>
    simp [rewriteSentence] at hmem; subst hmem; trivial
  | rel R ts =>
    simp [rewriteSentence] at hmem; subst hmem; trivial
  | imp φ ψ =>
    simp [rewriteSentence] at hmem; subst hmem; trivial
  | all φ =>
    simp [rewriteSentence] at hmem; subst hmem; trivial
  | equal const t =>
    cases t with
    | var v =>
        simp [rewriteSentence] at hmem; subst hmem
        exact hshape _ hγ
    | func f ts =>
        cases f with
        | inl f =>
            cases f with
            | inl f =>
                cases hpre : constructorPreimage? ϕ f with
                | some f' =>
                    -- γ' is one of: tester (rel), dupR-equal, or a selector equation.
                    -- All have heads not matching `.func (.inl (.inl _))`, so
                    -- `isAnfShapedSentence γ'` reduces to `True`.
                    simp only [rewriteSentence, hpre,
                      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                      Set.mem_setOf_eq] at hmem
                    rcases hmem with ((heq | heq) | ⟨i, heq⟩) <;>
                      subst heq <;>
                      simp [isAnfShapedSentence,
                        FirstOrder.Language.LHom.dupR,
                        FirstOrder.Language.LHom.anf]
                | none =>
                    simp [rewriteSentence, hpre] at hmem; subst hmem
                    exact hshape _ hγ
            | inr f =>
                simp [rewriteSentence] at hmem; subst hmem
                exact hshape _ hγ
        | inr f =>
            simp [rewriteSentence] at hmem; subst hmem
            exact hshape _ hγ

theorem preserves_consistentLhs_imp_consistentRhs (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L)
  (hshape : isAnfShapedTheory (L := L) Γ) :
  Dup.models_imp.{w} Γ ϕ → Dup.models_imp.{w} (rewrite ϕ Γ) ϕ := by
  intro hconsistent M struct h
  rcases h with ⟨hleft, hsat⟩
  -- Goal: copyLeftToRight struct ⊨ rewrite ϕ Γ
  -- Strategy: convert hsat (struct ⊨ rewrite Γ) to (struct ⊨ Γ) using
  -- copied_model_rewrite_iff applied to struct itself (NOT copyLeftToRight struct).
  -- But copied_model_rewrite_iff requires Dup.copyLeftToRight struct on its LHS, so
  -- this still requires care. The cleanest path: apply hconsistent to copyLeftToRight
  -- struct, after first deriving copyLeftToRight struct ⊨ Γ from hsat via the iff.
  --
  -- Note: with the new shape hypothesis the iff is strong enough to break the prior
  -- circularity, modulo the still-sorried constructor `_from` direction.
  have hcopyrew : Dup.copyLeftToRight struct ⊨ rewrite ϕ Γ := by
    -- BLOCKED for the same reason as `copied_model_rewriteSentence_constructor_from`.
    --
    -- Conceptual obstruction:  We need to prove `copyLeftToRight struct ⊨ rewrite ϕ Γ`.
    -- The natural strategy splits into:
    --   (i)  derive `copyLeftToRight struct ⊨ Γ` from `hsat : struct ⊨ rewrite ϕ Γ`,
    --   (ii) apply `copied_model_rewrite_iff hshape` (the now-shape-strengthened iff)
    --        to convert back to `copyLeftToRight struct ⊨ rewrite ϕ Γ`.
    -- Step (ii) is fine.  Step (i) requires, for each constructor sentence
    -- `γ = .equal const (.func (.inl (.inl f)) ts) ∈ Γ`, deriving the original equation
    -- `copyLeftToRight struct ⊨ γ` from the rewritten dupR-equal/tester/selector clauses
    -- `struct ⊨ rewrite γ`.  Concretely: in `copyLeftToRight struct`, the dupR-equal
    -- becomes the dupL-equal (= the original γ), so we'd need
    --     copyLeftToRight struct ⊨ rewrite γ
    -- which is the goal — circular.
    --
    -- The only escape is to derive `copyLeftToRight struct ⊨ γ` *directly* from
    -- `struct ⊨ rewrite γ` via the tester + selector clauses (a semantic argument
    -- through `containsDatatypes`).  This is exactly the work done in `_from`, and
    -- it requires the same strengthening: the ANF constants must denote G-fragment
    -- ground terms (in the image of `ϕ`) so that condition (b) of `containsDatatypesAnf`
    -- and the QF_DT embedding line up.  Without that, the tester/selector facts in
    -- `struct` don't transfer to facts about `realize const` in the embedding.
    --
    -- Resolution: discharge once `isAnfConst` is strengthened to require ϕ-image
    -- ground terms (the "G-fragment ANF-shape" predicate) AND `_from` is proved.
    sorry
  exact hcopyrew

theorem strongEquisatisfiability (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L)
  (hshape : isAnfShapedTheory (L := L) Γ)
  (hconsistent: Dup.models_imp.{w} Γ ϕ):
  (∃ struct: L.Anf.Dup.Structure M,
    Dup.containsDatatypesAnf ϕ struct ∧ struct ⊨ rewrite ϕ Γ) ↔
  (∃ struct: L.Anf.Dup.Structure M,
    Dup.containsDatatypesAnf ϕ struct ∧ struct ⊨ Γ)
  := by
  have hconsistent' : Dup.models_imp Γ ϕ := by
    intro M struct h
    exact hconsistent (M := M) (struct := struct) h
  constructor
  · rintro ⟨struct, hleft, hsat⟩
    have hconsistent' : Dup.models_imp (rewrite ϕ Γ) ϕ :=
      preserves_consistentLhs_imp_consistentRhs (Γ := Γ) (ϕ := ϕ) hshape hconsistent
    have hcopyrewrite : Dup.copyLeftToRight struct ⊨ rewrite ϕ Γ :=
      hconsistent' _ _ ⟨hleft, hsat⟩
    have hcopyΓ : Dup.copyLeftToRight struct ⊨ Γ :=
      (copied_model_rewrite_iff (Γ := Γ) (ϕ := ϕ)
        (struct := struct) (hleft := hleft) hshape).1 hcopyrewrite
    exact ⟨Dup.copyLeftToRight struct,
      copyLeftToRight_containsDatatypes (ϕ := ϕ) (struct := struct) hleft,
      hcopyΓ⟩
  · rintro ⟨struct, hleft, hsat⟩
    have hcopyΓ : Dup.copyLeftToRight struct ⊨ Γ :=
      hconsistent' _ _ ⟨hleft, hsat⟩
    have hcopyrewrite : Dup.copyLeftToRight struct ⊨ rewrite ϕ Γ :=
      (copied_model_rewrite_iff (Γ := Γ) (ϕ := ϕ)
        (struct := struct) (hleft := hleft) hshape).2 hcopyΓ
    exact ⟨Dup.copyLeftToRight struct,
      copyLeftToRight_containsDatatypes (ϕ := ϕ) (struct := struct) hleft,
      hcopyrewrite⟩

theorem equisatisfiability (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L)
    (hshape : isAnfShapedTheory (L := L) Γ)
    (hconsistent: Dup.models_imp.{w} Γ ϕ):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Dup.containsDatatypesAnf ϕ struct ∧ struct ⊨ rewrite ϕ Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Dup.containsDatatypesAnf ϕ struct ∧ struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiability Γ ϕ hshape hconsistent

end R5_A_ConstructorElim
