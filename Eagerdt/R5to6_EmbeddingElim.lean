import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.Freeness

namespace R5to6_EmbeddingElim

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

namespace R5A_ConstructorElim

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

noncomputable def constructorPreimage?
    (ϕ : (QF_DT.Language G) →ᴸ L)
    {l : Nat}
    (f : L.Functions l) : Option (G.Functions l) := by
  by_cases h : ∃ f' : G.Functions l, ϕ.onFunction (.inl f') = f
  . exact some (Classical.choose h)
  . exact none

noncomputable def rewriteSentence
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (γ : L.Anf.Sentence) : L.Anf.Theory :=
  match γ with
  | .equal const (.func (.inl f) ts) =>
      match constructorPreimage? ϕ f with
      | some f' =>
          {
            .rel ((ϕ.anf).onRelation (QF_DT.Tester.embed ⟨_, f'⟩))
              (fun _ => const),
            .equal const (.func ((ϕ.anf).onFunction (.inl f')) ts)
          } ∪
          { γ' | ∃ i : Fin _, γ' =
              .equal (ts i)
                (.func
                  ((ϕ.anf).onFunction
                    (QF_DT.Selector.embed ⟨_, f', i⟩))
                  (fun _ => const)) }
      | none => {γ}
  | _ => {γ}

def rewrite (Γ: L.Anf.Theory) := ⋃ γ ∈ Γ, rewriteSentence ϕ γ
end R5A_ConstructorElim

namespace R6_1_6_2_TesterElim

variable {G L : FirstOrder.Language}
variable {α : Type u}
variable {β : Type v}
variable (t s : L.Term α)
variable (φ ψ : L.Formula α)
variable (Γ : L.Anf.Theory)
variable (ϕ: (QF_DT.Language G) →ᴸ L)
variable {M: Type w}

def mentionedConstantsTerm {n : ℕ} : L.Anf.Term (Empty ⊕ Fin n) → Set (L.Anf.Functions 0)
  | .var _ => {}
  | .func (l := 0) f _ts => Set.singleton f
  | .func (l := Nat.succ _) _f ts => ⋃ i, mentionedConstantsTerm (ts i)

def mentionedConstantsBoundedFormula {n: ℕ} (φ : L.Anf.BoundedFormula Empty n): Set (L.Anf.Functions 0) :=
  match φ with
  | .falsum => {}
  | .equal t₁ t₂ => mentionedConstantsTerm t₁ ∪ mentionedConstantsTerm t₂
  | .rel _R ts => ⋃ i, mentionedConstantsTerm (ts i)
  | .imp φ₁ φ₂ => mentionedConstantsBoundedFormula φ₁ ∪ mentionedConstantsBoundedFormula φ₂
  | .all φ => mentionedConstantsBoundedFormula φ

def mentionedConstants :=
  ⋃ γ ∈ Γ, mentionedConstantsBoundedFormula γ

/-- The tester atom: a sentence asserting that tester `tst` holds of the
    constant symbol `c` (applied to the empty argument list). -/
noncomputable def testerAtom
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0)
    (tst : QF_DT.Tester G) : L.Anf.Sentence :=
  .rel ((ϕ.anf).onRelation (QF_DT.Tester.embed tst))
       (fun _ => .func c default)

/-- For a fixed constant `c`, the sentence asserting that tester `tst` holds
    and every other tester in `QF_DT.Tester G` does not. Requires `G` to have
    finitely many constructors so the conjunction over all other testers is
    well-defined. -/
noncomputable def exactlyThisTester
    [Finite (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0)
    (tst : QF_DT.Tester G) : L.Anf.Sentence :=
  testerAtom ϕ c tst ⊓
    FirstOrder.Language.BoundedFormula.iInf
      (fun tst' : {t : QF_DT.Tester G // t ≠ tst} =>
        (testerAtom ϕ c tst'.val).not)

/-- The "exactly one tester is true" sentence for constant `c`: a disjunction over
    all testers `tst` of the sentence asserting `tst` is the unique true one. -/
noncomputable def exactlyOneTesterTrue
    [Finite (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0) : L.Anf.Sentence :=
  FirstOrder.Language.BoundedFormula.iSup (exactlyThisTester ϕ c)

/-- The set of exclusivity axioms generated for a given input theory: one
    `exactlyOneTesterTrue` sentence per mentioned constant. -/
noncomputable def exclusivityTheory
    [Finite (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (Γ : L.Anf.Theory) : L.Anf.Theory :=
  (fun c => exactlyOneTesterTrue ϕ c) '' (mentionedConstants Γ)

-- For every zero-ary f, (t is f) iff (f == t)
noncomputable def testerSemanticsForConstant
    [Finite (G.Functions 0)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0) : L.Anf.Sentence :=
  FirstOrder.Language.BoundedFormula.iInf (fun f : G.Functions 0 =>
    let tester : L.Anf.Sentence := testerAtom ϕ c ⟨0, f⟩
    let eqConst : L.Anf.Sentence :=
      .equal (.func c default) (.func ((ϕ.anf).onFunction (.inl f)) default)
    (tester.imp eqConst) ⊓ (eqConst.imp tester))

-- for each constant symbol (0-ary function) in G,
noncomputable def constantsTheory
    [Finite (G.Functions 0)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (Γ : L.Anf.Theory) : L.Anf.Theory :=
  (fun c => testerSemanticsForConstant ϕ c) '' (mentionedConstants Γ)

/-- The rewrite: the original theory plus one exclusivity axiom per mentioned
    constant. No new constructor or selector equations are generated here;
    those were handled in the earlier R5A/R5B passes. -/
noncomputable def rewrite
    [Finite (QF_DT.Tester G)]
  [Finite (G.Functions 0)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (Γ : L.Anf.Theory) : L.Anf.Theory :=
  Γ ∪ exclusivityTheory ϕ Γ ∪ constantsTheory ϕ Γ


/-- Realizing `testerAtom ϕ c tst` is equivalent to the underlying `RelMap`
    holding on the interpretation of `c`. -/
theorem testerAtom_realize
    {G L : FirstOrder.Language} {M : Type w}
    (struct : L.Anf.Structure M)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0)
    (tst : QF_DT.Tester G) :
    (struct ⊨ testerAtom ϕ c tst) ↔
    struct.RelMap ((ϕ.anf).onRelation (QF_DT.Tester.embed tst))
                  (fun _ => struct.funMap c default) := by
  let g : Fin 0 → M := fun j =>
    FirstOrder.Language.Term.realize
      (Sum.elim (default : Empty → M) (default : Fin 0 → M))
      ((default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0)) j)
  have hrel :
      (struct ⊨ testerAtom ϕ c tst) ↔
      struct.RelMap ((ϕ.anf).onRelation (QF_DT.Tester.embed tst))
        (fun _ => struct.funMap c g) := by
    simpa [testerAtom, FirstOrder.Language.Sentence.Realize,
        FirstOrder.Language.Formula.Realize,
        FirstOrder.Language.Relations.boundedFormula, g]
      using (FirstOrder.Language.BoundedFormula.realize_rel
        (L := L.Anf)
        (M := M)
        (v := (default : Empty → M))
        (xs := (default : Fin 0 → M))
        (R := (ϕ.anf).onRelation (QF_DT.Tester.embed tst))
        (ts := fun _ => (FirstOrder.Language.Term.func c default)))
  have hg : g = (default : Fin 0 → M) := by
    funext j
    exact Fin.elim0 j
  constructor
  · intro h
    have h' := hrel.mp h
    simpa [hg] using h'
  · intro h
    have h' : struct.RelMap ((ϕ.anf).onRelation (QF_DT.Tester.embed tst))
        (fun _ => struct.funMap c g) := by
      simpa [hg] using h
    exact hrel.mpr h'

/-- Helper: unfolding `exactlyThisTester` into its conjunction form. -/
theorem exactlyThisTester_realize
    {G L : FirstOrder.Language} {M : Type w}
    [Finite (QF_DT.Tester G)]
    (struct : L.Anf.Structure M)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0)
    (tst : QF_DT.Tester G) :
    (struct ⊨ exactlyThisTester ϕ c tst) ↔
    (struct ⊨ testerAtom ϕ c tst) ∧
    ∀ tst' : QF_DT.Tester G, tst' ≠ tst →
      ¬(struct ⊨ testerAtom ϕ c tst') := by
  classical
  let _ := Fintype.ofFinite {t : QF_DT.Tester G // t ≠ tst}
  simp only [exactlyThisTester, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.iInf,
    FirstOrder.Language.BoundedFormula.realize_foldr_inf]
  constructor
  · intro h
    rcases h with ⟨htrue, hall⟩
    refine ⟨htrue, ?_⟩
    intro tst' hne
    have hmem : (testerAtom ϕ c tst').not ∈
        List.map (fun tst' : {t : QF_DT.Tester G // t ≠ tst} =>
          (testerAtom ϕ c tst'.val).not)
          ((Finset.univ : Finset {t : QF_DT.Tester G // t ≠ tst}).toList) := by
      refine List.mem_map.mpr ?_
      refine ⟨⟨tst', hne⟩, ?_, rfl⟩
      simp
    have hnot := hall _ hmem
    simpa [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize] using hnot
  · intro h
    rcases h with ⟨htrue, hfalse⟩
    refine ⟨htrue, ?_⟩
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨tst', _, htst'⟩
    rcases tst' with ⟨tst', hne⟩
    subst htst'
    have hnot : ¬(struct ⊨ testerAtom ϕ c tst') := hfalse tst' hne
    simpa [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize] using hnot

/-- Realization of `exactlyOneTesterTrue` gives a witnessing tester. -/
theorem exactlyOneTesterTrue_realize
    {G L : FirstOrder.Language} {M : Type w}
    [Finite (QF_DT.Tester G)]
    (struct : L.Anf.Structure M)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0) :
    (struct ⊨ exactlyOneTesterTrue ϕ c) ↔
    ∃ tst : QF_DT.Tester G, struct ⊨ exactlyThisTester ϕ c tst := by
  classical
  simp only [exactlyOneTesterTrue, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.iSup,
    FirstOrder.Language.BoundedFormula.realize_foldr_sup]
  constructor
  · intro h
    rcases h with ⟨φ, hφmem, hφ⟩
    rcases List.mem_map.mp hφmem with ⟨tst, _, htst⟩
    subst htst
    exact ⟨tst, hφ⟩
  · rintro ⟨tst, htst⟩
    refine ⟨exactlyThisTester ϕ c tst, ?_, htst⟩
    refine List.mem_map.mpr ?_
    refine ⟨tst, ?_, rfl⟩
    simp

/-- From `exactlyOneTesterTrue`, extract existence: at least one tester is true
    (in terms of the underlying `RelMap`). -/
theorem exactlyOneTesterTrue_exists
    {G L : FirstOrder.Language} {M : Type w}
    [Finite (QF_DT.Tester G)]
    (struct : L.Anf.Structure M)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0)
    (h : struct ⊨ exactlyOneTesterTrue ϕ c) :
    ∃ tst : QF_DT.Tester G,
      struct.RelMap ((ϕ.anf).onRelation (QF_DT.Tester.embed tst))
                    (fun _ => struct.funMap c default) := by
  rcases (exactlyOneTesterTrue_realize struct ϕ c).mp h with ⟨tst, htst⟩
  refine ⟨tst, ?_⟩
  exact (testerAtom_realize struct ϕ c tst).mp ((exactlyThisTester_realize struct ϕ c tst).mp htst).1

/-- From `exactlyOneTesterTrue`, extract uniqueness: no two distinct testers
    are simultaneously true for the interpretation of `c`. -/
theorem exactlyOneTesterTrue_unique
    {G L : FirstOrder.Language} {M : Type w}
    [Finite (QF_DT.Tester G)]
    (struct : L.Anf.Structure M)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0)
    (h : struct ⊨ exactlyOneTesterTrue ϕ c)
    (tst₁ tst₂ : QF_DT.Tester G)
    (h₁ : struct.RelMap ((ϕ.anf).onRelation (QF_DT.Tester.embed tst₁))
                        (fun _ => struct.funMap c default))
    (h₂ : struct.RelMap ((ϕ.anf).onRelation (QF_DT.Tester.embed tst₂))
                        (fun _ => struct.funMap c default)) :
    tst₁ = tst₂ := by
  rcases (exactlyOneTesterTrue_realize struct ϕ c).mp h with ⟨tst, htst⟩
  rcases (exactlyThisTester_realize struct ϕ c tst).mp htst with ⟨_, hfalse⟩
  have heq1 : tst₁ = tst := by
    by_contra hne
    exact hfalse tst₁ hne ((testerAtom_realize struct ϕ c tst₁).mpr h₁)
  have heq2 : tst₂ = tst := by
    by_contra hne
    exact hfalse tst₂ hne ((testerAtom_realize struct ϕ c tst₂).mpr h₂)
  exact heq1.trans heq2.symm

/-- The active witness tester for an ANF constant `c`, given a witness model
    `struct` that already satisfies `exactlyOneTesterTrue ϕ c` (which holds
    for every `c ∈ mentionedConstants Γ` of the rewritten theory).

    When `struct ⊨ exactlyOneTesterTrue ϕ c`, this is the unique tester whose
    underlying `RelMap` holds at the interpretation of `c` in `struct`. When
    that hypothesis fails, the value is unspecified (provided by
    `Classical.choice` from a default tester instance, falling back through
    `Nonempty (QF_DT.Tester G)`).

    The corresponding active witness *constructor skeleton* for `c` is just
    `(activeWitnessTester struct ϕ c).2 : G.Functions _`; the plan treats
    that projection as the constructor symbol determined by the tester. -/
noncomputable def activeWitnessTester
    {G L : FirstOrder.Language} {M : Type w}
    [Finite (QF_DT.Tester G)]
    (struct : L.Anf.Structure M)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0) [Nonempty (QF_DT.Tester G)] : QF_DT.Tester G :=
  open Classical in
  if h : ∃ tst : QF_DT.Tester G,
      struct.RelMap ((ϕ.anf).onRelation (QF_DT.Tester.embed tst))
                    (fun _ => struct.funMap c default)
    then h.choose
    else Classical.arbitrary _

/-- Spec for `activeWitnessTester`: when `struct ⊨ exactlyOneTesterTrue ϕ c`,
    the chosen tester really is the one true at `c`'s interpretation. -/
theorem activeWitnessTester_holds
    {G L : FirstOrder.Language} {M : Type w}
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    (struct : L.Anf.Structure M)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0)
    (h : struct ⊨ exactlyOneTesterTrue ϕ c) :
    struct.RelMap ((ϕ.anf).onRelation
        (QF_DT.Tester.embed (activeWitnessTester struct ϕ c)))
      (fun _ => struct.funMap c default) := by
  classical
  obtain ⟨tst, htst⟩ := exactlyOneTesterTrue_exists struct ϕ c h
  have hex : ∃ tst : QF_DT.Tester G,
      struct.RelMap ((ϕ.anf).onRelation (QF_DT.Tester.embed tst))
                    (fun _ => struct.funMap c default) :=
    ⟨tst, htst⟩
  unfold activeWitnessTester
  rw [dif_pos hex]
  exact hex.choose_spec

/-- Uniqueness: when `struct ⊨ exactlyOneTesterTrue ϕ c`, the active tester is
    the unique tester whose underlying `RelMap` holds at `c`'s interpretation. -/
theorem activeWitnessTester_unique
    {G L : FirstOrder.Language} {M : Type w}
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    (struct : L.Anf.Structure M)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (c : L.Anf.Functions 0)
    (h : struct ⊨ exactlyOneTesterTrue ϕ c)
    {tst : QF_DT.Tester G}
    (htst : struct.RelMap ((ϕ.anf).onRelation (QF_DT.Tester.embed tst))
                          (fun _ => struct.funMap c default)) :
    tst = activeWitnessTester struct ϕ c :=
  exactlyOneTesterTrue_unique struct ϕ c h tst (activeWitnessTester struct ϕ c)
    htst (activeWitnessTester_holds struct ϕ c h)

/-- Class invariance: same-class constants share the same active witness
    tester. This is a structural fact about `activeWitnessTester` because
    its `Classical.choose` proposition only depends on `funMap c default`. -/
theorem activeWitnessTester_class_invariant
    {G L : FirstOrder.Language} {M : Type w}
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    {struct : L.Anf.Structure M}
    {ϕ : (QF_DT.Language G) →ᴸ L}
    {c d : L.Anf.Functions 0}
    (h : struct.funMap c default = struct.funMap d default) :
    activeWitnessTester struct ϕ c = activeWitnessTester struct ϕ d := by
  unfold activeWitnessTester
  rw [h]

end R6_1_6_2_TesterElim

def rewrite [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)] :=
  R5A_ConstructorElim.rewrite ϕ ∘ R6_1_6_2_TesterElim.rewrite ϕ

namespace R5A_ConstructorElim

/-- For any list of sentences `lst`, the `foldr (· ⊔ ·) ⊥`-built sentence
    has top-level constructor either `.falsum` (empty list) or `.imp` (cons),
    so it never matches the `.equal const (.func (.inl _) _)` pattern of
    `R5A_ConstructorElim.rewriteSentence`, which therefore returns the
    singleton `{γ}`. -/
private lemma rewriteSentence_foldr_sup
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (lst : List L.Anf.Sentence) :
    R5A_ConstructorElim.rewriteSentence ϕ
        (lst.foldr (· ⊔ ·) (⊥ : L.Anf.BoundedFormula Empty 0)) =
      {lst.foldr (· ⊔ ·) (⊥ : L.Anf.BoundedFormula Empty 0)} := by
  induction lst with
  | nil => rfl
  | cons head tail _ih => rfl

/-- The `iSup`-built exclusivity sentence is preserved by R5A's
    sentence rewrite. -/
lemma rewriteSentence_exactlyOneTesterTrue
    [Finite (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L) (c : L.Anf.Functions 0) :
    R5A_ConstructorElim.rewriteSentence ϕ
        (R6_1_6_2_TesterElim.exactlyOneTesterTrue ϕ c) =
      {R6_1_6_2_TesterElim.exactlyOneTesterTrue ϕ c} := by
  classical
  unfold R6_1_6_2_TesterElim.exactlyOneTesterTrue
         FirstOrder.Language.BoundedFormula.iSup
  exact rewriteSentence_foldr_sup ϕ _

end R5A_ConstructorElim

/-- Membership of the per-constant exclusivity sentence in the outer
    rewrite: for any `c ∈ mentionedConstants Γ`, the sentence
    `exactlyOneTesterTrue ϕ c` lives in `R5to6_EmbeddingElim.rewrite ϕ Γ`. -/
lemma exactlyOneTesterTrue_mem_rewrite
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (ϕ : (QF_DT.Language G) →ᴸ L) (Γ : L.Anf.Theory)
    {c : L.Anf.Functions 0}
    (hc : c ∈ R6_1_6_2_TesterElim.mentionedConstants Γ) :
    R6_1_6_2_TesterElim.exactlyOneTesterTrue ϕ c ∈
      R5to6_EmbeddingElim.rewrite ϕ Γ := by
  classical
  -- First place the sentence in the inner R6 rewrite.
  have hR6 : R6_1_6_2_TesterElim.exactlyOneTesterTrue ϕ c ∈
      R6_1_6_2_TesterElim.rewrite ϕ Γ := by
    unfold R6_1_6_2_TesterElim.rewrite
    refine Set.mem_union_left _ ?_
    refine Set.mem_union_right _ ?_
    exact ⟨c, hc, rfl⟩
  -- Then lift through the outer R5A rewrite using the singleton lemma.
  show R6_1_6_2_TesterElim.exactlyOneTesterTrue ϕ c ∈
      R5A_ConstructorElim.rewrite ϕ (R6_1_6_2_TesterElim.rewrite ϕ Γ)
  unfold R5A_ConstructorElim.rewrite
  refine Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hR6, ?_⟩⟩
  rw [R5A_ConstructorElim.rewriteSentence_exactlyOneTesterTrue]
  exact rfl

/-- The witness model `struct_w` of the rewritten theory satisfies the
    per-constant exclusivity sentence for every `c ∈ mentionedConstants Γ`.
    This is the entry point used by `commit_exists` to invoke
    `activeWitnessTester` on each class representative. -/
theorem exactlyOneTesterTrue_in_witness
    {G L : FirstOrder.Language} {M : Type w}
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (struct_w : L.Anf.Structure M)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (Γ : L.Anf.Theory)
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    {c : L.Anf.Functions 0}
    (hc : c ∈ R6_1_6_2_TesterElim.mentionedConstants Γ) :
    struct_w ⊨ R6_1_6_2_TesterElim.exactlyOneTesterTrue ϕ c :=
  hw_sat.realize_of_mem _ (exactlyOneTesterTrue_mem_rewrite ϕ Γ hc)

/-! ## Model construction (hard direction of equisatisfiability)

The hard (`→`) direction of `equisatisfiability` says:

  if there exists a witness model `(M, struct)` of `rewrite ϕ Γ` that is
  infinitely acyclic in `ϕ.anf`, then there exists a model of the original
  theory `Γ` whose carrier admits an embedding from the QF_DT term model on
  `G.GroundTerm` (i.e. `containsDatatypes ϕ.anf`).

Following `.github/prompts/plan-modelConstruction.prompt.md`, the proof
proceeds by a deterministic state machine that consumes the residual ANF
query while building a partial assignment of ANF constants to ground terms in
`G.GroundTerm`. The recursion measure is the list of *non-fixed* equivalence
classes computed from the witness model.

Below we set up the data types (`PartialAssignment`, `State`), the
satisfiability predicate (`Realizable`), and the `reduce` / `reduce_sound` /
`solve` skeleton. -/

namespace ModelConstruction

variable {G L : FirstOrder.Language}
variable (ϕ : (QF_DT.Language G) →ᴸ L)
variable (Γ : L.Anf.Theory)
variable {Mw : Type w} (struct_w : L.Anf.Structure Mw)

/-- A partial assignment maps (some of the) ANF constants to ground terms in
    `G.GroundTerm`. Redundant entries are allowed: several pairs may represent
    constants from the same witness equivalence class. -/
abbrev PartialAssignment :=
  List (L.Anf.Functions 0 × G.GroundTerm)

/-- The deterministic state of the model-construction recursion. -/
structure State where
  /-- Constants already committed to a ground term. -/
  C       : @PartialAssignment G L
  /-- The residual ANF query (whole sentences). -/
  query   : L.Anf.Theory
  /-- The list of non-fixed witness equivalence classes still to be processed.
      Concretely a class is represented by a chosen ANF constant in it. -/
  pending : List (L.Anf.Functions 0)

namespace State

/-- A state is *realizable* if there is a structure on the universe
    `G.GroundTerm` that interprets each committed pair `(c, t)` as `t`,
    satisfies the residual `query`, and admits the intended QF_DT embedding
    (i.e. has `containsDatatypes ϕ.anf`). This is the satisfiability predicate
    that the recursion preserves. -/
def Realizable (ϕ : (QF_DT.Language G) →ᴸ L) (s : @State G L) : Prop :=
  ∃ struct : L.Anf.Structure G.GroundTerm,
    struct.groundTermsInEmbeddingImage ϕ.anf ∧
    (∀ p ∈ s.C, struct.funMap p.1 default = p.2) ∧
    struct ⊨ s.query

end State

/-- Witness equivalence relation on ANF constants: two constants are in the
    same witness equivalence class iff they receive the same interpretation
    in `struct_w`.  This is the semantic notion of "equivalence class" used
    throughout the model-construction invariants. -/
def sameClass_w (struct_w : L.Anf.Structure Mw)
    (c d : L.Anf.Functions 0) : Prop :=
  struct_w.funMap c default = struct_w.funMap d default

theorem sameClass_w_refl (struct_w : L.Anf.Structure Mw)
    (c : L.Anf.Functions 0) : sameClass_w struct_w c c := rfl

theorem sameClass_w_symm (struct_w : L.Anf.Structure Mw)
    {c d : L.Anf.Functions 0} (h : sameClass_w struct_w c d) :
    sameClass_w struct_w d c := h.symm

theorem sameClass_w_trans (struct_w : L.Anf.Structure Mw)
    {c d e : L.Anf.Functions 0}
    (h₁ : sameClass_w struct_w c d) (h₂ : sameClass_w struct_w d e) :
    sameClass_w struct_w c e := h₁.trans h₂

theorem sameClass_w_equivalence (struct_w : L.Anf.Structure Mw) :
    Equivalence (sameClass_w (Mw := Mw) struct_w) :=
  ⟨sameClass_w_refl struct_w, sameClass_w_symm struct_w, sameClass_w_trans struct_w⟩

/-- Invariant: (1) every residual sentence in `s.query` mentions some
    constant whose witness equivalence class still has a representative in
    `s.pending` (with `pending = []` this forces `s.query = ∅`); (2) the
    partial assignment `s.C` is functional; (3) committed constants are
    *not* in the image of `ϕ.anf`; (4) classwise commitment: if any
    constant in a witness class is committed, then every constant in that
    class is also committed; (5) committed-unification exactness: two
    committed constants receive equal ground terms iff they are in the same
    witness class. -/
def Invariant (ϕ : (QF_DT.Language G) →ᴸ L) (struct_w : L.Anf.Structure Mw)
    (s : @State G L) : Prop :=
  (∀ γ ∈ s.query,
      ∃ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ,
        ∃ r ∈ s.pending, sameClass_w struct_w c r) ∧
  (∀ p ∈ s.C, ∀ q ∈ s.C, p.1 = q.1 → p.2 = q.2) ∧
  (∀ p ∈ s.C, ¬ ∃ g : (QF_DT.Language G).Functions 0,
      ϕ.anf.onFunction g = p.1) ∧
  (∀ p ∈ s.C, ∀ d : L.Anf.Functions 0,
      sameClass_w struct_w p.1 d → ∃ q ∈ s.C, q.1 = d) ∧
  (∀ p ∈ s.C, ∀ q ∈ s.C, p.2 = q.2 ↔ sameClass_w struct_w p.1 q.1)

theorem invariant_pending_empty
    (ϕ : (QF_DT.Language G) →ᴸ L) (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (hI : Invariant ϕ struct_w s) (hpending : s.pending = []) :
    s.query = ∅ := by
  ext γ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hγ
  obtain ⟨c, _, r, hrp, _⟩ := hI.1 γ hγ
  rw [hpending] at hrp
  simp at hrp

/-- Predicate capturing what it means for a pair `(commits, query')` to be a
    valid commitment for processing the head class `c` of `s.pending`:
    (a) realizability of the post-state implies realizability of `s`; and
    (b) the post-query's invariant survives on the tail `cs`.

    The plan-driven content (constructor / selector / tester skeleton,
    bad-set arbitrary-choice argument) lives entirely in `commit_exists`;
    everything else (`commitForHead`, `commitForHead_spec`, `reduce`, etc.)
    is mechanical glue around `Classical.choose_spec`. -/
def IsValidCommitment
    (ϕ : (QF_DT.Language G) →ᴸ L) (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (_c : L.Anf.Functions 0) (cs : List (L.Anf.Functions 0))
    (commits : @PartialAssignment G L) (query' : L.Anf.Theory) : Prop :=
  let post : @State G L :=
    { C := s.C ++ commits, query := query', pending := cs }
  (post.Realizable ϕ → s.Realizable ϕ) ∧
  -- Class-pending coverage on the tail.
  (∀ γ ∈ query',
    ∃ c' ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ,
      ∃ r ∈ cs, sameClass_w struct_w c' r) ∧
  -- Functionality preserved.
  (∀ p ∈ post.C, ∀ q ∈ post.C, p.1 = q.1 → p.2 = q.2) ∧
  -- No-image preserved.
  (∀ p ∈ post.C, ¬ ∃ g : (QF_DT.Language G).Functions 0,
      ϕ.anf.onFunction g = p.1) ∧
  -- Classwise commitment preserved.
  (∀ p ∈ post.C, ∀ d : L.Anf.Functions 0,
      sameClass_w struct_w p.1 d → ∃ q ∈ post.C, q.1 = d) ∧
  -- Committed-unification exactness preserved.
  (∀ p ∈ post.C, ∀ q ∈ post.C, p.2 = q.2 ↔ sameClass_w struct_w p.1 q.1)

/-- A constant `c` of `Γ` is *fixed at state `s`* if there is a committed
    pair in `s.C` whose first component lies in the same witness class as
    `c`. Equivalently (by clauses 4 and 5 of the invariant), every constant
    in the class of `c` already appears in `s.C` and is committed to the
    same ground term. -/
def isFixed (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (c : L.Anf.Functions 0) : Prop :=
  ∃ p ∈ s.C, sameClass_w struct_w p.1 c

/-- A residual sentence `γ` is *consumed by the head representative `r`*
    when every ANF constant `γ` mentions either lies in the witness class
    of `r` itself or is already fixed at the current state.

    Intuition: once we commit `r`'s class to a concrete ground term, every
    constant `γ` mentions has a determined interpretation (the new
    `r`-class commitments cover the `r`-class mentions, and the existing
    `s.C` covers all other mentions), so the witness model's truth of `γ`
    transports to the new partial assignment.

    The residual query is the complement: `query' := { γ ∈ s.query | ¬ ConsumedByHead struct_w s r γ }`. -/
def ConsumedByHead (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (r : L.Anf.Functions 0) (γ : L.Anf.Sentence) : Prop :=
  ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ,
    sameClass_w struct_w c r ∨ isFixed struct_w s c

/-- The explicit residual query produced by processing head representative
    `r` at state `s`: drop exactly those sentences consumed by the head. -/
noncomputable def residualQuery (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (r : L.Anf.Functions 0) : L.Anf.Theory :=
  { γ ∈ s.query | ¬ ConsumedByHead struct_w s r γ }

/-- Step 5 readiness lemma: every sentence in `residualQuery` mentions some
    constant whose witness class is *not* in `r`'s class and *not* yet
    fixed — i.e. the negation of `ConsumedByHead`. This is the key fact
    used to re-establish the class-pending invariant on the tail. -/
theorem residualQuery_witness_unfixed
    (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (r : L.Anf.Functions 0)
    {γ : L.Anf.Sentence} (hγ : γ ∈ residualQuery struct_w s r) :
    ∃ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ,
      ¬ sameClass_w struct_w c r ∧ ¬ isFixed struct_w s c := by
  classical
  have hin : γ ∈ s.query := hγ.1
  have hncons : ¬ ConsumedByHead struct_w s r γ := hγ.2
  -- Negate the universal: get a witnessing constant.
  unfold ConsumedByHead at hncons
  push_neg at hncons
  obtain ⟨c, hcMem, hcNotR, hcNotFixed⟩ := hncons
  exact ⟨c, hcMem, hcNotR, hcNotFixed⟩

/-- The previously-fixed constants (those already in `s.C`) cannot be
    consumed away from the residual unless every mention of theirs is
    accounted for. In particular, every sentence in `s.query` that is
    *not* consumed by `r` is precisely a sentence in `residualQuery`. -/
theorem residualQuery_mem_iff
    (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (r : L.Anf.Functions 0) (γ : L.Anf.Sentence) :
    γ ∈ residualQuery struct_w s r ↔
      γ ∈ s.query ∧ ¬ ConsumedByHead struct_w s r γ := Iff.rfl

/-! ### Witness-guided dependency relation

The dependency relation below is a property of `(Γ, struct_w, ϕ)` alone — it
does not refer to the algorithmic state `State`, the partial assignment
`C`, or the `pending` list. The intuition:

* Every ANF constant `a` has, via the witness model `struct_w`, a unique
  *active witness tester* `(arity, f) := activeWitnessTester struct_w ϕ a`
  determined by `exactlyOneTesterTrue ϕ a`. (Well-defined for every `a`
  whose witness class arises in the rewritten theory; when the hypothesis
  fails, `activeWitnessTester` falls back to `Classical.arbitrary`.)
* The "shape" of the class of `a` is therefore: a constructor application
  of `f` with `arity` arguments. The arguments are themselves witness
  classes.
* A sentence in `Γ` may *force* the i-th constructor position of [a] to
  equal some specific class [b] — either by being a constructor equation
  whose RHS is `func (.inl f) ts` with `ts i` a constant in [b], or by
  being a selector equation `t = func (Selector.embed ⟨arity, f, i⟩)
  (fun _ => a')` (which is valid because the active tester for [a]
  matches the selector's expected tester) with `t` a constant in [b].

This gives the *query-forced parent map* `parentClasses Γ a i`, a (set
valued) partial map `Fin arity → Set (L.Anf.Functions 0)`. The
*dependency relation* is: `b ≺ a` iff `b` lies in `parentClasses Γ a i`
for some `i`. Acyclicity of `≺` will be transferred from `hw_acyc` in a
later step. -/

/-- Sentence-level: `γ` is a *constructor equation in [a] under symbol `f`*
    if it has the shape `.equal (.func a' default) (.func (ϕ.anf.onFunction
    (.inl f)) ts)` with `sameClass_w a' a`. The argument tuple `ts` is the
    finite map of forced parent terms at each constructor position. -/
def IsConstructorEqInClass
    (struct_w : L.Anf.Structure Mw) (ϕ : (QF_DT.Language G) →ᴸ L)
    (a : L.Anf.Functions 0) {arity : ℕ} (f : G.Functions arity)
    (γ : L.Anf.Sentence)
    (ts : Fin arity → L.Anf.Term (Empty ⊕ Fin 0)) : Prop :=
  ∃ a' : L.Anf.Functions 0,
    sameClass_w struct_w a' a ∧
    γ = .equal (.func a' default) (.func (ϕ.anf.onFunction (.inl f)) ts)

/-- Sentence-level: `γ` is a *selector equation forcing position `i` of [a]
    under symbol `f`* if it has the shape `.equal t (.func (ϕ.anf.onFunction
    (QF_DT.Selector.embed ⟨arity, f, i⟩)) (fun _ => .func a' default))` with
    `sameClass_w a' a`. The LHS `t` is the forced parent term at position
    `i`. The selector application is *valid* in the witness when
    `(arity, f)` matches the active witness tester for [a]. -/
def IsSelectorEqInClass
    (struct_w : L.Anf.Structure Mw) (ϕ : (QF_DT.Language G) →ᴸ L)
    (a : L.Anf.Functions 0) {arity : ℕ} (f : G.Functions arity)
    (i : Fin arity)
    (γ : L.Anf.Sentence)
    (t : L.Anf.Term (Empty ⊕ Fin 0)) : Prop :=
  ∃ a' : L.Anf.Functions 0,
    sameClass_w struct_w a' a ∧
    γ = .equal t (.func (ϕ.anf.onFunction (QF_DT.Selector.embed ⟨arity, f, i⟩))
                        (fun _ => .func a' default))

/-- Witness-guided parent class set at position `i` for the class of `a`,
    under the active witness tester `tst := activeWitnessTester struct_w ϕ a`
    (with arity `tst.1` and constructor symbol `tst.2`).

    A constant `b` is in `parentClasses Γ struct_w ϕ a i` iff some sentence
    in `Γ` is either:

    * a constructor equation in [a] under `tst.2` whose i-th argument is the
      constant term of some `b'` with `sameClass_w b' b`, or
    * a selector equation in [a] under `tst.2` at position `i` whose LHS is
      the constant term of some `b'` with `sameClass_w b' b`.

    This is the finite partial map of positions described in the plan: for
    each `i`, the set `parentClasses Γ struct_w ϕ a i` is the (possibly
    empty) set of class representatives forced at that position. -/
def parentClasses
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    (Γ : L.Anf.Theory)
    (struct_w : L.Anf.Structure Mw) (ϕ : (QF_DT.Language G) →ᴸ L)
    (a : L.Anf.Functions 0)
    (i : Fin (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1) :
    Set (L.Anf.Functions 0) :=
  let tst := R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a
  { b | ∃ γ ∈ Γ, ∃ b' : L.Anf.Functions 0, sameClass_w struct_w b' b ∧
      ((∃ ts : Fin tst.1 → L.Anf.Term (Empty ⊕ Fin 0),
          ts i = .func b' default ∧
          IsConstructorEqInClass struct_w ϕ a tst.2 γ ts)
        ∨
       IsSelectorEqInClass struct_w ϕ a tst.2 i γ (.func b' default)) }

/-- The dependency relation on witness classes: `dependsOn Γ struct_w ϕ b a`
    means "the class of `a` depends on the class of `b`", i.e. some position
    of [a]'s active witness constructor is query-forced to a member of [b].

    This is a property of `(Γ, struct_w, ϕ)` alone; it does not depend on
    `State`, `pending`, or the partial assignment `C`. -/
def dependsOn
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    (Γ : L.Anf.Theory)
    (struct_w : L.Anf.Structure Mw) (ϕ : (QF_DT.Language G) →ᴸ L)
    (b a : L.Anf.Functions 0) : Prop :=
  ∃ i, b ∈ parentClasses Γ struct_w ϕ a i

/-- Class invariance of `dependsOn` in its first argument: if `b₁` and `b₂`
    are in the same witness class, then they have the same dependency status
    relative to any `a`. (Follows from `sameClass_w` being an equivalence
    relation and `parentClasses` being defined up to that equivalence on
    `b'`.) -/
theorem dependsOn_left_class_invariant
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    (Γ : L.Anf.Theory)
    (struct_w : L.Anf.Structure Mw) (ϕ : (QF_DT.Language G) →ᴸ L)
    {b₁ b₂ a : L.Anf.Functions 0}
    (heq : sameClass_w struct_w b₁ b₂) :
    dependsOn Γ struct_w ϕ b₁ a → dependsOn Γ struct_w ϕ b₂ a := by
  rintro ⟨i, γ, hγΓ, b', hb'class, hcase⟩
  refine ⟨i, γ, hγΓ, b', ?_, hcase⟩
  exact sameClass_w_trans struct_w hb'class heq

/-- Symmetric version: dependents of two same-class constants coincide. -/
theorem dependsOn_left_class_invariant_iff
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    (Γ : L.Anf.Theory)
    (struct_w : L.Anf.Structure Mw) (ϕ : (QF_DT.Language G) →ᴸ L)
    {b₁ b₂ a : L.Anf.Functions 0}
    (heq : sameClass_w struct_w b₁ b₂) :
    dependsOn Γ struct_w ϕ b₁ a ↔ dependsOn Γ struct_w ϕ b₂ a :=
  ⟨dependsOn_left_class_invariant Γ struct_w ϕ heq,
   dependsOn_left_class_invariant Γ struct_w ϕ (sameClass_w_symm struct_w heq)⟩

/-! ### Step 4 (topological-order layer): semantic theorems

Two semantic theorems about `parentClasses` / `dependsOn` underlie the
reverse-topological order on `pending`. Both are proof-deferred at this
point: the present file provides the *interface* (lemmas in usable form)
so that consumers (`commit_exists`, `initialPending`, etc.) can be
developed against a stable surface; the deferred proofs are described in
`.github/prompts/plan-r5to6-refactor-completion.prompt.md` (§§1a–1c).

The two facts are:

* `parentClasses_position_unique` (§1a): at any fixed position `i` of the
  head class's active witness constructor, all query-forced parent
  classes coincide as witness classes.
* `dependsOn_irreflexive_class` (§1b–1c, irreflexive corollary): a class
  cannot witness-class-depend on itself.

These two are everything the topological-order layer below
(`IsTopoOrdered`, `PendingReady`, `head_ready`) needs from acyclicity in
order to deliver head-readiness to the fully-forced commit branch. -/

/-- Every parent witness `b ∈ parentClasses Γ struct_w ϕ a i` evaluates in
    `struct_w` to the same value: the i-th selector of [a]'s active witness
    constructor applied to [a]'s value. This is the key semantic content; both
    `parentClasses_position_unique` and `dependsOn_irreflexive_class` follow
    from it (the latter via Freeness's `infinitelyAcyclic`). -/
theorem parentClass_realizes_selVal
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    [Finite (G.Functions 0)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    {a : L.Anf.Functions 0}
    {i : Fin (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1}
    {b : L.Anf.Functions 0}
    (hb : b ∈ parentClasses Γ struct_w ϕ a i) :
    struct_w.funMap b default
      = struct_w.funMap (ϕ.anf.onFunction (QF_DT.Selector.embed
          ⟨(R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1,
           (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).2, i⟩))
          (fun _ : Fin 1 => struct_w.funMap a default) := by
  classical
  -- Helpers: realization of constant- and selector-shaped terms reduce to
  -- the corresponding `funMap` calls, modulo `Fin 0`-trivial argument
  -- functions.
  have hreal0 : ∀ (c : L.Anf.Functions 0),
      FirstOrder.Language.Term.realize
        (Sum.elim (default : Empty → Mw) (default : Fin 0 → Mw))
        (.func c (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0))
          : L.Anf.Term (Empty ⊕ Fin 0))
        = struct_w.funMap c default := by
    intro c
    show struct_w.funMap c _ = struct_w.funMap c _
    congr 1; funext j; exact Fin.elim0 j
  have hreal_sel : ∀ (a' : L.Anf.Functions 0)
    (s : (QF_DT.Language G).Functions 1),
      FirstOrder.Language.Term.realize
        (Sum.elim (default : Empty → Mw) (default : Fin 0 → Mw))
        (.func (ϕ.anf.onFunction s)
            (fun _ : Fin 1 => .func a'
              (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0)))
            : L.Anf.Term (Empty ⊕ Fin 0))
        = struct_w.funMap (ϕ.anf.onFunction s)
            (fun _ : Fin 1 => struct_w.funMap a' default) := by
    intro a' s
    show struct_w.funMap _ _ = struct_w.funMap _ _
    congr 1; funext _
    show struct_w.funMap a' _ = struct_w.funMap a' _
    congr 1; funext j; exact Fin.elim0 j
  obtain ⟨γ, hγΓ, b', hb'class, hcase⟩ := hb
  rw [show struct_w.funMap b default = struct_w.funMap b' default from hb'class.symm]
  -- Reduce both arms uniformly: produce an `a'` with sameClass_w a' a and
  -- the selector equation realized in struct_w.
  suffices h : ∃ a' : L.Anf.Functions 0,
      sameClass_w struct_w a' a ∧
      struct_w.funMap b' default
        = struct_w.funMap (ϕ.anf.onFunction
            (QF_DT.Selector.embed
              ⟨(R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1,
               (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).2, i⟩))
            (fun _ : Fin 1 => struct_w.funMap a' default) by
    obtain ⟨a', ha'class, heq⟩ := h
    rw [heq]
    show struct_w.funMap _ (fun _ : Fin 1 => struct_w.funMap a' default)
       = struct_w.funMap _ (fun _ : Fin 1 => struct_w.funMap a default)
    congr 1; funext _; exact ha'class
  rcases hcase with ⟨ts, hts_i, hcon⟩ | hsel
  · -- CONSTRUCTOR CASE.
    obtain ⟨a'', ha''class, hγ_eq⟩ := hcon
    refine ⟨a'', ha''class, ?_⟩
    let fL : L.Functions
        (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1 :=
      ϕ.onFunction (Sum.inl
        (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).2)
    have hex : ∃ f' : G.Functions
        (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1,
        ϕ.onFunction (Sum.inl f' : (QF_DT.Language G).Functions _) = fL :=
      ⟨(R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).2, rfl⟩
    let f'' : G.Functions
        (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1 :=
      Classical.choose hex
    have hf''spec : ϕ.onFunction
        (Sum.inl f'' : (QF_DT.Language G).Functions _) = fL :=
      Classical.choose_spec hex
    have hf''eq : f''
        = (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).2 := by
      have h := hInj.onFunction hf''spec
      exact Sum.inl.inj h
    have hpre : R5A_ConstructorElim.constructorPreimage? ϕ fL = some f'' := by
      unfold R5A_ConstructorElim.constructorPreimage?
      simp only [hex, dite_true]
      rfl
    let γ' : L.Anf.Sentence :=
      FirstOrder.Language.BoundedFormula.equal
        (ts i)
        (.func (ϕ.anf.onFunction
            (QF_DT.Selector.embed
              ⟨(R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1,
               f'', i⟩))
          (fun _ : Fin 1 => .func a''
            (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0))))
    have hγ_inR6 : γ ∈ R6_1_6_2_TesterElim.rewrite ϕ Γ := by
      unfold R6_1_6_2_TesterElim.rewrite
      exact Set.mem_union_left _ (Set.mem_union_left _ hγΓ)
    have hγ'_in_R5A : γ' ∈ R5A_ConstructorElim.rewriteSentence ϕ γ := by
      rw [hγ_eq]
      show γ' ∈ R5A_ConstructorElim.rewriteSentence ϕ
        (FirstOrder.Language.BoundedFormula.equal
          (.func a'' (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0)))
          (.func (Sum.inl fL : L.Anf.Functions _) ts))
      simp only [R5A_ConstructorElim.rewriteSentence, hpre]
      refine Set.mem_union_right _ ?_
      exact ⟨i, rfl⟩
    have hγ'_in : γ' ∈ rewrite ϕ Γ := by
      show γ' ∈ R5A_ConstructorElim.rewrite ϕ (R6_1_6_2_TesterElim.rewrite ϕ Γ)
      unfold R5A_ConstructorElim.rewrite
      exact Set.mem_iUnion.mpr ⟨γ,
        Set.mem_iUnion.mpr ⟨hγ_inR6, hγ'_in_R5A⟩⟩
    have hreal := hw_sat.realize_of_mem _ hγ'_in
    have hLHS := hreal0 b'
    have hRHS := hreal_sel a'' (QF_DT.Selector.embed
      ⟨(R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1, f'', i⟩)
    show struct_w.funMap b' default
       = struct_w.funMap (ϕ.anf.onFunction
            (QF_DT.Selector.embed
              ⟨(R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1,
               (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).2, i⟩))
            (fun _ : Fin 1 => struct_w.funMap a'' default)
    rw [← hf''eq, ← hLHS, ← hts_i, ← hRHS]
    exact hreal
  · -- SELECTOR CASE.
    obtain ⟨a', ha'class, hγ_eq⟩ := hsel
    refine ⟨a', ha'class, ?_⟩
    subst hγ_eq
    set sembed : (QF_DT.Language G).Functions 1 :=
      QF_DT.Selector.embed
        ⟨(R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1,
         (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).2, i⟩ with hsembed
    set γ : L.Anf.Sentence :=
      FirstOrder.Language.BoundedFormula.equal
        (.func b' (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0)))
        (.func (ϕ.anf.onFunction sembed)
          (fun _ : Fin 1 => .func a'
            (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0)))) with hγdef
    have hγ_inR6 : γ ∈ R6_1_6_2_TesterElim.rewrite ϕ Γ := by
      unfold R6_1_6_2_TesterElim.rewrite
      exact Set.mem_union_left _ (Set.mem_union_left _ hγΓ)
    have hpre : R5A_ConstructorElim.constructorPreimage? ϕ
        (ϕ.onFunction sembed) = none := by
      unfold R5A_ConstructorElim.constructorPreimage?
      have hno : ¬ ∃ f' : G.Functions 1,
          ϕ.onFunction (Sum.inl f' : (QF_DT.Language G).Functions 1)
            = ϕ.onFunction sembed := by
        rintro ⟨f', hf'⟩
        have h_sum := hInj.onFunction hf'
        rw [hsembed, QF_DT.Selector.embed] at h_sum
        cases h_sum
      simp only [hno, dite_false]
    have hγ_in_R5A : γ ∈ R5A_ConstructorElim.rewriteSentence ϕ γ := by
      have hrew : R5A_ConstructorElim.rewriteSentence ϕ γ = {γ} := by
        show R5A_ConstructorElim.rewriteSentence ϕ
            (FirstOrder.Language.BoundedFormula.equal
              (.func b' (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0)))
              (.func (Sum.inl (ϕ.onFunction sembed) : L.Anf.Functions 1)
                (fun _ : Fin 1 => .func a'
                  (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0))))) = {γ}
        simp only [R5A_ConstructorElim.rewriteSentence, hpre]
        rfl
      rw [hrew]
      exact rfl
    have hγ_in : γ ∈ rewrite ϕ Γ := by
      show γ ∈ R5A_ConstructorElim.rewrite ϕ (R6_1_6_2_TesterElim.rewrite ϕ Γ)
      unfold R5A_ConstructorElim.rewrite
      exact Set.mem_iUnion.mpr ⟨γ,
        Set.mem_iUnion.mpr ⟨hγ_inR6, hγ_in_R5A⟩⟩
    have hreal := hw_sat.realize_of_mem _ hγ_in
    have hLHS := hreal0 b'
    have hRHS := hreal_sel a' sembed
    show struct_w.funMap b' default
       = struct_w.funMap (ϕ.anf.onFunction sembed)
            (fun _ : Fin 1 => struct_w.funMap a' default)
    rw [← hLHS, ← hRHS]
    exact hreal

/-- Class-uniqueness of `parentClasses` per position: any two parent
    witnesses at the same position `i` of `[a]` must lie in the same
    witness class. Direct corollary of `parentClass_realizes_selVal`. -/
theorem parentClasses_position_unique
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    [Finite (G.Functions 0)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    {a : L.Anf.Functions 0}
    {i : Fin (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a).1}
    {b₁ b₂ : L.Anf.Functions 0}
    (h₁ : b₁ ∈ parentClasses Γ struct_w ϕ a i)
    (h₂ : b₂ ∈ parentClasses Γ struct_w ϕ a i) :
    sameClass_w struct_w b₁ b₂ := by
  show struct_w.funMap b₁ default = struct_w.funMap b₂ default
  rw [parentClass_realizes_selVal hw_sat hInj h₁,
      ← parentClass_realizes_selVal hw_sat hInj h₂]

/-- Term-model identity: realizing the lift of a ground G-term in the
    QF_DT structure on G.GroundTerm gives the term itself. -/
private theorem realize_lhom_self (g : G.GroundTerm) :
    letI : (QF_DT.Language G).Structure G.GroundTerm := QF_DT.Structure G
    (((QF_DT.lhom G).onTerm g).realize (default : Empty → G.GroundTerm)
      : G.GroundTerm) = g := by
  letI : (QF_DT.Language G).Structure G.GroundTerm := QF_DT.Structure G
  induction g with
  | var x => exact x.elim
  | func f ts ih =>
      show FirstOrder.Language.func f _ = FirstOrder.Language.func f _
      congr 1; funext i; exact ih i

/-- Helper: any value of the form `struct_w.funMap c default` lies in the
    image of the ground-term embedding.

    Bridge between `groundTermsInEmbeddingImage` (which gives an embedding
    `e : QF_DT.Structure G ↪[QF_DT.Language G] reduct ϕ.anf struct_w`) and
    `Freeness.inGroundTermImage` (which uses the unfolded form
    `struct_w.realize default (ϕ.anf.onTerm ((QF_DT.lhom G).onTerm g))`). -/
theorem funMap_default_inGroundTermImage
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (c : L.Anf.Functions 0) :
    Freeness.inGroundTermImage ϕ.anf struct_w
      (struct_w.funMap c default) := by
  classical
  letI : (QF_DT.Language G).Structure G.GroundTerm := QF_DT.Structure G
  letI : (QF_DT.Language G).Structure Mw :=
    @FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf Mw struct_w
  rcases hgt_w with ⟨e, hsurj⟩
  -- The L.Anf.GroundTerm whose realize is funMap c default.
  let t : L.Anf.GroundTerm :=
    .func c (default : Fin 0 → L.Anf.Term Empty)
  have ht_real : @FirstOrder.Language.Term.realize L.Anf Mw struct_w
      Empty default t = struct_w.funMap c default := by
    show struct_w.funMap c _ = struct_w.funMap c _
    congr 1; funext j; exact Fin.elim0 j
  -- Surjectivity gives g0 with e g0 = realize default t.
  rcases hsurj t with ⟨g0, hg0⟩
  refine ⟨g0, ?_⟩
  -- We must show: struct_w.realize default (ϕ.anf.onTerm ((QF_DT.lhom G).onTerm g0))
  --              = funMap c default.
  -- Combining hg0 : e g0 = realize default t and ht_real, suffices to show
  -- that the LHS equals e g0.
  rw [← ht_real, ← hg0]
  -- Goal: struct_w.realize default (ϕ.anf.onTerm ((QF_DT.lhom G).onTerm g0)) = e g0.
  -- The reduct's realize on a (QF_DT.Language G)-term coincides with
  -- struct_w.realize on its ϕ.anf.onTerm image (definitional/by LHom.realize_onTerm).
  -- HomClass.realize_term e applied to (QF_DT.lhom G).onTerm g0 with v = default.
  have hhom :
      (((QF_DT.lhom G).onTerm g0).realize (e ∘ (default : Empty → G.GroundTerm))
        : Mw)
        = e (((QF_DT.lhom G).onTerm g0).realize
            (default : Empty → G.GroundTerm)) :=
    FirstOrder.Language.HomClass.realize_term e
  -- Rewrite e ∘ default = default (Empty has unique map).
  have hcomp : (e ∘ (default : Empty → G.GroundTerm))
      = (default : Empty → Mw) := by funext x; exact x.elim
  rw [hcomp] at hhom
  -- Term-model identity: realizing `(QF_DT.lhom G).onTerm g0` in
  -- QF_DT.Structure G gives g0 itself.
  rw [realize_lhom_self g0] at hhom
  -- Now hhom : Term.realize default (...) (in Mw via reduct) = e g0.
  -- Goal: Structure.realize default (ϕ.anf.onTerm ...) struct_w = e g0.
  -- These agree by LHom.realize_onTerm ϕ.anf.
  rw [show (FirstOrder.Language.Structure.realize
      (default : Empty → Mw)
      (ϕ.anf.onTerm ((QF_DT.lhom G).onTerm g0)) struct_w
      : Mw)
    = ((QF_DT.lhom G).onTerm g0).realize (default : Empty → Mw) from
      FirstOrder.Language.LHom.realize_onTerm _ _ _]
  exact hhom

/-- Class-irreflexivity of `dependsOn` (the irreflexive special case of
    full acyclicity): a class cannot witness-class-depend on itself.

    Proof strategy:

    1. Suppose `dependsOn b r` holds, i.e. `b ∈ parentClasses Γ struct_w ϕ r i`
       for some `i`.
    2. By `parentClass_realizes_selVal`, `funMap b default` equals the
       `i`-th selector of `r`'s active witness constructor applied to
       `funMap r default`.
    3. Combined with `hsame : funMap b default = funMap r default`, we get
       `funMap r default = funMap (Selector.embed ⟨tst.1, tst.2, i⟩ |>
        ϕ.anf.onFunction) (fun _ => funMap r default)`. This is exactly
       `apply_selector_chain ϕ.anf struct_w (funMap r default) [⟨tst.1,
        tst.2, i⟩] = funMap r default` — a self-loop.
    4. Validity of this 1-step chain requires:
        (a) `inGroundTermImage` at `funMap r default` — provided by
            `funMap_default_inGroundTermImage` from `hgt_w`.
        (b) Tester check `RelMap (Tester.embed ⟨tst.1, tst.2⟩ |>
            ϕ.anf.onRelation) (fun _ => funMap r default)` — provided
            by either the R5A-emitted tester axiom (constructor case)
            or by `activeWitnessTester_holds` on a same-class mentioned
            constant `a'` plus `activeWitnessTester_class_invariant`
            (selector case).
        (c) `inGroundTermImage` at the chain's endpoint, which equals
            `funMap r default` by step 3.
    5. `Freeness.infinitelyAcyclic` then gives the contradiction. -/
theorem dependsOn_irreflexive_class
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    [Finite (G.Functions 0)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    {b r : L.Anf.Functions 0}
    (hsame : sameClass_w struct_w b r) :
    ¬ dependsOn Γ struct_w ϕ b r := by
  classical
  rintro ⟨i, hb_mem⟩
  -- Abbreviation for r's active witness tester (don't `set`: dependent typing
  -- of `i : Fin tst.1` collides with `parentClass_realizes_selVal` shape).
  let tst : QF_DT.Tester G :=
    R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r
  -- Key equation: funMap b default = selVal i applied to funMap r default.
  have heq := parentClass_realizes_selVal hw_sat hInj hb_mem
  -- Combined with hsame: funMap r default is a self-loop at the i-th selector.
  have hloop : struct_w.funMap r default
      = struct_w.funMap (ϕ.anf.onFunction
          (QF_DT.Selector.embed ⟨tst.1, tst.2, i⟩))
          (fun _ : Fin 1 => struct_w.funMap r default) :=
    hsame.symm.trans heq
  -- Extract a witness `a` with `sameClass_w a r` and `a ∈ mentionedConstants`.
  obtain ⟨γ, hγΓ, b', _hb'class, hcase⟩ := hb_mem
  obtain ⟨a, ha_class, ha_mem⟩ : ∃ a : L.Anf.Functions 0,
      sameClass_w struct_w a r ∧
      a ∈ R6_1_6_2_TesterElim.mentionedConstants Γ := by
    have ha_extract : ∃ a : L.Anf.Functions 0,
        sameClass_w struct_w a r ∧
        a ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ := by
      rcases hcase with ⟨ts, _hts_i, ⟨a'', ha''class, hγ_eq⟩⟩
                      | ⟨a', ha'class, hγ_eq⟩
      · refine ⟨a'', ha''class, ?_⟩
        rw [hγ_eq]
        show a'' ∈
          R6_1_6_2_TesterElim.mentionedConstantsTerm
            ((.func a'' (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0)))
              : L.Anf.Term (Empty ⊕ Fin 0)) ∪ _
        exact Or.inl rfl
      · refine ⟨a', ha'class, ?_⟩
        rw [hγ_eq]
        refine Or.inr ?_
        -- a' lies in the RHS term `.func (sel..) (fun _ => .func a' default)`.
        show a' ∈ ⋃ _i : Fin 1,
          R6_1_6_2_TesterElim.mentionedConstantsTerm
            ((.func a' (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0)))
              : L.Anf.Term (Empty ⊕ Fin 0))
        exact Set.mem_iUnion.mpr ⟨0, rfl⟩
    obtain ⟨a, hac, ham⟩ := ha_extract
    refine ⟨a, hac, ?_⟩
    exact Set.mem_biUnion hγΓ ham
  -- Active witness tester at `a` equals tst (at r), since they are same-class.
  have hsame_funMap : struct_w.funMap a default = struct_w.funMap r default :=
    ha_class
  have htst_eq : R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a = tst :=
    R6_1_6_2_TesterElim.activeWitnessTester_class_invariant hsame_funMap
  -- Tester relation holds at funMap a default = funMap r default.
  have hexcl : struct_w ⊨ R6_1_6_2_TesterElim.exactlyOneTesterTrue ϕ a :=
    exactlyOneTesterTrue_in_witness struct_w ϕ Γ hw_sat ha_mem
  have htester_a := R6_1_6_2_TesterElim.activeWitnessTester_holds
    struct_w ϕ a hexcl
  rw [htst_eq] at htester_a
  rw [hsame_funMap] at htester_a
  -- Build the 1-step selector chain at funMap r default.
  set chain : List (QF_DT.Selector G) := [⟨tst.1, tst.2, i⟩] with hchain
  have hgt_r : Freeness.inGroundTermImage ϕ.anf struct_w
      (struct_w.funMap r default) :=
    funMap_default_inGroundTermImage hgt_w r
  -- selector_chain_valid for the 1-step chain.
  have hvalid : Freeness.selector_chain_valid ϕ.anf struct_w
      (struct_w.funMap r default) chain := by
    refine ⟨hgt_r, ?_, ?_⟩
    · -- Tester check at the chain's start.
      exact htester_a
    · -- selector_chain_valid for the empty tail = inGroundTermImage at endpoint.
      show Freeness.inGroundTermImage ϕ.anf struct_w _
      -- The endpoint `funMap (sel..) (fun _ => funMap r default)` equals
      -- `funMap r default` by `hloop`.
      have : struct_w.funMap (ϕ.anf.onFunction
            (QF_DT.Selector.embed ⟨tst.1, tst.2, i⟩))
            (fun _ : Fin 1 => struct_w.funMap r default)
          = struct_w.funMap r default := hloop.symm
      rw [this]
      exact hgt_r
  -- apply_selector_chain on this chain returns funMap r default by hloop.
  have happly : Freeness.apply_selector_chain ϕ.anf struct_w
      (struct_w.funMap r default) chain = struct_w.funMap r default := by
    show Freeness.apply_selector_chain ϕ.anf struct_w
      (struct_w.funMap (ϕ.anf.onFunction
        (QF_DT.Selector.embed ⟨tst.1, tst.2, i⟩))
        (fun _ : Fin 1 => struct_w.funMap r default)) [] = _
    show struct_w.funMap (ϕ.anf.onFunction
        (QF_DT.Selector.embed ⟨tst.1, tst.2, i⟩))
        (fun _ : Fin 1 => struct_w.funMap r default) = _
    exact hloop.symm
  -- Apply infinitelyAcyclic for contradiction.
  have hne : chain ≠ [] := by simp [hchain]
  exact hw_acyc chain (struct_w.funMap r default) hvalid hne happly

/-! ### Path-to-selector-chain bridge for `dependsOn`

Generalisation of `dependsOn_irreflexive_class` from a single dependency
edge to a full dependency path: any sequence of `dependsOn`-edges starting
at `r` lifts to a valid `Freeness.selector_chain` whose application takes
`funMap r default` to the `funMap` of the chain's last element. Combined
with `Freeness.infinitelyAcyclic`, this rules out *cycles* of arbitrary
length in `dependsOn` modulo `sameClass_w`. -/

/-- The active witness tester at `r` holds at `funMap r default` whenever
    `r` has any dependency edge (which guarantees `r` appears in some
    `γ ∈ Γ`). Common bridge between the irreflexive (1-step) and full
    (n-step) cycle arguments. -/
private theorem activeTester_holds_of_dependsOn
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    [Finite (G.Functions 0)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    {b r : L.Anf.Functions 0}
    (hdep : dependsOn Γ struct_w ϕ b r) :
    struct_w.RelMap
      (ϕ.anf.onRelation
        (QF_DT.Tester.embed
          ⟨(R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r).1,
           (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r).2⟩))
      (fun _ : Fin 1 => struct_w.funMap r default) := by
  classical
  obtain ⟨_i, γ, hγΓ, _b', _hb'class, hcase⟩ := hdep
  obtain ⟨a, ha_class, ha_mem⟩ : ∃ a : L.Anf.Functions 0,
      sameClass_w struct_w a r ∧
      a ∈ R6_1_6_2_TesterElim.mentionedConstants Γ := by
    have ha_extract : ∃ a : L.Anf.Functions 0,
        sameClass_w struct_w a r ∧
        a ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ := by
      rcases hcase with ⟨ts, _hts_i, ⟨a'', ha''class, hγ_eq⟩⟩
                      | ⟨a', ha'class, hγ_eq⟩
      · refine ⟨a'', ha''class, ?_⟩
        rw [hγ_eq]
        show a'' ∈
          R6_1_6_2_TesterElim.mentionedConstantsTerm
            ((.func a'' (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0)))
              : L.Anf.Term (Empty ⊕ Fin 0)) ∪ _
        exact Or.inl rfl
      · refine ⟨a', ha'class, ?_⟩
        rw [hγ_eq]
        refine Or.inr ?_
        show a' ∈ ⋃ _i : Fin 1,
          R6_1_6_2_TesterElim.mentionedConstantsTerm
            ((.func a' (default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0)))
              : L.Anf.Term (Empty ⊕ Fin 0))
        exact Set.mem_iUnion.mpr ⟨0, rfl⟩
    obtain ⟨a, hac, ham⟩ := ha_extract
    exact ⟨a, hac, Set.mem_biUnion hγΓ ham⟩
  have hsame_funMap : struct_w.funMap a default = struct_w.funMap r default :=
    ha_class
  have htst_eq : R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ a =
      R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r :=
    R6_1_6_2_TesterElim.activeWitnessTester_class_invariant hsame_funMap
  have hexcl : struct_w ⊨ R6_1_6_2_TesterElim.exactlyOneTesterTrue ϕ a :=
    exactlyOneTesterTrue_in_witness struct_w ϕ Γ hw_sat ha_mem
  have htester_a := R6_1_6_2_TesterElim.activeWitnessTester_holds
    struct_w ϕ a hexcl
  rw [htst_eq] at htester_a
  rw [hsame_funMap] at htester_a
  exact htester_a

/-- A `List.IsChain` of dependency edges starting at `r` lifts to a
    valid `Freeness.selector_chain` of the same length whose application
    takes `funMap r default` to the `funMap` of the chain's last element. -/
private theorem dependsOn_chain_lifts
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    [Finite (G.Functions 0)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ) :
    ∀ (chain : List (L.Anf.Functions 0)) (hne : chain ≠ []),
      List.IsChain (fun a b => dependsOn Γ struct_w ϕ b a) chain →
      ∃ sels : List (QF_DT.Selector G),
        sels.length + 1 = chain.length ∧
        Freeness.selector_chain_valid ϕ.anf struct_w
          (struct_w.funMap (chain.head hne) default) sels ∧
        Freeness.apply_selector_chain ϕ.anf struct_w
          (struct_w.funMap (chain.head hne) default) sels =
          struct_w.funMap (chain.getLast hne) default := by
  intro chain hne hC
  induction chain with
  | nil => exact (hne rfl).elim
  | cons r rest ih =>
    match rest, hC with
    | [], _ =>
      refine ⟨[], rfl, ?_, ?_⟩
      · exact funMap_default_inGroundTermImage hgt_w r
      · rfl
    | b :: rest', hC =>
      have hpair := List.isChain_cons_cons.mp hC
      have hrb : dependsOn Γ struct_w ϕ b r := hpair.1
      have hCrest : List.IsChain
          (fun a b => dependsOn Γ struct_w ϕ b a) (b :: rest') := hpair.2
      obtain ⟨i, hb_in⟩ := hrb
      let tst : QF_DT.Tester G :=
        R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r
      have heq := parentClass_realizes_selVal hw_sat hInj hb_in
      obtain ⟨sels', hlen', hvalid', happly'⟩ :=
        ih (List.cons_ne_nil _ _) hCrest
      let sel : QF_DT.Selector G := ⟨tst.1, tst.2, i⟩
      have hselEq :
          struct_w.funMap (ϕ.anf.onFunction (QF_DT.Selector.embed sel))
              (fun _ : Fin 1 => struct_w.funMap r default)
            = struct_w.funMap b default := heq.symm
      have hHead_rest : (b :: rest').head (List.cons_ne_nil _ _) = b := rfl
      rw [hHead_rest] at hvalid' happly'
      refine ⟨sel :: sels', ?_, ?_, ?_⟩
      · show sels'.length + 1 + 1 = rest'.length + 2
        rw [List.length_cons] at hlen'
        omega
      · refine ⟨funMap_default_inGroundTermImage hgt_w r, ?_, ?_⟩
        · exact activeTester_holds_of_dependsOn (Γ := Γ) hw_sat ⟨i, hb_in⟩
        · show Freeness.selector_chain_valid ϕ.anf struct_w
            (struct_w.funMap (QF_DT.Selector.embed sel |> ϕ.anf.onFunction)
              (fun _ : Fin 1 => struct_w.funMap r default)) sels'
          rw [hselEq]
          exact hvalid'
      · show Freeness.apply_selector_chain ϕ.anf struct_w
          (struct_w.funMap (QF_DT.Selector.embed sel |> ϕ.anf.onFunction)
            (fun _ : Fin 1 => struct_w.funMap r default)) sels'
          = struct_w.funMap ((r :: b :: rest').getLast (List.cons_ne_nil _ _)) default
        rw [hselEq]
        rw [show ((r :: b :: rest').getLast (List.cons_ne_nil _ _))
              = ((b :: rest').getLast (List.cons_ne_nil _ _)) from
            List.getLast_cons (List.cons_ne_nil _ _)]
        exact happly'

/-- Cycle-freeness of `dependsOn` modulo `sameClass_w`: any non-empty
    `IsChain` of dependency edges of length ≥ 2 whose head and last are
    `sameClass_w` to each other contradicts `Freeness.infinitelyAcyclic`. -/
private theorem dependsOn_no_cycle
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    [Finite (G.Functions 0)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    (chain : List (L.Anf.Functions 0)) (hne : chain ≠ [])
    (hlen : 2 ≤ chain.length)
    (hC : List.IsChain (fun a b => dependsOn Γ struct_w ϕ b a) chain)
    (hcyc : sameClass_w struct_w (chain.getLast hne) (chain.head hne)) :
    False := by
  obtain ⟨sels, hlenS, hvalid, happly⟩ :=
    dependsOn_chain_lifts (Γ := Γ) hw_sat hgt_w hInj chain hne hC
  have hsels_ne : sels ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlenS
    omega
  have hloop : Freeness.apply_selector_chain ϕ.anf struct_w
      (struct_w.funMap (chain.head hne) default) sels
      = struct_w.funMap (chain.head hne) default := by
    rw [happly]; exact hcyc
  exact hw_acyc sels (struct_w.funMap (chain.head hne) default)
    hvalid hsels_ne hloop

/-- Irreflexivity of `Relation.TransGen dependsOn`. Combined with the
    `IsTrans` instance for `TransGen` and `Finite (L.Anf.Functions 0)`,
    this yields well-foundedness via
    `Finite.wellFounded_of_trans_of_irrefl`. -/
private theorem TransGen_dependsOn_irrefl
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    [Finite (G.Functions 0)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    (r : L.Anf.Functions 0) :
    ¬ Relation.TransGen (dependsOn Γ struct_w ϕ) r r := by
  intro h
  obtain ⟨b, hrb, hbr⟩ := Relation.TransGen.head'_iff.mp h
  obtain ⟨tail, hCtail, hLtail⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen hbr
  -- Forward chain: r → b → ... → r (last entry is r).
  have hCfwd : List.IsChain (dependsOn Γ struct_w ϕ) (r :: b :: tail) :=
    List.isChain_cons_cons.mpr ⟨hrb, hCtail⟩
  have hLfwd : (r :: b :: tail).getLast (List.cons_ne_nil _ _) = r := by
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact hLtail
  -- Reverse to get an IsChain in the (parent-of) direction.
  have hCrev : List.IsChain (fun a b => dependsOn Γ struct_w ϕ b a)
      ((r :: b :: tail).reverse) :=
    List.isChain_reverse.mpr hCfwd
  have hRev_ne : (r :: b :: tail).reverse ≠ [] := by simp
  have hRev_head : ((r :: b :: tail).reverse).head hRev_ne = r := by
    rw [List.head_reverse hRev_ne]; exact hLfwd
  have hRev_last : ((r :: b :: tail).reverse).getLast hRev_ne = r := by
    rw [List.getLast_reverse hRev_ne]; rfl
  have hRev_len : 2 ≤ ((r :: b :: tail).reverse).length := by
    simp [List.length_reverse]
  apply dependsOn_no_cycle (Γ := Γ) hw_sat hw_acyc hgt_w hInj
    ((r :: b :: tail).reverse) hRev_ne hRev_len hCrev
  rw [hRev_head, hRev_last]
  exact sameClass_w_refl struct_w r

/-! ### Reverse-topological order on the pending list

The pending list of `State` must be processed in reverse topological
order with respect to `dependsOn`: the head must have every query-forced
parent class already committed into `s.C`. The definitions below capture
this intrinsically (`IsTopoOrdered`) plus a coverage invariant relating
pending classes to the dependency relation (`PendingReady`).

The key consumer lemma is `head_ready`: under
`PendingReady` together with `dependsOn_irreflexive_class`, the head of
a nonempty pending list has all of its query-forced parent classes
fixed by `s.C`. This is the bridge from `parentClasses` to
`isFullyForced` used by the unified fully-forced commit branch
(§§2–2c of the continuation plan). -/

/-- A list of class representatives is in reverse topological order
    w.r.t. `dependsOn`: at every cons `r :: rs`, no element in (the
    class of) `rs` is a parent of `r`. -/
def IsTopoOrdered
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    (Γ : L.Anf.Theory)
    (struct_w : L.Anf.Structure Mw) (ϕ : (QF_DT.Language G) →ᴸ L) :
    List (L.Anf.Functions 0) → Prop
  | [] => True
  | r :: rs =>
      (∀ b, dependsOn Γ struct_w ϕ b r →
          ¬ ∃ b' ∈ rs, sameClass_w struct_w b b') ∧
      IsTopoOrdered Γ struct_w ϕ rs

/-- Taking the tail of a topo-ordered list preserves topo-ordering. -/
theorem IsTopoOrdered.tail
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    {r : L.Anf.Functions 0} {rs : List (L.Anf.Functions 0)}
    (h : IsTopoOrdered Γ struct_w ϕ (r :: rs)) :
    IsTopoOrdered Γ struct_w ϕ rs := h.2

/-- Pending-readiness predicate, threaded alongside `Invariant` through
    the model-construction algorithm:

    1. `s.pending` is in reverse topological order w.r.t. `dependsOn`;
    2. every class that some still-pending class depends on is either
       already fixed by `s.C` or has a representative in `s.pending`.

    Combined with `dependsOn_irreflexive_class` (which kills the
    same-class-as-head case), this is what makes `head_ready` go
    through. -/
def PendingReady
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    (Γ : L.Anf.Theory)
    (struct_w : L.Anf.Structure Mw) (ϕ : (QF_DT.Language G) →ᴸ L)
    (s : @State G L) : Prop :=
  IsTopoOrdered Γ struct_w ϕ s.pending ∧
  (∀ r ∈ s.pending, ∀ b, dependsOn Γ struct_w ϕ b r →
      isFixed struct_w s b ∨
      ∃ b' ∈ s.pending, sameClass_w struct_w b b')

/-- Head-readiness: when `s.pending = c :: cs`, every class that `c`
    depends on is already fixed by `s.C`. This is the bridge from the
    dependency relation to `isFullyForced`. -/
theorem head_ready
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    [Finite (G.Functions 0)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    {s : @State G L} {c : L.Anf.Functions 0} {cs : List (L.Anf.Functions 0)}
    (hp : s.pending = c :: cs)
    (hPR : PendingReady Γ struct_w ϕ s)
    {b : L.Anf.Functions 0}
    (hdep : dependsOn Γ struct_w ϕ b c) :
    isFixed struct_w s b := by
  have hc_in : c ∈ s.pending := by rw [hp]; exact List.mem_cons_self
  rcases hPR.2 c hc_in b hdep with hfix | ⟨b', hb'mem, hsame⟩
  · exact hfix
  -- b' lies in pending = c :: cs.
  rw [hp] at hb'mem
  rcases List.mem_cons.mp hb'mem with hbc | hbcs
  · -- b' = c, so b is same-class to c, contradicting irreflexivity of dependsOn.
    subst hbc
    exact (dependsOn_irreflexive_class hw_sat hw_acyc hgt_w hInj hsame hdep).elim
  · -- b' ∈ cs, contradicting the topo-ordering clause for the head.
    have hTop := hPR.1
    rw [hp] at hTop
    exact (hTop.1 b hdep ⟨b', hbcs, hsame⟩).elim

/-- Existence of a reverse-topologically-ordered representative list
    covering (up to witness class) every constant mentioned in `Γ`.

    Proof deferred — see §§1b–1d of the continuation plan. The intended
    argument: `dependsOn` is acyclic (from `hw_acyc` via the
    edge-to-selector-step bridge); `L.Anf.Functions 0` is finite by the
    typeclass assumptions on the surrounding pipeline; so by standard
    finite-acyclic-graph machinery a reverse-topological order on a
    covering set of class representatives exists. -/
theorem exists_topo_covering
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    [Finite (G.Functions 0)] [Finite (L.Anf.Functions 0)]
    (Γ : L.Anf.Theory)
    (struct_w : L.Anf.Structure Mw) (ϕ : (QF_DT.Language G) →ᴸ L)
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ) :
    ∃ l : List (L.Anf.Functions 0),
      (∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ,
          ∃ r ∈ l, sameClass_w struct_w c r) ∧
      IsTopoOrdered Γ struct_w ϕ l := by
  classical
  haveI : Fintype (L.Anf.Functions 0) := Fintype.ofFinite _
  -- Well-foundedness of `TransGen dependsOn` on the finite carrier.
  haveI : IsTrans (L.Anf.Functions 0) (Relation.TransGen (dependsOn Γ struct_w ϕ)) :=
    ⟨@Relation.TransGen.trans _ _⟩
  haveI : Std.Irrefl (Relation.TransGen (dependsOn Γ struct_w ϕ)) :=
    ⟨TransGen_dependsOn_irrefl hw_sat hw_acyc hgt_w hInj⟩
  have hWF : WellFounded (Relation.TransGen (dependsOn Γ struct_w ϕ)) :=
    Finite.wellFounded_of_trans_of_irrefl _
  -- Auxiliary: every finite subset admits a topo-ordered enumeration.
  suffices haux : ∀ s : Finset (L.Anf.Functions 0),
      ∃ l : List (L.Anf.Functions 0),
        (∀ x ∈ s, x ∈ l) ∧ (∀ x ∈ l, x ∈ s) ∧ IsTopoOrdered Γ struct_w ϕ l by
    obtain ⟨l, hCov, _, hTopo⟩ := haux Finset.univ
    refine ⟨l, ?_, hTopo⟩
    intro _ _ c _
    exact ⟨c, hCov c (Finset.mem_univ _), sameClass_w_refl struct_w c⟩
  intro s
  refine s.strongInductionOn (fun s ih => ?_)
  by_cases hs : s = ∅
  · refine ⟨[], ?_, ?_, ?_⟩
    · intro x hx; simp [hs] at hx
    · intro x hx; simp at hx
    · trivial
  · have hsNE : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    -- Extract a `TransGen dependsOn`-minimal element `r` of `s`.
    obtain ⟨r, hrs, hrmin⟩ :=
      hWF.has_min (s : Set (L.Anf.Functions 0))
        (by rcases hsNE with ⟨x, hx⟩; exact ⟨x, hx⟩)
    have hSub : s.erase r ⊂ s := Finset.erase_ssubset hrs
    obtain ⟨l, hCov, hSubL, hTopo⟩ := ih (s.erase r) hSub
    refine ⟨r :: l, ?_, ?_, ?_, hTopo⟩
    · intro x hxs
      by_cases hxr : x = r
      · subst hxr; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hCov x (Finset.mem_erase.mpr ⟨hxr, hxs⟩))
    · intro x hxl
      rcases List.mem_cons.mp hxl with hxr | hxl'
      · subst hxr; exact hrs
      · exact Finset.mem_of_mem_erase (hSubL x hxl')
    · rintro b hdep ⟨b', hb'l, hclass⟩
      have hb'_s : b' ∈ s := Finset.mem_of_mem_erase (hSubL b' hb'l)
      have hdep' : dependsOn Γ struct_w ϕ b' r :=
        (dependsOn_left_class_invariant_iff Γ struct_w ϕ hclass).mp hdep
      exact hrmin b' hb'_s (Relation.TransGen.single hdep')

/-! ### Unified "fully forced" head case (Steps 6 + 7)

Cases 6 (constructor-forced) and 7 (selector+tester-forced) of the plan
share a single semantic core once the dependency relation is in place: in
*both* cases, every position of the head's active witness constructor has
its parent class determined by the rewritten query *and* every such
parent class is already fixed at the current state. The only difference
is whether the position is forced by a constructor equation or by a
selector equation — and that difference has already been absorbed into
`parentClasses` (which lumps both kinds of evidence into the same set).

So the constructor-forced and selector+tester-forced cases are dispatched
by the same code path, parameterized on the predicate `isFullyForced`
defined below. The genuinely distinct case is the bad-set / partially-free
case (Case 3 in the plan), which is the only one that actually requires
`[Infinite G.GroundTerm]`. -/

/-- The head representative `r` is *fully forced at state `s`* iff every
    position of [r]'s active witness constructor has at least one
    query-forced parent class member that is already fixed at `s`.

    This is the unifying predicate for cases 6 (constructor-forced) and
    7 (selector+tester-forced) of the plan: in both cases, the head ground
    term is uniquely determined by the (already-fixed) parent classes. -/
def isFullyForced
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    (Γ : L.Anf.Theory)
    (struct_w : L.Anf.Structure Mw) (ϕ : (QF_DT.Language G) →ᴸ L)
    (s : @State G L) (r : L.Anf.Functions 0) : Prop :=
  ∀ i : Fin (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r).1,
    ∃ b ∈ parentClasses Γ struct_w ϕ r i, isFixed struct_w s b

/-- Pick a parent constant for position `i` from the witnesses provided by
    `isFullyForced`. The choice is arbitrary at each position; the
    well-definedness lemma below shows the resulting head ground term is
    independent of the choice (modulo the invariant). -/
noncomputable def chosenParent
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    {s : @State G L} {r : L.Anf.Functions 0}
    (h : isFullyForced Γ struct_w ϕ s r)
    (i : Fin (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r).1) :
    L.Anf.Functions 0 := (h i).choose

/-- Pick the committed pair witnessing `chosenParent`'s fixedness. -/
noncomputable def chosenParentPair
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    {s : @State G L} {r : L.Anf.Functions 0}
    (h : isFullyForced Γ struct_w ϕ s r)
    (i : Fin (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r).1) :
    L.Anf.Functions 0 × G.GroundTerm :=
  (h i).choose_spec.2.choose

theorem chosenParentPair_mem_C
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    {s : @State G L} {r : L.Anf.Functions 0}
    (h : isFullyForced Γ struct_w ϕ s r)
    (i : Fin (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r).1) :
    chosenParentPair h i ∈ s.C :=
  (h i).choose_spec.2.choose_spec.1

theorem chosenParentPair_sameClass
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    {s : @State G L} {r : L.Anf.Functions 0}
    (h : isFullyForced Γ struct_w ϕ s r)
    (i : Fin (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r).1) :
    sameClass_w struct_w (chosenParentPair h i).1 (chosenParent h i) :=
  (h i).choose_spec.2.choose_spec.2

/-- The forced ground term for the head class, built as a constructor
    application of the active witness constructor symbol to the committed
    interpretations of the chosen parent constants at each position.

    Unifying step for cases 6 and 7: this single definition produces the
    head ground term whether the positions were originally forced by a
    constructor equation, by selector equations, or by any mix of the two. -/
noncomputable def forcedHeadTerm
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    {s : @State G L} {r : L.Anf.Functions 0}
    (h : isFullyForced Γ struct_w ϕ s r) : G.GroundTerm :=
  let tst := R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r
  QF_DT.constructorMap tst.2 (fun i => (chosenParentPair h i).2)

/-- Well-definedness of `forcedHeadTerm`: any other valid choice of parent
    constants and committed pairs yields the same ground term, *provided*
    each alternative parent at position `i` lies in the same witness class
    as `chosenParent h i`. The class-uniqueness hypothesis is genuine
    content — different sentences in `Γ` could in principle force the same
    position to different witness classes; `commit_exists` discharges that
    by reasoning from `hw_sat` (the witness model satisfies every forcing
    sentence, so if two sentences force position `i` to two different
    constants, those constants must be in the same witness class).

    The well-definedness conclusion itself is then a direct consequence of
    invariant clause (5) (committed-unification exactness): same-class
    committed constants receive equal ground terms. -/
theorem forcedHeadTerm_eq_of_class_aligned
    [Finite (QF_DT.Tester G)] [Nonempty (QF_DT.Tester G)]
    {Γ : L.Anf.Theory}
    {struct_w : L.Anf.Structure Mw} {ϕ : (QF_DT.Language G) →ᴸ L}
    {s : @State G L} {r : L.Anf.Functions 0}
    (h : isFullyForced Γ struct_w ϕ s r)
    (hI : Invariant ϕ struct_w s)
    (altPair :
      Fin (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r).1 →
        L.Anf.Functions 0 × G.GroundTerm)
    (altMem : ∀ i, altPair i ∈ s.C)
    (altClass : ∀ i, sameClass_w struct_w (altPair i).1 (chosenParent h i)) :
    forcedHeadTerm h =
      QF_DT.constructorMap
        (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r).2
        (fun i => (altPair i).2) := by
  show QF_DT.constructorMap
        (R6_1_6_2_TesterElim.activeWitnessTester struct_w ϕ r).2
        (fun i => (chosenParentPair h i).2) = _
  unfold QF_DT.constructorMap
  refine congrArg _ ?_
  funext i
  have hExact : ∀ p ∈ s.C, ∀ q ∈ s.C,
      p.2 = q.2 ↔ sameClass_w struct_w p.1 q.1 := hI.2.2.2.2
  have hch_mem := chosenParentPair_mem_C h i
  have hch_class := chosenParentPair_sameClass h i
  have hclass : sameClass_w struct_w (chosenParentPair h i).1 (altPair i).1 :=
    sameClass_w_trans struct_w hch_class
      (sameClass_w_symm struct_w (altClass i))
  exact (hExact (chosenParentPair h i) hch_mem (altPair i) (altMem i)).mpr hclass


/-- The single algorithmic content of the model construction: under the
    `Invariant` hypothesis, a valid commitment exists for the head of the
    pending list. The proof is by case analysis on `c`'s role in `s.query`
    (constructor-forced / selector+tester-forced / arbitrary witness-guided),
    using `[Infinite G.GroundTerm]` plus the witness's tester/selector data
    for the bad-set argument. All other lemmas about `commitForHead` /
    `reduce` reduce to `Classical.choose_spec` of this existence claim. -/
theorem commit_exists
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)] [Nonempty (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L) (struct_w : L.Anf.Structure Mw)
    (Γ : L.Anf.Theory)
    (_hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (_hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (_hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (_hInj : FirstOrder.Language.LHom.Injective ϕ)
    (s : @State G L) (c : L.Anf.Functions 0) (cs : List (L.Anf.Functions 0))
    (_hp : s.pending = c :: cs) (_hI : Invariant ϕ struct_w s) :
    ∃ commits query',
      IsValidCommitment ϕ struct_w s c cs commits query' := sorry

noncomputable def commitForHead
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)] [Nonempty (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (Γ : L.Anf.Theory)
    (hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    (s : @State G L) (c : L.Anf.Functions 0) :
    @PartialAssignment G L × L.Anf.Theory :=
  open Classical in
  if h : ∃ cs, s.pending = c :: cs ∧ Invariant ϕ struct_w s
    then
      let cs := h.choose
      let hp : s.pending = c :: cs := h.choose_spec.1
      let hI : Invariant ϕ struct_w s := h.choose_spec.2
      let ex := commit_exists ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s c cs hp hI
      (ex.choose, ex.choose_spec.choose)
    else ([], s.query)

/-- Deterministic reduction step: consume the head of `s.pending`, append the
    commitments produced by `commitForHead`, and replace the residual query.
    If `s.pending` is empty, leave `s` unchanged (this case is excluded by the
    solver, which only calls `reduce` on nonempty `pending`). -/
noncomputable def reduce
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)] [Nonempty (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (Γ : L.Anf.Theory)
    (hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    (s : @State G L) : @State G L :=
  match s.pending with
  | [] => s
  | c :: cs =>
      let nc := commitForHead ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s c
      { C := s.C ++ nc.1, query := nc.2, pending := cs }

/-- The single specification lemma for `commitForHead`. Both `reduce_sound`
    and `reduce_preserves_invariant` reduce to this. The actual content (the
    local-fragment construction and the bad-set arbitrary-choice argument
    described in the plan) lives entirely in `commit_exists`. -/
theorem commitForHead_spec
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)] [Nonempty (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (Γ : L.Anf.Theory)
    (hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    (s : @State G L)
    (c : L.Anf.Functions 0) (cs : List (L.Anf.Functions 0))
    (hp : s.pending = c :: cs)
    (hI : Invariant ϕ struct_w s) :
    let post : @State G L :=
      { C := s.C ++ (commitForHead ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s c).1,
        query := (commitForHead ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s c).2,
        pending := cs }
    (post.Realizable ϕ → s.Realizable ϕ) ∧
    (∀ γ ∈ post.query,
        ∃ c' ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ,
          ∃ r ∈ cs, sameClass_w struct_w c' r) ∧
    (∀ p ∈ post.C, ∀ q ∈ post.C, p.1 = q.1 → p.2 = q.2) ∧
    (∀ p ∈ post.C, ¬ ∃ g : (QF_DT.Language G).Functions 0,
        ϕ.anf.onFunction g = p.1) ∧
    (∀ p ∈ post.C, ∀ d : L.Anf.Functions 0,
        sameClass_w struct_w p.1 d → ∃ q ∈ post.C, q.1 = d) ∧
    (∀ p ∈ post.C, ∀ q ∈ post.C, p.2 = q.2 ↔ sameClass_w struct_w p.1 q.1) := by
  -- Unfold `commitForHead` along the `if` branch where the existence holds.
  have hex : ∃ cs', s.pending = c :: cs' ∧ Invariant ϕ struct_w s := ⟨cs, hp, hI⟩
  -- Witness identification: `hex.choose` may differ from `cs`, but
  -- `s.pending = c :: hex.choose` together with `s.pending = c :: cs`
  -- forces `hex.choose = cs`.
  have hcs : hex.choose = cs := by
    have h1 : s.pending = c :: hex.choose := hex.choose_spec.1
    have h2 : (c :: hex.choose : List _) = c :: cs := h1.symm.trans hp
    exact (List.cons.injEq _ _ _ _).mp h2 |>.2
  -- Now unfold and discharge via `commit_exists.choose_spec`.
  unfold commitForHead
  rw [dif_pos hex]
  -- Replace `hex.choose` by `cs` everywhere.
  set cs' := hex.choose with hcs_def
  set hp' : s.pending = c :: cs' := hex.choose_spec.1
  set hI' : Invariant ϕ struct_w s := hex.choose_spec.2
  have ex := commit_exists ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s c cs' hp' hI'
  have hspec := ex.choose_spec.choose_spec
  -- `hspec` is `IsValidCommitment ϕ struct_w s c cs' commits query'`, but
  -- we need it on `cs`. Substitute via `hcs : cs' = cs`.
  subst hcs
  exact hspec

/-- Soundness of one reduction step: existence of a realizing structure for
    the post-step state implies one for the pre-step state. This is the
    backward transport invoked at every recursive return. -/
theorem reduce_sound
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)] [Nonempty (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (Γ : L.Anf.Theory)
    (hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    (s : @State G L) (hI : Invariant ϕ struct_w s) :
    (reduce (G := G) (L := L) ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s).Realizable ϕ →
      s.Realizable ϕ := by
  unfold reduce
  match hp : s.pending with
  | [] =>
      intro h
      -- post-state equals s, so realizability transports trivially.
      exact h
  | c :: cs =>
      intro h
      exact ((commitForHead_spec ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s c cs hp hI).1) h

/-- Strict decrease of `pending` under `reduce`, used as the termination
    measure for the recursive solver. With the head-popping definition of
    `reduce`, this is just `List.length_cons` on the nonempty case. -/
theorem reduce_decreases
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)] [Nonempty (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (Γ : L.Anf.Theory)
    (hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    (s : @State G L) (h : s.pending ≠ []) :
    (reduce (G := G) (L := L) ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s).pending.length
      < s.pending.length := by
  unfold reduce
  match hp : s.pending with
  | [] => exact (h hp).elim
  | c :: cs =>
      simp

theorem reduce_preserves_invariant
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)] [Nonempty (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (Γ : L.Anf.Theory)
    (hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    (s : @State G L) (hI : Invariant ϕ struct_w s) :
    Invariant ϕ struct_w (reduce (G := G) (L := L) ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s) := by
  unfold reduce
  match hp : s.pending with
  | [] =>
      -- post-state equals s, so the invariant transports trivially.
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro γ hγ
        obtain ⟨c, hc, r, hr, hsame⟩ := hI.1 γ (by simpa [hp] using hγ)
        rw [hp] at hr
        simp at hr
      · simpa using hI.2.1
      · simpa using hI.2.2.1
      · simpa using hI.2.2.2.1
      · simpa using hI.2.2.2.2
  | c :: cs =>
      have hspec := commitForHead_spec ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s c cs hp hI
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro γ hγ
        exact hspec.2.1 γ hγ
      · exact hspec.2.2.1
      · exact hspec.2.2.2.1
      · exact hspec.2.2.2.2.1
      · exact hspec.2.2.2.2.2

/-- Base case of `solve`: when the residual query is empty, build the final
    structure on `G.GroundTerm` interpreting the committed constants and
    admitting the QF_DT embedding.

    Construction (per `plan-modelConstruction.prompt.md`, line 4 simplifying
    assumption): expand the canonical QF_DT term model `QF_DT.Structure G`
    along `ϕ.anf` (this requires `ϕ` injective and gives the right values
    on every `ϕ.anf`-image symbol, so `containsDatatypes` holds). On the
    finitely many ANF constants committed in `s.C` (which are all *outside*
    the `ϕ.anf` image by `Invariant`), override the `funMap` to return the
    committed ground term. Functionality of `s.C` (also from `Invariant`)
    makes the override well-defined. -/
noncomputable def baseCase
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (_hempty : s.query = ∅)
    (hI : Invariant ϕ struct_w s)
    (hInj : FirstOrder.Language.LHom.Injective ϕ) :
    s.Realizable ϕ := by
  classical
  -- Project the relevant clauses out of the invariant.
  have hCfun : ∀ p ∈ s.C, ∀ q ∈ s.C, p.1 = q.1 → p.2 = q.2 := hI.2.1
  have hCnoImg : ∀ p ∈ s.C, ¬ ∃ g : (QF_DT.Language G).Functions 0,
      ϕ.anf.onFunction g = p.1 := hI.2.2.1
  -- `ϕ.anf` is injective whenever `ϕ` is, because `LHom.anf` post-composes
  -- with `Sum.inl` (an injection).
  have hInjAnf : FirstOrder.Language.LHom.Injective ϕ.anf := by
    refine ⟨?_, ?_⟩
    · intro n f₁ f₂ h
      exact hInj.onFunction (Sum.inl_injective h)
    · intro n R₁ R₂ h
      exact hInj.onRelation (Sum.inl_injective h)
  -- Base structure obtained by expanding the QF_DT term model along `ϕ.anf`.
  -- We pass `QF_DT.Structure G` explicitly via `@`-form (rather than via a
  -- `letI`) so that the only typeclass instance of
  -- `(QF_DT.Language G).Structure G.GroundTerm` later visible to elaboration
  -- is the one carried by the embedding's explicit source argument.
  let baseStruct : L.Anf.Structure G.GroundTerm :=
    @Reduct.expandAlong _ _ ϕ.anf hInjAnf G.GroundTerm _ (QF_DT.Structure G)
  have hreduct_base : ϕ.anf.reduct G.GroundTerm = QF_DT.Structure G :=
    @Reduct.reduct_expandAlong _ _ ϕ.anf hInjAnf G.GroundTerm _ (QF_DT.Structure G)
  -- Override `funMap` on arity-0 symbols committed in `s.C`.
  let struct : L.Anf.Structure G.GroundTerm := {
    funMap := fun {n} f xs =>
      match n, f, xs with
      | 0, c, xs =>
          if h : ∃ p ∈ s.C, p.1 = c then h.choose.2
          else baseStruct.funMap c xs
      | _+1, f, xs => baseStruct.funMap f xs
    RelMap := fun {_} R xs => baseStruct.RelMap R xs
  }
  -- Show the structure agrees with `baseStruct` on every `ϕ.anf`-image
  -- function symbol; this is the key fact for `containsDatatypes`.
  have hfun_image : ∀ {n} (g : (QF_DT.Language G).Functions n)
      (xs : Fin n → G.GroundTerm),
      struct.funMap (ϕ.anf.onFunction g) xs = baseStruct.funMap (ϕ.anf.onFunction g) xs := by
    intro n g xs
    cases n with
    | zero =>
        -- s.C does not contain any `ϕ.anf`-image symbol, so the `else` branch fires.
        change (if h : ∃ p ∈ s.C, p.1 = ϕ.anf.onFunction g then h.choose.2
                else baseStruct.funMap (ϕ.anf.onFunction g) xs)
              = baseStruct.funMap (ϕ.anf.onFunction g) xs
        have hneg : ¬ ∃ p ∈ s.C, p.1 = ϕ.anf.onFunction g := by
          rintro ⟨p, hp, hpeq⟩
          exact hCnoImg p hp ⟨g, hpeq.symm⟩
        rw [dif_neg hneg]
    | succ n =>
        rfl
  refine ⟨struct, ?_, ?_, ?_⟩
  · -- groundTermsInEmbeddingImage: identity is the embedding witness, and
    -- since the source and target carriers both literally equal `G.GroundTerm`,
    -- the surjectivity-of-realizations clause is dispatched by `g := realize t`.
    refine ⟨?_, ?_⟩
    · -- The embedding (identity).
      refine
        (@FirstOrder.Language.Embedding.mk (QF_DT.Language G)
          G.GroundTerm G.GroundTerm
          (QF_DT.Structure G)
          (@FirstOrder.Language.LHom.reduct _ _ ϕ.anf G.GroundTerm struct)
          ⟨id, Function.injective_id⟩ ?_ ?_)
      · intro n g xs
        change (QF_DT.Structure G).funMap g xs
              = struct.funMap (ϕ.anf.onFunction g) xs
        rw [hfun_image g xs]
        have hfm : baseStruct.funMap (ϕ.anf.onFunction g) xs
                = (@FirstOrder.Language.LHom.reduct _ _ ϕ.anf G.GroundTerm baseStruct).funMap g xs := rfl
        rw [hfm, hreduct_base]
      · intro n R xs
        change baseStruct.RelMap (ϕ.anf.onRelation R) (id ∘ xs)
            ↔ (QF_DT.Structure G).RelMap R xs
        have hrm : baseStruct.RelMap (ϕ.anf.onRelation R) xs
                ↔ (@FirstOrder.Language.LHom.reduct _ _ ϕ.anf G.GroundTerm baseStruct).RelMap R xs :=
          Iff.rfl
        rw [show (id : G.GroundTerm → G.GroundTerm) ∘ xs = xs from rfl, hrm,
            hreduct_base]
    · -- Surjectivity of realizations onto the embedding image: trivial since
      -- the embedding is `id` and the carrier is `G.GroundTerm`.
      intro t
      refine ⟨@FirstOrder.Language.Term.realize L.Anf G.GroundTerm struct Empty default t, ?_⟩
      rfl
  · -- Each committed pair `(c, t) ∈ s.C` is interpreted as `t`.
    intro p hp
    -- Definitional unfolding of `struct.funMap` on arity-0:
    have hex : ∃ q ∈ s.C, q.1 = p.1 := ⟨p, hp, rfl⟩
    show (if h : ∃ q ∈ s.C, q.1 = p.1 then h.choose.2
          else baseStruct.funMap p.1 default) = p.2
    rw [dif_pos hex]
    -- `hex.choose ∈ s.C` and `hex.choose.1 = p.1`, so by functionality
    -- `hex.choose.2 = p.2`.
    have hch_mem : hex.choose ∈ s.C := hex.choose_spec.1
    have hch_eq : hex.choose.1 = p.1 := hex.choose_spec.2
    exact hCfun hex.choose hch_mem p hp hch_eq
  · -- The residual query is empty, so satisfaction is vacuous.
    rw [_hempty]
    exact ⟨fun γ hγ => hγ.elim⟩

/-- The recursive solver: given an invariant-respecting state, produce a
    realizing structure. Recursion is on `s.pending.length`. -/
noncomputable def solve
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)] [Nonempty (QF_DT.Tester G)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (Γ : L.Anf.Theory)
    (hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hw_sat : struct_w ⊨ R5to6_EmbeddingElim.rewrite ϕ Γ)
    (hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
    (hgt_w : struct_w.groundTermsInEmbeddingImage ϕ.anf)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    (s : @State G L)
    (hI : Invariant ϕ struct_w s) :
    s.Realizable ϕ := by
  by_cases hp : s.pending = []
  · have hempty : s.query = ∅ := invariant_pending_empty ϕ struct_w s hI hp
    exact baseCase ϕ struct_w s hempty hI hInj
  · have hI' : Invariant ϕ struct_w
        (reduce (G := G) (L := L) ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s) :=
      reduce_preserves_invariant ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s hI
    have hdec :
        (reduce (G := G) (L := L) ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s).pending.length
          < s.pending.length :=
      reduce_decreases ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s hp
    have ih := solve ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj
      (reduce (G := G) (L := L) ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s) hI'
    exact reduce_sound ϕ struct_w Γ hshape hw_sat hw_acyc hgt_w hInj s hI ih
termination_by s.pending.length

/-- A choice of pending equivalence-class representatives, one per `c` mentioned
    in `Γ`, listed in some dependency-respecting order. The exact ordering is
    determined by the witness `struct` (so that `reduce` can consume classes in
    a way that respects acyclicity). The list itself is left abstract here:
    we take an arbitrary list whose membership covers every mentioned
    constant (an existence hypothesis to be discharged from `[Finite Γ]`
    in the calling theorem). -/
noncomputable def initialPending
    (Γ : L.Anf.Theory) (_struct_w : L.Anf.Structure Mw) :
    List (L.Anf.Functions 0) :=
  open Classical in
  if h : ∃ l : List (L.Anf.Functions 0),
            ∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ l
    then h.choose else []

/-- Spec for `initialPending`: every constant mentioned in some sentence of
    `Γ` is included in the initial pending list, provided such a covering
    list exists.

    The plan's "Fixed-class exclusion" optimization is intentionally not used
    in the first formalization pass: including all mentioned constants makes
    the invariant immediate; the corresponding `commitForHead` step for a
    fixed class then just produces a deterministic commitment with no
    bad-set argument. -/
theorem initialPending_covers_mentioned
    (Γ : L.Anf.Theory) (struct_w : L.Anf.Structure Mw)
    (hex : ∃ l : List (L.Anf.Functions 0),
      ∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ l)
    {γ : L.Anf.Sentence} (hγ : γ ∈ Γ)
    {c : L.Anf.Functions 0}
    (hc : c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ) :
    c ∈ initialPending Γ struct_w := by
  unfold initialPending
  rw [dif_pos hex]
  exact hex.choose_spec γ hγ c hc

/-- The initial state: nothing committed, full residual query, every mentioned
    constant pending (one representative per witness equivalence class, in a
    dependency-respecting order). -/
noncomputable def initialState
    (Γ : L.Anf.Theory) (struct_w : L.Anf.Structure Mw) :
    @State G L :=
  { C := []
    query := Γ
    pending := initialPending Γ struct_w }

/-- The initial state's residual query is the full input theory `Γ`. -/
theorem initialState_query
    (Γ : L.Anf.Theory) (struct_w : L.Anf.Structure Mw) :
    (initialState (G := G) (L := L) Γ struct_w).query = Γ := rfl

theorem initialState_C_empty
    (Γ : L.Anf.Theory) (struct_w : L.Anf.Structure Mw) :
    (initialState (G := G) (L := L) Γ struct_w).C = [] := rfl

theorem initialState_invariant
    (Γ : L.Anf.Theory) (struct_w : L.Anf.Structure Mw)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (hex : ∃ l : List (L.Anf.Functions 0),
      ∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ l)
    (hmentions : ∀ γ ∈ Γ,
      (R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ).Nonempty) :
    Invariant ϕ struct_w (initialState (G := G) (L := L) Γ struct_w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro γ hγ
    rcases hmentions γ hγ with ⟨c, hc⟩
    refine ⟨c, hc, c, ?_, sameClass_w_refl struct_w c⟩
    exact initialPending_covers_mentioned Γ struct_w hex hγ hc
  · -- C is empty in the initial state, so functionality is vacuous.
    intro p hp
    cases hp
  · intro p hp
    cases hp
  · -- Classwise commitment: vacuous for empty C.
    intro p hp
    cases hp
  · -- Committed-unification exactness: vacuous for empty C.
    intro p hp
    cases hp

end ModelConstruction

section Equisat

-- For the equisatisfiability theorems we constrain everything to `Type 0`:
-- this avoids universe acrobatics (the hard direction's witness lives on
-- `G.GroundTerm`, which sits in the same universe as `G.Functions 0`).
-- The original SMT-LIB workflow only needs `G` whose function/relation
-- symbols are concrete types, so this is not a real restriction.
variable {G : FirstOrder.Language.{0, 0}} {L : FirstOrder.Language}
variable {M : Type 0}

private noncomputable def closeTerm0
    (t : L.Anf.Term (Empty ⊕ Fin 0)) : L.Anf.GroundTerm :=
  t.relabel (Sum.elim id Fin.elim0)

private lemma default_sum_eq_comp_default_empty
    {M : Type 0} :
    (default : Empty ⊕ Fin 0 → M) =
      ((default : Empty → M) ∘ (Sum.elim id Fin.elim0)) := by
  funext x
  cases x with
  | inl h => cases h
  | inr i => exact Fin.elim0 i

private lemma realize_closeTerm0
    (struct : L.Anf.Structure M)
    (t : L.Anf.Term (Empty ⊕ Fin 0)) :
    @FirstOrder.Language.Term.realize L.Anf M struct
      (Empty ⊕ Fin 0) (default : Empty ⊕ Fin 0 → M) t
      =
    @FirstOrder.Language.Term.realize L.Anf M struct
      Empty (default : Empty → M) (closeTerm0 (L := L) t) := by
  have hrel :=
    (FirstOrder.Language.Term.realize_relabel
      (t := t)
      (g := (Sum.elim id Fin.elim0 : Empty ⊕ Fin 0 → Empty))
      (v := (default : Empty → M)))
  have hv :
      (default : Empty ⊕ Fin 0 → M) =
        ((default : Empty → M) ∘ (Sum.elim id Fin.elim0)) :=
    default_sum_eq_comp_default_empty (M := M)
  simp [closeTerm0, hv]

private lemma realize_func_const0
    (struct : L.Anf.Structure M)
    (c : L.Anf.Functions 0) :
    FirstOrder.Language.Term.realize (M := M) (default : Empty ⊕ Fin 0 → M)
      ((FirstOrder.Language.Term.func c default) : L.Anf.Term (Empty ⊕ Fin 0))
      = struct.funMap c default := by
  change struct.funMap c
      (fun i : Fin 0 => FirstOrder.Language.Term.realize (M := M) default
        ((default : Fin 0 → L.Anf.Term (Empty ⊕ Fin 0)) i))
    = struct.funMap c default
  congr 1
  funext i; exact Fin.elim0 i

private lemma constructorPreimage_some_eq
    (ϕ : (QF_DT.Language G) →ᴸ L)
    {n : Nat} {f : L.Functions n} {f' : G.Functions n}
    (hpre : R5A_ConstructorElim.constructorPreimage? ϕ f = some f') :
    ϕ.onFunction (.inl f') = f := by
  unfold R5A_ConstructorElim.constructorPreimage? at hpre
  by_cases h : ∃ g' : G.Functions n, ϕ.onFunction (.inl g') = f
  · simp [h] at hpre
    simpa [hpre] using (Classical.choose_spec h)
  · simp [h] at hpre

/-! ### Easy direction of equisatisfiability

With the strengthened hypothesis `groundTermsInEmbeddingImage ϕ.anf struct`,
the input model itself can serve as the post-rewrite witness. The QF_DT
embedding `e` is forced to act canonically on selector applications (by
the embedding's commuting-square law), and every ANF constant `c` has a
designated ground-term preimage `g_c` with `e g_c = struct.funMap c default`.
The added axioms then hold:

  · `infinitelyAcyclic`: any selector chain through image elements
    corresponds, via `e`, to a canonical selector chain on `G.GroundTerm`
    (which strictly decreases term depth, hence is acyclic).
  · `exclusivityTheory`: tester relations on `e g_c` correspond to
    `testerMap` on `g_c`, of which exactly one fires.
  · `constantsTheory`: similarly, `tester_f(c) ↔ c = f` reduces to
    `testerMap (.0,f) g_c ↔ g_c = .func f default`, both sides
    equivalent under `e`'s injectivity.
  · `R5A.rewriteSentence`: the per-sentence flattening preserves models
    in any structure that satisfies the original sentence. -/

private noncomputable def gdepth : G.GroundTerm → Nat
  | .var v => Empty.elim v
  | @FirstOrder.Language.Term.func _ _ n _ ts =>
      Nat.succ (Finset.sup Finset.univ (fun i : Fin n => gdepth (ts i)))

private lemma gdepth_subterm_lt {n : Nat}
    (f : G.Functions n) (ts : Fin n → G.GroundTerm) (i : Fin n) :
    gdepth (ts i) < gdepth (@FirstOrder.Language.Term.func _ Empty n f ts) := by
  simpa [gdepth] using Nat.lt_succ_of_le
    (Finset.le_sup (s := Finset.univ)
      (f := fun j : Fin n => gdepth (ts j))
      (hb := by simp))

private lemma gdepth_selector_lt_of_tester
    (s : QF_DT.Selector G) (g : G.GroundTerm)
    (ht : QF_DT.testerMap ⟨_, s.2.1⟩ g) :
    gdepth (QF_DT.selectorMap s g) < gdepth g := by
  cases g with
  | var v => cases v
  | @func n f ts =>
      dsimp [QF_DT.testerMap] at ht
      cases ht
      simpa [QF_DT.selectorMap] using gdepth_subterm_lt (G := G) s.2.1 ts s.2.2

private noncomputable def pullSelectorChain
    (g : G.GroundTerm) (selector_chain : List (QF_DT.Selector G)) : G.GroundTerm :=
  match selector_chain with
  | [] => g
  | s :: ss => pullSelectorChain (QF_DT.selectorMap s g) ss

private lemma apply_selector_chain_transport
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct : L.Anf.Structure M)
    (e : @FirstOrder.Language.Embedding (QF_DT.Language G)
      G.GroundTerm M
      (QF_DT.Structure G)
      (@FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct))
    : ∀ (selector_chain : List (QF_DT.Selector G)) (x : M) (g : G.GroundTerm),
        e g = x →
        Freeness.apply_selector_chain ϕ.anf struct x selector_chain
          = e (pullSelectorChain (G := G) g selector_chain) := by
  letI : (QF_DT.Language G).Structure G.GroundTerm := QF_DT.Structure G
  letI : (QF_DT.Language G).Structure M :=
    @FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct
  intro selector_chain
  induction selector_chain with
  | nil =>
      intro x g hg
      simp [Freeness.apply_selector_chain, pullSelectorChain, hg]
  | cons s ss ih =>
      intro x g hg
      have hargs : (e ∘ (fun _ : Fin 1 => g)) = (fun _ : Fin 1 => x) := by
        funext i
        simp [Function.comp, hg]
      have hstep :
          e (QF_DT.selectorMap s g) =
            (@FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct).funMap
              (QF_DT.Selector.embed s) (fun _ => x) := by
        have hmf := e.map_fun' (QF_DT.Selector.embed s) (fun _ => g)
        have hstep' :
            e (QF_DT.selectorMap s g) =
              (@FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct).funMap
                (QF_DT.Selector.embed s) (e ∘ fun _ => g) := by
          simpa [QF_DT.funMap_embedSelector] using hmf
        simpa [hargs] using hstep'
      simpa [Freeness.apply_selector_chain, pullSelectorChain] using
        ih ((@FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct).funMap
          (QF_DT.Selector.embed s) (fun _ => x))
          (QF_DT.selectorMap s g) hstep

private lemma pullSelectorChain_depth_lt_of_valid
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct : L.Anf.Structure M)
    (e : @FirstOrder.Language.Embedding (QF_DT.Language G)
      G.GroundTerm M
      (QF_DT.Structure G)
      (@FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct))
    : ∀ (selector_chain : List (QF_DT.Selector G)) (x : M) (g : G.GroundTerm),
        e g = x →
        Freeness.selector_chain_valid ϕ.anf struct x selector_chain →
        selector_chain ≠ [] →
        gdepth (pullSelectorChain (G := G) g selector_chain) < gdepth g := by
  letI : (QF_DT.Language G).Structure G.GroundTerm := QF_DT.Structure G
  letI : (QF_DT.Language G).Structure M :=
    @FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct
  intro selector_chain
  induction selector_chain with
  | nil =>
      intro x g hg hvalid hne
      exact (hne rfl).elim
  | cons s ss ih =>
      intro x g hg hvalid hne
      rcases hvalid with ⟨_himg, htest, htail⟩
      have hargs : (e ∘ (fun _ : Fin 1 => g)) = (fun _ : Fin 1 => x) := by
        funext i
        simp [Function.comp, hg]
      have htest_src :
          (QF_DT.Structure G).RelMap (QF_DT.Tester.embed ⟨_, s.2.1⟩) (fun _ => g) := by
        have hmr := e.map_rel' (QF_DT.Tester.embed ⟨_, s.2.1⟩) (fun _ => g)
        have htest' :
            (@FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct).RelMap
              (QF_DT.Tester.embed ⟨_, s.2.1⟩) (e ∘ fun _ => g) := by
          simpa [hargs] using htest
        exact hmr.1 htest'
      have htest_tester : QF_DT.testerMap ⟨_, s.2.1⟩ g := by
        simpa [QF_DT.relMap_Tester.embed] using htest_src
      have hdec_step :
          gdepth (QF_DT.selectorMap s g) < gdepth g :=
        gdepth_selector_lt_of_tester (G := G) s g htest_tester
      have hstep :
          e (QF_DT.selectorMap s g) =
            (@FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct).funMap
              (QF_DT.Selector.embed s) (fun _ => x) := by
        have hmf := e.map_fun' (QF_DT.Selector.embed s) (fun _ => g)
        have hstep' :
            e (QF_DT.selectorMap s g) =
              (@FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct).funMap
                (QF_DT.Selector.embed s) (e ∘ fun _ => g) := by
          simpa [QF_DT.funMap_embedSelector] using hmf
        simpa [hargs] using hstep'
      cases ss with
      | nil =>
          simpa [pullSelectorChain] using hdec_step
      | cons s' ss' =>
          have htail_ne : (s' :: ss') ≠ [] := by simp
          have hdec_tail :
              gdepth (pullSelectorChain (G := G) (QF_DT.selectorMap s g) (s' :: ss'))
                < gdepth (QF_DT.selectorMap s g) :=
            ih
              ((@FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct).funMap
                (QF_DT.Selector.embed s) (fun _ => x))
              (QF_DT.selectorMap s g)
              hstep htail htail_ne
          exact Nat.lt_trans hdec_tail hdec_step

/-- Acyclicity of canonical selector chains transports along the QF_DT
    embedding. Concrete obligation: given an infinite chain `[s₁,…,sₙ]`
    of canonical selectors valid at `x ∈ image(e)`, pull back to a chain
    on `G.GroundTerm` (using the embedding's commuting square for both
    `funMap` and `RelMap`); on `G.GroundTerm` it strictly decreases
    `Term.depth` on each step where the matching tester fires, so it
    cannot return to the start. -/
private theorem easy_infinitelyAcyclic_of_groundTermsInEmbeddingImage
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct : L.Anf.Structure M)
    (hgt : struct.groundTermsInEmbeddingImage ϕ.anf) :
    Freeness.infinitelyAcyclic ϕ.anf struct := by
  classical
  letI : (QF_DT.Language G).Structure G.GroundTerm := QF_DT.Structure G
  rcases hgt with ⟨e, hsurj⟩
  letI : (QF_DT.Language G).Structure M :=
    @FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct
  intro selector_chain x hvalid hne
  have hximg : Freeness.inGroundTermImage ϕ.anf struct x := by
    cases selector_chain with
    | nil =>
        simpa [Freeness.selector_chain_valid] using hvalid
    | cons s ss =>
        exact hvalid.1
  rcases hximg with ⟨g0_term, hxterm⟩
  rcases hsurj (ϕ.anf.onTerm ((QF_DT.lhom G).onTerm g0_term)) with ⟨g0, hg0⟩
  have hx : e g0 = x := by
    exact hg0.trans hxterm
  have happly :
      Freeness.apply_selector_chain ϕ.anf struct x selector_chain
        = e (pullSelectorChain (G := G) g0 selector_chain) :=
    apply_selector_chain_transport (G := G) (L := L) ϕ struct e selector_chain x g0 hx
  have hlt :
      gdepth (pullSelectorChain (G := G) g0 selector_chain) < gdepth g0 :=
    pullSelectorChain_depth_lt_of_valid (G := G) (L := L) ϕ struct e
      selector_chain x g0 hx hvalid hne
  intro happ_eq
  have heq : e (pullSelectorChain (G := G) g0 selector_chain) = e g0 := by
    rw [← happly, happ_eq, hx]
  have hpull_eq : pullSelectorChain (G := G) g0 selector_chain = g0 :=
    e.injective heq
  have : gdepth g0 < gdepth g0 := by
    simp [hpull_eq] at hlt
  exact (Nat.lt_irrefl _ this).elim

/-- Sentence-level R5A soundness in the easy direction: if the input
    structure satisfies `γ` and admits the QF_DT embedding, then it satisfies
    every sentence produced by `R5A_ConstructorElim.rewriteSentence ϕ γ`.

    For non-`equal`-of-`func`-of-`Sum.inl` shapes (and the `none` preimage
    case), `rewriteSentence` is the identity and the conclusion is immediate
    from `hγ`. The genuine work is the constructor case, where the rewrite
    splits the equation `const = func (.inl f) ts` into a tester atom, a
    rewritten constructor equation, and one selector equation per argument;
    each of these follows from `hγ` together with the embedding's commuting
    square applied to the canonical preimage of `realize const`. -/
private theorem easy_R5A_rewriteSentence_sat
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct : L.Anf.Structure M)
    (hgt : struct.groundTermsInEmbeddingImage ϕ.anf)
    (γ : L.Anf.Sentence) (hγ : struct ⊨ γ) :
    ∀ γ' ∈ R5A_ConstructorElim.rewriteSentence ϕ γ, struct ⊨ γ' := by
  classical
  cases γ with
  | falsum =>
      intro γ' hγ'
      simp [R5A_ConstructorElim.rewriteSentence] at hγ'
      subst hγ'; exact hγ
  | equal const t =>
      cases t with
      | var v =>
          intro γ' hγ'
          simp [R5A_ConstructorElim.rewriteSentence] at hγ'
          subst hγ'; exact hγ
      | func f ts =>
          cases f with
          | inl f =>
              cases hpre : R5A_ConstructorElim.constructorPreimage? ϕ f with
              | some f' =>
                  -- Rewrite splits into tester atom, rewritten constructor
                  -- equation, and selector equations. Each is derived by
                  -- transporting `hγ` through the embedding.
                  rcases hgt with ⟨e, hsurj⟩
                  letI : (QF_DT.Language G).Structure G.GroundTerm :=
                    QF_DT.Structure G
                  letI : (QF_DT.Language G).Structure M :=
                    @FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct
                  -- Bridge ϕ.onFunction (.inl f') = f.
                  have hf : ϕ.onFunction (.inl f') = f :=
                    constructorPreimage_some_eq (G := G) (L := L) ϕ hpre
                  -- ϕ.anf.onFunction (.inl f') = .inl f in L.Anf.
                  have hfanf : (ϕ.anf).onFunction (.inl f') = (.inl f : L.Anf.Functions _) := by
                    show (Sum.inl (ϕ.onFunction (.inl f')) : L.Anf.Functions _)
                       = .inl f
                    rw [hf]
                  -- For each i, get a preimage xs i of realize (ts i) under e.
                  have hSum : (Sum.elim (default : Empty → M) (default : Fin 0 → M))
                      = (default : Empty ⊕ Fin 0 → M) := by
                    funext x; cases x with
                    | inl h => cases h
                    | inr i => exact Fin.elim0 i
                  have hxs : ∀ i, ∃ xi : G.GroundTerm,
                      e xi = FirstOrder.Language.Term.realize
                        (Sum.elim (default : Empty → M) (default : Fin 0 → M)) (ts i) := by
                    intro i
                    obtain ⟨xi, hxi⟩ := hsurj (closeTerm0 (L := L) (ts i))
                    refine ⟨xi, ?_⟩
                    rw [hxi, hSum]
                    exact (realize_closeTerm0 struct (ts i)).symm
                  choose xs hxs_eq using hxs
                  -- Realize const equals funMap (.inl f) (realize ∘ ts).
                  -- Realize ts equals e ∘ xs.
                  have hrts_eq :
                      (fun i => FirstOrder.Language.Term.realize
                        (Sum.elim (default : Empty → M) (default : Fin 0 → M)) (ts i))
                        = e ∘ xs := by
                    funext i; exact (hxs_eq i).symm
                  -- hγ unfolds to realize const = funMap (.inl f) (realize ∘ ts).
                  have hγeq : FirstOrder.Language.Term.realize
                      (Sum.elim (default : Empty → M) (default : Fin 0 → M))
                      (FirstOrder.Language.Term.func (Sum.inl f : L.Anf.Functions _) ts
                        : L.Anf.Term (Empty ⊕ Fin 0))
                      = struct.funMap (Sum.inl f : L.Anf.Functions _) (e ∘ xs) := by
                    change struct.funMap _ _ = _
                    rw [hrts_eq]
                  -- realize const value.
                  have hreal_const :
                      FirstOrder.Language.Term.realize
                        (Sum.elim (default : Empty → M) (default : Fin 0 → M))
                        (const : L.Anf.Term (Empty ⊕ Fin 0))
                      = struct.funMap (Sum.inl f : L.Anf.Functions _) (e ∘ xs) := by
                    have hγ' : FirstOrder.Language.Term.realize
                        (Sum.elim (default : Empty → M) (default : Fin 0 → M)) const
                        = FirstOrder.Language.Term.realize
                            (Sum.elim (default : Empty → M) (default : Fin 0 → M))
                            (FirstOrder.Language.Term.func (Sum.inl f : L.Anf.Functions _) ts) := hγ
                    rw [hγ', hγeq]
                  -- e (.func f' xs) = struct.funMap (.inl f) (e ∘ xs).
                  have hef_xs :
                      e (FirstOrder.Language.Term.func f' xs : G.GroundTerm)
                        = struct.funMap (Sum.inl f : L.Anf.Functions _) (e ∘ xs) := by
                    have hmf := e.map_fun' (QF_DT.embedConstructor f') xs
                    -- hmf : e (S.funMap (embedConstructor f') xs)
                    --       = T.funMap (embedConstructor f') (e ∘ xs)
                    -- Source side reduces to .func f' xs.
                    have hsrc :
                        (QF_DT.Structure G).funMap (QF_DT.embedConstructor f') xs
                          = (FirstOrder.Language.Term.func f' xs : G.GroundTerm) := rfl
                    -- Target reduct funMap reduces to struct.funMap (.inl f).
                    have hredu :
                        (ϕ.anf.reduct M).funMap (QF_DT.embedConstructor f') (e ∘ xs)
                          = struct.funMap (Sum.inl f : L.Anf.Functions _) (e ∘ xs) := by
                      change struct.funMap (ϕ.anf.onFunction (QF_DT.embedConstructor f')) (e ∘ xs) = _
                      change struct.funMap (ϕ.anf.onFunction (Sum.inl f' : (QF_DT.Language G).Functions _)) (e ∘ xs) = _
                      rw [hfanf]
                    calc e (FirstOrder.Language.Term.func f' xs : G.GroundTerm)
                        = e ((QF_DT.Structure G).funMap (QF_DT.embedConstructor f') xs) := by rw [hsrc]
                      _ = (ϕ.anf.reduct M).funMap (QF_DT.embedConstructor f') (e ∘ xs) := hmf
                      _ = struct.funMap (Sum.inl f : L.Anf.Functions _) (e ∘ xs) := hredu
                  -- Get preimage g_const := .func f' xs of realize const.
                  set g_const : G.GroundTerm := FirstOrder.Language.Term.func f' xs with hg_const_def
                  have hg_const : e g_const = FirstOrder.Language.Term.realize
                      (Sum.elim (default : Empty → M) (default : Fin 0 → M))
                      (const : L.Anf.Term (Empty ⊕ Fin 0)) := by
                    rw [hg_const_def, hef_xs, hreal_const]
                  -- Now decompose the rewriteSentence membership.
                  intro γ' hγ'
                  simp only [R5A_ConstructorElim.rewriteSentence, hpre,
                    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                    Set.mem_setOf_eq] at hγ'
                  rcases hγ' with (h_tst | h_eq) | ⟨i, hsel⟩
                  · -- Tester atom case: γ' = .rel ((ϕ.anf).onRelation (Tester.embed ⟨_, f'⟩)) (fun _ => const)
                    subst h_tst
                    -- Realize the .rel sentence: struct.RelMap on (fun _ => realize const).
                    -- Use e.map_rel' with arg (fun _ => g_const).
                    show struct.RelMap (ϕ.anf.onRelation (QF_DT.Tester.embed ⟨_, f'⟩))
                      (fun i : Fin 1 => FirstOrder.Language.Term.realize
                        (Sum.elim (default : Empty → M) (default : Fin 0 → M)) const)
                    -- Source-side tester holds because g_const = .func f' xs.
                    have hsrc_tst :
                        (QF_DT.Structure G).RelMap (QF_DT.Tester.embed ⟨_, f'⟩)
                          (fun _ : Fin 1 => g_const) := by
                      rw [hg_const_def]
                      change QF_DT.testerMap (G := G) ⟨_, f'⟩
                        (FirstOrder.Language.Term.func f' xs)
                      dsimp [QF_DT.testerMap]
                    have hmr := e.map_rel' (QF_DT.Tester.embed ⟨_, f'⟩)
                      (fun _ : Fin 1 => g_const)
                    have htgt :
                        struct.RelMap (ϕ.anf.onRelation (QF_DT.Tester.embed ⟨_, f'⟩))
                          (e ∘ fun _ : Fin 1 => g_const) := hmr.2 hsrc_tst
                    have hargs :
                        (e ∘ fun _ : Fin 1 => g_const)
                          = (fun _ : Fin 1 => FirstOrder.Language.Term.realize
                              (Sum.elim (default : Empty → M) (default : Fin 0 → M)) const) := by
                      funext i; exact hg_const
                    rw [hargs] at htgt
                    exact htgt
                  · -- Rewritten constructor equation case.
                    subst h_eq
                    -- Goal: struct ⊨ .equal const (.func ((ϕ.anf).onFunction (.inl f')) ts)
                    -- which equals hreal_const after rewriting (ϕ.anf).onFunction (.inl f') = .inl f.
                    show FirstOrder.Language.Term.realize
                        (Sum.elim (default : Empty → M) (default : Fin 0 → M)) const
                      = FirstOrder.Language.Term.realize
                        (Sum.elim (default : Empty → M) (default : Fin 0 → M))
                        (FirstOrder.Language.Term.func ((ϕ.anf).onFunction (.inl f')) ts)
                    rw [hreal_const, hfanf]
                    change _ = struct.funMap (Sum.inl f : L.Anf.Functions _) _
                    rw [← hrts_eq]
                  · -- Selector equation case: γ' = .equal (ts i) (.func ((ϕ.anf).onFunction (Selector.embed ⟨_, f', i⟩)) (fun _ => const))
                    subst hsel
                    show FirstOrder.Language.Term.realize
                        (Sum.elim (default : Empty → M) (default : Fin 0 → M)) (ts i)
                      = FirstOrder.Language.Term.realize
                        (Sum.elim (default : Empty → M) (default : Fin 0 → M))
                        (FirstOrder.Language.Term.func
                          ((ϕ.anf).onFunction (QF_DT.Selector.embed ⟨_, f', i⟩))
                          (fun _ => const))
                    -- LHS = e (xs i) by hxs_eq.
                    -- RHS = struct.funMap ((ϕ.anf).onFunction (Selector.embed ⟨_,f',i⟩))
                    --         (fun _ => realize const).
                    -- By e.map_fun', this equals e (selectorMap ⟨_,f',i⟩ g_const) = e (xs i).
                    rw [← hxs_eq i]
                    -- RHS unfolds via change.
                    show e (xs i) = struct.funMap
                        ((ϕ.anf).onFunction (QF_DT.Selector.embed ⟨_, f', i⟩))
                        (fun j : Fin 1 => FirstOrder.Language.Term.realize
                          (Sum.elim (default : Empty → M) (default : Fin 0 → M)) const)
                    -- Replace realize const by e g_const.
                    have hargs :
                        (fun _ : Fin 1 => FirstOrder.Language.Term.realize
                          (Sum.elim (default : Empty → M) (default : Fin 0 → M)) const)
                          = (e ∘ fun _ : Fin 1 => g_const) := by
                      funext j; exact hg_const.symm
                    rw [hargs]
                    -- Now use e.map_fun' for selector.
                    have hmf := e.map_fun' (QF_DT.Selector.embed ⟨_, f', i⟩)
                      (fun _ : Fin 1 => g_const)
                    -- hmf : e (S.funMap (Selector.embed ⟨_,f',i⟩) (fun _ => g_const))
                    --       = T.funMap (Selector.embed ⟨_,f',i⟩) (e ∘ fun _ => g_const)
                    have hsrc :
                        (QF_DT.Structure G).funMap (QF_DT.Selector.embed ⟨_, f', i⟩)
                          (fun _ : Fin 1 => g_const)
                          = QF_DT.selectorMap (G := G) ⟨_, f', i⟩ g_const := rfl
                    have hsel_val :
                        QF_DT.selectorMap (G := G) ⟨_, f', i⟩ g_const = xs i := by
                      rw [hg_const_def]
                      show (if h : (_ : ℕ) = _ then _ else _) = xs i
                      simp
                    have hredu :
                        (ϕ.anf.reduct M).funMap (QF_DT.Selector.embed ⟨_, f', i⟩)
                          (e ∘ fun _ : Fin 1 => g_const)
                          = struct.funMap ((ϕ.anf).onFunction (QF_DT.Selector.embed ⟨_, f', i⟩))
                            (e ∘ fun _ : Fin 1 => g_const) := rfl
                    calc e (xs i)
                        = e (QF_DT.selectorMap (G := G) ⟨_, f', i⟩ g_const) := by rw [hsel_val]
                      _ = e ((QF_DT.Structure G).funMap (QF_DT.Selector.embed ⟨_, f', i⟩)
                              (fun _ : Fin 1 => g_const)) := by rw [hsrc]
                      _ = (ϕ.anf.reduct M).funMap (QF_DT.Selector.embed ⟨_, f', i⟩)
                            (e ∘ fun _ : Fin 1 => g_const) := hmf
                      _ = struct.funMap ((ϕ.anf).onFunction (QF_DT.Selector.embed ⟨_, f', i⟩))
                            (e ∘ fun _ : Fin 1 => g_const) := hredu
              | none =>
                  intro γ' hγ'
                  simp [R5A_ConstructorElim.rewriteSentence, hpre] at hγ'
                  subst hγ'; exact hγ
          | inr f =>
              intro γ' hγ'
              simp [R5A_ConstructorElim.rewriteSentence] at hγ'
              subst hγ'; exact hγ
  | rel R ts =>
      intro γ' hγ'
      simp [R5A_ConstructorElim.rewriteSentence] at hγ'
      subst hγ'; exact hγ
  | imp p q =>
      intro γ' hγ'
      simp [R5A_ConstructorElim.rewriteSentence] at hγ'
      subst hγ'; exact hγ
  | all p =>
      intro γ' hγ'
      simp [R5A_ConstructorElim.rewriteSentence] at hγ'
      subst hγ'; exact hγ

/-- The exclusivity theory is satisfied: for each mentioned constant `c`, the
    interpretation of `c` corresponds via the embedding `e` to a unique
    ground term `g`, whose head constructor `f` determines exactly one tester
    `⟨_, f⟩` that fires; injectivity of `e` rules out any other tester
    holding. -/
private theorem easy_exclusivityTheory_sat
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (Γ : L.Anf.Theory)
    (struct : L.Anf.Structure M)
    (hgt : struct.groundTermsInEmbeddingImage ϕ.anf) :
    struct ⊨ R6_1_6_2_TesterElim.exclusivityTheory ϕ Γ := by
  classical
  rcases hgt with ⟨e, hsurj⟩
  letI : (QF_DT.Language G).Structure G.GroundTerm := QF_DT.Structure G
  letI : (QF_DT.Language G).Structure M :=
    @FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct
  refine (FirstOrder.Language.Theory.model_iff _).2 ?_
  intro γ hγ
  rcases (Set.mem_image _ _ _).mp hγ with ⟨c, _hc, rfl⟩
  -- Witness preimage of c via the embedding e.
  obtain ⟨g_c, hg_c0⟩ :=
    hsurj ((FirstOrder.Language.Term.func c default) : L.Anf.GroundTerm)
  have hg_c : e g_c = struct.funMap c default := by
    rw [hg_c0]
    change struct.funMap c
        (fun i : Fin 0 => FirstOrder.Language.Term.realize (M := M)
          (default : Empty → M)
          ((default : Fin 0 → L.Anf.Term Empty) i))
      = struct.funMap c default
    congr 1
    funext i; exact Fin.elim0 i
  -- Decompose g_c = .func head args.
  -- Use exactlyOneTesterTrue_realize to reduce to producing a witness tester.
  refine (R6_1_6_2_TesterElim.exactlyOneTesterTrue_realize struct ϕ c).mpr ?_
  -- The witness is determined by the head of g_c.
  match hg_c_form : g_c with
  | .var v => exact v.elim
  | @FirstOrder.Language.Term.func _ _ n head args =>
    refine ⟨⟨n, head⟩, ?_⟩
    refine (R6_1_6_2_TesterElim.exactlyThisTester_realize struct ϕ c ⟨n, head⟩).mpr ?_
    refine ⟨?_, ?_⟩
    · -- Tester atom for tst = ⟨n, head⟩ holds.
      refine (R6_1_6_2_TesterElim.testerAtom_realize struct ϕ c ⟨n, head⟩).mpr ?_
      -- testerMap ⟨n, head⟩ g_c holds because g_c is headed by head.
      have htest_src :
          (QF_DT.Structure G).RelMap (QF_DT.Tester.embed ⟨n, head⟩)
            (fun _ : Fin 1 => g_c) := by
        rw [hg_c_form]
        change QF_DT.testerMap (G := G) ⟨n, head⟩
          (FirstOrder.Language.Term.func head args)
        dsimp [QF_DT.testerMap]
      have hmr := e.map_rel' (QF_DT.Tester.embed ⟨n, head⟩) (fun _ : Fin 1 => g_c)
      have htgt :
          struct.RelMap (ϕ.anf.onRelation (QF_DT.Tester.embed ⟨n, head⟩))
            (e ∘ fun _ : Fin 1 => g_c) := hmr.2 htest_src
      have hargs : (e ∘ fun _ : Fin 1 => g_c)
          = (fun _ : Fin 1 => struct.funMap c default) := by
        funext i; rw [hg_c_form]; exact hg_c
      rw [hargs] at htgt
      exact htgt
    · -- Uniqueness: any other tester is false.
      intro tst' hne hatom
      -- hatom gives us testerMap tst' g_c via reverse transport.
      have hrel := (R6_1_6_2_TesterElim.testerAtom_realize struct ϕ c tst').mp hatom
      have hargs : (fun _ : Fin 1 => struct.funMap c default)
          = (e ∘ fun _ : Fin 1 => g_c) := by
        funext i; rw [hg_c_form]; exact hg_c.symm
      have hrel' :
          struct.RelMap (ϕ.anf.onRelation (QF_DT.Tester.embed tst'))
            (e ∘ fun _ : Fin 1 => g_c) := by rw [← hargs]; exact hrel
      have hmr := e.map_rel' (QF_DT.Tester.embed tst') (fun _ : Fin 1 => g_c)
      have hsrc :
          (QF_DT.Structure G).RelMap (QF_DT.Tester.embed tst')
            (fun _ : Fin 1 => g_c) := hmr.1 hrel'
      have htest : QF_DT.testerMap (G := G) tst' g_c := by
        simpa [QF_DT.relMap_Tester.embed] using hsrc
      -- testerMap tst' g_c forces tst' = ⟨n, head⟩, contradiction.
      apply hne
      rw [hg_c_form] at htest
      change (⟨n, head⟩ : Σ k, G.Functions k) = ⟨tst'.1, tst'.2⟩ at htest
      rcases tst' with ⟨m, hd⟩
      cases htest
      rfl

/-- The constants theory is satisfied: for each mentioned constant `c` and
    each constant symbol `f` of `G`, the tester `⟨0, f⟩` fires on the
    interpretation of `c` iff `c` and `f` interpret to the same element.
    Both directions follow from the embedding's commuting square (the
    forward direction also uses injectivity of `e`). -/
private theorem easy_constantsTheory_sat
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (Γ : L.Anf.Theory)
    (struct : L.Anf.Structure M)
    (hgt : struct.groundTermsInEmbeddingImage ϕ.anf) :
    struct ⊨ R6_1_6_2_TesterElim.constantsTheory ϕ Γ := by
  classical
  rcases hgt with ⟨e, hsurj⟩
  letI : (QF_DT.Language G).Structure G.GroundTerm := QF_DT.Structure G
  letI : (QF_DT.Language G).Structure M :=
    @FirstOrder.Language.LHom.reduct _ L.Anf ϕ.anf M struct
  let _ := Fintype.ofFinite (G.Functions 0)
  refine (FirstOrder.Language.Theory.model_iff _).2 ?_
  intro γ hγ
  rcases (Set.mem_image _ _ _).mp hγ with ⟨c, _hc, rfl⟩
  -- Witness preimage of c via the embedding e.
  obtain ⟨g_c, hg_c0⟩ :=
    hsurj ((FirstOrder.Language.Term.func c default) : L.Anf.GroundTerm)
  have hg_c : e g_c = struct.funMap c default := by
    rw [hg_c0]
    change struct.funMap c
        (fun i : Fin 0 => FirstOrder.Language.Term.realize (M := M)
          (default : Empty → M)
          ((default : Fin 0 → L.Anf.Term Empty) i))
      = struct.funMap c default
    congr 1
    funext i; exact Fin.elim0 i
  -- Reduce the iInf to a per-`f` obligation.
  show struct ⊨ R6_1_6_2_TesterElim.testerSemanticsForConstant ϕ c
  simp only [R6_1_6_2_TesterElim.testerSemanticsForConstant,
    FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.iInf,
    FirstOrder.Language.BoundedFormula.realize_foldr_inf]
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨f, _, rfl⟩
  -- Goal: realize ((tester ⟹ eqConst) ⊓ (eqConst ⟹ tester))
  -- Rewrite both directions in terms of struct.RelMap / struct.funMap.
  simp only [FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_imp]
  refine ⟨?_, ?_⟩
  · -- tester ⟹ eqConst
    intro htester
    -- htester : struct ⊨ testerAtom ϕ c ⟨0, f⟩
    have hrel := (R6_1_6_2_TesterElim.testerAtom_realize struct ϕ c ⟨0, f⟩).mp htester
    -- Transport along e to the source structure.
    have hargs :
        ((fun _ : Fin 1 => struct.funMap c default))
          = (e ∘ fun _ : Fin 1 => g_c) := by
      funext i; simp [hg_c]
    have hrel_src :
        (QF_DT.Structure G).RelMap (QF_DT.Tester.embed ⟨0, f⟩)
          (fun _ : Fin 1 => g_c) := by
      have hmr := e.map_rel' (QF_DT.Tester.embed ⟨0, f⟩) (fun _ : Fin 1 => g_c)
      apply hmr.1
      change struct.RelMap (ϕ.anf.onRelation (QF_DT.Tester.embed ⟨0, f⟩))
        (e ∘ fun _ : Fin 1 => g_c)
      rw [← hargs]; exact hrel
    have htest : QF_DT.testerMap (G := G) ⟨0, f⟩ g_c := by
      simpa [QF_DT.relMap_Tester.embed] using hrel_src
    -- testerMap forces g_c = .func f default.
    have hg_c_eq : g_c = (FirstOrder.Language.Term.func f default : G.GroundTerm) := by
      cases g_c with
      | var v => cases v
      | @func n f' ts =>
          dsimp [QF_DT.testerMap] at htest
          obtain ⟨rfl, hf⟩ : n = 0 ∧ HEq f' f := by
            refine ⟨?_, ?_⟩
            · exact congrArg Sigma.fst htest
            · exact (Sigma.mk.inj_iff.mp htest).2
          have hf' : f' = f := eq_of_heq hf
          subst hf'
          congr 1
          funext i; exact Fin.elim0 i
    -- Now translate e g_c into struct.funMap (ϕ.anf.onFunction (.inl f)) default.
    have hef : e (FirstOrder.Language.Term.func f default : G.GroundTerm)
        = struct.funMap (ϕ.anf.onFunction (.inl f)) default := by
      have hmf := e.map_fun' (QF_DT.embedConstructor f)
        (default : Fin 0 → G.GroundTerm)
      have h1 : (QF_DT.Structure G).funMap (QF_DT.embedConstructor f)
          (default : Fin 0 → G.GroundTerm)
          = (FirstOrder.Language.Term.func f default : G.GroundTerm) := rfl
      have h2 : (e ∘ (default : Fin 0 → G.GroundTerm)) = (default : Fin 0 → M) := by
        funext i; exact Fin.elim0 i
      have hmf' : e (FirstOrder.Language.Term.func f default : G.GroundTerm)
          = (ϕ.anf.reduct M).funMap (QF_DT.embedConstructor f) (default : Fin 0 → M) := by
        rw [← h1, ← h2]; exact hmf
      exact hmf'
    -- Conclude eqConst.
    show FirstOrder.Language.Term.realize (Sum.elim (default : Empty → M) (default : Fin 0 → M))
          (FirstOrder.Language.Term.func c default : L.Anf.Term (Empty ⊕ Fin 0))
        = FirstOrder.Language.Term.realize (Sum.elim (default : Empty → M) (default : Fin 0 → M))
          (FirstOrder.Language.Term.func (ϕ.anf.onFunction (.inl f)) default
            : L.Anf.Term (Empty ⊕ Fin 0))
    have hSum : (Sum.elim (default : Empty → M) (default : Fin 0 → M))
        = (default : Empty ⊕ Fin 0 → M) := by
      funext x; cases x with
      | inl h => cases h
      | inr i => exact Fin.elim0 i
    rw [hSum, realize_func_const0 (M := M) struct c,
        realize_func_const0 (M := M) struct (ϕ.anf.onFunction (.inl f)),
        ← hef, ← hg_c_eq, hg_c]
  · -- eqConst ⟹ tester
    intro heq
    -- heq is the equality of realizations.
    have heq' : struct.funMap c default
          = struct.funMap (ϕ.anf.onFunction (.inl f)) default := by
      have hSum : (Sum.elim (default : Empty → M) (default : Fin 0 → M))
          = (default : Empty ⊕ Fin 0 → M) := by
        funext x; cases x with
        | inl h => cases h
        | inr i => exact Fin.elim0 i
      have heq2 : FirstOrder.Language.Term.realize (M := M)
            (Sum.elim (default : Empty → M) (default : Fin 0 → M))
            ((FirstOrder.Language.Term.func c default) : L.Anf.Term (Empty ⊕ Fin 0))
          = FirstOrder.Language.Term.realize (M := M)
            (Sum.elim (default : Empty → M) (default : Fin 0 → M))
            ((FirstOrder.Language.Term.func (ϕ.anf.onFunction (.inl f)) default)
              : L.Anf.Term (Empty ⊕ Fin 0)) := heq
      rw [hSum] at heq2
      rw [← realize_func_const0 (M := M) struct c,
          ← realize_func_const0 (M := M) struct (ϕ.anf.onFunction (.inl f))]
      exact heq2
    -- Conclude testerAtom.
    refine (R6_1_6_2_TesterElim.testerAtom_realize struct ϕ c ⟨0, f⟩).mpr ?_
    -- Use e applied to (.func f default).
    have hef : e (FirstOrder.Language.Term.func f default : G.GroundTerm)
        = struct.funMap (ϕ.anf.onFunction (.inl f)) default := by
      have hmf := e.map_fun' (QF_DT.embedConstructor f)
        (default : Fin 0 → G.GroundTerm)
      have h1 : (QF_DT.Structure G).funMap (QF_DT.embedConstructor f)
          (default : Fin 0 → G.GroundTerm)
          = (FirstOrder.Language.Term.func f default : G.GroundTerm) := rfl
      have h2 : (e ∘ (default : Fin 0 → G.GroundTerm)) = (default : Fin 0 → M) := by
        funext i; exact Fin.elim0 i
      rw [← h1, ← h2]; exact hmf
    have hsrc_rel :
        (QF_DT.Structure G).RelMap (QF_DT.Tester.embed ⟨0, f⟩)
          (fun _ : Fin 1 => (FirstOrder.Language.Term.func f default : G.GroundTerm)) := by
      change QF_DT.testerMap (G := G) ⟨0, f⟩
        (FirstOrder.Language.Term.func f default)
      dsimp [QF_DT.testerMap]
    have hmr := e.map_rel' (QF_DT.Tester.embed ⟨0, f⟩)
      (fun _ : Fin 1 => (FirstOrder.Language.Term.func f default : G.GroundTerm))
    have htgt_rel :
        struct.RelMap (ϕ.anf.onRelation (QF_DT.Tester.embed ⟨0, f⟩))
          (e ∘ (fun _ : Fin 1 =>
            (FirstOrder.Language.Term.func f default : G.GroundTerm))) :=
      hmr.2 hsrc_rel
    have hargs :
        (e ∘ (fun _ : Fin 1 =>
            (FirstOrder.Language.Term.func f default : G.GroundTerm)))
          = (fun _ : Fin 1 => struct.funMap c default) := by
      funext i; simp [hef, heq']
    rw [hargs] at htgt_rel
    exact htgt_rel

private theorem easy_satisfies_rewrite_of_groundTermsInEmbeddingImage
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (Γ : L.Anf.Theory)
    (struct : L.Anf.Structure M)
    (hgt : struct.groundTermsInEmbeddingImage ϕ.anf)
    (hΓ : struct ⊨ Γ) :
    struct ⊨ rewrite ϕ Γ := by
  classical
  -- First, satisfy the R6 rewrite, then lift through R5A on a per-sentence basis.
  have hR6Γ : struct ⊨ Γ := hΓ
  have hR6excl : struct ⊨ R6_1_6_2_TesterElim.exclusivityTheory ϕ Γ :=
    easy_exclusivityTheory_sat (M := M) ϕ Γ struct hgt
  have hR6const : struct ⊨ R6_1_6_2_TesterElim.constantsTheory ϕ Γ :=
    easy_constantsTheory_sat (M := M) ϕ Γ struct hgt
  -- Each sentence of `R6_1_6_2_TesterElim.rewrite ϕ Γ` is satisfied.
  have hR6 : ∀ γ ∈ R6_1_6_2_TesterElim.rewrite ϕ Γ, struct ⊨ γ := by
    intro γ hγ
    have hmem :
        γ ∈ Γ ∨
        γ ∈ R6_1_6_2_TesterElim.exclusivityTheory ϕ Γ ∨
        γ ∈ R6_1_6_2_TesterElim.constantsTheory ϕ Γ := by
      have hγ' :
          (γ ∈ Γ ∨ γ ∈ R6_1_6_2_TesterElim.exclusivityTheory ϕ Γ) ∨
          γ ∈ R6_1_6_2_TesterElim.constantsTheory ϕ Γ := by
        simpa [R6_1_6_2_TesterElim.rewrite, Set.mem_union] using hγ
      rcases hγ' with h12 | h3
      · rcases h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rcases hmem with h1 | h2 | h3
    · exact (FirstOrder.Language.Theory.model_iff (T := Γ)).1 hΓ γ h1
    · exact (FirstOrder.Language.Theory.model_iff
        (T := R6_1_6_2_TesterElim.exclusivityTheory ϕ Γ)).1 hR6excl γ h2
    · exact (FirstOrder.Language.Theory.model_iff
        (T := R6_1_6_2_TesterElim.constantsTheory ϕ Γ)).1 hR6const γ h3
  -- Now lift through the R5A rewrite.
  refine (FirstOrder.Language.Theory.model_iff (T := rewrite ϕ Γ)).2 ?_
  intro γ' hγ'
  -- `γ' ∈ R5A.rewrite ϕ (R6.rewrite ϕ Γ)` unfolds to: ∃ γ ∈ R6.rewrite ϕ Γ, γ' ∈ R5A.rewriteSentence ϕ γ.
  have : ∃ γ ∈ R6_1_6_2_TesterElim.rewrite ϕ Γ,
      γ' ∈ R5A_ConstructorElim.rewriteSentence ϕ γ := by
    simpa [rewrite, R5A_ConstructorElim.rewrite, Set.mem_iUnion]
      using hγ'
  rcases this with ⟨γ, hγ, hγ'mem⟩
  exact easy_R5A_rewriteSentence_sat (M := M) ϕ struct hgt γ (hR6 γ hγ) γ' hγ'mem

theorem equisatisfiability_easy
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (Γ : L.Anf.Theory) (ϕ : (QF_DT.Language G) →ᴸ L)
    (h : ∃ M : Type 0, ∃ _ : Nonempty M,
           ∃ struct : L.Anf.Structure M,
             struct.groundTermsInEmbeddingImage ϕ.anf ∧ struct ⊨ Γ) :
    ∃ M : Type 0, ∃ _ : Nonempty M,
      ∃ struct : L.Anf.Structure M,
        struct.groundTermsInEmbeddingImage ϕ.anf ∧
        Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite ϕ Γ := by
  classical
  rcases h with ⟨M, hne, struct, hgt, hΓ⟩
  refine ⟨M, hne, struct, hgt, ?_, ?_⟩
  · -- `infinitelyAcyclic`: every selector step on an `inGroundTermImage`
    -- element matches `e ∘ selectorMap _` on the QF_DT preimage; canonical
    -- selectors strictly decrease term depth on a matching tester, so
    -- nonempty valid chains cannot return to the start.
    -- See `easy_infinitelyAcyclic_of_groundTermsInEmbeddingImage` below.
    exact easy_infinitelyAcyclic_of_groundTermsInEmbeddingImage ϕ struct hgt
  · -- `struct ⊨ rewrite ϕ Γ` =
    --   `struct ⊨ R5A_ConstructorElim.rewrite ϕ (Γ ∪ excl ∪ const)`.
    -- See `easy_satisfies_rewrite_of_groundTermsInEmbeddingImage` below.
    exact easy_satisfies_rewrite_of_groundTermsInEmbeddingImage ϕ Γ struct hgt hΓ

/-- Hard direction (`→`) of equisatisfiability: a witness model of
    `rewrite ϕ Γ` that is infinitely acyclic gives a model of `Γ` whose
    carrier admits the QF_DT embedding.

    The proof goes through `ModelConstruction.solve` applied to
    `ModelConstruction.initialState`, then projects out the constructed
    structure on `G.GroundTerm`. -/
theorem equisatisfiability_hard
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)] [Nonempty (QF_DT.Tester G)]
    (Γ : L.Anf.Theory) [Finite Γ] (_hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hex : ∃ l : List (L.Anf.Functions 0),
      ∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ l)
    (hmentions : ∀ γ ∈ Γ,
      (R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ).Nonempty)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    (h : ∃ M : Type 0, ∃ _ : Nonempty M,
           ∃ struct : L.Anf.Structure M,
             struct.groundTermsInEmbeddingImage ϕ.anf ∧
             Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite ϕ Γ) :
    ∃ M : Type 0, ∃ _ : Nonempty M,
      ∃ struct : L.Anf.Structure M,
        struct.groundTermsInEmbeddingImage ϕ.anf ∧ struct ⊨ Γ := by
  classical
  rcases h with ⟨Mw, _hMw, struct, hgt_w, hac, hsat⟩
  -- Build the initial state from the witness, run `solve`, then extract
  -- the resulting `L.Anf.Structure G.GroundTerm`.
  let s₀ : @ModelConstruction.State G L :=
    ModelConstruction.initialState (G := G) (L := L) Γ struct
  have hI : ModelConstruction.Invariant ϕ struct s₀ :=
    ModelConstruction.initialState_invariant (G := G) (L := L) Γ struct ϕ hex hmentions
  obtain ⟨struct', hcd, _hC, hquery⟩ :=
    ModelConstruction.solve ϕ struct Γ _hshape hsat hac hgt_w hInj s₀ hI
  -- `s₀.query = Γ`, so `struct' ⊨ Γ`.
  have hsatΓ : struct' ⊨ Γ := by
    have : s₀.query = Γ :=
      ModelConstruction.initialState_query (G := G) (L := L) Γ struct
    exact this ▸ hquery
  exact ⟨G.GroundTerm, ⟨Classical.arbitrary _⟩, struct', hcd, hsatΓ⟩

theorem equisatisfiability
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)] [Nonempty (QF_DT.Tester G)]
    (Γ : L.Anf.Theory) [Finite Γ] (hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hex : ∃ l : List (L.Anf.Functions 0),
      ∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ l)
    (hmentions : ∀ γ ∈ Γ,
      (R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ).Nonempty)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (hInj : FirstOrder.Language.LHom.Injective ϕ) :
    (∃ M : Type 0, ∃ _ : Nonempty M,
      ∃ struct : L.Anf.Structure M,
        struct.groundTermsInEmbeddingImage ϕ.anf ∧
        Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite ϕ Γ) ↔
    (∃ M : Type 0, ∃ _ : Nonempty M,
      ∃ struct : L.Anf.Structure M,
        struct.groundTermsInEmbeddingImage ϕ.anf ∧ struct ⊨ Γ) := by
  refine ⟨?_, ?_⟩
  · exact equisatisfiability_hard Γ hshape hex hmentions ϕ hInj
  · exact equisatisfiability_easy Γ ϕ

end Equisat

end R5to6_EmbeddingElim
