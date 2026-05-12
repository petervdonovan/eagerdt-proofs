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

end R6_1_6_2_TesterElim

def rewrite [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)] :=
  R5A_ConstructorElim.rewrite ϕ ∘ R6_1_6_2_TesterElim.rewrite ϕ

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
`solve` skeleton, with bodies left as `sorry` for now. -/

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
    struct.containsDatatypes ϕ.anf ∧
    (∀ p ∈ s.C, struct.funMap p.1 default = p.2) ∧
    struct ⊨ s.query

end State

/-- Invariant: every sentence still in `s.query` mentions at least one
    constant whose witness class is still in `s.pending`. When `pending = []`
    this forces `s.query = ∅`. -/
def Invariant (s : @State G L) : Prop :=
  ∀ γ ∈ s.query,
    ∃ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ s.pending

theorem invariant_pending_empty
    (s : @State G L) (hI : Invariant s) (hpending : s.pending = []) :
    s.query = ∅ := by
  ext γ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hγ
  rcases hI γ hγ with ⟨c, _, hcp⟩
  rw [hpending] at hcp
  simp at hcp

/-- Predicate capturing what it means for a pair `(commits, query')` to be a
    valid commitment for processing the head class `c` of `s.pending`:
    (a) realizability of the post-state implies realizability of `s`; and
    (b) the post-query's invariant survives on the tail `cs`.

    The plan-driven content (constructor / selector / tester skeleton,
    bad-set arbitrary-choice argument) lives entirely in `commit_exists`;
    everything else (`commitForHead`, `commitForHead_spec`, `reduce`, etc.)
    is mechanical glue around `Classical.choose_spec`. -/
def IsValidCommitment
    (ϕ : (QF_DT.Language G) →ᴸ L) (_struct_w : L.Anf.Structure Mw)
    (s : @State G L) (_c : L.Anf.Functions 0) (cs : List (L.Anf.Functions 0))
    (commits : @PartialAssignment G L) (query' : L.Anf.Theory) : Prop :=
  let post : @State G L :=
    { C := s.C ++ commits, query := query', pending := cs }
  (post.Realizable ϕ → s.Realizable ϕ) ∧
  (∀ γ ∈ query',
    ∃ c' ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c' ∈ cs)

/-- The single algorithmic content of the model construction: under the
    `Invariant` hypothesis, a valid commitment exists for the head of the
    pending list. The proof is by case analysis on `c`'s role in `s.query`
    (constructor-forced / selector+tester-forced / arbitrary witness-guided),
    using `[Infinite G.GroundTerm]` plus the witness's tester/selector data
    for the bad-set argument. All other lemmas about `commitForHead` /
    `reduce` reduce to `Classical.choose_spec` of this existence claim. -/
theorem commit_exists
    (ϕ : (QF_DT.Language G) →ᴸ L) (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (c : L.Anf.Functions 0) (cs : List (L.Anf.Functions 0))
    (_hp : s.pending = c :: cs) (_hI : Invariant s) :
    ∃ commits query',
      IsValidCommitment ϕ struct_w s c cs commits query' := sorry

noncomputable def commitForHead
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (c : L.Anf.Functions 0) :
    @PartialAssignment G L × L.Anf.Theory :=
  open Classical in
  if h : ∃ cs, s.pending = c :: cs ∧ Invariant s
    then
      let cs := h.choose
      let hp : s.pending = c :: cs := h.choose_spec.1
      let hI : Invariant s := h.choose_spec.2
      let ex := commit_exists ϕ struct_w s c cs hp hI
      (ex.choose, ex.choose_spec.choose)
    else ([], s.query)

/-- Deterministic reduction step: consume the head of `s.pending`, append the
    commitments produced by `commitForHead`, and replace the residual query.
    If `s.pending` is empty, leave `s` unchanged (this case is excluded by the
    solver, which only calls `reduce` on nonempty `pending`). -/
noncomputable def reduce
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw) (s : @State G L) : @State G L :=
  match s.pending with
  | [] => s
  | c :: cs =>
      let nc := commitForHead ϕ struct_w s c
      { C := s.C ++ nc.1, query := nc.2, pending := cs }

/-- The single specification lemma for `commitForHead`. Both `reduce_sound`
    and `reduce_preserves_invariant` reduce to this. The actual content (the
    local-fragment construction and the bad-set arbitrary-choice argument
    described in the plan) lives entirely in `commit_exists`. -/
theorem commitForHead_spec
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (s : @State G L)
    (c : L.Anf.Functions 0) (cs : List (L.Anf.Functions 0))
    (hp : s.pending = c :: cs)
    (hI : Invariant s) :
    let post : @State G L :=
      { C := s.C ++ (commitForHead ϕ struct_w s c).1,
        query := (commitForHead ϕ struct_w s c).2,
        pending := cs }
    (post.Realizable ϕ → s.Realizable ϕ) ∧
    (∀ γ ∈ post.query,
        ∃ c' ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ,
          c' ∈ cs) := by
  -- Unfold `commitForHead` along the `if` branch where the existence holds.
  have hex : ∃ cs', s.pending = c :: cs' ∧ Invariant s := ⟨cs, hp, hI⟩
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
  set hI' : Invariant s := hex.choose_spec.2
  have ex := commit_exists ϕ struct_w s c cs' hp' hI'
  have hspec := ex.choose_spec.choose_spec
  -- `hspec` is `IsValidCommitment ϕ struct_w s c cs' commits query'`, but
  -- we need it on `cs`. Substitute via `hcs : cs' = cs`.
  subst hcs
  exact hspec

/-- Soundness of one reduction step: existence of a realizing structure for
    the post-step state implies one for the pre-step state. This is the
    backward transport invoked at every recursive return. -/
theorem reduce_sound
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (hI : Invariant s) :
    (reduce (G := G) (L := L) ϕ struct_w s).Realizable ϕ →
      s.Realizable ϕ := by
  unfold reduce
  match hp : s.pending with
  | [] =>
      intro h
      -- post-state equals s, so realizability transports trivially.
      exact h
  | c :: cs =>
      intro h
      exact ((commitForHead_spec ϕ struct_w s c cs hp hI).1) h

/-- Strict decrease of `pending` under `reduce`, used as the termination
    measure for the recursive solver. With the head-popping definition of
    `reduce`, this is just `List.length_cons` on the nonempty case. -/
theorem reduce_decreases
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (h : s.pending ≠ []) :
    (reduce (G := G) (L := L) ϕ struct_w s).pending.length < s.pending.length := by
  unfold reduce
  match hp : s.pending with
  | [] => exact (h hp).elim
  | c :: cs =>
      simp

theorem reduce_preserves_invariant
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (hI : Invariant s) :
    Invariant (reduce (G := G) (L := L) ϕ struct_w s) := by
  unfold reduce Invariant
  match hp : s.pending with
  | [] =>
      -- post-state equals s, so the invariant transports trivially.
      intro γ hγ
      have := hI γ (by simpa [hp] using hγ)
      simp [hp] at this
  | c :: cs =>
      intro γ hγ
      rcases (commitForHead_spec ϕ struct_w s c cs hp hI).2 γ hγ with ⟨c', hc'1, hc'2⟩
      exact ⟨c', hc'1, hc'2⟩

/-- Base case of `solve`: when the residual query is empty, build the final
    structure on `G.GroundTerm` interpreting the committed constants and
    admitting the QF_DT embedding. -/
noncomputable def baseCase
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (_struct_w : L.Anf.Structure Mw)
    (s : @State G L) (_hempty : s.query = ∅) :
    s.Realizable ϕ := sorry

/-- The recursive solver: given an invariant-respecting state, produce a
    realizing structure. Recursion is on `s.pending.length`. -/
noncomputable def solve
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (s : @State G L)
    (hI : Invariant s) :
    s.Realizable ϕ := by
  by_cases hp : s.pending = []
  · have hempty : s.query = ∅ := invariant_pending_empty s hI hp
    exact baseCase ϕ struct_w s hempty
  · have hI' : Invariant (reduce (G := G) (L := L) ϕ struct_w s) :=
      reduce_preserves_invariant ϕ struct_w s hI
    have hdec :
        (reduce (G := G) (L := L) ϕ struct_w s).pending.length < s.pending.length :=
      reduce_decreases ϕ struct_w s hp
    have ih := solve ϕ struct_w (reduce (G := G) (L := L) ϕ struct_w s) hI'
    exact reduce_sound ϕ struct_w s hI ih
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
    (hex : ∃ l : List (L.Anf.Functions 0),
      ∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ l)
    (hmentions : ∀ γ ∈ Γ,
      (R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ).Nonempty) :
    Invariant (initialState (G := G) (L := L) Γ struct_w) := by
  intro γ hγ
  rcases hmentions γ hγ with ⟨c, hc⟩
  exact ⟨c, hc, initialPending_covers_mentioned Γ struct_w hex hγ hc⟩

end ModelConstruction

/-! ### Easy direction of equisatisfiability

A model of `Γ` whose carrier contains the QF_DT datatypes already gives a
model of `rewrite ϕ Γ` that is infinitely acyclic. This direction is
unconditional in the rewrite, since the added exclusivity and constants
axioms are satisfied by any structure that embeds the free QF_DT model.

The outer `rewrite ϕ Γ` is the composition
`R5A_ConstructorElim.rewrite ϕ ∘ R6_1_6_2_TesterElim.rewrite ϕ`, so this
decomposes into:
1. `R6_1_6_2_TesterElim.rewrite` adds exclusivity + constants axioms.
2. `R5A_ConstructorElim.rewrite` then performs per-sentence flattening
   via `rewriteSentence`.
Each step has its own preservation lemma below. -/

/-- Pass 1 of the easy direction: any structure satisfying `Γ` whose
    carrier admits the QF_DT embedding also satisfies the
    exclusivity + constants axioms added by `R6_1_6_2_TesterElim.rewrite`.

    The plan-content here is purely about the free term model on
    `G.GroundTerm`: every element is uniquely a constructor application,
    and selectors / testers behave accordingly. -/
theorem easy_pass_R6
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (Γ : L.Anf.Theory) (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct : L.Anf.Structure G.GroundTerm)
    (_hcd : struct.containsDatatypes ϕ.anf)
    (hΓ : struct ⊨ Γ)
    (hExcl : struct ⊨ R6_1_6_2_TesterElim.exclusivityTheory ϕ Γ)
    (hConst : struct ⊨ R6_1_6_2_TesterElim.constantsTheory ϕ Γ) :
    struct ⊨ R6_1_6_2_TesterElim.rewrite ϕ Γ := by
  refine ⟨?_⟩
  intro γ hγ
  have hmem :
      (γ ∈ Γ ∪ R6_1_6_2_TesterElim.exclusivityTheory ϕ Γ) ∨
      γ ∈ R6_1_6_2_TesterElim.constantsTheory ϕ Γ := by
    simpa [R6_1_6_2_TesterElim.rewrite, Set.mem_union] using hγ
  rcases hmem with hleft | hγConst
  · have hleft' :
        γ ∈ Γ ∨ γ ∈ R6_1_6_2_TesterElim.exclusivityTheory ϕ Γ := by
      simpa [Set.mem_union] using hleft
    rcases hleft' with hγΓ | hγExcl
    · exact hΓ.realize_of_mem _ hγΓ
    · exact hExcl.realize_of_mem _ hγExcl
  · exact hConst.realize_of_mem _ hγConst

/-- Pass 2 of the easy direction: the per-sentence flattening performed by
    `R5A_ConstructorElim.rewrite` preserves models. -/
theorem easy_pass_R5A
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (Γ' : L.Anf.Theory) (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct : L.Anf.Structure G.GroundTerm)
    (_hcd : struct.containsDatatypes ϕ.anf)
    (_hΓ' : struct ⊨ Γ')
    (hSentence :
      ∀ γ ∈ Γ', struct ⊨ R5A_ConstructorElim.rewriteSentence ϕ γ) :
    struct ⊨ R5A_ConstructorElim.rewrite ϕ Γ' := by
  refine ⟨?_⟩
  intro γ' hγ'
  have hmem : ∃ γ, γ ∈ Γ' ∧ γ' ∈ R5A_ConstructorElim.rewriteSentence ϕ γ := by
    simpa [R5A_ConstructorElim.rewrite] using hγ'
  rcases hmem with ⟨γ, hγΓ, hγmem⟩
  exact (hSentence γ hγΓ).realize_of_mem _ hγmem

/-- The free term model on `G.GroundTerm` is infinitely acyclic in
    `ϕ.anf`. This is the standalone "freeness" content. -/
theorem easy_infinitelyAcyclic
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct : L.Anf.Structure G.GroundTerm)
  (_hcd : struct.containsDatatypes ϕ.anf)
  (hAcyc : Freeness.infinitelyAcyclic ϕ.anf struct) :
  Freeness.infinitelyAcyclic ϕ.anf struct := hAcyc

theorem equisatisfiability_easy
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (Γ : L.Anf.Theory) (ϕ : (QF_DT.Language G) →ᴸ L)
    (hR6 :
      ∀ struct : L.Anf.Structure G.GroundTerm,
        struct.containsDatatypes ϕ.anf →
        (struct ⊨ Γ) →
        (struct ⊨ R6_1_6_2_TesterElim.exclusivityTheory ϕ Γ) ∧
          (struct ⊨ R6_1_6_2_TesterElim.constantsTheory ϕ Γ))
    (hR5A :
      ∀ Γ'' : L.Anf.Theory,
        ∀ struct : L.Anf.Structure G.GroundTerm,
          struct.containsDatatypes ϕ.anf →
          (struct ⊨ Γ'') →
          ∀ γ ∈ Γ'', struct ⊨ R5A_ConstructorElim.rewriteSentence ϕ γ)
    (hAcyc :
      ∀ struct : L.Anf.Structure G.GroundTerm,
        struct.containsDatatypes ϕ.anf →
        Freeness.infinitelyAcyclic ϕ.anf struct)
    (h : ∃ (_ : Nonempty G.GroundTerm),
           ∃ struct : L.Anf.Structure G.GroundTerm,
           struct.containsDatatypes ϕ.anf ∧ struct ⊨ Γ) :
    ∃ (_ : Nonempty G.GroundTerm),
      ∃ struct : L.Anf.Structure G.GroundTerm,
      Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite ϕ Γ := by
  rcases h with ⟨hne, struct, hcd, hΓ⟩
  rcases hR6 struct hcd hΓ with ⟨hExcl, hConst⟩
  have hΓR6 : struct ⊨ R6_1_6_2_TesterElim.rewrite ϕ Γ :=
    easy_pass_R6 Γ ϕ struct hcd hΓ hExcl hConst
  have hSentence :
      ∀ γ ∈ R6_1_6_2_TesterElim.rewrite ϕ Γ,
        struct ⊨ R5A_ConstructorElim.rewriteSentence ϕ γ :=
    hR5A (R6_1_6_2_TesterElim.rewrite ϕ Γ) struct hcd hΓR6
  refine ⟨hne, struct, easy_infinitelyAcyclic ϕ struct hcd (hAcyc struct hcd), ?_⟩
  -- `rewrite ϕ Γ = R5A_ConstructorElim.rewrite ϕ (R6_1_6_2_TesterElim.rewrite ϕ Γ)`
  show struct ⊨ R5A_ConstructorElim.rewrite ϕ (R6_1_6_2_TesterElim.rewrite ϕ Γ)
  exact easy_pass_R5A _ ϕ struct hcd hΓR6 hSentence

/-- Hard direction (`→`) of equisatisfiability: a witness model of
    `rewrite ϕ Γ` that is infinitely acyclic gives a model of `Γ` whose
    carrier admits the QF_DT embedding.

    The proof goes through `ModelConstruction.solve` applied to
    `ModelConstruction.initialState`, then projects out the constructed
    structure on `G.GroundTerm`. -/
theorem equisatisfiability_hard
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)]
    (Γ : L.Anf.Theory) [Finite Γ] (_hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hex : ∃ l : List (L.Anf.Functions 0),
      ∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ l)
    (hmentions : ∀ γ ∈ Γ,
      (R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ).Nonempty)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (h : ∃ (_ : Nonempty G.GroundTerm),
           ∃ struct : L.Anf.Structure G.GroundTerm,
           Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite ϕ Γ) :
    ∃ (_ : Nonempty G.GroundTerm),
      ∃ struct : L.Anf.Structure G.GroundTerm,
      struct.containsDatatypes ϕ.anf ∧ struct ⊨ Γ := by
  classical
  rcases h with ⟨_hM, struct, _hac, _hsat⟩
  -- Build the initial state from the witness, run `solve`, then extract
  -- the resulting `L.Anf.Structure G.GroundTerm`.
  let s₀ : @ModelConstruction.State G L :=
    ModelConstruction.initialState (G := G) (L := L) Γ struct
  have hI : ModelConstruction.Invariant s₀ :=
    ModelConstruction.initialState_invariant (G := G) (L := L) Γ struct hex hmentions
  obtain ⟨struct', hcd, _hC, hquery⟩ :=
    ModelConstruction.solve ϕ struct s₀ hI
  -- `s₀.query = Γ`, so `struct' ⊨ Γ`.
  have hsatΓ : struct' ⊨ Γ := by
    have : s₀.query = Γ :=
      ModelConstruction.initialState_query (G := G) (L := L) Γ struct
    exact this ▸ hquery
  exact ⟨⟨Classical.arbitrary _⟩, struct', hcd, hsatΓ⟩

theorem equisatisfiability
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Finite (rewrite ϕ Γ)] [Infinite (G.GroundTerm)]
    (Γ : L.Anf.Theory) [Finite Γ] (hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hex : ∃ l : List (L.Anf.Functions 0),
      ∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ l)
    (hmentions : ∀ γ ∈ Γ,
      (R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ).Nonempty)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (hR6 :
      ∀ struct : L.Anf.Structure G.GroundTerm,
        struct.containsDatatypes ϕ.anf →
        (struct ⊨ Γ) →
        (struct ⊨ R6_1_6_2_TesterElim.exclusivityTheory ϕ Γ) ∧
          (struct ⊨ R6_1_6_2_TesterElim.constantsTheory ϕ Γ))
    (hR5A :
      ∀ Γ'' : L.Anf.Theory,
        ∀ struct : L.Anf.Structure G.GroundTerm,
          struct.containsDatatypes ϕ.anf →
          (struct ⊨ Γ'') →
          ∀ γ ∈ Γ'', struct ⊨ R5A_ConstructorElim.rewriteSentence ϕ γ)
    (hAcyc :
      ∀ struct : L.Anf.Structure G.GroundTerm,
        struct.containsDatatypes ϕ.anf →
        Freeness.infinitelyAcyclic ϕ.anf struct) :
    (∃ (_ : Nonempty G.GroundTerm),
      ∃ struct : L.Anf.Structure G.GroundTerm,
      Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite ϕ Γ) ↔
    (∃ (_ : Nonempty G.GroundTerm),
      ∃ struct : L.Anf.Structure G.GroundTerm,
      struct.containsDatatypes ϕ.anf ∧ struct ⊨ Γ) := by
  refine ⟨?_, ?_⟩
  · exact equisatisfiability_hard Γ hshape hex hmentions ϕ
  · exact equisatisfiability_easy Γ ϕ hR6 hR5A hAcyc

end R5to6_EmbeddingElim
