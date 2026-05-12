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
    struct.groundTermsInEmbeddingImage ϕ.anf ∧
    (∀ p ∈ s.C, struct.funMap p.1 default = p.2) ∧
    struct ⊨ s.query

end State

/-- Invariant: (a) every sentence still in `s.query` mentions at least one
    constant whose witness class is still in `s.pending` (when `pending = []`
    this forces `s.query = ∅`); (b) the partial assignment `s.C` is
    functional (no constant gets two distinct ground-term commitments);
    (c) committed constants are *not* in the image of `ϕ.anf` (image
    symbols have a fixed interpretation coming from the QF_DT term model). -/
def Invariant (ϕ : (QF_DT.Language G) →ᴸ L) (s : @State G L) : Prop :=
  (∀ γ ∈ s.query,
      ∃ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ s.pending) ∧
  (∀ p ∈ s.C, ∀ q ∈ s.C, p.1 = q.1 → p.2 = q.2) ∧
  (∀ p ∈ s.C, ¬ ∃ g : (QF_DT.Language G).Functions 0,
      ϕ.anf.onFunction g = p.1)

theorem invariant_pending_empty
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (s : @State G L) (hI : Invariant ϕ s) (hpending : s.pending = []) :
    s.query = ∅ := by
  ext γ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hγ
  rcases hI.1 γ hγ with ⟨c, _, hcp⟩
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
    ∃ c' ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c' ∈ cs) ∧
  -- Functionality preserved.
  (∀ p ∈ post.C, ∀ q ∈ post.C, p.1 = q.1 → p.2 = q.2) ∧
  -- No-image preserved.
  (∀ p ∈ post.C, ¬ ∃ g : (QF_DT.Language G).Functions 0,
      ϕ.anf.onFunction g = p.1)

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
    (_hp : s.pending = c :: cs) (_hI : Invariant ϕ s) :
    ∃ commits query',
      IsValidCommitment ϕ struct_w s c cs commits query' := sorry

noncomputable def commitForHead
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (s : @State G L) (c : L.Anf.Functions 0) :
    @PartialAssignment G L × L.Anf.Theory :=
  open Classical in
  if h : ∃ cs, s.pending = c :: cs ∧ Invariant ϕ s
    then
      let cs := h.choose
      let hp : s.pending = c :: cs := h.choose_spec.1
      let hI : Invariant ϕ s := h.choose_spec.2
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
    (hI : Invariant ϕ s) :
    let post : @State G L :=
      { C := s.C ++ (commitForHead ϕ struct_w s c).1,
        query := (commitForHead ϕ struct_w s c).2,
        pending := cs }
    (post.Realizable ϕ → s.Realizable ϕ) ∧
    (∀ γ ∈ post.query,
        ∃ c' ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ,
          c' ∈ cs) ∧
    (∀ p ∈ post.C, ∀ q ∈ post.C, p.1 = q.1 → p.2 = q.2) ∧
    (∀ p ∈ post.C, ¬ ∃ g : (QF_DT.Language G).Functions 0,
        ϕ.anf.onFunction g = p.1) := by
  -- Unfold `commitForHead` along the `if` branch where the existence holds.
  have hex : ∃ cs', s.pending = c :: cs' ∧ Invariant ϕ s := ⟨cs, hp, hI⟩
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
  set hI' : Invariant ϕ s := hex.choose_spec.2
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
    (s : @State G L) (hI : Invariant ϕ s) :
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
    (s : @State G L) (hI : Invariant ϕ s) :
    Invariant ϕ (reduce (G := G) (L := L) ϕ struct_w s) := by
  unfold reduce
  match hp : s.pending with
  | [] =>
      -- post-state equals s, so the invariant transports trivially.
      refine ⟨?_, ?_, ?_⟩
      · intro γ hγ
        have := hI.1 γ (by simpa [hp] using hγ)
        simp [hp] at this
      · simpa using hI.2.1
      · simpa using hI.2.2
  | c :: cs =>
      have hspec := commitForHead_spec ϕ struct_w s c cs hp hI
      refine ⟨?_, ?_, ?_⟩
      · intro γ hγ
        rcases hspec.2.1 γ hγ with ⟨c', hc'1, hc'2⟩
        exact ⟨c', hc'1, hc'2⟩
      · exact hspec.2.2.1
      · exact hspec.2.2.2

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
    (_struct_w : L.Anf.Structure Mw)
    (s : @State G L) (_hempty : s.query = ∅)
    (hI : Invariant ϕ s)
    (hInj : FirstOrder.Language.LHom.Injective ϕ) :
    s.Realizable ϕ := by
  classical
  -- Project the relevant clauses out of the invariant.
  have hCfun : ∀ p ∈ s.C, ∀ q ∈ s.C, p.1 = q.1 → p.2 = q.2 := hI.2.1
  have hCnoImg : ∀ p ∈ s.C, ¬ ∃ g : (QF_DT.Language G).Functions 0,
      ϕ.anf.onFunction g = p.1 := hI.2.2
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
    [Infinite (G.GroundTerm)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (struct_w : L.Anf.Structure Mw)
    (s : @State G L)
    (hI : Invariant ϕ s)
    (hInj : FirstOrder.Language.LHom.Injective ϕ) :
    s.Realizable ϕ := by
  by_cases hp : s.pending = []
  · have hempty : s.query = ∅ := invariant_pending_empty ϕ s hI hp
    exact baseCase ϕ struct_w s hempty hI hInj
  · have hI' : Invariant ϕ (reduce (G := G) (L := L) ϕ struct_w s) :=
      reduce_preserves_invariant ϕ struct_w s hI
    have hdec :
        (reduce (G := G) (L := L) ϕ struct_w s).pending.length < s.pending.length :=
      reduce_decreases ϕ struct_w s hp
    have ih := solve ϕ struct_w (reduce (G := G) (L := L) ϕ struct_w s) hI' hInj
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
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (hex : ∃ l : List (L.Anf.Functions 0),
      ∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ l)
    (hmentions : ∀ γ ∈ Γ,
      (R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ).Nonempty) :
    Invariant ϕ (initialState (G := G) (L := L) Γ struct_w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ
    rcases hmentions γ hγ with ⟨c, hc⟩
    exact ⟨c, hc, initialPending_covers_mentioned Γ struct_w hex hγ hc⟩
  · -- C is empty in the initial state, so functionality is vacuous.
    intro p hp
    cases hp
  · intro p hp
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
    simpa [hpull_eq] using hlt
  exact (Nat.lt_irrefl _ this).elim

/-- The post-rewrite theory is satisfied by the input structure under the
    `groundTermsInEmbeddingImage` hypothesis. Concrete obligations
    decompose along `rewrite ϕ Γ = R5A.rewrite ϕ (Γ ∪ excl ∪ const)`:
    1. The R5A flattening preserves models on a per-sentence basis (no
       preexisting lemma; the ANF shape of inputs makes most sentences
       fixed points of `rewriteSentence`).
    2. `Γ` is satisfied by hypothesis.
    3. `exclusivityTheory` and `constantsTheory` are satisfied by
       transporting `Tester.embed`/`testerMap` and `Selector.embed`
       through the embedding's commuting square. -/
private theorem easy_satisfies_rewrite_of_groundTermsInEmbeddingImage
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (Γ : L.Anf.Theory)
    (struct : L.Anf.Structure M)
    (_hgt : struct.groundTermsInEmbeddingImage ϕ.anf)
    (_hΓ : struct ⊨ Γ) :
    struct ⊨ rewrite ϕ Γ := by
  sorry

theorem equisatisfiability_easy
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    (Γ : L.Anf.Theory) (ϕ : (QF_DT.Language G) →ᴸ L)
    (h : ∃ M : Type 0, ∃ _ : Nonempty M,
           ∃ struct : L.Anf.Structure M,
             struct.groundTermsInEmbeddingImage ϕ.anf ∧ struct ⊨ Γ) :
    ∃ M : Type 0, ∃ _ : Nonempty M,
      ∃ struct : L.Anf.Structure M,
        Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite ϕ Γ := by
  classical
  rcases h with ⟨M, hne, struct, hgt, hΓ⟩
  refine ⟨M, hne, struct, ?_, ?_⟩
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
    [Infinite (G.GroundTerm)]
    (Γ : L.Anf.Theory) [Finite Γ] (_hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hex : ∃ l : List (L.Anf.Functions 0),
      ∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ l)
    (hmentions : ∀ γ ∈ Γ,
      (R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ).Nonempty)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (hInj : FirstOrder.Language.LHom.Injective ϕ)
    (h : ∃ M : Type 0, ∃ _ : Nonempty M,
           ∃ struct : L.Anf.Structure M,
             Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite ϕ Γ) :
    ∃ M : Type 0, ∃ _ : Nonempty M,
      ∃ struct : L.Anf.Structure M,
        struct.groundTermsInEmbeddingImage ϕ.anf ∧ struct ⊨ Γ := by
  classical
  rcases h with ⟨Mw, _hMw, struct, _hac, _hsat⟩
  -- Build the initial state from the witness, run `solve`, then extract
  -- the resulting `L.Anf.Structure G.GroundTerm`.
  let s₀ : @ModelConstruction.State G L :=
    ModelConstruction.initialState (G := G) (L := L) Γ struct
  have hI : ModelConstruction.Invariant ϕ s₀ :=
    ModelConstruction.initialState_invariant (G := G) (L := L) Γ struct ϕ hex hmentions
  obtain ⟨struct', hcd, _hC, hquery⟩ :=
    ModelConstruction.solve ϕ struct s₀ hI hInj
  -- `s₀.query = Γ`, so `struct' ⊨ Γ`.
  have hsatΓ : struct' ⊨ Γ := by
    have : s₀.query = Γ :=
      ModelConstruction.initialState_query (G := G) (L := L) Γ struct
    exact this ▸ hquery
  exact ⟨G.GroundTerm, ⟨Classical.arbitrary _⟩, struct', hcd, hsatΓ⟩

theorem equisatisfiability
    [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)]
    [Infinite (G.GroundTerm)]
    (Γ : L.Anf.Theory) [Finite Γ] (hshape : Anf.isAnfShapedTheory (L := L) Γ)
    (hex : ∃ l : List (L.Anf.Functions 0),
      ∀ γ ∈ Γ, ∀ c ∈ R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ, c ∈ l)
    (hmentions : ∀ γ ∈ Γ,
      (R6_1_6_2_TesterElim.mentionedConstantsBoundedFormula γ).Nonempty)
    (ϕ : (QF_DT.Language G) →ᴸ L)
    (hInj : FirstOrder.Language.LHom.Injective ϕ) :
    (∃ M : Type 0, ∃ _ : Nonempty M,
      ∃ struct : L.Anf.Structure M,
        Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite ϕ Γ) ↔
    (∃ M : Type 0, ∃ _ : Nonempty M,
      ∃ struct : L.Anf.Structure M,
        struct.groundTermsInEmbeddingImage ϕ.anf ∧ struct ⊨ Γ) := by
  refine ⟨?_, ?_⟩
  · exact equisatisfiability_hard Γ hshape hex hmentions ϕ hInj
  · exact equisatisfiability_easy Γ ϕ

end Equisat

end R5to6_EmbeddingElim
