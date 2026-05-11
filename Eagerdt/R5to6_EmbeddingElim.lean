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

theorem equisatisfiability [Finite (QF_DT.Tester G)] [Finite (G.Functions 0)] [Finite (rewrite ϕ Γ)] [Infinite (G.GroundTerm)] (Γ: L.Anf.Theory) (ϕ: (QF_DT.Language G) →ᴸ L):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
      Freeness.infinitelyAcyclic ϕ.anf struct ∧ struct ⊨ rewrite ϕ Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Structure M,
      struct.containsDatatypes ϕ.anf ∧ struct ⊨ Γ) := sorry

end R5to6_EmbeddingElim
