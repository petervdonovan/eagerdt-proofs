import Eagerdt.Basic
import Eagerdt.R3_Flatten
import Eagerdt.QF_DT
import Eagerdt.Dup

open scoped FirstOrder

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
                  ((ϕ.anf).dupL.onFunction
                    (QF_DT.embedSelector ⟨_, f', i⟩))
                  (fun _ => const)) }
      | none => {γ}
  | _ => {γ}

def rewrite (Γ: L.Anf.Dup.Theory) := ⋃ γ ∈ Γ, rewriteSentence ϕ γ

theorem constructorElimination (hinj : FirstOrder.Language.LHom.Injective ϕ) :
    ¬ involvesConstructors ϕ (rewrite ϕ Γ) := by
  classical
  rintro ⟨γ', hmem, hinv⟩
  -- γ' ∈ rewrite ϕ Γ unfolds to: ∃ γ ∈ Γ, γ' ∈ rewriteSentence ϕ γ
  rcases (by simpa [rewrite] using hmem) with ⟨γ, _hγ, hmem'⟩
  -- Case-split on γ to determine what rewriteSentence ϕ γ contains.
  cases γ with
  | falsum =>
    simp [rewriteSentence] at hmem'; subst hmem'
    simp [involvesConstructorsFlatSentence] at hinv
  | rel R ts =>
    simp [rewriteSentence] at hmem'; subst hmem'
    simp [involvesConstructorsFlatSentence] at hinv
  | imp φ ψ =>
    simp [rewriteSentence] at hmem'; subst hmem'
    simp [involvesConstructorsFlatSentence] at hinv
  | all φ =>
    simp [rewriteSentence] at hmem'; subst hmem'
    simp [involvesConstructorsFlatSentence] at hinv
  | equal const t =>
    cases t with
    | var v =>
        simp [rewriteSentence] at hmem'; subst hmem'
        simp [involvesConstructorsFlatSentence, involvesConstructorsFlatTerm] at hinv
    | func f ts =>
        cases f with
        | inl f =>
            cases f with
            | inl f =>
                -- Constructor case: rewriteSentence may produce tester / dupR-equal /
                -- dupL-selector clauses, all of which avoid the dupL constructor head.
                cases hpre : constructorPreimage? ϕ f with
                | some f' =>
                    simp only [rewriteSentence, hpre, Set.mem_union, Set.mem_insert_iff,
                      Set.mem_singleton_iff, Set.mem_setOf_eq] at hmem'
                    rcases hmem' with ((heq | heq) | ⟨i, heq⟩)
                    · subst heq
                      simp [involvesConstructorsFlatSentence] at hinv
                    · subst heq
                      simp [involvesConstructorsFlatSentence,
                        involvesConstructorsFlatTerm,
                        FirstOrder.Language.LHom.dupL,
                        FirstOrder.Language.LHom.dupR,
                        FirstOrder.Language.LHom.anf] at hinv
                    · subst heq
                      simp [involvesConstructorsFlatSentence,
                        involvesConstructorsFlatTerm,
                        FirstOrder.Language.LHom.dupL,
                        FirstOrder.Language.LHom.anf] at hinv
                      -- hinv : ∃ f', .inl (.inl (ϕ.onFunction (.inl f'))) = .inl (.inl (ϕ.onFunction (embedSelector ...)))
                      -- Strip wrappers, then use injectivity to force .inl _ = .inr _.
                      rcases hinv with ⟨f'', heq⟩
                      have heq' : ϕ.onFunction (.inl f'') = ϕ.onFunction (QF_DT.embedSelector ⟨_, (f', i)⟩) := by
                        injection heq with h1; injection h1
                      have := hinj.onFunction heq'
                      cases this
                | none =>
                    simp [rewriteSentence, hpre] at hmem'; subst hmem'
                    have hp := hpre
                    unfold constructorPreimage? at hp
                    by_cases hex : ∃ g, ϕ.onFunction (.inl g) = f
                    · simp [hex] at hp
                    · simp [involvesConstructorsFlatSentence,
                        involvesConstructorsFlatTerm,
                        FirstOrder.Language.LHom.dupL,
                        FirstOrder.Language.LHom.anf] at hinv
                      -- hinv : ∃ f', .inl (.inl (ϕ.onFunction (.inl f'))) = .inl (.inl f)
                      -- Strip .inl wrappers, then it matches hex.
                      rcases hinv with ⟨f', heq⟩
                      exact hex ⟨f', by injection heq with h; injection h⟩
            | inr f =>
                -- ANF constant: rewriteSentence is pass-through, head is .inl (.inr _).
                -- involvesConstructorsFlatTerm requires .inl (.inl (ϕ ...)) = .inl (.inr _),
                -- which is impossible by Sum constructor mismatch.
                simp [rewriteSentence] at hmem'; subst hmem'
                simp [involvesConstructorsFlatSentence,
                  involvesConstructorsFlatTerm,
                  FirstOrder.Language.LHom.dupL,
                  FirstOrder.Language.LHom.anf] at hinv
                rcases hinv with ⟨f'', heq⟩
                injection heq with h1; injection h1
        | inr f =>
            -- dupR head .inr _: pass-through. involvesConstructorsFlatTerm requires
            -- .inl (.inl (ϕ ...)) = .inr _, impossible.
            simp [rewriteSentence] at hmem'; subst hmem'
            simp [involvesConstructorsFlatSentence,
              involvesConstructorsFlatTerm,
              FirstOrder.Language.LHom.dupL,
              FirstOrder.Language.LHom.anf] at hinv

/-! ### ANF-shape predicates

The R5A constructor-elimination phase needs to invoke condition (b) of
`Dup.containsDatatypesAnf` (the intended interpretation of left-copy ANF constants)
to discharge the `←` direction of `copied_model_rewriteSentence_constructor_iff`.
Condition (b) only constrains symbols of the form `.inl (.inr c)` (ANF constants),
so the relevant equation must already be in ANF: both sides built from ANF constants.

`Anf.Dup.isAnfConst t` says `t = .func (.inl (.inr c)) default` for some L-ground term `c`.
`Anf.Dup.isAnfShapedSentence γ` requires the constructor case of `γ` (the only case
`rewriteSentence` actually rewrites) to have ANF constants on both sides.
`Anf.Dup.isAnfShapedTheory Γ` lifts this pointwise.

NOTE: deriving the tester/selector clauses on the `←` direction additionally requires
that the underlying ground terms `c, cs i` lie in the image of `ϕ` (the G-fragment),
since `containsDatatypes` only relates QF_DT.Structure G with the ϕ-image reduct.
That stronger predicate is left as future work; the current weaker form is enough
to make the theorem signatures and pipeline plumbing correct. -/

abbrev isAnfConst {L : FirstOrder.Language}
    (t : L.Anf.Dup.Term (Empty ⊕ Fin 0)) : Prop :=
  Anf.Dup.isAnfConst (L := L) t

abbrev isAnfShapedSentence {L : FirstOrder.Language}
    (γ : L.Anf.Dup.Sentence) : Prop :=
  Anf.Dup.isAnfShapedSentence (L := L) γ

abbrev isAnfShapedTheory {L : FirstOrder.Language}
    (Γ : L.Anf.Dup.Theory) : Prop :=
  Anf.Dup.isAnfShapedTheory (L := L) Γ

/-! ### Theory-relative model side-condition: ANF constants land in the QF_DT image

This well-sortedness side-condition now lives in `Dup` as part of the shared
duplicated-language invariants.  We keep the shorter local name here because the
constructor-elimination proofs use it pervasively. -/
abbrev anfConstsInImage
    (ϕ : (QF_DT.Language G) →ᴸ L) (struct : L.Anf.Dup.Structure M) : Prop :=
  Dup.anfConstsInImage ϕ struct

lemma anfConstsInImage_containsDatatypes
    {ϕ : (QF_DT.Language G) →ᴸ L} {struct : L.Anf.Dup.Structure M}
    (h : anfConstsInImage ϕ struct) :
    struct.containsDatatypes (ϕ.anf).dupL :=
  Dup.anfConstsInImage_containsDatatypes h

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

    Proof sketch (under `anfConstsInImage`): pick the embedding `e` and let
    `gconst, gs i` be the G-ground-term preimages of `[const]`, `[ts i]` in
    `struct`.  The original equation in `clr struct` becomes
    `e gconst = struct.funMap (.inl (.inl f)) (e ∘ gs)`, which by `e.map_fun`
    and `(reduct ϕ).funMap (.inl f') = struct.funMap ((ϕ.anf).dupL.onFunction (.inl f'))`
    rewrites to `e gconst = e (.func f' gs)`.  Hence by `e.injective`,
    `gconst = .func f' gs`.  The tester clause then holds because
    `testerMap ⟨l, f'⟩ (.func f' gs) = True`; the dupR ctor clause holds because
    `copyLeftToRight` collapses dupR onto dupL; the selector clauses hold because
    `selectorMap ⟨l, f', i⟩ (.func f' gs) = gs i`. -/
theorem copied_model_rewriteSentence_constructor_from
  (struct : L.Anf.Dup.Structure M)
  (hImg : anfConstsInImage ϕ struct)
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
  classical
  -- Make the QF_DT canonical structure on `G.GroundTerm` available for dot-notation
  -- on `e` (its domain) and the reduct of `struct` along `(ϕ.anf).dupL` available
  -- as `(QF_DT.Language G).Structure M` for dot-notation on `e` (its codomain).
  letI gtInst : (QF_DT.Language G).Structure G.GroundTerm := QF_DT.Structure G
  letI redInst : (QF_DT.Language G).Structure M :=
    @FirstOrder.Language.LHom.reduct _ L.Anf.Dup ((ϕ.anf).dupL) M struct
  intro heq
  obtain ⟨e, hcover⟩ := hImg
  obtain ⟨c, hcEq⟩ := hconst
  -- ϕ preimage equation
  have hϕf' : ϕ.onFunction (.inl f') = f := by
    have hp := hpre
    unfold constructorPreimage? at hp
    by_cases hex : ∃ g : G.Functions l, ϕ.onFunction (.inl g) = f
    · simp [hex] at hp
      have hspec := Classical.choose_spec hex
      rw [← hp]; exact hspec
    · simp [hex] at hp
  -- Per-i ANF constants for ts
  let cs : Fin l → L.GroundTerm := fun i => (hts i).choose
  have hcsEq : ∀ i, ts i = .func (.inl (.inr (cs i)) : L.Anf.Dup.Functions 0) default :=
    fun i => (hts i).choose_spec
  -- Per-i embedding preimages
  let gs : Fin l → G.GroundTerm := fun i => (hcover (cs i)).choose
  have hgs : ∀ i, e (gs i) = struct.funMap (.inl (.inr (cs i)) : L.Anf.Dup.Functions 0) default :=
    fun i => (hcover (cs i)).choose_spec
  -- Embedding preimage for const
  obtain ⟨gconst, hgconst⟩ := hcover c
  -- helper: Fin 0 → M values are unique
  have hfin0 : ∀ (xs ys : Fin 0 → M), xs = ys := fun xs ys => funext fun i => i.elim0
  -- realize ts i in clr struct equals e (gs i)
  have hReTs : ∀ i, @FirstOrder.Language.Term.realize L.Anf.Dup M (Dup.copyLeftToRight struct)
      (Empty ⊕ Fin 0) default (ts i) = e (gs i) := by
    intro i
    rw [hcsEq i]
    simp only [FirstOrder.Language.Term.realize, Dup.copyLeftToRight_funMap_left_const]
    convert (hgs i).symm using 2
  -- realize const in clr struct equals e gconst
  have hReConst : @FirstOrder.Language.Term.realize L.Anf.Dup M (Dup.copyLeftToRight struct)
      (Empty ⊕ Fin 0) default const = e gconst := by
    rw [hcEq]
    simp only [FirstOrder.Language.Term.realize, Dup.copyLeftToRight_funMap_left_const]
    convert hgconst.symm using 2
  -- key reduct identifications (definitional)
  have hreduct_fun :
      ∀ {n : Nat} (g : (QF_DT.Language G).Functions n) (xs : Fin n → M),
        struct.funMap ((ϕ.anf).dupL.onFunction g) xs =
          @FirstOrder.Language.Structure.funMap (QF_DT.Language G) M
            (@FirstOrder.Language.LHom.reduct _ L.Anf.Dup ((ϕ.anf).dupL) M struct) n g xs := by
    intros; rfl
  have hreduct_rel :
      ∀ {n : Nat} (R : (QF_DT.Language G).Relations n) (xs : Fin n → M),
        struct.RelMap ((ϕ.anf).dupL.onRelation R) xs =
          @FirstOrder.Language.Structure.RelMap (QF_DT.Language G) M
            (@FirstOrder.Language.LHom.reduct _ L.Anf.Dup ((ϕ.anf).dupL) M struct) n R xs := by
    intros; rfl
  -- (.inl (.inl f) : L.Anf.Dup.Functions l) = (ϕ.anf).dupL.onFunction (.inl f')
  have hLfunSym :
      ((.inl (.inl f) : L.Anf.Dup.Functions l) : L.Anf.Dup.Functions l) =
        (ϕ.anf).dupL.onFunction (.inl f' : (QF_DT.Language G).Functions l) := by
    show (.inl (.inl f) : L.Anf.Dup.Functions l) =
      .inl (.inl (ϕ.onFunction (.inl f')))
    rw [hϕf']
  -- realize of .func (.inl (.inl f)) ts in clr struct equals e (.func f' gs)
  have hReF :
      @FirstOrder.Language.Term.realize L.Anf.Dup M (Dup.copyLeftToRight struct)
        (Empty ⊕ Fin 0) default (.func (.inl (.inl f) : L.Anf.Dup.Functions l) ts)
      = e (FirstOrder.Language.Term.func f' gs : G.GroundTerm) := by
    show (Dup.copyLeftToRight struct).funMap (.inl (.inl f) : L.Anf.Dup.Functions l)
      (fun i => @FirstOrder.Language.Term.realize L.Anf.Dup M
        (Dup.copyLeftToRight struct) _ default (ts i)) = _
    rw [Dup.copyLeftToRight_funMap_left]
    have hfun : (fun i => @FirstOrder.Language.Term.realize L.Anf.Dup M
        (Dup.copyLeftToRight struct) _ default (ts i)) = e ∘ gs := by
      funext i; exact hReTs i
    rw [hfun]
    rw [hLfunSym, hreduct_fun (.inl f') (e ∘ gs)]
    rw [← e.map_fun (.inl f' : (QF_DT.Language G).Functions l) gs]
    rfl
  -- gconst = .func f' gs (from heq)
  have hgconst_eq : gconst = (FirstOrder.Language.Term.func f' gs : G.GroundTerm) := by
    apply e.injective
    have h0 : @FirstOrder.Language.Term.realize L.Anf.Dup M (Dup.copyLeftToRight struct)
        (Empty ⊕ Fin 0) default const =
        @FirstOrder.Language.Term.realize L.Anf.Dup M (Dup.copyLeftToRight struct)
        (Empty ⊕ Fin 0) default (.func (.inl (.inl f) : L.Anf.Dup.Functions l) ts) := by
      have := heq
      simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
        FirstOrder.Language.BoundedFormula.Realize, Anf.Empty0Vars] at this
      exact this
    rw [hReConst, hReF] at h0
    exact h0
  -- Now prove the theory model.
  refine
    (@FirstOrder.Language.Theory.model_iff L.Anf.Dup M (Dup.copyLeftToRight struct)
        (rewriteSentence ϕ (.equal const (.func (.inl (.inl f)) ts)))).2 ?_
  intro γ hγ
  simp only [rewriteSentence, hpre, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_setOf_eq] at hγ
  rcases hγ with ((hγ | hγ) | ⟨i, hγ⟩)
  · -- tester clause
    subst hγ
    simp only [FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize,
      Anf.Empty0Vars]
    show (Dup.copyLeftToRight struct).RelMap
      ((ϕ.anf).dupL.onRelation (QF_DT.embedTester ⟨l, f'⟩))
      (fun _ : Fin 1 => @FirstOrder.Language.Term.realize L.Anf.Dup M
        (Dup.copyLeftToRight struct) _ default const)
    rw [hReConst]
    show struct.RelMap ((ϕ.anf).dupL.onRelation (QF_DT.embedTester ⟨l, f'⟩))
      (fun _ : Fin 1 => e gconst)
    rw [hreduct_rel (QF_DT.embedTester ⟨l, f'⟩) (fun _ => e gconst)]
    have heqfun : (fun _ : Fin 1 => e gconst) = e ∘ (fun _ => gconst) := by funext; rfl
    rw [heqfun, e.map_rel]
    show QF_DT.testerMap ⟨l, f'⟩ gconst
    rw [hgconst_eq]
    show (⟨l, f'⟩ : Σ k, G.Functions k) = ⟨l, f'⟩
    rfl
  · -- dupR ctor clause
    subst hγ
    simp only [FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize,
      Anf.Empty0Vars]
    show @FirstOrder.Language.Term.realize L.Anf.Dup M (Dup.copyLeftToRight struct)
        (Empty ⊕ Fin 0) default const =
        (Dup.copyLeftToRight struct).funMap
          ((ϕ.anf).dupR.onFunction (.inl f' : (QF_DT.Language G).Functions l) :
            L.Anf.Dup.Functions l)
          (fun i => @FirstOrder.Language.Term.realize L.Anf.Dup M
            (Dup.copyLeftToRight struct) _ default (ts i))
    rw [hReConst, copyLeftToRight_funMap_dupR]
    have hfun : (fun i => @FirstOrder.Language.Term.realize L.Anf.Dup M
        (Dup.copyLeftToRight struct) _ default (ts i)) = e ∘ gs := by
      funext i; exact hReTs i
    rw [hfun, hreduct_fun (.inl f') (e ∘ gs)]
    rw [← e.map_fun (.inl f' : (QF_DT.Language G).Functions l) gs]
    show e gconst = e _
    rw [hgconst_eq]
    -- remaining: e (.func f' gs) = e (Structure.funMap (.inl f') gs)
    -- The QF_DT.Structure on G.GroundTerm interprets `.inl f'` as `constructorMap f'`,
    -- which is exactly `.func f' gs`.
    rfl
  · -- selector clause
    subst hγ
    simp only [FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize,
      Anf.Empty0Vars]
    show @FirstOrder.Language.Term.realize L.Anf.Dup M (Dup.copyLeftToRight struct)
        (Empty ⊕ Fin 0) default (ts i) =
        (Dup.copyLeftToRight struct).funMap
          ((ϕ.anf).dupL.onFunction (QF_DT.embedSelector ⟨l, f', i⟩) :
            L.Anf.Dup.Functions 1)
          (fun _ : Fin 1 => @FirstOrder.Language.Term.realize L.Anf.Dup M
            (Dup.copyLeftToRight struct) _ default const)
    rw [hReTs i, hReConst]
    -- Unfold dupL/anf so the head symbol becomes `.inl (.inl ...)`, then collapse
    -- `(copyLeftToRight struct).funMap (.inl _)` to `struct.funMap (.inl _)`.
    show e (gs i) =
      (Dup.copyLeftToRight struct).funMap
        ((.inl (.inl (ϕ.onFunction (QF_DT.embedSelector ⟨l, f', i⟩)))
          : L.Anf.Dup.Functions 1))
        (fun _ : Fin 1 => e gconst)
    rw [Dup.copyLeftToRight_funMap_left]
    show e (gs i) =
      struct.funMap ((ϕ.anf).dupL.onFunction (QF_DT.embedSelector ⟨l, f', i⟩) :
        L.Anf.Dup.Functions 1) (fun _ : Fin 1 => e gconst)
    rw [hreduct_fun (QF_DT.embedSelector ⟨l, f', i⟩) (fun _ => e gconst)]
    have heqfun : (fun _ : Fin 1 => e gconst) = e ∘ (fun _ => gconst) := by funext; rfl
    rw [heqfun]
    rw [← e.map_fun (QF_DT.embedSelector ⟨l, f', i⟩) (fun _ => gconst)]
    show e (gs i) = e _
    congr 1
    rw [hgconst_eq]
    -- selectorMap ⟨l, f', i⟩ (.func f' gs) = gs i
    show gs i = QF_DT.selectorMap ⟨l, f', i⟩ (FirstOrder.Language.Term.func f' gs : G.GroundTerm)
    unfold QF_DT.selectorMap
    simp

/-- Bootstrap variant of `_to`: works on `struct` directly (not `copyLeftToRight struct`)
    by using the tester + dupL-selector clauses to reconstruct `gconst = .func f' gs`,
    instead of the dupR-equal clause + `copyLeftToRight` collapse used in `_to`.

    This is needed for `preserves_consistentLhs_imp_consistentRhs`: from
    `struct ⊨ rewrite ϕ Γ` (and `hImg`) we need `struct ⊨ Γ` so we can apply the
    given `models_imp Γ ϕ` hypothesis to land in `copyLeftToRight struct ⊨ Γ`.

    The proof shape is parallel to `_from`, just running the deduction in the other
    direction at the final step. -/
theorem model_rewriteSentence_constructor_imp_model_via_hImg
  (struct : L.Anf.Dup.Structure M)
  (hImg : anfConstsInImage ϕ struct)
  {l : Nat}
  (const : L.Anf.Dup.Term (Empty ⊕ Fin 0))
  (f : L.Functions l)
  (ts : Fin l → L.Anf.Dup.Term (Empty ⊕ Fin 0))
  (f' : G.Functions l)
  (hpre : constructorPreimage? ϕ f = some f')
  (hconst : isAnfConst const)
  (hts : ∀ i, isAnfConst (ts i)) :
  (struct ⊨ rewriteSentence ϕ (.equal const (.func (.inl (.inl f)) ts))) →
  (struct ⊨ (.equal const (.func (.inl (.inl f)) ts) : L.Anf.Dup.Sentence)) := by
  classical
  letI gtInst : (QF_DT.Language G).Structure G.GroundTerm := QF_DT.Structure G
  letI redInst : (QF_DT.Language G).Structure M :=
    @FirstOrder.Language.LHom.reduct _ L.Anf.Dup ((ϕ.anf).dupL) M struct
  intro h
  obtain ⟨e, hcover⟩ := hImg
  obtain ⟨c, hcEq⟩ := hconst
  -- ϕ preimage equation
  have hϕf' : ϕ.onFunction (.inl f') = f := by
    have hp := hpre
    unfold constructorPreimage? at hp
    by_cases hex : ∃ g : G.Functions l, ϕ.onFunction (.inl g) = f
    · simp [hex] at hp
      have hspec := Classical.choose_spec hex
      rw [← hp]; exact hspec
    · simp [hex] at hp
  -- Per-i ANF constants for ts
  let cs : Fin l → L.GroundTerm := fun i => (hts i).choose
  have hcsEq : ∀ i, ts i = .func (.inl (.inr (cs i)) : L.Anf.Dup.Functions 0) default :=
    fun i => (hts i).choose_spec
  let gs : Fin l → G.GroundTerm := fun i => (hcover (cs i)).choose
  have hgs : ∀ i, e (gs i) = struct.funMap (.inl (.inr (cs i)) : L.Anf.Dup.Functions 0) default :=
    fun i => (hcover (cs i)).choose_spec
  obtain ⟨gconst, hgconst⟩ := hcover c
  -- realize ts i in struct equals e (gs i)
  have hReTs : ∀ i, @FirstOrder.Language.Term.realize L.Anf.Dup M struct
      (Empty ⊕ Fin 0) default (ts i) = e (gs i) := by
    intro i
    rw [hcsEq i]
    simp only [FirstOrder.Language.Term.realize]
    convert (hgs i).symm using 2
  have hReConst : @FirstOrder.Language.Term.realize L.Anf.Dup M struct
      (Empty ⊕ Fin 0) default const = e gconst := by
    rw [hcEq]
    simp only [FirstOrder.Language.Term.realize]
    convert hgconst.symm using 2
  -- reduct identifications (definitional)
  have hreduct_fun :
      ∀ {n : Nat} (g : (QF_DT.Language G).Functions n) (xs : Fin n → M),
        struct.funMap ((ϕ.anf).dupL.onFunction g) xs =
          @FirstOrder.Language.Structure.funMap (QF_DT.Language G) M redInst n g xs := by
    intros; rfl
  have hreduct_rel :
      ∀ {n : Nat} (R : (QF_DT.Language G).Relations n) (xs : Fin n → M),
        struct.RelMap ((ϕ.anf).dupL.onRelation R) xs =
          @FirstOrder.Language.Structure.RelMap (QF_DT.Language G) M redInst n R xs := by
    intros; rfl
  have hLfunSym :
      ((.inl (.inl f) : L.Anf.Dup.Functions l) : L.Anf.Dup.Functions l) =
        (ϕ.anf).dupL.onFunction (.inl f' : (QF_DT.Language G).Functions l) := by
    show (.inl (.inl f) : L.Anf.Dup.Functions l) =
      .inl (.inl (ϕ.onFunction (.inl f')))
    rw [hϕf']
  -- Extract the rewritten clauses we will use: tester and per-i selector.
  simp only [rewriteSentence, hpre, FirstOrder.Language.Theory.model_iff,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq] at h
  have hTester : struct ⊨
    (.rel ((ϕ.anf).dupL.onRelation (QF_DT.embedTester ⟨l, f'⟩)) (fun _ => const)
      : L.Anf.Dup.Sentence) := h _ (Or.inl (Or.inl rfl))
  have hSel : ∀ i : Fin l, struct ⊨
    (.equal (ts i) (.func ((ϕ.anf).dupL.onFunction (QF_DT.embedSelector ⟨l, f', i⟩))
      (fun _ => const)) : L.Anf.Dup.Sentence) := fun i => h _ (Or.inr ⟨i, rfl⟩)
  -- Decode tester clause: testerMap ⟨l, f'⟩ gconst.
  have htg : QF_DT.testerMap ⟨l, f'⟩ gconst := by
    have := hTester
    simp only [FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize, Anf.Empty0Vars] at this
    -- this : struct.RelMap (...) (fun _ => realize default const)
    rw [hReConst] at this
    rw [hreduct_rel (QF_DT.embedTester ⟨l, f'⟩) (fun _ => e gconst)] at this
    have heqfun : (fun _ : Fin 1 => e gconst) = e ∘ (fun _ => gconst) := by funext; rfl
    rw [heqfun, e.map_rel] at this
    exact this
  -- Decode selector clauses: selectorMap ⟨l, f', i⟩ gconst = gs i.
  have hsg : ∀ i, QF_DT.selectorMap ⟨l, f', i⟩ gconst = gs i := by
    intro i
    have hi := hSel i
    simp only [FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize, Anf.Empty0Vars] at hi
    -- hi : realize default (ts i) = realize default (.func dupL.onFunction(selector) (fun _ => const))
    -- Unfold the RHS realize one step.
    rw [hReTs i] at hi
    show QF_DT.selectorMap ⟨l, f', i⟩ gconst = gs i
    -- hi : e (gs i) = struct.funMap (dupL.onFunction selector) (fun _ => realize default const)
    have hi2 : e (gs i) =
        struct.funMap ((ϕ.anf).dupL.onFunction (QF_DT.embedSelector ⟨l, f', i⟩)
          : L.Anf.Dup.Functions 1)
          (fun _ : Fin 1 => @FirstOrder.Language.Term.realize L.Anf.Dup M struct
            (Empty ⊕ Fin 0) default const) := hi
    rw [hReConst] at hi2
    rw [hreduct_fun (QF_DT.embedSelector ⟨l, f', i⟩) (fun _ => e gconst)] at hi2
    have heqfun : (fun _ : Fin 1 => e gconst) = e ∘ (fun _ => gconst) := by funext; rfl
    rw [heqfun, ← e.map_fun] at hi2
    -- hi2 : e (gs i) = e (Structure.funMap (embedSelector ⟨l, f', i⟩) (fun _ => gconst))
    have heq2 := e.injective hi2
    -- heq2 : gs i = Structure.funMap (embedSelector ⟨l, f', i⟩) (fun _ => gconst)
    --       = selectorMap ⟨l, f', i⟩ gconst   (by funMap_embedSelector)
    exact heq2.symm
  -- Reconstruct gconst = .func f' gs from tester + selectors.
  have hgconst_eq : gconst = (FirstOrder.Language.Term.func f' gs : G.GroundTerm) := by
    -- tester says gconst is headed by ⟨l, f'⟩.
    -- Case analysis on gconst.
    cases hgc : gconst with
    | var v => exact v.elim
    | @func n f0 ts0 =>
      -- htg gives ⟨n, f0⟩ = ⟨l, f'⟩.
      have hheq : (⟨n, f0⟩ : Σ k, G.Functions k) = ⟨l, f'⟩ := by
        have := htg
        rw [hgc] at this
        exact this
      -- Extract n = l and f0 = f' (after transport).
      obtain ⟨rfl, hf0⟩ := Sigma.mk.inj hheq
      cases hf0
      -- Now selectorMap ⟨n, f', i⟩ (.func f' ts0) = ts0 i, so gs i = ts0 i.
      have hts0 : ∀ i, ts0 i = gs i := by
        intro i
        have := hsg i
        rw [hgc] at this
        -- this : selectorMap ⟨n, f', i⟩ (.func f' ts0) = gs i
        unfold QF_DT.selectorMap at this
        simp at this
        exact this
      -- So .func f' ts0 = .func f' gs by funext.
      congr 1
      funext i
      exact hts0 i
  -- Finally derive struct ⊨ const = .func (.inl (.inl f)) ts.
  simp only [FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize,
    FirstOrder.Language.BoundedFormula.Realize, Anf.Empty0Vars]
  show @FirstOrder.Language.Term.realize L.Anf.Dup M struct (Empty ⊕ Fin 0) default const =
    @FirstOrder.Language.Term.realize L.Anf.Dup M struct (Empty ⊕ Fin 0) default
      (.func (.inl (.inl f) : L.Anf.Dup.Functions l) ts)
  rw [hReConst]
  -- realize RHS = struct.funMap (.inl (.inl f)) (realize ∘ ts) = e (.func f' gs)
  show e gconst = struct.funMap (.inl (.inl f) : L.Anf.Dup.Functions l)
    (fun i => @FirstOrder.Language.Term.realize L.Anf.Dup M struct (Empty ⊕ Fin 0) default (ts i))
  have hfun : (fun i => @FirstOrder.Language.Term.realize L.Anf.Dup M struct
      (Empty ⊕ Fin 0) default (ts i)) = e ∘ gs := by
    funext i; exact hReTs i
  rw [hfun, hLfunSym, hreduct_fun (.inl f') (e ∘ gs)]
  rw [← e.map_fun (.inl f' : (QF_DT.Language G).Functions l) gs]
  show e gconst = e _
  rw [hgconst_eq]
  rfl

theorem copied_model_rewriteSentence_constructor_iff
  (struct : L.Anf.Dup.Structure M)
  (hImg : anfConstsInImage ϕ struct)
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
      (struct := struct) (hImg := hImg) (const := const) (f := f) (ts := ts)
      (f' := f') hpre hconst hts

theorem copied_model_rewriteSentence_iff
  (struct : L.Anf.Dup.Structure M)
  (hImg : anfConstsInImage ϕ struct)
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
                      (ϕ := ϕ) (struct := struct) (hImg := hImg)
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
  (hImg : anfConstsInImage ϕ struct)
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
      (struct := struct) (hImg := hImg) γ (hshape γ hγ)).1 hrewrite
  · intro h
    have h' :=
      (FirstOrder.Language.Theory.model_iff (T := Γ)).1 (by simpa using h)
    refine (FirstOrder.Language.Theory.model_iff (T := rewrite ϕ Γ)).2 ?_
    intro γ hγ
    rcases (by simpa [rewrite] using hγ) with ⟨γ0, hγ0, hγ'⟩
    have hrewrite : Dup.copyLeftToRight struct ⊨ rewriteSentence ϕ γ0 :=
      (copied_model_rewriteSentence_iff (ϕ := ϕ)
        (struct := struct) (hImg := hImg) γ0 (hshape γ0 hγ0)).2 (h' γ0 hγ0)
    exact (FirstOrder.Language.Theory.model_iff (T := rewriteSentence ϕ γ0)).1 hrewrite _ hγ'

/-- Sentence-level bridge: `struct ⊨ rewriteSentence γ → struct ⊨ γ` under `hImg`.
    Mirrors `copied_model_rewriteSentence_iff.1` but on `struct` directly rather
    than on `copyLeftToRight struct`. -/
theorem model_rewriteSentence_imp_model_via_hImg
  (struct : L.Anf.Dup.Structure M)
  (hImg : anfConstsInImage ϕ struct)
  (γ : L.Anf.Dup.Sentence)
  (hshape : isAnfShapedSentence (L := L) γ) :
  (struct ⊨ rewriteSentence ϕ γ) → struct ⊨ γ := by
  classical
  cases γ with
  | falsum =>
    intro h; simpa [rewriteSentence] using h
  | rel R ts =>
    intro h; simpa [rewriteSentence] using h
  | imp φ ψ =>
    intro h; simpa [rewriteSentence] using h
  | all φ =>
    intro h; simpa [rewriteSentence] using h
  | equal const t =>
    cases t with
    | var v =>
        intro h; simpa [rewriteSentence] using h
    | func f ts =>
        cases f with
        | inl f =>
            cases f with
            | inl f =>
                cases hpre : constructorPreimage? ϕ f with
                | some f' =>
                    have hshape' : isAnfConst const ∧ ∀ i, isAnfConst (ts i) := by
                      simpa [isAnfShapedSentence] using hshape
                    intro h
                    -- Repackage `h` so the rewriteSentence simp uses our `hpre`.
                    have h' :
                        struct ⊨ rewriteSentence ϕ
                          (.equal const (.func (.inl (.inl f)) ts)) := by
                      simpa [rewriteSentence, hpre] using by
                        simpa [rewriteSentence, hpre] using h
                    exact model_rewriteSentence_constructor_imp_model_via_hImg
                      (ϕ := ϕ) (struct := struct) (hImg := hImg)
                      (const := const) (f := f) (ts := ts) (f' := f') hpre
                      hshape'.1 hshape'.2 h'
                | none =>
                    intro h; simpa [rewriteSentence, hpre] using h
            | inr f =>
                intro h; simpa [rewriteSentence] using h
        | inr f =>
            intro h; simpa [rewriteSentence] using h

/-- Theory-level bridge: `struct ⊨ rewrite ϕ Γ → struct ⊨ Γ` under `hImg` and `hshape`. -/
theorem model_rewrite_imp_model_via_hImg
  (struct : L.Anf.Dup.Structure M)
  (hImg : anfConstsInImage ϕ struct)
  (hshape : isAnfShapedTheory (L := L) Γ) :
  (struct ⊨ rewrite ϕ Γ) → struct ⊨ Γ := by
  classical
  intro h
  have h' := (FirstOrder.Language.Theory.model_iff (T := rewrite ϕ Γ)).1 (by simpa using h)
  refine (FirstOrder.Language.Theory.model_iff (T := Γ)).2 ?_
  intro γ hγ
  have hrewrite : struct ⊨ rewriteSentence ϕ γ := by
    refine (FirstOrder.Language.Theory.model_iff (T := rewriteSentence ϕ γ)).2 ?_
    intro γ' hγ'
    exact h' _ (Set.mem_iUnion₂.mpr ⟨γ, hγ, hγ'⟩)
  exact model_rewriteSentence_imp_model_via_hImg (ϕ := ϕ)
    (struct := struct) (hImg := hImg) γ (hshape γ hγ) hrewrite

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
  -- `constructorPreimage? ϕ f = some f'`, which produces tester, dupR-equal, and
  -- selector sentences.  The tester is vacuously shaped; the dupR-equal is also
  -- vacuous; and the selector equation is ANF-shaped because its LHS is one of the
  -- original `ts i` and its single argument is `const`, both covered by `hshape`.
  -- All other cases pass the original sentence through unchanged.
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
                    have hshapeCtor : isAnfConst const ∧ ∀ i, isAnfConst (ts i) := by
                      simpa [isAnfShapedSentence] using hshape _ hγ
                    -- γ' is one of: tester (rel), dupR-equal, or a selector equation.
                    -- The first two are vacuous for `isAnfShapedSentence`; the
                    -- selector equation is ANF-shaped because `hshape` gives ANF
                    -- constants for both `const` and each `ts i`.
                    simp only [rewriteSentence, hpre,
                      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
                      Set.mem_setOf_eq] at hmem
                    rcases hmem with ((heq | heq) | ⟨i, heq⟩)
                    · subst heq
                      simp [Anf.Dup.isAnfShapedSentence]
                    · subst heq
                      simp [Anf.Dup.isAnfShapedSentence,
                        FirstOrder.Language.LHom.dupR,
                        FirstOrder.Language.LHom.anf]
                    · subst heq
                      simpa [Anf.Dup.isAnfShapedSentence,
                        FirstOrder.Language.LHom.dupL,
                        FirstOrder.Language.LHom.anf] using
                        And.intro (hshapeCtor.2 i) hshapeCtor.1
                | none =>
                    simp [rewriteSentence, hpre] at hmem; subst hmem
                    exact hshape _ hγ
            | inr f =>
                simp [rewriteSentence] at hmem; subst hmem
                exact hshape _ hγ
        | inr f =>
            simp [rewriteSentence] at hmem; subst hmem
            exact hshape _ hγ

/-- Strengthened bridge: `models_imp Γ ϕ` lifts to `models_imp (rewrite ϕ Γ) ϕ`.
    The strengthened `Dup.models_imp` hypothesis now already carries the ANF
    constant image side-condition, so the reverse-direction bridge can recover
    `hImg` directly from its input struct rather than taking an extra premise. -/
theorem preserves_consistentLhs_imp_consistentRhs (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L)
  (hshape : isAnfShapedTheory (L := L) Γ) :
  Dup.models_imp.{w} Γ ϕ → Dup.models_imp.{w} (rewrite ϕ Γ) ϕ := by
  intro hconsistent M struct h
  rcases h with ⟨hws, hsat⟩
  have hleft : Dup.containsDatatypesAnf ϕ struct :=
    Dup.containsDatatypesAnfWellSorted_containsDatatypesAnf hws
  have hImg : anfConstsInImage ϕ struct :=
    Dup.containsDatatypesAnfWellSorted_anfConstsInImage hws
  -- (i) Derive `struct ⊨ Γ` from `hsat` via the bridge.
  have hstructΓ : struct ⊨ Γ :=
    model_rewrite_imp_model_via_hImg (Γ := Γ) (ϕ := ϕ)
      (struct := struct) (hImg := hImg) hshape hsat
  -- (ii) Apply `hconsistent` to land in `copyLeftToRight struct ⊨ Γ`.
  have hcopyΓ : Dup.copyLeftToRight struct ⊨ Γ :=
    hconsistent _ _ ⟨hws, hstructΓ⟩
  -- (iii) Convert back to `copyLeftToRight struct ⊨ rewrite ϕ Γ` via the iff.
  exact (copied_model_rewrite_iff (Γ := Γ) (ϕ := ϕ)
    (struct := struct) (hImg := hImg) hshape).2 hcopyΓ

theorem strongEquisatisfiability (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L)
  (hshape : isAnfShapedTheory (L := L) Γ)
  (hconsistent: Dup.models_imp.{w} Γ ϕ):
  (∃ struct: L.Anf.Dup.Structure M,
    Dup.containsDatatypesAnfWellSorted ϕ struct ∧
      struct ⊨ rewrite ϕ Γ) ↔
  (∃ struct: L.Anf.Dup.Structure M,
    Dup.containsDatatypesAnfWellSorted ϕ struct ∧
      struct ⊨ Γ)
  := by
  have hconsistent' : Dup.models_imp Γ ϕ := by
    intro M struct h
    exact hconsistent (M := M) (struct := struct) h
  constructor
  · rintro ⟨struct, hws, hsat⟩
    have hleft : Dup.containsDatatypesAnf ϕ struct :=
      Dup.containsDatatypesAnfWellSorted_containsDatatypesAnf hws
    have hImg : anfConstsInImage ϕ struct :=
      Dup.containsDatatypesAnfWellSorted_anfConstsInImage hws
    -- Bridge: derive `struct ⊨ Γ` directly from `hsat` using `hImg`.
    have hstructΓ : struct ⊨ Γ :=
      model_rewrite_imp_model_via_hImg (Γ := Γ) (ϕ := ϕ)
        (struct := struct) (hImg := hImg) hshape hsat
    -- Now apply the original `models_imp Γ ϕ` to land in `copyLeftToRight struct ⊨ Γ`.
    have hcopyΓ : Dup.copyLeftToRight struct ⊨ Γ :=
      hconsistent _ _ ⟨⟨hleft, hImg⟩, hstructΓ⟩
    refine ⟨Dup.copyLeftToRight struct,
      ⟨copyLeftToRight_containsDatatypes (ϕ := ϕ) (struct := struct) hleft, ?_⟩, hcopyΓ⟩
    -- `anfConstsInImage` for `copyLeftToRight struct`: same embedding works since
    -- `copyLeftToRight` is the identity on `(.inl _)` symbols and so identical on
    -- the dupL reduct as well as on ANF constants `(.inl (.inr c))`.
    rcases hImg with ⟨e, hcover⟩
    have hreduct :
        @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Anf.Dup
          ((ϕ.anf).dupL) M (Dup.copyLeftToRight struct) =
        @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Anf.Dup
          ((ϕ.anf).dupL) M struct := by
      ext n f xs <;>
        cases n <;>
        simp [FirstOrder.Language.LHom.reduct, FirstOrder.Language.LHom.dupL,
          FirstOrder.Language.LHom.anf, Dup.copyLeftToRight]
    refine ⟨by simpa [hreduct] using e, ?_⟩
    intro c
    refine ⟨(hcover c).choose, ?_⟩
    have h := (hcover c).choose_spec
    simpa using h
  · rintro ⟨struct, hws, hsat⟩
    have hleft : Dup.containsDatatypesAnf ϕ struct :=
      Dup.containsDatatypesAnfWellSorted_containsDatatypesAnf hws
    have hImg : anfConstsInImage ϕ struct :=
      Dup.containsDatatypesAnfWellSorted_anfConstsInImage hws
    have hcopyΓ : Dup.copyLeftToRight struct ⊨ Γ :=
      hconsistent' _ _ ⟨⟨hleft, hImg⟩, hsat⟩
    have hcopyrewrite : Dup.copyLeftToRight struct ⊨ rewrite ϕ Γ :=
      (copied_model_rewrite_iff (Γ := Γ) (ϕ := ϕ)
        (struct := struct) (hImg := hImg) hshape).2 hcopyΓ
    refine ⟨Dup.copyLeftToRight struct,
      ⟨copyLeftToRight_containsDatatypes (ϕ := ϕ) (struct := struct) hleft, ?_⟩, hcopyrewrite⟩
    rcases hImg with ⟨e, hcover⟩
    have hreduct :
        @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Anf.Dup
          ((ϕ.anf).dupL) M (Dup.copyLeftToRight struct) =
        @FirstOrder.Language.LHom.reduct (QF_DT.Language G) L.Anf.Dup
          ((ϕ.anf).dupL) M struct := by
      ext n f xs <;>
        cases n <;>
        simp [FirstOrder.Language.LHom.reduct, FirstOrder.Language.LHom.dupL,
          FirstOrder.Language.LHom.anf, Dup.copyLeftToRight]
    refine ⟨by simpa [hreduct] using e, ?_⟩
    intro c
    refine ⟨(hcover c).choose, ?_⟩
    have h := (hcover c).choose_spec
    simpa using h

theorem equisatisfiability (Γ: L.Anf.Dup.Theory) (ϕ: (QF_DT.Language G) →ᴸ L)
    (hshape : isAnfShapedTheory (L := L) Γ)
    (hconsistent: Dup.models_imp.{w} Γ ϕ):
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Dup.containsDatatypesAnfWellSorted ϕ struct ∧
        struct ⊨ rewrite ϕ Γ) ↔
    (∃ (M : Type w) (_ : Nonempty M), ∃ struct : L.Anf.Dup.Structure M,
      Dup.containsDatatypesAnfWellSorted ϕ struct ∧
        struct ⊨ Γ) :=
  exists_congr fun _ => exists_congr fun _ => strongEquisatisfiability Γ ϕ hshape hconsistent

end R5_A_ConstructorElim
