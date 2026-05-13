## Remaining Work For `Dup.models_imp_dupModels`

The setup work for `Dup.copyLeftToRight` and the initial `Main.lean` repair plan is already done. What remains is to make `Dup.models_imp_dupModels` the actual Dup-stage invariant used by the passes that still operate in `L.Dup.Anf`, and then to thread or consume that invariant in the right places.

The current code suggests this division of labor:
- `R5_A_ConstructorElim` should use and preserve `Dup.models_imp_dupModels`
- `R5_B_SelectorElim` should use and preserve `Dup.models_imp_dupModels`
- `R6_1_R6_2_TesterElim` should probably consume `Dup.models_imp_dupModels`, but not preserve it
- `Main.lean` should build the base case once, then thread the invariant through constructor and selector elimination, and pass it into tester elimination if tester elimination needs it

## Constructor Elimination: Detailed Breakdown

This is the current crux. The theorem family in `/home/peter/school/219c/eagerdt/Eagerdt/R5A_ConstructorElim.lean` already mentions `Dup.models_imp_dupModels`, but the supporting lemmas still need to be proved and the proof structure needs to be made explicit.

### Goal

Make these results real and aligned with the invariant:
- `copied_model_rewrite_iff`
- the preservation theorem from `Dup.models_imp_dupModels Γ ϕ` to `Dup.models_imp_dupModels (rewrite ϕ Γ) ϕ`
- `strongEquisatisfiability`
- `equisatisfiability`

### Recommended proof decomposition

1. Prove a sentence-level copied-model lemma first.
Target a lemma of the form:

```lean
theorem copied_model_rewriteSentence_iff
	(struct : L.Dup.Anf.Structure M)
	(hleft : struct.containsDatatypes ϕ.dupL.anf)
	(γ : L.Dup.Anf.Sentence) :
	(Dup.copyLeftToRight struct ⊨ rewriteSentence ϕ γ) ↔
	Dup.copyLeftToRight struct ⊨ γ
```

This should be the main local semantic statement. It is better to prove this first than to start at theory level.

2. Split the sentence proof into the easy and hard cases.
- If `γ` is not of the constructor form handled by `rewriteSentence`, the theorem should reduce by simp because `rewriteSentence ϕ γ = {γ}`.
- The only hard case is:

```lean
.equal const (.func (.inl (.inl f)) ts)
```

with `constructorPreimage? ϕ f = some f'`.

3. Isolate the semantic facts needed in the hard case.
Before finishing the main case, prove small helper lemmas that describe how `Dup.copyLeftToRight struct` interprets:
- left-copy testers
- right-copy constructors
- right-copy selectors

under the assumption `struct.containsDatatypes ϕ.dupL.anf`.

The key point is that in `Dup.copyLeftToRight struct`, every rhs symbol is interpreted using the lhs semantics, so after copying, the tester clause and the rhs constructor/selector clauses are all talking about one coherent datatype semantics.

4. Use those helpers to prove the hard sentence case.
For the rewritten theory fragment produced by `rewriteSentence`, show:
- from the original constructor equation, the copied model satisfies the tester clause and all rhs constructor/selector clauses;
- conversely, in the copied model, the tester clause plus rhs constructor/selector clauses imply the original constructor equation.

This is the real semantic core of the pass.

5. Lift the sentence lemma to the existing theory lemma.
Once the sentence-level lemma exists, prove:

```lean
theorem copied_model_rewrite_iff
	(struct : L.Dup.Anf.Structure M)
	(hleft : struct.containsDatatypes ϕ.dupL.anf) :
	(Dup.copyLeftToRight struct ⊨ rewrite ϕ Γ) ↔
	Dup.copyLeftToRight struct ⊨ Γ
```

using `FirstOrder.Language.Theory.model_iff` and the definition

```lean
rewrite ϕ Γ = ⋃ γ ∈ Γ, rewriteSentence ϕ γ
```

This should follow the same pattern as the theory-level proofs in `/home/peter/school/219c/eagerdt/Eagerdt/R3_Flatten.lean`.

6. Prove preservation of the invariant.
The theorem currently named `preserves_consistentLhs_imp_consistentRhs` should be renamed to reflect the real invariant, something like:

```lean
theorem preserves_models_imp_dupModels
```

Proof shape:
- assume `hconsistent : Dup.models_imp_dupModels Γ ϕ`
- take `struct` with lhs datatype semantics and `struct ⊨ rewrite ϕ Γ`
- use `copied_model_rewrite_iff` to show `Dup.copyLeftToRight struct ⊨ Γ`
- apply `hconsistent` to conclude `Dup.copyLeftToRight (Dup.copyLeftToRight struct) ⊨ Γ` or, preferably, first prove/id use an idempotence lemma for `copyLeftToRight`
- use `copied_model_rewrite_iff` again to move from `Γ` back to `rewrite ϕ Γ`

It is worth proving a separate lemma that `Dup.copyLeftToRight` is idempotent, because that should simplify this proof and later ones.

7. Finish `strongEquisatisfiability` using the same two ingredients.
The proof should use only:
- `copied_model_rewrite_iff`
- the input `hconsistent : Dup.models_imp_dupModels Γ ϕ`

The intended pattern is:
- backward direction: start from a lhs-compatible model of `Γ`, apply `hconsistent`, then use `copied_model_rewrite_iff` to get a lhs-compatible model of `rewrite ϕ Γ`
- forward direction: start from a lhs-compatible model of `rewrite ϕ Γ`, move to `Γ` using `copied_model_rewrite_iff`, then use idempotence or direct closure to finish cleanly

8. Derive `equisatisfiability` only after `strongEquisatisfiability` is stable.
This should remain the easy `exists_congr` wrapper.

## Selector Elimination

`/home/peter/school/219c/eagerdt/Eagerdt/R5B_SelectorElim.lean` is still on the old theorem shape. It should probably be brought into line with constructor elimination.

### Likely changes

1. Add `import Eagerdt.Dup` if the file will use `Dup.models_imp_dupModels` and `Dup.copyLeftToRight`.
2. Change the theorem signatures so `strongEquisatisfiability` and `equisatisfiability` accept the invariant as an argument.
3. Add a selector-version copied-model equivalence lemma analogous to `R5_A_ConstructorElim.copied_model_rewrite_iff`.
4. Add a preservation theorem sending `Dup.models_imp_dupModels Γ ϕ` to `Dup.models_imp_dupModels (rewrite Γ) ϕ`.
5. Rename theorems and local lemmas so they consistently reference `models_imp_dupModels` rather than older terminology.

### Proof idea

The proof pattern should mirror constructor elimination: in `Dup.copyLeftToRight struct`, rhs selectors already behave like lhs selectors, so the rewritten selector equations should become semantically equivalent to the original selector uses once the model is copied.

## Tester Elimination

`/home/peter/school/219c/eagerdt/Eagerdt/R6_1_R6_2_TesterElim.lean` is also still on the old theorem shape.

### Likely role

Tester elimination should probably consume the invariant rather than preserve it. After this pass, the pipeline quickly moves to reduct and then out of `L.Dup.Anf`, so there may be no reason to keep threading `Dup.models_imp_dupModels` further.

### Likely changes

1. Decide whether the tester-elimination proofs genuinely need `Dup.models_imp_dupModels`.
2. If they do, add it as an argument to `strongEquisatisfiability` and `equisatisfiability`.
3. Use it only to normalize or synchronize rhs semantics where the proof needs a copied model.
4. Do not add a preservation theorem unless a later Dup-stage theorem actually needs it.

## Main Theorem Plumbing

`/home/peter/school/219c/eagerdt/Eagerdt/Main.lean` should be updated only after the pass theorem shapes stabilize.

### Likely final shape

1. Build the base invariant for `Γembed`:

```lean
have embed_models_imp_dupModels : Dup.models_imp_dupModels Γembed ϕ := ...
```

2. Pass `embed_models_imp_dupModels` into constructor elimination.
3. Use constructor-elimination preservation to build the invariant for `Γconstructor_elim`.
4. Pass that into selector elimination.
5. If tester elimination consumes the invariant, pass the selector-preserved invariant into tester elimination.
6. After tester elimination, stop threading the invariant.

## Concrete Fixes Suggested By The Current Code

1. `/home/peter/school/219c/eagerdt/Eagerdt/R5A_ConstructorElim.lean`
- prove `copied_model_rewrite_iff`
- rename and prove the preservation theorem for `models_imp_dupModels`
- prove `strongEquisatisfiability` and `equisatisfiability`
- add any missing helper lemmas about `Dup.copyLeftToRight` or copied-model semantics

2. `/home/peter/school/219c/eagerdt/Eagerdt/R5B_SelectorElim.lean`
- update theorem signatures to use the invariant
- add the selector copied-model equivalence lemma
- add the selector preservation theorem

3. `/home/peter/school/219c/eagerdt/Eagerdt/R6_1_R6_2_TesterElim.lean`
- decide whether to consume the invariant explicitly
- update theorem signatures if needed

4. `/home/peter/school/219c/eagerdt/Eagerdt/Main.lean`
- add the base invariant proof for `Γembed`
- thread the invariant through constructor and selector elimination
- pass it to tester elimination if tester elimination ends up needing it

## Verification

1. Typecheck `R5A_ConstructorElim.lean` after the sentence-level and theory-level copied-model lemmas are in place.
2. Typecheck `R5B_SelectorElim.lean` after aligning its theorem signatures with the invariant.
3. Typecheck `R6_1_R6_2_TesterElim.lean` after deciding whether it consumes the invariant.
4. Rebuild `Main.lean` after the pass signatures stabilize and the invariant is threaded through the Dup-stage part of the chain.

## Decisions

- `Dup.models_imp_dupModels` is a Dup-stage closure invariant, not a final theorem the whole pipeline must preserve forever.
- Constructor elimination and selector elimination should preserve it.
- Tester elimination should probably consume it and then drop it.
- The main technical crux is the sentence-level copied-model equivalence for constructor elimination; the rest of the Dup-stage plumbing should follow that proof.
