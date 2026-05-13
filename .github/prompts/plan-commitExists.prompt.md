For context, see also: .github/prompts/modelConstruction.prompt.md

## Scope of this plan

This plan is for making progress on the hard-direction algorithmic content isolated in
`ModelConstruction.commit_exists`.

The key correction relative to earlier drafts is:

- `commit_exists` cannot use the witness model's tester / selector / acyclicity data unless those facts are explicitly threaded into its statement or into the state invariant.
- `pending` is semantically a list of non-fixed witness equivalence classes, represented concretely by class representatives.
- therefore any invariant that currently says a literal constant is in `pending` must be reformulated through the witness equivalence relation.

The arbitrary-carrier generalization of `equisatisfiability` is orthogonal and should be treated as a follow-up after `commit_exists` has a workable local proof plan.

## High-level architecture

- Keep the deterministic state-and-reduction view:
  `State := { C : PartialAssignment, query : residual theory, pending : list of class representatives }`.
- Keep `Realizable` as shorthand for the concrete reverse-direction satisfiability statement on carrier `G.GroundTerm`.
- Keep recursion on `pending.length`; equality closures and dependency graphs are auxiliary proof structure, not the recursion measure.
- Keep `query` as a set of whole sentences. A reduction step removes a concrete local fragment and appends the commitments extracted from that fragment.

## Immediate theorem-interface refactor

The current theorem interface is too weak for the intended proof. The local reduction step needs access to witness-model facts.

Suggested change:

- Thread the witness facts into `commit_exists` and everything that calls it.
- The minimal facts needed are:
  - a witness model of the rewritten theory,
  - infinite acyclicity of the witness model,
  - the original ANF-shape hypothesis or a replacement query-shape invariant.

Concretely, the hard-direction pipeline should carry something morally equivalent to:

```lean
(hw_sat  : struct_w ⊨ rewrite ϕ Γ)
(hw_acyc : Freeness.infinitelyAcyclic ϕ.anf struct_w)
(hshape  : Anf.isAnfShapedTheory (L := L) Γ)
```

through the model-construction lemmas, either directly as arguments or via a small witness-context structure.

TODO: Decide whether to pass these three facts directly or package them as a `WitnessCtx` structure.
- Answer: pass the facts around directly. There shouldn't be many of them

TODO: If `hshape` is not threaded directly to `commit_exists`, add an invariant saying every sentence in `s.query` remains ANF-shaped and prove `reduce` preserves it.
- Answer, yes, this is likely to be necessary. See "Query-structure invariant" below for more detail since it describes a better way to do this

TODO: Refactor `initialPending` so it depends on the witness facts actually used to define the dependency ordering, not just on `struct_w` as a dummy parameter.
- answer: yep.

## Witness equivalence classes and representatives

`pending` is not a list of arbitrary constants. It is a list of witness equivalence classes, represented by chosen constants.

So the plan must make the witness equivalence relation explicit.

Define:

```lean
sameClass_w (c d : L.Anf.Functions 0) : Prop :=
  struct_w.funMap c default = struct_w.funMap d default
```

or an equivalent definition if a more structured witness-class relation is preferable.

Then define:

- what it means for `r` to be a representative of a class,
- what it means for a class to be fixed versus non-fixed,
- what it means for a class represented by `r` to still be pending.

This is the point where the current literal-membership invariant must change.

The current invariant says:

- every residual sentence mentions a constant that is literally in `pending`.

That is too strong if `pending` stores only one representative per witness class. A sentence may mention `c`, while the representative stored in `pending` is `r`, with `sameClass_w c r` but `c ≠ r`.

So the invariant should instead say something like:

- every residual sentence mentions a constant whose witness class still has a representative in `pending`.

Concretely, replace literal membership by a class-representative condition such as:

```lean
∃ c ∈ mentionedConstantsBoundedFormula γ,
  ∃ r ∈ s.pending, sameClass_w c r
```

or define a dedicated predicate `ClassPending struct_w s.pending c` and use that everywhere.

TODO: Decide on the exact interface for "the class of `c` is still pending".
- Better: maintain the invariant that either all elements of a witness equivalence class
  are committed, or none of them are. Then "the class of `c` is still pending" can be
  identified with "no element of the witness class of `c` appears in the PartialAssignment",
  equivalently with "some representative of that class is still in `pending`".

Prove `sameClass_w` is an equivalence relation.

TODO: Define which class representatives are allowed in `pending`.
- Answer: An arbitrary representative is fine and will not affect what structure we eventually construct.

TODO: Update `Invariant`, `initialPending_covers_mentioned`, and the corresponding uses of those lemmas so they talk about pending classes rather than literal constants.
- Answer: Yes, or equivalently make statements that talk about being equivalent in the witness structure to an element of pending, not equal as a constant symbol to an element of pending.

## State invariants after the refactor

The model-construction invariant should separate the following concerns.

### Core semantic invariant

- Every residual sentence mentions at least one still-pending witness class.
- `C` is functional.
- No committed constant is in the image of `ϕ.anf`.
- The partial assignment preserves witness unification exactly on committed constants:
  two committed constants are assigned equal ground terms if and only if they are equal in the witness structure.
- Commitment is classwise: either all constants in a witness equivalence class have been
  committed, or none of them have. One step of the reduction processes the entire current
  class and fixes all of its elements at once.

More explicitly, if `(c, t)` and `(d, u)` are both represented in `C`, then

```lean
t = u  ↔  sameClass_w c d
```

This is the key semantic invariant behind the bad-set argument. It says we have never
accidentally unified two witness-distinct classes, and we have never separated two
witness-equal ones once both sides are committed.

TODO: Decide whether to state this invariant directly on pairs in `C`, or via a helper
predicate saying that `C` induces exactly the witness equivalence relation on committed
constants.
- start by stating directly on pairs in C to avoid overengineering.

TODO: Make explicit that this same invariant already forces all entries from one witness
class to carry the same ground term, so no extra ambiguity remains there.
- nothing actionable here, but this is good to keep in mind.

TODO: Thread this invariant through `IsValidCommitment`, `reduce_preserves_invariant`,
and any local lemmas used in the bad-set case.
- yes, do this

### Query-structure invariant

- Every sentence in `s.query` is ANF-shaped.
- Preferably, every sentence in `s.query` comes from the original `Γ` by explicit residualization rather than by arbitrary synthesis.

TODO: Decide whether to encode this as `s.query ⊆ Γ` plus `hshape`, or as a direct shape predicate on `s.query`.
- The former seems more direct.

### Pending-list invariant

- Coverage / exactness: `pending` represents exactly the non-fixed witness classes not yet discharged into `C`.
- No duplication: there is at most one representative per witness class.
- Head readiness: if `pending = r :: rs`, the class represented by `r` does not depend on any class still represented in `rs`.
- Tail preservation: the tail remains dependency-ordered.
- Direct readiness invariant: if `pending = r :: rs`, then the head class `r` does not
  directly depend on any witness class that is not already fixed by `C`.

Equivalently, every query-forced parent class needed to discharge the head has already been
committed into `C`. This is the key local invariant guaranteed by the topological sort and
is the form that should be maintained during the recursive construction.

Here "fixed" should mean one of the following equivalent notions, and part of the plan is
to prove these notions remain equivalent throughout the construction:

- the witness class has already been committed into `C`,
- no representative of that class remains in `pending`.

It should not mean merely "available from parents".

TODO: Decide whether exactness is needed in the first formalization pass, or whether one-sided coverage is enough.
- Exactness is needed, but it is already stated in `Invariant`.

TODO: If exactness is postponed, record exactly which later proof obligations will still go through with only one-sided coverage.
- Don't postpone exactness, it is already stated but may need the modification described above so that it treats elements of an equivalence class uniformly.

## Dependency relation and readiness of the head

The previous plan was correct in spirit but not yet formalized enough.

The right dependency relation is local and witness-guided.

- A class `A` depends on a class `B` if discharging the local fragment for `A` may require already knowing the class value of `B`.
- In the first pass, this should be generated only from the local constructor / selector / tester skeleton actually used by `reduce`, not from arbitrary global logical consequences.

The primitive object should be the query-forced parent relation. It should not refer to the
future assignment that we will construct. Instead, it must be defined entirely from the
rewritten query together with the witness facts.

- The witness tester for a class fixes the constructor symbol at the head.
- The rewritten query may also force certain positions of that constructor term, via a
  direct constructor equation or via selector equations whose tester side is valid in the
  witness structure.
- A class `B` is a parent of `A` when the query forces the class of `B` to appear in a
  specific constructor position of the class represented by `A`.

This gives a dependency notion that is determined before the construction begins, so the
topological sort does not circularly depend on the structure that will only be built later.

Valid selector applications cannot be eliminated from the story, because they are one of the
ways the query forces parent positions. But entire selector chains only need to appear when
proving that the resulting order really is topological; they do not need to be the primitive
definition of dependency.

TODO: Define the active witness tester attached to a class representative.
- yep, this is the tester that is true in the witness structure. The fact that the witness structure satisfies the rewritten theory guarantees that there is exactly one such tester (I think there is even an inversion rule for this)

TODO: Define the associated witness constructor skeleton for a class.
- not sure if there is anything to do here, or if it is, then it is a trivial mapping between testers and constructors

TODO: Define the tuple (or finite partial map of positions) of parent classes forced by the
current rewritten query and witness-valid selector / constructor facts.
- This should be the main formal object used by the coding agent: a finite partial map from
  constructor positions to witness classes, extracted from the local query fragment.
- Yes, do this

TODO: Define the dependency relation in terms of those parent classes.
- Yes, do this

TODO: Prove that head readiness of `pending` implies every query-forced parent class needed
to discharge the head has already been processed or is otherwise fixed.
- Yes, do this

TODO: Prove acyclicity of this dependency relation from `hw_acyc`.
- Yes, do this, it is a precondition for defining the topological sort

TODO: Refactor `initialPending` to choose a reverse topological ordering of this dependency graph.
- Yes, do this, because it is necessary in order to thread through the corresponding invariant that as you process the pending list, the child equivalence classes have been fixed by the PartialAssignment

TODO: Make explicit the selector-chain formulation of reachability used only in the proof
that the topological ordering is sound.
- Treat the query-forced parent relation and the direct readiness invariant above as
  primitive. Use selector-chain reachability only as a derived notion in the proof that the
  chosen order is indeed topological.

## What one `reduce` step must compute

For a head representative `r` with `pending = r :: rs`, one reduction step should compute:

- a finite list `commits` of new assignments to constants in the class of `r`, and possibly to other constants in the local fragment that are discharged simultaneously,
- a residual theory `query'` obtained by removing exactly the fragment now discharged.

The crucial missing piece is that `query'` must be explicit.

It should not be described only informally as “sentences mentioning only already-fixed classes”.
It should be obtained by removing exactly the head-local fragment determined by the current
head class and the query-forced relations attached to it, not by arbitrary weakening.

Instead, define a concrete predicate such as:

```lean
ConsumedByHead struct_w s r γ
```

meaning that `γ` belongs to the local fragment discharged when processing the head representative `r`.

Then define:

```lean
query' := { γ ∈ s.query | ¬ ConsumedByHead struct_w s r γ }
```

or an equivalent explicit set difference.

TODO: Define `ConsumedByHead`.
- Yes, do this

TODO: Prove every consumed sentence is satisfied once the new commitments are imposed.
- Yes, do this. This is equivalent to showing reverse soundness I believe since the way to make this formal is to quantify over structures that are consistent with the existing PartialAssignment.

TODO: Prove every residual sentence still mentions some class represented in `rs`.
- Yes, this is part of the existing invariant that must be maintained

## The three local reduction cases

Each `commit_exists` proof step should split by the role of the head class in the residual query.

### Case 1: Constructor-forced

- A sentence in the local fragment explicitly forces the head class to equal a constructor application whose required parent classes are already processed or fixed.
- Then the head value is uniquely determined.
- Commit that constructor term.
- Remove the local fragment justified by that commitment.

TODO: Write the exact constructor-forced predicate on a residual sentence / local fragment.
- Yes, do this

TODO: Prove uniqueness of the forced head value from ANF shape plus head readiness.
- Probably not necessary. Stop and request clarification if you think it necessary.

It will also be necessary to prove the fully determined term satisfies the discharged fragment. This case is overall very similar to case 2 once the uniquely determined interpretation has been constructed.

### Case 2: Selector + tester forced

- No direct constructor equality is present, but the rewritten tester facts identify the active constructor in the witness model.
- Valid selector information determines some or all constructor arguments.
- If the resulting constructor term is fully determined, commit it and remove the corresponding fragment.

TODO: State precisely which selector sentences count as valid for the current head class.
- This is similar to Freeness.lean (selector_chain_valid), but in the case of the witness structure which selectors are valid is determined by which tester is true (recall that a single tester is interpreted as true on the current head class)

TODO: Prove the active constructor extracted from the witness model is unique.
- - Probably not necessary (see above). Stop and request clarification if you think it necessary.

TODO: Prove the collected selector equalities determine the corresponding argument classes.
- similarly, may not be necessary. Stop and request clarification if you think it necessary. The important thing is to construct the thing and show that what was constructed satisfies the invariants, not necessarily to show that the thing you constructed is unique.

TODO: Prove the fully determined term satisfies the discharged fragment.
- yes, and of course show that this satisfies the other invariants


### Case 3: Partially free witness-guided choice

- The witness model still determines the active constructor/tester skeleton of the head class.
- Some constructor arguments are already fixed by processed parent classes.
- The remaining arguments are genuinely free.
- Choose those remaining parameters outside a finite bad set.

This is the only genuinely new algorithmic content.

TODO: Define the finite family of free parameters for the head class.
- All you really need to do is show that there is some free parameter and use this to show that there is an infinite set of terms to choose from that will satisfy the constraints on how the current term can be interpreted.

TODO: Decide whether the bad set is more convenient to formulate as forbidden ground terms or forbidden parameter tuples.
- Probably easier to define as forbidden ground terms because then it is literally just the ground terms that are used as interpretations of other equivalence classes in the PartialAssignment. Then your burden of proof in order to apply Classical.choice to get a satisfying interpretation of the current equivalence class is just to show that there are infinitely many satisfying interpretations, and that this implies that the satisfying interpretations cannot be a subset of the bad set.

TODO: Prove the two formulations are equivalent if both are introduced.
- shouldn't be necessary, ask before doing this.

## The bad-set argument

This is a more verbose elaboration on something that was stated in the previous section, "case 3".

The local bad-set argument should be phrased relative to the witness equivalence classes,
but the bad set itself is only used to avoid unifying the current class with classes that
have already been fixed.

- A choice is bad if it makes the current class equal to the committed value of some
  already-fixed witness-distinct class.
- Because only finitely many classes have already been fixed at the current step, the bad
  set is finite.
- Since `G.GroundTerm` is infinite, if there are infinitely many admissible choices then
  there exists one outside that finite bad set.

Because commitment is classwise, defining the bad set as the ground terms currently used as
interpretations of already-fixed witness-distinct classes is equivalent to defining it in
terms of already-fixed classes themselves.

The key point is locality.

- Do not try to prove a global “all future consequences” theorem first.
- Prove only that the current reduction step does not unify the current class with an
  already-fixed witness-distinct class.
  - redundant to what is said later about "preserves the committed-unification invariant"
- Then re-run the same local argument at later steps.

TODO: Define the bad set in terms of the already-fixed witness classes, using the
committed-unification invariant above.
- yep, do this

TODO: Prove the bad set is finite.
- should be easy given that by assumption there is a finite number of constants mentioned in the query

TODO: Prove the key uniqueness-case lemma: if the current constraints leave only one
possible value for the current class, then that unique value is still not in the bad set.
This should follow from the inductive invariant that committed classes have so far been
unified exactly as in the witness structure.

TODO: In the genuinely free case, use `[Infinite G.GroundTerm]` to pick a value outside the bad set.
- this is applicable even when the current term has to be constructed from a specific constructor, and some but not all of the arguments of that constructor application are (currently fixed) equivalence classes.

TODO: Prove the chosen value preserves the committed-unification invariant for the extended
partial assignment.
- yes, this is a key step in the proof

## Mapping the reduction step to `IsValidCommitment`

Once `commits` and `query'` are explicit, the four obligations in `IsValidCommitment` should be discharged in this order.

### 1. Backward soundness

Assume a post-state realizing structure on `G.GroundTerm`.

- Use the post-state commitments to show the discharged fragment is already satisfied.
- Since the residual theory `query'` is satisfied by assumption, conclude the original `s.query` is satisfied.
- The same structure therefore realizes the pre-state.

TODO: Prove a decomposition lemma `s.query = query' ∪ dischargedFragment` for the chosen head step.
- yes, do this

TODO: Prove the discharged fragment is satisfied under the post commitments.
- yes, do this

### 2. Tail query coverage

- Show every sentence left in `query'` still mentions some class represented in `cs`.
- This is where the representative-based invariant, not literal constant membership, is essential.

TODO: Prove that no sentence in `query'` depends only on classes already discharged at this step.
- in other words, show that the invariant is maintained

### 3. Functionality of `post.C`

- This should be mostly straightforward once the new commitments are chosen in a class-consistent way.
- Use the pre-state functionality invariant together with a lemma that the newly added commitments assign a unique value to every newly committed constant.

TODO: State and prove the uniqueness lemma for newly added commitments.
- No, I don't think this is necessary.

### 4. No-image preservation

- This should also be straightforward if every newly committed constant is an ANF constant outside the image of `ϕ.anf`.
- Reuse the pre-state no-image invariant for old commitments.

TODO: Make explicit which constants are ever inserted into `commits`.
- I think this is already done (stated in the invariants)

TODO: Prove they are not in the image of `ϕ.anf`.
- I think this is the same as the previous item

## Recommended implementation order

1. Thread witness facts into `commit_exists` and its callers.
  - yes, do this
2. Refactor the invariant to talk about pending classes via representatives, not literal constant membership.
  - yes, do this
3. Define the witness equivalence relation and the notion of pending class.
  - this should be fairly lightweight, no need to overengineer this, the important thing is that whatever we do should be consistent with these principles/interpretations of the code.
4. Define the dependency / immediate-parent relation and update `initialPending` accordingly.
  - yes, do this
5. Define the consumed-fragment predicate and explicit `query'`.
  - yes, do this
6. Implement the constructor-forced subcase.
  - yes, do this. There may be some opportunity for code sharing with the selector + tester forced subcase, so factor the code accordingly
7. Implement the selector + tester forced subcase.
  - yes, do this
8. Implement the bad-set subcase.
  - yes, do this
9. Only after all three local cases are explicit, finish the `IsValidCommitment` proof.
  - yes, do this

## Things that should remain deferred until after `commit_exists`

- Generalizing the external hard/easy-direction theorem interface to arbitrary carriers.
- Any attempt to prove a more global semantic theorem about all future consequences of a current bad-set choice.
- Any optimization that removes fixed classes from `pending` before the representative-based invariant and dependency order are formalized.
