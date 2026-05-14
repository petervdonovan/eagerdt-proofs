For context, see also:

- .github/prompts/plan-commitExists.prompt.md
- .github/prompts/plan-modelConstruction.prompt.md
- Eagerdt/R5to6_EmbeddingElim.lean
- Eagerdt/Main.lean

## Purpose of this prompt

This prompt is a continuation plan for the current refactor in which
Eagerdt/R5to6_EmbeddingElim.lean becomes the main implementation surface for
the combined rewrite and its hard-direction model construction, rather than
leaving the logic spread across several older files.

This is not a fresh design from scratch. It should be read as a
"continue from the current midpoint" prompt.

The most important facts about the current state are:

- `lake env lean Eagerdt/R5to6_EmbeddingElim.lean` is currently green except
  for the single intended `sorry` in `ModelConstruction.commit_exists`.
- The file already contains local namespaces `R5A_ConstructorElim` and
  `R6_1_6_2_TesterElim`, so part of the old pipeline has already been copied
  into the new file.
- The hard-direction interface has already been refactored to thread witness
  facts through `commit_exists`, `commitForHead`, `reduce`, `solve`, and the
  hard theorem.
- The state invariant has already been rewritten in terms of witness classes
  rather than literal constant membership.
- The file already has the following pieces of the new architecture:
  - `sameClass_w`
  - `activeWitnessTester`
  - `exactlyOneTesterTrue_in_witness`
  - `ConsumedByHead` and `residualQuery`
  - `parentClasses`
  - `dependsOn`
  - `isFullyForced`
  - `forcedHeadTerm`

This prompt therefore focuses on how to finish the task from that state and
how to complete the refactor cleanly.

## What the refactor should and should not claim right now

Do not overstate what `R5to6_EmbeddingElim.lean` replaces today.

At the moment, the clearest replacement targets are the parts of the pipeline
whose logic now lives directly in `R5to6_EmbeddingElim.lean`, especially:

- `Eagerdt/R5A_ConstructorElim.lean`
- `Eagerdt/R6_1_R6_2_TesterElim.lean`

Possibly later, after theorem parity is explicit, the new file may absorb or
subsume parts of the downstream bridge through:

- `Eagerdt/R6_2_2_Reduct.lean`
- `Eagerdt/R6_3_Acyclicality.lean`

But do not delete or bypass those files merely because the long-term intent is
consolidation. The right order is:

1. Finish the local hard-direction algorithm in `R5to6_EmbeddingElim.lean`.
2. Reach theorem parity at the boundaries actually used by `Main.lean`.
3. Update call sites and imports.
4. Only then decide which legacy files become wrappers, compatibility shims,
   or true deletion candidates.

In particular, `Main.lean` still imports the old pipeline pieces. That is not
yet a bug; it is simply the current integration boundary.

## The real remaining problem

The only real blocker in the new file is not "write some code in
`commit_exists`" in the abstract. The blocker is that the current refactor has
introduced the right local concepts, but the topological-order layer is still
missing.

More concretely, the remaining work splits into three tightly coupled pieces:

1. Finish the witness-guided dependency layer so that `initialPending` is a
   reverse topological ordering of witness classes.
2. Use that ordering to justify the fully-forced branch of `commit_exists`
   via the already-defined `isFullyForced` and `forcedHeadTerm`.
3. Only then do the genuinely new bad-set branch for partially free heads.

The old plan already identified these pieces, but this prompt elaborates how
they fit together in the current refactor.

## Current definitions that should be preserved

The following are the right abstractions and should remain the core surface.

### Witness classes

- `sameClass_w struct_w c d`
- `sameClass_w_refl`, `sameClass_w_symm`, `sameClass_w_trans`
- the class-based invariant clauses already threaded through `Invariant` and
  `IsValidCommitment`

Do not go back to literal-membership reasoning on constants.

### Witness-guided tester / constructor skeleton

- `activeWitnessTester`
- `exactlyOneTesterTrue_in_witness`

The constructor skeleton for a class is the constructor symbol and arity coming
from `activeWitnessTester`. That is already the right representation.

### Parent map and dependency relation

- `IsConstructorEqInClass`
- `IsSelectorEqInClass`
- `parentClasses`
- `dependsOn`

These should remain independent of `State`, `pending`, and the partial
assignment `C`. Dependency is a property of `(Γ, struct_w, ϕ)` alone.

### Unified forced-head path

- `isFullyForced`
- `chosenParent`
- `chosenParentPair`
- `forcedHeadTerm`
- `forcedHeadTerm_eq_of_class_aligned`

This is the right code-sharing surface between the old Step 6 and Step 7.
There should not be two separate head-term builders.

### Explicit residual query surface

- `ConsumedByHead`
- `residualQuery`

These are state-relative and should stay that way. They are not the dependency
relation. They are the explicit residualization mechanism used by one step of
the algorithm.

## Missing bridge: from dependency to ready head

The missing bridge is not another ad hoc case split. It is the theorem that a
reverse topological pending list makes the head ready.

The desired shape is:

- `dependsOn Γ struct_w ϕ b a` means the class of `a` needs the class of `b`
  to determine some constructor position.
- If `pending = r :: rs` is a reverse topological order of the relevant
  witness classes, then no class represented in `rs` can satisfy
  `dependsOn Γ struct_w ϕ b r`.
- Therefore every class that `r` depends on is already fixed.
- Therefore `isFullyForced Γ struct_w ϕ s r` holds whenever every constructor
  position of `r` is query-forced.

This is the exact point of the topological sort. Without it, `forcedHeadTerm`
has no proof that its chosen parents are already committed.

## Detailed remaining work

### 1. Finish the dependency / topological-order layer

This is the current highest-value next step.

#### 1a. Add the class-uniqueness facts per forced position

The present `parentClasses Γ struct_w ϕ a i` is intentionally set-valued.
That is fine, but the next proofs need a uniqueness statement of the form:

- if `b₁ ∈ parentClasses Γ struct_w ϕ a i` and
  `b₂ ∈ parentClasses Γ struct_w ϕ a i`,
  then `sameClass_w struct_w b₁ b₂`

This should be proved from `hw_sat`, not baked into the definition of
`parentClasses`.

Reason:

- different sentences can witness membership in `parentClasses`
- but the witness model satisfies all of them
- the i-th position of the active witness constructor of [a] has a unique
  value in the witness model
- so all such witnesses must lie in the same witness class

This is the exact semantic fact needed to make `forcedHeadTerm` canonical.

The likely implementation path is:

1. prove sentence-level lemmas saying constructor-eq evidence and selector-eq
   evidence for the same position both evaluate in the witness to the same
   i-th child of the active constructor of [a]
2. conclude same-class uniqueness of all members of `parentClasses ... a i`

#### 1b. Derive an edge-to-selector-step theorem

To prove acyclicity, do not reason about `dependsOn` abstractly. Prove a
bridge theorem from one dependency edge to one valid selector step in the
witness.

Desired theorem shape:

- if `dependsOn Γ struct_w ϕ b a`,
  then there exists a selector `sel` such that:
  - `sel` is a valid selector for the active witness tester of [a]
  - applying `sel` to the witness value of [a] yields the witness value of [b]

This theorem is where the constructor-eq and selector-eq subcases are both
consumed by the same abstraction.

#### 1c. Prove acyclicity of `dependsOn` from `hw_acyc`

Once a single edge gives a valid selector step, a dependency cycle gives a
nonempty selector chain from the witness value of [a] back to itself.

That contradicts:

- `Freeness.infinitelyAcyclic ϕ.anf struct_w`

Important:

- the primitive relation should stay `dependsOn`
- selector chains should appear only in the proof of acyclicity and the
  topological-order theorem

Do not redefine dependency in terms of selector chains.

#### 1d. Refactor `initialPending` around a reverse topological order

The current `initialPending` is only a covering list. That is not enough.

Refactor it so it chooses a list of class representatives together with the
following specifications:

- coverage: every relevant mentioned witness class appears
- no duplicate witness classes
- topological order: if `pending = r :: rs`, then for every representative
  `b ∈ rs`, `¬ dependsOn Γ struct_w ϕ b r`

For the first pass, it is acceptable that:

- the existence of the list is proved noncomputably from finite acyclic graph
  machinery
- `initialPending` remains a noncomputable choice

The crucial point is not computability. The crucial point is that the chosen
list carries the exact readiness spec that `reduce` needs.

#### 1e. Strengthen the initial-state spec accordingly

`initialState_invariant` currently proves only the already-threaded semantic
invariant. It now also needs the topological readiness ingredient, either:

- by strengthening `Invariant`, or
- by introducing a separate pending-order predicate threaded beside it

Prefer not to overload `Invariant` too aggressively if that makes `reduce` and
`commitForHead_spec` unreadable. A separate predicate such as
`PendingReady Γ struct_w ϕ s` is acceptable if it keeps the theorem statements
clear.

The head-readiness statement should be local and direct:

- if `s.pending = r :: rs`, then every query-forced parent class of [r] is
  already fixed by `s.C`

That is the exact theorem needed to turn `parentClasses` into
`isFullyForced`.

### 2. Finish the fully-forced branch of `commit_exists`

Once the topological-order layer exists, the old Step 6 and Step 7 collapse
into a single branch.

The code path should be:

1. Assume head `c` with `s.pending = c :: cs`.
2. Use head readiness to prove `isFullyForced Γ struct_w ϕ s c`.
3. Define the head value as `forcedHeadTerm`.
4. Commit the entire witness class of `c` to that one ground term.
5. Set `query' := residualQuery struct_w s c`.

There should not be separate constructor-forced and selector-forced commit
code after this point.

#### 2a. Factor out classwise commitment once

Do not rebuild the list of new commitments in each case.

Define a single helper of the form:

- `commitsForClass struct_w t c : PartialAssignment`

whose intended contents are:

- all constants `d : L.Anf.Functions 0` with `sameClass_w struct_w d c`
- each paired with the same ground term `t`

This helper is needed in both the fully-forced branch and the partially-free
branch.

Since `[Finite (L.Anf.Functions 0)]` is available through the existing typeclass
assumptions on `G.Functions 0`, it is acceptable to define this list
noncomputably by enumerating all constants and filtering by `sameClass_w`.

Once this helper exists, prove generic lemmas:

- every committed constant is same-class to `c`
- every constant same-class to `c` appears in `commitsForClass ... c`
- all pairs in `commitsForClass` have the same ground term
- `commitsForClass` is functional by construction

These lemmas should be reused in both branches.

#### 2b. Prove consumed sentences are satisfied by the forced head value

This is the main semantic theorem of the fully-forced branch.

Desired form:

- if `γ ∈ s.query` and `ConsumedByHead struct_w s c γ`
- and the post-state extends `s.C` by `commitsForClass struct_w (forcedHeadTerm h) c`
- then every realizing structure of the post-state satisfies `γ`

The proof should go sentence-by-sentence, not globally.

Use:

- the post-state commitments for the newly fixed head class
- the old commitments for already-fixed classes
- `forcedHeadTerm_eq_of_class_aligned`
- the position-class uniqueness lemmas from `hw_sat`

The output should be a local theorem reusable in backward soundness.

#### 2c. Reuse the same branch for old Step 6 and old Step 7

The branch should not inspect whether the original forcing evidence came from:

- a constructor equation, or
- selector equations under the active tester

That distinction has already been abstracted away by `parentClasses` and
`isFullyForced`.

If the implementation still branches on those two cases at the top level, the
abstraction has not been used correctly.

### 3. Finish the partially-free branch

After the shared fully-forced branch exists, the only remaining interesting
branch is the genuinely partial one.

#### 3a. Define forced and free positions relative to the head class

Use the active witness constructor of `c`.

For each position `i`, classify it as:

- fixed-forced: there is a parent class in `parentClasses Γ struct_w ϕ c i`
  and that class is already fixed by `s.C`
- currently free: there is no such already-fixed parent class

Under the eventual topological invariant, a position should not be forced by a
still-pending parent class. So in the well-ordered setting the only truly open
positions are the genuinely free ones.

#### 3b. Reuse the same head-template helper as in the fully-forced branch

Do not define a second head-term builder. Instead define a more general helper
that takes:

- fixed position values from `chosenParentPair`
- arbitrary values for free positions

Then:

- the fully-forced branch is the special case with no free positions
- the partial branch is the special case with at least one free position

#### 3c. Define the bad set in classwise terms

The bad set should be:

- the set of ground terms already used for witness classes that are fixed and
  witness-distinct from the current head class

This should be expressed through the current `s.C` plus the invariant clause
that committed equalities match `sameClass_w` exactly.

Do not define the bad set globally over all possible future conflicts. Keep it
local to the current step.

#### 3d. Prove the bad set is finite

This should be easy once it is defined via committed values of `s.C`.

There is no need for a sophisticated finiteness argument here.

#### 3e. Handle the uniquely-determined special case locally

If the current constraints determine the head value uniquely, prove that this
unique value is not in the bad set.

This should follow from the invariant that committed classes have so far been
identified exactly as in the witness model.

Do not turn this into a separate global theorem. Keep it local to the branch.

#### 3f. Use infinitude only in the genuinely free case

If there is at least one truly free parameter, then there are infinitely many
admissible values and only finitely many bad ones.

Use `[Infinite G.GroundTerm]` exactly there.

### 4. Close `commit_exists`

Only after the two local branches are explicit should the full
`IsValidCommitment` proof be finished.

The right order of obligations remains:

1. backward soundness
2. residual query coverage on the tail
3. functionality of `post.C`
4. no-image preservation
5. classwise commitment preservation
6. committed-unification exactness preservation

Do not try to prove a giant all-at-once theorem first.

Instead, prove the reusable local lemmas below and then assemble them.

#### 4a. Query decomposition lemma

Prove a clean theorem of the shape:

- `s.query = residualQuery struct_w s c ∪ dischargedFragment`

where `dischargedFragment` is exactly the set of sentences consumed by the head.

This is the bridge between the explicit residual query and backward soundness.

#### 4b. Consumed-fragment satisfaction theorem

Prove that any post-state realizing structure satisfies every sentence in the
discharged fragment.

This is the real semantic heart of the step.

#### 4c. Tail-coverage theorem

Prove that every sentence left in `residualQuery struct_w s c` still mentions a
class represented in `cs`.

This is exactly where the representative-based invariant is needed.

### 5. Integrate the consolidation into `Main.lean`

Once `R5to6_EmbeddingElim.lean` reaches theorem parity for the portion of the
pipeline it is supposed to replace, update `Main.lean` in phases.

Recommended sequence:

1. Add `import Eagerdt.R5to6_EmbeddingElim` alongside the old imports.
2. Introduce a local alias or bridge theorem in `Main.lean` that uses the new
   file without deleting the old path yet.
3. Replace the old chain only when the rewritten theorem statements line up.
4. After the new file carries the relevant proof obligations end-to-end,
   decide whether old files become:
   - wrappers that re-export theorems from `R5to6_EmbeddingElim`, or
   - true deletion candidates

Do not force the legacy-file cleanup before the mathematical interface is
stable.

## Practical guidance for whoever continues the implementation

### Keep the following engineering discipline

- Prefer adding small reusable helpers over expanding `commit_exists` directly.
- Keep all state-independent witness facts above the `ModelConstruction`
  namespace boundary when possible.
- Keep state-relative facts inside `ModelConstruction`.
- Reuse `parentClasses` and `forcedHeadTerm`; do not rebuild the old case split
  in new names.
- Avoid broad theorem-interface churn unless it is needed by the next proof.

### Things that should remain deferred

- deleting legacy files
- broad cleanup of theorem names
- generalizing theorem statements beyond what the current call sites need
- optimizing away noncomputable choices
- replacing the entire old pipeline in `Main.lean` before theorem parity is
  explicit

## Recommended implementation order from the current state

1. Add per-position parent-class uniqueness from `hw_sat`.
2. Prove edge-to-selector-step and then dependency acyclicity from `hw_acyc`.
3. Refactor `initialPending` into a reverse topological choice and add the
   readiness spec.
4. Add `commitsForClass` plus its generic lemmas.
5. Finish the shared fully-forced branch of `commit_exists` using
   `isFullyForced` and `forcedHeadTerm`.
6. Finish the partially-free branch using the bad-set argument.
7. Close the four `IsValidCommitment` obligations in order.
8. Only then update `Main.lean` and decide what old files the new file truly
   replaces.

## Short version

The next missing proof is not really "Step 6" or "Step 7" anymore.

The next missing proof is:

- prove dependency acyclicity
- choose a topological `initialPending`
- derive head readiness

After that, the old Step 6 and Step 7 are one branch, not two, because the
shared abstraction is already present in the code.
