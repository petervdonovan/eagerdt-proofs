For context, see also: .github/prompts/modelConstruction.prompt.md

- Keep the hypothesis `Anf.isAnfShapedTheory Γ` so every residual sentence has a simple ANF form and `reduce` only has to reason about simple local constraints.
- Add the simplifying hypothesis that once the interpretations of all ANF constant symbols are fixed, and we assume an embedding from the intended QF_DT model associated with `G`, this is enough to determine the interpretations of all relevant symbols coming from the QF_DT language (constructors, testers, selectors) inside the target structure. This is acceptable for a first formalization pass and can be weakened later.
  - in other words, every symbol is either a constant (L.Anf.Functions 0) or is in the image of ϕ.anf
- Use a deterministic state-and-reduction view:
  `State := { C : PartialAssignment, Γ : residual query, pending : list of non-fixed witness-equivalence classes }`.
  The point of `reduce` is to move information from `Γ` into `C` until the residual query is empty.
- `PartialAssignment` can be implemented concretely as a finite list or finite set of pairs `(c, t)` with `c : L.Anf.Functions 0` and `t : G.GroundTerm`, since the target structure is being built over the universe `G.GroundTerm`. It is fine if `C` is redundant, i.e. if several pairs in `C` represent constants from the same witness-equivalence class.
- The main recursive proof object should be phrased directly in terms of the reverse direction of the equisatisfiability statement in `R5to6_EmbeddingElim.lean`, i.e. in terms of existence of a suitable model/structure, not via an abstract predicate named `Realizable` unless that predicate is simply shorthand for this satisfiability statement.
- Concretely, the satisfiability predicate for a state should be: there exists a structure over the universe `G.GroundTerm` such that for every pair `(c, t)` in the partial assignment, the structure interprets the ANF constant symbol `c` as the ground term `t`, the structure is a model of the residual query `Γ`, and the structure admits the intended embedding of the QF_DT model associated with `G`.
- Recurse on the list (or finite set) of non-fixed equivalence classes computed up front from equality in the witness model. This is the main termination measure.
- Maintain the invariant that the residual query and the pending non-fixed equivalence classes stay tied together: when the pending list is exhausted, one must be able to prove that no query sentences remain.
- More concretely, every sentence still present in the residual query should mention at least one equivalence class still present in `pending`.
- The base case is therefore: the pending non-fixed equivalence classes are exhausted, and by the maintained invariant this implies that the residual query is empty. At that point the remaining partial assignment contains all committed information needed for the final QF_DT-model construction.
- The soundness direction should still be described carefully. The recursive call eventually yields existence of a model for the reduced state, and `reduce_sound` transports that fact backward to existence of a model for the pre-reduction state. It is fine to implement this as recursion plus a termination proof rather than spelling it out as explicit induction.
- Equality classes and forcing closures should be used only to justify that one call to `reduce` can safely consume a whole fragment of the residual query. They are auxiliary proof structure, not the main recursion measure.
- The residual query `Γ` consists of whole sentences, as usual. As information is moved into `C`, any sentence already discharged by the current partial assignment ceases to be represented in `Γ`.
- The reduction step should still choose a constant or local fragment canonically from the residual query. If the chosen constant is constructor-forced, extend `C` in the obvious way and remove the corresponding sentence-fragment from `Γ`.
- If the chosen constant is only involved through selector information, use the tester facts from the rewritten theory to identify the active constructor. If the tester facts say the selector applications are valid, then each such selector application determines one argument of the constructor from which the chosen constant is built. If the collection of all valid selector applications fully determines that constructor term, move that information from `Γ` into `C` and remove the corresponding fragment from `Γ`.
- The difficult case is when choosing a value is only partially witness-guided. In that case, the key observation is that it is enough to avoid immediately unifying two equivalence classes that are not unified in the witness model on which the construction is based. If the current choice does not introduce such a new bad unification, then nothing depending on the chosen class will later be transitively forced to collide with a class it should remain distinct from.
- The cleanest way to organize this is still to use the witness model to fix the constructor/tester skeleton of the consumed fragment, and to isolate the genuinely arbitrary part as a finite family of free parameters. The current equivalence class is determined by such a finite tuple of unconstrained parameters to its constructor, so choosing the class value and choosing that finite parameter tuple are equivalent viewpoints. The bad-set argument should therefore be stated relative to the witness in whichever of these equivalent formulations is most convenient: define a finite set of forbidden terms for the current non-forced constant, or equivalently a finite set of forbidden parameter tuples, where a choice is forbidden exactly when it would immediately identify two classes that are distinct in the witness but should remain distinct in the intended QF_DT model.
- Because the residual query and the consumed fragment are finite, there are only finitely many such forbidden immediate identifications to exclude at each step. Since the Herbrand universe is infinite, there exists a choice outside that finite forbidden set. This is the precise reason the arbitrary-choice subcase should go through.
- It may be unnecessary to isolate a separate explicit lemma about all future consequences of the current bad-set choice. It may be easier to reason locally at each step: prove that the current reduction does not introduce a witness-bad immediate unification, and then re-run the same local argument when future steps are reached.
- State the soundness theorem in operational form for the concrete satisfiability statement used in the reverse direction of equisatisfiability:
  let `s' := reduce s`; if there exists a suitable model for `s'`, then there exists a suitable model for `s`.
  This is the theorem used at each recursive return.
- State the decrease theorem in terms of the pending non-fixed equivalence classes:
  if the pending list is nonempty, then `reduce` strictly shortens it.
- Also maintain the invariant that if there is no unfixed equivalence class left in the pending list, then no residual query sentence remains.
- The recursive solver pattern is therefore:
  if the pending list is empty, use the invariant to conclude that `Γ = ∅` and construct the final model;
  otherwise, recurse on `reduce s`, obtain existence of a suitable model for the reduced state, and transport it backward using `reduce_sound`.

### Construction of pending list and its invariants

- For proof engineering, prefer an operational `pending : List ClassRep` rather than recursing directly on a finite set. The semantic object can still be the finite set of non-fixed witness-equivalence classes, but `initialPending` should be chosen as a list enumerating that set in a dependency-respecting order.
- More concretely: define a witness-level dependency relation on non-fixed congruence classes. Intuitively, class `A` depends on class `B` if the local fragment that will eventually discharge `A` can require information from `B` in order to commit a value for `A`. In the first formalization pass this relation should be generated only from the local constructor / selector / tester skeleton that `reduce` actually uses, not from arbitrary global consequences.
- Use the witness model together with `Freeness.infinitelyAcyclic` to prove that this dependency relation is acyclic on the finite set of non-fixed classes relevant to the query. The point is that any genuine dependency cycle would induce a selector cycle in the witness, contradicting acyclicity.
- Choose `initialPending` as a reverse topological ordering of that finite acyclic dependency graph. Then `reduce` can always consume the head of the list, because the head is guaranteed not to depend on any later still-pending class.
- It is acceptable to keep the graph-theoretic existence proof abstract at first: define the dependency relation, state that a topological ordering exists for the finite acyclic graph of pending classes, and package `initialPending` as a noncomputable choice of such an ordering.

- The pending-list invariants should include at least the following.
- Coverage / exactness: the classes represented by the elements of `pending` are exactly the non-fixed witness-equivalence classes that have not yet been discharged into `C`.
- No duplication: `pending` contains at most one representative of each witness-equivalence class.
- Readiness of the head: if `pending = c :: cs`, then the class represented by `c` does not depend on any class still represented in `cs`.
- Tail preservation: the tail `cs` is itself again in the same dependency-respecting order, so after removing the head the ordering invariant persists without recomputing a new sort.
- Query coverage: every sentence still in the residual query mentions at least one class still represented in `pending`. Equivalently, no residual sentence is allowed to depend only on already-processed classes.
- Fixed-class exclusion: classes already forced by the witness / embedding data and requiring no arbitrary choice need not appear in `pending`; if they are omitted, that omission should be recorded explicitly in the statement of the coverage invariant.

- With these invariants in place, the intended recursion is: inspect the head class of `pending`, consume in one step the entire local fragment of the residual query attached to that class, append the resulting commitments to `C`, drop the head from `pending`, and use the head-readiness plus query-coverage invariants to prove both soundness and strict decrease.
- Do not introduce a separate semantic/operational split unless a later proof actually needs it; for the first pass, the proof should work directly with the single operational `pending` list and its invariants.

### R5to6_EmbeddingElim.equisatisfiability may assume an isomorphism between the intended model and a certain reduct

- Refactor the statement of `R5to6_EmbeddingElim.equisatisfiability` so the input-side witness does **not** fix the carrier to `G.GroundTerm`. Instead quantify over an arbitrary carrier `M` and an `L.Anf.Structure M`, together with the assumption that the intended QF_DT term model embeds into `ϕ.anf.reduct M` and is surjective onto all elements denoted by `L`-ground terms.
- Concretely, replace the current input-side `containsDatatypes`/`groundTermsInEmbeddingImage` witness over `G.GroundTerm` by the same predicate over an arbitrary `M`. Because the input theory is quantifier-free, only ground-term denotable elements matter; there is no need to control arbitrary "unspeakable" junk outside that image.
- Keep the hard-direction model construction exactly where it is: it may still build the output model on the concrete carrier `G.GroundTerm`. The theorem statement should become more general, but the recursive `State` / `PartialAssignment` / `solve` machinery may remain specialized to `G.GroundTerm`.
- In the easy direction, stop using definitional equality of carriers. Whenever a proof step previously used that an element literally *is* a ground term, replace it by: pick its preimage under the assumed embedding/isomorphism, do the argument in `QF_DT.Structure G`, and transport the result back across the embedding.
- In particular, the proofs of the added rewrite axioms should be organized through the embedding witness:
  - tester exclusivity: transport the interpretation of each mentioned ANF constant to its ground-term preimage and use the canonical `testerMap` behavior there;
  - constants axioms: reduce `tester_f(c) ↔ c = f` to the corresponding statement about the chosen preimage in `QF_DT.Structure G)`;
  - acyclicity: follow selector chains by pulling each step back through the embedding to a canonical selector chain on ground terms.
- Since `Γ` is quantifier-free, transport of satisfaction should only require preservation of realizations of ground terms and atomic formulas built from them. No separate treatment of arbitrary carrier elements is needed.
- The implementation split should therefore be:
  - external theorem interface: arbitrary carrier plus embedding/isomorphism hypothesis;
  - internal hard-direction construction: still produce a concrete model on `G.GroundTerm`;
  - bridging lemmas: show how ground-term realizations, tester facts, selector applications, and equalities transport along the embedding.
- If useful for proof engineering, package the transport facts into small lemmas first, for example: realization of a QF_DT ground term commutes with the embedding, tester truth is preserved/reflected on embedded ground terms, selector application commutes with the embedding on valid tester branches, and every denotation of an ANF constant has a chosen ground-term preimage.

### Remaining tasks for commit_exists sorry

- Improve definition and specification of initialPending to thread through the invariants. See section "### Construction of pending list and its invariants" for details: I do not think the spec described there has been completed and I do not thing commit_exists has access to the appropriate sortedness invariants. We will probably need to show that if a conflict is introduced, it will be introduced in one of the immediate parent equivalence classes.
  * (I don't think the predicate of being a parent equivalance class has even been defined yet, by the way. An equivalence class has an associated constructor based on the tester that is true in the witness model (there must be exactly one) and an associated tuple of inputs to the constructor that are other equivalence classes of constants and potentially also some unspecified inputs to the constructor. An equivalence class A is a parent of another equivalence class B if the other equivalence class B is an element of A's associated tuple of inputs)
* show the "bad set" is finite
* choose the value assigned to the equivalence class using the constraints imposed by which tester is true and the fixed elements of the associated tuple of inputs to the current equivalence class and the "bad set", and the fact that the "bad set" is finite. This will probably involve separate cases depending on when the value you can choose is uniquely determined
  * If it is uniquely determined, you must show that the uniquely determined value is not in the bad set
  * Otherwise, you will have infinite options to choose from and a finite bad set and you can move forward using Classical.choice.
* construct an explicit query' by showing that the sentences that mention only the equivalence class you just fixed and possibly the ones that were already fixed must now be satisfied and therefore safe to remove from the query while preserving `(post.Realizable ϕ → s.Realizable ϕ)`
* the other invariants in IsValidCommitment should be straightforward to show
