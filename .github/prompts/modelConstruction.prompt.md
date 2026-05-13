Yes — your objection is correct. The previous `step` lemma was overly generic and obscured the actual computational structure.

In a real mechanized development, (C') and (\Gamma') should usually be *computed* from ((C,\Gamma)) by a specific reduction procedure. The proof agent should not existentially guess them at each step unless nondeterminism is genuinely intended.

The real architecture is closer to this:

# Deterministic Reduction View

Define a transformation:

[
\operatorname{reduce} : (C,\Gamma) \mapsto (C',\Gamma')
]

together with a theorem:

[
\operatorname{Realizable}(C',\Gamma')
\to
\operatorname{Realizable}(C,\Gamma)
]

where ((C',\Gamma')) is *definitionally determined* by the reduction.

So the recursive procedure is:

```text
solve(C, Γ):
  if Γ = ∅:
      construct final model
  else:
      let (C', Γ') := reduce(C, Γ)
      recursively solve(C', Γ')
      transport realizability backward
```

This is much closer to how one would actually structure the proof in Lean.

---

# Better Lean Shape

Instead of:

```lean
lemma step
  (C C' : ...)
  (Γ Γ' : ...)
  :
  Realizable C' Γ' →
  Realizable C Γ
```

you want:

```lean
def reduce :
  PartialAssignment → Theory →
  PartialAssignment × Theory
```

and:

```lean
lemma reduce_sound
  (C : PartialAssignment)
  (Γ : Theory)
  :
  let (C', Γ') := reduce C Γ
  Realizable C' Γ' →
  Realizable C Γ
```

Now the proof search is canonical.

---

# Termination

This is the other major missing piece.

You need a well-founded measure that strictly decreases.

Since (\Gamma) is finite, the most obvious measure is:

[
\mu(C,\Gamma) := |\Gamma|
]

and you require:

[
|\Gamma'| < |\Gamma|
]

for every nonterminal reduction step.

This is the cleanest setup in Lean.

---

# Recommended Structure for Mechanization

## State

```lean
structure State where
  C : PartialAssignment
  Γ : Finset Sentence
```

---

## Reduction

```lean
def reduce : State → State
```

with theorem:

```lean
lemma reduce_decreases
  (s : State)
  (h : s.Γ.Nonempty)
  :
  (reduce s).Γ.card < s.Γ.card
```

and:

```lean
lemma reduce_sound
  (s : State)
  :
  Realizable (reduce s) →
  Realizable s
```

---

# Recursive Solver Pattern

Then define recursively:

```lean
def solve : ∀ s, Realizable s
```

using well-founded recursion on:

[
s.\Gamma.card
]

Pseudo-Lean:

```lean
def solve (s : State) : Realizable s :=
by
  by_cases h : s.Γ = ∅

  · -- terminal case
    exact construct_final_model s

  · -- recursive case
    let s' := reduce s

    have hdec : s'.Γ.card < s.Γ.card :=
      reduce_decreases s h

    have hs' : Realizable s' :=
      solve s'

    exact reduce_sound s hs'
```

(In actual Lean this uses `termination_by` or explicit well-founded recursion.)
