import Eagerdt.Basic

namespace FirstOrder.Language

-- TODO: Add the ability to define more than one datatype. Current implementation supports only one big sum type, where every function is a constructor for that sum type.

def TermModel (G: FirstOrder.Language): G.Structure (G.GroundTerm) := {
  funMap f ts := .func f ts
  RelMap _ _ := False  -- L should be algebraic (relations are irrelevant)
}
end FirstOrder.Language

namespace QF_DT

def Selector (G: FirstOrder.Language) :=
  Σ l: ℕ, G.Functions l × Fin l

def Tester (G: FirstOrder.Language) :=
  Σ l: ℕ, G.Functions l

def Language (G: FirstOrder.Language): FirstOrder.Language := G.sum {
  Functions
    | 1 => Selector G
    | _ => PEmpty
  Relations
    | 1 => Tester G
    | _ => PEmpty
  }

-- Embed a constructor (a function symbol of G of arity n) into (Language G).Functions n
def embedConstructor {G : FirstOrder.Language} {n : ℕ} (f : G.Functions n) : (Language G).Functions n :=
  Sum.inl f

-- Embed a selector into (Language G).Functions 1
def Selector.embed {G : FirstOrder.Language} (s : Selector G) : (Language G).Functions 1 :=
  Sum.inr s

-- Embed a tester into (Language G).Relations 1
def Tester.embed {G : FirstOrder.Language} (t : Tester G) : (Language G).Relations 1 :=
  Sum.inr t

-- Canonical language homomorphism embedding G into Language G.
def lhom (G : FirstOrder.Language) : G →ᴸ Language G := {
  onFunction _ f := Sum.inl f
  onRelation _ R := Sum.inl R
}

-- Eliminate a function symbol of (Language G): it is either a constructor from G or a selector
def casesFunctions {G : FirstOrder.Language} {n : ℕ} {C : Sort*}
    (f : (Language G).Functions n)
    (onConstructor : G.Functions n → C)
    (onSelector : n = 1 → Selector G → C) : C :=
  match f with
  | .inl g => onConstructor g
  | .inr s =>
    match n, s with
    | 1, s => onSelector rfl s
    | 0, s => s.elim
    | _ + 2, s => s.elim

-- Eliminate a relation symbol of (Language G): it is either a relation from G or a tester
def casesRelations {G : FirstOrder.Language} {n : ℕ} {C : Sort*}
    (R : (Language G).Relations n)
    (onRelation : G.Relations n → C)
    (onTester : n = 1 → Tester G → C) : C :=
  match R with
  | .inl R => onRelation R
  | .inr t =>
    match n, t with
    | 1, t => onTester rfl t
    | 0, t => t.elim
    | _ + 2, t => t.elim

-- Apply a constructor: builds a ground term headed by f.
def constructorMap {G : FirstOrder.Language} {n : ℕ} (f : G.Functions n)
    (ts : Fin n → G.GroundTerm) : G.GroundTerm :=
  .func f ts

-- Apply a selector ⟨l, f, i⟩ to a ground term: if the term is headed by f (of arity l),
-- return its i-th subterm; otherwise return the term unchanged.
-- Uses classical logic since G.Functions may lack decidable equality.
open Classical in
noncomputable def selectorMap {G : FirstOrder.Language} (s : Selector G)
    (term : G.GroundTerm) : G.GroundTerm :=
  match term with
  | .var v => v.elim
  | @FirstOrder.Language.Term.func _ _ n f ts =>
      if h : n = s.1 then
        if h ▸ f = s.2.1 then ts (h.symm ▸ s.2.2) else term
      else
        term

-- A tester ⟨l, f⟩ holds of a ground term iff the term is headed by f (of arity l).
def testerMap {G : FirstOrder.Language} (tst : Tester G)
    (term : G.GroundTerm) : Prop :=
  match term with
  | .var v => v.elim
  | @FirstOrder.Language.Term.func _ _ n f _ =>
      (⟨n, f⟩ : Σ k, G.Functions k) = ⟨tst.1, tst.2⟩

noncomputable def Structure (G: FirstOrder.Language): (Language G).Structure G.GroundTerm := {
  funMap {_} f ts :=
    casesFunctions f
      (fun g => constructorMap g ts)
      (fun h s => selectorMap s (ts (h.symm ▸ (0 : Fin 1))))
  RelMap {_} R ts :=
    casesRelations R
      (fun _ => False)
      (fun h t => testerMap t (ts (h.symm ▸ (0 : Fin 1))))
}

@[simp] theorem funMap_embedConstructor {G : FirstOrder.Language} {n : ℕ} (f : G.Functions n)
    (ts : Fin n → G.GroundTerm) :
    (Structure G).funMap (embedConstructor f) ts = constructorMap f ts := rfl

@[simp] theorem funMap_embedSelector {G : FirstOrder.Language} (s : Selector G)
    (term : G.GroundTerm) :
    (Structure G).funMap s.embed (fun _ => term) = selectorMap s term := rfl

@[simp] theorem relMap_Tester.embed {G : FirstOrder.Language} (tst : Tester G)
    (term : G.GroundTerm) :
    (Structure G).RelMap (Tester.embed tst) (fun _ => term) = testerMap tst term := rfl

end QF_DT

namespace FirstOrder.Language.Structure

def containsDatatypes {G: FirstOrder.Language} {L: FirstOrder.Language} {M: Type w} (ϕ : (QF_DT.Language G) →ᴸ L) (S: L.Structure M) :=
  Nonempty ((QF_DT.Structure G) ↪[QF_DT.Language G] @FirstOrder.Language.LHom.reduct _ L ϕ _ S)

def groundTermsInEmbeddingImage
    {G: FirstOrder.Language} {L: FirstOrder.Language} {M: Type w}
    (ϕ : (QF_DT.Language G) →ᴸ L) (S: L.Structure M) :=
  ∃ e : (QF_DT.Structure G) ↪[QF_DT.Language G] @FirstOrder.Language.LHom.reduct _ L ϕ _ S,
    ∀ t : L.GroundTerm,
      ∃ g : G.GroundTerm,
        e g = @FirstOrder.Language.Term.realize L M S Empty default t

lemma groundTermsInEmbeddingImage_containsDatatypes
    {G: FirstOrder.Language} {L: FirstOrder.Language} {M: Type w}
    {ϕ : (QF_DT.Language G) →ᴸ L} {S : L.Structure M}
    (h : groundTermsInEmbeddingImage ϕ S) :
    containsDatatypes ϕ S :=
  ⟨h.choose⟩

end FirstOrder.Language.Structure
