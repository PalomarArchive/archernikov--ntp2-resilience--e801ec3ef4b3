module

public import Mathlib.ModelTheory.Satisfiability

/-!
# NTP₂ and resilience

A tuple of shape α in a model M is a function α → M. We test consistency
on finite subsets, both for the transversals of an array and for the two
sequences in the definition of resilience. A different common witness may
be used for each finite subset.
-/

open FirstOrder FirstOrder.Language

namespace NTP2Resilience
@[expose] public section

variable {L : Language.{0,0}} {X Y : Type}

/-- Evaluation on an object tuple and a parameter tuple. -/
def Holds {α β M : Type} [L.Structure M] (φ : L.Formula (α ⊕ β))
    (x : α → M) (y : β → M) : Prop :=
  φ.Realize (Sum.elim x y)

/-- No increasing selection of k distinct positions has a common witness. -/
def Inconsistent (R : X → Y → Prop) (k : ℕ) (d : ℕ → Y) : Prop :=
  ∀ f : Fin k → ℕ, StrictMono f → ¬ ∃ x, ∀ j, R x (d (f j))

/-- The second tree property. The same formula and inconsistency bound
are used in all rows. -/
def TP₂ (T : L.Theory) : Prop :=
  ∃ (M : T.ModelType.{0,0,0}) (α β : Type) (_ : Finite α) (_ : Finite β)
    (φ : L.Formula (α ⊕ β)) (d : ℕ → ℕ → β → M) (k : ℕ),
    2 ≤ k ∧ (∀ i, Inconsistent (Holds φ) k (d i)) ∧
      ∀ (f : ℕ → ℕ) (n : ℕ), ∃ x, ∀ i < n, Holds φ x (d i (f i))

/-- Every finite list of entries satisfies the same parameter-free formulas. -/
def SameTupleType (L : Language.{0,0}) {I β M : Type} [L.Structure M]
    (a b : I → β → M) : Prop :=
  ∀ (n : ℕ) (u : Fin n → I) (φ : L.Formula (Fin n × β)),
    φ.Realize (fun t => a (u t.1) t.2) ↔ φ.Realize (fun t => b (u t.1) t.2)

/-- Indiscernibility over the entries of the tuple list p. Index maps may
repeat positions, provided their equality and order patterns coincide. -/
def IndiscernibleOver (L : Language.{0,0}) {I J β M : Type} [LT I] [L.Structure M]
    (p : J → β → M) (a : I → β → M) : Prop :=
  ∀ (n : ℕ) (s t : Fin n → I), (∀ i j, s i < s j ↔ t i < t j) →
    SameTupleType L (Sum.elim p (a ∘ s)) (Sum.elim p (a ∘ t))

/-- Definition 7.1. If the two indiscernible sequences meet at index zero
and f is indiscernible over the rest of e, consistency along e implies
consistency along f. Both consistencies are tested on arbitrary finite lists. -/
def Resilient (T : L.Theory) : Prop :=
  ∀ (M : T.ModelType.{0,0,0}) (α β : Type) [Finite α] [Finite β]
    (φ : L.Formula (α ⊕ β)) (e : ℤ → β → M) (f : ℕ → β → M),
    f 0 = e 0 →
    IndiscernibleOver L (Empty.elim : Empty → β → M) e →
    IndiscernibleOver L (fun i : {i : ℤ // i ≠ 0} => e i.val) f →
    (∀ (n : ℕ) (u : Fin n → ℤ), ∃ x, ∀ i, Holds φ x (e (u i))) →
    ∀ (n : ℕ) (u : Fin n → ℕ), ∃ x, ∀ i, Holds φ x (f (u i))

/-- Theorem 7.2 of *Simplicity and cuts in indiscernible sequences*.
A theory is NTP₂ if and only if it is resilient. -/
theorem ntp2_iff_resilient (T : L.Theory) : ¬ TP₂ T ↔ Resilient T := by
  sorry

end
end NTP2Resilience
