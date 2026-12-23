module
public import NTP2Resilience.Grids

/-!
# The two implications

A failure of resilience yields either arbitrarily large finite arrays for
the original formula or a family indexed by two orders. In the latter case
an obstruction to replacement would give TP₂. Iterating replacement gives
TP₂ for a single formula. Conversely, Ramsey extraction from a TP₂ array
gives a column and a row witnessing failure of resilience.
-/

open FirstOrder FirstOrder.Language Resilience
namespace NTP2Resilience.ResProof
@[expose] public section

variable {L : FirstOrder.Language.{0,0}} {T : L.Theory} {M V α β : Type}
    [L.Structure M] [L.Structure V] {k : ℕ}

/-- A failed finite consistency test is contained in an initial segment.
The existence of a common witness is a formula, so every increasing list
of that length fails the same test. -/
theorem uniformFailure {J : Type} [Finite α] (φ : L.Formula (α ⊕ β))
    {p : J → β → M} {f : ℕ → β → M} (hf : IndiscernibleOver L p f)
    {n : ℕ} (u : Fin n → ℕ) (bad : ¬∃ x, ∀ i, Holds φ x (f (u i))) :
    ∃ k, 2 ≤ k ∧ Inconsistent (Holds φ) k f := by
  obtain ⟨m,hm⟩ := finiteBound u
  let k := m + 2
  refine ⟨k,by omega,?_⟩
  intro s hs good
  obtain ⟨θ,hθ⟩ := defCommon (M := M) φ (fun i : Fin k => fun j => (i,j))
  have h := hf k Fin.val s (fun _ _ => hs.lt_iff_lt.symm) k Sum.inr θ
  have first := (hθ (Function.uncurry (f ∘ (Fin.val : Fin k → ℕ)))).mp
    (h.mpr ((hθ (Function.uncurry (f ∘ s))).mpr good))
  obtain ⟨x,hx⟩ := first
  exact bad ⟨x,fun i => hx ⟨u i,by have := hm i; omega⟩⟩

/-- Theorem 7.2, using Lemmas 7.3–7.5 and the formula in (13). -/
theorem of_ntp₂ (h : ¬TP₂ T) : Resilient T := by
  intro M α β _ _ φ e f eq he hf good n u
  by_contra failed
  obtain ⟨k,hk,bad⟩ := uniformFailure φ hf u failed
  obtain ⟨V,C,j,hj⟩ := Tower.build M
  obtain ⟨W⟩ := witness C j hj φ e f eq he hf good bad
  have hn : ¬∀ n, Extraction.Matrix (incidence V φ) k (n+1) :=
    fun hh => h (matrixTP φ hk hh)
  obtain ⟨n,no⟩ := not_forall.mp hn
  obtain ⟨A,sw,start,stop⟩ := Extraction.twoOrders Extraction.tupleRamsey
    (reservoir C φ) W (Nat.zero_lt_succ n) no
  obtain ⟨m,l,g⟩ := selectorGrid sw start (n+1) stop
    (fun m => tame (β := β) (D := Fin m) h C)
  exact noSelector (D := Fin m) (W := Fin l) h φ g

theorem finiteMatrix [Finite α] (j : M ↪ₑ[L] V) (φ : L.Formula (α ⊕ β))
    (d : ℕ → ℕ → β → M) (bad : ∀ i, Inconsistent (Holds φ) k (d i))
    (good : ∀ (p : ℕ → ℕ) (n : ℕ), ∃ x, ∀ i < n, Holds φ x (d i (p i)))
    (n : ℕ) : Extraction.Matrix (incidence V φ) k (n+1) := by
  refine ⟨fun i l => j ∘ d i l,?_,?_⟩
  · intro i u hu hc
    have hinj : Function.Injective (Fin.val ∘ u) :=
      Fin.val_injective.comp (fun {_ _} => hu _ _)
    exact inconsistentInj (bad i) _ hinj ((common j φ (fun l => d i (u l))).mp hc)
  · intro p
    let q (i : ℕ) := if h : i < n+1 then (p ⟨i,h⟩).val else 0
    obtain ⟨x,hx⟩ := good q (n+1)
    refine ⟨j ∘ x,fun i => (mapHolds j φ x (d i (p i))).mpr ?_⟩
    simpa only [q,dite_eq_left i.isLt] using hx i i.isLt

open Resilience.Extraction in
/-- The implication from resilience to NTP₂ in Theorem 7.2. -/
theorem of_resilient (h : Resilient T) : ¬TP₂ T := by
  rintro ⟨M,α,β,_,_,φ,d,k,hk,bad,good⟩
  obtain ⟨V,C,j,_⟩ := Tower.build M
  let X := lang L V β
  let R := incidence V φ
  obtain ⟨a,_,ha⟩ := (reservoir C φ).compact (Request X k)
    (fun w => w.test R) (Request.basic R)
    (fun _ p => matrixFinite (finiteMatrix j φ d bad good) p)
  let y := a ∘ cell
  have cmp {I : Type} (p q : I → Place) (eq : sameShape p q) :
      SameTupleType L (y ∘ p) (y ∘ q) := by
    intro n u ψ
    exact ha (.cmp ⟨n,ψ⟩ (p ∘ u) (q ∘ u)
      ⟨fun i l => eq.1 (u i) (u l),fun i l => eq.2 (u i) (u l)⟩)
  apply ha (.row Fin.val (fun _ _ e => Fin.ext e))
  refine h V α β φ (y ∘ onE) (y ∘ onF) rfl ?_ ?_ ?_ k Fin.val
  · intro n s t eq
    have shape : sameShape (onE ∘ s) (onE ∘ t) := by
      refine ⟨eq,fun i l => ?_⟩
      simpa [lex,onE] using eq i l
    let r : Empty ⊕ Fin n → Fin n := Sum.elim Empty.elim id
    have e (f : Fin n → ℤ) :
        Sum.elim (Empty.elim : Empty → β → V) ((y ∘ onE) ∘ f) = (y ∘ (onE ∘ f)) ∘ r := by
      funext i
      rcases i with i|i
      · exact isEmptyElim i
      · rfl
    rw [e,e]
    exact fun m u ψ => cmp _ _ shape m (r ∘ u) ψ
  · intro n s t eq
    have e (f : Fin n → ℕ) :
        Sum.elim (fun i : {i : ℤ // i ≠ 0} => (y ∘ onE) i.val) ((y ∘ onF) ∘ f) =
          y ∘ includeRest f := by
      funext i
      cases i <;> rfl
    rw [e,e]
    exact cmp _ _ (restShape eq)
  · exact fun n u => ha (.col n u)

end
end NTP2Resilience.ResProof
