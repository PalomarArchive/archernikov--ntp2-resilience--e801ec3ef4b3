module
public import NTP2Resilience.Formula
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
The ultrapower construction is adapted from Kueker/Saturated.lean,
*Finite multiplicity and Kueker's conjecture* (Artem Chernikov, Yatir
Halevi and Itay Kaplan, Apache-2.0). Łoś's theorem transfers a sequence
of finite grids to one infinite array.
-/

open FirstOrder FirstOrder.Language Filter
namespace NTP2Resilience
@[expose] public section

variable {L : Language.{0,0}} {M : Type} [L.Structure M] {α β : Type}
abbrev OmegaPower (M : Type) := (hyperfilter ℕ).toFilter.Product (fun _ => M)

noncomputable def diagonalEmbedding [Nonempty M] (L : Language.{0,0}) [L.Structure M] :
    M ↪ₑ[L] OmegaPower M where
  toFun x := ((fun _ : ℕ => x) : OmegaPower M)
  map_formula' := @fun _ φ x =>
    (Ultraproduct.realize_formula_cast (M := fun _ => M) (u := hyperfilter ℕ) φ
      (fun i _ => x i)).trans (eventually_const (p := φ.Realize x)
        (f := (hyperfilter ℕ).toFilter))

theorem omega_reps (p : α → OmegaPower M) :
    ∃ r : α → ℕ → M, (fun i => (r i : OmegaPower M)) = p := by
  choose r hr using fun j => Quotient.exists_rep
    (s := (hyperfilter ℕ).toFilter.productSetoid (fun _ => M)) (p j)
  exact ⟨r,funext hr⟩

theorem omega_los [Nonempty M] (φ : L.Formula (α ⊕ β))
    (p : α → ℕ → M) (b : β → ℕ → M) :
    φ.Realize (M := OmegaPower M)
        (Sum.elim (fun j => (p j : OmegaPower M)) (fun j => (b j : OmegaPower M))) ↔
      ∀ᶠ i in (hyperfilter ℕ).toFilter,
        φ.Realize (Sum.elim (fun j => p j i) (fun j => b j i)) := by
  have he : Sum.elim (γ := OmegaPower M) (fun j => (p j : OmegaPower M)) (fun j => (b j : OmegaPower M))
      = fun j => ((Sum.elim p b j : ℕ → M) : OmegaPower M) := by
    funext j
    cases j <;> rfl
  have he' (i : ℕ) : (fun j => Sum.elim p b j i) =
      Sum.elim (fun j => p j i) (fun j => b j i) := by
    funext j
    cases j <;> rfl
  rw [he]
  have h := Ultraproduct.realize_formula_cast (M := fun _ => M)
    (u := hyperfilter ℕ) φ (Sum.elim p b)
  simp only [he'] at h
  exact h

theorem power_model (T : L.Theory) [Nonempty M] [h : M ⊨ T] : OmegaPower M ⊨ T :=
  ((diagonalEmbedding L (M := M)).theory_model_iff T).mp h

theorem omega_holds [Nonempty M] (φ : L.Formula (α ⊕ β))
    (a : ℕ → α → M) (b : ℕ → β → M) :
    Holds (M := OmegaPower M) φ (fun j => ((fun i => a i j) : OmegaPower M))
      (fun j => ((fun i => b i j) : OmegaPower M)) ↔
      ∀ᶠ i in (hyperfilter ℕ).toFilter, Holds φ (a i) (b i) :=
  omega_los φ (fun j i => a i j) (fun j i => b i j)

end
end NTP2Resilience
