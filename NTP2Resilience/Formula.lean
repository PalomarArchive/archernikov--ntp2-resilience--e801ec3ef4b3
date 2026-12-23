module

public import NTP2Resilience.Statement
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
Elementary operations on definable predicates, keeping the coordinates
of the variables explicit. No parameters are implicit in Def or Fam.
-/
open FirstOrder FirstOrder.Language
namespace NTP2Resilience
@[expose] public section

variable {L : Language.{0,0}} {M : Type} [L.Structure M] {ι α β γ : Type}

def Def (L : Language.{0,0}) {M ι : Type} [L.Structure M] (P : (ι → M) → Prop) : Prop :=
  ∃ φ : L.Formula ι, ∀ v, φ.Realize v ↔ P v

def Fam (L : Language.{0,0}) {M α β : Type} [L.Structure M]
    (R : (α → M) → (β → M) → Prop) : Prop :=
  ∃ φ : L.Formula (α ⊕ β), ∀ a b, Holds φ a b ↔ R a b

variable {P Q : (ι → M) → Prop} {R : (α → M) → (β → M) → Prop}

theorem Fam.holds (φ : L.Formula (α ⊕ β)) : Fam L (Holds (M := M) φ) :=
  ⟨φ, fun _ _ => Iff.rfl⟩

theorem Fam.app (h : Fam L R) (a : α → ι) (b : β → ι) :
    Def L (fun v => R (v ∘ a) (v ∘ b)) := by
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ.relabel (Sum.elim a b), fun v => Formula.realize_relabel.trans ?_⟩
  rw [show v ∘ Sum.elim a b = Sum.elim (v ∘ a) (v ∘ b) from
    funext fun i => by cases i <;> rfl]
  exact hφ _ _

theorem Fam.mk (h : Def L (fun v : α ⊕ β → M => R (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Fam L R := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ, fun a b => hφ (Sum.elim a b)⟩

theorem Def.congr (h : Def L P) (e : ∀ v, P v ↔ Q v) : Def L Q := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ, fun v => (hφ v).trans (e v)⟩

theorem Def.comp (h : Def L P) (f : ι → γ) :
    Def L (fun v => P (v ∘ f)) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ.relabel f, fun v => Formula.realize_relabel.trans (hφ _)⟩

theorem Def.const (L : Language.{0,0}) [L.Structure M] (p : Prop) :
    Def L (fun _ : ι → M => p) := by
  by_cases h : p
  · exact ⟨⊤, fun _ => Formula.realize_top.trans (iff_true_intro h).symm⟩
  · exact ⟨⊥, fun _ => Formula.realize_bot.trans (iff_false_intro h).symm⟩

theorem Def.not (h : Def L P) : Def L (fun v => ¬ P v) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ.not, fun v => Formula.realize_not.trans (not_congr (hφ v))⟩

theorem Def.and (h : Def L P) (g : Def L Q) : Def L (fun v => P v ∧ Q v) := by
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨ψ,hψ⟩ := g
  exact ⟨φ ⊓ ψ, fun v => Formula.realize_inf.trans (and_congr (hφ v) (hψ v))⟩

theorem Def.imp (h : Def L P) (g : Def L Q) : Def L (fun v => P v → Q v) := by
  obtain ⟨φ,hφ⟩ := h
  obtain ⟨ψ,hψ⟩ := g
  exact ⟨φ.imp ψ, fun v => Formula.realize_imp.trans (imp_congr (hφ v) (hψ v))⟩

theorem Def.all [Finite γ] {S : (ι → M) → γ → Prop}
    (h : ∀ i, Def L (fun v => S v i)) : Def L (fun v => ∀ i, S v i) := by
  choose φ hφ using h
  exact ⟨Formula.iInf φ, fun v =>
    Formula.realize_iInf.trans (forall_congr' fun i => hφ i v)⟩

theorem Def.ex [Finite γ] {S : (ι → M) → (γ → M) → Prop}
    (h : Def L (fun v : ι ⊕ γ → M => S (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Def L (fun v => ∃ x, S v x) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ.iExs γ, fun v =>
    Formula.realize_iExs.trans (exists_congr fun x => hφ (Sum.elim v x))⟩

theorem Def.forall [Finite γ] {S : (ι → M) → (γ → M) → Prop}
    (h : Def L (fun v : ι ⊕ γ → M => S (v ∘ Sum.inl) (v ∘ Sum.inr))) :
    Def L (fun v => ∀ x, S v x) :=
  (Def.ex (S := fun v x => ¬ S v x) h.not).not.congr fun _ => not_exists_not

end
end NTP2Resilience
