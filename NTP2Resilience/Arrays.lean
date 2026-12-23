module

public import NTP2Resilience.Compact

/-!
Finite arrays in one model suffice. Diagonalizing turns the varying
finite arrays into one array in the ultrapower.
-/
open FirstOrder FirstOrder.Language Filter
namespace NTP2Resilience
@[expose] public section

variable {X Y : Type} {L : Language.{0,0}} {M α β : Type} [L.Structure M]

def Grid (R : X → Y → Prop) (k n : ℕ) : Prop :=
  ∃ d : ℕ → ℕ → Y,
    (∀ i < n, ∀ f : Fin k → ℕ, StrictMono f → (∀ j, f j < n) →
      ¬ ∃ x, ∀ j, R x (d i (f j))) ∧
    ∀ f : ℕ → ℕ, (∀ i < n, f i < n) → ∃ x, ∀ i < n, R x (d i (f i))

theorem pair_inconsistent {R : X → Y → Prop} {d : ℕ → Y}
    (h : ∀ i j, i < j → ∀ x, R x (d i) → R x (d j) → False) :
    Inconsistent R 2 d := by
  rintro f hf ⟨x,hx⟩
  exact h _ _ (hf (show (0 : Fin 2) < 1 from by decide)) x (hx 0) (hx 1)

theorem Grid.ofPairs {R : X → Y → Prop} (n : ℕ) (d : ℕ → ℕ → Y)
    (h : ∀ i < n, ∀ j k, j < k → ∀ x, R x (d i j) → R x (d i k) → False)
    (g : ∀ f : ℕ → ℕ, ∃ x, ∀ i < n, R x (d i (f i))) :
    Grid R 2 n :=
  ⟨d,fun i hi f hf _ => pair_inconsistent (h i hi) f hf,fun f _ => g f⟩

theorem cofinitely (i : ℕ) : ∀ᶠ n in (hyperfilter ℕ).toFilter, i < n :=
  (eventually_ge_atTop (i+1)).filter_mono Nat.hyperfilter_le_atTop

theorem Fam.tp₂ {T : L.Theory} [M ⊨ T] [Nonempty M] [Finite α] [Finite β]
    {R : (α → M) → (β → M) → Prop} {k : ℕ}
    (h : Fam L R) (hk : 2 ≤ k) (hg : ∀ n, Grid R k n) : TP₂ T := by
  classical
  obtain ⟨φ,hφ⟩ := h
  have e : Holds (M := M) φ = R := funext fun x => funext fun y => propext (hφ x y)
  subst R
  choose d hd ht using hg
  let a (i j : ℕ) : β → OmegaPower M := fun b => ((fun n => d n i j b) : OmegaPower M)
  let := power_model (M := M) T
  refine ⟨.of T (OmegaPower M),α,β,inferInstance,inferInstance,φ,a,k,hk,?_,?_⟩
  · rintro i f hf ⟨x,hx⟩
    obtain ⟨u,rfl⟩ := omega_reps x
    have hall : ∀ᶠ n in (hyperfilter ℕ).toFilter, ∀ j : Fin k,
        f j < n ∧ Holds φ (fun b => u b n) (d n i (f j)) := by
      apply eventually_all.mpr
      intro j
      exact (cofinitely (f j)).and ((omega_los φ u (fun b n => d n i (f j) b)).mp (hx j))
    obtain ⟨n,hi,hn⟩ := ((cofinitely i).and hall).exists
    exact hd n i hi f hf (fun j => (hn j).1) ⟨_,fun j => (hn j).2⟩
  · intro f l
    let g (n i : ℕ) := if f i < n then f i else 0
    have hg' (n : ℕ) : ∀ i < n, g n i < n := by
      intro i hi
      unfold g
      split <;> omega
    choose v hv using fun n => ht n (g n) (hg' n)
    refine ⟨fun b => ((fun n => v n b) : OmegaPower M), fun i _ => ?_⟩
    apply (omega_holds φ v (fun n => d n i (f i))).mpr
    exact ((cofinitely i).and (cofinitely (f i))).mono fun n hn => by
      simpa only [g, ite_eq_left hn.2] using hv n i hn.1

end
end NTP2Resilience
