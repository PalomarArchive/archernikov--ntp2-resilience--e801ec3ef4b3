module
public import NTP2Resilience.Tests

/-!
# Translating all three possible grids to the same definition of TP₂

Finite tables for the original relation and disjoint rows for either
auxiliary formula are turned into arbitrarily large finite arrays of
instances of a fixed formula. The existing ultrapower lemma then gives TP₂.
-/

open FirstOrder FirstOrder.Language Resilience
namespace NTP2Resilience.ResProof
@[expose] public section

variable {L : Language.{0,0}} {T : L.Theory} {M α β D W U X Y : Type} [L.Structure M]
  {k : ℕ}

theorem finiteTables [Nonempty M] [M ⊨ T] [Finite α] [Finite β]
    {R : (α → M) → (β → M) → Prop} (hR : Fam L R) (hk : 2 ≤ k)
    (tables : ∀ n : ℕ, ∃ t : Fin (n+1) → Fin (n+1) → β → M,
      (∀ i (u : Fin k → Fin (n+1)), Function.Injective u → ¬∃ x, ∀ j, R x (t i (u j))) ∧
      ∀ p : Fin (n+1) → Fin (n+1), ∃ x, ∀ i, R x (t i (p i))) : TP₂ T := by
  apply hR.tp₂ hk
  intro n
  obtain ⟨t,bad,good⟩ := tables n
  let r := Extraction.clip n
  refine ⟨fun i j => t (r i) (r j),?_,?_⟩
  · intro i _ f hf h
    apply bad (r i) (r ∘ f)
    intro j l he
    have eq := congrArg Fin.val he
    simp only [r,Extraction.clip,Function.comp_apply,min_eq_left (h _).le] at eq
    exact hf.injective eq
  · intro f _
    obtain ⟨x,hx⟩ := good (fun i => r (f i.val))
    refine ⟨x,fun i hi => ?_⟩
    have he : (r i).val = i := min_eq_left hi.le
    simpa only [he] using hx (r i)

theorem matrixTP [Nonempty M] [M ⊨ T] [Finite α] [Finite β]
    (φ : L.Formula (α ⊕ β)) (hk : 2 ≤ k)
    (h : ∀ n, Extraction.Matrix (incidence M φ) k (n+1)) : TP₂ T := by
  apply finiteTables (M := M) (Fam.holds φ) hk
  intro n
  obtain ⟨t,bad,good⟩ := h n
  exact ⟨t,fun i u hu => bad i u (fun _ _ e => hu e),good⟩

theorem gridTP [Nonempty M] [M ⊨ T] [Finite α] [Finite β]
    {R : X → Y → Prop} (h : Resilience.Grid R)
    (a : (α → M) → X) (b : (β → M) → Y)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hd : Fam L (fun x y => R (a x) (b y))) : TP₂ T := by
  apply finiteTables hd (le_refl 2)
  intro n
  obtain ⟨t,bad,good⟩ := h (n+1)
  choose d e using fun i j => hb (t i j)
  refine ⟨d,?_,?_⟩
  · rintro i u hu ⟨x,hx⟩
    simp only [e] at hx
    exact bad i _ _ (hu.ne (show (0 : Fin 2) ≠ 1 by decide)) _ (hx 0) (hx 1)
  · intro p
    obtain ⟨x,hx⟩ := good p
    obtain ⟨y,rfl⟩ := ha x
    exact ⟨y,fun i => by rw [e]; exact hx i⟩

/-- The common prefix, the point and the new block are all parameter
variables. In particular the prefix may change between rows. -/
theorem noBoth (h : ¬TP₂ T) [M ⊨ T] [Nonempty M] [Finite β] [Finite D] [Finite W] [Finite U]
    (A : Left (β → M) D W) (B : Right (β → M) D W U)
    (ha : OneDef L A) (hb : ThreeDef L B) : ¬ Resilience.Grid (Both A B) := by
  intro g
  let Y := Coord D Unit U β
  let b := fun v : Y → M =>
    ((fun i j => v (.inl (i,j))), (fun j => v (.inr (.inl ((),j)))),
      (fun i j => v (.inr (.inr (i,j)))))
  have sur : Function.Surjective b := by
    rintro ⟨d,h,u⟩
    exact ⟨join d (fun _ => h) u,rfl⟩
  apply h
  apply gridTP (M := M) g Function.curry b (fun x => ⟨Function.uncurry x,rfl⟩) sur
  apply Fam.mk
  let Z := (W × β) ⊕ Y
  let z := fun i j => (Sum.inl (i,j) : Z)
  let d := fun i j => (Sum.inr (Sum.inl (i,j)) : Z)
  exact (ha z d (fun i j => .inr (.inr (.inl (i,j))))).and
    (hb z d (fun i j => .inr (.inr (.inr (i,j)))))

/-- The two conjuncts of the selector are the incidences with c and
the failure of a common witness for the prefix, point and test tuple. -/
theorem noSelector (h : ¬TP₂ T) [M ⊨ T] [Nonempty M] [Finite β] [Finite α]
    [Finite D] [Finite W] (φ : L.Formula (α ⊕ β)) :
    ¬ Resilience.Grid (selector (D := D) (I := W) (incidence M φ)) := by
  intro g
  let Y := (D × β) ⊕ β ⊕ α
  let b := fun v : Y → M =>
    ((fun i j => v (.inl (i,j))), (fun j => v (.inr (.inl j))), (fun i => v (.inr (.inr i))))
  have sur : Function.Surjective b := by
    rintro ⟨d,h,c⟩
    exact ⟨Sum.elim (Function.uncurry d) (Sum.elim h c),rfl⟩
  apply h
  apply gridTP (M := M) g Function.curry b (fun x => ⟨Function.uncurry x,rfl⟩) sur
  apply Fam.mk
  let Z := (W × β) ⊕ Y
  let z := fun i j => (Sum.inl (i,j) : Z)
  let d := fun i j => (Sum.inr (Sum.inl (i,j)) : Z)
  let u := fun j => (Sum.inr (Sum.inr (Sum.inl j)) : Z)
  let c := fun i => (Sum.inr (Sum.inr (Sum.inr i)) : Z)
  have H := Fam.holds (M := M) φ
  have cov (a : α → Z) : Def L (fun v : Z → M => ∀ i : W, Holds φ (v ∘ a) (v ∘ z i)) :=
    Def.all (fun i => H.app a (z i))
  have clash : Def L (fun v : Z → M => ∀ x, (∀ i : D, Holds φ x (v ∘ d i)) →
      Holds φ x (v ∘ u) → (∀ i : W, Holds φ x (v ∘ z i)) → False) := by
    apply Def.forall
    exact (Def.all (fun i : D => H.app Sum.inr (Sum.inl ∘ d i))).imp
      ((H.app Sum.inr (Sum.inl ∘ u)).imp
        ((Def.all (fun i : W => H.app Sum.inr (Sum.inl ∘ z i))).imp (Def.const _ False)))
  exact (cov c).and clash

theorem tame (h : ¬TP₂ T) [M ⊨ T] [Nonempty M] [Finite β] [Finite D]
    (C : Tower.Chain L M) : LocalTameness (group L M β) D := by
  intro W U _ _
  have := boundedFinite W
  have := boundedFinite U
  exact ⟨tests C β D W U,fun A B ha hb => noBoth h A B ha hb⟩

end
end NTP2Resilience.ResProof
