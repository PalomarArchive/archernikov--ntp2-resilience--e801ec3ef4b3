module
public import NTP2Resilience.Union

/-!
# Realization and extension at successive stages

In the union we record which elements belong to each stage. An
arbitrarily long tuple from one stage may be transported. Countably
many variables are allowed when realizing a type over a single stage.
-/

open FirstOrder FirstOrder.Language
namespace NTP2Resilience.Tower
@[expose] public section

variable {L : Language.{0,0}} {T : L.Theory} {A B I M V : Type}
    [L.Structure M] [L.Structure V]

/-- Reflect existence even if the tuple of unknowns has infinite length.
Only the finitely many coordinates occurring in the formula are quantified. -/
theorem reflect [Nonempty M] (j : M ↪ₑ[L] V) (a : A → M)
    (φ : L.Formula (A ⊕ B)) (b : B → V) (h : φ.Realize (Sum.elim (j ∘ a) b)) :
    ∃ c : B → M, φ.Realize (Sum.elim a c) := by
  classical
  let S := φ.freeVarFinset
  let r (i : S) : A ⊕ S := Sum.elim Sum.inl (fun _ => Sum.inr i) i.val
  let ψ : L.Formula (A ⊕ S) := φ.restrictFreeVar r
  have use : (ψ.iExs S).Realize (j ∘ a) := by
    apply Formula.realize_iExs.mpr
    refine ⟨Sum.elim (j ∘ a) b ∘ Subtype.val,?_⟩
    apply (BoundedFormula.realize_restrictFreeVar (Sum.elim (j ∘ a) b) ?_).mpr h
    rintro ⟨i,hi⟩
    cases i <;> rfl
  obtain ⟨v,hv⟩ := Formula.realize_iExs.mp ((j.map_formula _ a).mp use)
  let c := fun k : B => if hk : Sum.inr k ∈ S then v ⟨.inr k,hk⟩ else Classical.arbitrary M
  refine ⟨c,?_⟩
  apply (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := r) (v := Sum.elim a v)
    (xs := default) (Sum.elim a c) ?_).mp hv
  rintro ⟨i,hi⟩
  cases i with
  | inl _ => rfl
  | inr k =>
    change v ⟨.inr k,hi⟩ = c k
    simp only [c,dite_eq_left (show Sum.inr k ∈ S from hi)]

structure LocalMap (L : Language.{0,0}) {V : Type} [L.Structure V]
    (X : ℕ → Set V) (n : ℕ) (f : V → V) : Prop where
  inside : ∀ x ∈ X n, f x ∈ X (n+1)
  elem : ∀ {A : Type} [Finite A] (a : A → V), (∀ i, a i ∈ X n) →
    ∀ φ : L.Formula A, φ.Realize a ↔ φ.Realize (f ∘ a)

structure Chain (L : Language.{0,0}) (V : Type) [L.Structure V] where
  X : ℕ → Set V
  inc : ∀ n, X n ⊆ X (n+1)
  cover : ∀ x, ∃ n, x ∈ X n
  move : ∀ (n : ℕ) {I : Type} (x y : I → V), (∀ i, x i ∈ X n) → (∀ i, y i ∈ X n) →
    Agree L x y → ∃ f, LocalMap L X n f ∧ ∀ i, f (x i) = y i
  sat : ∀ (n : ℕ) {A B I : Type} [Countable B] (a : A → V), (∀ i, a i ∈ X n) →
    ∀ φ : I → L.Formula (A ⊕ B),
      (∀ s : Finset I, ∃ b, ∀ i ∈ s, (φ i).Realize (Sum.elim a b)) →
      ∃ b, (∀ i, b i ∈ X (n+1)) ∧ ∀ i, (φ i).Realize (Sum.elim a b)

noncomputable def nextModel (M : T.ModelType.{0,0,0}) : T.ModelType.{0,0,0} :=
  have : Up M ⊨ T := ((diag (M := M) L).theory_model_iff T).mp inferInstance
  .of T (Up M)

noncomputable def levels (M : T.ModelType.{0,0,0}) : ℕ → T.ModelType.{0,0,0}
  | 0 => M
  | n+1 => nextModel (levels M n)

theorem stage_move [Nonempty M] (j : M ↪ₑ[L] V) (k : Up M ↪ₑ[L] V)
    (comm : ∀ a, k (diag L a) = j a) {X : ℕ → Set V} {n : ℕ}
    (h : X n = Set.range j) (g : X (n+1) = Set.range k)
    (x y : I → V) (hx : ∀ i, x i ∈ X n) (hy : ∀ i, y i ∈ X n)
    (he : Agree L x y) :
    ∃ f, LocalMap L X n f ∧ ∀ i, f (x i) = y i := by
  classical
  rw [h] at hx hy
  choose a ha using hx
  choose b hb using hy
  have sm : Agree L a b := by
    intro D _ u φ
    have e : j ∘ (a ∘ u) = x ∘ u := funext fun i => ha _
    have e' : j ∘ (b ∘ u) = y ∘ u := funext fun i => hb _
    rw [←j.map_formula φ (a ∘ u),←j.map_formula φ (b ∘ u),e,e']
    exact he _ u φ
  obtain ⟨f,hf⟩ := extend sm
  let F := Function.extend j (k ∘ f) id
  have eq (z : M) : F (j z) = k (f z) := j.injective.extend_apply (k ∘ f) id z
  refine ⟨F,⟨?_,?_⟩,?_⟩
  · rw [h,g]
    rintro _ ⟨z,rfl⟩
    exact ⟨_,(eq z).symm⟩
  · intro D _ c hc φ
    rw [h] at hc
    choose u hu using hc
    have e : j ∘ u = c := funext hu
    have e' : F ∘ c = k ∘ (f ∘ u) := by
      rw [←e]
      exact funext fun i => eq _
    rw [e',k.map_formula,f.map_formula,←e,j.map_formula]
  · intro i
    rw [←ha,eq,hf,comm,hb]

theorem stage_sat [Nonempty M] (j : M ↪ₑ[L] V) (k : Up M ↪ₑ[L] V)
    (comm : ∀ a, k (diag L a) = j a) [Countable B]
    (a : A → V) (ha : ∀ i, a i ∈ Set.range j)
    (φ : I → L.Formula (A ⊕ B))
    (hf : ∀ s : Finset I, ∃ b, ∀ i ∈ s, (φ i).Realize (Sum.elim a b)) :
    ∃ b, (∀ i, b i ∈ Set.range k) ∧ ∀ i, (φ i).Realize (Sum.elim a b) := by
  choose u hu using ha
  have e : j ∘ u = a := funext hu
  subst a
  obtain ⟨v,hv⟩ := realize u φ (by
    intro s
    obtain ⟨w,hw⟩ := hf s
    let θ := Formula.iInf (fun i : s => φ i.val)
    obtain ⟨b,hb⟩ := reflect j u θ w (Formula.realize_iInf.mpr fun i => hw _ i.property)
    exact ⟨b,fun i hi => Formula.realize_iInf.mp hb ⟨i,hi⟩⟩)
  refine ⟨k ∘ v,fun i => ⟨_,rfl⟩,fun i => ?_⟩
  have eq : Sum.elim (j ∘ u) (k ∘ v) = k ∘ Sum.elim (diag L ∘ u) v :=
    funext fun z => by cases z with
    | inl i => exact (comm _).symm
    | inr _ => rfl
  rw [eq,k.map_formula]
  exact hv i

theorem build (M : T.ModelType.{0,0,0}) :
    ∃ (V : T.ModelType.{0,0,0}) (C : Chain L V) (j : M ↪ₑ[L] V), ∀ x, j x ∈ C.X 0 := by
  let A := levels M
  let d : ∀ n, A n ↪ₑ[L] A (n+1) := fun n => diag (M := A n) L
  obtain ⟨V,j,comm,cover⟩ := chainUnion A d
  let X := fun n => Set.range (j n)
  have inc : ∀ n, X n ⊆ X (n+1) := by
    rintro n _ ⟨a,rfl⟩
    exact ⟨_,comm n a⟩
  let C : Chain L V :=
    { X := X
      inc := inc
      cover := cover
      move := fun n => stage_move (j n) (j (n+1)) (comm n) (X := X) (n := n) rfl rfl
      sat := fun n => stage_sat (j n) (j (n+1)) (comm n) }
  exact ⟨V,C,j 0,fun x => ⟨x,rfl⟩⟩

end
end NTP2Resilience.Tower
