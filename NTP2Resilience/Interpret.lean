module
public import NTP2Resilience.Moves
public import NTP2Resilience.Column
public import NTP2Resilience.Statement
public import Mathlib.Data.Finset.Sort

/-!
# Interpreting the array in a first-order structure

A point is a tuple of parameters. The group acts coordinatewise by
automorphisms of the original structure. The symbols allowed in the
Ramsey construction are all formulas on finite lists of such points.
-/

open FirstOrder FirstOrder.Language Resilience
namespace NTP2Resilience.ResProof
@[expose] public section

variable {L : Language.{0,0}} {I J A M V α β X Y : Type}
    [L.Structure M] [L.Structure V] {k : ℕ}

theorem boundedFinite (I : Type) [Resilience.Bounded I] : Finite I :=
  Finite.of_injective (fun i : I =>
    (⟨Bounded.code i,Bounded.bound i⟩ : Fin (Bounded.cap I)))
      (fun _ _ h => Bounded.inj _ _ (congrArg Fin.val h))

def group (L : Language.{0,0}) (M β : Type) [L.Structure M] : GroupOn (β → M) where
  acts s := ∃ σ : M ≃[L] M, s = fun b => σ ∘ b
  one := ⟨FirstOrder.Language.Equiv.refl L M,rfl⟩
  mul := by
    rintro _ _ ⟨σ,rfl⟩ ⟨τ,rfl⟩
    exact ⟨σ.comp τ,rfl⟩
  inv := by
    rintro _ ⟨σ,rfl⟩
    exact ⟨_,⟨σ.symm,rfl⟩,fun _ => funext fun _ => σ.symm_apply_apply _,
      fun _ => funext fun _ => σ.apply_symm_apply _⟩

theorem mapHolds (j : M ↪ₑ[L] V) (φ : L.Formula (α ⊕ β)) (a : α → M) (b : β → M) :
    Holds φ (j ∘ a) (j ∘ b) ↔ Holds φ a b := by
  unfold Holds
  rw [←Sum.comp_elim]
  exact j.map_formula _ _

def incidence (M : Type) [L.Structure M] (φ : L.Formula (α ⊕ β)) :
    Incidence (group L M β) (α → M) where
  hits := Holds φ
  invariant := by
    rintro _ ⟨σ,rfl⟩ x
    exact ⟨σ ∘ x,fun y => (mapHolds σ.toElementaryEmbedding φ x y).symm⟩

def lang (L : Language.{0,0}) (M β : Type) [L.Structure M] :
    Extraction.Language (group L M β) where
  Sym := Σ n, L.Formula (Fin n × β)
  dummy := ⟨0,⊤⟩
  arity := Sigma.fst
  val t u := t.2.Realize (fun i => u i.1 i.2)
  invariant := by
    rintro t _ ⟨σ,rfl⟩ u hu
    exact (σ.toElementaryEmbedding.map_formula t.2 (fun i => u i.1 i.2)).mpr hu

/-- A formula on any finite list of individual coordinates can be relabelled
as a formula on a finite list of whole tuples. -/
theorem agreeTuples {a b : I → β → M} (h : SameTupleType L a b) :
    Tower.Agree L (Function.uncurry a) (Function.uncurry b) := by
  intro D _ u φ
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin D
  let r : D → Fin n × β := fun i => (e i,(u i).2)
  let s : Fin n → I := fun i => (u (e.symm i)).1
  have hm := h n s (φ.relabel r)
  simpa only [Formula.realize_relabel,Function.comp_def,Function.uncurry,s,r,
    _root_.Equiv.symm_apply_apply,Prod.mk.eta] using hm

theorem moveTuples (C : Tower.Chain L V) {n : ℕ} (a b : I → β → V)
    (ha : ∀ i j, a i j ∈ C.X n) (hb : ∀ i j, b i j ∈ C.X n)
    (h : SameTupleType L a b) :
    ∃ s, (group L V β).acts s ∧ ∀ i, s (a i) = b i := by
  obtain ⟨σ,hσ⟩ := C.auto (Function.uncurry a) (Function.uncurry b) (fun i => ha i.1 i.2) (fun i => hb i.1 i.2) (agreeTuples h)
  exact ⟨_,⟨σ,rfl⟩,fun i => funext fun j => hσ (i,j)⟩

theorem mapTuples (j : M ↪ₑ[L] V) {a b : I → β → M} (h : SameTupleType L a b) :
    SameTupleType L (fun i => j ∘ a i) (fun i => j ∘ b i) := by
  intro n u φ
  exact (j.map_formula φ (fun t => a (u t.1) t.2)).trans
    ((h n u φ).trans (j.map_formula φ (fun t => b (u t.1) t.2)).symm)

/-- The tree property tests increasing positions. The finite array
construction permits an arbitrary enumeration of the same positions. -/
theorem inconsistentInj {R : X → Y → Prop} {d : ℕ → Y}
    (h : Inconsistent R k d) (u : Fin k → ℕ) (hu : Function.Injective u) :
    ¬ ∃ x, ∀ i, R x (d (u i)) := by
  rintro ⟨x,hx⟩
  let s := Finset.univ.image u
  have hs : s.card = k := (Finset.card_image_of_injective _ hu).trans (by simp)
  refine h (s.orderEmbOfFin hs) (s.orderEmbOfFin hs).strictMono ⟨x,fun i => ?_⟩
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem hs i)
  rw [←hj]
  exact hx j

theorem common (j : M ↪ₑ[L] V) [Finite α] [Finite I] (φ : L.Formula (α ⊕ β))
    (a : I → β → M) :
    (∃ x, ∀ i, Holds φ x (j ∘ a i)) ↔ ∃ x, ∀ i, Holds φ x (a i) := by
  let θ := Formula.iInf fun i : I =>
    φ.relabel (Sum.elim Sum.inr (fun k => Sum.inl (i,k)) : α ⊕ β → (I × β) ⊕ α)
  have aux {U : Type} [L.Structure U] (b : I → β → U) :
      (θ.iExs α).Realize (Function.uncurry b) ↔ ∃ x, ∀ i, Holds φ x (b i) := by
    apply Formula.realize_iExs.trans
    apply exists_congr
    intro x
    apply Formula.realize_iInf.trans
    apply forall_congr'
    intro i
    apply Formula.realize_relabel.trans
    exact iff_of_eq (congrArg (fun v => φ.Realize v) (funext fun z => by cases z <;> rfl))
  exact (aux (fun i => j ∘ a i)).symm.trans
    ((j.map_formula (θ.iExs α) (Function.uncurry a)).trans (aux a))

theorem witness (C : Tower.Chain L V) (j : M ↪ₑ[L] V) (hj : ∀ x, j x ∈ C.X 0)
    [Finite α] (φ : L.Formula (α ⊕ β)) (e : ℤ → β → M) (f : ℕ → β → M)
    (eq : f 0 = e 0) (he : IndiscernibleOver L (Empty.elim : Empty → β → M) e)
    (hf : IndiscernibleOver L (fun i : {i : ℤ // i ≠ 0} => e i.val) f)
    (good : ∀ (n : ℕ) (u : Fin n → ℤ), ∃ x, ∀ i, Holds φ x (e (u i)))
    (bad : Inconsistent (Holds φ) k f) :
    Nonempty (Extraction.Witness (incidence V φ) k) := by
  refine ⟨⟨fun i => j ∘ e i,fun i => j ∘ f i,?_,?_,?_,?_⟩⟩
  · intro D _ a b same
    have tp : SameTupleType L (e ∘ a) (e ∘ b) := by
      intro n u ψ
      exact he n (a ∘ u) (b ∘ u) (fun i l => same _ _) n Sum.inr ψ
    exact moveTuples C _ _ (fun _ _ => hj _) (fun _ _ => hj _) (mapTuples j tp)
  · intro r
    have t := hf 1 (fun _ => 0) (fun _ => r) (fun _ _ => by simp)
    obtain ⟨s,hs,hs'⟩ := moveTuples C _ _ (fun _ _ => hj _) (fun _ _ => hj _) (mapTuples j t)
    exact ⟨s,hs,by rw [←eq]; exact hs' (.inr 0),fun i hi => hs' (.inl ⟨i,hi⟩)⟩
  · intro u hu h
    exact inconsistentInj bad u (fun {_ _} => hu _ _) ((common j φ (f ∘ u)).mp h)
  · intro n u
    exact (common j φ (e ∘ u)).mpr (good n u)

end
end NTP2Resilience.ResProof
