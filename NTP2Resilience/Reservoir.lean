module
public import NTP2Resilience.Interpret

/-!
# Realizing the requests on the smaller set

For every Ramsey instance the request is a formula on the individual
coordinates. Realize the whole list at stage one. All assigned tuples
are then in a single stage, so all comparisons extend to automorphisms.
-/

open FirstOrder FirstOrder.Language Resilience
namespace NTP2Resilience.ResProof
@[expose] public section

variable {L : Language.{0,0}} {I J A B M α β : Type} [L.Structure M]

theorem realizeDef (C : Tower.Chain L M) (n : ℕ) [Countable B] (p : A → M)
    (hp : ∀ i, p i ∈ C.X n) (P : I → (A ⊕ B → M) → Prop)
    (hd : ∀ i, Def L (P i))
    (hf : ∀ s : Finset I, ∃ b, ∀ i ∈ s, P i (Sum.elim p b)) :
    ∃ b, (∀ j, b j ∈ C.X (n+1)) ∧ ∀ i, P i (Sum.elim p b) := by
  choose φ hφ using hd
  obtain ⟨b,hb,h⟩ := C.sat n p hp φ (by
    intro s
    obtain ⟨b,hb⟩ := hf s
    exact ⟨b,fun i hi => (hφ i _).mpr (hb _ hi)⟩)
  exact ⟨b,hb,fun i => (hφ i _).mp (h i)⟩

theorem defIff {P Q : (I → M) → Prop} (h : Def L P) (g : Def L Q) :
    Def L (fun v => P v ↔ Q v) :=
  ((h.imp g).and (g.imp h)).congr (fun _ => iff_iff_implies_and_implies.symm)

theorem defCommon [Finite α] [Finite I] (φ : L.Formula (α ⊕ β)) (a : I → β → J) :
    Def L (fun v : J → M => ∃ x, ∀ i, Holds φ x (v ∘ a i)) := by
  apply Def.ex
  apply Def.all
  intro i
  exact (Fam.holds φ).app Sum.inr (Sum.inl ∘ a i)

theorem countAt : Countable Extraction.At := by
  let code := fun p : Extraction.At =>
    (p.1.band,p.1.phase,p.1.slot.t,p.1.slot.p,p.1.copy,p.2)
  have h : Function.Injective code := by
    rintro ⟨⟨a,b,⟨c,d⟩,e⟩,f⟩ ⟨⟨g,h,⟨i,j⟩,k⟩,l⟩ eq
    simp only [code,Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl
  exact h.countable

theorem requestDef [Finite α] (φ : L.Formula (α ⊕ β))
    {P : Extraction.Assign (β → M) → Prop}
    (h : Extraction.Basic (lang L M β) (incidence M φ) P) :
    Def L (fun v : Extraction.At × β → M => P (Function.curry v)) := by
  cases h with
  | cmp t l r =>
    have hg : Def L (fun v : Fin t.1 × β → M => t.2.Realize v) := ⟨t.2,fun _ => Iff.rfl⟩
    exact defIff (hg.comp (Prod.map l id)) (hg.comp (Prod.map r id))
  | yes n l => exact defCommon φ (fun i j => (l i,j))
  | no n l => exact (defCommon (M := M) φ (fun i j => (l i,j))).not

def small (C : Tower.Chain L M) (b : β → M) : Prop := ∀ j, b j ∈ C.X 1

theorem reservoir (C : Tower.Chain L M) [Finite α] [Finite β] (φ : L.Formula (α ⊕ β)) :
    Extraction.Reservoir (lang L M β) (incidence M φ) (small C) where
  compact := by
    intro D P hd hf
    let : Countable Extraction.At := countAt
    let p : Empty → M := Empty.elim
    let Q := fun i (v : Empty ⊕ (Extraction.At × β) → M) => P i (Function.curry (v ∘ Sum.inr))
    have hq (i : D) : Def L (Q i) := (requestDef φ (hd i)).comp Sum.inr
    obtain ⟨b,hb,h⟩ := realizeDef C 0 p (fun i => isEmptyElim i) Q hq (by
      intro s
      obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin s
      obtain ⟨a,ha⟩ := hf n (Subtype.val ∘ e.symm)
      refine ⟨Function.uncurry a,fun i hi => ?_⟩
      have hg := ha (e ⟨i,hi⟩)
      simp only [Function.comp_apply,_root_.Equiv.symm_apply_apply] at hg
      exact hg)
    exact ⟨Function.curry b,fun i j => hb (i,j),h⟩
  hom := by
    intro I y z hy hz h
    exact moveTuples C y z hy hz (fun n u ψ => h ⟨n,ψ⟩ u)

end
end NTP2Resilience.ResProof
