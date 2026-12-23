module
public import NTP2Resilience.Chain
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod

/-!
# Extending maps to automorphisms

Alternate the direction of the partial map. Maps two steps apart
agree on the earlier domain. The even and odd limits are inverse
elementary permutations. The starting tuple need only be contained
in one stage, which also covers the infinite tuples used in extraction.

The parity argument adapts CFForth and CFRich from the circle project.
-/

open FirstOrder FirstOrder.Language
namespace NTP2Resilience.Tower.Chain
@[expose] public section

variable {L : Language.{0,0}} {I V : Type} [L.Structure V] (C : Chain L V)

theorem nextMap (n : ℕ) {f : V → V} (h : LocalMap L C.X n f) :
    ∃ g, LocalMap L C.X (n+1) g ∧ ∀ x ∈ C.X n, g (f x) = x := by
  let x : C.X n → V := fun i => f i.val
  let y : C.X n → V := Subtype.val
  have same : Agree L x y := by
    intro A _ z φ
    exact (h.elem (y ∘ z) (fun i => (z i).property) φ).symm
  obtain ⟨g,m,e⟩ := C.move (n+1) x y (fun i => h.inside _ i.property)
    (fun i => C.inc n i.property) same
  exact ⟨g,m,fun u hu => e ⟨u,hu⟩⟩

theorem directions (n : ℕ) {f : V → V} (h : LocalMap L C.X n f) :
    ∃ F : ℕ → V → V, F 0 = f ∧ (∀ k, LocalMap L C.X (n+k) (F k)) ∧
      (∀ k, ∀ x ∈ C.X (n+k), F (k+1) (F k x) = x) := by
  let Y := fun k : ℕ => {g : V → V // LocalMap L C.X (n+k) g}
  let nxt (k : ℕ) (g : Y k) := C.nextMap (n+k) g.property
  let A : ∀ k, Y k := Nat.rec (motive := Y) ⟨f,h⟩
    (fun k g => ⟨(nxt k g).choose,(nxt k g).choose_spec.1⟩)
  exact ⟨fun k => (A k).val,rfl,fun k => (A k).property,
    fun k => (nxt k (A k)).choose_spec.2⟩

variable {n : ℕ} {F : ℕ → V → V}

theorem limitMap (maps : ∀ k, LocalMap L C.X (n+k) (F k))
    (inv : ∀ k, ∀ x ∈ C.X (n+k), F (k+1) (F k x) = x) (r : ℕ) :
    ∃ p : V → V, ∀ k x, x ∈ C.X (n+(2*k+r)) → p x = F (2*k+r) x := by
  have mono : Monotone C.X := monotone_nat_of_le_succ C.inc
  have two (k : ℕ) {x : V} (hx : x ∈ C.X (n+k)) : F (k+2) x = F k x := by
    have h := inv (k+1) (F k x) ((maps k).inside x hx)
    rw [inv k x hx] at h
    exact h
  have st (k j : ℕ) (kj : k ≤ j) (x : V) (hx : x ∈ C.X (n+(2*k+r))) :
      F (2*j+r) x = F (2*k+r) x := by
    induction j,kj using Nat.le_induction with
    | base => rfl
    | succ j h ih =>
      have hx' : x ∈ C.X (n+(2*j+r)) := mono (by omega) hx
      rw [show 2*(j+1)+r = 2*j+r+2 by omega,two _ hx',ih]
  choose b hb using C.cover
  refine ⟨fun x => F (2*b x+r) x,?_⟩
  intro k x hx
  have hy : x ∈ C.X (n+(2*b x+r)) := mono (show b x ≤ _ by omega) (hb x)
  exact (st _ _ (le_max_left (b x) k) x hy).symm.trans
    (st _ _ (le_max_right (b x) k) x hx)

theorem auto (x y : I → V) (hx : ∀ i, x i ∈ C.X n) (hy : ∀ i, y i ∈ C.X n)
    (he : Agree L x y) : ∃ σ : V ≃[L] V, ∀ i, σ (x i) = y i := by
  obtain ⟨f,hf,fix⟩ := C.move n x y hx hy he
  obtain ⟨F,h0,maps,inv⟩ := C.directions n hf
  have mono : Monotone C.X := monotone_nat_of_le_succ C.inc
  obtain ⟨p,hp⟩ := C.limitMap maps inv 0
  obtain ⟨q,hq⟩ := C.limitMap maps inv 1
  have left : Function.LeftInverse q p := by
    intro u
    obtain ⟨k,hk⟩ := C.cover u
    have hu : u ∈ C.X (n+2*k) := mono (show k ≤ _ by omega) hk
    rw [hp k u hu,Nat.add_zero,hq k _ ((maps (2*k)).inside u hu)]
    exact inv _ u hu
  have right : Function.RightInverse q p := by
    intro u
    obtain ⟨k,hk⟩ := C.cover u
    have hu : u ∈ C.X (n+(2*k+1)) := mono (show k ≤ _ by omega) hk
    have hv : F (2*k+1) u ∈ C.X (n+(2*(k+1)+0)) := by
      rw [show n+(2*(k+1)+0) = n+(2*k+1)+1 by omega]
      exact (maps _).inside u hu
    rw [hq k u hu,hp (k+1) _ hv,show 2*(k+1)+0 = 2*k+1+1 by omega]
    exact inv _ u hu
  let e : V ↪ₑ[L] V :=
    { toFun := p
      map_formula' := by
        intro m φ a
        obtain ⟨k,hk⟩ := finiteStage C.inc a (fun i => C.cover _)
        have ready : ∀ i, a i ∈ C.X (n+2*k) := fun i => mono (show k ≤ _ by omega) (hk i)
        have eq : p ∘ a = F (2*k) ∘ a := funext fun i => hp k (a i) (ready i)
        rw [eq]
        exact ((maps _).elem a ready φ).symm }
  let σ : V ≃[L] V := ⟨⟨p,q,left,right⟩,e.map_fun,e.map_rel⟩
  refine ⟨σ,fun i => ?_⟩
  change p (x i) = y i
  rw [hp 0 _ (hx i),show 2*0+0 = 0 from rfl,h0,fix]

include C in
theorem finiteAuto [Finite I] (x y : I → V) (he : Agree L x y) :
    ∃ σ : V ≃[L] V, ∀ i, σ (x i) = y i := by
  obtain ⟨n,h⟩ := finiteStage C.inc (Sum.elim x y) (fun _ => C.cover _)
  exact C.auto x y (fun i => h (.inl i)) (fun i => h (.inr i)) he

end
end NTP2Resilience.Tower.Chain
