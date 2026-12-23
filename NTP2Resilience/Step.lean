module
public import NTP2Resilience.Arrays

/-!
# A common elementary extension

Starting from M, form one ultrapower large enough for two operations.
It realizes every finitely satisfiable family of formulas in countably
many variables over M. It also admits an elementary embedding of M
extending any given partial elementary map from M into M, with the
range of that partial map viewed in the diagonal copy.
-/

open FirstOrder FirstOrder.Language Filter
open scoped Classical
namespace NTP2Resilience.Tower
@[expose] public section

variable {L : Language.{0,0}} {M N I J A B : Type} [L.Structure M] [L.Structure N]

/-- Equality of types, tested on finite lists of coordinates. -/
def Agree (L : Language.{0,0}) {M I : Type} [L.Structure M] (x y : I → M) : Prop :=
  ∀ (A : Type) [Finite A] (u : A → I) (φ : L.Formula A),
    φ.Realize (x ∘ u) ↔ φ.Realize (y ∘ u)

theorem Agree.test {x y : I → M} (h : Agree L x y) [Finite A] (u : A → I)
    {P : (A → M) → Prop} (hp : Def L P) : P (x ∘ u) ↔ P (y ∘ u) := by
  obtain ⟨φ,hφ⟩ := hp
  exact (hφ _).symm.trans ((h _ u φ).trans (hφ _))

theorem defEq (L : Language.{0,0}) [L.Structure M] (i j : I) :
    Def L (fun v : I → M => v i = v j) :=
  ⟨(var i).equal (var j),fun _ => Formula.realize_equal⟩

theorem Agree.eq {x y : I → M} (h : Agree L x y) (i j : I) (e : x i = x j) :
    y i = y j :=
  (h.test (fun b : Bool => if b then i else j) (defEq L true false)).mp e

/-- The index set does not depend on the type or the map to be realized. -/
abbrev Index (M : Type) := Finset (((M ⊕ ℕ) → M) → Prop)
noncomputable def fine (M : Type) : Ultrafilter (Index M) := Ultrafilter.of atTop

theorem select [Nonempty M] (c : B → M ⊕ ℕ) (hc : Function.Injective c)
    (P : I → (B → M) → Prop)
    (hf : ∀ s : Finset I, ∃ v, ∀ i ∈ s, P i v) :
    ∃ v : Index M → B → M, ∀ i, ∀ᶠ t in (fine M).toFilter, P i (v t) := by
  let Q := fun i (w : M ⊕ ℕ → M) => P i (w ∘ c)
  have step (s : Index M) : ∃ v : M ⊕ ℕ → M, ∀ i, Q i ∈ s → Q i v := by
    let U := {q : s // ∃ i, Q i = q.val}
    let e : U → I := fun q => q.property.choose
    obtain ⟨v,hv⟩ := hf (Finset.univ.image e)
    let w := Function.extend c v (fun _ => Classical.arbitrary M)
    have he : w ∘ c = v := funext fun b => hc.extend_apply v (fun _ => Classical.arbitrary M) b
    refine ⟨w,fun i hi => ?_⟩
    let u : U := ⟨⟨Q i,hi⟩,i,rfl⟩
    have eq : Q (e u) = Q i := u.property.choose_spec
    rw [←eq]
    change P (e u) (w ∘ c)
    rw [he]
    exact hv _ (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
  choose v hv using step
  refine ⟨fun t => v t ∘ c,fun i => ?_⟩
  exact ((eventually_ge_atTop ({Q i} : Index M)).filter_mono (Ultrafilter.of_le _)).mono
    fun t h => hv t i (h (Finset.mem_singleton_self _))

abbrev Up (M : Type) := (fine M).toFilter.Product (fun _ => M)

noncomputable def diag (L : Language.{0,0}) {M : Type} [L.Structure M] [Nonempty M] :
    M ↪ₑ[L] Up M where
  toFun x := ((fun _ : Index M => x) : Up M)
  map_formula' := @fun _ φ x =>
    (Ultraproduct.realize_formula_cast (M := fun _ => M) (u := fine M) φ
      (fun i _ => x i)).trans (eventually_const (p := φ.Realize x)
        (f := (fine M).toFilter))

theorem realize [Nonempty M] [Countable B] (a : A → M) (φ : I → L.Formula (A ⊕ B))
    (hf : ∀ s : Finset I, ∃ b, ∀ i ∈ s, (φ i).Realize (Sum.elim a b)) :
    ∃ b : B → Up M, ∀ i, (φ i).Realize (Sum.elim (diag L ∘ a) b) := by
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat B
  obtain ⟨v,hv⟩ := select (Sum.inr ∘ c) (Sum.inr_injective.comp hc)
    (fun i b => (φ i).Realize (Sum.elim a b)) hf
  let b := fun j => ((fun t => v t j) : Up M)
  refine ⟨b,fun i => ?_⟩
  let w := fun j t => Sum.elim a (v t) j
  have e : Sum.elim (diag L ∘ a) b = (fun j => (w j : Up M)) :=
    funext fun j => by cases j <;> rfl
  rw [e]
  exact (Ultraproduct.realize_formula_cast (u := fine M) (M := fun _ => M) (φ i) w).mpr (hv i)

structure Test (L : Language.{0,0}) (M : Type) where
  n : ℕ
  args : Fin n → M
  form : L.Formula (Fin n)

def Test.passes (t : Test L M) (v : M → M) : Prop :=
  t.form.Realize (v ∘ t.args) ↔ t.form.Realize t.args

theorem Test.definable (t : Test L M) (f : Fin t.n → J) :
    Def L (fun v : J → M => (t.form.Realize (v ∘ f) ↔ t.form.Realize t.args)) := by
  have h : Def L (fun v : J → M => t.form.Realize (v ∘ f)) :=
    ⟨t.form.relabel f,fun _ => Formula.realize_relabel⟩
  have g : Def L (fun _ : J → M => t.form.Realize t.args) := Def.const _ _
  exact ((h.imp g).and (g.imp h)).congr (fun _ => iff_iff_implies_and_implies.symm)

/-- On the finite union of the supports of the tests, use the type of the
prescribed entries to find images of the remaining ones simultaneously. -/
theorem finiteMap [Nonempty M] {x y : I → M} (h : Agree L x y) (s : Finset (Test L M)) :
    ∃ v : M → M, (∀ i, v (x i) = y i) ∧ ∀ t ∈ s, t.passes v := by
  let S := s.biUnion (fun t => Finset.univ.image t.args)
  let u (t : s) (k : Fin t.val.n) : S :=
    ⟨t.val.args k, Finset.mem_biUnion.mpr
      ⟨t.val,t.property,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩⟩
  let B := {m : S // ∃ i, x i = m.val}
  let e : B → I := fun m => m.property.choose
  let P := fun (a : B → M) (b : S → M) =>
    (∀ m : B, b m.val = a m) ∧
    (∀ t : s, t.val.form.Realize (b ∘ u t) ↔ t.val.form.Realize t.val.args)
  have hd : Def L (fun a => ∃ b, P a b) := by
    apply Def.ex
    exact (Def.all (fun m : B => defEq L (.inr m.val) (.inl m))).and
      (Def.all (fun t : s => t.val.definable (Sum.inr ∘ u t)))
  have start : ∃ b, P (x ∘ e) b :=
    ⟨Subtype.val,fun m => m.property.choose_spec.symm,fun _ => Iff.rfl⟩
  obtain ⟨b,hb,ht⟩ := (h.test e hd).mp start
  let v := fun m : M => if hs : m ∈ S then b ⟨m,hs⟩ else
    if hx : ∃ i, x i = m then y hx.choose else m
  have eq (m : S) : v m = b m := dite_eq_left m.property
  refine ⟨v,?_,?_⟩
  · intro i
    have hi : ∃ j, x j = x i := ⟨i,rfl⟩
    by_cases hs : x i ∈ S
    · let m : B := ⟨⟨x i,hs⟩,hi⟩
      exact (eq m.val).trans ((hb m).trans (h.eq _ i m.property.choose_spec))
    · simp only [v,dite_eq_right hs,dite_eq_left hi]
      exact h.eq _ _ hi.choose_spec
  · intro t ht'
    let a : s := ⟨t,ht'⟩
    have e' : v ∘ t.args = b ∘ u a := funext fun i => eq (u a i)
    rw [Test.passes,e']
    exact ht a

theorem extend [Nonempty M] {x y : I → M} (h : Agree L x y) :
    ∃ f : M ↪ₑ[L] Up M, ∀ i, f (x i) = diag L (y i) := by
  let P := fun t : Test L M => fun v => (∀ i, v (x i) = y i) ∧ t.passes v
  obtain ⟨v,hv⟩ := select Sum.inl Sum.inl_injective P (by
    intro s
    obtain ⟨v,hv,ht⟩ := finiteMap h s
    exact ⟨v,fun t ht' => ⟨hv,ht t ht'⟩⟩)
  let f : M → Up M := fun m => ((fun t => v t m) : Up M)
  have he {n : ℕ} (φ : L.Formula (Fin n)) (a : Fin n → M) :
      φ.Realize (f ∘ a) ↔ φ.Realize a := by
    apply (Ultraproduct.realize_formula_cast (u := fine M) (M := fun _ => M) φ
      (fun i t => v t (a i))).trans
    exact (eventually_congr ((hv ⟨n,a,φ⟩).mono (fun _ ht => ht.2))).trans eventually_const
  refine ⟨⟨f,@he⟩,fun i => ?_⟩
  let t : Test L M := ⟨1,fun _ => x i,⊤⟩
  exact Quotient.sound (show ∀ᶠ u in (fine M).toFilter, v u (x i) = y i from
    (hv t).mono fun _ ht => ht.1 i)

end
end NTP2Resilience.Tower
