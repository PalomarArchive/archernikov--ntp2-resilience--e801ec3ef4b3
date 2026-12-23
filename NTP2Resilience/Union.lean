module
public import NTP2Resilience.Step
public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# The union of an elementary chain

Map each stage into the ultraproduct along the cofinite direction on ℕ.
The union of the images is elementary by the Tarski–Vaught test.
-/

open FirstOrder FirstOrder.Language Filter
namespace NTP2Resilience.Tower
@[expose] public section

variable {L : Language.{0,0}} {T : L.Theory} {I V : Type}

theorem finiteStage {X : ℕ → Set V} (inc : ∀ n, X n ⊆ X (n+1))
    [Finite I] (a : I → V) (h : ∀ i, ∃ n, a i ∈ X n) :
    ∃ n, ∀ i, a i ∈ X n := by
  choose f hf using h
  obtain ⟨n,hn⟩ := (Set.finite_range f).bddAbove
  have mono : Monotone X := monotone_nat_of_le_succ inc
  exact ⟨n,fun i => mono (hn (Set.mem_range_self i)) (hf i)⟩

variable (A : ℕ → T.ModelType.{0,0,0}) (d : ∀ n, A n ↪ₑ[L] A (n+1))

noncomputable def along {n m : ℕ} (h : n ≤ m) : A n ↪ₑ[L] A m :=
  Nat.leRec (motive := fun m _ => A n ↪ₑ[L] A m) (ElementaryEmbedding.refl L (A n))
    (fun {j} _ f => (d j).comp f) h

theorem along_next {n m : ℕ} (h : n ≤ m) (a : A n) :
    along A d (Nat.le_succ_of_le h) a = d m (along A d h a) := by
  unfold along
  rw [Nat.leRec_succ _ _ h]
  rfl

theorem along_step {n m : ℕ} (h : n+1 ≤ m) (a : A n) :
    along A d h (d n a) = along A d (Nat.le_of_succ_le h) a := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [along_next A d (le_refl n)]
    unfold along
    rw [Nat.leRec_self,Nat.leRec_self]
    rfl
  | succ k hk ih =>
    rw [along_next A d hk,along_next A d (Nat.le_of_succ_le hk),ih]

noncomputable def stream (n : ℕ) (a : A n) (m : ℕ) : A m :=
  if h : n ≤ m then along A d h a else Classical.arbitrary (A m)

abbrev Product (A : ℕ → T.ModelType.{0,0,0}) :=
  (hyperfilter ℕ).toFilter.Product (fun n => (A n : Type))

noncomputable def intoProduct (n : ℕ) : A n ↪ₑ[L] Product A where
  toFun a := (stream A d n a : Product A)
  map_formula' := by
    intro k φ x
    apply (Ultraproduct.realize_formula_cast (M := fun m => (A m : Type))
      (u := hyperfilter ℕ) φ (fun i => stream A d n (x i))).trans
    apply Iff.trans _ (eventually_const (p := φ.Realize x) (f := (hyperfilter ℕ).toFilter))
    apply eventually_congr
    filter_upwards [cofinitely n] with m hm
    have h := hm.le
    simp only [stream,dite_eq_left h]
    exact (along A d h).map_formula φ x

theorem step (n : ℕ) (a : A n) :
    intoProduct A d (n+1) (d n a) = intoProduct A d n a := by
  apply Quotient.sound
  change ∀ᶠ m in (hyperfilter ℕ).toFilter,
    stream A d (n+1) (d n a) m = stream A d n a m
  filter_upwards [cofinitely n] with m hm
  simp only [stream,dite_eq_left hm.le,dite_eq_left (show n+1 ≤ m from hm)]
  exact along_step A d hm a

theorem chainUnion :
    ∃ (H : T.ModelType.{0,0,0}) (j : ∀ n, A n ↪ₑ[L] H),
      (∀ n a, j (n+1) (d n a) = j n a) ∧ ∀ x : H, ∃ n, x ∈ Set.range (j n) := by
  let f := intoProduct A d
  let X := fun n => Set.range (f n)
  let S : Set (Product A) := {x | ∃ n, x ∈ X n}
  have inc : ∀ n, X n ⊆ X (n+1) := by
    rintro n _ ⟨a,rfl⟩
    exact ⟨_,step A d n a⟩
  have finite {k : ℕ} (a : Fin k → Product A) (ha : ∀ i, a i ∈ S) :
      ∃ n, ∃ b : Fin k → A n, (f n) ∘ b = a := by
    obtain ⟨n,h⟩ := finiteStage inc a ha
    choose b hb using h
    exact ⟨n,b,funext hb⟩
  have closed {k : ℕ} (g : L.Functions k) : ClosedUnder g S := by
    intro a ha
    obtain ⟨n,b,rfl⟩ := finite a ha
    exact ⟨n,_,(f n).map_fun g b⟩
  let B : L.Substructure (Product A) := ⟨S,@closed⟩
  have tv (k : ℕ) (φ : L.BoundedFormula Empty (k+1)) (x : Fin k → B) (a : Product A)
      (ha : φ.Realize default (Fin.snoc (Subtype.val ∘ x) a)) :
      ∃ b : B, φ.Realize default (Fin.snoc (Subtype.val ∘ x) (b : Product A)) := by
    obtain ⟨n,y,hy⟩ := finite (Subtype.val ∘ x) (fun i => (x i).property)
    rw [←hy] at ha ⊢
    have emp : f n ∘ (default : Empty → A n) = default := Subsingleton.elim _ _
    have h := (f n).map_boundedFormula φ.ex default y
    rw [emp,BoundedFormula.realize_ex,BoundedFormula.realize_ex] at h
    obtain ⟨b,hb⟩ := h.mp ⟨a,ha⟩
    refine ⟨⟨f n b,n,b,rfl⟩,?_⟩
    have h' := ((f n).map_boundedFormula φ default (Fin.snoc y b)).mpr hb
    rw [emp,Fin.comp_snoc] at h'
    exact h'
  let H := B.toElementarySubstructure tv
  let j (n : ℕ) : A n ↪ₑ[L] H :=
    { toFun := fun a => ⟨f n a,n,a,rfl⟩
      map_formula' := by
        intro k φ x
        exact (H.subtype.map_formula φ (fun i => ⟨f n (x i),n,x i,rfl⟩)).symm.trans
          ((f n).map_formula φ x) }
  have : H ⊨ T := ((j 0).theory_model_iff T).mp inferInstance
  refine ⟨.of T H,j,fun n a => Subtype.ext (step A d n a),?_⟩
  intro x
  obtain ⟨n,a,ha⟩ := (show ∃ n, x.val ∈ X n from x.property)
  exact ⟨n,a,Subtype.ext ha⟩

end
end NTP2Resilience.Tower
