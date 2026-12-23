module
public import NTP2Resilience.Reservoir
public import Mathlib.Data.Finset.Sum

/-!
# The two types in the replacement lemma

Tests are exactly the parameter-free definable relations on the three
lists of variables. The common middle tuple must realize both types over
one fixed prefix. We quantify its real coordinates simultaneously.
-/

open FirstOrder FirstOrder.Language Resilience
namespace NTP2Resilience.ResProof
@[expose] public section

variable {L : Language.{0,0}} {I M β D W U : Type} [L.Structure M]

abbrev Coord (W D U β : Type) := (W × β) ⊕ (D × β) ⊕ (U × β)

def join (z : W → β → M) (d : D → β → M) (u : U → β → M) : Coord W D U β → M :=
  Sum.elim (Function.uncurry z) (Sum.elim (Function.uncurry d) (Function.uncurry u))

theorem join_comp (z : W → β → I) (d : D → β → I) (u : U → β → I) (v : I → M) :
    join (fun i => v ∘ z i) (fun i => v ∘ d i) (fun i => v ∘ u i) = v ∘ join z d u :=
  funext fun i => by rcases i with _|_|_ <;> rfl

/-- Definability after arbitrary substitutions of real coordinates. -/
def ThreeDef (L : Language.{0,0}) {M : Type} [L.Structure M]
    (P : Right (β → M) D W U) : Prop :=
  ∀ {J : Type} (z : W → β → J) (d : D → β → J) (u : U → β → J),
    Def L (fun v => P (fun i => v ∘ z i) (fun i => v ∘ d i) (fun i => v ∘ u i))

def OneDef (L : Language.{0,0}) {M : Type} [L.Structure M]
    (P : Left (β → M) D W) : Prop :=
  ThreeDef L (U := Unit) (fun z d u => P z d (u ()))

theorem moveThree {P : Right (β → M) D W U} (h : ThreeDef L P)
    {s : (β → M) → β → M} (hs : (group L M β).acts s) (z : W → β → M)
    (d : D → β → M) (u : U → β → M) (hp : P z d u) :
    P (s ∘ z) (s ∘ d) (s ∘ u) := by
  obtain ⟨σ,rfl⟩ := hs
  obtain ⟨φ,hφ⟩ := h (J := Coord W D U β)
    (fun i j => .inl (i,j)) (fun i j => .inr (.inl (i,j))) (fun i j => .inr (.inr (i,j)))
  exact (hφ (σ ∘ join z d u)).mp
    ((σ.toElementaryEmbedding.map_formula φ (join z d u)).mpr ((hφ _).mpr hp))

theorem formulaThree (t : I → Coord W D U β) (φ : L.Formula I) :
    ThreeDef L (fun (z : W → β → M) d u => φ.Realize (join z d u ∘ t)) := by
  intro J z d u
  refine ⟨φ.relabel (join z d u ∘ t),fun v => ?_⟩
  simp only [Formula.realize_relabel,join_comp]
  rfl

theorem homThree (C : Tower.Chain L M) [Finite β] [Finite D] [Finite W] [Finite U]
    (d : D → β → M) (z y : W → β → M) (u v : U → β → M)
    (h : ∀ R, ThreeDef L R → R z d u → R y d v) :
    ∃ s, Fix (group L M β) d s ∧ s ∘ u = v ∧ s ∘ z = y := by
  have he : Tower.Agree L (join z d u) (join y d v) := by
    intro A _ t φ
    constructor
    · exact h (fun l p r => φ.Realize (join l p r ∘ t)) (formulaThree (M := M) t φ)
    · intro hp
      by_contra hn
      exact Formula.realize_not.mp
        (h (fun l p r => φ.not.Realize (join l p r ∘ t)) (formulaThree (M := M) t φ.not) (Formula.realize_not.mpr hn)) hp
  obtain ⟨σ,hσ⟩ := C.finiteAuto _ _ he
  exact ⟨_,⟨⟨σ,rfl⟩,fun i => funext fun j => hσ (.inr (.inl (i,j)))⟩,
    funext fun i => funext fun j => hσ (.inr (.inr (i,j))),
    funext fun i => funext fun j => hσ (.inl (i,j))⟩

theorem satThree (C : Tower.Chain L M) [Finite β] [Finite D] [Finite W] [Finite U]
    (d : D → β → M) (b : β → M) (v : U → β → M)
    (P : Left (β → M) D W → Prop) (Q : Right (β → M) D W U → Prop)
    (hp : ∀ A, P A → OneDef L A) (hq : ∀ B, Q B → ThreeDef L B)
    (hf : ∀ (l : List (Subtype P)) (r : List (Subtype Q)), ∃ y,
       (∀ a ∈ l, a.val y d b) ∧ (∀ c ∈ r, c.val y d v)) :
    ∃ y, (∀ A, P A → A y d b) ∧ (∀ B, Q B → B y d v) := by
  let J := Coord D Unit U β
  let a : J → M := join d (fun _ => b) v
  let Z := J ⊕ (W × β)
  let zz : W → β → Z := fun i j => .inr (i,j)
  let dd : D → β → Z := fun i j => .inl (.inl (i,j))
  let bb : Unit → β → Z := fun i j => .inl (.inr (.inl (i,j)))
  let vv : U → β → Z := fun i j => .inl (.inr (.inr (i,j)))
  let F : Subtype P ⊕ Subtype Q → (Z → M) → Prop := Sum.elim
    (fun t w => t.val (fun i => w ∘ zz i) (fun i => w ∘ dd i) (w ∘ bb ()))
    (fun t w => t.val (fun i => w ∘ zz i) (fun i => w ∘ dd i) (fun i => w ∘ vv i))
  have hd (i) : Def L (F i) := by
    rcases i with i|i
    · exact hp _ i.property zz dd bb
    · exact hq _ i.property zz dd vv
  obtain ⟨n,hn⟩ := Tower.finiteStage C.inc a (fun _ => C.cover _)
  obtain ⟨y,_,hy⟩ := realizeDef C n a hn F hd (by
    intro s
    obtain ⟨y,hy,hz⟩ := hf s.toLeft.toList s.toRight.toList
    refine ⟨Function.uncurry y,?_⟩
    rintro (i|i) hi
    · exact hy i (Finset.mem_toList.mpr (Finset.mem_toLeft.mpr hi))
    · exact hz i (Finset.mem_toList.mpr (Finset.mem_toRight.mpr hi)))
  exact ⟨Function.curry y,fun A h => hy (.inl ⟨A,h⟩),fun B h => hy (.inr ⟨B,h⟩)⟩

def tests (C : Tower.Chain L M) (β D W U : Type) [Finite β] [Finite D] [Finite W] [Finite U] :
    Tests (group L M β) D W U where
  left := OneDef L
  right := ThreeDef L
  left_move := by
    intro A h s hs z d b
    exact moveThree (P := fun z d (u : Unit → β → M) => A z d (u ())) h hs z d (fun _ => b)
  right_move := by
    intro B h s hs
    exact moveThree (P := B) h hs
  left_top := fun _ _ _ => Def.const _ _
  right_top := fun _ _ _ => Def.const _ _
  left_and h g := fun z d u => (h z d u).and (g z d u)
  right_and h g := fun z d u => (h z d u).and (g z d u)
  homL := by
    intro d z y h b e
    obtain ⟨s,hs,sh,sz⟩ := homThree C d z y (fun _ : Unit => h) (fun _ => b)
      (fun R hr => e (fun z d a => R z d (fun _ => a))
        (fun z d u => hr z d (fun _ => u ())))
    exact ⟨s,hs,congrFun sh (),sz⟩
  homR := homThree C
  sat := satThree C

end
end NTP2Resilience.ResProof
