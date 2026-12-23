module
public import Std

/-!
# Coding finite partitions and comparing two orders

An orbit of lists over the empty set suffices to code every row of a grid.
The prefix of parameters may move when identifying the lists. The second
half proves the replacement lemma by separating two finite conjunctions.
-/

namespace Resilience
@[expose] public section
set_option autoImplicit false

/- A small finite-index API, so every tuple below has finite arity. -/
def OneOne {I J : Type} (f : I → J) : Prop := ∀ i j, f i = f j → i = j

class Bounded (I : Type) where
  cap : Nat
  code : I → Nat
  bound : ∀ i, code i < cap
  inj : OneOne code

instance (n : Nat) : Bounded (Fin n) where
  cap := n
  code := Fin.val
  bound := Fin.isLt
  inj := fun _ _ h => Fin.ext h

instance : Bounded Unit where
  cap := 1
  code := fun _ => 0
  bound := fun _ => Nat.zero_lt_succ _
  inj := fun i j _ => by cases i; cases j; rfl

theorem sep {a b c d k : Nat} (hab : a < b) (hc : c < k) :
    a * k + c < b * k + d := by
  have h := Nat.mul_le_mul_right k hab
  rw [Nat.succ_mul] at h
  omega

theorem split {a b c d k : Nat} (hc : c < k) (hd : d < k)
    (e : a * k + c = b * k + d) : a = b ∧ c = d := by
  rcases Nat.lt_trichotomy a b with h|h|h
  · exact False.elim (Nat.ne_of_lt (sep h hc) e)
  · subst b; exact ⟨rfl,by omega⟩
  · exact False.elim (Nat.ne_of_lt (sep h hd) e.symm)

open Bounded
instance prodB (I J : Type) [Bounded I] [Bounded J] : Bounded (I × J) where
  cap := cap I * cap J
  code := fun z => code z.1 * cap J + code z.2
  bound z := sep (d := 0) (bound z.1) (bound z.2)
  inj := by
    intro a b h
    have e := split (bound a.2) (bound b.2) h
    exact Prod.ext (inj _ _ e.1) (inj _ _ e.2)

instance sumB (I J : Type) [Bounded I] [Bounded J] : Bounded (Sum I J) where
  cap := cap I + cap J
  code := fun z => match z with | .inl i => code i | .inr j => cap I + code j
  bound := by
    intro z
    cases z with
    | inl i => simp; have := bound i; omega
    | inr j => simp; exact bound j
  inj := by
    intro a b h
    cases a <;> cases b <;> simp at h ⊢
    · exact inj _ _ h
    · rename_i i j; have := bound i; omega
    · rename_i j i; have := bound i; omega
    · exact inj _ _ h

instance subB {I : Type} [Bounded I] (p : I → Prop) : Bounded (Subtype p) where
  cap := cap I
  code := fun i => code i.val
  bound := fun i => bound i.val
  inj := fun _ _ h => Subtype.ext (inj _ _ h)

@[instance_reducible] def finitePi (n : Nat) (I : Type) [Bounded I] : Bounded (Fin n → I) :=
  match n with
  | 0 => ⟨1, fun _ => 0, fun _ => Nat.zero_lt_succ _,
           fun _ _ _ => funext (fun j => Fin.elim0 j)⟩
  | m+1 =>
    letI := finitePi m I
    let pack := fun f : Fin (m+1) → I => (f 0,fun j : Fin m => f j.succ)
    { cap := cap (I × (Fin m → I))
      code := fun f => code (pack f)
      bound := fun f => bound (pack f)
      inj := by
        intro f g h
        have hg : pack f = pack g := inj _ _ h
        funext j
        exact Fin.cases (congrArg Prod.fst hg)
          (fun t => congrFun (congrArg Prod.snd hg) t) j }

abbrev Path (n : Nat) := Fin n → Fin n
instance pathB (n : Nat) : Bounded (Path n) := finitePi n (Fin n)

/- A TP2 pattern in finite form, with pairwise disjoint instances per row. -/
def Grid {Z P : Type} (R : Z → P → Prop) : Prop :=
  ∀ n : Nat, ∃ t : Fin n → Fin n → P,
    (∀ r i j, i ≠ j → ∀ z, R z (t r i) → R z (t r j) → False) ∧
    (∀ f : Path n, ∃ z, ∀ i, R z (t i (f i)))

theorem codeGrid {Z P : Type} (R : Z → P → Prop)
    (h : ∀ n : Nat, ∃ w : Path n → Z,
      ∀ g : Path n → Fin n, ∃ p : Fin n → P,
        (∀ f, R (w f) (p (g f))) ∧
        (∀ i j, i.val < j.val → ∀ z, R z (p i) → R z (p j) → False)) :
    Grid R := by
  intro n
  obtain ⟨w,hw⟩ := h n
  have hc := fun r : Fin n => hw (fun f => f r)
  refine ⟨fun r => (hc r).choose, ?_, fun f => ⟨w f,fun i => (hc i).choose_spec.1 f⟩⟩
  intro r i j ne z hi hj
  have hn : i.val ≠ j.val := fun he => ne (Fin.ext he)
  rcases Nat.lt_or_gt_of_ne hn with h|h
  · exact (hc r).choose_spec.2 i j h z hi hj
  · exact (hc r).choose_spec.2 j i h z hj hi

/- Automorphisms on the parameter sort, represented by their point maps. -/
structure GroupOn (M : Type) where
  acts : (M → M) → Prop
  one : acts id
  mul : ∀ {s t}, acts s → acts t → acts (s ∘ t)
  inv : ∀ {s}, acts s → ∃ t, acts t ∧ (∀ x, t (s x) = x) ∧ (∀ x, s (t x) = x)

variable {M D U W I J : Type}

def Fix (G : GroupOn M) (d : D → M) (s : M → M) : Prop :=
  G.acts s ∧ (∀ i, s (d i) = d i)

theorem Fix.mul {G : GroupOn M} {d : D → M} {s t : M → M}
    (hs : Fix G d s) (ht : Fix G d t) : Fix G d (s ∘ t) :=
  ⟨G.mul hs.1 ht.1, fun i => by simp [ht.2 i, hs.2 i]⟩

theorem Fix.inv {G : GroupOn M} {d : D → M} {s : M → M}
    (hs : Fix G d s) : ∃ t, Fix G d t ∧ (∀ x, t (s x) = x) ∧ (∀ x, s (t x) = x) := by
  obtain ⟨t,ht,hl,hr⟩ := G.inv hs.1
  refine ⟨t, ⟨ht,?_⟩,hl,hr⟩
  intro i
  simpa only [hs.2 i] using hl (d i)

/- For each pair of finite arities we use two sets of parameter-free
   formulas. The prefix is a variable parameter. Tests.realize uses compactness,
   saturation and homogeneity: if every pair of finite conjunctions
   can be realized simultaneously, realize the two whole orbit types.
   Here z is the shared prototype. The two automorphisms may differ. -/
abbrev Left (M D W : Type) := (W → M) → (D → M) → M → Prop
abbrev Right (M D W U : Type) := (W → M) → (D → M) → (U → M) → Prop
def Both (A : Left M D W) (B : Right M D W U)
    (z : W → M) (p : (D → M) × M × (U → M)) : Prop :=
  A z p.1 p.2.1 ∧ B z p.1 p.2.2

structure Tests (G : GroupOn M) (D W U : Type) where
  left : Left M D W → Prop
  right : Right M D W U → Prop
  left_move : ∀ {A}, left A → ∀ {s}, G.acts s → ∀ z d h,
    A z d h → A (s ∘ z) (s ∘ d) (s h)
  right_move : ∀ {B}, right B → ∀ {s}, G.acts s → ∀ z d u,
    B z d u → B (s ∘ z) (s ∘ d) (s ∘ u)
  left_top : left (fun _ _ _ => True)
  right_top : right (fun _ _ _ => True)
  left_and : ∀ {A B}, left A → left B → left (fun z d h => A z d h ∧ B z d h)
  right_and : ∀ {A B}, right A → right B → right (fun z d u => A z d u ∧ B z d u)
  -- Two separate one-tuple homogeneity hypotheses. We use all formulas,
  -- including negations, so the indicated inclusions give equality of types.
  homL : ∀ (d : D → M) (z y : W → M) (h b : M),
    (∀ A, left A → A z d h → A y d b) →
    ∃ s, Fix G d s ∧ s h = b ∧ s ∘ z = y
  homR : ∀ (d : D → M) (z y : W → M) (u v : U → M),
    (∀ B, right B → B z d u → B y d v) →
    ∃ t, Fix G d t ∧ t ∘ u = v ∧ t ∘ z = y
  -- Saturation for a collection of formulas over the fixed d,b,v.
  -- Each finite subcollection is a list on each side.
  sat : ∀ (d : D → M) (b : M) (v : U → M)
      (P : Left M D W → Prop) (Q : Right M D W U → Prop),
    (∀ A, P A → left A) → (∀ B, Q B → right B) →
    (∀ (l : List (Subtype P)) (r : List (Subtype Q)), ∃ y,
       (∀ a ∈ l, a.val y d b) ∧ (∀ c ∈ r, c.val y d v)) →
    ∃ y, (∀ A, P A → A y d b) ∧ (∀ B, Q B → B y d v)

theorem Tests.realize {G : GroupOn M} (L : Tests G D W U)
    (d : D → M) (z : W → M) (h : M) (u : U → M) (b : M) (v : U → M)
    (nonempty : ∀ A B, L.left A → L.right B → A z d h → B z d u →
      ∃ y, A y d b ∧ B y d v) :
    ∃ s t, Fix G d s ∧ Fix G d t ∧ s h = b ∧ t ∘ u = v ∧ s ∘ z = t ∘ z := by
  let P := fun A => L.left A ∧ A z d h
  let Q := fun B => L.right B ∧ B z d u
  have packL (l : List (Subtype P)) :
      ∃ A, P A ∧ ∀ y, A y d b → ∀ a ∈ l, a.val y d b := by
    induction l with
    | nil => exact ⟨_,⟨L.left_top,trivial⟩,fun _ _ _ ha => by simp at ha⟩
    | cons a l ih =>
      obtain ⟨A,⟨ha,pa⟩,aux⟩ := ih
      refine ⟨_,⟨L.left_and a.property.1 ha,⟨a.property.2,pa⟩⟩,?_⟩
      intro y hy f hf
      rcases List.mem_cons.mp hf with hf|hf
      · subst f; exact hy.1
      · exact aux y hy.2 f hf
  have packR (r : List (Subtype Q)) :
      ∃ B, Q B ∧ ∀ y, B y d v → ∀ c ∈ r, c.val y d v := by
    induction r with
    | nil => exact ⟨_,⟨L.right_top,trivial⟩,fun _ _ _ hc => by simp at hc⟩
    | cons c r ih =>
      obtain ⟨B,⟨hb,pb⟩,aux⟩ := ih
      refine ⟨_,⟨L.right_and c.property.1 hb,⟨c.property.2,pb⟩⟩,?_⟩
      intro y hy f hf
      rcases List.mem_cons.mp hf with hf|hf
      · subst f; exact hy.1
      · exact aux y hy.2 f hf
  have finiteSat : ∀ (l : List (Subtype P)) (r : List (Subtype Q)), ∃ y,
       (∀ a ∈ l, a.val y d b) ∧ (∀ c ∈ r, c.val y d v) := by
    intro l r
    obtain ⟨A,⟨ha,pa⟩,al⟩ := packL l
    obtain ⟨B,⟨hb,pb⟩,br⟩ := packR r
    obtain ⟨y,hy,hv⟩ := nonempty A B ha hb pa pb
    exact ⟨y,al y hy,br y hv⟩
  obtain ⟨y,hl,hr⟩ := L.sat d b v P Q (fun _ e => e.1) (fun _ e => e.1) finiteSat
  obtain ⟨s,hs,sh,sz⟩ := L.homL d z y h b (fun A ha pa => hl A ⟨ha,pa⟩)
  obtain ⟨t,ht,tu,tz⟩ := L.homR d z y u v (fun B hb pb => hr B ⟨hb,pb⟩)
  exact ⟨s,t,hs,ht,sh,tu,sz.trans tz.symm⟩

def Tame {G : GroupOn M} (L : Tests G D W U) : Prop :=
  ∀ A B, L.left A → L.right B → ¬Grid (Both A B)

/- Index bookkeeping. A slot has a time and a position. Expand it
   lexicographically by a band and a phase before time, and a copy
   index after position. We require distinct times and positions in
   every pattern to which we apply two-order indiscernibility. -/
structure Slot where
  t : Nat
  p : Nat

structure Key where
  band : Nat
  phase : Nat
  slot : Slot
  copy : Nat

def Time (x y : Key) : Prop :=
  x.band < y.band ∨ (x.band = y.band ∧
    (x.phase < y.phase ∨ (x.phase = y.phase ∧ x.slot.t < y.slot.t)))

def Pos (x y : Key) : Prop :=
  x.slot.p < y.slot.p ∨ (x.slot.p = y.slot.p ∧ x.copy < y.copy)

def Clean (w : I → Slot) : Prop :=
  OneOne (fun i => (w i).t) ∧ OneOne (fun i => (w i).p)

def Apart (u : I → Slot) (w : J → Slot) : Prop :=
  (∀ i j, (u i).t < (w j).t) ∧ ∀ i j, (u i).p ≠ (w j).p

def imageAt (r k f : Nat) (p : Slot) : Key := ⟨r,k,p,f⟩
def base := imageAt 0 0 0

def Join (x : I → Key) (y : J → Key) : Sum I J → Key
  | .inl i => x i
  | .inr j => y j

def Valid (l : I → Key) : Prop :=
  ∀ i j, i ≠ j → (Time (l i) (l j) ∨ Time (l j) (l i)) ∧
                 (Pos (l i) (l j) ∨ Pos (l j) (l i))

def Matches (l r : I → Key) : Prop :=
  ∀ i j, (Time (l i) (l j) ↔ Time (r i) (r j)) ∧
         (Pos (l i) (l j) ↔ Pos (r i) (r j))

theorem Valid.congr {l r : I → Key} (hv : Valid l) (hm : Matches l r) : Valid r := by
  intro i j ne
  rw [←(hm i j).1, ←(hm j i).1, ←(hm i j).2, ←(hm j i).2]
  exact hv i j ne

theorem validJoin {u : I → Slot} {w : J → Slot} (hu : Clean u) (hw : Clean w)
    (ha : Apart u w) : Valid (Join (base ∘ u) (base ∘ w)) := by
  rcases hu with ⟨ut,up⟩
  rcases hw with ⟨wt,wp⟩
  rcases ha with ⟨time,pos⟩
  intro i j ne
  cases i <;> cases j <;> simp [Join,Time,Pos,base,imageAt] at ne ⊢
  · exact ⟨Nat.lt_or_gt_of_ne (fun e => ne (ut _ _ e)), Nat.lt_or_gt_of_ne (fun e => ne (up _ _ e))⟩
  · exact ⟨Or.inl (time _ _), Nat.lt_or_gt_of_ne (pos _ _)⟩
  · exact ⟨Or.inr (time _ _), Nat.lt_or_gt_of_ne (Ne.symm (pos _ _))⟩
  · exact ⟨Nat.lt_or_gt_of_ne (fun e => ne (wt _ _ e)), Nat.lt_or_gt_of_ne (fun e => ne (wp _ _ e))⟩

theorem phaseJoin {u : I → Slot} {w : J → Slot} (ha : Apart u w)
    {r k f r' k' f' : Nat} (before : r < r' ∨ (r = r' ∧ k < k')) :
    Matches (Join (base ∘ u) (base ∘ w))
      (Join (imageAt r k f ∘ u) (imageAt r' k' f' ∘ w)) := by
  intro i j
  cases i <;> cases j <;> simp [Join,Time,Pos,base,imageAt]
  · rename_i i j
    have ht := ha.1 i j
    have hp := ha.2 i j
    omega
  · rename_i i j
    have ht := ha.1 j i
    have hp := ha.2 j i
    omega

/- A tail of the two-order array over a fixed prefix d. move is the
   two-order EM property. forget is only over the empty set. switch
   changes one point over d and earlier a-points. -/
structure Frame (G : GroupOn M) (d : D → M) where
  a : Key → M
  b : Key → M
  move : ∀ {I : Type} [Bounded I] {l r : I → Key}, Valid l → Matches l r →
    ∃ s, Fix G d s ∧ (∀ i, s (a (l i)) = a (r i)) ∧ (∀ i, s (b (l i)) = b (r i))
  forget : ∀ {I : Type} [Bounded I] {l r : I → Key},
    OneOne (fun i => ((l i).slot.p,(l i).copy)) →
    (∀ i, ((l i).slot.p,(l i).copy) = ((r i).slot.p,(r i).copy)) →
    ∃ s, G.acts s ∧ ∀ i, s (a (l i)) = a (r i)
  switch : ∀ i, ∃ s, Fix G d s ∧ s (a i) = b i ∧ ∀ j, Time j i → s (a j) = a j

def single (h : Slot) : Unit → Slot := fun _ => h

theorem cleanSingle (h : Slot) : Clean (single h) := by
  constructor <;> intro i j _ <;> cases i <;> cases j <;> rfl

variable {G : GroupOn M} {d : D → M}

def takeA (F : Frame G d) (l : I → Slot) : I → M := F.a ∘ base ∘ l
def firstB (F : Frame G d) (h : Slot) := F.b (imageAt 0 2 0 h)
def laterV (F : Frame G d) (u : I → Slot) := F.a ∘ imageAt 1 0 0 ∘ u

theorem moveTwo [Bounded I] [Bounded J] (F : Frame G d)
    {u : I → Slot} {w : J → Slot} (hu : Clean u) (hw : Clean w) (ha : Apart u w)
    {r k f r' k' f' : Nat} (hb : r < r' ∨ (r = r' ∧ k < k')) :
    ∃ s, Fix G d s ∧ s ∘ takeA F u = F.a ∘ imageAt r k f ∘ u ∧
                    s ∘ takeA F w = F.a ∘ imageAt r' k' f' ∘ w := by
  obtain ⟨s,hs,m,_⟩ := F.move (validJoin hu hw ha) (phaseJoin (f:=f) (f':=f') ha hb)
  exact ⟨s,hs,funext (fun i => m (.inl i)),funext (fun j => m (.inr j))⟩

theorem movedLeft [Bounded W] (F : Frame G d)
    {w : W → Slot} {h : Slot} (hw : Clean w) (ha : Apart w (single h))
    (r f : Nat) :
    ∃ s, Fix G d s ∧ s ∘ takeA F w = F.a ∘ imageAt r 1 f ∘ w ∧
                      s (F.a (base h)) = F.b (imageAt r 2 0 h) := by
  obtain ⟨s,hs,m,e⟩ := moveTwo F hw (cleanSingle h) ha
      (r:=r) (k:=1) (f:=f) (r':=r) (k':=2) (f':=0) (Or.inr ⟨rfl,by decide⟩)
  obtain ⟨t,ht,te,tm⟩ := F.switch (imageAt r 2 0 h)
  refine ⟨t ∘ s,ht.mul hs,?_,?_⟩
  · change t ∘ (s ∘ takeA F w) = _
    rw [m]
    exact funext (fun i => tm _ (Or.inr ⟨rfl,Or.inl (by exact Nat.lt_succ_self 1)⟩))
  · have he : s (F.a (base h)) = F.a (imageAt r 2 0 h) := congrFun e ()
    exact (congrArg t he).trans te

theorem movedCross [Bounded U] (F : Frame G d)
    {u : U → Slot} {h : Slot} (hu : Clean u) (hp : ∀ j, h.p < (u j).p)
    {i j : Nat} (hij : i < j) :
    ∃ s, Fix G d s ∧ s (firstB F h) = F.b (imageAt i 2 0 h) ∧
      s ∘ laterV F u = F.a ∘ imageAt j 0 0 ∘ u := by
  let h' : Slot := ⟨0,h.p⟩
  let u' := fun l => Slot.mk ((u l).t + 1) (u l).p
  have hu' : Clean u' :=
    ⟨fun x y e => hu.1 _ _ (Nat.add_right_cancel e),hu.2⟩
  have ha : Apart (single h') u' :=
    ⟨fun _ l => Nat.zero_lt_succ (u l).t,fun _ l => Nat.ne_of_lt (hp l)⟩
  let P := fun r k => Join (imageAt r 2 0 ∘ single h) (imageAt k 0 0 ∘ u)
  have hom : ∀ {r k : Nat}, r < k →
      Matches (Join (base ∘ single h') (base ∘ u')) (P r k) := by
    intro r k hr x y
    cases x <;> cases y <;> simp [P,Join,Time,Pos,single,base,imageAt,h',u'] <;> omega
  have v := (validJoin (cleanSingle h') hu' ha).congr (hom (r:=0) (k:=1) (by decide))
  have match' : Matches (P 0 1) (P i j) := by
    intro x y
    have t := hom (r:=0) (k:=1) (by decide) x y
    have t' := hom hij x y
    exact ⟨t.1.symm.trans t'.1,t.2.symm.trans t'.2⟩
  obtain ⟨s,hs,ma,mb⟩ := F.move v match'
  exact ⟨s,hs,mb (.inl ()),funext (fun l => ma (.inr l))⟩

/- Fixed list of test tuples for all partitions g. Time order varies,
   every position is literally unchanged. Here the transporting
   automorphism may move d. -/
def copyZ (F : Frame G d) (w : W → Slot) {n : Nat}
    (r : Nat) (f : Path n) := F.a ∘ imageAt r 1 (code f) ∘ w

theorem align [Bounded W] (F : Frame G d) {w : W → Slot} (hw : Clean w)
    {n : Nat} (g : Path n → Fin n) :
    ∃ s, G.acts s ∧ ∀ f, s ∘ copyZ F w (g f).val f = copyZ F w 0 f := by
  let l := fun v : Path n × W => imageAt (g v.1).val 1 (code v.1) (w v.2)
  let r := fun v : Path n × W => imageAt 0 1 (code v.1) (w v.2)
  have hi : OneOne (fun i => ((l i).slot.p,(l i).copy)) := by
    intro i j e
    exact Prod.ext (inj _ _ (congrArg Prod.snd e)) (hw.2 _ _ (congrArg Prod.fst e))
  obtain ⟨s,hs,e⟩ := F.forget (l:=l) (r:=r) hi (fun _ => rfl)
  exact ⟨s,hs,fun f => funext (fun k => e (f,k))⟩

theorem cancelOn {s t : M → M} (h : ∀ x, t (s x) = x) (a : I → M) :
    t ∘ (s ∘ a) = a := funext (fun i => h (a i))

/- The finite inconsistency argument in the replacement lemma.
   The prototype has b FIRST, whereas the diagonal copies of b are LAST.
   The mixed comparison is made only between different groups. -/
theorem formulaIntersection [Bounded W] [Bounded U] (F : Frame G d)
    {w : W → Slot} {h : Slot} {u : U → Slot}
    (hw : Clean w) (hu : Clean u) (hwh : Apart w (single h))
    (huw : Apart u w) (hp : ∀ j, h.p < (u j).p)
    (A : Left M D W) (B : Right M D W U)
    (ma : ∀ {s}, G.acts s → ∀ z d h, A z d h → A (s ∘ z) (s ∘ d) (s h))
    (mb : ∀ {s}, G.acts s → ∀ z d u, B z d u → B (s ∘ z) (s ∘ d) (s ∘ u))
    (tame : ¬Grid (Both A B))
    (pa : A (takeA F w) d (F.a (base h))) (pb : B (takeA F w) d (takeA F u)) :
    ∃ y, A y d (firstB F h) ∧ B y d (laterV F u) := by
  apply Classical.byContradiction
  intro bad
  apply tame
  apply codeGrid (Both A B)
  intro n
  refine ⟨fun f => copyZ F w 0 f, ?_⟩
  intro g
  let b := fun i : Fin n => F.b (imageAt i.val 2 0 h)
  let v := fun i : Fin n => F.a ∘ imageAt i.val 0 0 ∘ u
  have diag : ∀ f, A (copyZ F w (g f).val f) d (b (g f)) ∧
                   B (copyZ F w (g f).val f) d (v (g f)) := by
    intro f
    obtain ⟨s,hs,sz,sb⟩ := movedLeft F hw hwh (g f).val (code f)
    obtain ⟨t,ht,tv,tz⟩ := moveTwo F hu hw huw (r:=(g f).val) (r':=(g f).val)
      (k:=0) (k':=1) (f:=0) (f':=code f) (Or.inr ⟨rfl,by decide⟩)
    have pa' := ma hs.1 _ _ _ pa
    have pb' := mb ht.1 _ _ _ pb
    rw [show s ∘ d = d from funext hs.2, sz, sb] at pa'
    rw [show t ∘ d = d from funext ht.2, tz, tv] at pb'
    exact ⟨pa',pb'⟩
  have cross : ∀ i j : Fin n, i.val < j.val → ∀ y, A y d (b i) → B y d (v j) → False := by
    intro i j ij y hy hz
    obtain ⟨s,hs,sb,sv⟩ := movedCross F hu hp ij
    obtain ⟨t,ht,e,_⟩ := hs.inv
    have pa' := ma ht.1 _ _ _ hy
    have pb' := mb ht.1 _ _ _ hz
    change s (firstB F h) = b i at sb
    change s ∘ laterV F u = v j at sv
    rw [show t ∘ d = d from funext ht.2, ←sb,e] at pa'
    rw [show t ∘ d = d from funext ht.2, ←sv,cancelOn e] at pb'
    exact bad ⟨_,pa',pb'⟩
  obtain ⟨s,hs,aligned⟩ := align F hw g
  refine ⟨fun i => (s ∘ d,s (b i),s ∘ v i),?_,?_⟩
  · intro f
    have pa' := ma hs _ _ _ (diag f).1
    have pb' := mb hs _ _ _ (diag f).2
    rw [aligned f] at pa' pb'
    exact ⟨pa',pb'⟩
  · intro i j hij z hi hj
    obtain ⟨t,ht,e,_⟩ := G.inv hs
    have pa' : A (t ∘ z) (t ∘ (s ∘ d)) (t (s (b i))) := ma ht _ _ _ hi.1
    have pb' : B (t ∘ z) (t ∘ (s ∘ d)) (t ∘ (s ∘ v j)) := mb ht _ _ _ hj.2
    rw [cancelOn e,e] at pa'
    rw [cancelOn e,cancelOn e] at pb'
    exact cross i j hij _ pa' pb'

/- the replacement lemma, with a fixed representative of each orbit.  The automorphism
   r puts the new U first in time while fixing W pointwise. The separate
   automorphism s sends the old h and the new block onto the bad prototype.
   Conjugate or transport by a prefix-fixing map for any other realization. -/
theorem replacement [Bounded W] [Bounded U] (F : Frame G d)
    (L : Tests G D W U) (tame : Tame L)
    {w : W → Slot} {h : Slot} {u : U → Slot}
    (hw : Clean w) (hu : Clean u) (hwh : Apart w (single h))
    (huw : Apart u w) (hp : ∀ j, h.p < (u j).p) :
    ∃ r s, Fix G d r ∧ Fix G d s ∧
       (∀ k, r (takeA F w k) = takeA F w k) ∧
       s (F.a (base h)) = firstB F h ∧
       (∀ j, s (r (takeA F u j)) = laterV F u j) := by
  obtain ⟨s,t,hs,ht,sh,tu,st⟩ :=
    L.realize d (takeA F w) (F.a (base h)) (takeA F u) (firstB F h) (laterV F u)
      (fun A B la lb => formulaIntersection F hw hu hwh huw hp A B
        (L.left_move la) (L.right_move lb) (tame A B la lb))
  obtain ⟨q,hq,qs,sq⟩ := hs.inv
  refine ⟨q ∘ t,s,hq.mul ht,hs,?_,sh,?_⟩
  · intro k
    exact (congrArg q (congrFun st k).symm).trans (qs _)
  · intro j
    exact (sq _).trans (congrFun tu j)

end
end Resilience
