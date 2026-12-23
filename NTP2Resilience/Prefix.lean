module
public import NTP2Resilience.Schedule

/-!
# The maximal consistent prefix and the fixed selector formula

The first transition from a good prefix to a bad one determines the
length of the test tuples. It is independent of every grid size.
-/

namespace Resilience
@[expose] public section
set_option autoImplicit false
open Bounded
variable {M D U W I J X : Type} {G : GroupOn M} {d : D → M}
variable {F : Frame G d} {R : Incidence G X} {ell : Nat}
/- Removing the hypotheses about the prefix.
   Work on the array supplied by the two-order lemma. We require a switch over both
   a and b at earlier points, as in that lemma. The remaining two
   assumptions concern consistency of increasing finite a-patterns
   and inconsistency of some initial list of b-points. -/
def noD (M : Type) : Fin 0 → M := fun i => Fin.elim0 i
abbrev Raw (G : GroupOn M) := Frame G (noD M)

def Earlier (A : Raw G) : Prop :=
  ∀ i, ∃ s, G.acts s ∧ s (A.a i) = A.b i ∧
    ∀ j, Time j i → s (A.a j) = A.a j ∧ s (A.b j) = A.b j

def headAt (i : Nat) := base ⟨i,i⟩
def headB (A : Raw G) (m : Nat) (i : Fin m) := A.b (headAt i.val)
def shift (m : Nat) (k : Key) : Key :=
  ⟨k.band,k.phase,⟨m+k.slot.t,m+k.slot.p⟩,k.copy⟩

theorem headFirst (m : Nat) (i : Fin m) (k : Key) :
    Time (headAt i.val) (shift m k) ∧ Pos (headAt i.val) (shift m k) := by
  simp [headAt,shift,base,imageAt,Time,Pos]
  omega

theorem pastHead (m : Nat) (i : Fin m) (k : Key) :
    ¬Time (shift m k) (headAt i.val) ∧ ¬Pos (shift m k) (headAt i.val) := by
  simp [headAt,shift,base,imageAt,Time,Pos]
  omega

theorem shiftMatch (m : Nat) (x y : Key) :
    (Time (shift m x) (shift m y) ↔ Time x y) ∧
    (Pos (shift m x) (shift m y) ↔ Pos x y) := by simp [Time,Pos,shift]

def extend (m : Nat) (l : I → Key) : Sum (Fin m) I → Key :=
  Join (fun i : Fin m => headAt i.val) (shift m ∘ l)

theorem validExt (m : Nat) {l : I → Key} (vl : Valid l) : Valid (extend m l) := by
  intro i j ne
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have nej : i.val ≠ j.val := fun e => ne (congrArg Sum.inl (Fin.ext e))
      simp [extend,Join,headAt,base,imageAt,Pos,Time]
      omega
    | inr j => exact ⟨Or.inl (headFirst m i (l j)).1,Or.inl (headFirst m i (l j)).2⟩
  | inr i =>
    cases j with
    | inl j => exact ⟨Or.inr (headFirst m j (l i)).1,Or.inr (headFirst m j (l i)).2⟩
    | inr j =>
      have v := vl i j (fun e => ne (congrArg Sum.inr e))
      simpa only [extend,Join,Function.comp_apply,(shiftMatch m _ _).1,(shiftMatch m _ _).2] using v

theorem matchExt (m : Nat) {l r : I → Key} (hm : Matches l r) :
    Matches (extend m l) (extend m r) := by
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact ⟨Iff.rfl,Iff.rfl⟩
    | inr j => exact ⟨iff_of_true (headFirst m i (l j)).1 (headFirst m i (r j)).1,
                     iff_of_true (headFirst m i (l j)).2 (headFirst m i (r j)).2⟩
  | inr i =>
    cases j with
    | inl j => exact ⟨iff_of_false (pastHead m j (l i)).1 (pastHead m j (r i)).1,
                     iff_of_false (pastHead m j (l i)).2 (pastHead m j (r i)).2⟩
    | inr j =>
      simp only [extend,Join,Function.comp_apply,(shiftMatch m _ _).1,(shiftMatch m _ _).2]
      exact hm i j

def tailFrame (A : Raw G) (sw : Earlier A) (m : Nat) : Frame G (headB A m) where
  a := A.a ∘ shift m
  b := A.b ∘ shift m
  move := by
    intro I _ l r vl hm
    obtain ⟨s,hs,ma,mb⟩ := A.move (validExt m vl) (matchExt m hm)
    exact ⟨s,⟨hs.1,fun i => mb (.inl i)⟩,fun j => ma (.inr j),fun j => mb (.inr j)⟩
  forget := by
    intro I _ l r hi eq
    apply A.forget (l:=shift m ∘ l) (r:=shift m ∘ r)
    · intro i j e
      simp only [shift,Function.comp_apply,Prod.mk.injEq,Nat.add_left_cancel_iff] at e
      exact hi i j (Prod.ext e.1 e.2)
    · intro i
      have h := eq i
      simp only [Prod.mk.injEq] at h
      simp [shift,h.1,h.2]
  switch := by
    intro i
    obtain ⟨s,hs,e,past⟩ := sw (shift m i)
    exact ⟨s,⟨hs,fun j => (past (headAt j.val) (headFirst m j i).1).2⟩,e,
      fun j h => (past _ ((shiftMatch m j i).1.mpr h)).1⟩

/- Pad any clean pattern to a permutation. For each (time,position)
   transpose time with n+position, where n bounds both coordinates. -/
theorem finiteBound [Bounded I] (f : I → Nat) :
    ∃ n : Nat, ∀ i, f i < n := by
  have aux : ∀ k : Nat, ∃ n : Nat, ∀ i, code i < k → f i < n := by
    intro k
    induction k with
    | zero => exact ⟨0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨n,hn⟩ := ih
      by_cases h : ∃ j : I, code j = k
      · obtain ⟨j,hj⟩ := h
        refine ⟨n + f j + 1,?_⟩
        intro i hi
        by_cases e : code i = k
        · have := inj i j (e.trans hj.symm)
          subst i; omega
        · have := hn i (by omega)
          omega
      · refine ⟨n,?_⟩
        intro i hi
        exact hn i (by have ne : code i ≠ k := fun e => h ⟨i,e⟩; omega)
  obtain ⟨n,hn⟩ := aux (cap I)
  exact ⟨n,fun i => hn i (bound i)⟩

noncomputable def swaps {A : Type} (a b : I → A) (z : A) : A := by
  letI := Classical.propDecidable
  exact if e : ∃ i, a i = z then b e.choose
    else if h : ∃ i, b i = z then a h.choose else z

theorem swapsA {A : Type} {a b : I → A} (ha : OneOne a) (i : I) :
    swaps a b (a i) = b i := by
  have e : ∃ j, a j = a i := ⟨i,rfl⟩
  unfold swaps
  rw [dite_eq_left e,ha _ i e.choose_spec]

theorem swapsB {A : Type} {a b : I → A} (hb : OneOne b)
    (dif : ∀ i j, a i ≠ b j) (i : I) : swaps a b (b i) = a i := by
  have e : ∃ j, b j = b i := ⟨i,rfl⟩
  have ne : ¬∃ j, a j = b i := fun ⟨j,h⟩ => dif j i h
  unfold swaps
  rw [dite_eq_right ne,dite_eq_left e,hb _ i e.choose_spec]

theorem swapsInj {A : Type} {a b : I → A} (ha : OneOne a) (hb : OneOne b)
    (dif : ∀ i j, a i ≠ b j) : OneOne (swaps a b) := by
  have inv : ∀ z, swaps a b (swaps a b z) = z := by
    intro z
    by_cases h : ∃ i, a i = z
    · obtain ⟨i,rfl⟩ := h
      rw [swapsA ha,swapsB hb dif]
    by_cases k : ∃ i, b i = z
    · obtain ⟨i,rfl⟩ := k
      rw [swapsB hb dif,swapsA ha]
    simp [swaps,h,k]
  intro i j h
  exact (inv i).symm.trans ((congrArg _ h).trans (inv j))

def canon (pos : Fin ell → Fin ell) (i : Fin ell) : Slot := ⟨i.val,(pos i).val⟩

def AllGood (R : Incidence G X) (F : Frame G d) : Prop :=
  ∀ (l : Nat) (p : Fin l → Fin l), OneOne p →
    ∃ x, Covers R x d ∧ Covers R x (takeA F (canon p))

theorem extendGood [Bounded I] (h : AllGood R F) (u : I → Slot) (hu : Clean u) :
    ∃ x, Covers R x d ∧ Covers R x (takeA F u) := by
  obtain ⟨n,hn⟩ := finiteBound (fun i => (u i).t + (u i).p)
  let a := fun i => (⟨(u i).t,by have := hn i; omega⟩ : Fin (n+n))
  let b := fun i => (⟨n + (u i).p,by have := hn i; omega⟩ : Fin (n+n))
  have ha : OneOne a := fun i j e => hu.1 _ _ (congrArg Fin.val e)
  have hb : OneOne b := fun i j e => hu.2 _ _ (Nat.add_left_cancel (congrArg Fin.val e))
  have dif : ∀ i j, a i ≠ b j := by
    intro i j e
    have hi : (u i).t + (u i).p < n := hn i
    have eq : (u i).t = n + (u j).p := congrArg Fin.val e
    omega
  let p := swaps a b
  obtain ⟨x,hd,hh⟩ := h (n+n) p (swapsInj ha hb dif)
  have v : Valid (base ∘ u) := by
    intro i j ne
    simp [base,imageAt,Time,Pos]
    exact ⟨Nat.lt_or_gt_of_ne (fun e => ne (hu.1 _ _ e)),
           Nat.lt_or_gt_of_ne (fun e => ne (hu.2 _ _ e))⟩
  have hm : Matches (base ∘ u) (base ∘ (canon p ∘ a)) := by
    intro i j
    simp only [Function.comp_apply,Time,Pos,base,imageAt,canon,p,swapsA ha]
    simp [a,b]
  obtain ⟨s,hs,ms,_⟩ := F.move v hm
  obtain ⟨t,ht,e,_⟩ := hs.inv
  obtain ⟨y,yt⟩ := R.invariant ht.1 x
  refine ⟨y,?_,?_⟩
  · intro k
    have := (yt _).mp (hd k)
    rwa [ht.2] at this
  · intro i
    have hz := (yt _).mp (hh (a i))
    have es : s (takeA F u i) = takeA F (canon p) (a i) := ms i
    rwa [←es,e] at hz

def startSlot : Slot := ⟨0,0⟩
def afterStart (pos : Fin ell → Fin ell) (i : Fin ell) : Slot :=
  ⟨1 + i.val,1 + (pos i).val⟩

theorem changeBad {pos : Fin ell → Fin ell} (hp : OneOne pos)
    (onlyB : Clash R d (F.b (base startSlot)) (takeA F (afterStart pos)))
    (h : Slot) (u : Fin ell → Slot) (hs : ∀ j, h.p < (u j).p)
    (ht : ∀ j k, (u j).t < (u k).t ↔ j.val < k.val)
    (hp' : ∀ j k, (u j).p < (u k).p ↔ (pos j).val < (pos k).val) :
    Clash R d (firstB F h) (laterV F u) := by
  have hc : Clean (afterStart pos) :=
    ⟨fun i j e => Fin.ext (Nat.add_left_cancel e),
     fun i j e => hp i j (Fin.ext (Nat.add_left_cancel e))⟩
  have ha : Apart (single startSlot) (afterStart pos) := by
    constructor <;> intro i j <;> simp [single,startSlot,afterStart] <;> omega
  have v := validJoin (cleanSingle _) hc ha
  let l := Join (base ∘ single startSlot) (base ∘ afterStart pos)
  let r := Join (imageAt 0 2 0 ∘ single h) (imageAt 1 0 0 ∘ u)
  have matches' : Matches l r := by
    intro i j
    cases i <;> cases j <;> simp [l,r,Join,base,imageAt,single,Time,Pos,startSlot,afterStart]
    · rename_i _ j
      have := hs j
      omega
    · exact Nat.le_of_lt (hs _)
    · exact ⟨(ht _ _).symm,(hp' _ _).symm⟩
  obtain ⟨s,ss,ma,mb⟩ := F.move v matches'
  have e := pushClash R ss.1 onlyB
  have eb : s (F.b (base startSlot)) = firstB F h := mb (.inl ())
  have ea : s ∘ takeA F (afterStart pos) = laterV F u :=
    funext (fun k => ma (.inr k))
  rwa [show s ∘ d = d from funext ss.2,eb,ea] at e

variable {A : Raw G}

theorem getThreshold (sw : Earlier A) (m : Nat)
    (good : AllGood R (tailFrame A sw m))
    (fail : ¬AllGood R (tailFrame A sw (m+1))) :
    ∃ ell, Nonempty (Threshold (tailFrame A sw m) R ell) := by
  unfold AllGood at fail
  obtain ⟨ell,fail⟩ := Classical.not_forall.mp fail
  obtain ⟨pos,fail⟩ := Classical.not_forall.mp fail
  obtain ⟨perm,fail⟩ := Classical.not_forall.mp fail
  have bad : Clash R (headB A m) ((tailFrame A sw m).b (base startSlot))
      (takeA (tailFrame A sw m) (afterStart pos)) := by
    intro x dx hx ux
    apply fail
    refine ⟨x,?_,?_⟩
    · intro i
      by_cases h : i.val < m
      · exact dx ⟨i.val,h⟩
      · have eq : i.val = m := by omega
        simp only [headB,eq]
        simpa [tailFrame,shift,base,startSlot,imageAt,headAt] using hx
    · intro k
      simpa [takeA,tailFrame,shift,afterStart,canon,base,imageAt,Nat.add_assoc] using ux k
  exact ⟨ell,⟨⟨pos,perm,fun u hu => extendGood good u hu,changeBad perm bad⟩⟩⟩

theorem boundary (P : Nat → Prop) (zero : P 0) (n : Nat) (fail : ¬P n) :
    ∃ m, P m ∧ ¬P (m+1) := by
  induction n with
  | zero => exact False.elim (fail zero)
  | succ k ih =>
    by_cases h : P k
    · exact ⟨k,h,fail⟩
    · exact ih h

def GoodAs (A : Raw G) (R : Incidence G X) : Prop :=
  ∀ (l : Nat) (p : Fin l → Fin l), OneOne p →
    ∃ x, Covers R x (takeA A (canon p))

/- All assumptions here are satisfied by an array as in the two-order lemma in
   an NTP2 monster. The conclusion is a grid for one fixed selector,
   a contradiction with NTP2. -/
theorem selectorGrid (sw : Earlier A) (good0 : GoodAs A R) (N : Nat)
    (failN : ¬ ∃ x, Covers R x (headB A N))
    (L : ∀ m, LocalTameness G (Fin m)) :
    ∃ m ell : Nat, Grid (selector (I:=Fin ell) (D:=Fin m) R) := by
  let P := fun m => AllGood R (tailFrame A sw m)
  have p0 : P 0 := by
    intro l p hp
    obtain ⟨x,hx⟩ := good0 l p hp
    refine ⟨x, fun i => Fin.elim0 i, ?_⟩
    intro i
    simpa [takeA,tailFrame,shift,base,imageAt] using hx i
  have pn : ¬P N := by
    intro h
    obtain ⟨x,hx,_⟩ := h 0 id (fun _ _ e => e)
    exact failN ⟨x,hx⟩
  obtain ⟨m,hm,hn⟩ := boundary P p0 N pn
  obtain ⟨ell,⟨T⟩⟩ := getThreshold (R:=R) sw m hm hn
  exact ⟨m,ell,finalGrid (L m) T⟩

end
end Resilience
