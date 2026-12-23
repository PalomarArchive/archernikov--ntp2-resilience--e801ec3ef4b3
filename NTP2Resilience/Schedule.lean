module
public import NTP2Resilience.Partitions

/-!
# Iterating replacement

One time order records the active points at every stage. The positions of
the final test tuples are independent of the partition being coded.
-/

namespace Resilience
@[expose] public section
set_option autoImplicit false
open Bounded
variable {M D U W I J : Type} {G : GroupOn M} {d : D → M}
/- The final coding argument. X is the sort of the realizing variable
   x of phi. No action on X beyond invariance of phi is needed. -/
variable {X : Type} {n ell : Nat}

structure Incidence (G : GroupOn M) (X : Type) where
  hits : X → M → Prop
  invariant : ∀ {s}, G.acts s → ∀ x, ∃ x', ∀ y, hits x y ↔ hits x' (s y)

def Covers (R : Incidence G X) (x : X) (e : I → M) := ∀ i, R.hits x (e i)

def Clash (R : Incidence G X) (d : D → M) (h : M) (z : I → M) : Prop :=
  ∀ x, Covers R x d → R.hits x h → Covers R x z → False

def selector (R : Incidence G X) (z : I → M) (p : (D → M) × M × X) : Prop :=
  Covers R p.2.2 z ∧ Clash R p.1 p.2.1 z

theorem pullClash (R : Incidence G X) {h : M} {z : I → M}
    {s : M → M} (hs : G.acts s) (bad : Clash R (s ∘ d) (s h) (s ∘ z)) :
    Clash R d h z := by
  intro x hx he hz
  obtain ⟨x',p⟩ := R.invariant hs x
  exact bad x' (fun i => (p _).mp (hx i)) ((p _).mp he) (fun i => (p _).mp (hz i))

theorem pushClash (R : Incidence G X) {h : M} {z : I → M}
    {s : M → M} (hs : G.acts s) (bad : Clash R d h z) :
    Clash R (s ∘ d) (s h) (s ∘ z) := by
  obtain ⟨t,ht,e,_⟩ := G.inv hs
  apply pullClash R ht
  rw [cancelOn e, e, cancelOn e]
  exact bad

/- good and bad are precisely the two consequences of the maximal
   prefix. The pattern H is enumerated by time, with position ranks pos. -/
structure Threshold (F : Frame G d) (R : Incidence G X) (ell : Nat) where
  pos : Fin ell → Fin ell
  perm : OneOne pos
  good : ∀ {I : Type} [Bounded I] (l : I → Slot), Clean l →
    ∃ x, Covers R x d ∧ Covers R x (takeA F l)
  bad : ∀ (h : Slot) (u : Fin ell → Slot),
    (∀ j, h.p < (u j).p) →
    (∀ j k, (u j).t < (u k).t ↔ j.val < k.val) →
    (∀ j k, (u j).p < (u k).p ↔ (pos j).val < (pos k).val) →
    Clash R d (firstB F h) (laterV F u)

namespace Schedule

/- One master order for a whole run. At stage i its restriction is
   U_(i-1),...,U_0,h_(n-1),...,h_i. Only the time ranks depend on g. -/
abbrev Node (n ell : Nat) := Sum (Fin n) (Path n × Fin ell)

def stage (g : Path n → Fin n) (f : Path n) :=
  (n - (g f).val) * cap (Path n) + code f

def mark (n ell : Nat) (i : Fin n) : Slot :=
  ⟨((n+1) * cap (Path n)) * ell + (n - i.val), i.val⟩

def block (pos : Fin ell → Fin ell) (g : Path n → Fin n)
    (f : Path n) (k : Fin ell) : Slot :=
  ⟨stage g f * ell + k.val, n + (code f * ell + (pos k).val)⟩

def slot (pos : Fin ell → Fin ell) (g : Path n → Fin n) : Node n ell → Slot
  | .inl i => mark n ell i
  | .inr (f,k) => block pos g f k

theorem earlierMark {i j : Fin n} (lt : i.val < j.val) :
    (mark n ell j).t < (mark n ell i).t := by
  unfold mark
  simp only
  omega

theorem earlierBlock (pos : Fin ell → Fin ell) (g : Path n → Fin n)
    {f f' : Path n} (lt : (g f).val < (g f').val) (k k' : Fin ell) :
    (block pos g f' k').t < (block pos g f k).t := by
  have h : n - (g f').val < n - (g f).val := by omega
  exact sep (sep h (bound f')) k'.isLt

theorem beforeMark (pos : Fin ell → Fin ell) (g : Path n → Fin n)
    (i : Fin n) (f : Path n) (k : Fin ell) :
    (block pos g f k).t < (mark n ell i).t := by
  have h : n - (g f).val < n + 1 := by omega
  have hs : stage g f < (n+1) * cap (Path n) := sep (d:=0) h (bound f)
  exact sep hs k.isLt

theorem afterMark (pos : Fin ell → Fin ell) (g : Path n → Fin n)
    (i : Fin n) (f : Path n) (k : Fin ell) :
    (mark n ell i).p < (block pos g f k).p := by
  simp [mark,block]
  omega

theorem injectBlockT {pos : Fin ell → Fin ell} {g : Path n → Fin n}
    {f f' : Path n} {k k' : Fin ell}
    (e : (block pos g f k).t = (block pos g f' k').t) : (f,k) = (f',k') := by
  have p := split k.isLt k'.isLt e
  have q := split (bound f) (bound f') p.1
  exact Prod.ext (inj _ _ q.2) (Fin.ext p.2)

theorem injectBlockP {pos : Fin ell → Fin ell} (hp : OneOne pos) {g : Path n → Fin n}
    {f f' : Path n} {k k' : Fin ell}
    (e : (block pos g f k).p = (block pos g f' k').p) : (f,k) = (f',k') := by
  simp only [block, Nat.add_left_cancel_iff] at e
  have p := split (pos k).isLt (pos k').isLt e
  exact Prod.ext (inj _ _ p.1) (hp _ _ (Fin.ext p.2))

theorem clean {pos : Fin ell → Fin ell} (hp : OneOne pos) (g : Path n → Fin n) :
    Clean (slot pos g) := by
  constructor
  · intro a b e
    cases a with
    | inl i =>
      cases b with
      | inl j => simp [slot,mark] at e; exact congrArg Sum.inl (Fin.ext (by omega))
      | inr v => exact False.elim (Nat.ne_of_lt (beforeMark pos g i v.1 v.2) e.symm)
    | inr v =>
      cases b with
      | inl i => exact False.elim (Nat.ne_of_lt (beforeMark pos g i v.1 v.2) e)
      | inr w => exact congrArg Sum.inr (injectBlockT (pos:=pos) (g:=g)
                   (f:=v.1) (f':=w.1) (k:=v.2) (k':=w.2) e)
  · intro a b e
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (Fin.ext e)
      | inr v => exact False.elim (Nat.ne_of_lt (afterMark pos g i v.1 v.2) e)
    | inr v =>
      cases b with
      | inl i => exact False.elim (Nat.ne_of_lt (afterMark pos g i v.1 v.2) e.symm)
      | inr w => exact congrArg Sum.inr (injectBlockP hp (g:=g)
                   (f:=v.1) (f':=w.1) (k:=v.2) (k':=w.2) e)

def active (g : Path n → Fin n) (i : Nat) : Node n ell → Prop
  | .inl j => i ≤ j.val
  | .inr (f,_) => (g f).val < i

def keep (g : Path n → Fin n) (i : Fin n) : Node n ell → Prop
  | .inl j => i.val < j.val
  | .inr (f,_) => (g f).val < i.val

def add (g : Path n → Fin n) (i : Fin n) : Node n ell → Prop
  | .inl _ => False
  | .inr (f,_) => g f = i

def sub {A : Type} (l : A → Slot) (P : A → Prop) (x : Subtype P) := l x.val

theorem cleanSub {A : Type} {l : A → Slot} (hc : Clean l) (P : A → Prop) :
    Clean (sub l P) :=
  ⟨fun _ _ e => Subtype.ext (hc.1 _ _ e), fun _ _ e => Subtype.ext (hc.2 _ _ e)⟩

theorem keepMark {pos : Fin ell → Fin ell} (hp : OneOne pos)
    (g : Path n → Fin n) (i : Fin n) :
    Apart (sub (slot pos g) (keep g i)) (single (mark n ell i)) := by
  constructor
  · rintro ⟨x,hx⟩ _
    cases x with
    | inl j => exact earlierMark (ell:=ell) (i:=i) (j:=j) hx
    | inr v => exact beforeMark pos g i v.1 v.2
  · rintro ⟨x,hx⟩ _ e
    have he := (clean hp g).2 x (Sum.inl i) e
    subst x
    exact (Nat.lt_irrefl _) hx

theorem addKeep {pos : Fin ell → Fin ell} (hp : OneOne pos)
    (g : Path n → Fin n) (i : Fin n) :
    Apart (sub (slot pos g) (add g i)) (sub (slot pos g) (keep g i)) := by
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩
    cases x with
    | inl j => exact False.elim hx
    | inr v =>
      cases y with
      | inl j => exact beforeMark pos g j v.1 v.2
      | inr w =>
        have hh : g v.1 = i := hx
        have lt : (g w.1).val < (g v.1).val := by rw [hh]; exact hy
        exact earlierBlock pos g lt w.2 v.2
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    have he := (clean hp g).2 x y e
    subst y
    cases x with
    | inl j => exact hx
    | inr v =>
      have hh : g v.1 = i := hx
      have ht : (g v.1).val < i.val := hy
      rw [hh] at ht
      exact Nat.lt_irrefl _ ht

theorem addAfter {pos : Fin ell → Fin ell} (g : Path n → Fin n) (i : Fin n)
    (j : Subtype (add (ell:=ell) g i)) :
    (mark n ell i).p < (sub (slot pos g) (add g i) j).p := by
  rcases j with ⟨x,hx⟩
  cases x with
  | inl _ => exact False.elim hx
  | inr v => exact afterMark pos g i v.1 v.2

end Schedule
open Schedule

/- Only the types of formulas used to obstruct replacement, in each
   fixed arity, are needed to carry out the recursion. -/
def LocalTameness (G : GroupOn M) (D : Type) : Prop :=
  ∀ (W U : Type) [Bounded W] [Bounded U], ∃ L : Tests G D W U, Tame L

variable {F : Frame G d} {R : Incidence G X}

def markA (F : Frame G d) (ell : Nat) (i : Fin n) := F.a (base (mark n ell i))
def chunk (F : Frame G d) (pos : Fin ell → Fin ell) (g : Path n → Fin n)
    (f : Path n) := takeA F (block pos g f)

/- A replacement step in the schedule, phrased in terms of the canonical
   points. r fixes all earlier inserted blocks and unprocessed later marks. -/
theorem stepMove (L : LocalTameness G D) (T : Threshold F R ell)
    (g : Path n → Fin n) (i : Fin n) :
    ∃ r, Fix G d r ∧
      (∀ j : Fin n, i.val < j.val → r (markA F ell j) = markA F ell j) ∧
      (∀ f : Path n, (g f).val < i.val → r ∘ chunk F T.pos g f = chunk F T.pos g f) ∧
      (∀ f : Path n, g f = i → Clash R d (markA F ell i) (r ∘ chunk F T.pos g f)) := by
  let W := Subtype (keep (ell:=ell) g i)
  let U := Subtype (add (ell:=ell) g i)
  obtain ⟨test,tame⟩ := L W U
  have hc := clean T.perm g
  obtain ⟨r,s,hr,hs,fixW,sh,su⟩ :=
    replacement F test tame (cleanSub hc (keep g i)) (cleanSub hc (add g i))
      (keepMark T.perm g i) (addKeep T.perm g i) (addAfter g i)
  refine ⟨r,hr,?_,?_,?_⟩
  · intro j hj
    exact fixW ⟨Sum.inl j,hj⟩
  · intro f hf
    exact funext (fun k => fixW ⟨Sum.inr (f,k),hf⟩)
  · intro f hf
    apply pullClash R hs.1
    have eq : s ∘ (r ∘ chunk F T.pos g f) = laterV F (block T.pos g f) :=
      funext (fun k => su ⟨Sum.inr (f,k),hf⟩)
    unfold markA
    rw [show s ∘ d = d from funext hs.2,sh,eq]
    apply T.bad _ _ (afterMark _ _ _ _)
    · intro j k; simp [block]
    · intro j k; simp [block]

def State (T : Threshold F R ell) (g : Path n → Fin n) (m : Nat) (s : M → M) : Prop :=
  Fix G d s ∧
  (∀ i : Fin n, m ≤ i.val → s (markA F ell i) = markA F ell i) ∧
  (∀ i : Fin n, i.val < m → ∃ c : X,
    Covers R c d ∧
    (∀ j : Fin n, i.val < j.val → R.hits c (markA F ell j)) ∧
    (∀ f, g f = i → selector R (s ∘ chunk F T.pos g f) (d,markA F ell i,c)))

theorem run (L : LocalTameness G D) (T : Threshold F R ell)
    (g : Path n → Fin n) (m : Nat) (hm : m ≤ n) :
    ∃ s, State T g m s := by
  induction m with
  | zero =>
    exact ⟨id, ⟨G.one,fun _ => rfl⟩, fun _ _ => rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    obtain ⟨s,hs,marks,done⟩ := ih (by omega)
    let i : Fin n := ⟨m,hm⟩
    obtain ⟨r,hr,rm,old,clash⟩ := stepMove L T g i
    have next := hs.mul hr
    have future : ∀ j : Fin n, m+1 ≤ j.val →
        (s ∘ r) (markA F ell j) = markA F ell j := by
      intro j hj
      rw [Function.comp_apply,rm j hj,marks j (by omega)]
    refine ⟨s ∘ r,next,future,?_⟩
    intro j hj
    by_cases hj' : j.val < m
    · obtain ⟨c,dc,mc,pc⟩ := done j hj'
      refine ⟨c,dc,mc,?_⟩
      intro f hf
      have prev : (g f).val < i.val := by rw [hf]; exact hj'
      have eq : (s ∘ r) ∘ chunk F T.pos g f = s ∘ chunk F T.pos g f :=
        congrArg (fun a => s ∘ a) (old f prev)
      rw [eq]
      exact pc f hf
    · have he : j = i := Fin.ext (show j.val = m by omega)
      subst j
      obtain ⟨x,dx,ax⟩ := T.good _
        (cleanSub (clean T.perm g) (active g (m+1)))
      obtain ⟨c,sc⟩ := R.invariant next.1 x
      refine ⟨c,?_,?_,?_⟩
      · intro k
        have e := (sc _).mp (dx k)
        rw [next.2 k] at e
        exact e
      · intro j ij
        have e : R.hits c ((s ∘ r) (markA F ell j)) :=
          (sc _).mp (ax ⟨Sum.inl j,ij⟩)
        rw [future j ij] at e
        exact e
      · intro f hf
        constructor
        · intro k
          have mi : (g f).val < m+1 := by rw [hf]; exact Nat.lt_succ_self m
          exact (sc _).mp (ax ⟨Sum.inr (f,k),mi⟩)
        · have e := pushClash R hs.1 (clash f hf)
          rw [show s ∘ d = d from funext hs.2,marks i (Nat.le_refl _)] at e
          exact e

/- Transport all parameters together to the common test list. The
   prefixes for different rows may be different images of d. -/
theorem finalGrid (L : LocalTameness G D) (T : Threshold F R ell) :
    Grid (selector (I:=Fin ell) (D:=D) R) := by
  apply codeGrid
  intro n
  by_cases hn : n = 0
  · subst n
    exact ⟨fun _ _ => F.a (base ⟨0,0⟩),fun g =>
      Fin.elim0 (g (fun i => i))⟩
  let g0 : Path n → Fin n := fun f => f ⟨0,by omega⟩
  refine ⟨chunk F T.pos g0, ?_⟩
  intro g
  obtain ⟨s,hs,_,done⟩ := run L T g n (Nat.le_refl _)
  let idx := fun (p : Path n → Fin n) (z : Path n × Fin ell) =>
    base (block T.pos p z.1 z.2)
  have injP : OneOne (fun z => ((idx g z).slot.p,(idx g z).copy)) := by
    intro i j e
    exact injectBlockP T.perm (g:=g) (f:=i.1) (f':=j.1) (k:=i.2) (k':=j.2) (congrArg Prod.fst e)
  obtain ⟨t,ht,st⟩ := F.forget (l:=idx g) (r:=idx g0) injP (fun _ => rfl)
  obtain ⟨q,hq,qs,_⟩ := hs.inv
  let p := t ∘ q
  have hp : G.acts p := G.mul ht hq.1
  have alignZ : ∀ f, p ∘ (s ∘ chunk F T.pos g f) = chunk F T.pos g0 f := by
    intro f
    funext k
    exact (congrArg t (qs _)).trans (st (f,k))
  have pick := fun j : Fin n => done j j.isLt
  let c := fun j => (pick j).choose
  have moveX := fun j => R.invariant hp (c j)
  let e := fun j => (moveX j).choose
  refine ⟨fun j => (p ∘ d, p (markA F ell j),e j),?_,?_⟩
  · intro f
    have pc := (pick (g f)).choose_spec.2.2 f rfl
    rw [←alignZ f]
    exact ⟨fun k => ((moveX (g f)).choose_spec _).mp (pc.1 k),pushClash R (s:=p) (z:=s ∘ chunk F T.pos g f) (d:=d) (h:=markA F ell (g f)) hp pc.2⟩
  · intro i j ij z hi hj
    exact hj.2 (e i)
      (fun k => ((moveX i).choose_spec _).mp ((pick i).choose_spec.1 k))
      (((moveX i).choose_spec _).mp ((pick i).choose_spec.2.1 j ij)) hi.1

end
end Resilience
