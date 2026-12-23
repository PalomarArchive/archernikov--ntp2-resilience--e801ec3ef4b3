module
public import NTP2Resilience.Square

/-!
# Extracting pairs indexed by two orders

Each request is a comparison of formula values or a finite consistency
test. The obtained assignment can be transported using elementary maps
on the smaller set containing its entries.
-/

namespace Resilience.Extraction
@[expose] public section
set_option autoImplicit false
open Bounded
variable {M X I J : Type} {G : GroupOn M} {R : Incidence G X} {k N : Nat}
variable {L : Language G} {w : Nat}
abbrev At := Key × Bool
abbrev Assign (M : Type) := At → M

inductive Basic (L : Language G) (R : Incidence G X) : (Assign M → Prop) → Prop where
  | cmp (t : L.Sym) (l r : Fin (L.arity t) → At) :
    Basic L R (fun a => L.val t (a ∘ l) ↔ L.val t (a ∘ r))
  | yes (n : Nat) (l : Fin n → At) :
    Basic L R (fun a => ∃ x, Covers R x (a ∘ l))
  | no (n : Nat) (l : Fin n → At) :
    Basic L R (fun a => ¬∃ x, Covers R x (a ∘ l))

/-- Only the extracted array needs to lie in the designated smaller set.
The model construction below provides both properties for this set. -/
structure Reservoir (L : Language G) (R : Incidence G X) (S : M → Prop) : Prop where
  compact : ∀ (I : Type) (C : I → Assign M → Prop),
    (∀ i, Basic L R (C i)) →
    (∀ n : Nat, ∀ f : Fin n → I, ∃ a, ∀ j, C (f j) a) →
    ∃ a, (∀ j, S (a j)) ∧ ∀ i, C i a
  hom : ∀ (I : Type) (y z : I → M), (∀ j, S (y j)) → (∀ j, S (z j)) →
    (∀ t : L.Sym, ∀ p : Fin (L.arity t) → I, L.val t (y ∘ p) ↔ L.val t (z ∘ p)) →
    ∃ s, G.acts s ∧ ∀ j, s (y j) = z j

variable {S : M → Prop}
def pastOnly (i : Key) {r : Nat} (a : Fin r → Sum Unit At) :=
  ∀ l j, a l = .inr j → Time j.1 i

def flipAt (i : Key) (b : Bool) : Sum Unit At → At
  | .inl _ => (i,b)
  | .inr j => j

def ExactPos (l r : I → Key) :=
  ∀ i, ((l i).slot.p,(l i).copy) = ((r i).slot.p,(r i).copy)

def PosOk (l : I → Key) :=
  ∀ i j, l i ≠ l j → Pos (l i) (l j) ∨ Pos (l j) (l i)

/- A wish is one specific finite instance of one of (i)-(iv) or the
   positive a-condition. The full set of wishes is an ordinary partial type. -/
inductive Wish (L : Language G) (N : Nat) where
  | pair (t : L.Sym) (b : Fin (L.arity t) → Bool) (l r : Fin (L.arity t) → Key)
    (dl : Distinct l) (dr : Distinct r) (hm : Matches l r)
  | pureA (t : L.Sym) (l r : Fin (L.arity t) → Key)
    (pl : PosOk l) (pr : PosOk r) (e : ExactPos l r)
  | flip (t : L.Sym) (i : Key) (a : Fin (L.arity t) → Sum Unit At) (past : pastOnly i a)
  | good (n : Nat) (l : Fin n → Key)
  | bad (l : Fin N → Key) (h : ∀ i j, i.val < j.val → Time (l i) (l j))

def Wish.condition (R : Incidence G X) : Wish L N → Assign M → Prop
  | .pair t b l r _ _ _ => fun a => L.val t (fun i => a (l i,b i)) ↔ L.val t (fun i => a (r i,b i))
  | .pureA t l r _ _ _ => fun a => L.val t (fun i => a (l i,false)) ↔ L.val t (fun i => a (r i,false))
  | .flip t i p _ => fun a => L.val t (a ∘ flipAt i false ∘ p) ↔ L.val t (a ∘ flipAt i true ∘ p)
  | .good _ l => fun a => ∃ x, Covers R x (fun i => a (l i,false))
  | .bad l _ => fun a => ¬∃ x, Covers R x (fun i => a (l i,true))

theorem Wish.basic (R : Incidence G X) (w : Wish L N) : Basic L R (w.condition R) := by
  cases w with
  | pair t b l r _ _ _ => exact .cmp t (fun i => (l i,b i)) (fun i => (r i,b i))
  | pureA t l r _ _ _ => exact .cmp t (fun i => (l i,false)) (fun i => (r i,false))
  | flip t i p _ => exact .cmp t (flipAt i false ∘ p) (flipAt i true ∘ p)
  | good n l => exact .yes n (fun i => (l i,false))
  | bad l _ => exact .no N (fun i => (l i,true))

def Wish.tag : Wish L N → L.Sym
  | .pair t _ _ _ _ _ _ => t
  | .pureA t _ _ _ _ _ => t
  | .flip t _ _ _ => t
  | _ => L.dummy

def Wish.fits (n : Nat) : Wish L N → Prop
  | .pair _ _ l r _ _ _ => (∀ j, Small n (l j)) ∧ ∀ j, Small n (r j)
  | .pureA _ l r _ _ _ => (∀ j, Small n (l j)) ∧ ∀ j, Small n (r j)
  | .flip _ i p _ => Small n i ∧ ∀ j, Small n (flipAt i false (p j)).1
  | .good _ l => ∀ j, Small n (l j)
  | .bad l _ => ∀ j, Small n (l j)

def height (x : Key) := x.band + x.phase + x.slot.t + x.slot.p + x.copy

theorem boundedKeys [Bounded I] (l : I → Key) :
    ∃ m : Nat, ∀ n, m ≤ n → ∀ j, Small n (l j) := by
  obtain ⟨m,hm⟩ := finiteBound (height ∘ l)
  refine ⟨m,?_⟩
  intro n mn j
  have h : height (l j) < m := hm j
  unfold height at h
  unfold Small
  omega

theorem boundedPair [Bounded I] (l r : I → Key) :
    ∃ m : Nat, ∀ n, m ≤ n → (∀ j, Small n (l j)) ∧ ∀ j, Small n (r j) := by
  obtain ⟨a,ha⟩ := boundedKeys l
  obtain ⟨b,hb⟩ := boundedKeys r
  exact ⟨a+b,fun n hn => ⟨ha n (by omega),hb n (by omega)⟩⟩

theorem Wish.bound (w : Wish L N) : ∃ m : Nat, ∀ n, m ≤ n → w.fits n := by
  cases w with
  | pair _ _ l r _ _ _ => exact boundedPair l r
  | pureA _ l r _ _ _ => exact boundedPair l r
  | flip _ i p _ =>
    obtain ⟨m,hm⟩ := boundedKeys (fun j => (flipAt i false (p j)).1)
    refine ⟨height i + m,?_⟩
    intro n le
    refine ⟨?_,hm n (by omega)⟩
    unfold Small
    unfold height at le
    omega
  | good _ l => exact boundedKeys l
  | bad l _ => exact boundedKeys l

theorem finiteFits [Bounded J] (f : J → Wish L N) : ∃ n, ∀ j, (f j).fits n := by
  obtain ⟨n,hn⟩ := finiteBound (fun j => (f j).bound.choose)
  exact ⟨n,fun j => (f j).bound.choose_spec n (Nat.le_of_lt (hn j))⟩

/- Transfer finite conditions from the selected square. -/
def selected {q : Nat} (y : Rows (Square q) M w) (b : Square q → Fin (w+1))
    (i : Square q) (c : Bool) := y i (if c then b i else 0)

theorem posCompare {n q : Nat} {u : Fin (side n + side n) → Fin q} (hu : Increasing u)
    {l : I → Key} (hl : ∀ i, Small n (l i)) (pl : PosOk l) (i j : I) :
    ps (locate u (l i)) < ps (locate u (l j)) ↔ Pos (l i) (l j) := by
  refine ⟨?_,locateP hu (hl _) (hl _)⟩
  intro h
  have ne : l i ≠ l j := by intro e; rw [e] at h; exact Int.lt_irrefl _ h
  exact (pl i j ne).resolve_right (fun e => Int.lt_irrefl _ (Int.lt_trans h (locateP hu (hl _) (hl _) e)))

theorem pureCompare (W : Witness R k) (L : Language G) (t : L.Sym) {n q : Nat}
    {u : Fin (side n + side n) → Fin q} (hu : Increasing u)
    {l r : Fin (L.arity t) → Key} (hl : ∀ i, Small n (l i)) (hr : ∀ i, Small n (r i))
    (pl : PosOk l) (pr : PosOk r) (eq : ExactPos l r)
    {z : Square q → M} {s : M → M} (hs : G.acts s) (h : ∀ j, s (z j) = W.e (ps j)) :
    L.val t (fun i => z (locate u (l i))) ↔ L.val t (fun i => z (locate u (r i))) := by
  have same : ∀ i j, ps (locate u (l i)) < ps (locate u (l j)) ↔
      ps (locate u (r i)) < ps (locate u (r j)) := by
    intro i j
    rw [posCompare hu hl pl,posCompare hu hr pr]
    simp only [Pos,show (l i).slot.p = (r i).slot.p from congrArg Prod.fst (eq i),
      show (l i).copy = (r i).copy from congrArg Prod.snd (eq i),
      show (l j).slot.p = (r j).slot.p from congrArg Prod.fst (eq j),
      show (l j).copy = (r j).copy from congrArg Prod.snd (eq j)]
  obtain ⟨p,hp,pe⟩ := W.ind (fun i => ps (locate u (l i))) (fun i => ps (locate u (r i))) same
  exact (L.iff_of_move t hs (fun i => h (locate u (l i)))).trans
    ((L.iff_of_move t hp pe).trans (L.iff_of_move t hs (fun i => h (locate u (r i)))).symm)

def termIn {q n : Nat} (u : Fin (side n+side n) → Fin q) (b : Square q → Fin (w+1)) :
    Sum Unit At → Term (Square q) w
  | .inl e => .inl e
  | .inr (j,c) => .inr (locate u j,if c then b (locate u j) else 0)

theorem termRead {q n : Nat} (u : Fin (side n+side n) → Fin q)
    (y : Rows (Square q) M w) (b : Square q → Fin (w+1)) (i : Key) (c : Bool)
    {l : Nat} (p : Fin l → Sum Unit At) :
    (fun z : At => selected y b (locate u z.1) z.2) ∘ flipAt i c ∘ p =
      read y (selected y b (locate u i) c) ∘ (termIn u b ∘ p) := by
  funext j
  cases e : p j <;> simp [e,termIn,flipAt,read,selected]

theorem oldIn {q n : Nat} {u : Fin (side n+side n) → Fin q} (hu : Increasing u)
    (b : Square q → Fin (w+1)) {i : Key} {l : Nat} {p : Fin l → Sum Unit At}
    (hi : Small n i) (hp : ∀ j, Small n (flipAt i false (p j)).1) (past : pastOnly i p) :
    oldTerms ts (locate u i) (termIn u b ∘ p) := by
  intro j a c e
  have s := hp j
  cases h : p j with
  | inl x => simp [h,termIn] at e
  | inr z =>
    simp [h,termIn] at e
    rw [h] at s
    rw [←e.1]
    exact locateT hu s hi (past j z h)

theorem finiteWitness [Bounded J] (ram : TupleRamsey) (W : Witness R k)
    (L : Language G) (hN : 0 < N) (no : ¬Matrix R k N) (f : J → Wish L N) :
    ∃ a, ∀ j, (f j).condition R a := by
  obtain ⟨n,fit⟩ := finiteFits f
  let sym := fun j => (f j).tag
  obtain ⟨q,hq⟩ := colorAgreement ram L sym n
  obtain ⟨w,hw⟩ := chooseColumns (I:=Square q) ram hN no
  obtain ⟨y,⟨s,hs,ys⟩,bad,sw⟩ := rowsExist ram W L sym (ts (q:=q)) inj ps injPs w (cap (Square q))
  obtain ⟨b,hb⟩ := hw y (fun i => bad i (bound i))
  obtain ⟨u,hu,clr⟩ := hq (selected y b)
  let a := fun z : At => selected y b (locate u z.1) z.2
  have marks : ∀ j, s (y j 0) = W.e (ps j) := fun j => ys j (bound j)
  refine ⟨a,?_⟩
  intro j
  have fj := fit j
  have sTag : sym j = (f j).tag := rfl
  generalize f j = wish at fj sTag ⊢
  cases wish with
  | pair t c l r dl dr hm =>
    have h := clr j
    rw [sTag] at h
    exact h c l r fj.1 fj.2 dl dr hm
  | pureA t l r pl pr e =>
    exact pureCompare W L t hu fj.1 fj.2 pl pr e (z:=fun i => y i 0) hs marks
  | flip t i p past =>
    have h := sw (locate u i) (bound _) j
    rw [sTag] at h
    simp only [Wish.condition]
    rw [termRead,termRead]
    exact h _ (oldIn hu b fj.1 fj.2 past) (b (locate u i))
  | good r l =>
    obtain ⟨x,hx⟩ := W.yes r (fun i => ps (locate u (l i)))
    obtain ⟨t,ht,ts',_⟩ := G.inv hs
    apply transfer R ht (y:=fun i => W.e (ps (locate u (l i))))
    · intro i
      rw [←marks,ts']
      rfl
    · exact ⟨x,hx⟩
  | bad l h =>
    have inc : ∀ i j, i.val < j.val → ts (locate u (l i)) < ts (locate u (l j)) :=
      fun i j hij => locateT hu (fj i) (fj j) (h i j hij)
    apply hb (locate u ∘ l)
    intro v r e
    have he : ts (locate u (l v)) = ts (locate u (l r)) := congrArg ts e
    rcases Nat.lt_trichotomy v.val r.val with lt|e'|gt
    · exact False.elim (Nat.ne_of_lt (inc v r lt) he)
    · exact Fin.ext e'
    · exact False.elim (Nat.ne_of_lt (inc r v gt) he.symm)

/- Compactness gives a single assignment satisfying all wishes.
   Homogeneity converts the individual comparisons to automorphisms. -/
def Universal (L : Language G) (R : Incidence G X) (N : Nat) (a : Assign M) :=
  ∀ w : Wish L N, w.condition R a
variable {a : Assign M}

theorem movePairs (H : Reservoir L R S) (small : ∀ j, S (a j)) (v : Universal L R N a)
    [Bounded I] {l r : I → Key} (vl : Valid l) (hm : Matches l r) :
    ∃ s, G.acts s ∧ ∀ i b, s (a (l i,b)) = a (r i,b) := by
  let y := fun z : I × Bool => a (l z.1,z.2)
  let z := fun p : I × Bool => a (r p.1,p.2)
  have aux {k : Nat} (p : Fin k → I × Bool) {t : I → Key} (vt : Valid t) :
      Distinct (fun j => t (p j).1) := by
    intro i j h
    exact vt _ _ (fun e => h (congrArg t e))
  have eq : ∀ t : L.Sym, ∀ p : Fin (L.arity t) → I × Bool, L.val t (y ∘ p) ↔ L.val t (z ∘ p) :=
    fun t p => v (.pair t (fun j => (p j).2) _ _ (aux p vl) (aux p (vl.congr hm))
      (fun i j => hm (p i).1 (p j).1))
  obtain ⟨s,hs,he⟩ := H.hom _ y z (fun _ => small _) (fun _ => small _) eq
  exact ⟨s,hs,fun i b => he (i,b)⟩

theorem forgetTime (H : Reservoir L R S) (small : ∀ j, S (a j)) (v : Universal L R N a)
    [Bounded I] {l r : I → Key} (one : OneOne (fun i => ((l i).slot.p,(l i).copy)))
    (same : ExactPos l r) :
    ∃ s, G.acts s ∧ ∀ i, s (a (l i,false)) = a (r i,false) := by
  have ok {k : Nat} {t : I → Key} (p : Fin k → I)
      (h : OneOne (fun i => ((t i).slot.p,(t i).copy))) : PosOk (t ∘ p) := by
    intro i j ne
    have neq : ((t (p i)).slot.p,(t (p i)).copy) ≠ ((t (p j)).slot.p,(t (p j)).copy) :=
      fun e => ne (congrArg t (h _ _ e))
    simp only [ne_eq,Prod.mk.injEq] at neq
    simp only [Pos,Function.comp_apply]
    omega
  have two' : OneOne (fun i => ((r i).slot.p,(r i).copy)) :=
    fun i j e => one _ _ ((same i).trans (e.trans (same j).symm))
  exact H.hom I (fun i => a (l i,false)) (fun i => a (r i,false))
    (fun _ => small _) (fun _ => small _) (fun t p => v (.pureA t _ _ (ok p one) (ok p two') (fun i => same (p i))))

theorem flipPoint (H : Reservoir L R S) (small : ∀ j, S (a j)) (v : Universal L R N a) (i : Key) :
    ∃ s, G.acts s ∧ s (a (i,false)) = a (i,true) ∧
      ∀ j, Time j i → s (a (j,false)) = a (j,false) ∧ s (a (j,true)) = a (j,true) := by
  let B := {y : Sum Unit At // ∀ j, y = .inr j → Time j.1 i}
  let z := fun (b : Bool) (j : B) => a (flipAt i b j.val)
  have eq : ∀ t : L.Sym, ∀ p : Fin (L.arity t) → B,
      L.val t (z false ∘ p) ↔ L.val t (z true ∘ p) :=
    fun t p => v (.flip t i (fun j => (p j).val) (fun j => (p j).property))
  obtain ⟨s,hs,he⟩ := H.hom _ (z false) (z true) (fun _ => small _) (fun _ => small _) eq
  have frm (j : Key) (h : Time j i) (b : Bool) : s (a (j,b)) = a (j,b) :=
    he ⟨.inr (j,b),by intro t e; cases e; exact h⟩
  exact ⟨s,hs,he ⟨.inl (),by intro t e; cases e⟩,fun j h => ⟨frm j h false,frm j h true⟩⟩

def extracted (H : Reservoir L R S) (small : ∀ j, S (a j)) (v : Universal L R N a) : Raw G where
  a := fun i => a (i,false)
  b := fun i => a (i,true)
  move := by
    intro I _ l r valid same
    obtain ⟨s,hs,e⟩ := movePairs H small v valid same
    exact ⟨s,⟨hs,fun i => Fin.elim0 i⟩,fun i => e i false,fun i => e i true⟩
  forget := by
    intro I _ l r one same
    exact forgetTime H small v (l:=l) (r:=r) one same
  switch := by
    intro i
    obtain ⟨s,hs,eq,old⟩ := flipPoint H small v i
    exact ⟨s,⟨hs,fun i => Fin.elim0 i⟩,eq,fun j h => (old j h).1⟩

theorem twoOrders (ram : TupleRamsey) (H : Reservoir L R S) (W : Witness R k)
    (hN : 0 < N) (no : ¬Matrix R k N) :
    ∃ A : Raw G, Earlier A ∧ GoodAs A R ∧ ¬∃ x, Covers R x (headB A N) := by
  obtain ⟨a,small,v⟩ := H.compact (Wish L N) (fun w => w.condition R) (Wish.basic R)
    (fun _ f => finiteWitness ram W L hN no f)
  refine ⟨extracted H small v,flipPoint H small v,?_,?_⟩
  · intro n p _
    exact v (.good n (base ∘ canon p))
  · exact v (.bad (fun i => headAt i.val)
      (fun i j lt => Or.inr ⟨rfl,Or.inr ⟨rfl,lt⟩⟩))

end
end Resilience.Extraction
