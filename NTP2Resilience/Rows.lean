module
public import NTP2Resilience.Ramsey

/-!
# The finite rows

The marked entry has the prescribed position among earlier marks. All
entries of each row agree on the chosen finite list of tests over prior
rows. A separate Ramsey selection makes the unmarked entries inconsistent.
-/

namespace Resilience.Extraction
@[expose] public section
set_option autoImplicit false
open Bounded
variable {M X I J : Type} {G : GroupOn M} {R : Incidence G X} {k N : Nat}
/- The non-resilience witness is used only through these consequences.
   ind: increasing finite subtuples of e have the same orbit.
   supply: f j replaces e 0 over all the other e's.
   row: k-inconsistency. yes: consistency along e. -/
structure Witness (R : Incidence G X) (k : Nat) where
  e : Int → M
  f : Nat → M
  ind : ∀ {I : Type} [Bounded I] (a b : I → Int),
    (∀ i j, a i < a j ↔ b i < b j) →
    ∃ s, G.acts s ∧ ∀ i, s (e (a i)) = e (b i)
  supply : ∀ j, ∃ s, G.acts s ∧ s (e 0) = f j ∧ ∀ i : Int, i ≠ 0 → s (e i) = e i
  row : ∀ u : Fin k → Nat, OneOne u → ¬∃ x, Covers R x (f ∘ u)
  yes : ∀ (n : Nat) (l : Fin n → Int), ∃ x, Covers R x (e ∘ l)

def Matrix (R : Incidence G X) (k N : Nat) : Prop :=
  ∃ t : Fin N → Fin N → M,
    (∀ r (u : Fin k → Fin N), OneOne u → ¬∃ x, Covers R x (t r ∘ u)) ∧
    ∀ p : Fin N → Fin N, ∃ x, Covers R x (fun i => t i (p i))

/- A symbol stands for a parameter-free formula on a list of points.
   The dummy can be a tautology. -/
structure Language (G : GroupOn M) where
  Sym : Type
  dummy : Sym
  arity : Sym → Nat
  val : ∀ t, (Fin (arity t) → M) → Prop
  invariant : ∀ t {s}, G.acts s → ∀ u, val t u → val t (s ∘ u)

variable {L : Language G}

theorem Language.iff_of_move (L : Language G) (t : L.Sym)
    {s : M → M} (hs : G.acts s) {u v : Fin (L.arity t) → M} (e : ∀ j, s (u j) = v j) :
    L.val t u ↔ L.val t v := by
  obtain ⟨q,hq,qs,_⟩ := G.inv hs
  constructor
  · intro hu
    have hh := L.invariant t hs u hu
    rwa [show s ∘ u = v from funext e] at hh
  · intro hv
    have hh := L.invariant t hq v hv
    rwa [←show s ∘ u = v from funext e,cancelOn qs] at hh

def Transfer (R : Incidence G X) {I : Type} (y z : I → M) : Prop :=
  (∃ x, Covers R x y) → (∃ x, Covers R x z)

theorem transfer (R : Incidence G X) {s : M → M} (hs : G.acts s)
    {y z : I → M} (e : ∀ i, s (y i) = z i) : Transfer R y z := by
  rintro ⟨x,hx⟩
  obtain ⟨x',p⟩ := R.invariant hs x
  refine ⟨x',fun i => ?_⟩
  have h := (p _).mp (hx i)
  rwa [e] at h

/- Finite rows. A pattern of arguments either uses the new entry (inl)
   or an existing row and column (inr). -/
abbrev Term (I : Type) (w : Nat) := Sum Unit (I × Fin (w+1))
abbrev Rows (I M : Type) (w : Nat) := I → Fin (w+1) → M
variable {w : Nat}

def read (y : Rows I M w) (a : M) : Term I w → M
  | .inl _ => a
  | .inr (j,l) => y j l

def Inconsistent (R : Incidence G X) (k : Nat) (r : Fin (w+1) → M) :=
  ∀ l : Fin k → Fin (w+1), OneOne l → ¬∃ x, Covers R x (r ∘ l)

def Uniform (L : Language G) (sym : J → L.Sym) (y : Rows I M w)
    (r : Fin (w+1) → M) :=
  ∀ t : J, ∀ a : Fin (L.arity (sym t)) → Term I w, ∀ l,
    L.val (sym t) (read y (r 0) ∘ a) ↔ L.val (sym t) (read y (r l) ∘ a)

theorem thin (ram : TupleRamsey) [Bounded I] [Bounded J]
    (L : Language G) (sym : J → L.Sym) (y : Rows I M w) (a : Nat → M) :
    ∃ u : Fin (w+1) → Nat, OneOne u ∧ Uniform L sym y (a ∘ u) := by
  let C := Sigma (fun t : J => Fin (L.arity (sym t)) → Term I w)
  let c := fun (p : C) (j : Nat) => L.val (sym p.1) (read y (a j) ∘ p.2)
  obtain ⟨u,hu,hh⟩ := monoPoints ram c (w+1)
  exact ⟨u,hu,fun t p l => hh ⟨t,p⟩ 0 l⟩

theorem oneRow (ram : TupleRamsey) [Bounded I] [Bounded J] (W : Witness R k)
    (L : Language G) (sym : J → L.Sym) (pos : I → Int) (ip : OneOne pos)
    (y : Rows I M w) (i : I) (past : I → Prop) (fresh : ¬past i)
    (s : M → M) (hs : G.acts s) (old : ∀ j, past j → s (y j 0) = W.e (pos j)) :
    ∃ r : Fin (w+1) → M, Inconsistent R k r ∧ Uniform L sym y r ∧
      ∃ s', G.acts s' ∧ s' (r 0) = W.e (pos i) ∧ ∀ j, past j → s' (y j 0) = W.e (pos j) := by
  obtain ⟨g,hg,shifted⟩ := W.ind pos (fun j => pos j - pos i)
    (fun _ _ => by omega)
  let t := g ∘ s
  have ht : G.acts t := G.mul hg hs
  obtain ⟨q,_,_,tq⟩ := G.inv ht
  obtain ⟨u,hu,uniform⟩ := thin ram L sym y (q ∘ W.f)
  refine ⟨_,?_,uniform,?_⟩
  · intro a ha
    apply mt (transfer R ht (y:=((q ∘ W.f) ∘ u) ∘ a) (z:=W.f ∘ (u ∘ a))
      (fun j => tq _))
    exact W.row _ (fun j l e => ha _ _ (hu _ _ e))
  · obtain ⟨v,hv,zero,fix⟩ := W.supply (u 0)
    obtain ⟨p,hp,pv,_⟩ := G.inv hv
    obtain ⟨b,hb,bg,_⟩ := G.inv hg
    refine ⟨b ∘ p ∘ t, G.mul hb (G.mul hp ht),?_,?_⟩
    · have e := shifted i
      rw [Int.sub_self] at e
      simp only [Function.comp_apply,tq,←zero,pv,←e,bg]
    · intro j hj
      have ne : pos j - pos i ≠ 0 := fun h => fresh ((ip j i (by omega)) ▸ hj)
      have he : t (y j 0) = W.e (pos j - pos i) := by
        simp only [t,Function.comp_apply,old j hj,shifted]
      have hfix := pv (W.e (pos j - pos i))
      rw [fix _ ne] at hfix
      simp only [Function.comp_apply,he,hfix]
      rw [←shifted j,bg]

def oldTerms (time : I → Nat) (i : I) {n : Nat} (a : Fin n → Term I w) : Prop :=
  ∀ l j c, a l = .inr (j,c) → time j < time i

def SwitchAt (L : Language G) (sym : J → L.Sym) (time : I → Nat) (y : Rows I M w) (i : I) :=
  ∀ t : J, ∀ a : Fin (L.arity (sym t)) → Term I w, oldTerms time i a → ∀ l,
    L.val (sym t) (read y (y i 0) ∘ a) ↔ L.val (sym t) (read y (y i l) ∘ a)

def Prefix (W : Witness R k) (L : Language G) (sym : J → L.Sym) (time : I → Nat)
    (pos : I → Int) (y : Rows I M w) (m : Nat) : Prop :=
  (∃ s, G.acts s ∧ ∀ j, time j < m → s (y j 0) = W.e (pos j)) ∧
  (∀ j, time j < m → Inconsistent R k (y j)) ∧
  (∀ j, time j < m → SwitchAt L sym time y j)

theorem oldRead {time : I → Nat} {i : I} {n : Nat} {a : Fin n → Term I w}
    (ha : oldTerms time i a) {y y' : Rows I M w}
    (same : ∀ j, time j < time i → y' j = y j) (v : M) :
    read y' v ∘ a = read y v ∘ a := by
  funext l
  cases e : a l with
  | inl x => simp [e,read]
  | inr p => simp [e,read,same p.1 (ha l p.1 p.2 e)]

theorem rowsExist (ram : TupleRamsey) [Bounded I] [Bounded J]
    (W : Witness R k) (L : Language G) (sym : J → L.Sym)
    (time : I → Nat) (it : OneOne time) (pos : I → Int) (ip : OneOne pos)
    (w m : Nat) :
    ∃ y : Rows I M w, Prefix W L sym time pos y m := by
  induction m with
  | zero =>
    exact ⟨fun _ _ => W.e 0, ⟨id,G.one,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ m ih =>
    obtain ⟨y,⟨s,hs,marks⟩,bad,sw⟩ := ih
    by_cases h : ∃ i, time i = m
    · obtain ⟨i,hi⟩ := h
      obtain ⟨r,br,ur,t,ht,tr,told⟩ :=
        oneRow ram W L sym pos ip y i (fun j => time j < m) (by simp [hi]) s hs marks
      let z := fun j => if time j = m then r else y j
      have zi : z i = r := ite_eq_left hi
      have ze : ∀ j, time j < m → z j = y j := fun j lt => ite_eq_right (Nat.ne_of_lt lt)
      refine ⟨z,⟨t,ht,?_⟩,?_,?_⟩
      · intro j hj
        by_cases he : time j = m
        · have e := it j i (he.trans hi.symm)
          subst j; rwa [zi]
        · rw [ze j (by omega)]; exact told j (by omega)
      · intro j hj
        by_cases he : time j = m
        · rw [show z j = r from ite_eq_left he]; exact br
        · rw [ze j (by omega)]; exact bad j (by omega)
      · intro j hj a p hp c
        have eq := oldRead hp (y:=y) (y':=z) (fun l ll => ze l (by omega))
        rw [eq,eq]
        by_cases he : time j = m
        · rw [show z j = r from ite_eq_left he]; exact ur a p c
        · rw [ze j (by omega)]; exact sw j (by omega) a p hp c
    · have imp : ∀ j, time j < m+1 → time j < m := by
        intro j hj
        have e : time j ≠ m := fun he => h ⟨j,he⟩
        omega
      exact ⟨y,⟨s,hs,fun j hj => marks j (imp j hj)⟩,fun j hj => bad j (imp j hj),
        fun j hj => sw j (imp j hj)⟩

/- Apply Ramsey simultaneously to all choices of N rows. Allocate a
   disjoint interval of N columns to each row. -/
def blocks [Bounded I] (i : I) (k : Fin N) : Fin (cap I * N) :=
  ⟨code i * N + k.val, sep (d:=0) (bound i) k.isLt⟩

theorem blockOrder [Bounded I] {a b : I} (ne : a ≠ b) (l r : Fin N) :
    (blocks a l).val < (blocks b r).val ↔ code a < code b := by
  constructor
  · intro h
    have hn : code a ≠ code b := fun e => ne (inj _ _ e)
    rcases Nat.lt_or_gt_of_ne hn with t|t
    · exact t
    · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (sep t r.isLt)) h)
  · exact fun h => sep h l.isLt

theorem blocksSame [Bounded I] (a : Fin N → I) (ha : OneOne a) (p q : Fin N → Fin N) :
    OrderEq (fun j => blocks (a j) (p j)) (fun j => blocks (a j) (q j)) := by
  intro i j
  by_cases e : i = j
  · subst j; exact iff_of_false (Nat.lt_irrefl _) (Nat.lt_irrefl _)
  have ne : a i ≠ a j := fun h => e (ha i j h)
  exact (blockOrder ne _ _).trans (blockOrder ne _ _).symm

theorem chooseColumns [Bounded I] (ram : TupleRamsey) (hN : 0 < N)
    (no : ¬Matrix R k N) :
    ∃ w : Nat, ∀ y : Rows I M w, (∀ i, Inconsistent R k (y i)) →
      ∃ b : I → Fin (w+1), ∀ a : Fin N → I, OneOne a →
        ¬∃ x, Covers R x (fun j => y (a j) (b (a j))) := by
  obtain ⟨w,hw⟩ := ram (Fin N → I) (fun _ => N) (cap I * N)
  refine ⟨w,?_⟩
  intro y bad
  let vals := fun (a : Fin N → I) (c : Fin N → Fin w) j => y (a j) (c j).succ
  obtain ⟨u,hu,colors⟩ := hw (fun a c => ∃ x, Covers R x (vals a c))
  let pick := fun (i : I) (l : Fin N) => (u (blocks i l)).succ
  let zero : Fin N := ⟨0,hN⟩
  refine ⟨fun i => pick i zero,?_⟩
  intro a ha good
  apply no
  refine ⟨fun j l => y (a j) (pick (a j) l),?_,?_⟩
  · intro j l hl
    apply bad (a j) (pick (a j) ∘ l)
    intro r s e
    have e' := hu.inj _ _ (Fin.succ_inj.mp e)
    exact hl r s (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e')))
  · intro p
    exact (colors a _ _ (blocksSame a ha (fun _ => zero) p)).mp good

end
end Resilience.Extraction
