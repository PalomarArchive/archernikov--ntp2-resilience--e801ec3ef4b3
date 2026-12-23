module
public import NTP2Resilience.Rows

/-!
# Ramsey extraction on a square

Rank the labels once by time and once by position. Use two disjoint
intervals in one Ramsey set for the ranks. Comparison of colours on this
square gives the simultaneous two-order type conditions.
-/

namespace Resilience.Extraction
@[expose] public section
set_option autoImplicit false
open Bounded
variable {M X I J : Type} {G : GroupOn M} {R : Incidence G X} {k N : Nat}
variable {L : Language G} {w : Nat}
/- Encode bounded subsets of Key in a finite square. Break ties by
   the opposite coordinate to obtain genuine linear orders. -/
def Small (n : Nat) (x : Key) :=
  x.band ≤ n ∧ x.phase ≤ n ∧ x.slot.t ≤ n ∧ x.slot.p ≤ n ∧ x.copy ≤ n

def clip (n a : Nat) : Fin (n+1) := ⟨min a n, by omega⟩

def joinFin {r s : Nat} (a : Fin r) (b : Fin s) : Fin (r*s) :=
  ⟨a.val * s + b.val,sep (d:=0) a.isLt b.isLt⟩

theorem joinLT {r s : Nat} (a c : Fin r) (b d : Fin s) :
    (joinFin a b).val < (joinFin c d).val ↔
    a.val < c.val ∨ (a.val = c.val ∧ b.val < d.val) := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy a.val c.val with k|k|k
    · exact Or.inl k
    · have e := Fin.ext k
      subst c
      exact Or.inr ⟨rfl,Nat.lt_of_add_lt_add_left h⟩
    · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (sep k d.isLt)) h)
  · rintro (k | ⟨e,k⟩)
    · exact sep k b.isLt
    · unfold joinFin; simp [e,k]

def three (n : Nat) := (n+1)*((n+1)*(n+1))
def two (n : Nat) := (n+1)*(n+1)
def side (n : Nat) := three n * two n
def tRank (n : Nat) (x : Key) : Fin (three n) :=
  joinFin (clip n x.band) (joinFin (clip n x.phase) (clip n x.slot.t))
def pRank (n : Nat) (x : Key) : Fin (two n) :=
  joinFin (clip n x.slot.p) (clip n x.copy)
def rowRank (n : Nat) (x : Key) : Fin (side n) :=
  joinFin (tRank n x) (pRank n x)
def colRank (n : Nat) (x : Key) : Fin (side n) :=
  Fin.cast (Nat.mul_comm _ _) (joinFin (pRank n x) (tRank n x))

theorem tRankLT {n : Nat} {x y : Key} (hx : Small n x) (hy : Small n y) :
    (tRank n x).val < (tRank n y).val ↔ Time x y := by
  simp only [tRank,joinLT,clip,Time]
  unfold Small at *
  omega

theorem pRankLT {n : Nat} {x y : Key} (hx : Small n x) (hy : Small n y) :
    (pRank n x).val < (pRank n y).val ↔ Pos x y := by
  simp only [pRank,joinLT,clip,Pos]
  unfold Small at *
  omega

theorem rowLT {n : Nat} {x y : Key} (hx : Small n x) (hy : Small n y) (h : Time x y) :
    (rowRank n x).val < (rowRank n y).val :=
  (joinLT _ _ _ _).mpr (Or.inl ((tRankLT hx hy).mpr h))

theorem colLT {n : Nat} {x y : Key} (hx : Small n x) (hy : Small n y) (h : Pos x y) :
    (colRank n x).val < (colRank n y).val :=
  (joinLT (pRank n x) (pRank n y) (tRank n x) (tRank n y)).mpr
    (Or.inl ((pRankLT hx hy).mpr h))

def Distinct (z : I → Key) : Prop :=
  ∀ i j, z i ≠ z j →
    (Time (z i) (z j) ∨ Time (z j) (z i)) ∧ (Pos (z i) (z j) ∨ Pos (z j) (z i))

theorem rankEq {n : Nat} {l r : I → Key} (hl : ∀ i, Small n (l i)) (hr : ∀ i, Small n (r i))
    (dl : Distinct l) (dr : Distinct r) (hm : Matches l r) :
    OrderEq (rowRank n ∘ l) (rowRank n ∘ r) ∧ OrderEq (colRank n ∘ l) (colRank n ∘ r) := by
  have aux (z : I → Key) (sz : ∀ i, Small n (z i)) (dz : Distinct z) (i j : I) :
      ((rowRank n (z i)).val < (rowRank n (z j)).val ↔ Time (z i) (z j)) ∧
      ((colRank n (z i)).val < (colRank n (z j)).val ↔ Pos (z i) (z j)) := by
    constructor
    · refine ⟨?_,rowLT (sz i) (sz j)⟩
      intro h
      have ne : z i ≠ z j := by intro e; rw [e] at h; exact Nat.lt_irrefl _ h
      exact (dz i j ne).1.resolve_right (fun p => Nat.not_lt_of_ge (Nat.le_of_lt (rowLT (sz j) (sz i) p)) h)
    · refine ⟨?_,colLT (sz i) (sz j)⟩
      intro h
      have ne : z i ≠ z j := by intro e; rw [e] at h; exact Nat.lt_irrefl _ h
      exact (dz i j ne).2.resolve_right (fun p => Nat.not_lt_of_ge (Nat.le_of_lt (colLT (sz j) (sz i) p)) h)
  exact ⟨fun i j => (aux l hl dl i j).1.trans ((hm i j).1.trans (aux r hr dr i j).1.symm),
         fun i j => (aux l hl dl i j).2.trans ((hm i j).2.trans (aux r hr dr i j).2.symm)⟩

def xy {r s : Nat} (x y : Fin r → Fin s) : Fin (r+r) → Fin (s+s) :=
  Fin.addCases (motive:=fun _ => Fin (s+s))
    (fun i => Fin.castAdd s (x i)) (fun i => Fin.natAdd s (y i))


theorem xyEq {r s : Nat} {x y x' y' : Fin r → Fin s}
    (hx : OrderEq x x') (hy : OrderEq y y') : OrderEq (xy x y) (xy x' y') := by
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [xy,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd]
  · exact hx _ _
  · omega
  · omega
  · simp only [Nat.add_lt_add_iff_left]
    exact hy _ _

abbrev Square (q : Nat) := Fin q × Fin q

def ts {q : Nat} (i : Square q) := code i
def ps {q : Nat} (i : Square q) : Int := ↑(code (i.2,i.1))

theorem injPs {q : Nat} : OneOne (ps (q:=q)) := by
  intro i j h
  have e : (i.2,i.1) = (j.2,j.1) := inj _ _ (Int.ofNat_inj.mp h)
  exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)

theorem tsLT {q : Nat} {i j : Square q} (lt : i.1.val < j.1.val) : ts i < ts j :=
  sep lt i.2.isLt

theorem psLT {q : Nat} {i j : Square q} (lt : i.2.val < j.2.val) : ps i < ps j :=
  Int.ofNat_lt.mpr (sep lt i.1.isLt)

def locate {q n : Nat} (u : Fin (side n+side n) → Fin q) (x : Key) : Square q :=
  (u (Fin.castAdd (side n) (rowRank n x)),u (Fin.natAdd (side n) (colRank n x)))

theorem locateT {q n : Nat} {u : Fin (side n+side n) → Fin q}
    (hu : Increasing u) {x y : Key} (hx : Small n x) (hy : Small n y) (h : Time x y) :
    ts (locate u x) < ts (locate u y) :=
  tsLT (hu _ _ (rowLT hx hy h))

theorem locateP {q n : Nat} {u : Fin (side n+side n) → Fin q}
    (hu : Increasing u) {x y : Key} (hx : Small n x) (hy : Small n y) (h : Pos x y) :
    ps (locate u x) < ps (locate u y) :=
  psLT (hu _ _ (Nat.add_lt_add_left (colLT hx hy h) (side n)))

def mixed {q : Nat} (a : Square q → Bool → M) {r : Nat} (b : Fin r → Bool)
    (p : Fin (r+r) → Fin q) (j : Fin r) : M :=
  a (p (Fin.castAdd r j),p (Fin.natAdd r j)) (b j)

theorem colorAgreement (ram : TupleRamsey) [Bounded J] (L : Language G) (sym : J → L.Sym)
    (n : Nat) :
    ∃ q : Nat, ∀ a : Square q → Bool → M,
      ∃ u : Fin (side n+side n) → Fin q, Increasing u ∧
      ∀ (t : J) (b : Fin (L.arity (sym t)) → Bool) (l r : Fin (L.arity (sym t)) → Key),
        (∀ i, Small n (l i)) → (∀ i, Small n (r i)) → Distinct l → Distinct r →
        Matches l r →
        (L.val (sym t) (fun i => a (locate u (l i)) (b i)) ↔
         L.val (sym t) (fun i => a (locate u (r i)) (b i))) := by
  let C := Sigma (fun t : J => Fin (L.arity (sym t)) → Bool)
  obtain ⟨q,hq⟩ := ram C (fun p => L.arity (sym p.1) + L.arity (sym p.1)) (side n+side n)
  refine ⟨q,?_⟩
  intro a
  obtain ⟨u,hu,clr⟩ := hq (fun p z => L.val (sym p.1) (mixed a p.2 z))
  refine ⟨u,hu,?_⟩
  intro t b l r hl hr dl dr hm
  obtain ⟨ht,hp⟩ := rankEq hl hr dl dr hm
  have e := clr ⟨t,b⟩ _ _ (xyEq ht hp)
  unfold mixed at e
  simpa only [xy,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,locate] using e

end
end Resilience.Extraction
