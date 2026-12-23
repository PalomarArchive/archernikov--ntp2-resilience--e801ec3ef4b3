module
public import NTP2Resilience.Extract

/-!
# A row and a column witnessing failure of resilience

Row order and lexicographic order determine the type. Only indiscernibility
of one row over the remaining elements of the column will be needed.
-/

namespace Resilience.Extraction
@[expose] public section
set_option autoImplicit false
open Bounded
variable {M X I J : Type} {G : GroupOn M} {R : Incidence G X} {k N : Nat}
variable {L : Language G} {m n q : Nat}
abbrev Place := Int × Nat

def lex (x y : Place) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

def sameShape (p t : I → Place) : Prop :=
  (∀ i j, (p i).1 < (p j).1 ↔ (t i).1 < (t j).1) ∧
  (∀ i j, lex (p i) (p j) ↔ lex (t i) (t j))

def cell (x : Place) : At :=
  (⟨x.1.toNat,(-x.1).toNat,⟨x.2,0⟩,0⟩,false)

def uncell (v : At) : Place := ((v.1.band : Int) - (v.1.phase : Int), v.1.slot.t)

theorem cellInv (x : Place) : uncell (cell x) = x := by
  apply Prod.ext
  · simp only [uncell,cell,Int.ofNat_toNat]; omega
  · rfl

def box (n : Nat) (x : Place) := -(n : Int) ≤ x.1 ∧ x.1 ≤ n ∧ x.2 ≤ n
def width (n : Nat) := (2*n+1)*(n+1)

def xrank (n : Nat) (z : Int) := clip (2*n) (z+n).toNat
def xr (n : Nat) (x : Place) : Fin (width n) := joinFin (xrank n x.1) 0
def yr (n : Nat) (x : Place) : Fin (width n) := joinFin (xrank n x.1) (clip n x.2)

theorem xrLT {x y : Place} (hx : box n x) (hy : box n y) :
    (xr n x).val < (xr n y).val ↔ x.1 < y.1 := by
  unfold box at *
  have tx := Int.toNat_of_nonneg (show 0 ≤ x.1 + (n:Int) by omega)
  have ty := Int.toNat_of_nonneg (show 0 ≤ y.1 + (n:Int) by omega)
  simp only [xr,joinLT,xrank,clip]
  omega

theorem yrLT {x y : Place} (hx : box n x) (hy : box n y) :
    (yr n x).val < (yr n y).val ↔ lex x y := by
  unfold box at *
  have tx := Int.toNat_of_nonneg (show 0 ≤ x.1 + (n:Int) by omega)
  have ty := Int.toNat_of_nonneg (show 0 ≤ y.1 + (n:Int) by omega)
  simp only [yr,joinLT,xrank,clip,lex]
  omega

def embed (u : Fin (width n+width n) → Fin q) (x : Place) : Square q :=
  (u (Fin.castAdd (width n) (xr n x)),u (Fin.natAdd (width n) (yr n x)))

theorem squares [Bounded J] (L : Language G) (sym : J → L.Sym) (n : Nat) :
    ∃ q : Nat, 0 < q ∧ ∀ a : Square q → M,
      ∃ u : Fin (width n + width n) → Fin q, Increasing u ∧
      ∀ t : J, ∀ p r : Fin (L.arity (sym t)) → Place, sameShape p r →
        (∀ i, box n (p i)) → (∀ i, box n (r i)) →
        (L.val (sym t) (a ∘ embed u ∘ p) ↔ L.val (sym t) (a ∘ embed u ∘ r)) := by
  obtain ⟨b,hb⟩ := tupleRamsey J (fun t => L.arity (sym t) + L.arity (sym t)) (width n + width n)
  have pos : 0 < b := by
    obtain ⟨u,_⟩ := hb (fun _ _ => True)
    have h : 0 < width n := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have z := (u ⟨0,by omega⟩).isLt
    omega
  refine ⟨b,pos,?_⟩
  intro a
  let col := fun t (w : Fin (L.arity (sym t) + L.arity (sym t)) → Fin b) =>
    L.val (sym t) (fun j => a (w (Fin.castAdd _ j),w (Fin.natAdd _ j)))
  obtain ⟨u,hu,c⟩ := hb col
  refine ⟨u,hu,?_⟩
  intro t p r ord hp hr
  have e : OrderEq (xr n ∘ p) (xr n ∘ r) := fun i j =>
    (xrLT (hp i) (hp j)).trans ((ord.1 i j).trans (xrLT (hr i) (hr j)).symm)
  have f : OrderEq (yr n ∘ p) (yr n ∘ r) := fun i j =>
    (yrLT (hp i) (hp j)).trans ((ord.2 i j).trans (yrLT (hr i) (hr j)).symm)
  have eq := c t _ _ (xyEq e f)
  simpa only [col,xy,Function.comp_apply,Fin.addCases_left,Fin.addCases_right,embed,
    Function.comp_def] using eq

def onE (i : Int) : Place := (i,0)
def onF (j : Nat) : Place := (0,j)

inductive Request (L : Language G) (k : Nat) where
  | cmp (t : L.Sym) (p r : Fin (L.arity t) → Place) (eq : sameShape p r)
  | col (m : Nat) (p : Fin m → Int)
  | row (p : Fin k → Nat) (one : OneOne p)

def Request.test (R : Incidence G X) : Request L k → Assign M → Prop
  | .cmp t p r _ => fun a => L.val t (a ∘ cell ∘ p) ↔ L.val t (a ∘ cell ∘ r)
  | .col _ p => fun a => ∃ x, Covers R x (a ∘ cell ∘ onE ∘ p)
  | .row p _ => fun a => ¬∃ x, Covers R x (a ∘ cell ∘ onF ∘ p)

theorem Request.basic (R : Incidence G X) (w : Request L k) : Basic L R (w.test R) := by
  cases w with
  | cmp t p r _ => exact .cmp t (cell ∘ p) (cell ∘ r)
  | col m p => exact .yes m (cell ∘ onE ∘ p)
  | row p _ => exact .no k (cell ∘ onF ∘ p)

def Request.tag : Request L k → L.Sym
  | .cmp t _ _ _ => t
  | _ => L.dummy

def Request.fits (n : Nat) : Request L k → Prop
  | .cmp _ p r _ => (∀ i, box n (p i)) ∧ (∀ i, box n (r i))
  | .col _ p => ∀ i, box n (onE (p i))
  | .row p _ => ∀ i, box n (onF (p i))

theorem boundPlaces [Bounded I] (p : I → Place) :
    ∃ b : Nat, ∀ n, b ≤ n → ∀ i, box n (p i) := by
  obtain ⟨b,hb⟩ := finiteBound (fun i => (p i).1.natAbs + (p i).2)
  refine ⟨b,?_⟩
  intro n h i
  have ht : (p i).1.natAbs + (p i).2 < b := hb i
  have he := @Int.le_natAbs (p i).1
  have hf := @Int.le_natAbs (-(p i).1)
  rw [Int.natAbs_neg] at hf
  unfold box
  omega

theorem Request.bound (w : Request L k) : ∃ b : Nat, ∀ n, b ≤ n → w.fits n := by
  cases w with
  | cmp _ p r _ =>
    obtain ⟨a,ha⟩ := boundPlaces p
    obtain ⟨b,hb⟩ := boundPlaces r
    exact ⟨a+b,fun n h => ⟨ha n (by omega),hb n (by omega)⟩⟩
  | col _ p => exact boundPlaces (onE ∘ p)
  | row p _ => exact boundPlaces (onF ∘ p)

theorem transversal {u : Fin (width n + width n) → Fin q} (hu : Increasing u)
    {t : Fin q → Fin q → M}
    (good : ∀ p : Fin q → Fin q, ∃ x, Covers R x (fun i => t i (p i)))
    (p : Fin m → Int) :
    ∃ x, Covers R x (fun i =>
      t (embed u (onE (p i))).1 (embed u (onE (p i))).2) := by
  letI := Classical.propDecidable
  let row := fun i => (embed u (onE (p i))).1
  let col := fun i => (embed u (onE (p i))).2
  have func {i j : Fin m} (e : row i = row j) : col i = col j := by
    have er : xr n (onE (p i)) = xr n (onE (p j)) :=
      Fin.ext (congrArg (@Fin.val (width n + width n)) (hu.inj _ _ e))
    have ey : yr n (onE (p i)) = yr n (onE (p j)) := by
      have ez : clip n 0 = 0 := Fin.ext (Nat.min_eq_left (Nat.zero_le _))
      simp only [yr,onE,ez]
      exact er
    simp only [col,embed,ey]
  let f := fun l : Fin q => if h : ∃ i, row i = l then col h.choose else l
  obtain ⟨x,hx⟩ := good f
  refine ⟨x,?_⟩
  intro i
  have eq : f (row i) = col i := by
    have h : ∃ j, row j = row i := ⟨i,rfl⟩
    rw [show f (row i) = _ from dite_eq_left h]
    exact func h.choose_spec
  have hi : R.hits x (t (row i) (f (row i))) := hx (row i)
  rw [eq] at hi
  exact hi

theorem matrixFinite [Bounded J] (all : ∀ n : Nat, Matrix R k (n+1)) (f : J → Request L k) :
    ∃ a, ∀ j, (f j).test R a := by
  obtain ⟨n,hn⟩ := finiteBound (fun j => (f j).bound.choose)
  have fits : ∀ j, (f j).fits n := fun j => (f j).bound.choose_spec n (Nat.le_of_lt (hn j))
  let sym := fun j => (f j).tag
  obtain ⟨b,hb,extract⟩ := squares L sym n
  have matrix : Matrix R k b := by
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl _ hb)
    | succ q => exact all q
  obtain ⟨t,bad,good⟩ := matrix
  let y := fun p : Square b => t p.1 p.2
  obtain ⟨u,hu,e⟩ := extract y
  let a := y ∘ embed u ∘ uncell
  have ae : a ∘ cell = y ∘ embed u := by funext z; simp [a,cellInv]
  have cmp (r : Nat) (z : Fin r → Place) :
      a ∘ cell ∘ z = y ∘ embed u ∘ z := by funext j; exact congrFun ae (z j)
  refine ⟨a,?_⟩
  intro j
  have hj := fits j
  have tag : sym j = (f j).tag := rfl
  generalize f j = w at tag hj ⊢
  cases w with
  | cmp t' p r eq =>
    have h := e j
    rw [tag] at h
    simp only [Request.test,cmp]
    exact h p r eq hj.1 hj.2
  | col m p =>
    simp only [Request.test,cmp]
    exact transversal hu good p
  | row p inj =>
    simp only [Request.test,cmp]
    let col := fun i => (embed u (onF (p i))).2
    have one : OneOne col := by
      intro i j h
      have e0 : (Fin.natAdd (width n) (yr n (onF (p i)))) =
          Fin.natAdd (width n) (yr n (onF (p j))) := hu.inj _ _ h
      have e1 : yr n (onF (p i)) = yr n (onF (p j)) :=
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val e0))
      apply inj i j
      rcases Nat.lt_trichotomy (p i) (p j) with lt|he|gt
      · have hlt := (yrLT (hj i) (hj j)).mpr (Or.inr ⟨rfl,lt⟩)
        exact False.elim (Nat.ne_of_lt hlt (congrArg Fin.val e1))
      · exact he
      · have hlt := (yrLT (hj j) (hj i)).mpr (Or.inr ⟨rfl,gt⟩)
        exact False.elim (Nat.ne_of_lt hlt (congrArg Fin.val e1.symm))
    exact bad (embed u (onF 0)).1 col one

abbrev Rest (r : Nat) := Sum {i : Int // i ≠ 0} (Fin r)

def includeRest (p : Fin m → Nat) : Rest m → Place
  | .inl i => onE i.val
  | .inr j => onF (p j)

theorem restShape {p t : Fin m → Nat} (h : ∀ i j, p i < p j ↔ t i < t j) :
    sameShape (includeRest p) (includeRest t) := by
  constructor
  · intro i j; cases i <;> cases j <;> exact Iff.rfl
  · intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact Iff.rfl
      | inr j => simp [lex,includeRest,onE,onF,i.property]
    | inr i =>
      cases j with
      | inl j => simp [lex,includeRest,onE,onF,Ne.symm j.property]
      | inr j => simpa [lex,includeRest,onF] using h i j

end
end Resilience.Extraction
