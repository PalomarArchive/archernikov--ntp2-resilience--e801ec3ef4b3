module
public import NTP2Resilience.Prefix

/-!
# Simultaneous finite Ramsey for tuples

The colourings have possibly different arities and permit repetitions.
First make the largest value of a tuple interchangeable with any larger
value. Then mark its occurrences and use induction on the arity.
-/

namespace Resilience.Extraction
@[expose] public section
set_option autoImplicit false
open Bounded
variable {I J : Type}
instance : Bounded Bool where
  cap := 2
  code := fun b => if b then 1 else 0
  bound b := by cases b <;> decide
  inj := by intro i j; cases i <;> cases j <;> decide

noncomputable instance sigmaB {I : Type} [Bounded I] (J : I → Type)
    [∀ i, Bounded (J i)] : Bounded (Sigma J) :=
  let boundJ := finiteBound (fun i => cap (J i))
  let k := boundJ.choose
  have h : ∀ y : Sigma J, code y.2 < k := fun y => Nat.lt_trans (bound _) (boundJ.choose_spec _)
  { cap := cap I * k
    code := fun y => code y.1 * k + code y.2
    bound := fun y => sep (d:=0) (bound y.1) (h y)
    inj := by
      rintro ⟨i,x⟩ ⟨j,y⟩ e
      have p := split (h ⟨i,x⟩) (h ⟨j,y⟩) e
      have eq : i = j := inj _ _ p.1
      subst j
      exact congrArg (Sigma.mk i) (inj _ _ p.2) }

noncomputable instance funcB (n : Nat) (J : Type) [Bounded J] : Bounded (Fin n → J) :=
  finitePi n J

def OrderEq {n : Nat} (u v : I → Fin n) :=
  ∀ i j, (u i).val < (u j).val ↔ (v i).val < (v j).val

def Increasing {m n : Nat} (u : Fin n → Fin m) :=
  ∀ i j, i.val < j.val → (u i).val < (u j).val

theorem Increasing.inj {m n : Nat} {u : Fin n → Fin m} (h : Increasing u) : OneOne u := by
  intro i j e
  rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
  · exact False.elim (Nat.ne_of_lt (h _ _ lt) (congrArg Fin.val e))
  · exact Fin.ext eq
  · exact False.elim (Nat.ne_of_lt (h _ _ gt) (congrArg Fin.val e.symm))

/- Simultaneous finite Ramsey for finitely many Boolean colourings of
   tuples, allowing repetitions. Equivalently colour increasing tuples
   together with each of the finitely many equality/order patterns. -/
def TupleRamsey : Prop :=
  ∀ (I : Type) [Bounded I] (arity : I → Nat) (n : Nat), ∃ m : Nat,
    ∀ c : ∀ i, (Fin (arity i) → Fin m) → Prop,
      ∃ u : Fin n → Fin m, Increasing u ∧
        ∀ i (p q : Fin (arity i) → Fin n), OrderEq p q →
          (c i (u ∘ p) ↔ c i (u ∘ q))

theorem monoPoints (ram : TupleRamsey) [Bounded I] (c : I → Nat → Prop) (n : Nat) :
    ∃ u : Fin n → Nat, OneOne u ∧ ∀ i j l, c i (u j) ↔ c i (u l) := by
  obtain ⟨m,hm⟩ := ram I (fun _ => 1) n
  obtain ⟨u,hu,hc⟩ := hm (fun i p => c i (p 0).val)
  refine ⟨Fin.val ∘ u,fun j l e => hu.inj j l (Fin.ext e),?_⟩
  intro i j l
  exact hc i (fun _ => j) (fun _ => l) (fun _ _ => by simp)

variable {s k m n r : Nat}
theorem Increasing.comp {v : Fin n → Fin m} {u : Fin r → Fin n}
    (hv : Increasing v) (hu : Increasing u) : Increasing (v ∘ u) :=
  fun i j h => hv _ _ (hu i j h)

def hit (P : Fin m → Prop) (n : Nat) := ∃ u : Fin n → Fin m, Increasing u ∧ ∀ i, P (u i)

theorem hit_zero {P : Fin m → Prop} : hit P 0 :=
  ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem hit_skip {P : Fin (m+1) → Prop} (h : hit (fun i : Fin m => P i.succ) n) :
    hit P n := by
  obtain ⟨u,hu,hp⟩ := h
  exact ⟨fun i => (u i).succ,fun i j lt => Nat.succ_lt_succ (hu i j lt),hp⟩

theorem hit_add {P : Fin (m+1) → Prop} (p : P 0) (h : hit (fun i : Fin m => P i.succ) n) :
    hit P (n+1) := by
  obtain ⟨u,hu,hp⟩ := h
  let v : Fin (n+1) → Fin (m+1) := Fin.cases 0 (fun i => (u i).succ)
  refine ⟨v,?_,?_⟩
  · intro i j lt
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [v] at lt ⊢
    exact hu _ _ lt
  · intro i
    cases i using Fin.cases with
    | zero => exact p
    | succ i => exact hp i

theorem binary (a b m : Nat) (le : a+b ≤ m) (P : Fin m → Prop) :
    hit P a ∨ hit (fun i => ¬P i) b := by
  induction m generalizing a b with
  | zero =>
    have e : a = 0 := by omega
    subst a; exact Or.inl hit_zero
  | succ m ih =>
    cases a with
    | zero => exact Or.inl hit_zero
    | succ a =>
      cases b with
      | zero => exact Or.inr hit_zero
      | succ b =>
        by_cases p : P 0
        · rcases ih a (b+1) (by omega) (fun i => P i.succ) with t|f
          · exact Or.inl (hit_add p t)
          · exact Or.inr (hit_skip f)
        · rcases ih (a+1) b (by omega) (fun i => P i.succ) with t|f
          · exact Or.inl (hit_skip t)
          · exact Or.inr (hit_add p f)

theorem vectorPigeonhole (I : Type) [Bounded I] (n : Nat) :
    ∃ m : Nat, ∀ c : I → Fin m → Prop, ∃ u : Fin n → Fin m,
      Increasing u ∧ ∀ i j k, c i (u j) ↔ c i (u k) := by
  have aux (s n : Nat) : ∃ m : Nat, ∀ c : I → Fin m → Prop, ∃ u : Fin n → Fin m,
      Increasing u ∧ ∀ i, code i < s → ∀ j k, c i (u j) ↔ c i (u k) := by
    induction s generalizing n with
    | zero => exact ⟨n,fun _ => ⟨id,fun _ _ h => h,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩⟩
    | succ s ih =>
      obtain ⟨m,hm⟩ := ih (n+n)
      refine ⟨m,?_⟩
      intro c
      obtain ⟨v,hv,cv⟩ := hm c
      by_cases h : ∃ i : I, code i = s
      · obtain ⟨i,hi⟩ := h
        have next : ∃ u : Fin n → Fin (n+n), Increasing u ∧
            ∀ j k, c i (v (u j)) ↔ c i (v (u k)) := by
          rcases binary n n (n+n) (Nat.le_refl _) (fun j => c i (v j)) with
            ⟨u,hu,t⟩ | ⟨u,hu,t⟩
          · exact ⟨u,hu,fun j k => iff_of_true (t j) (t k)⟩
          · exact ⟨u,hu,fun j k => iff_of_false (t j) (t k)⟩
        obtain ⟨u,hu,cu⟩ := next
        refine ⟨v ∘ u,hv.comp hu,?_⟩
        intro l lt j k
        by_cases e : code l = s
        · have e' : l = i := inj _ _ (e.trans hi.symm)
          subst l; exact cu j k
        · exact cv l (by omega) _ _
      · have inc : Increasing (Fin.castAdd (n:=n) n) := fun _ _ e => e
        refine ⟨v ∘ Fin.castAdd n,hv.comp inc,?_⟩
        intro i lt
        have ne : code i ≠ s := fun e => h ⟨i,e⟩
        exact fun j k => cv i (by omega) _ _
  obtain ⟨m,hm⟩ := aux (cap I) n
  refine ⟨m,?_⟩
  intro c
  obtain ⟨u,hu,cu⟩ := hm c
  exact ⟨u,hu,fun i => cu i (bound i)⟩

/- Vary all occurrences of one largest value simultaneously. -/
def Vary (i j : Fin n) (p q : Fin r → Fin n) : Prop :=
  ∀ a, (p a = i ∧ q a = j) ∨
    (p a = q a ∧ (p a).val < i.val ∧ (q a).val < j.val)

theorem Vary.symm {i j : Fin n} {p q : Fin r → Fin n} (h : Vary i j p q) :
    Vary j i q p := by
  intro a
  rcases h a with ⟨e,f⟩|⟨e,f,g⟩
  · exact Or.inl ⟨f,e⟩
  · exact Or.inr ⟨e.symm,g,f⟩

theorem Vary.mono {i j : Fin n} {p q : Fin r → Fin n} (h : Vary i j p q)
    {v : Fin n → Fin m} (hv : Increasing v) :
    Vary (v i) (v j) (v ∘ p) (v ∘ q) := by
  intro a
  rcases h a with ⟨e,f⟩|⟨e,f,g⟩
  · exact Or.inl ⟨congrArg v e,congrArg v f⟩
  · exact Or.inr ⟨congrArg v e,hv _ _ f,hv _ _ g⟩

abbrev Colors (ar : I → Nat) (m : Nat) := ∀ t : I, (Fin (ar t) → Fin m) → Prop

def EndHom {ar : I → Nat} (c : Colors ar m) (u : Fin n → Fin m) (s : Nat) :=
  ∀ (t : I) (i j : Fin n) (p q : Fin (ar t) → Fin n), i.val < s → Vary i j p q →
    (c t (u ∘ p) ↔ c t (u ∘ q))

def splice (s : Nat) (v : Fin (k+1) → Fin m) (i : Fin (s+1+k)) : Fin (s+m) :=
  if h : i.val < s then ⟨i.val,by omega⟩
  else ⟨s + (v ⟨i.val-s,by omega⟩).val,by have := (v ⟨i.val-s,by omega⟩).isLt; omega⟩

theorem splice_before {v : Fin (k+1) → Fin m} {i : Fin (s+1+k)}
    (hi : i.val < s) : (splice s v i).val = i.val := by rw [splice,dite_eq_left hi]

theorem splice_later {v : Fin (k+1) → Fin m} {i : Fin (s+1+k)}
    (hi : s ≤ i.val) : (splice s v i).val = s + (v ⟨i.val-s,by omega⟩).val := by
  rw [splice,dite_eq_right (Nat.not_lt_of_le hi)]

theorem splice_inc {v : Fin (k+1) → Fin m} (hv : Increasing v) (s : Nat) :
    Increasing (splice s v) := by
  intro i j lt
  by_cases h : j.val < s
  · rw [splice_before h,splice_before (show i.val < s by omega)]
    exact lt
  rw [splice_later (show s ≤ j.val by omega)]
  by_cases b : i.val < s
  · rw [splice_before b]; omega
  rw [splice_later (show s ≤ i.val by omega)]
  apply Nat.add_lt_add_left
  apply hv
  simp only
  omega

def fill (s : Nat) (x : Fin m) : Sum Unit (Fin s) → Fin (s+m)
  | .inl _ => Fin.natAdd s x
  | .inr i => Fin.castAdd m i

theorem variedWords {i j : Fin (s+1+k)} {p q : Fin r → Fin (s+1+k)}
    (hi : i.val = s) (hj : s ≤ j.val) (v : Fin (k+1) → Fin m) (h : Vary i j p q) :
    ∃ a : Fin r → Sum Unit (Fin s), ∃ x y : Fin (k+1),
      splice s v ∘ p = fill s (v x) ∘ a ∧ splice s v ∘ q = fill s (v y) ∘ a := by
  let a := fun l => if e : (p l).val < s then
    (Sum.inr ⟨(p l).val,e⟩ : Sum Unit (Fin s)) else .inl ()
  refine ⟨a,⟨i.val-s,by omega⟩,⟨j.val-s,by omega⟩,?_⟩
  constructor <;> funext l <;> apply Fin.ext <;> simp only [Function.comp_apply]
  · rcases h l with ⟨e,_⟩|⟨_,lt,_⟩
    · simp only [a,e,dite_eq_right (show ¬i.val < s by omega),fill,Fin.val_natAdd]
      exact splice_later (by omega)
    · have lt' : (p l).val < s := by omega
      simp only [a,dite_eq_left lt',fill,Fin.val_castAdd]
      exact splice_before lt'
  · rcases h l with ⟨e,f⟩|⟨e,lt,_⟩
    · simp only [a,e,f,dite_eq_right (show ¬i.val < s by omega),fill,Fin.val_natAdd]
      exact splice_later hj
    · have lt' : (p l).val < s := by omega
      simp only [a,dite_eq_left lt',fill,Fin.val_castAdd,←e]
      exact splice_before lt'

theorem preHom [Bounded I] (ar : I → Nat) (s k : Nat) :
    ∃ m : Nat, ∀ c : Colors ar m, ∃ u : Fin (s+k) → Fin m,
      Increasing u ∧ EndHom c u s := by
  induction s generalizing k with
  | zero => exact ⟨0+k,fun _ => ⟨id,fun _ _ h => h,
      fun _ _ _ _ _ lt => False.elim (Nat.not_lt_zero _ lt)⟩⟩
  | succ s ih =>
    let C := Sigma (fun t : I => Fin (ar t) → Sum Unit (Fin s))
    obtain ⟨b,hb⟩ := vectorPigeonhole C (k+1)
    obtain ⟨m,hm⟩ := ih b
    refine ⟨m,?_⟩
    intro c
    obtain ⟨u,hu,cu⟩ := hm c
    let col := fun (p : C) (x : Fin b) => c p.1 (u ∘ fill s x ∘ p.2)
    obtain ⟨v,hv,cv⟩ := hb col
    have inc := splice_inc hv s
    refine ⟨u ∘ splice s v,hu.comp inc,?_⟩
    intro t i j p q lt h
    by_cases e : i.val < s
    · exact cu t _ _ _ _ (by rw [splice_before e]; exact e) (h.mono inc)
    by_cases f : j.val < s
    · exact (cu t _ _ _ _ (by rw [splice_before f]; exact f) (h.symm.mono inc)).symm
    obtain ⟨a,x,y,px,qy⟩ := variedWords (by omega) (by omega) v h
    change c t (u ∘ (splice s v ∘ p)) ↔ c t (u ∘ (splice s v ∘ q))
    rw [px,qy]
    exact cv ⟨t,a⟩ x y

theorem maxIndex {a : Nat} (ne : 0 < a) (p : Fin a → Fin n) :
    ∃ j, ∀ l, (p l).val ≤ (p j).val := by
  have aux (b : Nat) (hb : ∀ l, (p l).val < b) : ∃ j, ∀ l, (p l).val ≤ (p j).val := by
    induction b with
    | zero => exact False.elim (Nat.not_lt_zero _ (hb ⟨0,ne⟩))
    | succ b ih =>
      by_cases h : ∃ i, (p i).val = b
      · obtain ⟨i,hi⟩ := h
        exact ⟨i,fun l => by have := hb l; omega⟩
      · apply ih
        intro l
        have e : (p l).val ≠ b := fun he => h ⟨l,he⟩
        have := hb l
        omega
  exact aux n (fun l => (p l).isLt)

/- Compress the nonmaximum positions to at most k argument places.
   'back' supplies the inverse there. Unused places may repeat j. -/
def remove (a : r ≤ k+1) (j l : Fin r) (ne : l ≠ j) : Fin k :=
  ⟨if l.val < j.val then l.val else l.val-1,
    by have h : l.val ≠ j.val := fun e => ne (Fin.ext e); split <;> omega⟩

def back (k : Nat) (j : Fin r) (i : Fin k) : Fin r :=
  if h : i.val < j.val then ⟨i.val,by omega⟩
  else if h' : i.val+1 < r then ⟨i.val+1,h'⟩ else j

theorem back_remove (a : r ≤ k+1) (j l : Fin r) (ne : l ≠ j) :
    back k j (remove a j l ne) = l := by
  have neq : l.val ≠ j.val := fun e => ne (Fin.ext e)
  apply Fin.ext
  unfold back remove
  by_cases rev : l.val < j.val
  · simp [rev]
  · have gt : j.val < l.val := by omega
    have h1 : ¬ l.val-1 < j.val := by omega
    have h2 : l.val-1+1 < r := by omega
    simp [rev,h1,h2]
    omega

def mask (a : r ≤ k+1) (j : Fin r) (p : Fin r → Fin n) (l : Fin r) :
    Sum Unit (Fin k) :=
  if e : (p l).val < (p j).val
  then .inr (remove a j l (fun h => Nat.ne_of_lt e (congrArg (fun z => (p z).val) h)))
  else .inl ()

def reinsert (b : Fin r → Sum Unit (Fin k)) (v : Fin k → Fin n) (i : Fin r) : Fin (n+1) :=
  match b i with
  | .inl _ => Fin.last n
  | .inr l => (v l).castSucc

theorem toLast {a : r ≤ k+1} {j : Fin r} {p q : Fin r → Fin n}
    (mx : ∀ i, (p i).val ≤ (p j).val) (eq : OrderEq p q)
    {u : Fin n → Fin m} (inc : Increasing u) :
    Vary (u (q j)).castSucc (Fin.last m) (Fin.castSucc ∘ u ∘ q)
      (reinsert (mask a j p) (u ∘ (q ∘ back k j))) := by
  intro l
  by_cases h : (p l).val < (p j).val
  · have e := inc _ _ ((eq _ _).mp h)
    simp only [reinsert,mask,dite_eq_left h,Function.comp_apply,back_remove]
    exact Or.inr ⟨trivial,e,(u (q l)).isLt⟩
  · have he : (q l).val = (q j).val := by
      have := eq l j
      have := eq j l
      have := mx l
      omega
    simp only [reinsert,mask,dite_eq_right h,Function.comp_apply]
    exact Or.inl ⟨congrArg (Fin.castSucc ∘ u) (Fin.ext he),trivial⟩

theorem boundedRamsey [Bounded I] (ar : I → Nat) (k : Nat) (hk : ∀ t, ar t ≤ k) (n : Nat) :
    ∃ m : Nat, ∀ c : Colors ar m, ∃ u : Fin n → Fin m, Increasing u ∧
      ∀ t (p q : Fin (ar t) → Fin n), OrderEq p q → (c t (u ∘ p) ↔ c t (u ∘ q)) := by
  induction k generalizing I with
  | zero =>
    refine ⟨n,fun c => ⟨id,fun _ _ h => h,?_⟩⟩
    intro t p q _
    have he : p = q := by funext j; have := hk t; have := j.isLt; omega
    rw [he]
  | succ k ih =>
    let C := Sigma (fun t : I => Fin (ar t) → Sum Unit (Fin k))
    obtain ⟨b,hb⟩ := ih (I:=C) (fun _ => k) (fun _ => Nat.le_refl _)
    obtain ⟨m,hm⟩ := preHom ar b 1
    refine ⟨m,?_⟩
    intro c
    obtain ⟨v,hv,cv⟩ := hm c
    let clr := fun (z : C) (x : Fin k → Fin b) => c z.1 (v ∘ reinsert z.2 x)
    obtain ⟨u,hu,cu⟩ := hb clr
    have inc : Increasing (Fin.castSucc (n:=b)) := fun _ _ h => h
    refine ⟨v ∘ Fin.castSucc ∘ u,hv.comp (inc.comp hu),?_⟩
    intro t p q eq
    by_cases h : 0 < ar t
    · obtain ⟨j,mx⟩ := maxIndex h p
      let a := mask (hk t) j p
      have varyP := toLast (a:=hk t) mx (q:=p) (fun _ _ => Iff.rfl) hu
      have varyQ := toLast (a:=hk t) mx eq hu
      have left := cv t _ _ _ _ (u (p j)).isLt varyP
      have right := cv t _ _ _ _ (u (q j)).isLt varyQ
      have middle := cu ⟨t,a⟩ (p ∘ back k j) (q ∘ back k j)
        (fun l r => eq (back k j l) (back k j r))
      exact left.trans (middle.trans right.symm)
    · have he : p = q := by funext j; have := j.isLt; omega
      rw [he]

theorem tupleRamsey : TupleRamsey := by
  intro I h ar n
  obtain ⟨b,hb⟩ := finiteBound ar
  exact boundedRamsey ar b (fun t => Nat.le_of_lt (hb t)) n

end
end Resilience.Extraction
