import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Combinatorics.SimpleGraph.Maps
import PEqualNP.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.Free

namespace PEqualNP.Outside.L_pcx_679.Gadget

open BigOperators

abbrev C := Fin 3

noncomputable def solutions {A : Type} [Fintype A] (p : A → Prop) : Finset A := by
  classical
  exact Finset.univ.filter p

noncomputable def count {A : Type} [Fintype A] (p : A → Prop) : Nat := (solutions p).card

theorem mem_solutions {A : Type} [Fintype A] (p : A → Prop) (a : A) :
    a ∈ solutions p ↔ p a := by
  classical
  simp [solutions]

theorem count_congr {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B)
    {p : A → Prop} {q : B → Prop} (h : ∀ a, p a ↔ q (e a)) : count p = count q := by
  let f : (solutions p : Type) ≃ (solutions q : Type) :=
    { toFun := fun a => ⟨e a.val, (mem_solutions _ _).mpr ((h a.val).mp ((mem_solutions _ _).mp a.property))⟩
      invFun := fun b => ⟨e.symm b.val, (mem_solutions _ _).mpr ((h _).mpr (by
        simpa only [Equiv.apply_symm_apply] using (mem_solutions _ _).mp b.property))⟩
      left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
  simpa only [count, Fintype.card_coe] using Fintype.card_congr f

theorem count_prod {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) (q : B → Prop) :
    count (fun x : A × B => p x.1 ∧ q x.2) = count p * count q := by
  let S := solutions p
  let T := solutions q
  let U := solutions (fun x : A × B => p x.1 ∧ q x.2)
  let e : (U : Type) ≃ Prod (↥S) (↥T) :=
    { toFun := fun a => ⟨⟨a.val.1,(mem_solutions _ _).mpr ((mem_solutions _ _).mp a.property).1⟩,
                         ⟨a.val.2,(mem_solutions _ _).mpr ((mem_solutions _ _).mp a.property).2⟩⟩
      invFun := fun a => ⟨(a.1.val,a.2.val),(mem_solutions _ _).mpr
        ⟨(mem_solutions _ _).mp a.1.property,(mem_solutions _ _).mp a.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [U, S, T, count, Fintype.card_coe, Fintype.card_prod] using Fintype.card_congr e

theorem count_split {A B : Type} [Fintype A] [Fintype B] (p : A → B → Prop) :
    count (fun x : A × B => p x.1 x.2) = ∑ a : A, count (p a) := by
  classical
  let e : (solutions (fun x : A × B => p x.1 x.2) : Type) ≃
      Σ a : A, (solutions (p a) : Type) :=
    { toFun := fun x =>
        have h := (mem_solutions (fun x : A × B => p x.1 x.2) x.val).mp x.property
        ⟨x.val.1, x.val.2, (mem_solutions (p x.val.1) x.val.2).mpr h⟩
      invFun := fun x =>
        ⟨(x.1,x.2.val),(mem_solutions (fun x : A × B => p x.1 x.2) (x.1,x.2.val)).mpr
          ((mem_solutions (p x.1) x.2.val).mp x.2.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [count, Fintype.card_coe, Fintype.card_sigma] using Fintype.card_congr e

theorem count_zero {A : Type} [Fintype A] {p : A → Prop} (h : ∀ a, ¬p a) : count p = 0 := by
  have eq : solutions p = ∅ := by
    ext a
    simp [mem_solutions, h a]
  simp [count, eq]

theorem count_filter {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    count p = (Finset.univ.filter p).card := by
  have eq : solutions p = Finset.univ.filter p := by
    ext a
    simp [mem_solutions]
  rw [count, eq]

abbrev GColors := C × C × C × C × C × C × C

def gridAt (y : GColors) (i : Fin 7) : C :=
  if i = 0 then y.1 else if i = 1 then y.2.1 else if i = 2 then y.2.2.1
  else if i = 3 then y.2.2.2.1 else if i = 4 then y.2.2.2.2.1
  else if i = 5 then y.2.2.2.2.2.1 else y.2.2.2.2.2.2

def toColors (y : Fin 7 → C) : GColors := (y 0,y 1,y 2,y 3,y 4,y 5,y 6)

theorem grid_roundtrip (y : Fin 7 → C) (i : Fin 7) : gridAt (toColors y) i = y i := by
  fin_cases i <;> rfl

def gridColor (a b c : C) (y : Fin 7 → C) (i j : C) : C :=
  if i = 0 then (if j = 0 then a else if j = 1 then b else c)
  else y ⟨3*(i.val-1)+j.val, by have := i.isLt; have := j.isLt; omega⟩

def gadget (a b c : C) (y : Fin 7 → C) : Prop :=
  (∀ i j k l : C, i ≠ k → j ≠ l → gridColor a b c y i j ≠ gridColor a b c y k l) ∧
  y 6 ≠ y 0 ∧ y 6 ≠ y 3

def rowCross (a b c d e f : C) : Prop :=
  a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ f ∧ c ≠ d ∧ c ≠ e

instance (a b c d e f : C) : Decidable (rowCross a b c d e f) :=
  inferInstanceAs (Decidable (a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ f ∧ c ≠ d ∧ c ≠ e))

def test' (a b c : C) (y : GColors) : Bool :=
  decide (rowCross a b c y.1 y.2.1 y.2.2.1 ∧
    rowCross a b c y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 ∧
    rowCross y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2.1 ∧
    y.2.2.2.2.2.2 ≠ y.1 ∧ y.2.2.2.2.2.2 ≠ y.2.2.2.1)

theorem compare_rows (u v : C → C) :
    (∀ j l : C, j ≠ l → u j ≠ v l) ↔ rowCross (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) := by
  constructor
  · intro h
    exact ⟨h 0 1 (by decide),h 0 2 (by decide),h 1 0 (by decide),
      h 1 2 (by decide),h 2 0 (by decide),h 2 1 (by decide)⟩
  · rintro ⟨a,b,c,d,e,f⟩ j l h
    have all : ∀ j : C, j=0 ∨ j=1 ∨ j=2 := by decide +kernel
    rcases all j with rfl|rfl|rfl <;> rcases all l with rfl|rfl|rfl <;>
      first | exact (h rfl).elim | assumption

theorem compare_grid (f : C → C → C) :
    (∀ i j k l : C, i ≠ k → j ≠ l → f i j ≠ f k l) ↔
      (∀ j l : C, j ≠ l → f 0 j ≠ f 1 l) ∧
      (∀ j l : C, j ≠ l → f 0 j ≠ f 2 l) ∧
      (∀ j l : C, j ≠ l → f 1 j ≠ f 2 l) := by
  constructor
  · intro h
    exact ⟨fun j l => h 0 j 1 l (by decide), fun j l => h 0 j 2 l (by decide), fun j l => h 1 j 2 l (by decide)⟩
  · rintro ⟨a,b,c⟩ i j k l h p
    have all : ∀ j : C, j=0 ∨ j=1 ∨ j=2 := by decide +kernel
    rcases all i with rfl|rfl|rfl <;> rcases all k with rfl|rfl|rfl <;>
      first | exact (h rfl).elim | exact a j l p | exact b j l p | exact c j l p
            | exact (a l j p.symm).symm | exact (b l j p.symm).symm | exact (c l j p.symm).symm

theorem cells (a b c : C) (y : Fin 7 → C) :
    gridColor a b c y 0 0 = a ∧ gridColor a b c y 0 1 = b ∧ gridColor a b c y 0 2 = c ∧
    gridColor a b c y 1 0 = y 0 ∧ gridColor a b c y 1 1 = y 1 ∧ gridColor a b c y 1 2 = y 2 ∧
    gridColor a b c y 2 0 = y 3 ∧ gridColor a b c y 2 1 = y 4 ∧ gridColor a b c y 2 2 = y 5 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem test_spec (a b c : C) (y : Fin 7 → C) :
    gadget a b c y ↔ test' a b c (toColors y) = true := by
  obtain ⟨a0,b0,c0,a1,b1,c1,a2,b2,c2⟩ := cells a b c y
  simp only [gadget, compare_grid, compare_rows, a0,b0,c0,a1,b1,c1,a2,b2,c2,
    test', toColors]
  constructor
  · intro h
    exact decide_eq_true ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩
  · intro h
    obtain ⟨a,b,c,rest⟩ := of_decide_eq_true h
    exact ⟨⟨a,b,c⟩,rest⟩

theorem gadget_fixed (a b c : C) :
    (Finset.univ.filter (fun y : GColors => test' a b c y = true)).card =
      if c = -(a+b) then 2 else 0 := by
  have f : ∀ x : C, x=0 ∨ x=1 ∨ x=2 := by decide +kernel
  rcases f a with rfl|rfl|rfl <;> rcases f b with rfl|rfl|rfl <;> rcases f c with rfl|rfl|rfl <;> decide +kernel

theorem gadget_count (a b c : C) :
    count (gadget a b c) = if c = -(a+b) then 2 else 0 := by
  let e : (Fin 7 → C) ≃ GColors :=
    ⟨toColors,gridAt,fun y => funext (grid_roundtrip y),fun _ => rfl⟩
  rw [count_congr e (q := fun y => test' a b c y = true) (fun y => test_spec a b c y), count_filter]
  exact gadget_fixed a b c

def charged {t : Nat} (s : Fin t → C) := Finset.univ.filter (fun v => s v ≠ 0)

theorem charged_card {t : Nat} (s : Fin t → C) :
    (charged s).card = (Finset.univ.filter (fun v => s v = 1)).card +
      (Finset.univ.filter (fun v => s v = 2)).card := by
  have one : ∀ c : C, c ≠ 0 ↔ c = 1 ∨ c = 2 := by decide +kernel
  have eq : charged s =
      (Finset.univ.filter (fun v => s v = 1)) ∪ (Finset.univ.filter (fun v => s v = 2)) := by
    ext v
    simp [charged, one]
  rw [eq, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun v h₁ h₂ =>
    (by decide : (1:C) ≠ 2) (((Finset.mem_filter.mp h₁).2).symm.trans (Finset.mem_filter.mp h₂).2))

def partialSum {d : Nat} (w : Fin d → C) (j : Fin (d+1)) : C :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j.val), w i

theorem partial_zero {d : Nat} (w : Fin d → C) : partialSum w 0 = 0 := by
  simp [partialSum]

theorem partial_last {d : Nat} (w : Fin d → C) :
    partialSum w (Fin.last d) = ∑ i, w i := by
  simp [partialSum]

theorem partial_succ {d : Nat} (w : Fin d → C) (i : Fin d) :
    partialSum w i.succ = partialSum w i.castSucc + w i := by
  classical
  have eq : Finset.univ.filter (fun j : Fin d => j.val < i.succ.val) =
      insert i (Finset.univ.filter (fun j : Fin d => j.val < i.castSucc.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_castSucc, Fin.val_succ]
    constructor
    · intro hj
      by_cases h : j.val = i.val
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (by omega)
    · intro hh
      rcases hh with rfl | hh <;> omega
  have ne : i ∉ Finset.univ.filter (fun j : Fin d => j.val < i.castSucc.val) := by simp
  unfold partialSum
  rw [eq, Finset.sum_insert ne, add_comm]

theorem val_sum {A : Type} (S : Finset A) (f : A → C) :
    (∑ i ∈ S, f i).val = (∑ i ∈ S, (f i).val) % 3 := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Fin.val_add, ih]
    omega

theorem signed_sum {t d : Nat} (s x : Fin t → C) (e : Fin d ≃ (charged s : Type)) (o : C)
    (hs : (∑ i : Fin t, (s i).val) % 3 = 0) :
    (∑ i : Fin d, s (e i).val * (x (e i).val - o)) = 0 ↔
      (∑ i : Fin t, (s i).val * (x i).val) % 3 = 0 := by
  classical
  have sub : (∑ i : Fin d, s (e i).val * (x (e i).val - o)) =
      ∑ i : Fin t, s i * (x i - o) := by
    calc
      _ = ∑ j : (charged s : Type), s j.val * (x j.val - o) := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ j ∈ charged s, s j * (x j - o) := Finset.sum_coe_sort (charged s) (fun j => s j*(x j-o))
      _ = _ := by
        unfold charged
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : s i = 0 <;> simp [h]
  rw [sub]
  have sc : (∑ i : Fin t, s i) = 0 := by
    apply Fin.ext
    simpa only [val_sum, Fin.val_zero] using hs
  rw [show (∑ i : Fin t, s i * (x i - o)) = ∑ i : Fin t, s i * x i by
    rw [show (∑ i : Fin t, s i * (x i - o)) = (∑ i : Fin t, s i*x i)-(∑ i : Fin t, s i)*o by
      simp [Finset.sum_sub_distrib, mul_sub, Finset.sum_mul]]
    simp [sc]]
  rw [Fin.ext_iff]
  simp only [Fin.val_zero, val_sum, Fin.val_mul]
  have eq : (∑ i : Fin t, (s i).val * (x i).val % 3) % 3 =
      (∑ i : Fin t, (s i).val * (x i).val) % 3 := by
    let f (i : Fin t) := (s i).val * (x i).val
    change (∑ i ∈ Finset.univ, f i % 3) % 3 = (∑ i ∈ Finset.univ, f i) % 3
    generalize (Finset.univ : Finset (Fin t)) = U
    induction U using Finset.induction_on with
    | empty => simp
    | insert i U hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      omega
  rw [eq]

abbrev Priv (d : Nat) :=
  C × (Fin (d+1) → C) × (Fin d → C) × (C × C) × (C × C) × (Fin d → Bool → Fin 7 → C)

def zeroWord {t : Nat} (s x : Fin t → C) : Prop :=
  (∑ i, (s i).val * (x i).val) % 3 = 0

instance {t : Nat} (s x : Fin t → C) : Decidable (zeroWord s x) :=
  inferInstanceAs (Decidable ((∑ i, (s i).val * (x i).val) % 3 = 0))

def initial (o a : C) (y : C × C) : Prop :=
  y.1 ≠ o ∧ y.1 ≠ a ∧ y.2 ≠ o ∧ y.2 ≠ a ∧ y.1 ≠ y.2

def final (b : Bool) (o a : C) (y : C × C) : Prop :=
  y.1 ≠ o ∧ y.1 ≠ a ∧ y.2 ≠ o ∧ y.2 ≠ a ∧ (if b then o ≠ a else y.1 ≠ y.2)

instance (o a : C) (y : C × C) : Decidable (initial o a y) := inferInstanceAs
  (Decidable (y.1 ≠ o ∧ y.1 ≠ a ∧ y.2 ≠ o ∧ y.2 ≠ a ∧ y.1 ≠ y.2))

instance (b : Bool) (o a : C) (y : C × C) : Decidable (final b o a y) :=
  inferInstanceAs (Decidable (y.1 ≠ o ∧ y.1 ≠ a ∧ y.2 ≠ o ∧ y.2 ≠ a ∧
    (if b then o ≠ a else y.1 ≠ y.2)))

theorem initial_count (o a : C) : count (initial o a) = if a=o then 2 else 0 := by
  rw [count_filter]
  have f : ∀ o a : C, (Finset.univ.filter (initial o a)).card = if a=o then 2 else 0 := by decide +kernel
  exact f o a

theorem final_count (b : Bool) (o a : C) :
    count (final b o a) = if b then (if a=o then 0 else 1) else (if a=o then 2 else 0) := by
  rw [count_filter]
  have f : ∀ b : Bool, ∀ o a : C, (Finset.univ.filter (final b o a)).card =
      if b then (if a=o then 0 else 1) else (if a=o then 2 else 0) := by decide +kernel
  exact f b o a

def portA {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C) (i : Fin d) : C :=
  if s (e i).val = 1 then x (e i).val else o

def portB {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C) (i : Fin d) : C :=
  if s (e i).val = 1 then o else x (e i).val

def blockGood {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) (i : Fin d)
    (y : Bool → Fin 7 → C) : Prop :=
  gadget (acc i.castSucc) (portA s x e o i) (mid i) (y false) ∧
  gadget (mid i) (portB s x e o i) (acc i.succ) (y true)

def equation {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) (i : Fin d) : Prop :=
  mid i = -(acc i.castSucc+portA s x e o i) ∧ acc i.succ = -(mid i+portB s x e o i)

instance {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) (i : Fin d) :
    Decidable (equation s x e o acc mid i) := inferInstanceAs (Decidable
      (mid i = -(acc i.castSucc+portA s x e o i) ∧ acc i.succ = -(mid i+portB s x e o i)))

theorem count_pi {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (p : I → A → Prop) :
    count (fun f : I → A => ∀ i, p i (f i)) = ∏ i, count (p i) := by
  classical
  let e : (solutions (fun f : I → A => ∀ i, p i (f i)) : Type) ≃
      ∀ i : I, (solutions (p i) : Type) :=
    { toFun := fun f i => ⟨f.val i,(mem_solutions (p i) (f.val i)).mpr
          ((mem_solutions (fun f : I → A => ∀ i, p i (f i)) f.val).mp f.property i)⟩
      invFun := fun f => ⟨fun i => (f i).val,(mem_solutions (fun f : I → A => ∀ i, p i (f i)) _).mpr
        (fun i => (mem_solutions (p i) (f i).val).mp (f i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [count, Fintype.card_pi, Fintype.card_coe] using Fintype.card_congr e

theorem count_bool {A : Type} [Fintype A] (p r : A → Prop) :
    count (fun f : Bool → A => p (f false) ∧ r (f true)) = count p * count r := by
  let e : (Bool → A) ≃ A × A :=
    ⟨fun f => (f false, f true), fun z b => if b then z.2 else z.1,
      fun f => funext (fun b => by cases b <;> rfl), fun _ => rfl⟩
  exact (count_congr e (p := fun f => p (f false) ∧ r (f true))
    (q := fun z => p z.1 ∧ r z.2) (fun _ => Iff.rfl)).trans (count_prod p r)

theorem two_times_two (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 2 else 0) : Nat) * (if Q then 2 else 0) = if P ∧ Q then 4 else 0 := by
  by_cases a : P <;> by_cases b : Q <;> simp [a,b]

theorem block_count {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) (i : Fin d) :
    count (blockGood s x e o acc mid i) = if equation s x e o acc mid i then 4 else 0 := by
  classical
  calc
    _ = count (gadget (acc i.castSucc) (portA s x e o i) (mid i)) *
        count (gadget (mid i) (portB s x e o i) (acc i.succ)) := count_bool _ _
    _ = _ := by
      rw [gadget_count, gadget_count]
      exact two_times_two (mid i = -(acc i.castSucc+portA s x e o i))
        (acc i.succ = -(mid i+portB s x e o i))

theorem block_total {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) :
    count (fun y : Fin d → Bool → Fin 7 → C => ∀ i, blockGood s x e o acc mid i (y i)) =
      if ∀ i, equation s x e o acc mid i then 4^d else 0 := by
  classical
  calc
    _ = ∏ i, count (blockGood s x e o acc mid i) := count_pi _
    _ = _ := by
      simp only [block_count]
      by_cases h : ∀ i, equation s x e o acc mid i
      · simp [h]
      · rw [ite_eq_right h]
        obtain ⟨i,hi⟩ := not_forall.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def legal {t d : Nat} (b : Bool) (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (y : Priv d) : Prop :=
  initial y.1 (y.2.1 0) y.2.2.2.1 ∧
  final b y.1 (y.2.1 (Fin.last d)) y.2.2.2.2.1 ∧
  ∀ i, blockGood s x e y.1 y.2.1 y.2.2.1 i (y.2.2.2.2.2 i)

def increment {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C)
    (i : Fin d) : C := s (e i).val * (x (e i).val-o)

theorem port_diff {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C) (i : Fin d) :
    portA s x e o i - portB s x e o i = increment s x e o i := by
  have nonzero : s (e i).val ≠ 0 := (Finset.mem_filter.mp (e i).property).2
  have small : ∀ c : C, c ≠ 0 → c = 1 ∨ c = 2 := by decide +kernel
  have law : ∀ u v : C, u-v = 1*(u-v) ∧ v-u = 2*(u-v) := by decide +kernel
  rcases small _ nonzero with h | h
  · simp [portA, portB, increment, h]
  · simpa [portA, portB, increment, h, show (2:C) ≠ 1 by decide] using (law (x (e i).val) o).2

def canonicalAcc {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C) :
    Fin (d+1) → C := fun j => o + partialSum (increment s x e o) j

def canonicalMid {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C) :
    Fin d → C := fun i => -(canonicalAcc s x e o i.castSucc + portA s x e o i)

theorem solve_step (a u v : C) : -(-(a+u)+v) = a+(u-v) := by abel

theorem canonical_iff {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (o : C)
    (acc : Fin (d+1) → C) (mid : Fin d → C) :
    acc 0 = o ∧ (∀ i, equation s x e o acc mid i) ↔
      acc = canonicalAcc s x e o ∧ mid = canonicalMid s x e o := by
  constructor
  · rintro ⟨h0,h⟩
    have eq : acc = canonicalAcc s x e o := by
      funext j
      induction j using Fin.induction with
      | zero => simpa [canonicalAcc, partial_zero] using h0
      | succ i ih =>
        have st := (h i).2
        rw [(h i).1, solve_step, port_diff, ih] at st
        simpa [canonicalAcc, partial_succ, add_assoc] using st
    refine ⟨eq, ?_⟩
    subst acc
    exact funext (fun i => (h i).1)
  · rintro ⟨rfl,rfl⟩
    refine ⟨by simp [canonicalAcc, partial_zero], fun i => ⟨rfl, ?_⟩⟩
    change canonicalAcc s x e o i.succ =
      -(-(canonicalAcc s x e o i.castSucc + _) + _)
    rw [solve_step, port_diff]
    simp [canonicalAcc, partial_succ, add_assoc]

theorem count_one {A : Type} [Fintype A] (a : A) (f : A → Nat) (zero : ∀ i, i ≠ a → f i = 0) :
    (∑ i, f i) = f a := by
  classical
  apply Finset.sum_eq_single
  · intro j _ hj
    exact zero j hj
  · simp

abbrev Rest (d : Nat) := (C × C) × (C × C) × (Fin d → Bool → Fin 7 → C)

def tailOK {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (b : Bool)
    (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) (y : Rest d) : Prop :=
  initial o (acc 0) y.1 ∧ final b o (acc (Fin.last d)) y.2.1 ∧
    ∀ i, blockGood s x e o acc mid i (y.2.2 i)

def accOK {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (b : Bool)
    (o : C) (acc : Fin (d+1) → C) (y : (Fin d → C) × Rest d) : Prop :=
  tailOK s x e b o acc y.1 y.2

def origOK {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (b : Bool)
    (o : C) (y : (Fin (d+1) → C) × (Fin d → C) × Rest d) : Prop :=
  accOK s x e b o y.1 y.2

theorem count_legal {t d : Nat} (s x : Fin t → C) (e : Fin d ≃ (charged s : Type))
    (hs : (∑ i : Fin t, (s i).val) % 3 = 0) (b : Bool) :
    count (legal b s x e) =
      if b then (if zeroWord s x then 0 else 6*4^d) else (if zeroWord s x then 12*4^d else 0) := by
  classical
  have local_count (o : C) (acc : Fin (d+1) → C) (mid : Fin d → C) :
      count (tailOK s x e b o acc mid) =
      (if acc 0=o then 2 else 0) *
        ((if b then (if acc (Fin.last d)=o then 0 else 1) else (if acc (Fin.last d)=o then 2 else 0)) *
          if ∀ i, equation s x e o acc mid i then 4^d else 0) := by
    calc
      _ = count (initial o (acc 0)) * count
          (fun y : (C × C) × (Fin d → Bool → Fin 7 → C) =>
            final b o (acc (Fin.last d)) y.1 ∧ ∀ i, blockGood s x e o acc mid i (y.2 i)) :=
        count_prod (initial o (acc 0)) _
      _ = count (initial o (acc 0)) * (count (final b o (acc (Fin.last d))) *
          count (fun y : Fin d → Bool → Fin 7 → C => ∀ i, blockGood s x e o acc mid i (y i))) :=
        congrArg (count (initial o (acc 0)) * ·)
          (count_prod (final b o (acc (Fin.last d))) (fun y : Fin d → Bool → Fin 7 → C =>
            ∀ i, blockGood s x e o acc mid i (y i)))
      _ = _ := by
        rw [initial_count, final_count]
        exact congrArg (fun k => (if acc 0=o then 2 else 0) * (_ * k)) (block_total s x e o acc mid)
  have eq (o : C) :
      count (origOK s x e b o) =
      if b then (if zeroWord s x then 0 else 2*4^d) else (if zeroWord s x then 4*4^d else 0) := by
    have mid_sum (acc : Fin (d+1) → C) :
        count (accOK s x e b o acc) = ∑ mid, count (tailOK s x e b o acc mid) :=
      count_split (tailOK s x e b o acc)
    have acc_sum : count (origOK s x e b o) = ∑ acc, count (accOK s x e b o acc) :=
      count_split (accOK s x e b o)
    rw [acc_sum]
    have vanish (acc : Fin (d+1) → C) (no : acc ≠ canonicalAcc s x e o) :
        count (accOK s x e b o acc) = 0 := by
      rw [mid_sum]
      apply Finset.sum_eq_zero
      intro mid _
      rw [local_count]
      by_cases a : acc 0 = o
      · have neq : ¬ ∀ i, equation s x e o acc mid i :=
          fun h => no ((canonical_iff s x e o acc mid).mp ⟨a,h⟩).1
        simp [neq]
      · simp [a]
    rw [count_one (canonicalAcc s x e o) _ vanish, mid_sum]
    rw [count_one (canonicalMid s x e o)]
    · rw [local_count]
      have hh := (canonical_iff s x e o (canonicalAcc s x e o) (canonicalMid s x e o)).mpr ⟨rfl,rfl⟩
      have last : canonicalAcc s x e o (Fin.last d) = o ↔ zeroWord s x := by
        unfold canonicalAcc zeroWord increment
        rw [partial_last, ← (signed_sum s x e o hs)]
        exact ⟨fun h => add_left_cancel (h.trans (add_zero o).symm), fun h => by rw [h,add_zero]⟩
      cases b <;> by_cases hz : zeroWord s x <;> simp [hh.1, hh.2, last, hz] <;> omega
    · intro mid no
      rw [local_count]
      have neq : ¬ ∀ i, equation s x e o (canonicalAcc s x e o) mid i := by
        intro h
        have h0 := ((canonical_iff s x e o (canonicalAcc s x e o) (canonicalMid s x e o)).mpr ⟨rfl,rfl⟩).1
        exact no ((canonical_iff s x e o _ _).mp ⟨h0,h⟩).2
      simp [neq]
  calc
    _ = ∑ o : C, count (origOK s x e b o) := count_split (origOK s x e b)
    _ = _ := by
      simp only [eq]
      cases b <;> by_cases h : zeroWord s x <;> simp [h] <;> omega

abbrev Tag (d : Nat) :=
  Unit ⊕ Fin (d+1) ⊕ Fin d ⊕ Bool ⊕ Bool ⊕ (Fin d × Bool × Fin 7)

def oTag {d : Nat} : Tag d := .inl ()
def aTag {d : Nat} (j : Fin (d+1)) : Tag d := .inr (.inl j)
def mTag {d : Nat} (j : Fin d) : Tag d := .inr (.inr (.inl j))
def initTag {d : Nat} (b : Bool) : Tag d := .inr (.inr (.inr (.inl b)))
def endTag {d : Nat} (b : Bool) : Tag d := .inr (.inr (.inr (.inr (.inl b))))
def gTag {d : Nat} (i : Fin d) (b : Bool) (j : Fin 7) : Tag d := .inr (.inr (.inr (.inr (.inr (i,b,j)))))

def assignTag {d : Nat} (y : Priv d) : Tag d → C
  | .inl _ => y.1
  | .inr (.inl j) => y.2.1 j
  | .inr (.inr (.inl j)) => y.2.2.1 j
  | .inr (.inr (.inr (.inl b))) => if b then y.2.2.2.1.2 else y.2.2.2.1.1
  | .inr (.inr (.inr (.inr (.inl b)))) => if b then y.2.2.2.2.1.2 else y.2.2.2.2.1.1
  | .inr (.inr (.inr (.inr (.inr (i,b,j))))) => y.2.2.2.2.2 i b j

def fromTag {d : Nat} (f : Tag d → C) : Priv d :=
  (f oTag, fun i => f (aTag i), fun i => f (mTag i),
    (f (initTag false),f (initTag true)), (f (endTag false),f (endTag true)), fun i b j => f (gTag i b j))

def tagColor {d : Nat} : Priv d ≃ (Tag d → C) where
  toFun := assignTag
  invFun := fromTag
  left_inv := fun _ => rfl
  right_inv := by
    intro f
    funext j
    rcases j with u | (i | (i | (b | (b | ⟨i,b,j⟩))))
    · cases u; rfl
    · rfl
    · rfl
    · cases b <;> rfl
    · cases b <;> rfl
    · rfl

abbrev Site (t d : Nat) := Fin t ⊕ Tag d

def oSite {t d : Nat} : Site t d := .inr oTag
def aSite {t d : Nat} (j : Fin (d+1)) : Site t d := .inr (aTag j)
def iniSite {t d : Nat} (b : Bool) : Site t d := .inr (initTag b)
def endSite {t d : Nat} (b : Bool) : Site t d := .inr (endTag b)

def plate {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (i : Fin d) (b : Bool) (j k : C) : Site t d :=
  if j = 0 then
    if k = 0 then (if b then .inr (mTag i) else aSite i.castSucc)
    else if k = 1 then
      (if (decide (s (e i).val = 1) : Bool) ≠ b then .inl (e i).val else oSite)
    else (if b then aSite i.succ else .inr (mTag i))
  else .inr (gTag i b ⟨3*(j.val-1)+k.val, by have := j.isLt; have := k.isLt; omega⟩)

def edge {A : Type} (u v x y : A) := (x = u ∧ y = v) ∨ (x = v ∧ y = u)

theorem different_of_edge {A : Type} {a b u v : A} (h : edge a b u v) (ne : a ≠ b) : u ≠ v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | exact ne | exact ne.symm

theorem reverse_edge {A : Type} {a b u v : A} (h : edge a b u v) : edge a b v u := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

def plateExtra {t d : Nat} (i : Fin d) (b : Bool) (j : Fin 7) : Site t d :=
  .inr (gTag i b j)

def apart {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (u v : Site t d) : Prop :=
  edge (iniSite false) (iniSite true) u v ∨
  (∃ i : Bool, edge (iniSite i) oSite u v ∨ edge (iniSite i) (aSite 0) u v) ∨
  (∃ i : Bool, edge (endSite i) oSite u v ∨ edge (endSite i) (aSite (Fin.last d)) u v) ∨
  (∃ (i : Fin d) (b : Bool) (a j k l : C), a ≠ k ∧ j ≠ l ∧
    edge (plate s e i b a j) (plate s e i b k l) u v) ∨
  (∃ (i : Fin d) (b : Bool), edge (plateExtra i b 6) (plateExtra i b 0) u v ∨
    edge (plateExtra i b 6) (plateExtra i b 3) u v)

def switchEdge {t d : Nat} (b : Bool) : Site t d → Site t d → Prop :=
  if b then edge oSite (aSite (Fin.last d)) else edge (endSite false) (endSite true)

def graph {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type)) (b : Bool) : SimpleGraph (Site t d) where
  Adj u v := u ≠ v ∧ (apart s e u v ∨ switchEdge b u v)
  symm := by
    constructor
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with hp | hs
    · left
      unfold apart at *
      rcases hp with hp | hp | hp | hp | hp
      · exact Or.inl (reverse_edge hp)
      · obtain ⟨i,hi|hi⟩ := hp
        · exact Or.inr (Or.inl ⟨i, Or.inl (reverse_edge hi)⟩)
        · exact Or.inr (Or.inl ⟨i, Or.inr (reverse_edge hi)⟩)
      · obtain ⟨i,hi|hi⟩ := hp
        · exact Or.inr (Or.inr (Or.inl ⟨i, Or.inl (reverse_edge hi)⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨i, Or.inr (reverse_edge hi)⟩))
      · obtain ⟨i,k,a,j,c,l,ac,jl,edge⟩ := hp
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,k,a,j,c,l,ac,jl,reverse_edge edge⟩)))
      · obtain ⟨i,b,hi|hi⟩ := hp
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,b,Or.inl (reverse_edge hi)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,b,Or.inr (reverse_edge hi)⟩)))
    · right
      cases b <;> exact reverse_edge hs
  loopless := by constructor; intro u h; exact h.1 rfl

def role {t d : Nat} : Site t d → Nat
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr (.inl _)))) => 4
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => 5
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => 6

theorem plate_role {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (i : Fin d) (b : Bool) (x y : C) : role (plate s e i b x y) = 6 ↔ x ≠ 0 := by
  by_cases h : x=0
  · cases b <;> by_cases he : s (e i).val = 1 <;> by_cases y0 : y=0 <;> by_cases y1 : y=1 <;>
      simp [plate, h, he, y0, y1, role, aSite, oSite, aTag, mTag, oTag]
  · simp [plate, h, role, gTag]

theorem grid_ne {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (i : Fin d) (b : Bool) {x y z w : C} (xz : x ≠ z) :
    plate s e i b x y ≠ plate s e i b z w := by
  intro he
  have hr : x ≠ 0 ↔ z ≠ 0 :=
    ((plate_role s e i b x y).symm.trans (congrArg (fun v : Site t d => role v = 6) he ▸ Iff.rfl)).trans
      (plate_role s e i b z w)
  have xn : x ≠ 0 := by
    intro a
    have b : z=0 := by by_contra c; exact (hr.mpr c) a
    exact xz (a.trans b.symm)
  have zn := hr.mp xn
  simp [plate, xn, zn, gTag] at he
  have hv : 3*(x.val-1)+y.val = 3*(z.val-1)+w.val := he
  have xx := x.isLt
  have yy := y.isLt
  have zz := z.isLt
  have ww := w.isLt
  have xpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => xn (Fin.ext h))
  have zpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => zn (Fin.ext h))
  exact xz (Fin.ext (by omega))

theorem edge_place {A : Type} {a b u v : A} (h : edge a b u v) (f : A → Nat) :
    (f u = f a ∧ f v = f b) ∨ (f u = f b ∧ f v = f a) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem apart_role {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    {u v : Site t d} (h : apart s e u v) :
    role u = 6 ∨ role v = 6 ∨ role u = 4 ∨ role v = 4 ∨
      (role u = 5 ∧ (role v = 1 ∨ role v = 2)) ∨
      (role v = 5 ∧ (role u = 1 ∨ role u = 2)) := by
  rcases h with a | a | a | a | a
  · have w := edge_place a role
    change (role u=4 ∧ role v=4) ∨ (role u=4 ∧ role v=4) at w
    tauto
  · obtain ⟨i,a|a⟩ := a <;> have w := edge_place a role
    · change (role u=4 ∧ role v=1) ∨ (role u=1 ∧ role v=4) at w
      tauto
    · change (role u=4 ∧ role v=2) ∨ (role u=2 ∧ role v=4) at w
      tauto
  · obtain ⟨i,a|a⟩ := a <;> have w := edge_place a role
    · change (role u=5 ∧ role v=1) ∨ (role u=1 ∧ role v=5) at w
      tauto
    · change (role u=5 ∧ role v=2) ∨ (role u=2 ∧ role v=5) at w
      tauto
  · obtain ⟨i,b,j,x,k,y,jk,_,a⟩ := a
    have not0 : j ≠ 0 ∨ k ≠ 0 := by
      by_cases h : j=0
      · exact Or.inr (fun q => jk (h.trans q.symm))
      · exact Or.inl h
    have q := edge_place a role
    rcases not0 with h|h
    · have r := (plate_role s e i b j x).mpr h
      rw [r] at q
      tauto
    · have r := (plate_role s e i b k y).mpr h
      rw [r] at q
      tauto
  · obtain ⟨i,b,a|a⟩ := a <;> have w := edge_place a role <;>
      change (role u=6 ∧ role v=6) ∨ (role u=6 ∧ role v=6) at w <;> tauto

theorem switches {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (b : Bool) {u v : Site t d} (h : switchEdge b u v) :
    u ≠ v ∧ ¬ apart s e u v ∧ ¬ switchEdge (!b) u v := by
  cases b
  · change edge (endSite false) (endSite true) u v at h
    have ne : (endSite false : Site t d) ≠ endSite true := by simp [endSite,endTag]
    refine ⟨different_of_edge h ne, ?_, ?_⟩
    · intro a
      have r := edge_place h role
      change (role u=5 ∧ role v=5) ∨ (role u=5 ∧ role v=5) at r
      have q := apart_role s e a
      rcases r with r|r <;> simp [r.1,r.2] at q
    · intro a
      have r := edge_place h role
      change (role u=5 ∧ role v=5) ∨ (role u=5 ∧ role v=5) at r
      have q := edge_place (show edge oSite (aSite (Fin.last d)) u v from a) role
      change (role u=1 ∧ role v=2) ∨ (role u=2 ∧ role v=1) at q
      rcases r with r|r <;> simp [r.1,r.2] at q
  · change edge oSite (aSite (Fin.last d)) u v at h
    have ne : (oSite : Site t d) ≠ aSite (Fin.last d) := by simp [oSite,aSite,oTag,aTag]
    refine ⟨different_of_edge h ne, ?_, ?_⟩
    · intro a
      have r := edge_place h role
      change (role u=1 ∧ role v=2) ∨ (role u=2 ∧ role v=1) at r
      have q := apart_role s e a
      rcases r with r|r <;> simp [r.1,r.2] at q
    · intro a
      have r := edge_place h role
      change (role u=1 ∧ role v=2) ∨ (role u=2 ∧ role v=1) at r
      have q := edge_place (show edge (endSite false) (endSite true) u v from a) role
      change (role u=5 ∧ role v=5) ∨ (role u=5 ∧ role v=5) at q
      rcases r with r|r <;> simp [r.1,r.2] at q

theorem graph_swap {t d : Nat} (s : Fin t → C) (e : Fin d → (charged s : Type))
    (b : Bool) (u v : Site t d) :
    ((graph s e b).Adj u v ∧ ¬ (graph s e (!b)).Adj u v) ↔ switchEdge b u v := by
  constructor
  · rintro ⟨⟨ne, hp|hs⟩,no⟩
    · exact (no ⟨ne,Or.inl hp⟩).elim
    · exact hs
  · intro h
    obtain ⟨ne,nc,nw⟩ := switches s e b h
    exact ⟨⟨ne,Or.inr h⟩, fun h => h.2.elim nc nw⟩

def colors {t d : Nat} (x : Fin t → C) (y : Priv d) : Site t d → C :=
  Sum.elim x (assignTag y)

theorem plate_color {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type))
    (y : Priv d) (i : Fin d) (b : Bool) (a j : C) :
    colors x y (plate s e i b a j) =
      (if b then gridColor (y.2.2.1 i) (portB s x e y.1 i) (y.2.1 i.succ)
        (y.2.2.2.2.2 i true) a j
      else gridColor (y.2.1 i.castSucc) (portA s x e y.1 i) (y.2.2.1 i)
        (y.2.2.2.2.2 i false) a j) := by
  by_cases h : a=0
  · cases b <;> by_cases he : s (e i).val = 1 <;> by_cases j0 : j=0 <;> by_cases j1 : j=1 <;>
      simp [plate, gridColor, h, he, j0, j1, portA, portB] <;> rfl
  · cases b <;> simp [plate, gridColor, h] <;> rfl

def Proper {A : Type} (G : SimpleGraph A) (f : A → C) : Prop :=
  ∀ v w, G.Adj v w → f v ≠ f w

theorem color_edge {A : Type} {a b u v : A} {f : A → C}
    (h : edge a b u v) (c : f a ≠ f b) : f u ≠ f v := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact c
  · exact c.symm

theorem legal_graph {t d : Nat} (s x : Fin t → C) (e : Fin d → (charged s : Type)) (b : Bool) (y : Priv d) :
    Proper (graph s e b) (colors x y) ↔ legal b s x e y := by
  constructor
  · intro h
    have use {u v : Site t d} (ne : u ≠ v) (a : apart s e u v) : colors x y u ≠ colors x y v :=
      h u v ⟨ne,Or.inl a⟩
    have init0 (i : Bool) : colors x y (iniSite i) ≠ y.1 := by
      apply use (u := iniSite i) (v := oSite) (fun e => by have h := congrArg role e; change 4=1 at h; omega)
      exact Or.inr (Or.inl ⟨i,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩)
    have init1 (i : Bool) : colors x y (iniSite i) ≠ y.2.1 0 := by
      apply use (u := iniSite i) (v := aSite 0) (fun e => by have h := congrArg role e; change 4=2 at h; omega)
      exact Or.inr (Or.inl ⟨i,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩)
    have end0 (i : Bool) : colors x y (endSite i) ≠ y.1 := by
      apply use (u := endSite i) (v := oSite) (fun e => by have h := congrArg role e; change 5=1 at h; omega)
      exact Or.inr (Or.inr (Or.inl ⟨i,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩))
    have end1 (i : Bool) : colors x y (endSite i) ≠ y.2.1 (Fin.last d) := by
      apply use (u := endSite i) (v := aSite (Fin.last d))
        (fun e => by have h := congrArg role e; change 5=2 at h; omega)
      exact Or.inr (Or.inr (Or.inl ⟨i,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩))
    have ini : colors x y (iniSite false) ≠ colors x y (iniSite true) :=
      use (by simp [iniSite,initTag]) (Or.inl (Or.inl ⟨rfl,rfl⟩))
    have last : if b then y.1 ≠ y.2.1 (Fin.last d) else y.2.2.2.2.1.1 ≠ y.2.2.2.2.1.2 := by
      cases b
      · have a : switchEdge false (endSite false : Site t d) (endSite true) := Or.inl ⟨rfl,rfl⟩
        exact h _ _ ⟨(switches s e false a).1,Or.inr a⟩
      · have a : switchEdge true (oSite : Site t d) (aSite (Fin.last d)) := Or.inl ⟨rfl,rfl⟩
        exact h _ _ ⟨(switches s e true a).1,Or.inr a⟩
    refine ⟨⟨init0 false,init1 false,init0 true,init1 true,ini⟩,
      ⟨end0 false,end1 false,end0 true,end1 true,last⟩,fun i => ?_⟩
    have interior (b : Bool) (a : Fin 7) (ae : a ≠ 6) (a03 : a = 0 ∨ a=3) :
        y.2.2.2.2.2 i b 6 ≠ y.2.2.2.2.2 i b a := by
      have ne : (plateExtra i b 6 : Site t d) ≠ plateExtra i b a := by
        intro he
        simp [plateExtra,gTag] at he
        exact ae he.symm
      apply use ne
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i,b,?_⟩)))
      rcases a03 with rfl|rfl
      · exact Or.inl (Or.inl ⟨rfl,rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    have adjacent (b : Bool) (a j k l : C) (ne : a ≠ k) (jl : j ≠ l) :
        colors x y (plate s e i b a j) ≠ colors x y (plate s e i b k l) :=
      use (grid_ne s e i b ne)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,b,a,j,k,l,ne,jl,Or.inl ⟨rfl,rfl⟩⟩))))
    refine ⟨⟨?_,interior false 0 (by decide) (Or.inl rfl),interior false 3 (by decide) (Or.inr rfl)⟩,
      ⟨?_,interior true 0 (by decide) (Or.inl rfl),interior true 3 (by decide) (Or.inr rfl)⟩⟩
    · intro a j k l ac jl
      simpa only [plate_color, Bool.false_eq_true, ite_false] using adjacent false a j k l ac jl
    · intro a j k l ac jl
      simpa only [plate_color, ite_true] using adjacent true a j k l ac jl
  · rintro ⟨ini,last,blocks⟩ u v ⟨_,adj⟩
    rcases adj with a|a
    · rcases a with a|a|a|a|a
      · exact color_edge a ini.2.2.2.2
      · obtain ⟨i,h|h⟩ := a <;> cases i
        · exact color_edge h ini.1
        · exact color_edge h ini.2.2.1
        · exact color_edge h ini.2.1
        · exact color_edge h ini.2.2.2.1
      · obtain ⟨i,h|h⟩ := a <;> cases i
        · exact color_edge h last.1
        · exact color_edge h last.2.2.1
        · exact color_edge h last.2.1
        · exact color_edge h last.2.2.2.1
      · obtain ⟨i,b,a,j,k,l,h1,h2,h⟩ := a
        apply color_edge h
        cases b
        · simpa only [plate_color, Bool.false_eq_true, ite_false] using (blocks i).1.1 a j k l h1 h2
        · simpa only [plate_color, ite_true] using (blocks i).2.1 a j k l h1 h2
      · obtain ⟨i,b,h|h⟩ := a <;> cases b
        · exact color_edge h (blocks i).1.2.1
        · exact color_edge h (blocks i).2.2.1
        · exact color_edge h (blocks i).1.2.2
        · exact color_edge h (blocks i).2.2.2
    · cases b <;> exact color_edge a last.2.2.2.2

theorem card_tags (d : Nat) : Fintype.card (Tag d) = 16*d+6 := by
  simp only [Tag, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
  omega

def code {d : Nat} (i : Fin 4) : Tag d :=
  if i=0 then endTag false else if i=1 then endTag true else if i=2 then oTag else aTag (Fin.last d)

theorem code_inj (d : Nat) : Function.Injective (code (d:=d)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [code,endTag,oTag,aTag]

theorem signs {t : Nat} (s : Fin t → C) :
    (∑ i, (s i).val) =
      (Finset.univ.filter (fun v => s v = 1)).card + 2*(Finset.univ.filter (fun v => s v = 2)).card := by
  have law : ∀ c : C, c.val = (if c=1 then 1 else 0)+2*(if c=2 then 1 else 0) := by decide +kernel
  simp only [law, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  rfl

theorem realized {t : Nat} (s : Fin t → C) (hs : (∑ i, (s i).val) % 3 = 0)
    (d : Nat) (hd : (charged s).card = d) :
    ∃ G H : SimpleGraph (Fin t ⊕ Fin (16*d+6)),
      (∃ p : Fin 4 ↪ Fin (16*d+6), ∀ v w,
        ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge (Sum.inr (p 0)) (Sum.inr (p 1)) v w) ∧
        ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge (Sum.inr (p 2)) (Sum.inr (p 3)) v w)) ∧
      ∀ x : Fin t → C,
        count (fun y : Fin (16*d+6) → C => Proper G (Sum.elim x y)) =
          (if zeroWord s x then 12*4^d else 0) ∧
        count (fun y : Fin (16*d+6) → C => Proper H (Sum.elim x y)) =
          (if zeroWord s x then 0 else 6*4^d) := by
  classical
  let e : Fin d ≃ (charged s : Type) := Fintype.equivOfCardEq (by simp [hd])
  let tag : Tag d ≃ Fin (16*d+6) := Fintype.equivOfCardEq ((card_tags d).trans (Fintype.card_fin _).symm)
  let trans : Site t d ≃ Fin t ⊕ Fin (16*d+6) := Equiv.sumCongr (Equiv.refl _) tag
  let G (b : Bool) := SimpleGraph.comap trans.symm (graph s e b)
  let p : Fin 4 ↪ Fin (16*d+6) := ⟨fun i => tag (code i), tag.injective.comp (code_inj d)⟩
  have transport (a b : Site t d) (v w : Fin t ⊕ Fin (16*d+6)) :
      edge a b (trans.symm v) (trans.symm w) ↔ edge (trans a) (trans b) v w := by
    simp only [edge, Equiv.symm_apply_eq]
  have sw (b : Bool) (v w : Fin t ⊕ Fin (16*d+6)) :
      (G b).Adj v w ∧ ¬ (G (!b)).Adj v w ↔ switchEdge b (trans.symm v) (trans.symm w) :=
    graph_swap s e b _ _
  refine ⟨G false, G true, ⟨p,fun v w => ?_⟩, fun x => ?_⟩
  · constructor
    · exact (sw false v w).trans (transport (endSite false) (endSite true) v w)
    · exact (sw true v w).trans (transport oSite (aSite (Fin.last d)) v w)
  · have hh (b : Bool) : ∀ y : Priv d,
        legal b s x e y ↔ Proper (G b) (Sum.elim x ((Equiv.arrowCongr tag (Equiv.refl C)) (tagColor y))) := by
      intro y
      rw [← legal_graph]
      have eval (i : Site t d) :
          Sum.elim x ((Equiv.arrowCongr tag (Equiv.refl C)) (tagColor y)) (trans i) = colors x y i := by
        cases i <;> simp [trans, colors, Equiv.arrowCongr]; rfl
      constructor
      · intro h v w adj
        obtain ⟨u,rfl⟩ := trans.surjective v
        obtain ⟨v,rfl⟩ := trans.surjective w
        rw [eval,eval]
        apply h _ _
        simpa [G] using adj
      · intro h u v adj
        rw [← eval, ← eval]
        apply h _ _
        simpa [G] using adj
    let bb : Priv d ≃ (Fin (16*d+6) → C) := tagColor.trans (Equiv.arrowCongr tag (Equiv.refl C))
    have eq (b : Bool) : count (fun y : Fin (16*d+6) → C => Proper (G b) (Sum.elim x y)) =
        count (legal b s x e) := (count_congr bb (hh b)).symm
    exact ⟨(eq false).trans (count_legal s x e hs false), (eq true).trans (count_legal s x e hs true)⟩

end PEqualNP.Outside.L_pcx_679.Gadget

namespace PEqualNP.Outside.L_pcx_679_aux
abbrev K := ZMod 3
abbrev W (l r : ℕ) := (Fin l ⊕ Fin r) → K

def Left {l r : ℕ} (U : Submodule K (W l r)) : Submodule K U := by
  refine { carrier := {x | ∀ j, x.val (.inr j) = 0}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  · intro a b ha hb j; change a.val (.inr j) + b.val (.inr j) = 0; rw [ha j, hb j, add_zero]
  · simp
  · intro c a ha j; change c * a.val (.inr j) = 0; rw [ha j, mul_zero]

def Right {l r : ℕ} (U : Submodule K (W l r)) : Submodule K U := by
  refine { carrier := {x | ∀ j, x.val (.inl j) = 0}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  · intro a b ha hb j; change a.val (.inl j) + b.val (.inl j) = 0; rw [ha j, hb j, add_zero]
  · simp
  · intro c a ha j; change c * a.val (.inl j) = 0; rw [ha j, mul_zero]

abbrev S {l r : ℕ} (U : Submodule K (W l r)) := Left U ⊔ Right U
abbrev Q {l r : ℕ} (U : Submodule K (W l r)) := U ⧸ S U

theorem disjointLR {l r : ℕ} (U : Submodule K (W l r)) : Disjoint (Left U) (Right U) := by
  rw [Submodule.disjoint_def]
  intro v hL hR
  apply Subtype.ext
  funext j
  cases j with
  | inl j => exact hR j
  | inr j => exact hL j

theorem split_card {l r : ℕ} (U : Submodule K (W l r)) :
    Nat.card U = Nat.card (Q U) * (Nat.card (Left U) * Nat.card (Right U)) := by
  rw [Submodule.card_eq_card_quotient_mul_card (S U), mul_comm (Nat.card (S U))]
  congr 1
  rw [← Nat.card_prod]
  classical
  apply Nat.card_congr
  let f : Left U × Right U →ₗ[K] U := (Left U).subtype.coprod (Right U).subtype
  have h : LinearMap.range f = S U := by
    rw [LinearMap.range_coprod]; simp
  have hf : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ eqv
    change x.val + y.val = u.val + v.val at eqv
    have el : x = u := by
      apply Subtype.ext
      apply Subtype.ext
      funext i
      cases i with
      | inl k =>
        have e := congrArg (fun p : U => p.val (.inl k)) eqv
        change x.val.val (.inl k) + y.val.val (.inl k) = u.val.val (.inl k) + v.val.val (.inl k) at e
        simpa only [y.property k, v.property k, add_zero] using e
      | inr k => exact (x.property k).trans (u.property k).symm
    subst u
    exact Prod.ext rfl (Subtype.ext (add_left_cancel eqv))
  exact ((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ h)).symm.toEquiv

theorem quotient_size {l r : ℕ} (U : Submodule K (W l r)) :
    Nat.card (Q U) = 3 ^ Module.finrank K (Q U) := by
  simpa using Module.natCard_eq_pow_finrank (K := K) (V := Q U)

def splice {l r : ℕ} (x y : W l r) : W l r :=
  Sum.elim (fun j => x (.inl j)) (fun j => y (.inr j))

theorem class_eq_of_splice {l r : ℕ} {U : Submodule K (W l r)} (x y : U)
    (hs : splice x.val y.val ∈ U) : (S U).mkQ x = (S U).mkQ y := by
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let s : U := ⟨_, hs⟩
  apply Submodule.mem_sup.mpr
  refine ⟨s-y, ?_, x-s, ?_, ?_⟩
  · intro j
    change y.val (.inr j) - y.val (.inr j) = 0
    exact sub_self _
  · intro j
    change x.val (.inl j) - x.val (.inl j) = 0
    exact sub_self _
  · abel

def realize {n h k : ℕ} (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin k))
    (x : Fin n → K) (z : Fin h → K) : Prop := ∃ y : Fin k → K,
    ∀ v w, G.Adj v w → Sum.elim (Sum.elim x z) y v ≠ Sum.elim (Sum.elim x z) y w

theorem rectangle_bound {l r h a b : ℕ} (U : Submodule K (W l r))
    (G : SimpleGraph ((Fin l ⊕ Fin h) ⊕ Fin a))
    (H : SimpleGraph ((Fin r ⊕ Fin h) ⊕ Fin b))
    (eqv : ∀ x : W l r, x ∈ U ↔ ∃ z : Fin h → K,
      realize G (fun i => x (.inl i)) z ∧ realize H (fun i => x (.inr i)) z) :
    Module.finrank K (Q U) ≤ h := by
  classical
  let rep : Q U → U := Function.surjInv (S U).mkQ_surjective
  have hr (q : Q U) : (S U).mkQ (rep q) = q := Function.rightInverse_surjInv _ _
  choose z hz using fun q : Q U => (eqv (rep q).val).mp (rep q).property
  have hi : Function.Injective z := by
    intro q t same
    have leftproof := (hz q).1
    have rightproof := (hz t).2
    have hs : splice (rep q).val (rep t).val ∈ U := (eqv _).mpr ⟨z t, same ▸ leftproof, rightproof⟩
    rw [← hr q, ← hr t]
    exact class_eq_of_splice _ _ hs
  have hb := Nat.card_le_card_of_injective z hi
  rw [quotient_size, Nat.card_fun] at hb
  have hp : 3 ^ Module.finrank K (Q U) ≤ 3 ^ h := by simpa using hb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hp

end PEqualNP.Outside.L_pcx_679_aux
namespace PEqualNP.Outside.L_pcx_679_aux

theorem realize_translate {n h k : ℕ} {G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin k)}
    {x : Fin n → K} {z : Fin h → K} (hx : realize G x z) (t : K) :
    realize G (fun i => x i+t) (fun i => z i+t) := by
  obtain ⟨y,hy⟩ := hx
  refine ⟨fun i => y i+t, ?_⟩
  have he : Sum.elim (Sum.elim (fun i => x i+t) (fun i => z i+t)) (fun i => y i+t) =
      fun v => Sum.elim (Sum.elim x z) y v+t := by
    funext v
    rcases v with (i|i)|i <;> rfl
  rw [he]
  exact fun v w e heq => hy v w e (add_right_cancel heq)

def cw {l r : ℕ} (U : Submodule K (W l r)) (one : (fun _ => (1 : K)) ∈ U)
    (c : K) : U := ⟨fun _ => c, by simpa [Pi.smul_def] using U.smul_mem c one⟩

theorem const_in_kernel {l r : ℕ} {U : Submodule K (W l r)}
    (one : (fun _ => (1 : K)) ∈ U)
    (hf : (Sum.elim (fun _ => (1 : K)) (fun _ => 0) : W l r) ∈ U) (c : K) :
    (S U).mkQ (cw U one c) = 0 := by
  let f : U := ⟨_, hf⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine Submodule.mem_sup.mpr ⟨c • f, ?_, cw U one c - c • f, ?_, ?_⟩
  · intro j
    change c * 0 = 0
    simp
  · intro j
    change c - c * 1 = 0
    simp
  · abel

theorem shifted_rectangle_bound {l r h a b : ℕ} (U : Submodule K (W l r))
    (one : (fun _ => (1 : K)) ∈ U)
    (hf : (Sum.elim (fun _ => (1 : K)) (fun _ => 0) : W l r) ∈ U)
    (G : SimpleGraph ((Fin l ⊕ Fin (h+1)) ⊕ Fin a))
    (H : SimpleGraph ((Fin r ⊕ Fin (h+1)) ⊕ Fin b))
    (eqv : ∀ x : W l r, x ∈ U ↔ ∃ z : Fin (h+1) → K,
      realize G (fun i => x (.inl i)) z ∧ realize H (fun i => x (.inr i)) z) :
    Module.finrank K (Q U) ≤ h := by
  classical
  let rep : Q U → U := Function.surjInv (S U).mkQ_surjective
  have hr (q : Q U) : (S U).mkQ (rep q) = q := Function.rightInverse_surjInv _ _
  choose z hz using fun q : Q U => (eqv (rep q).val).mp (rep q).property
  let code (q : Q U) (j : Fin h) := z q j.succ - z q 0
  have hi : Function.Injective code := by
    intro q t same
    let k := z t 0 - z q 0
    have hshift : (fun j => z q j+k) = z t := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change z q 0 + (z t 0 - z q 0) = z t 0
        abel
      · have := congrFun same j
        change z q j.succ - z q 0 = z t j.succ - z t 0 at this
        change z q j.succ + (z t 0 - z q 0) = z t j.succ
        calc
          _ = (z q j.succ - z q 0) + z t 0 := by abel
          _ = (z t j.succ - z t 0) + z t 0 := by rw [this]
          _ = _ := sub_add_cancel _ _
    let x := rep q + cw U one k
    have hm : splice x.val (rep t).val ∈ U := by
      apply (eqv _).mpr
      refine ⟨z t, ?_, (hz t).2⟩
      exact hshift ▸ realize_translate (hz q).1 k
    have he := class_eq_of_splice _ _ hm
    change (S U).mkQ (rep q + cw U one k) = (S U).mkQ (rep t) at he
    simpa only [map_add, const_in_kernel one hf, add_zero, hr] using he
  have hb := Nat.card_le_card_of_injective code hi
  rw [quotient_size, Nat.card_fun] at hb
  have hp : 3 ^ Module.finrank K (Q U) ≤ 3 ^ h := by simpa using hb
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hp

end PEqualNP.Outside.L_pcx_679_aux
namespace PEqualNP.Outside.L_pcx_679_aux

theorem d_eq {l r : ℕ} (U : Submodule K (W l r)) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let words := Finset.univ.filter (fun x : W l r => x ∈ U)
    let left := words.filter (fun x => ∀ i, x (.inr i) = 0)
    let right := words.filter (fun x => ∀ i, x (.inl i) = 0)
    Nat.log 3 (words.card / (left.card * right.card)) = Module.finrank K (Q U) := by
  intro words left right
  classical
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have hwmem (x : W l r) : x ∈ words ↔ x ∈ U := by simp [words]
  have hlmem (x : W l r) : x ∈ left ↔ x ∈ U ∧ ∀ i, x (.inr i) = 0 := by simp [left, hwmem]
  have hrmem (x : W l r) : x ∈ right ↔ x ∈ U ∧ ∀ i, x (.inl i) = 0 := by simp [right, hwmem]
  have hw : words.card = Nat.card U := by
    rw [← Fintype.card_coe words, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact { toFun := fun x => ⟨x.val, (hwmem _).mp x.property⟩,
            invFun := fun x => ⟨x.val, (hwmem _).mpr x.property⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hL : left.card = Nat.card (Left U) := by
    rw [← Fintype.card_coe left, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine { toFun := fun x => ⟨⟨x.val, ?_⟩, ?_⟩, invFun := fun x => ⟨x.val.val, ?_⟩,
             left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    · exact ((hlmem _).mp x.property).1
    · exact ((hlmem _).mp x.property).2
    · exact (hlmem _).mpr ⟨x.val.property, x.property⟩
  have hR : right.card = Nat.card (Right U) := by
    rw [← Fintype.card_coe right, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    refine { toFun := fun x => ⟨⟨x.val, ?_⟩, ?_⟩, invFun := fun x => ⟨x.val.val, ?_⟩,
             left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    · exact ((hrmem _).mp x.property).1
    · exact ((hrmem _).mp x.property).2
    · exact (hrmem _).mpr ⟨x.val.property, x.property⟩
  rw [hw, hL, hR, split_card]
  have hp : 0 < Nat.card (Left U) * Nat.card (Right U) := Nat.mul_pos Nat.card_pos Nat.card_pos
  rw [Nat.mul_div_cancel _ hp, quotient_size, Nat.log_pow (Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2))]

end PEqualNP.Outside.L_pcx_679_aux
namespace PEqualNP.Outside.L_pcx_679_aux

theorem necessary {l r : ℕ} (U : Submodule K (W l r)) (one : (fun _ => (1 : K)) ∈ U) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let words := Finset.univ.filter (fun x : W l r => x ∈ U)
    let left := words.filter (fun x => ∀ i, x (.inr i) = 0)
    let right := words.filter (fun x => ∀ i, x (.inl i) = 0)
    let d := Nat.log 3 (words.card / (left.card * right.card))
    let flag : W l r := Sum.elim (fun _ => 1) (fun _ => 0)
    let extra : ℕ := if 0 < d ∧ flag ∈ U then 1 else 0
    ∀ h : ℕ, (∃ (a b : ℕ) (G : SimpleGraph ((Fin l ⊕ Fin h) ⊕ Fin a))
        (H : SimpleGraph ((Fin r ⊕ Fin h) ⊕ Fin b)),
        ∀ x : W l r, x ∈ U ↔ ∃ z : Fin h → K,
        realize G (fun i => x (.inl i)) z ∧ realize H (fun i => x (.inr i)) z) →
        d + extra ≤ h := by
  intro words left right d flag extra h
  classical
  rintro ⟨a,b,G,H,e⟩
  have hd : d = Module.finrank K (Q U) := d_eq U
  have hb := rectangle_bound U G H e
  change d + (@ite ℕ (0 < d ∧ flag ∈ U) (Classical.propDecidable _) 1 0) ≤ h
  split_ifs with cond
  · cases h with
    | zero => omega
    | succ h =>
      have hs := shifted_rectangle_bound U one cond.2 G H e
      omega
  · omega
end PEqualNP.Outside.L_pcx_679_aux
namespace PEqualNP.Outside.L_pcx_679_aux

theorem mem_splice_of_class {l r : ℕ} {U : Submodule K (W l r)} (x y : U)
    (he : (S U).mkQ x = (S U).mkQ y) : splice x.val y.val ∈ U := by
  have dk : (x-y) ∈ S U := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (S U).mkQ (x-y) = 0
    rw [map_sub, he, sub_self]
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp dk
  have h : splice x.val y.val = (a+y).val := by
    funext j
    cases j with
    | inl j =>
      have e := congrArg (fun p : U => p.val (.inl j)) hab
      change a.val (.inl j) + b.val (.inl j) = x.val (.inl j) - y.val (.inl j) at e
      rw [hb j, add_zero] at e
      change x.val (.inl j) = a.val (.inl j) + y.val (.inl j)
      rw [e, sub_add_cancel]
    | inr j =>
      change y.val (.inr j) = a.val (.inr j) + y.val (.inr j)
      rw [ha j, zero_add]
  exact h ▸ (a+y).property

theorem zeroShift_iff {l r : ℕ} (U : Submodule K (W l r)) (one : (fun _ => (1 : K)) ∈ U) :
    (S U).mkQ ⟨_,one⟩ = 0 ↔ (Sum.elim (fun _ => (1 : K)) (fun _ => 0) : W l r) ∈ U := by
  constructor
  · intro eqv
    have h : (S U).mkQ (⟨_,one⟩ : U) = (S U).mkQ 0 := by simpa using eqv
    apply mem_splice_of_class ⟨_,one⟩ 0 h
  · intro flag
    exact class_eq_of_splice (⟨_,one⟩ : U) 0 flag |>.trans (map_zero _)

end PEqualNP.Outside.L_pcx_679_aux
namespace PEqualNP.Outside.L_pcx_679_aux

def Proper {V : Type} (G : SimpleGraph V) (c : V → K) := ∀ a b, G.Adj a b → c a ≠ c b
def Extends {V A : Type} (G : SimpleGraph (V ⊕ A)) (x : V → K) :=
  ∃ y : A → K, Proper G (Sum.elim x y)
def HasGraph (V : Type) (R : (V → K) → Prop) :=
  ∃ n : ℕ, ∃ G : SimpleGraph (V ⊕ Fin n), ∀ x, Extends G x ↔ R x

theorem hide_finite {V A : Type} [Finite A] (G : SimpleGraph (V ⊕ A)) :
    HasGraph V (Extends G) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let E := Equiv.sumCongr (Equiv.refl V) e
  refine ⟨Fintype.card A, G.comap E.symm, ?_⟩
  intro x
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y ∘ e, fun a b ab => ?_⟩
    have hp : (G.comap E.symm).Adj (E a) (E b) := by simpa [SimpleGraph.comap] using ab
    have h' := hy (E a) (E b) hp
    cases a <;> cases b <;> exact h'
  · rintro ⟨y,hy⟩
    refine ⟨y ∘ e.symm, fun a b ab => ?_⟩
    have h' := hy (E.symm a) (E.symm b) ab
    cases a <;> cases b <;> exact h'

def injectPin {V I : Type} {A : I → Type} (i : I) : V ⊕ A i → V ⊕ Sigma A :=
  Sum.map id (Sigma.mk i)

theorem injectPin_injective {V I : Type} {A : I → Type} (i : I) :
    Function.Injective (injectPin (V := V) (A := A) i) := by
  apply Sum.map_injective.mpr
  refine ⟨Function.injective_id, ?_⟩
  intro a b h
  exact eq_of_heq (Sigma.mk.inj h).2

def joint {V I : Type} {A : I → Type} (G : ∀ i, SimpleGraph (V ⊕ A i)) :
    SimpleGraph (V ⊕ Sigma A) where
  Adj a b := ∃ i u v, (G i).Adj u v ∧ injectPin i u = a ∧ injectPin i v = b
  symm := by
    constructor
    rintro a b ⟨i,u,v,uv,rfl,rfl⟩
    exact ⟨i,v,u,uv.symm,rfl,rfl⟩
  loopless := by
    constructor
    rintro x ⟨i,u,v,uv,hu,hv⟩
    exact uv.ne (injectPin_injective i (hu.trans hv.symm))

theorem intersect_graphs {V I : Type} [Fintype I] (R : I → (V → K) → Prop)
    (hr : ∀ i, HasGraph V (R i)) : HasGraph V (fun x => ∀ i, R i x) := by
  classical
  choose n G hn using hr
  obtain ⟨k,J,hJ⟩ := hide_finite (joint G)
  refine ⟨k,J,fun x => (hJ x).trans ?_⟩
  constructor
  · rintro ⟨y,hy⟩ i
    apply (hn i x).mp
    refine ⟨fun j => y ⟨i,j⟩, fun u v uv => ?_⟩
    have hh := hy (injectPin i u) (injectPin i v) ⟨i,u,v,uv,rfl,rfl⟩
    cases u <;> cases v <;> exact hh
  · intro h
    choose y hy using fun i => (hn i x).mpr (h i)
    refine ⟨fun p => y p.1 p.2, ?_⟩
    rintro u v ⟨i,u',v',e,rfl,rfl⟩
    have h' := hy i u' v' e
    cases u' <;> cases v' <;> exact h'

end PEqualNP.Outside.L_pcx_679_aux

namespace PEqualNP.Outside.L_pcx_679_aux
open BigOperators
open PEqualNP.Outside.L_pcx_679.Gadget in
theorem graph_dot {n : ℕ} (s : Fin n → K) (hs : ∑ i, s i = 0) :
    HasGraph (Fin n) (fun x => ∑ i, s i * x i = 0) := by
  classical
  have cast_sum : ((∑ i, (s i).val : ℕ) : K) = ∑ i, s i := by
    simp
  have hmod : (∑ i, (s i).val) % 3 = 0 := by
    rw [← ZMod.val_natCast, cast_sum, hs, ZMod.val_zero]
  let d := (charged s).card
  obtain ⟨G,H,_,hv⟩ := realized s hmod d rfl
  refine ⟨16*d+6, G, fun x => ?_⟩
  have cast_prod : ((∑ i, (s i).val * (x i).val : ℕ) : K) = ∑ i, s i * x i := by simp
  have hz : zeroWord s x ↔ ∑ i, s i * x i = 0 := by
    change (∑ i, (s i).val * (x i).val) % 3 = 0 ↔ _
    rw [← ZMod.val_natCast, cast_prod, ZMod.val_eq_zero]
  have hpos : Extends G x ↔ 0 < count (fun y : Fin (16*d+6) → Fin 3 =>
        PEqualNP.Outside.L_pcx_679.Gadget.Proper G (Sum.elim x y)) := by
    rw [count, Finset.card_pos]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y,(mem_solutions _ _).mpr hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,(mem_solutions (fun y => PEqualNP.Outside.L_pcx_679.Gadget.Proper G (Sum.elim x y)) y).mp hy⟩
  change Extends G x ↔ ∑ i, s i * x i = 0
  rw [hpos, (hv x).1, ← hz]
  by_cases he : zeroWord s x <;> simp [he]

end PEqualNP.Outside.L_pcx_679_aux
namespace PEqualNP.Outside.L_pcx_679_aux
open BigOperators

theorem eval_coeff {n : ℕ} (f : (Fin n → K) →ₗ[K] K) (x : Fin n → K) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have hx : x = ∑ i, x i • Pi.single i (1 : K) := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  calc
    f x = f (∑ i, x i • Pi.single i (1 : K)) := congrArg f hx
    _ = _ := by simp [mul_comm]

theorem fin_code_graph {n : ℕ} (U : Submodule K (Fin n → K))
    (one : (fun _ => (1 : K)) ∈ U) : HasGraph (Fin n) (fun x => x ∈ U) := by
  classical
  let I := U.dualAnnihilator
  letI : Finite (Module.Dual K (Fin n → K)) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI : Fintype I := Fintype.ofFinite I
  have h (f : I) : HasGraph (Fin n) (fun x => f.val x = 0) := by
    let s (i : Fin n) := f.val (Pi.single i 1)
    have hv : ∑ i, s i = 0 := by
      have := (Submodule.mem_dualAnnihilator (W := U) f.val).mp f.property _ one
      simpa [eval_coeff f.val (fun _ => (1 : K)),s] using this
    obtain ⟨k,G,hG⟩ := graph_dot s hv
    exact ⟨k,G,fun x => (hG x).trans (by change (∑ i, f.val (Pi.single i 1) * x i) = 0 ↔ f.val x = 0; rw [← eval_coeff])⟩
  obtain ⟨k,G,hG⟩ := intersect_graphs _ h
  refine ⟨k,G,fun x => (hG x).trans ?_⟩
  change (∀ f : I, f.val x = 0) ↔ x ∈ U
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x]
  exact ⟨fun hh f hf => hh ⟨f,hf⟩, fun hh f => hh _ f.property⟩

end PEqualNP.Outside.L_pcx_679_aux
namespace PEqualNP.Outside.L_pcx_679_aux

theorem subspace_graph {V : Type} [Fintype V] (U : Submodule K (V → K))
    (one : (fun _ => (1 : K)) ∈ U) : HasGraph V (fun x => x ∈ U) := by
  classical
  let e := Fintype.equivFin V
  let L : (Fin (Fintype.card V) → K) →ₗ[K] (V → K) :=
    {toFun := fun x => x ∘ e, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  obtain ⟨k,G,hG⟩ := fin_code_graph (U.comap L) one
  let E := Equiv.sumCongr e (Equiv.refl (Fin k))
  let H := G.comap E
  refine ⟨k,H,fun x => ?_⟩
  have he : Extends H x ↔ Extends G (x ∘ e.symm) := by
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨y,fun v w hw => ?_⟩
      have hh : H.Adj (E.symm v) (E.symm w) := by simpa [H,SimpleGraph.comap] using hw
      have eq := hy (E.symm v) (E.symm w) hh
      cases v <;> cases w <;> exact eq
    · rintro ⟨y,hy⟩
      refine ⟨y,fun v w hw => ?_⟩
      have eq := hy (E v) (E w) hw
      cases v <;> cases w <;> simpa [E,Function.comp_def] using eq
  rw [he, hG]
  change (fun j => x (e.symm (e j))) ∈ U ↔ x ∈ U
  simp

end PEqualNP.Outside.L_pcx_679_aux
namespace PEqualNP.Outside.L_pcx_679_aux

def sideSpace {n l r h : ℕ} (U : Submodule K (W l r)) (side : Fin n → Fin l ⊕ Fin r)
    (D : (Fin h → K) →ₗ[K] Q U) : Submodule K (W n h) := by
  refine { carrier := {w | ∃ u : U, (∀ i, w (.inl i) = u.val (side i)) ∧
                (S U).mkQ u = D (fun i => w (.inr i))}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  ·
    rintro a b ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
    refine ⟨u+v,fun i => ?_,?_⟩
    · exact congrArg₂ (·+·) (hu i) (hv i)
    · change (S U).mkQ (u+v) = D ((fun i => a (.inr i)) + (fun i => b (.inr i)))
      rw [map_add,map_add,eu,ev]
  · exact ⟨0, fun _ => rfl, by change (S U).mkQ 0 = D 0; rw [map_zero,map_zero]⟩
  ·
    rintro c a ⟨u,hu,eu⟩
    refine ⟨c • u,fun i => ?_,?_⟩
    · exact congrArg (c • ·) (hu i)
    · change (S U).mkQ (c • u) = D (c • (fun i => a (.inr i)))
      rw [map_smul,map_smul,eu]

theorem from_interface {l r h : ℕ} (U : Submodule K (W l r))
    (one : (fun _ => (1 : K)) ∈ U)
    (D : (Fin h → K) →ₗ[K] Q U) (onto : Function.Surjective D)
    (shift : D (fun _ => 1) = (S U).mkQ ⟨_,one⟩) :
    ∃ (a b : ℕ) (G : SimpleGraph ((Fin l ⊕ Fin h) ⊕ Fin a))
        (H : SimpleGraph ((Fin r ⊕ Fin h) ⊕ Fin b)),
        ∀ x : W l r, x ∈ U ↔ ∃ z : Fin h → K,
        realize G (fun i => x (.inl i)) z ∧ realize H (fun i => x (.inr i)) z := by
  obtain ⟨a,G,hG⟩ := subspace_graph (sideSpace U Sum.inl D) ⟨⟨_,one⟩,fun _=>rfl,shift.symm⟩
  obtain ⟨b,H,hH⟩ := subspace_graph (sideSpace U Sum.inr D) ⟨⟨_,one⟩,fun _=>rfl,shift.symm⟩
  refine ⟨a,b,G,H,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := onto ((S U).mkQ ⟨x,hx⟩)
    exact ⟨z,(hG _).mpr ⟨⟨x,hx⟩,fun _=>rfl,hz.symm⟩,
             (hH _).mpr ⟨⟨x,hx⟩,fun _=>rfl,hz.symm⟩⟩
  · rintro ⟨z,lz,rz⟩
    obtain ⟨u,lu,eu⟩ := (hG (Sum.elim (fun i => x (.inl i)) z)).mp lz
    obtain ⟨v,rv,ev⟩ := (hH (Sum.elim (fun i => x (.inr i)) z)).mp rz
    have hs := mem_splice_of_class u v (eu.trans ev.symm)
    have he : x = splice u.val v.val := by
      funext i
      cases i with
      | inl i => exact lu i
      | inr i => exact rv i
    exact he ▸ hs

end PEqualNP.Outside.L_pcx_679_aux
namespace PEqualNP.Outside.L_pcx_679_aux

def restrictW {d h : ℕ} (le : d ≤ h) : (Fin h → K) →ₗ[K] (Fin d → K) where
  toFun x i := x (Fin.castLE le i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_onto {d h : ℕ} (le : d ≤ h) : Function.Surjective (restrictW le) := by
  intro z
  refine ⟨fun j => if h : j.val < d then z ⟨j.val,h⟩ else 0, ?_⟩
  funext i
  simp [restrictW,i.isLt]

def eraseBase (d : ℕ) : (Fin (d+1) → K) →ₗ[K] (Fin d → K) where
  toFun z i := z i.succ - z 0
  map_add' a b := by ext i; change (a i.succ + b i.succ) - (a 0+b 0) = (a i.succ-a 0)+(b i.succ-b 0); abel
  map_smul' k x := by ext i; change k*x i.succ-k*x 0 = k*(x i.succ-x 0); ring

def sampleBase (d : ℕ) : (Fin (d+1) → K) →ₗ[K] K where
  toFun z := z 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem free_extra {l r h : ℕ} (U : Submodule K (W l r)) (s : Q U)
    (le : Module.finrank K (Q U) + 1 ≤ h) :
    ∃ D : (Fin h → K) →ₗ[K] Q U, Function.Surjective D ∧ D (fun _ => 1) = s := by
  classical
  let d := Module.finrank K (Q U)
  let e := (Module.finBasis K (Q U)).equivFun
  let T : (Fin (d+1) → K) →ₗ[K] Q U := e.symm.toLinearMap.comp (eraseBase d) + (sampleBase d).smulRight s
  refine ⟨T.comp (restrictW le), ?_, ?_⟩
  · change Function.Surjective (T ∘ restrictW le)
    apply Function.Surjective.comp (g := T) _ (restrict_onto le)
    intro q
    let z : Fin (d+1) → K := Fin.cases (motive := fun _ => K) (0 : K) (e q)
    refine ⟨z,?_⟩
    have b0 : sampleBase d z = 0 := rfl
    have b1 : eraseBase d z = e q := by ext i; simp [eraseBase,z]
    change e.symm (eraseBase d z) + (sampleBase d z) • s = q
    rw [b0,b1,e.symm_apply_apply,zero_smul,add_zero]
  · have he : eraseBase d (fun _ => 1) = 0 := by ext i; simp [eraseBase]
    change e.symm (eraseBase d (fun _ => 1)) + (1 : K) • s = s
    rw [he,map_zero,one_smul,zero_add]

def mix {d : ℕ} (v : Fin d → K) (j : Fin d) : (Fin d → K) →ₗ[K] (Fin d → K) where
  toFun z i := z i + (v i - 1) * z j
  map_add' a b := by ext i; change a i+b i+(v i-1)*(a j+b j) = a i+(v i-1)*a j + (b i+(v i-1)*b j); ring
  map_smul' k a := by ext i; change k*a i+(v i-1)*(k*a j) = k*(a i+(v i-1)*a j); ring

theorem mix_onto {d : ℕ} (v : Fin d → K) (j : Fin d) (hj : v j ≠ 0) :
    Function.Surjective (mix v j) := by
  intro y
  let t := y j / v j
  let z (i : Fin d) := y i - (v i - 1)*t
  have h : z j = t := by
    change y j - (v j - 1)*(y j/v j) = y j/v j
    field_simp
    ring
  refine ⟨z,?_⟩
  funext i
  change z i + (v i - 1)*z j = y i
  rw [h]; exact sub_add_cancel _ _

theorem no_extra {l r : ℕ} (U : Submodule K (W l r)) (s : Q U) (nz : s ≠ 0) :
    ∃ D : (Fin (Module.finrank K (Q U)) → K) →ₗ[K] Q U,
      Function.Surjective D ∧ D (fun _ => 1) = s := by
  classical
  let e := (Module.finBasis K (Q U)).equivFun
  let v := e s
  have hv : v ≠ 0 := by intro h; apply nz; apply e.injective; simpa [v] using h
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by by_contra! hz; exact hv (funext hz)
  refine ⟨e.symm.toLinearMap.comp (mix v j),e.symm.surjective.comp (mix_onto v j hj),?_⟩
  have m : mix v j (fun _ => 1) = v := by ext i; simp [mix]
  change e.symm (mix v j (fun _ => 1)) = s
  rw [m]; exact e.symm_apply_apply _

end PEqualNP.Outside.L_pcx_679_aux

open PEqualNP.Outside.L_pcx_679_aux in
theorem PEqualNP.Outside.L_pcx_679 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (l r : ℕ),
  let W := (Fin l ⊕ Fin r) → ZMod 3
  ∀ (U : Submodule (ZMod 3) W), (fun _ => (1 : ZMod 3)) ∈ U →
    let words := Finset.univ.filter (fun x : W => x ∈ U)
    let left := words.filter (fun x => ∀ i, x (.inr i) = 0)
    let right := words.filter (fun x => ∀ i, x (.inl i) = 0)
    let d := Nat.log 3 (words.card / (left.card * right.card))
    let flag : W := Sum.elim (fun _ => 1) (fun _ => 0)
    let extra : ℕ := if 0 < d ∧ flag ∈ U then 1 else 0
    let ext := fun (n h k : ℕ) (G : SimpleGraph ((Fin n ⊕ Fin h) ⊕ Fin k))
        (x : Fin n → ZMod 3) (z : Fin h → ZMod 3) =>
      ∃ y : Fin k → ZMod 3,
        let c := Sum.elim (Sum.elim x z) y
        ∀ v w, G.Adj v w → c v ≠ c w
    ∀ h : ℕ, (∃ (a b : ℕ) (G : SimpleGraph ((Fin l ⊕ Fin h) ⊕ Fin a))
        (H : SimpleGraph ((Fin r ⊕ Fin h) ⊕ Fin b)),
      ∀ x : W, x ∈ U ↔ ∃ z : Fin h → ZMod 3,
        ext l h a G (fun i => x (.inl i)) z ∧
        ext r h b H (fun i => x (.inr i)) z) ↔ d + extra ≤ h) := by
  intro l r w U one words left right d flag extra ext h
  constructor
  · exact necessary U one h
  · intro bound
    classical
    have hd : d = Module.finrank K (Q U) := d_eq U
    let s : Q U := (S U).mkQ ⟨_,one⟩
    have hh : d ≤ h := by omega
    have ex : ∃ D : (Fin h → K) →ₗ[K] Q U, Function.Surjective D ∧ D (fun _ => 1) = s := by
      by_cases room : Module.finrank K (Q U) + 1 ≤ h
      · exact free_extra U s room
      have eqh : h = Module.finrank K (Q U) := by omega
      by_cases nz : s ≠ 0
      · rw [eqh]
        exact no_extra U s nz
      have sz : s = 0 := not_not.mp nz
      have fl : flag ∈ U := (zeroShift_iff U one).mp sz
      have dz : d = 0 := by
        by_contra dpos
        have c : 0 < d ∧ flag ∈ U := ⟨by omega,fl⟩
        have ex1 : extra = 1 := if_pos c
        omega
      have ranked : Module.finrank K (Q U) = 0 := by omega
      have all0 (q : Q U) : q = 0 := by
        let e := (Module.finBasis K (Q U)).equivFun
        apply e.injective
        funext j
        exact Fin.elim0 (Fin.cast ranked j)
      exact ⟨0,fun q => ⟨0,(all0 q).symm⟩,sz.symm⟩
    obtain ⟨D,hD,shift⟩ := ex
    exact from_interface U one D hD shift
