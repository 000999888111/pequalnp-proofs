import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_673_aux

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

end PEqualNP.Outside.L_pcx_673_aux

open PEqualNP.Outside.L_pcx_673_aux in
theorem PEqualNP.Outside.L_pcx_673 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (t : ℕ) (s : Fin t → Fin 3),
  let V := Fin t
  let Word := V → Fin 3
  let a := (Finset.univ.filter (fun v => s v = 1)).card
  let b := (Finset.univ.filter (fun v => s v = 2)).card
  let zero := fun x : Word =>
    (Finset.univ.sum (fun v => (s v).val * (x v).val)) % 3 = 0
  let cnt := fun (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)) (x : Word) =>
    (Finset.univ.filter (fun y : Fin h → Fin 3 =>
      let c : V ⊕ Fin h → Fin 3 := Sum.elim x y
      ∀ v w, G.Adj v w → c v ≠ c w)).card
  let swap := fun (h : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
    ∃ p : Fin 4 ↪ Fin h,
      let edge := fun (i j : Fin 4) (v w : V ⊕ Fin h) =>
        (v = Sum.inr (p i) ∧ w = Sum.inr (p j)) ∨
        (v = Sum.inr (p j) ∧ w = Sum.inr (p i))
      ∀ v w, ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge 0 1 v w) ∧
        ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge 2 3 v w)
  (a + 2*b) % 3 = 0 →
    let d := a+b
    let h := 16*d+6
    ∃ G H : SimpleGraph (V ⊕ Fin h), swap h G H ∧ ∀ x,
      cnt h G x = (if zero x then 12*4^d else 0) ∧
      cnt h H x = (if zero x then 0 else 6*4^d) := by
  intro t s V Word a b zero cnt swap hs d h
  have ha : a = (Finset.univ.filter (fun v => s v = 1)).card := by
    apply congrArg Finset.card
    ext i
    exact (@Finset.mem_filter (Fin t) (fun v => s v=1) (fun _ => Classical.propDecidable _) _ i).trans
      (@Finset.mem_filter (Fin t) (fun v => s v=1) (fun _ => inferInstance) _ i).symm
  have hb : b = (Finset.univ.filter (fun v => s v = 2)).card := by
    apply congrArg Finset.card
    ext i
    exact (@Finset.mem_filter (Fin t) (fun v => s v=2) (fun _ => Classical.propDecidable _) _ i).trans
      (@Finset.mem_filter (Fin t) (fun v => s v=2) (fun _ => inferInstance) _ i).symm
  have eq : (charged s).card = d := by rw [charged_card, ← ha, ← hb]
  have sum : (∑ i, (s i).val) % 3 = 0 := by rwa [signs, ← ha, ← hb]
  obtain ⟨G,H,ex,vals⟩ := realized s sum d eq
  refine ⟨G,H,ex,fun x => ?_⟩
  have eqCnt (J : SimpleGraph (V ⊕ Fin h)) :
      cnt h J x = count (fun y : Fin h → C => Proper J (Sum.elim x y)) := by
    symm
    dsimp only [cnt]
    unfold count
    apply congrArg Finset.card
    ext y
    let p (z : Fin h → C) := Proper J (Sum.elim x z)
    refine (mem_solutions p y).trans ?_
    constructor
    · intro hy
      refine (@Finset.mem_filter _ p (fun _ => Classical.propDecidable _) _ y).mpr ⟨?_,hy⟩
      exact @Finset.mem_univ _ (@Pi.instFintype (Fin h) (fun _ => Fin 3)
        (fun a b => Classical.propDecidable (a=b)) (Fin.fintype h) (fun _ => Fin.fintype 3)) y
    · intro hy
      exact ((@Finset.mem_filter _ p (fun _ => Classical.propDecidable _) _ y).mp hy).2
  have prop : zeroWord s x ↔ zero x := Iff.rfl
  rcases Classical.em (zero x) with hx|hx
  · have hh := prop.mpr hx
    refine ⟨(eqCnt G).trans ?_,(eqCnt H).trans ?_⟩
    · rw [ite_eq_left hx]
      exact (vals x).1.trans (ite_eq_left hh)
    · rw [ite_eq_left hx]
      exact (vals x).2.trans (ite_eq_left hh)
  · have hh := fun h => hx (prop.mp h)
    refine ⟨(eqCnt G).trans ?_,(eqCnt H).trans ?_⟩
    · rw [ite_eq_right hx]
      exact (vals x).1.trans (ite_eq_right hh)
    · rw [ite_eq_right hx]
      exact (vals x).2.trans (ite_eq_right hh)
