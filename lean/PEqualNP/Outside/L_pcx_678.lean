import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_678

open BigOperators

abbrev C := Fin 3

noncomputable def solutions {A : Type} [Fintype A] (p : A → Prop) : Finset A := by
  classical
  exact Finset.univ.filter p

noncomputable def count {A : Type} [Fintype A] (p : A → Prop) : ℕ := (solutions p).card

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

theorem count_iff {A : Type} [Fintype A] {p q : A → Prop} (h : ∀ a, p a ↔ q a) :
    count p = count q :=
  count_congr (Equiv.refl A) h

theorem count_prod {A B : Type} [Fintype A] [Fintype B] (p : A → Prop) (q : B → Prop) :
    count (fun x : A × B => p x.1 ∧ q x.2) = count p * count q := by
  let S := solutions p
  let T := solutions q
  let U := solutions (fun x : A × B => p x.1 ∧ q x.2)
  let e : (U : Type) ≃ Prod (↥S) (↥T) :=
    { toFun := fun a => ⟨⟨a.val.1, (mem_solutions _ _).mpr ((mem_solutions _ _).mp a.property).1⟩,
                         ⟨a.val.2, (mem_solutions _ _).mpr ((mem_solutions _ _).mp a.property).2⟩⟩
      invFun := fun a => ⟨(a.1.val, a.2.val), (mem_solutions _ _).mpr
        ⟨(mem_solutions _ _).mp a.1.property, (mem_solutions _ _).mp a.2.property⟩⟩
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
        ⟨(x.1, x.2.val), (mem_solutions (fun x : A × B => p x.1 x.2) (x.1, x.2.val)).mpr
          ((mem_solutions (p x.1) x.2.val).mp x.2.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [count, Fintype.card_coe, Fintype.card_sigma] using Fintype.card_congr e

theorem count_pi {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] (p : I → A → Prop) :
    count (fun f : I → A => ∀ i, p i (f i)) = ∏ i, count (p i) := by
  classical
  let e : (solutions (fun f : I → A => ∀ i, p i (f i)) : Type) ≃
      ∀ i : I, (solutions (p i) : Type) :=
    { toFun := fun f i => ⟨f.val i, (mem_solutions (p i) (f.val i)).mpr
          ((mem_solutions (fun f : I → A => ∀ i, p i (f i)) f.val).mp f.property i)⟩
      invFun := fun f => ⟨fun i => (f i).val, (mem_solutions (fun f : I → A => ∀ i, p i (f i)) _).mpr
        (fun i => (mem_solutions (p i) (f i).val).mp (f i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [count, Fintype.card_pi, Fintype.card_coe] using Fintype.card_congr e

theorem count_zero {A : Type} [Fintype A] {p : A → Prop} (h : ∀ a, ¬ p a) : count p = 0 := by
  have eq : solutions p = ∅ := by
    ext a
    simp [mem_solutions, h a]
  simp [count, eq]

theorem count_singleton {A : Type} [Fintype A] (a : A) :
    count (fun x : A => x = a) = 1 := by
  classical
  have eq : solutions (fun x : A => x = a) = {a} := by
    ext x; simp [mem_solutions]
  simp [count, eq]

theorem count_one {A : Type} [Fintype A] (a : A) (f : A → ℕ) (zero : ∀ i, i ≠ a → f i = 0) :
    (∑ i, f i) = f a := by
  classical
  apply Finset.sum_eq_single a
  · intro j _ hj
    exact zero j hj
  · simp

theorem count_filter {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    count p = (Finset.univ.filter p).card := by
  classical
  apply congrArg Finset.card
  ext a
  simp [mem_solutions]

def gCondEq (t act u : C) (y : Fin 3 → C) : Prop :=
  if t = 0 then
    (1 : C) ≠ y 0 ∧ u ≠ y 0 ∧ (0 : C) ≠ y 1 ∧ u ≠ y 1 ∧ y 0 ≠ y 1 ∧
      (2 : C) ≠ y 2 ∧ act ≠ y 2 ∧ y 0 ≠ y 2
  else if t = 1 then
    (0 : C) ≠ y 0 ∧ act ≠ y 0 ∧ u ≠ y 0 ∧ (1 : C) ≠ y 1 ∧ u ≠ y 1 ∧ y 0 ≠ y 1 ∧
      (0 : C) ≠ y 2 ∧ (1 : C) ≠ y 2
  else
    (0 : C) ≠ y 0 ∧ u ≠ y 0 ∧ (2 : C) ≠ y 1 ∧ u ≠ y 1 ∧ y 0 ≠ y 1 ∧
      (0 : C) ≠ y 2 ∧ act ≠ y 2 ∧ y 0 ≠ y 2

def gCondEqB (t act u : C) (y : Fin 3 → C) : Bool :=
  if t = 0 then
    decide ((1 : C) ≠ y 0 ∧ u ≠ y 0 ∧ (0 : C) ≠ y 1 ∧ u ≠ y 1 ∧ y 0 ≠ y 1 ∧
      (2 : C) ≠ y 2 ∧ act ≠ y 2 ∧ y 0 ≠ y 2)
  else if t = 1 then
    decide ((0 : C) ≠ y 0 ∧ act ≠ y 0 ∧ u ≠ y 0 ∧ (1 : C) ≠ y 1 ∧ u ≠ y 1 ∧ y 0 ≠ y 1 ∧
      (0 : C) ≠ y 2 ∧ (1 : C) ≠ y 2)
  else
    decide ((0 : C) ≠ y 0 ∧ u ≠ y 0 ∧ (2 : C) ≠ y 1 ∧ u ≠ y 1 ∧ y 0 ≠ y 1 ∧
      (0 : C) ≠ y 2 ∧ act ≠ y 2 ∧ y 0 ≠ y 2)

theorem gCondEq_iff (t act u : C) (y : Fin 3 → C) :
    gCondEq t act u y ↔ gCondEqB t act u y = true := by
  unfold gCondEq gCondEqB
  split_ifs <;> simp

def gOR (s0 a s1 : C) (y : Fin 3 → C) : Prop :=
  (1 : C) ≠ y 0 ∧ s0 ≠ y 0 ∧ s1 ≠ y 0 ∧
  a ≠ y 1 ∧ s1 ≠ y 1 ∧ y 0 ≠ y 1 ∧
  (0 : C) ≠ y 2 ∧ s0 ≠ y 2 ∧ y 0 ≠ y 2

def gORB (s0 a s1 : C) (y : Fin 3 → C) : Bool :=
  decide ((1 : C) ≠ y 0 ∧ s0 ≠ y 0 ∧ s1 ≠ y 0 ∧
    a ≠ y 1 ∧ s1 ≠ y 1 ∧ y 0 ≠ y 1 ∧
    (0 : C) ≠ y 2 ∧ s0 ≠ y 2 ∧ y 0 ≠ y 2)

theorem gOR_iff (s0 a s1 : C) (y : Fin 3 → C) : gOR s0 a s1 y ↔ gORB s0 a s1 y = true := by
  unfold gOR gORB; simp

def gNAND (s0 a : C) (y : Fin 3 → C) : Prop :=
  (0 : C) ≠ y 0 ∧ a ≠ y 0 ∧
  (2 : C) ≠ y 1 ∧ s0 ≠ y 1 ∧ y 0 ≠ y 1 ∧
  (0 : C) ≠ y 2 ∧ s0 ≠ y 2 ∧ y 0 ≠ y 2

def gNANDB (s0 a : C) (y : Fin 3 → C) : Bool :=
  decide ((0 : C) ≠ y 0 ∧ a ≠ y 0 ∧
    (2 : C) ≠ y 1 ∧ s0 ≠ y 1 ∧ y 0 ≠ y 1 ∧
    (0 : C) ≠ y 2 ∧ s0 ≠ y 2 ∧ y 0 ≠ y 2)

theorem gNAND_iff (s0 a : C) (y : Fin 3 → C) : gNAND s0 a y ↔ gNANDB s0 a y = true := by
  unfold gNAND gNANDB; simp

def gStep (bit : Bool) (c0 c1 : C) (y : Fin 2 → C) : Prop :=
  if bit then
    c0 ≠ y 0 ∧ c1 ≠ y 0 ∧ (0 : C) ≠ y 1 ∧ c0 ≠ y 1 ∧ y 0 ≠ y 1
  else
    (2 : C) ≠ y 0 ∧ c0 ≠ y 0 ∧ c1 ≠ y 0 ∧ (0 : C) ≠ y 1 ∧ c0 ≠ y 1

def gStepB (bit : Bool) (c0 c1 : C) (y : Fin 2 → C) : Bool :=
  if bit then
    decide (c0 ≠ y 0 ∧ c1 ≠ y 0 ∧ (0 : C) ≠ y 1 ∧ c0 ≠ y 1 ∧ y 0 ≠ y 1)
  else
    decide ((2 : C) ≠ y 0 ∧ c0 ≠ y 0 ∧ c1 ≠ y 0 ∧ (0 : C) ≠ y 1 ∧ c0 ≠ y 1)

theorem gStep_iff (bit : Bool) (c0 c1 : C) (y : Fin 2 → C) :
    gStep bit c0 c1 y ↔ gStepB bit c0 c1 y = true := by
  unfold gStep gStepB
  cases bit <;> simp

abbrev Tri3 := C × C × C
abbrev Tri2 := C × C

def e3 : (Fin 3 → C) ≃ Tri3 where
  toFun y := (y 0, y 1, y 2)
  invFun z i := if i = 0 then z.1 else if i = 1 then z.2.1 else z.2.2
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

def e2 : (Fin 2 → C) ≃ Tri2 where
  toFun y := (y 0, y 1)
  invFun z i := if i = 0 then z.1 else z.2
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

theorem gCondEq_count (t act u : C) (ha : act ≠ 2) :
    count (gCondEq t act u) = if act = 0 then 1 else if u = t then 1 else 0 := by
  rw [count_iff (gCondEq_iff t act u)]
  rw [count_congr e3 (q := fun z : Tri3 => gCondEqB t act u (e3.symm z) = true)
    (fun a => by simp [e3.symm_apply_apply])]
  rw [count_filter]
  have hdec : ∀ (t act u : C), act ≠ 2 →
      (Finset.univ.filter (fun z : Tri3 => gCondEqB t act u (e3.symm z) = true)).card =
        if act = 0 then 1 else if u = t then 1 else 0 := by decide +kernel
  exact hdec t act u ha

theorem gOR_count (s0 a s1 : C) (h0 : s0 ≠ 2) (ha : a ≠ 2) (h1 : s1 ≠ 2) :
    count (gOR s0 a s1) = if (s1 = 1 ↔ s0 = 1 ∨ a = 1) then 1 else 0 := by
  rw [count_iff (gOR_iff s0 a s1)]
  rw [count_congr e3 (q := fun z : Tri3 => gORB s0 a s1 (e3.symm z) = true)
    (fun a => by simp [e3.symm_apply_apply])]
  rw [count_filter]
  have hdec : ∀ s0 a s1 : C, s0 ≠ 2 → a ≠ 2 → s1 ≠ 2 →
      (Finset.univ.filter (fun z : Tri3 => gORB s0 a s1 (e3.symm z) = true)).card =
        if (s1 = 1 ↔ s0 = 1 ∨ a = 1) then 1 else 0 := by decide +kernel
  exact hdec s0 a s1 h0 ha h1

theorem gNAND_count (s0 a : C) (h0 : s0 ≠ 2) (ha : a ≠ 2) :
    count (gNAND s0 a) = if s0 = 1 ∧ a = 1 then 0 else 1 := by
  rw [count_iff (gNAND_iff s0 a)]
  rw [count_congr e3 (q := fun z : Tri3 => gNANDB s0 a (e3.symm z) = true)
    (fun a => by simp [e3.symm_apply_apply])]
  rw [count_filter]
  have hdec : ∀ s0 a : C, s0 ≠ 2 → a ≠ 2 →
      (Finset.univ.filter (fun z : Tri3 => gNANDB s0 a (e3.symm z) = true)).card =
        if s0 = 1 ∧ a = 1 then 0 else 1 := by decide +kernel
  exact hdec s0 a h0 ha

theorem gStep_count (bit : Bool) (c0 c1 : C) (h0 : c0 ≠ 2) (h1 : c1 ≠ 2) :
    count (gStep bit c0 c1) =
      if c0 = 0 ∧ c1 = 0 then 2
      else if c0 = 0 ∧ c1 = 1 then (if bit then 1 else 0)
      else if c0 = 1 ∧ c1 = 1 then 1
      else 0 := by
  rw [count_iff (gStep_iff bit c0 c1)]
  rw [count_congr e2 (q := fun z : Tri2 => gStepB bit c0 c1 (e2.symm z) = true)
    (fun a => by simp [e2.symm_apply_apply])]
  rw [count_filter]
  have hdec : ∀ (bit : Bool) (c0 c1 : C), c0 ≠ 2 → c1 ≠ 2 →
      (Finset.univ.filter (fun z : Tri2 => gStepB bit c0 c1 (e2.symm z) = true)).card =
        if c0 = 0 ∧ c1 = 0 then 2
        else if c0 = 0 ∧ c1 = 1 then (if bit then 1 else 0)
        else if c0 = 1 ∧ c1 = 1 then 1
        else 0 := by decide +kernel
  exact hdec bit c0 c1 h0 h1

def Proper {α : Type} (G : SimpleGraph α) (c : α → C) : Prop :=
  ∀ v w, G.Adj v w → c v ≠ c w

theorem Proper_perm {α : Type} (G : SimpleGraph α) (σ : Equiv.Perm C) (c : α → C) :
    Proper G (fun v => σ (c v)) ↔ Proper G c := by
  constructor <;> intro h v w hadj
  · exact σ.injective.ne_iff.mp (h v w hadj)
  · exact σ.injective.ne (h v w hadj)

theorem exists_perm_of_distinct (a b c : C) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ σ : Equiv.Perm C, σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · exact ⟨Equiv.refl C, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide, by decide⟩
  · exact ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, rfl, rfl, rfl⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide, by decide⟩

theorem ne_two_of_distinct (a b c u : C) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : u ≠ b) (h2 : u ≠ c) : u = a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases u <;> simp_all

theorem fin3_eq_of_ne2 {a b : C} (ha : a ≠ 2) (hb : b ≠ 2) (h : a = 1 ↔ b = 1) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

def symEdge {α : Type} (r : α → α → Prop) (u v : α) : Prop :=
  u ≠ v ∧ (r u v ∨ r v u)

def mkGraph {α : Type} (r : α → α → Prop) : SimpleGraph α where
  Adj := symEdge r
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem Proper_mkGraph {α : Type} (r : α → α → Prop) (hr : ∀ u, ¬ r u u) (c : α → C) :
    Proper (mkGraph r) c ↔ ∀ u v, r u v → c u ≠ c v := by
  constructor
  · intro h u v huv
    have hne : u ≠ v := fun heq => hr u (heq ▸ huv)
    exact h u v ⟨hne, Or.inl huv⟩
  · rintro h u v ⟨_, h1 | h1⟩
    · exact h u v h1
    · exact (h v u h1).symm

theorem count_fin0_pos (P : Prop) (hP : P) : count (fun _ : Fin 0 → C => P) = 1 := by
  classical
  have huniv : solutions (fun _ : Fin 0 → C => P) = {default} := by
    ext y; simp [mem_solutions, hP, Subsingleton.elim y default]
  rw [count, huniv, Finset.card_singleton]

noncomputable def cntWrap {t h : ℕ} (G : SimpleGraph (Fin t ⊕ Fin h)) (x : Fin t → C) : ℕ :=
  count (fun y : Fin h → C => Proper G (Sum.elim x y))

theorem cntWrap_rename {t h : ℕ} (G : SimpleGraph (Fin t ⊕ Fin h))
    (σ : Equiv.Perm C) (x : Fin t → C) :
    cntWrap G (fun v => σ (x v)) = cntWrap G x := by
  let e : (Fin h → C) ≃ (Fin h → C) :=
    { toFun := fun y i => σ (y i)
      invFun := fun y i => σ.symm (y i)
      left_inv := fun y => funext (fun i => σ.symm_apply_apply _)
      right_inv := fun y => funext (fun i => σ.apply_symm_apply _) }
  symm
  apply count_congr e
  intro y
  have hsum : Sum.elim (fun v => σ (x v)) (e y) = fun w => σ (Sum.elim x y w) := by
    funext w; cases w <;> rfl
  rw [hsum, Proper_perm]

def tri3Rel {t : ℕ} (a b c : Fin t) (u v : Fin t ⊕ Fin 0) : Prop :=
  (u = .inl a ∧ v = .inl b) ∨ (u = .inl b ∧ v = .inl c) ∨ (u = .inl a ∧ v = .inl c)

def probeRel {t q : ℕ} (ht : q + 3 ≤ t) (i : Fin q) (u v : Fin t ⊕ Fin 0) : Prop :=
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  let c : Fin t := ⟨2, by omega⟩
  tri3Rel a b c u v ∨
  ∃ j : Fin q, j ≠ i ∧ u = .inl ⟨3 + j.val, by omega⟩ ∧ (v = .inl b ∨ v = .inl c)

def allT_Rel {t q : ℕ} (ht : q + 3 ≤ t) (u v : Fin t ⊕ Fin 0) : Prop :=
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  let c : Fin t := ⟨2, by omega⟩
  tri3Rel a b c u v ∨
  ∃ j : Fin q, u = .inl ⟨3 + j.val, by omega⟩ ∧ (v = .inl b ∨ v = .inl c)

abbrev TagH (q : ℕ) := Fin (q + 1) ⊕ (Fin q × Fin 3)

def hOrRel {t q : ℕ} (ht : q + 3 ≤ t) (u v : Fin t ⊕ TagH q) : Prop :=
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  let c : Fin t := ⟨2, by omega⟩
  let vq : Fin q → Fin t := fun j => ⟨3 + j.val, by omega⟩
  (u = .inl a ∧ v = .inl b) ∨ (u = .inl b ∧ v = .inl c) ∨ (u = .inl a ∧ v = .inl c) ∨
  (∃ j : Fin q, u = .inl (vq j) ∧ v = .inl c) ∨
  (∃ s : Fin (q + 1), u = .inr (.inl s) ∧ v = .inl c) ∨
  (u = .inr (.inl 0) ∧ v = .inl b) ∨
  (u = .inr (.inl ⟨q, Nat.lt_succ_self q⟩) ∧ v = .inl a) ∨
  (∃ j : Fin q,
    let s0 : Fin t ⊕ TagH q := .inr (.inl j.castSucc)
    let s1 : Fin t ⊕ TagH q := .inr (.inl j.succ)
    let y0 : Fin t ⊕ TagH q := .inr (.inr (j, (0 : Fin 3)))
    let y1 : Fin t ⊕ TagH q := .inr (.inr (j, (1 : Fin 3)))
    let y2 : Fin t ⊕ TagH q := .inr (.inr (j, (2 : Fin 3)))
    (u = .inl b ∧ v = y0) ∨ (u = s0 ∧ v = y0) ∨ (u = s1 ∧ v = y0) ∨
    (u = .inl (vq j) ∧ v = y1) ∨ (u = s1 ∧ v = y1) ∨ (u = y0 ∧ v = y1) ∨
    (u = .inl a ∧ v = y2) ∨ (u = s0 ∧ v = y2) ∨ (u = y0 ∧ v = y2))

theorem hOrRel_irrefl {t q : ℕ} (ht : q + 3 ≤ t) (u : Fin t ⊕ TagH q) : ¬ hOrRel ht u u := by
  intro h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, h1, h2⟩ | ⟨s, h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, h⟩
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'; omega
  · rw [h1] at h2; cases h2
  · rw [h1] at h2; cases h2
  · rw [h1] at h2; cases h2
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h1] at h2; cases h2)

theorem probeRel_irrefl {t q : ℕ} (ht : q + 3 ≤ t) (i : Fin q) (u : Fin t ⊕ Fin 0) :
    ¬ probeRel ht i u u := by
  intro h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨j, _, h1, h2 | h2⟩
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'; omega
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'; omega

theorem allT_Rel_irrefl {t q : ℕ} (ht : q + 3 ≤ t) (u : Fin t ⊕ Fin 0) :
    ¬ allT_Rel ht u u := by
  intro h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨j, h1, h2 | h2⟩
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'; omega
  · rw [h1] at h2; injection h2 with h2'; simp [Fin.ext_iff] at h2'; omega

def T_set {t q : ℕ} (ht : q + 3 ≤ t) (x : Fin t → C) : Prop :=
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  let c : Fin t := ⟨2, by omega⟩
  x a ≠ x b ∧ x b ≠ x c ∧ x a ≠ x c ∧ ∀ j : Fin q, x ⟨3 + j.val, by omega⟩ = x a

theorem T_set_inv {t q : ℕ} (ht : q + 3 ≤ t) (σ : Equiv.Perm C) (x : Fin t → C) :
    T_set ht (fun v => σ (x v)) ↔ T_set ht x := by
  simp only [T_set, ne_eq, σ.injective.eq_iff]

theorem cnt_probe {t q : ℕ} (ht : q + 3 ≤ t) (i : Fin q) (x : Fin t → C) :
    cntWrap (mkGraph (probeRel ht i)) x =
      @ite ℕ (x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ ∧ x ⟨1, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
         x ⟨0, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
         ∀ j : Fin q, j ≠ i → x ⟨3 + j.val, by omega⟩ = x ⟨0, by omega⟩)
        (Classical.propDecidable _) 1 0 := by
  classical
  unfold cntWrap
  have hiff : ∀ y : Fin 0 → C, Proper (mkGraph (probeRel ht i)) (Sum.elim x y) ↔
      (x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ ∧ x ⟨1, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
       x ⟨0, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
       ∀ j : Fin q, j ≠ i → x ⟨3 + j.val, by omega⟩ = x ⟨0, by omega⟩) := by
    intro y
    rw [Proper_mkGraph _ (probeRel_irrefl ht i)]
    constructor
    · intro h
      have hab := h _ _ (Or.inl (Or.inl ⟨rfl, rfl⟩))
      have hbc := h _ _ (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hac := h _ _ (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      refine ⟨hab, hbc, hac, fun j hj => ?_⟩
      have hb := h _ _ (Or.inr ⟨j, hj, rfl, Or.inl rfl⟩)
      have hc := h _ _ (Or.inr ⟨j, hj, rfl, Or.inr rfl⟩)
      exact ne_two_of_distinct _ _ _ _ hab hbc hac hb hc
    · rintro ⟨hab, hbc, hac, hj⟩ u v hrel
      rcases hrel with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨j, hji, rfl, rfl | rfl⟩
      · exact hab
      · exact hbc
      · exact hac
      · simp [hj j hji, hab]
      · simp [hj j hji, hac]
  rw [count_iff hiff]
  by_cases h : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ ∧ x ⟨1, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
      x ⟨0, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
      ∀ j : Fin q, j ≠ i → x ⟨3 + j.val, by omega⟩ = x ⟨0, by omega⟩
  · rw [ite_eq_left h]; exact count_fin0_pos _ h
  · rw [ite_eq_right h]; exact count_zero (fun _ => h)

theorem cnt_allT {t q : ℕ} (ht : q + 3 ≤ t) (x : Fin t → C) :
    cntWrap (mkGraph (allT_Rel ht)) x =
      @ite ℕ (T_set ht x) (Classical.propDecidable _) 1 0 := by
  classical
  unfold cntWrap T_set
  have hiff : ∀ y : Fin 0 → C, Proper (mkGraph (allT_Rel ht)) (Sum.elim x y) ↔
      (x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ ∧ x ⟨1, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
       x ⟨0, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
       ∀ j : Fin q, x ⟨3 + j.val, by omega⟩ = x ⟨0, by omega⟩) := by
    intro y
    rw [Proper_mkGraph _ (allT_Rel_irrefl ht)]
    constructor
    · intro h
      have hab := h _ _ (Or.inl (Or.inl ⟨rfl, rfl⟩))
      have hbc := h _ _ (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hac := h _ _ (Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      refine ⟨hab, hbc, hac, fun j => ?_⟩
      have hb := h _ _ (Or.inr ⟨j, rfl, Or.inl rfl⟩)
      have hc := h _ _ (Or.inr ⟨j, rfl, Or.inr rfl⟩)
      exact ne_two_of_distinct _ _ _ _ hab hbc hac hb hc
    · rintro ⟨hab, hbc, hac, hj⟩ u v hrel
      rcases hrel with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨j, rfl, rfl | rfl⟩
      · exact hab
      · exact hbc
      · exact hac
      · simp [hj j, hab]
      · simp [hj j, hac]
  rw [count_iff hiff]
  by_cases h : x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ ∧ x ⟨1, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
      x ⟨0, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
      ∀ j : Fin q, x ⟨3 + j.val, by omega⟩ = x ⟨0, by omega⟩
  · rw [ite_eq_left h]; exact count_fin0_pos _ h
  · rw [ite_eq_right h]; exact count_zero (fun _ => h)

abbrev HPriv (q : ℕ) := (Fin (q + 1) → C) × (Fin q → Fin 3 → C)

def tagHEquiv (q : ℕ) : HPriv q ≃ (TagH q → C) where
  toFun p z := match z with | .inl s => p.1 s | .inr (j, k) => p.2 j k
  invFun f := (fun s => f (.inl s), fun j k => f (.inr (j, k)))
  left_inv p := by ext <;> rfl
  right_inv f := by funext z; rcases z with s | ⟨j, k⟩ <;> rfl

theorem or_chain_unique {q : ℕ} (_hq : 0 < q) (bit : Fin q → C) (_hbit : ∀ j, bit j ≠ 2) :
    count (fun s : Fin (q + 1) → C =>
      (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨q, Nat.lt_succ_self q⟩ = 1 ∧
      ∀ j : Fin q, s j.succ = 1 ↔ (s j.castSucc = 1 ∨ bit j = 1)) =
    @ite ℕ (∃ j : Fin q, bit j = 1) (Classical.propDecidable _) 1 0 := by
  classical
  let s0 : Fin (q + 1) → C := fun r =>
    @ite C (∃ j : Fin q, j.val < r.val ∧ bit j = 1) (Classical.propDecidable _) 1 0
  have hs0_ne2 : ∀ r, s0 r ≠ 2 := by
    intro r; dsimp [s0]; split_ifs <;> (intro h; cases h)
  have hs0_zero : s0 0 = 0 := by
    have hno : ¬ ∃ j : Fin q, j.val < (0 : Fin (q + 1)).val ∧ bit j = 1 := by
      rintro ⟨j, hj, _⟩; exact Nat.not_lt_zero _ hj
    change @ite C (∃ j : Fin q, j.val < (0 : Fin (q + 1)).val ∧ bit j = 1)
      (Classical.propDecidable _) 1 0 = 0
    rw [ite_eq_right hno]
  have hs0_step : ∀ j : Fin q, s0 j.succ = 1 ↔ (s0 j.castSucc = 1 ∨ bit j = 1) := by
    intro j
    change (@ite C (∃ r : Fin q, r.val < j.succ.val ∧ bit r = 1) (Classical.propDecidable _) 1 0 = 1) ↔
      ((@ite C (∃ r : Fin q, r.val < j.castSucc.val ∧ bit r = 1) (Classical.propDecidable _) 1 0 = 1) ∨ bit j = 1)
    have h1 : (∃ r : Fin q, r.val < j.succ.val ∧ bit r = 1) ↔
        ((∃ r : Fin q, r.val < j.castSucc.val ∧ bit r = 1) ∨ bit j = 1) := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      constructor
      · rintro ⟨r, hr, hbr⟩
        by_cases hlt : r.val < j.val
        · exact Or.inl ⟨r, hlt, hbr⟩
        · have heq : r = j := Fin.ext (by omega)
          subst heq; exact Or.inr hbr
      · rintro (⟨r, hr, hbr⟩ | hbj)
        · exact ⟨r, by omega, hbr⟩
        · exact ⟨j, Nat.lt_succ_self _, hbj⟩
    by_cases hL : ∃ r : Fin q, r.val < j.succ.val ∧ bit r = 1
    · rw [ite_eq_left hL]
      rcases h1.mp hL with hR | hR
      · rw [ite_eq_left hR]; simp
      · simp [hR]
    · have hR := not_or.mp (h1.not.mp hL)
      rw [ite_eq_right hL, ite_eq_right hR.1]
      simp [hR.2]
  have hs_uniq : ∀ s : Fin (q + 1) → C,
      ((∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨q, Nat.lt_succ_self q⟩ = 1 ∧
        ∀ j : Fin q, s j.succ = 1 ↔ (s j.castSucc = 1 ∨ bit j = 1)) →
      s = s0 ∧ (∃ j : Fin q, bit j = 1) := by
    rintro s ⟨hne2, hz, hlast, hstep⟩
    have hs_eq : ∀ r : ℕ, ∀ hr : r < q + 1, s ⟨r, hr⟩ = s0 ⟨r, hr⟩ := by
      intro r
      induction r with
      | zero => intro hr; change s 0 = s0 0; rw [hz, hs0_zero]
      | succ r ih =>
        intro hr
        have hr0 : r < q := by omega
        let j : Fin q := ⟨r, hr0⟩
        have ih' := ih (by omega)
        have hstep1 := hstep j
        have hstep0 := hs0_step j
        have ha : s j.succ ≠ 2 := hne2 j.succ
        have hb : s0 j.succ ≠ 2 := hs0_ne2 j.succ
        have hc : s j.castSucc = s0 j.castSucc := ih'
        have hd : s j.succ = 1 ↔ s0 j.succ = 1 := by
          rw [hstep1, hstep0, hc]
        exact fin3_eq_of_ne2 ha hb hd
    have hfun : s = s0 := funext (fun r => hs_eq r.val r.isLt)
    refine ⟨hfun, ?_⟩
    rw [hfun] at hlast
    dsimp [s0] at hlast
    by_cases hex : ∃ j : Fin q, j.val < (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)).val ∧ bit j = 1
    · rcases hex with ⟨j, _, hj⟩; exact ⟨j, hj⟩
    · simp only [hex, ite_false] at hlast; exact absurd hlast (by intro h; cases h)
  by_cases hex : ∃ j : Fin q, bit j = 1
  · rw [ite_eq_left hex]
    have hs0_last : s0 ⟨q, Nat.lt_succ_self q⟩ = 1 := by
      dsimp [s0]
      rcases hex with ⟨j, hj⟩
      have hex' : ∃ j_1 : Fin q, j_1.val < (⟨q, Nat.lt_succ_self q⟩ : Fin (q + 1)).val ∧ bit j_1 = 1 :=
        ⟨j, j.isLt, hj⟩
      simp only [hex', ite_true]
    have hiff : ∀ s : Fin (q + 1) → C,
        ((∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨q, Nat.lt_succ_self q⟩ = 1 ∧
          ∀ j : Fin q, s j.succ = 1 ↔ (s j.castSucc = 1 ∨ bit j = 1)) ↔ s = s0 := by
      intro s
      constructor
      · intro hs; exact (hs_uniq s hs).1
      · rintro rfl; exact ⟨hs0_ne2, hs0_zero, hs0_last, hs0_step⟩
    rw [count_iff hiff]
    exact count_singleton s0
  · rw [ite_eq_right hex]
    apply count_zero
    intro s hs
    exact hex (hs_uniq s hs).2

theorem cnt_hOr {t q : ℕ} (ht : q + 3 ≤ t) (hq : 0 < q) (x : Fin t → C) :
    count (fun y : TagH q → C => Proper (mkGraph (hOrRel ht)) (Sum.elim x y)) =
      @ite ℕ (x ⟨0, by omega⟩ ≠ x ⟨1, by omega⟩ ∧ x ⟨1, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
         x ⟨0, by omega⟩ ≠ x ⟨2, by omega⟩ ∧
         (∀ j : Fin q, x ⟨3 + j.val, by omega⟩ ≠ x ⟨2, by omega⟩) ∧
         (∃ j : Fin q, x ⟨3 + j.val, by omega⟩ = x ⟨1, by omega⟩))
        (Classical.propDecidable _) 1 0 := by
  classical
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  let c : Fin t := ⟨2, by omega⟩
  let vq : Fin q → Fin t := fun j => ⟨3 + j.val, by omega⟩
  by_cases hbase : x a ≠ x b ∧ x b ≠ x c ∧ x a ≠ x c ∧ ∀ j : Fin q, x (vq j) ≠ x c
  · rcases hbase with ⟨hab, hbc, hac, hvc⟩
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_of_distinct (x a) (x b) (x c) hab hbc hac
    let bit : Fin q → C := fun j => σ.symm (x (vq j))
    have hbit : ∀ j, bit j ≠ 2 := by
      intro j h2
      have := congrArg σ h2
      rw [σ.apply_symm_apply, hσ2] at this
      exact hvc j this
    let permY : (TagH q → C) ≃ HPriv q :=
      (Equiv.piCongrRight (fun _ => σ.symm)).trans (tagHEquiv q).symm
    have heq : count (fun y : TagH q → C => Proper (mkGraph (hOrRel ht)) (Sum.elim x y)) =
        count (fun p : HPriv q =>
          (∀ r, p.1 r ≠ 2) ∧ p.1 0 = 0 ∧ p.1 ⟨q, Nat.lt_succ_self q⟩ = 1 ∧
          ∀ j : Fin q, gOR (p.1 j.castSucc) (bit j) (p.1 j.succ) (p.2 j)) := by
      apply count_congr permY
      intro y
      have hsum : (fun z : Fin t ⊕ TagH q => σ.symm (Sum.elim x y z)) =
          Sum.elim (fun v => σ.symm (x v)) (fun z => σ.symm (y z)) := by
        funext z; cases z <;> rfl
      rw [← Proper_perm (mkGraph (hOrRel ht)) σ.symm (Sum.elim x y), hsum]
      rw [Proper_mkGraph _ (hOrRel_irrefl ht)]
      have ha0 : σ.symm (x ⟨0, by omega⟩) = 0 := by
        change σ.symm (x a) = 0; rw [← hσ0, σ.symm_apply_apply]
      have hb1 : σ.symm (x ⟨1, by omega⟩) = 1 := by
        change σ.symm (x b) = 1; rw [← hσ1, σ.symm_apply_apply]
      have hc2 : σ.symm (x ⟨2, by omega⟩) = 2 := by
        change σ.symm (x c) = 2; rw [← hσ2, σ.symm_apply_apply]
      have hp1 : ∀ r, (permY y).1 r = σ.symm (y (.inl r)) := fun _ => rfl
      have hp2 : ∀ j k, (permY y).2 j k = σ.symm (y (.inr (j, k))) := fun _ _ => rfl
      constructor
      · intro h
        have hne2 : ∀ r, (permY y).1 r ≠ 2 := fun r => by
          rw [hp1, ← hc2]
          simpa only [Sum.elim_inl, Sum.elim_inr] using
            h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl, rfl⟩)))))
        have hz : (permY y).1 0 = 0 := by
          have hb := h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
          simp only [Sum.elim_inl, Sum.elim_inr] at hb
          rw [hb1, ← hp1] at hb
          exact ne_two_of_distinct 0 1 2 _ (by decide) (by decide) (by decide) hb (hne2 0)
        have hlast : (permY y).1 ⟨q, Nat.lt_succ_self q⟩ = 1 := by
          have ha' := h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
          simp only [Sum.elim_inl, Sum.elim_inr] at ha'
          rw [ha0, ← hp1] at ha'
          exact ne_two_of_distinct 1 0 2 _ (by decide) (by decide) (by decide) ha' (hne2 ⟨q, Nat.lt_succ_self q⟩)
        refine ⟨hne2, hz, hlast, fun j => ?_⟩
        have hg : ∀ u v : Fin t ⊕ TagH q,
            ((u = .inl b ∧ v = .inr (.inr (j, 0))) ∨ (u = .inr (.inl j.castSucc) ∧ v = .inr (.inr (j, 0))) ∨
             (u = .inr (.inl j.succ) ∧ v = .inr (.inr (j, 0))) ∨
             (u = .inl (vq j) ∧ v = .inr (.inr (j, 1))) ∨ (u = .inr (.inl j.succ) ∧ v = .inr (.inr (j, 1))) ∨
             (u = .inr (.inr (j, 0)) ∧ v = .inr (.inr (j, 1))) ∨
             (u = .inl a ∧ v = .inr (.inr (j, 2))) ∨ (u = .inr (.inl j.castSucc) ∧ v = .inr (.inr (j, 2))) ∨
             (u = .inr (.inr (j, 0)) ∧ v = .inr (.inr (j, 2)))) →
            Sum.elim (fun v => σ.symm (x v)) (fun z => σ.symm (y z)) u ≠
              Sum.elim (fun v => σ.symm (x v)) (fun z => σ.symm (y z)) v :=
          fun u v huv => h u v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, huv⟩)))))))
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have h0 := hg _ _ (Or.inl ⟨rfl, rfl⟩); simp only [Sum.elim_inl, Sum.elim_inr, b] at h0; rw [hb1, ← hp2] at h0; exact h0
        · have h0 := hg _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)); simp only [Sum.elim_inr] at h0; rw [← hp1, ← hp2] at h0; exact h0
        · have h0 := hg _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))); simp only [Sum.elim_inr] at h0; rw [← hp1, ← hp2] at h0; exact h0
        · have h0 := hg _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))); simp only [Sum.elim_inr] at h0; rw [← hp2] at h0; exact h0
        · have h0 := hg _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))); simp only [Sum.elim_inr] at h0; rw [← hp1, ← hp2] at h0; exact h0
        · have h0 := hg _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))); simp only [Sum.elim_inr] at h0; rw [← hp2, ← hp2] at h0; exact h0
        · have h0 := hg _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))); simp only [Sum.elim_inl, Sum.elim_inr] at h0; rw [ha0, ← hp2] at h0; exact h0
        · have h0 := hg _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))); simp only [Sum.elim_inr] at h0; rw [← hp1, ← hp2] at h0; exact h0
        · have h0 := hg _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))); simp only [Sum.elim_inr] at h0; rw [← hp2, ← hp2] at h0; exact h0
      · rintro ⟨hne2, hz, hlast, hor⟩ u v hrel
        rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ |
          ⟨s, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, h⟩
        · simp only [Sum.elim_inl, ha0, hb1]; decide
        · simp only [Sum.elim_inl, hb1, hc2]; decide
        · simp only [Sum.elim_inl, ha0, hc2]; decide
        · simp only [Sum.elim_inl, hc2]; exact hbit j
        · simp only [Sum.elim_inl, Sum.elim_inr, hc2, ← hp1]; exact hne2 s
        · simp only [Sum.elim_inl, Sum.elim_inr, hb1, ← hp1, hz]; decide
        · simp only [Sum.elim_inl, Sum.elim_inr, ha0, ← hp1, hlast]; decide
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hor j
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [Sum.elim_inl, Sum.elim_inr, hb1, ← hp2]; exact h1
          · simp only [Sum.elim_inr, ← hp1, ← hp2]; exact h2
          · simp only [Sum.elim_inr, ← hp1, ← hp2]; exact h3
          · simp only [Sum.elim_inl, Sum.elim_inr, ← hp2]; exact h4
          · simp only [Sum.elim_inr, ← hp1, ← hp2]; exact h5
          · simp only [Sum.elim_inr, ← hp2]; exact h6
          · simp only [Sum.elim_inl, Sum.elim_inr, ha0, ← hp2]; exact h7
          · simp only [Sum.elim_inr, ← hp1, ← hp2]; exact h8
          · simp only [Sum.elim_inr, ← hp2]; exact h9
    rw [heq]
    rw [count_split (A := Fin (q + 1) → C) (B := Fin q → Fin 3 → C) (fun s aux =>
      (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨q, Nat.lt_succ_self q⟩ = 1 ∧
      ∀ j : Fin q, gOR (s j.castSucc) (bit j) (s j.succ) (aux j))]
    have hsplit : (∑ s : Fin (q + 1) → C, count (fun aux : Fin q → Fin 3 → C =>
        (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨q, Nat.lt_succ_self q⟩ = 1 ∧
        ∀ j : Fin q, gOR (s j.castSucc) (bit j) (s j.succ) (aux j))) =
      ∑ s : Fin (q + 1) → C,
        if (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨q, Nat.lt_succ_self q⟩ = 1 ∧
           ∀ j : Fin q, s j.succ = 1 ↔ (s j.castSucc = 1 ∨ bit j = 1)
        then 1 else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨q, Nat.lt_succ_self q⟩ = 1
      · rcases hs with ⟨hne2, hz, hlast⟩
        rw [count_iff (q := fun aux : Fin q → Fin 3 → C => ∀ j : Fin q, gOR (s j.castSucc) (bit j) (s j.succ) (aux j))
          (fun aux => by simp [hne2, hz, hlast])]
        rw [count_pi (fun j => gOR (s j.castSucc) (bit j) (s j.succ))]
        have hprod : (∏ j : Fin q, count (gOR (s j.castSucc) (bit j) (s j.succ))) =
            ∏ j : Fin q, if (s j.succ = 1 ↔ s j.castSucc = 1 ∨ bit j = 1) then 1 else 0 := by
          refine Finset.prod_congr rfl fun j _ => gOR_count _ _ _ (hne2 _) (hbit j) (hne2 _)
        rw [hprod]
        by_cases hstep : ∀ j : Fin q, s j.succ = 1 ↔ (s j.castSucc = 1 ∨ bit j = 1)
        · rw [ite_eq_left (⟨hne2, hz, hlast, hstep⟩ :
              (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨q, Nat.lt_succ_self q⟩ = 1 ∧
              ∀ j : Fin q, s j.succ = 1 ↔ (s j.castSucc = 1 ∨ bit j = 1))]
          apply Finset.prod_eq_one; intro j _; rw [ite_eq_left (hstep j)]
        · rw [ite_eq_right (fun h => hstep h.2.2.2)]
          rw [not_forall] at hstep
          rcases hstep with ⟨j, hj⟩
          exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      · rw [ite_eq_right (fun h => hs ⟨h.1, h.2.1, h.2.2.1⟩)]
        exact count_zero (fun _ h => hs ⟨h.1, h.2.1, h.2.2.1⟩)
    rw [hsplit]
    have hback : (∑ s : Fin (q + 1) → C,
        if (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨q, Nat.lt_succ_self q⟩ = 1 ∧
           ∀ j : Fin q, s j.succ = 1 ↔ (s j.castSucc = 1 ∨ bit j = 1)
        then 1 else 0) =
      count (fun s : Fin (q + 1) → C =>
        (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨q, Nat.lt_succ_self q⟩ = 1 ∧
        ∀ j : Fin q, s j.succ = 1 ↔ (s j.castSucc = 1 ∨ bit j = 1)) := by
      rw [count_filter, Finset.card_filter]
    rw [hback, or_chain_unique hq bit hbit]
    have hex_iff : (∃ j : Fin q, bit j = 1) ↔ ∃ j : Fin q, x (vq j) = x b := by
      refine exists_congr fun j => ?_
      dsimp [bit]
      rw [Equiv.symm_apply_eq, hσ1]
    by_cases hj : ∃ j : Fin q, x (vq j) = x b
    · rw [ite_eq_left (hex_iff.mpr hj)]
      exact (ite_eq_left (⟨hab, hbc, hac, hvc, hj⟩ :
        x a ≠ x b ∧ x b ≠ x c ∧ x a ≠ x c ∧
        (∀ j : Fin q, x (vq j) ≠ x c) ∧ ∃ j : Fin q, x (vq j) = x b)).symm
    · rw [ite_eq_right (fun h => hj (hex_iff.mp h))]
      exact (ite_eq_right (fun h : x a ≠ x b ∧ x b ≠ x c ∧ x a ≠ x c ∧
        (∀ j : Fin q, x (vq j) ≠ x c) ∧ ∃ j : Fin q, x (vq j) = x b => hj h.2.2.2.2)).symm
  · rw [ite_eq_right (fun h => hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)]
    apply count_zero
    intro y hy
    rw [Proper_mkGraph _ (hOrRel_irrefl ht)] at hy
    apply hbase
    refine ⟨?_, ?_, ?_, fun j => ?_⟩
    · exact hy _ _ (Or.inl ⟨rfl, rfl⟩)
    · exact hy _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact hy _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact hy _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl, rfl⟩))))

theorem part2_clean (t q : ℕ) (ht : q + 3 ≤ t) :
    let V := Fin t
    let Word := V → C
    let rename := fun (σ : Equiv.Perm C) (x : Word) (v : V) => σ (x v)
    let Probe := Fin q → Word → ℤ
    let invariant := fun (T : Word → Prop) => ∀ σ x, T (rename σ x) ↔ T x
    let collide := fun (p : Probe) (T : Word → Prop) (h k : ℕ)
        (G : SimpleGraph (V ⊕ Fin h)) (H : SimpleGraph (V ⊕ Fin k)) =>
      (∀ i, Finset.univ.sum (fun x => (cntWrap G x : ℤ) * p i x) =
        Finset.univ.sum (fun x => (cntWrap H x : ℤ) * p i x)) ∧
      (∃ x, T x ∧ 0 < cntWrap G x) ∧ (∀ x, T x → cntWrap H x = 0)
    let cover := fun (j h k : ℕ) (G : SimpleGraph (V ⊕ Fin h))
        (H : SimpleGraph (V ⊕ Fin k)) =>
      ∃ U : Finset Word, U.card ≤ j ∧ ∀ x, 0 < cntWrap G x + cntWrap H x →
        ∃ y ∈ U, ∃ σ : Equiv.Perm C, rename σ y = x
    ∃ (p : Probe) (T : Word → Prop), invariant T ∧
      (∀ i, ∃ (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)), ∀ x,
        p i x = (cntWrap G x : ℤ) ∧ (p i x = 0 ∨ p i x = 1)) ∧
      (∃ h k G H, collide p T h k G H) ∧
      ∀ h k G H, collide p T h k G H → ¬ cover q h k G H := by
  classical
  dsimp only
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨fun i => Fin.elim0 i, T_set ht, fun σ x => T_set_inv ht σ x,
      fun i => Fin.elim0 i, ?_, ?_⟩
    · let G := mkGraph (allT_Rel ht)
      let H : SimpleGraph (Fin t ⊕ Fin 4) := mkGraph (fun u v => ∃ a b : Fin 4, u = .inr a ∧ v = .inr b ∧ a ≠ b)
      refine ⟨0, 4, G, H, fun i => Fin.elim0 i, ?_, ?_⟩
      · let x0 : Fin t → C := fun v => if v.val = 0 then 0 else if v.val = 1 then 1 else 2
        have hx0 : T_set ht x0 := ⟨by simp [x0], by simp [x0], by simp [x0], fun j => Fin.elim0 j⟩
        refine ⟨x0, hx0, ?_⟩
        rw [cnt_allT ht x0, ite_eq_left hx0]
        omega
      · intro x _
        apply count_zero
        intro y hy
        have hinj : Function.Injective y := by
          intro a b hab
          by_contra hne
          have hadj : H.Adj (.inr a) (.inr b) := ⟨by simp [hne], Or.inl ⟨a, b, rfl, rfl, hne⟩⟩
          exact hy _ _ hadj hab
        have hle := Fintype.card_le_of_injective y hinj
        simp at hle
    · rintro h k G H ⟨_, ⟨x0, _, hx0⟩, _⟩ ⟨U, hU, hcov⟩
      have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)
      obtain ⟨y, hy, _⟩ := hcov x0 (by omega)
      rw [hU0] at hy
      exact Finset.notMem_empty y hy
  · let p : Fin q → (Fin t → C) → ℤ := fun i x => (cntWrap (mkGraph (probeRel ht i)) x : ℤ)
    refine ⟨p, T_set ht, fun σ x => T_set_inv ht σ x, ?_, ?_, ?_⟩
    · intro i
      refine ⟨0, mkGraph (probeRel ht i), fun x => ⟨rfl, ?_⟩⟩
      dsimp only [p]
      rw [cnt_probe ht i x]
      split_ifs <;> simp
    · let k := Fintype.card (TagH q)
      let tag : TagH q ≃ Fin k := Fintype.equivFin (TagH q)
      let trans : Fin t ⊕ TagH q ≃ Fin t ⊕ Fin k := Equiv.sumCongr (Equiv.refl _) tag
      let G := mkGraph (allT_Rel ht)
      let H : SimpleGraph (Fin t ⊕ Fin k) := SimpleGraph.comap trans.symm (mkGraph (hOrRel ht))
      have hcntH : ∀ x, cntWrap H x = count (fun y : TagH q → C => Proper (mkGraph (hOrRel ht)) (Sum.elim x y)) := by
        intro x
        unfold cntWrap
        let e : (TagH q → C) ≃ (Fin k → C) := Equiv.arrowCongr tag (Equiv.refl C)
        symm
        apply count_congr e
        intro y
        have eval (z : Fin t ⊕ TagH q) : Sum.elim x (e y) (trans z) = Sum.elim x y z := by
          cases z with
          | inl v => rfl
          | inr w => simp [trans, e]
        constructor
        · intro h u v hadj
          obtain ⟨u', rfl⟩ := trans.surjective u
          obtain ⟨v', rfl⟩ := trans.surjective v
          rw [eval, eval]
          exact h _ _ (by simpa [H] using hadj)
        · intro h u v hadj
          rw [← eval, ← eval]
          exact h _ _ (by simpa [H] using hadj)
      refine ⟨0, k, G, H, ?_, ?_, ?_⟩
      · intro i
        let vq_i : Fin t := ⟨3 + i.val, by omega⟩
        let a : Fin t := ⟨0, by omega⟩
        let b : Fin t := ⟨1, by omega⟩
        let c : Fin t := ⟨2, by omega⟩
        let flip : (Fin t → C) → (Fin t → C) := fun x v =>
          if v = vq_i then (if x vq_i = x a then x b else if x vq_i = x b then x a else x vq_i)
          else x v
        have hne_a : a ≠ vq_i := by
          intro heq; have := congrArg Fin.val heq; dsimp [a, vq_i] at this; omega
        have hne_b : b ≠ vq_i := by
          intro heq; have := congrArg Fin.val heq; dsimp [b, vq_i] at this; omega
        have hne_c : c ≠ vq_i := by
          intro heq; have := congrArg Fin.val heq; dsimp [c, vq_i] at this; omega
        have hflip_inv : ∀ x, flip (flip x) = x := by
          intro x
          funext v
          by_cases hv : v = vq_i
          · subst hv
            dsimp [flip]
            simp only [ite_true, hne_a, ite_false, hne_b]
            by_cases h1 : x vq_i = x a
            · by_cases hba : x b = x a <;> simp [h1, hba]
            · by_cases h2 : x vq_i = x b <;> simp [h1, h2]
          · simp [flip, hv]
        have hmatch : ∀ x, (cntWrap G x : ℤ) * p i x =
            (cntWrap H (flip x) : ℤ) * p i (flip x) := by
          intro x
          have hG := cnt_allT ht x
          have hH := hcntH (flip x)
          rw [cnt_hOr ht hq (flip x)] at hH
          dsimp only [p]
          rw [cnt_probe ht i x, cnt_probe ht i (flip x)]
          have hfa : flip x a = x a := by simp [flip, hne_a]
          have hfb : flip x b = x b := by simp [flip, hne_b]
          have hfc : flip x c = x c := by simp [flip, hne_c]
          have hfq : ∀ j : Fin q, j ≠ i → flip x ⟨3 + j.val, by omega⟩ = x ⟨3 + j.val, by omega⟩ := by
            intro j hj
            have hne : (⟨3 + j.val, by omega⟩ : Fin t) ≠ vq_i := by
              intro heq; apply hj; exact Fin.ext (by have := congrArg Fin.val heq; dsimp [vq_i] at this; omega)
            simp [flip, hne]
          by_cases hxT : T_set ht x
          · rw [hG, ite_eq_left hxT]
            rcases hxT with ⟨hab, hbc, hac, hj⟩
            have hpi : x a ≠ x b ∧ x b ≠ x c ∧ x a ≠ x c ∧
                ∀ j : Fin q, j ≠ i → x ⟨3 + j.val, by omega⟩ = x a :=
              ⟨hab, hbc, hac, fun j _ => hj j⟩
            rw [ite_eq_left hpi]
            have hxi : x vq_i = x a := hj i
            have hfv : flip x vq_i = x b := by dsimp [flip]; simp [hxi]
            have hH1 : (flip x a ≠ flip x b ∧ flip x b ≠ flip x c ∧ flip x a ≠ flip x c ∧
                (∀ j : Fin q, flip x ⟨3 + j.val, by omega⟩ ≠ flip x c) ∧
                ∃ j : Fin q, flip x ⟨3 + j.val, by omega⟩ = flip x b) := by
              refine ⟨by rw [hfa, hfb]; exact hab, by rw [hfb, hfc]; exact hbc,
                by rw [hfa, hfc]; exact hac, fun j => ?_, ⟨i, ?_⟩⟩
              · by_cases hji : j = i
                · subst hji; change flip x vq_i ≠ flip x c; rw [hfv, hfc]; exact hbc
                · rw [hfq j hji, hfc, hj j]; exact hac
              · change flip x vq_i = flip x b; rw [hfv, hfb]
            rw [hH, ite_eq_left hH1]
            have hpi2 : flip x a ≠ flip x b ∧ flip x b ≠ flip x c ∧ flip x a ≠ flip x c ∧
                ∀ j : Fin q, j ≠ i → flip x ⟨3 + j.val, by omega⟩ = flip x a := by
              refine ⟨by rw [hfa, hfb]; exact hab, by rw [hfb, hfc]; exact hbc,
                by rw [hfa, hfc]; exact hac, fun j hji => ?_⟩
              rw [hfq j hji, hfa, hj j]
            rw [ite_eq_left hpi2]
          · rw [hG, ite_eq_right hxT]
            have hzero : ¬ ((flip x a ≠ flip x b ∧ flip x b ≠ flip x c ∧ flip x a ≠ flip x c ∧
                (∀ j : Fin q, flip x ⟨3 + j.val, by omega⟩ ≠ flip x c) ∧
                ∃ j : Fin q, flip x ⟨3 + j.val, by omega⟩ = flip x b) ∧
                (flip x a ≠ flip x b ∧ flip x b ≠ flip x c ∧ flip x a ≠ flip x c ∧
                ∀ j : Fin q, j ≠ i → flip x ⟨3 + j.val, by omega⟩ = flip x a)) := by
              rintro ⟨⟨hab, hbc, hac, _, ⟨j0, hj0⟩⟩, ⟨_, _, _, hja⟩⟩
              rw [hfa, hfb] at hab; rw [hfb, hfc] at hbc; rw [hfa, hfc] at hac
              apply hxT
              refine ⟨hab, hbc, hac, fun j => ?_⟩
              by_cases hji : j = i
              · rw [hji]
                have hfv_b : flip x vq_i = x b := by
                  have hne_j : ∀ j' : Fin q, j' ≠ i → flip x ⟨3 + j'.val, by omega⟩ ≠ flip x b := by
                    intro j' hj'
                    rw [hja j' hj', hfa, hfb]
                    exact hab
                  by_cases heq : j0 = i
                  · rw [heq] at hj0; simpa [hfb] using hj0
                  · exact absurd hj0 (hne_j j0 heq)
                dsimp [flip] at hfv_b
                rw [ite_eq_left rfl] at hfv_b
                by_cases hxa : x vq_i = x a
                · exact hxa
                · by_cases hxb : x vq_i = x b
                  · rw [ite_eq_right hxa, ite_eq_left hxb] at hfv_b
                    exact absurd hfv_b hab
                  · rw [ite_eq_right hxa, ite_eq_right hxb] at hfv_b
                    exact absurd hfv_b hxb
              · have h1 := hja j hji
                rw [hfq j hji, hfa] at h1
                exact h1
            by_cases h1 : flip x a ≠ flip x b ∧ flip x b ≠ flip x c ∧ flip x a ≠ flip x c ∧
                (∀ j : Fin q, flip x ⟨3 + j.val, by omega⟩ ≠ flip x c) ∧
                ∃ j : Fin q, flip x ⟨3 + j.val, by omega⟩ = flip x b
            · have h2 : ¬ (flip x a ≠ flip x b ∧ flip x b ≠ flip x c ∧ flip x a ≠ flip x c ∧
                  ∀ j : Fin q, j ≠ i → flip x ⟨3 + j.val, by omega⟩ = flip x a) :=
                fun h2 => hzero ⟨h1, h2⟩
              rw [hH, ite_eq_left h1, ite_eq_right h2]
              simp
            · rw [hH, ite_eq_right h1]
              simp
        calc Finset.univ.sum (fun x => (cntWrap G x : ℤ) * p i x)
            = Finset.univ.sum (fun x => (cntWrap H (flip x) : ℤ) * p i (flip x)) :=
                Finset.sum_congr rfl (fun x _ => hmatch x)
          _ = Finset.univ.sum (fun y => (cntWrap H y : ℤ) * p i y) :=
                Fintype.sum_bijective flip ⟨fun x y h => by simpa [hflip_inv] using congrArg flip h,
                  fun y => ⟨flip y, hflip_inv y⟩⟩ _ _ (fun _ => rfl)
      · let x0 : Fin t → C := fun v => if v.val = 1 then 1 else if v.val = 2 then 2 else 0
        have hx0 : T_set ht x0 := by
          refine ⟨by simp [x0], by simp [x0], by simp [x0], fun j => ?_⟩
          have hne1 : 3 + j.val ≠ 1 := by omega
          have hne2 : 3 + j.val ≠ 2 := by omega
          simp [x0, hne1, hne2]
        refine ⟨x0, hx0, ?_⟩
        rw [cnt_allT ht x0, ite_eq_left hx0]
        omega
      · intro x hx
        rw [hcntH x, cnt_hOr ht hq x]
        rw [ite_eq_right]
        rintro ⟨hab, _, _, _, ⟨j, hj⟩⟩
        exact hab (hj.symm.trans (hx.2.2.2 j)).symm
    · rintro h k G H ⟨hsum, ⟨x0, hx0T, hx0pos⟩, hH0⟩ ⟨U, hU, hcov⟩
      let UT := U.filter (T_set ht)
      let UN := U.filter (fun y => ¬ T_set ht y)
      have hUT_ne : UT.Nonempty := by
        obtain ⟨y0, hy0, σ, hy0x⟩ := hcov x0 (by omega)
        refine ⟨y0, Finset.mem_filter.mpr ⟨hy0, (T_set_inv ht σ y0).mp (hy0x.symm ▸ hx0T)⟩⟩
      have hdisj : Disjoint UT UN := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hUN_lt : UN.card < q := by
        have hpart : UT.card + UN.card = U.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext y; simp only [UT, UN, Finset.mem_union, Finset.mem_filter]; tauto
        have h1 : 1 ≤ UT.card := Finset.Nonempty.card_pos hUT_ne
        omega
      have hp_le1 : ∀ y ∈ UN, (Finset.univ.filter (fun i : Fin q => p i y = 1)).card ≤ 1 := by
        intro y hy
        apply Finset.card_le_one.mpr
        intro i hi j hj
        rw [Finset.mem_filter] at hi hj
        by_contra hij
        dsimp only [p] at hi hj
        rw [cnt_probe ht i y] at hi
        rw [cnt_probe ht j y] at hj
        have hpi : y ⟨0, by omega⟩ ≠ y ⟨1, by omega⟩ ∧ y ⟨1, by omega⟩ ≠ y ⟨2, by omega⟩ ∧
            y ⟨0, by omega⟩ ≠ y ⟨2, by omega⟩ ∧
            ∀ r : Fin q, r ≠ i → y ⟨3 + r.val, by omega⟩ = y ⟨0, by omega⟩ := by
          by_contra hc; rw [ite_eq_right hc] at hi; exact absurd hi.2 (by decide)
        have hpj : y ⟨0, by omega⟩ ≠ y ⟨1, by omega⟩ ∧ y ⟨1, by omega⟩ ≠ y ⟨2, by omega⟩ ∧
            y ⟨0, by omega⟩ ≠ y ⟨2, by omega⟩ ∧
            ∀ r : Fin q, r ≠ j → y ⟨3 + r.val, by omega⟩ = y ⟨0, by omega⟩ := by
          by_contra hc; rw [ite_eq_right hc] at hj; exact absurd hj.2 (by decide)
        have hyT : T_set ht y := by
          refine ⟨hpi.1, hpi.2.1, hpi.2.2.1, fun r => ?_⟩
          by_cases hri : r = i
          · rw [hri]; exact hpj.2.2.2 i hij
          · exact hpi.2.2.2 r hri
        exact (Finset.mem_filter.mp hy).2 hyT
      let hit : Finset (Fin q) := UN.biUnion (fun y => Finset.univ.filter (fun i : Fin q => p i y = 1))
      have hhit_lt : hit.card < (Finset.univ : Finset (Fin q)).card := by
        have hle : hit.card ≤ ∑ y ∈ UN, (Finset.univ.filter (fun i : Fin q => p i y = 1)).card :=
          Finset.card_biUnion_le
        have hle2 : (∑ y ∈ UN, (Finset.univ.filter (fun i : Fin q => p i y = 1)).card) ≤ UN.card := by
          calc _ ≤ ∑ _ ∈ UN, 1 := Finset.sum_le_sum (fun y hy => hp_le1 y hy)
            _ = UN.card := by simp
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hex_i0 : ∃ i0 : Fin q, i0 ∉ hit := by
        by_contra hnone
        push Not at hnone
        have hsub : (Finset.univ : Finset (Fin q)) ⊆ hit := fun r _ => hnone r
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨i0, hi0⟩ := hex_i0
      have hp_inv : ∀ (σ : Equiv.Perm C) (x : Fin t → C), p i0 (fun v => σ (x v)) = p i0 x := fun σ x => by
        dsimp only [p]; rw [cntWrap_rename]
      have hpi0_zero : ∀ y ∈ UN, p i0 y = 0 := by
        intro y hy
        dsimp only [p]
        rw [cnt_probe ht i0 y]
        split_ifs with h
        · exfalso; apply hi0
          rw [Finset.mem_biUnion]
          refine ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          dsimp only [p]; rw [cnt_probe ht i0 y, ite_eq_left h]; rfl
        · rfl
      have hterm : ∀ x : Fin t → C,
          (cntWrap G x : ℤ) * p i0 x - (cntWrap H x : ℤ) * p i0 x =
            if T_set ht x then (cntWrap G x : ℤ) else 0 := by
        intro x
        by_cases hxT : T_set ht x
        · rw [ite_eq_left hxT, hH0 x hxT]
          have hp1 : p i0 x = 1 := by
            dsimp only [p]; rw [cnt_probe ht i0 x]
            rw [ite_eq_left ⟨hxT.1, hxT.2.1, hxT.2.2.1, fun j _ => hxT.2.2.2 j⟩]
            rfl
          simp [hp1]
        · rw [ite_eq_right hxT]
          by_cases hpos : 0 < cntWrap G x + cntWrap H x
          · obtain ⟨y, hy, σ, hyx⟩ := hcov x hpos
            have hyNT : ¬ T_set ht y := fun hT => hxT (hyx ▸ (T_set_inv ht σ y).mpr hT)
            have hp0 : p i0 x = 0 := by
              rw [← hyx, hp_inv σ y, hpi0_zero y (Finset.mem_filter.mpr ⟨hy, hyNT⟩)]
            simp [hp0]
          · have hG0 : cntWrap G x = 0 := by omega
            have hH0' : cntWrap H x = 0 := by omega
            simp [hG0, hH0']
      have hdiff : Finset.univ.sum (fun x => (cntWrap G x : ℤ) * p i0 x - (cntWrap H x : ℤ) * p i0 x) = 0 := by
        rw [Finset.sum_sub_distrib, hsum i0, sub_self]
      have hpos_sum : 0 < Finset.univ.sum (fun x => (cntWrap G x : ℤ) * p i0 x - (cntWrap H x : ℤ) * p i0 x) := by
        have hrewrite : Finset.univ.sum (fun x => (cntWrap G x : ℤ) * p i0 x - (cntWrap H x : ℤ) * p i0 x) =
            Finset.univ.sum (fun x => if T_set ht x then (cntWrap G x : ℤ) else 0) :=
          Finset.sum_congr rfl (fun x _ => hterm x)
        rw [hrewrite]
        have hle_term : (cntWrap G x0 : ℤ) ≤
            Finset.univ.sum (fun x => if T_set ht x then (cntWrap G x : ℤ) else 0) := by
          have hsingle : (if T_set ht x0 then (cntWrap G x0 : ℤ) else 0) ≤
              Finset.univ.sum (fun x => if T_set ht x then (cntWrap G x : ℤ) else 0) :=
            Finset.single_le_sum (f := fun x => if T_set ht x then (cntWrap G x : ℤ) else 0)
              (fun x _ => by split_ifs <;> omega) (Finset.mem_univ x0)
          rwa [ite_eq_left hx0T] at hsingle
        omega
      omega


theorem count_split_by {A B : Type} [Fintype A] [Fintype B] (P : A → Prop) (f : A → B) :
    count P = ∑ b : B, count (fun a => P a ∧ f a = b) := by
  classical
  rw [← count_split (fun b a => P a ∧ f a = b)]
  let e : (solutions P : Type) ≃ (solutions (fun x : B × A => P x.2 ∧ f x.2 = x.1) : Type) :=
    { toFun := fun a => ⟨(f a.val, a.val), (mem_solutions _ _).mpr ⟨(mem_solutions _ _).mp a.property, rfl⟩⟩
      invFun := fun x => ⟨x.val.2, (mem_solutions _ _).mpr ((mem_solutions _ _).mp x.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun x => by
        have h := ((mem_solutions _ _).mp x.property).2
        ext <;> simp [h] }
  simpa only [count, Fintype.card_coe] using Fintype.card_congr e

theorem multTail_count (B : ℕ) : ∀ (z : ℕ), z < 2 ^ B → ∀ (c0 : C), c0 ≠ 2 →
    count (fun p : (Fin (B + 1) → C) × (Fin B → Fin 2 → C) =>
      p.1 0 = c0 ∧ (∀ r, p.1 r ≠ 2) ∧ p.1 ⟨B, Nat.lt_succ_self B⟩ = 1 ∧
      ∀ r : Fin B, gStep (Nat.testBit z r.val) (p.1 r.castSucc) (p.1 r.succ) (p.2 r)) =
    if c0 = 1 then 1 else z := by
  induction B with
  | zero =>
    intro z hz c0 hc0
    have hz0 : z = 0 := by omega
    subst hz0
    by_cases h1 : c0 = 1
    · subst h1
      rw [ite_eq_left rfl]
      have hiff : ∀ p : (Fin 1 → C) × (Fin 0 → Fin 2 → C),
          (p.1 0 = 1 ∧ (∀ r, p.1 r ≠ 2) ∧ p.1 ⟨0, Nat.lt_succ_self 0⟩ = 1 ∧
            ∀ r : Fin 0, gStep (Nat.testBit 0 r.val) (p.1 r.castSucc) (p.1 r.succ) (p.2 r)) ↔
          p = (fun _ => 1, fun r => Fin.elim0 r) := by
        intro p
        constructor
        · rintro ⟨hp0, _, _, _⟩
          ext x
          · have : x = 0 := Fin.ext (by omega); rw [this, hp0]
          · exact Fin.elim0 x
        · rintro rfl
          refine ⟨rfl, fun _ => by simp, rfl, fun r => Fin.elim0 r⟩
      rw [count_iff hiff]
      exact count_singleton _
    · rw [ite_eq_right h1]
      apply count_zero
      rintro p ⟨hp0, _, hlast, _⟩
      have heq : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
      rw [heq, hp0] at hlast
      exact h1 hlast
  | succ B ih =>
    intro z hz c0 hc0
    rw [count_split_by (f := fun p => p.1 1)]
    let eSplit : ((Fin (B + 2) → C) × (Fin (B + 1) → Fin 2 → C)) ≃
        C × (((Fin (B + 1) → C) × (Fin B → Fin 2 → C)) × (Fin 2 → C)) :=
      { toFun := fun p => (p.1 0, ((fun r => p.1 r.succ, fun r => p.2 r.succ), p.2 0))
        invFun := fun q =>
          (fun r => Fin.cases q.1 q.2.1.1 r, fun r => Fin.cases q.2.2 q.2.1.2 r)
        left_inv := fun p => by
          ext r
          · cases r using Fin.cases <;> rfl
          · cases r using Fin.cases <;> rfl
        right_inv := fun q => by
          rcases q with ⟨c, ⟨f, g⟩, a⟩
          ext <;> rfl }
    have hbit_succ : ∀ r : Fin B, Nat.testBit z r.succ.val = Nat.testBit (z / 2) r.val := by
      intro r
      rw [Fin.val_succ, Nat.testBit_succ]
    have hterm : ∀ c1 : C,
        count (fun p : (Fin (B + 2) → C) × (Fin (B + 1) → Fin 2 → C) =>
          (p.1 0 = c0 ∧ (∀ r, p.1 r ≠ 2) ∧ p.1 ⟨B + 1, Nat.lt_succ_self (B + 1)⟩ = 1 ∧
            ∀ r : Fin (B + 1), gStep (Nat.testBit z r.val) (p.1 r.castSucc) (p.1 r.succ) (p.2 r)) ∧
          p.1 1 = c1) =
        if c1 ≠ 2 then
          count (fun q1 : (Fin (B + 1) → C) × (Fin B → Fin 2 → C) =>
            q1.1 0 = c1 ∧ (∀ r, q1.1 r ≠ 2) ∧ q1.1 ⟨B, Nat.lt_succ_self B⟩ = 1 ∧
            ∀ r : Fin B, gStep (Nat.testBit (z / 2) r.val) (q1.1 r.castSucc) (q1.1 r.succ) (q1.2 r)) *
          count (gStep (Nat.testBit z 0) c0 c1)
        else 0 := by
      intro c1
      by_cases hc1 : c1 ≠ 2
      · rw [ite_eq_left hc1]
        have heq : count (fun p : (Fin (B + 2) → C) × (Fin (B + 1) → Fin 2 → C) =>
            (p.1 0 = c0 ∧ (∀ r, p.1 r ≠ 2) ∧ p.1 ⟨B + 1, Nat.lt_succ_self (B + 1)⟩ = 1 ∧
              ∀ r : Fin (B + 1), gStep (Nat.testBit z r.val) (p.1 r.castSucc) (p.1 r.succ) (p.2 r)) ∧
            p.1 1 = c1) =
          count (fun x : C × (((Fin (B + 1) → C) × (Fin B → Fin 2 → C)) × (Fin 2 → C)) =>
            x.1 = c0 ∧
            (x.2.1.1 0 = c1 ∧ (∀ r, x.2.1.1 r ≠ 2) ∧ x.2.1.1 ⟨B, Nat.lt_succ_self B⟩ = 1 ∧
              ∀ r : Fin B, gStep (Nat.testBit (z / 2) r.val) (x.2.1.1 r.castSucc) (x.2.1.1 r.succ) (x.2.1.2 r)) ∧
            gStep (Nat.testBit z 0) c0 c1 x.2.2) := by
          apply count_congr eSplit
          intro p
          constructor
          · rintro ⟨⟨hp0, hne2, hlast, hstep⟩, hp1⟩
            refine ⟨hp0, ⟨hp1, fun r => hne2 r.succ, hlast, fun r => ?_⟩, ?_⟩
            · have hs := hstep r.succ
              rw [Fin.castSucc_succ, Fin.val_succ, Nat.testBit_succ] at hs
              exact hs
            · have h0 := hstep 0
              simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_zero] at h0
              rw [hp0, hp1] at h0
              exact h0
          · rintro ⟨hp0, ⟨hp1, hne2s, hlast, hsteps⟩, hstep0⟩
            have hp0' : p.1 0 = c0 := hp0
            have hp1' : p.1 1 = c1 := hp1
            refine ⟨⟨hp0', fun r => ?_, hlast, fun r => ?_⟩, hp1'⟩
            · cases r using Fin.cases with
              | zero => rw [hp0']; exact hc0
              | succ r' => exact hne2s r'
            · cases r using Fin.cases with
              | zero =>
                change gStep (Nat.testBit z 0) (p.1 0) (p.1 1) (p.2 0)
                rw [hp0', hp1']; exact hstep0
              | succ r' =>
                have hs := hsteps r'
                change gStep (Nat.testBit (z / 2) r'.val) (p.1 r'.castSucc.succ) (p.1 r'.succ.succ) (p.2 r'.succ) at hs
                rw [Fin.castSucc_succ, Fin.val_succ, Nat.testBit_succ]
                exact hs
        rw [heq]
        rw [count_split (A := C) (B := ((Fin (B + 1) → C) × (Fin B → Fin 2 → C)) × (Fin 2 → C))
          (fun c x2 => c = c0 ∧
            (x2.1.1 0 = c1 ∧ (∀ r, x2.1.1 r ≠ 2) ∧ x2.1.1 ⟨B, Nat.lt_succ_self B⟩ = 1 ∧
              ∀ r : Fin B, gStep (Nat.testBit (z / 2) r.val) (x2.1.1 r.castSucc) (x2.1.1 r.succ) (x2.1.2 r)) ∧
            gStep (Nat.testBit z 0) c0 c1 x2.2)]
        rw [count_one c0 _ (fun i hi => count_zero (fun _ h => hi h.1))]
        rw [count_iff (q := fun x2 : ((Fin (B + 1) → C) × (Fin B → Fin 2 → C)) × (Fin 2 → C) =>
            (x2.1.1 0 = c1 ∧ (∀ r, x2.1.1 r ≠ 2) ∧ x2.1.1 ⟨B, Nat.lt_succ_self B⟩ = 1 ∧
              ∀ r : Fin B, gStep (Nat.testBit (z / 2) r.val) (x2.1.1 r.castSucc) (x2.1.1 r.succ) (x2.1.2 r)) ∧
            gStep (Nat.testBit z 0) c0 c1 x2.2) (fun _ => by simp)]
        exact count_prod (fun q1 : (Fin (B + 1) → C) × (Fin B → Fin 2 → C) =>
          q1.1 0 = c1 ∧ (∀ r, q1.1 r ≠ 2) ∧ q1.1 ⟨B, Nat.lt_succ_self B⟩ = 1 ∧
            ∀ r : Fin B, gStep (Nat.testBit (z / 2) r.val) (q1.1 r.castSucc) (q1.1 r.succ) (q1.2 r))
          (gStep (Nat.testBit z 0) c0 c1)
      · rw [ite_eq_right hc1]
        apply count_zero
        rintro p ⟨⟨_, hne2, _, _⟩, hp1⟩
        apply hc1
        rw [← hp1]
        exact hne2 1
    simp_rw [hterm, Fin.sum_univ_three]
    have hz' : z / 2 < 2 ^ B := by rw [Nat.pow_succ] at hz; omega
    have hih0 := ih (z / 2) hz' 0 (by decide)
    have hih1 := ih (z / 2) hz' 1 (by decide)
    simp only [Fin.isValue, ne_eq, ite_false, not_true_eq_false, add_zero]
    rw [hih0, hih1, gStep_count _ c0 0 hc0 (by decide), gStep_count _ c0 1 hc0 (by decide)]
    rcases (show c0 = 0 ∨ c0 = 1 by fin_cases c0 <;> simp_all) with rfl | rfl
    · have hmod : 2 * (z / 2) + (if Nat.testBit z 0 then 1 else 0) = z := by
        have hb : Nat.testBit z 0 = true ↔ z % 2 = 1 := by simp [Nat.testBit]
        by_cases hm : z % 2 = 1
        · have ht : Nat.testBit z 0 = true := hb.mpr hm
          simp [ht]; omega
        · have hf : Nat.testBit z 0 = false := by
            cases h : Nat.testBit z 0
            · rfl
            · exact absurd (hb.mp h) hm
          simp [hf]; omega
      simp only [Fin.isValue, zero_ne_one, ↓reduceIte, and_self, one_ne_zero, and_false,
        one_mul, mul_comm (z / 2) 2]
      exact hmod
    · simp

theorem multOK_count (B z : ℕ) (hz : z < 2 ^ B) (act : C) (ha : act ≠ 2) :
    count (fun p : (Fin (B + 1) → C) × (Fin B → Fin 2 → C) =>
      (∀ r, p.1 r ≠ 2) ∧ p.1 0 ≠ act ∧ p.1 ⟨B, Nat.lt_succ_self B⟩ = 1 ∧
      ∀ r : Fin B, gStep (Nat.testBit z r.val) (p.1 r.castSucc) (p.1 r.succ) (p.2 r)) =
    if act = 0 then 1 else z := by
  rw [count_split_by (f := fun p => p.1 0)]
  have hc : ∀ c0 : C,
      count (fun p : (Fin (B + 1) → C) × (Fin B → Fin 2 → C) =>
        ((∀ r, p.1 r ≠ 2) ∧ p.1 0 ≠ act ∧ p.1 ⟨B, Nat.lt_succ_self B⟩ = 1 ∧
          ∀ r : Fin B, gStep (Nat.testBit z r.val) (p.1 r.castSucc) (p.1 r.succ) (p.2 r)) ∧
        p.1 0 = c0) =
      if c0 ≠ 2 ∧ c0 ≠ act then
        count (fun p : (Fin (B + 1) → C) × (Fin B → Fin 2 → C) =>
          p.1 0 = c0 ∧ (∀ r, p.1 r ≠ 2) ∧ p.1 ⟨B, Nat.lt_succ_self B⟩ = 1 ∧
          ∀ r : Fin B, gStep (Nat.testBit z r.val) (p.1 r.castSucc) (p.1 r.succ) (p.2 r))
      else 0 := by
    intro c0
    by_cases h : c0 ≠ 2 ∧ c0 ≠ act
    · rw [ite_eq_left h]
      apply count_iff
      intro p
      constructor
      · rintro ⟨⟨hne, hna, hl, hs⟩, hp0⟩; exact ⟨hp0, hne, hl, hs⟩
      · rintro ⟨hp0, hne, hl, hs⟩; refine ⟨⟨hne, ?_, hl, hs⟩, hp0⟩; rw [hp0]; exact h.2
    · rw [ite_eq_right h]
      apply count_zero
      rintro p ⟨⟨hne, hna, _, _⟩, hp0⟩
      apply h
      rw [← hp0]
      exact ⟨hne 0, hna⟩
  simp_rw [hc, Fin.sum_univ_three]
  rcases (show act = 0 ∨ act = 1 by fin_cases act <;> simp_all) with rfl | rfl
  · simp [multTail_count B z hz 1 (by decide)]
  · simp [multTail_count B z hz 0 (by decide)]


def canonS (m1 : ℕ) (j0 : Fin m1) (r : Fin (m1 + 1)) : C :=
  if r.val ≤ j0.val then 0 else 1

theorem canonS_ne2 (m1 : ℕ) (j0 : Fin m1) (r : Fin (m1 + 1)) : canonS m1 j0 r ≠ 2 := by
  unfold canonS; split_ifs <;> (intro h; cases h)

theorem canonS_zero (m1 : ℕ) (j0 : Fin m1) : canonS m1 j0 0 = 0 := by
  unfold canonS; simp

theorem canonS_last (m1 : ℕ) (j0 : Fin m1) :
    canonS m1 j0 ⟨m1, Nat.lt_succ_self m1⟩ = 1 := by
  unfold canonS
  have h : ¬ m1 ≤ j0.val := by omega
  simp [h]

theorem trans_chain_unique {m1 : ℕ} (_hm1 : 0 < m1) (s : Fin (m1 + 1) → C)
    (hne2 : ∀ r, s r ≠ 2) (hz : s 0 = 0) (hlast : s ⟨m1, Nat.lt_succ_self m1⟩ = 1)
    (hstep : ∀ j : Fin m1, ∃ act : C, act ≠ 2 ∧
      ¬ (s j.castSucc = 1 ∧ act = 1) ∧ (s j.succ = 1 ↔ s j.castSucc = 1 ∨ act = 1)) :
    ∃! j0 : Fin m1, s = canonS m1 j0 := by
  classical
  have hmono : ∀ a b : ℕ, a ≤ b → ∀ (ha : a < m1 + 1) (hb : b < m1 + 1),
      s ⟨a, ha⟩ = 1 → s ⟨b, hb⟩ = 1 := by
    intro a b hab
    induction hab with
    | refl => intro _ _ h; exact h
    | @step k hle ih =>
      intro ha hk hs
      have hk0 : k < m1 := by omega
      let j : Fin m1 := ⟨k, hk0⟩
      obtain ⟨act, _, _, hst⟩ := hstep j
      exact hst.mpr (Or.inl (ih ha (by omega) hs))
  let S : Finset (Fin (m1 + 1)) := Finset.univ.filter (fun r => s r = 1)
  have hSne : S.Nonempty := ⟨⟨m1, Nat.lt_succ_self m1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩⟩
  let r0 := S.min' hSne
  have hr0_mem : r0 ∈ S := Finset.min'_mem S hSne
  have hr0_val : s r0 = 1 := (Finset.mem_filter.mp hr0_mem).2
  have hr0_pos : 0 < r0.val := by
    by_contra h0
    have hz0 : r0 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hz0, hz] at hr0_val
    exact absurd hr0_val (by decide)
  let j0 : Fin m1 := ⟨r0.val - 1, by omega⟩
  have hs_eq : s = canonS m1 j0 := by
    funext r
    unfold canonS
    by_cases hle : r.val ≤ j0.val
    · rw [ite_eq_left hle]
      have hr_not : r ∉ S := by
        intro hrS
        have hmin := Finset.min'_le S r hrS
        change r0.val ≤ r.val at hmin
        dsimp [j0] at hle
        omega
      have hne1 : s r ≠ 1 := fun h => hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hne2' := hne2 r
      have h012 : s r = 0 ∨ s r = 1 ∨ s r = 2 := by
        obtain ⟨v, hv⟩ := s r; interval_cases v <;> simp
      rcases h012 with h0 | h1 | h2
      · exact h0
      · exact absurd h1 hne1
      · exact absurd h2 hne2'
    · rw [ite_eq_right hle]
      have hr0_le : r0.val ≤ r.val := by dsimp [j0] at hle; omega
      exact hmono r0.val r.val hr0_le r0.isLt r.isLt hr0_val
  refine ⟨j0, hs_eq, fun j1 hj1 => ?_⟩
  rw [hs_eq] at hj1
  by_contra hne
  have hval : j0.val < j1.val ∨ j1.val < j0.val := Nat.lt_or_gt.mp (Fin.val_ne_iff.mpr (Ne.symm hne))
  rcases hval with hlt | hlt
  · have h1 := congrFun hj1 ⟨j0.val + 1, by omega⟩
    simp only [canonS] at h1
    have hA : ¬ (j0.val + 1 ≤ j0.val) := by omega
    have hB : j0.val + 1 ≤ j1.val := by omega
    simp [hA, hB] at h1
  · have h1 := congrFun hj1 ⟨j1.val + 1, by omega⟩
    simp only [canonS] at h1
    have hA : j1.val + 1 ≤ j0.val := by omega
    have hB : ¬ (j1.val + 1 ≤ j1.val) := by omega
    simp [hA, hB] at h1

abbrev BranchTag (t bits : ℕ) :=
  Unit ⊕ Fin 3 ⊕ Fin 3 ⊕ (Fin 4 × Fin 3) ⊕ (Fin t × Fin 3) ⊕ Fin (bits + 1) ⊕ (Fin bits × Fin 2)

abbrev Tag (m1 t bits : ℕ) :=
  Fin 3 ⊕ Fin 4 ⊕ Fin (m1 + 1) ⊕ (Fin m1 × BranchTag t bits)

abbrev Vtx (m1 t bits : ℕ) := Fin t ⊕ Tag m1 t bits

def btAct {t bits : ℕ} : BranchTag t bits := .inl ()
def btNand {t bits : ℕ} (i : Fin 3) : BranchTag t bits := .inr (.inl i)
def btOr {t bits : ℕ} (i : Fin 3) : BranchTag t bits := .inr (.inr (.inl i))
def btPin {t bits : ℕ} (k : Fin 4) (i : Fin 3) : BranchTag t bits := .inr (.inr (.inr (.inl (k, i))))
def btWord {t bits : ℕ} (u : Fin t) (i : Fin 3) : BranchTag t bits := .inr (.inr (.inr (.inr (.inl (u, i)))))
def btCarry {t bits : ℕ} (r : Fin (bits + 1)) : BranchTag t bits := .inr (.inr (.inr (.inr (.inr (.inl r)))))
def btMult {t bits : ℕ} (r : Fin bits) (i : Fin 2) : BranchTag t bits := .inr (.inr (.inr (.inr (.inr (.inr (r, i))))))

def tG {m1 t bits : ℕ} (a : Fin 3) : Tag m1 t bits := .inl a
def tP {m1 t bits : ℕ} (k : Fin 4) : Tag m1 t bits := .inr (.inl k)
def tS {m1 t bits : ℕ} (r : Fin (m1 + 1)) : Tag m1 t bits := .inr (.inr (.inl r))
def tBr {m1 t bits : ℕ} (j : Fin m1) (bt : BranchTag t bits) : Tag m1 t bits := .inr (.inr (.inr (j, bt)))

def vIn {m1 t bits : ℕ} (u : Fin t) : Vtx m1 t bits := .inl u
def vG {m1 t bits : ℕ} (a : Fin 3) : Vtx m1 t bits := .inr (tG a)
def vP {m1 t bits : ℕ} (k : Fin 4) : Vtx m1 t bits := .inr (tP k)
def vS {m1 t bits : ℕ} (r : Fin (m1 + 1)) : Vtx m1 t bits := .inr (tS r)
def vAct {m1 t bits : ℕ} (j : Fin m1) : Vtx m1 t bits := .inr (tBr j btAct)
def vNand {m1 t bits : ℕ} (j : Fin m1) (i : Fin 3) : Vtx m1 t bits := .inr (tBr j (btNand i))
def vOr {m1 t bits : ℕ} (j : Fin m1) (i : Fin 3) : Vtx m1 t bits := .inr (tBr j (btOr i))
def vPin {m1 t bits : ℕ} (j : Fin m1) (k : Fin 4) (i : Fin 3) : Vtx m1 t bits := .inr (tBr j (btPin k i))
def vWord {m1 t bits : ℕ} (j : Fin m1) (u : Fin t) (i : Fin 3) : Vtx m1 t bits := .inr (tBr j (btWord u i))
def vCarry {m1 t bits : ℕ} (j : Fin m1) (r : Fin (bits + 1)) : Vtx m1 t bits := .inr (tBr j (btCarry r))
def vMult {m1 t bits : ℕ} (j : Fin m1) (r : Fin bits) (i : Fin 2) : Vtx m1 t bits := .inr (tBr j (btMult r i))

def condEqEdges {α : Type} (g0 g1 g2 act u : α) (aux : Fin 3 → α) (target : C) (a b : α) : Prop :=
  if target = 0 then
    (a = g1 ∧ b = aux 0) ∨ (a = u ∧ b = aux 0) ∨
    (a = g0 ∧ b = aux 1) ∨ (a = u ∧ b = aux 1) ∨ (a = aux 0 ∧ b = aux 1) ∨
    (a = g2 ∧ b = aux 2) ∨ (a = act ∧ b = aux 2) ∨ (a = aux 0 ∧ b = aux 2)
  else if target = 1 then
    (a = g0 ∧ b = aux 0) ∨ (a = act ∧ b = aux 0) ∨ (a = u ∧ b = aux 0) ∨
    (a = g1 ∧ b = aux 1) ∨ (a = u ∧ b = aux 1) ∨ (a = aux 0 ∧ b = aux 1) ∨
    (a = g0 ∧ b = aux 2) ∨ (a = g1 ∧ b = aux 2)
  else
    (a = g0 ∧ b = aux 0) ∨ (a = u ∧ b = aux 0) ∨
    (a = g2 ∧ b = aux 1) ∨ (a = u ∧ b = aux 1) ∨ (a = aux 0 ∧ b = aux 1) ∨
    (a = g0 ∧ b = aux 2) ∨ (a = act ∧ b = aux 2) ∨ (a = aux 0 ∧ b = aux 2)

def orEdges {α : Type} (g0 g1 _g2 s0 act s1 : α) (aux : Fin 3 → α) (a b : α) : Prop :=
  (a = g1 ∧ b = aux 0) ∨ (a = s0 ∧ b = aux 0) ∨ (a = s1 ∧ b = aux 0) ∨
  (a = act ∧ b = aux 1) ∨ (a = s1 ∧ b = aux 1) ∨ (a = aux 0 ∧ b = aux 1) ∨
  (a = g0 ∧ b = aux 2) ∨ (a = s0 ∧ b = aux 2) ∨ (a = aux 0 ∧ b = aux 2)

def nandEdges {α : Type} (g0 g2 s0 act : α) (aux : Fin 3 → α) (a b : α) : Prop :=
  (a = g0 ∧ b = aux 0) ∨ (a = act ∧ b = aux 0) ∨
  (a = g2 ∧ b = aux 1) ∨ (a = s0 ∧ b = aux 1) ∨ (a = aux 0 ∧ b = aux 1) ∨
  (a = g0 ∧ b = aux 2) ∨ (a = s0 ∧ b = aux 2) ∨ (a = aux 0 ∧ b = aux 2)

def stepEdges {α : Type} (g0 g2 c0 c1 : α) (aux : Fin 2 → α) (bit : Bool) (a b : α) : Prop :=
  if bit then
    (a = c0 ∧ b = aux 0) ∨ (a = c1 ∧ b = aux 0) ∨
    (a = g0 ∧ b = aux 1) ∨ (a = c0 ∧ b = aux 1) ∨ (a = aux 0 ∧ b = aux 1)
  else
    (a = g2 ∧ b = aux 0) ∨ (a = c0 ∧ b = aux 0) ∨ (a = c1 ∧ b = aux 0) ∨
    (a = g0 ∧ b = aux 1) ∨ (a = c0 ∧ b = aux 1)

theorem condEqEdges_iff {α : Type} {g0 g1 g2 act u : α} {aux : Fin 3 → α} {target : C}
    (c : α → C) (h0 : c g0 = 0) (h1 : c g1 = 1) (h2 : c g2 = 2) :
    (∀ a b, condEqEdges g0 g1 g2 act u aux target a b → c a ≠ c b) ↔
    gCondEq target (c act) (c u) (fun i => c (aux i)) := by
  unfold condEqEdges gCondEq
  fin_cases target
  · simp only [Fin.isValue]
    constructor <;> intro h
    · refine ⟨?_, h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_,
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))), ?_,
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))),
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))⟩
      · have hx := h _ _ (Or.inl ⟨rfl, rfl⟩); rwa [h1] at hx
      · have hx := h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))); rwa [h0] at hx
      · have hx := h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))); rwa [h2] at hx
    · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp_all
  · simp only [Fin.isValue]
    constructor <;> intro h
    · refine ⟨?_, h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)), h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_,
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))), ?_, ?_⟩
      · have hx := h _ _ (Or.inl ⟨rfl, rfl⟩); rwa [h0] at hx
      · have hx := h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))); rwa [h1] at hx
      · have hx := h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))); rwa [h0] at hx
      · have hx := h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))); rwa [h1] at hx
    · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp_all
  · simp only [Fin.isValue]
    constructor <;> intro h
    · refine ⟨?_, h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_,
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))), ?_,
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))),
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))⟩
      · have hx := h _ _ (Or.inl ⟨rfl, rfl⟩); rwa [h0] at hx
      · have hx := h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))); rwa [h2] at hx
      · have hx := h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))); rwa [h0] at hx
    · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp_all

theorem orEdges_iff {α : Type} {g0 g1 g2 s0 act s1 : α} {aux : Fin 3 → α}
    (c : α → C) (h0 : c g0 = 0) (h1 : c g1 = 1) :
    (∀ a b, orEdges g0 g1 g2 s0 act s1 aux a b → c a ≠ c b) ↔
    gOR (c s0) (c act) (c s1) (fun i => c (aux i)) := by
  unfold orEdges gOR
  constructor <;> intro h
  · refine ⟨?_, h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)), h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))), ?_,
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))),
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))))⟩
    · have hx := h _ _ (Or.inl ⟨rfl, rfl⟩); rwa [h1] at hx
    · have hx := h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))); rwa [h0] at hx
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp_all

theorem nandEdges_iff {α : Type} {g0 g2 s0 act : α} {aux : Fin 3 → α}
    (c : α → C) (h0 : c g0 = 0) (h2 : c g2 = 2) :
    (∀ a b, nandEdges g0 g2 s0 act aux a b → c a ≠ c b) ↔
    gNAND (c s0) (c act) (fun i => c (aux i)) := by
  unfold nandEdges gNAND
  constructor <;> intro h
  · refine ⟨?_, h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_,
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))), ?_,
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))),
      h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))⟩
    · have hx := h _ _ (Or.inl ⟨rfl, rfl⟩); rwa [h0] at hx
    · have hx := h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))); rwa [h2] at hx
    · have hx := h _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))); rwa [h0] at hx
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp_all

theorem stepEdges_iff {α : Type} {g0 g2 c0 c1 : α} {aux : Fin 2 → α} {bit : Bool}
    (c : α → C) (h0 : c g0 = 0) (h2 : c g2 = 2) :
    (∀ a b, stepEdges g0 g2 c0 c1 aux bit a b → c a ≠ c b) ↔
    gStep bit (c c0) (c c1) (fun i => c (aux i)) := by
  unfold stepEdges gStep
  cases bit
  · simp only [Bool.false_eq_true, ite_false]
    constructor <;> intro h
    · refine ⟨?_, h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_,
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
      · have hx := h _ _ (Or.inl ⟨rfl, rfl⟩); rwa [h2] at hx
      · have hx := h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))); rwa [h0] at hx
    · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all
  · simp only [ite_true]
    constructor <;> intro h
    · refine ⟨h _ _ (Or.inl ⟨rfl, rfl⟩), h _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_,
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
        h _ _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
      · have hx := h _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))); rwa [h0] at hx
    · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp_all

def pinTarget (eps : Bool) (k : Fin 4) : C :=
  if eps then (if k = 1 then 1 else 0)
  else (if k = 3 then 1 else 0)

def g0Rel {m1 t bits : ℕ} (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool)
    (z_list : Fin m1 → ℕ) (a b : Vtx m1 t bits) : Prop :=
  (a = vG 0 ∧ b = vG 1) ∨ (a = vG 1 ∧ b = vG 2) ∨ (a = vG 0 ∧ b = vG 2) ∨
  (a = vS 0 ∧ b = vG 1) ∨ (a = vS 0 ∧ b = vG 2) ∨
  (a = vS ⟨m1, Nat.lt_succ_self m1⟩ ∧ b = vG 0) ∨
  (a = vS ⟨m1, Nat.lt_succ_self m1⟩ ∧ b = vG 2) ∨
  (∃ j : Fin m1,
    (a = vAct j ∧ b = vG 2) ∨
    (a = vS j.succ ∧ b = vG 2) ∨
    nandEdges (vG 0) (vG 2) (vS j.castSucc) (vAct j) (vNand j) a b ∨
    orEdges (vG 0) (vG 1) (vG 2) (vS j.castSucc) (vAct j) (vS j.succ) (vOr j) a b ∨
    (∃ k : Fin 4, condEqEdges (vG 0) (vG 1) (vG 2) (vAct j) (vP k) (vPin j k) (pinTarget (eps j) k) a b) ∨
    (∃ u : Fin t, condEqEdges (vG 0) (vG 1) (vG 2) (vAct j) (vIn u) (vWord j u) (x_list j u) a b) ∨
    (a = vCarry j 0 ∧ b = vAct j) ∨
    (a = vCarry j ⟨bits, Nat.lt_succ_self bits⟩ ∧ b = vG 0) ∨
    (∃ r : Fin (bits + 1), a = vCarry j r ∧ b = vG 2) ∨
    (∃ r : Fin bits, stepEdges (vG 0) (vG 2) (vCarry j r.castSucc) (vCarry j r.succ) (vMult j r)
      (Nat.testBit (z_list j) r.val) a b))

def gbRel {m1 t bits : ℕ} (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool)
    (z_list : Fin m1 → ℕ) (isH : Bool) (a b : Vtx m1 t bits) : Prop :=
  g0Rel x_list eps z_list a b ∨
  (if isH then (a = vP 2 ∧ b = vP 3) else (a = vP 0 ∧ b = vP 1))

theorem condEqEdges_ne {α : Type} {g0 g1 g2 act u : α} {aux : Fin 3 → α} {target : C}
    (hdisj : ∀ i, aux i ≠ g0 ∧ aux i ≠ g1 ∧ aux i ≠ g2 ∧ aux i ≠ act ∧ aux i ≠ u)
    (hinj : Function.Injective aux) {x : α} :
    ¬ condEqEdges g0 g1 g2 act u aux target x x := by
  intro h
  unfold condEqEdges at h
  split_ifs at h
  all_goals
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals rw [h1] at h2
    all_goals
      first
      | exact (hdisj _).1 h2.symm
      | exact (hdisj _).2.1 h2.symm
      | exact (hdisj _).2.2.1 h2.symm
      | exact (hdisj _).2.2.2.1 h2.symm
      | exact (hdisj _).2.2.2.2 h2.symm
      | exact absurd (hinj h2) (by decide)

theorem orEdges_ne {α : Type} {g0 g1 g2 s0 act s1 : α} {aux : Fin 3 → α}
    (hdisj : ∀ i, aux i ≠ g0 ∧ aux i ≠ g1 ∧ aux i ≠ g2 ∧ aux i ≠ s0 ∧ aux i ≠ act ∧ aux i ≠ s1)
    (hinj : Function.Injective aux) {x : α} :
    ¬ orEdges g0 g1 g2 s0 act s1 aux x x := by
  intro h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals rw [h1] at h2
  · exact (hdisj 0).2.1 h2.symm
  · exact (hdisj 0).2.2.2.1 h2.symm
  · exact (hdisj 0).2.2.2.2.2 h2.symm
  · exact (hdisj 1).2.2.2.2.1 h2.symm
  · exact (hdisj 1).2.2.2.2.2 h2.symm
  · exact absurd (hinj h2) (by decide)
  · exact (hdisj 2).1 h2.symm
  · exact (hdisj 2).2.2.2.1 h2.symm
  · exact absurd (hinj h2) (by decide)

theorem nandEdges_ne {α : Type} {g0 g2 s0 act : α} {aux : Fin 3 → α}
    (hdisj : ∀ i, aux i ≠ g0 ∧ aux i ≠ g2 ∧ aux i ≠ s0 ∧ aux i ≠ act)
    (hinj : Function.Injective aux) {x : α} :
    ¬ nandEdges g0 g2 s0 act aux x x := by
  intro h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals rw [h1] at h2
  · exact (hdisj 0).1 h2.symm
  · exact (hdisj 0).2.2.2 h2.symm
  · exact (hdisj 1).2.1 h2.symm
  · exact (hdisj 1).2.2.1 h2.symm
  · exact absurd (hinj h2) (by decide)
  · exact (hdisj 2).1 h2.symm
  · exact (hdisj 2).2.2.1 h2.symm
  · exact absurd (hinj h2) (by decide)

theorem stepEdges_ne {α : Type} {g0 g2 c0 c1 : α} {aux : Fin 2 → α} {bit : Bool}
    (hdisj : ∀ i, aux i ≠ g0 ∧ aux i ≠ g2 ∧ aux i ≠ c0 ∧ aux i ≠ c1)
    (hinj : Function.Injective aux) {x : α} :
    ¬ stepEdges g0 g2 c0 c1 aux bit x x := by
  intro h
  unfold stepEdges at h
  cases bit
  · simp only [Bool.false_eq_true, ite_false] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2
    · exact (hdisj 0).2.1 h2.symm
    · exact (hdisj 0).2.2.1 h2.symm
    · exact (hdisj 0).2.2.2 h2.symm
    · exact (hdisj 1).1 h2.symm
    · exact (hdisj 1).2.2.1 h2.symm
  · simp only [ite_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2
    · exact (hdisj 0).2.2.1 h2.symm
    · exact (hdisj 0).2.2.2 h2.symm
    · exact (hdisj 1).1 h2.symm
    · exact (hdisj 1).2.2.1 h2.symm
    · exact absurd (hinj h2) (by decide)

theorem gbRel_irrefl {m1 t bits : ℕ} (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool)
    (z_list : Fin m1 → ℕ) (isH : Bool) (x : Vtx m1 t bits) :
    ¬ gbRel x_list eps z_list isH x x := by
  intro h
  rcases h with h | h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨j, h⟩
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hn | ho | ⟨k, hpk⟩ | ⟨u, hwk⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨r, h1, h2⟩ | ⟨r, hsm⟩
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; cases h2
      · exact nandEdges_ne
          (fun i => ⟨(by intro e; cases e), (by intro e; cases e),
            (by intro e; cases e), (by intro e; cases e)⟩)
          (fun a b e => by cases e; rfl) hn
      · exact orEdges_ne
          (fun i => ⟨(by intro e; cases e), (by intro e; cases e),
            (by intro e; cases e), (by intro e; cases e),
            (by intro e; cases e), (by intro e; cases e)⟩)
          (fun a b e => by cases e; rfl) ho
      · exact condEqEdges_ne
          (fun i => ⟨(by intro e; cases e), (by intro e; cases e),
            (by intro e; cases e), (by intro e; cases e), (by intro e; cases e)⟩)
          (fun a b e => by cases e; rfl) hpk
      · exact condEqEdges_ne
          (fun i => ⟨(by intro e; cases e), (by intro e; cases e),
            (by intro e; cases e), (by intro e; cases e), (by intro e; cases e)⟩)
          (fun a b e => by cases e; rfl) hwk
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; cases h2
      · exact stepEdges_ne
          (fun i => ⟨(by intro e; cases e), (by intro e; cases e),
            (by intro e; cases e), (by intro e; cases e)⟩)
          (fun a b e => by cases e; rfl) hsm
  · cases isH
    · simp only [Bool.false_eq_true, ite_false] at h; rcases h with ⟨h1, h2⟩; rw [h1] at h2; cases h2
    · simp only [ite_true] at h; rcases h with ⟨h1, h2⟩; rw [h1] at h2; cases h2

abbrev BranchPriv (t bits : ℕ) :=
  C × (Fin 3 → C) × (Fin 3 → C) × (Fin 4 → Fin 3 → C) × (Fin t → Fin 3 → C) ×
    (Fin (bits + 1) → C) × (Fin bits → Fin 2 → C)

abbrev Priv (m1 t bits : ℕ) :=
  (Fin 3 → C) × (Fin 4 → C) × (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits)

def branchPrivEquiv (t bits : ℕ) : BranchPriv t bits ≃ (BranchTag t bits → C) where
  toFun b x := match x with
    | .inl () => b.1
    | .inr (.inl i) => b.2.1 i
    | .inr (.inr (.inl i)) => b.2.2.1 i
    | .inr (.inr (.inr (.inl (k, i)))) => b.2.2.2.1 k i
    | .inr (.inr (.inr (.inr (.inl (u, i))))) => b.2.2.2.2.1 u i
    | .inr (.inr (.inr (.inr (.inr (.inl r))))) => b.2.2.2.2.2.1 r
    | .inr (.inr (.inr (.inr (.inr (.inr (r, i)))))) => b.2.2.2.2.2.2 r i
  invFun f := (f (.inl ()), fun i => f (.inr (.inl i)), fun i => f (.inr (.inr (.inl i))),
    fun k i => f (.inr (.inr (.inr (.inl (k, i))))),
    fun u i => f (.inr (.inr (.inr (.inr (.inl (u, i)))))),
    fun r => f (.inr (.inr (.inr (.inr (.inr (.inl r)))))),
    fun r i => f (.inr (.inr (.inr (.inr (.inr (.inr (r, i))))))))
  left_inv b := by
    rcases b with ⟨_, _, _, _, _, _, _⟩
    ext <;> rfl
  right_inv f := by
    funext x
    rcases x with ⟨⟩ | i | i | ⟨k, i⟩ | ⟨u, i⟩ | r | ⟨r, i⟩ <;> rfl

def privEquiv (m1 t bits : ℕ) : Priv m1 t bits ≃ (Tag m1 t bits → C) where
  toFun p x := match x with
    | .inl a => p.1 a
    | .inr (.inl k) => p.2.1 k
    | .inr (.inr (.inl r)) => p.2.2.1 r
    | .inr (.inr (.inr (j, bt))) => (branchPrivEquiv t bits (p.2.2.2 j)) bt
  invFun f := (fun a => f (.inl a), fun k => f (.inr (.inl k)), fun r => f (.inr (.inr (.inl r))),
    fun j => (branchPrivEquiv t bits).symm (fun bt => f (.inr (.inr (.inr (j, bt))))))
  left_inv p := by
    rcases p with ⟨_, _, _, _⟩
    ext <;> simp [Equiv.symm_apply_apply]
  right_inv f := by
    funext x
    rcases x with a | k | r | ⟨j, bt⟩ <;> simp [Equiv.apply_symm_apply]

def branchOK {m1 t bits : ℕ} (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool)
    (z_list : Fin m1 → ℕ) (j : Fin m1) (s0 s1 : C) (p : Fin 4 → C) (x' : Fin t → C)
    (bp : BranchPriv t bits) : Prop :=
  let act := bp.1
  let nandA := bp.2.1
  let orA := bp.2.2.1
  let pinA := bp.2.2.2.1
  let wordA := bp.2.2.2.2.1
  let carry := bp.2.2.2.2.2.1
  let multA := bp.2.2.2.2.2.2
  act ≠ 2 ∧ s1 ≠ 2 ∧
  gNAND s0 act nandA ∧
  gOR s0 act s1 orA ∧
  (∀ k : Fin 4, gCondEq (pinTarget (eps j) k) act (p k) (pinA k)) ∧
  (∀ u : Fin t, gCondEq (x_list j u) act (x' u) (wordA u)) ∧
  (∀ r : Fin (bits + 1), carry r ≠ 2) ∧
  carry 0 ≠ act ∧
  carry ⟨bits, Nat.lt_succ_self bits⟩ = 1 ∧
  (∀ r : Fin bits, gStep (Nat.testBit (z_list j) r.val) (carry r.castSucc) (carry r.succ) (multA r))

theorem branchOK_count {m1 t : ℕ} (bits : ℕ) (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool)
    (z_list : Fin m1 → ℕ) (hz : ∀ j, z_list j < 2 ^ bits) (j : Fin m1) (s0 s1 : C)
    (hs0 : s0 ≠ 2) (hs1 : s1 ≠ 2) (p : Fin 4 → C) (x' : Fin t → C) :
    count (@branchOK m1 t bits x_list eps z_list j s0 s1 p x') =
      if (s0 = 0 ∧ s1 = 0) ∨ (s0 = 1 ∧ s1 = 1) then 1
      else if s0 = 0 ∧ s1 = 1 then
        (if (∀ k : Fin 4, p k = pinTarget (eps j) k) ∧ x' = x_list j then z_list j else 0)
      else 0 := by
  classical
  let eBP : BranchPriv t bits ≃
      C × ((Fin 3 → C) × ((Fin 3 → C) × ((Fin 4 → Fin 3 → C) × ((Fin t → Fin 3 → C) ×
        ((Fin (bits + 1) → C) × (Fin bits → Fin 2 → C)))))) :=
    { toFun := fun b => (b.1, (b.2.1, (b.2.2.1, (b.2.2.2.1, (b.2.2.2.2.1, (b.2.2.2.2.2.1, b.2.2.2.2.2.2))))))
      invFun := fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let P : C → ((Fin 3 → C) × ((Fin 3 → C) × ((Fin 4 → Fin 3 → C) × ((Fin t → Fin 3 → C) ×
      ((Fin (bits + 1) → C) × (Fin bits → Fin 2 → C)))))) → Prop := fun act rest =>
    act ≠ 2 ∧ s1 ≠ 2 ∧ gNAND s0 act rest.1 ∧ gOR s0 act s1 rest.2.1 ∧
    (∀ k : Fin 4, gCondEq (pinTarget (eps j) k) act (p k) (rest.2.2.1 k)) ∧
    (∀ u : Fin t, gCondEq (x_list j u) act (x' u) (rest.2.2.2.1 u)) ∧
    ((∀ r : Fin (bits + 1), rest.2.2.2.2.1 r ≠ 2) ∧ rest.2.2.2.2.1 0 ≠ act ∧
      rest.2.2.2.2.1 ⟨bits, Nat.lt_succ_self bits⟩ = 1 ∧
      ∀ r : Fin bits, gStep (Nat.testBit (z_list j) r.val)
        (rest.2.2.2.2.1 r.castSucc) (rest.2.2.2.2.1 r.succ) (rest.2.2.2.2.2 r))
  rw [count_congr eBP (q := fun q => P q.1 q.2) (fun _ => by simp only [P, branchOK, eBP]; tauto)]
  rw [count_split P]
  have hact : ∀ act : C, count (P act) =
      if ha : act ≠ 2 then
        count (gNAND s0 act) * (count (gOR s0 act s1) *
          ((∏ k : Fin 4, count (gCondEq (pinTarget (eps j) k) act (p k))) *
          ((∏ u : Fin t, count (gCondEq (x_list j u) act (x' u))) *
            (if act = 0 then 1 else z_list j))))
      else 0 := by
    intro act
    dsimp only [P]
    by_cases ha : act ≠ 2
    · rw [dite_eq_left ha]
      rw [count_iff (q := fun rest : (Fin 3 → C) × ((Fin 3 → C) × ((Fin 4 → Fin 3 → C) × ((Fin t → Fin 3 → C) ×
          ((Fin (bits + 1) → C) × (Fin bits → Fin 2 → C))))) =>
          gNAND s0 act rest.1 ∧ gOR s0 act s1 rest.2.1 ∧
          (∀ k : Fin 4, gCondEq (pinTarget (eps j) k) act (p k) (rest.2.2.1 k)) ∧
          (∀ u : Fin t, gCondEq (x_list j u) act (x' u) (rest.2.2.2.1 u)) ∧
          ((∀ r : Fin (bits + 1), rest.2.2.2.2.1 r ≠ 2) ∧ rest.2.2.2.2.1 0 ≠ act ∧
            rest.2.2.2.2.1 ⟨bits, Nat.lt_succ_self bits⟩ = 1 ∧
            ∀ r : Fin bits, gStep (Nat.testBit (z_list j) r.val)
              (rest.2.2.2.2.1 r.castSucc) (rest.2.2.2.2.1 r.succ) (rest.2.2.2.2.2 r)))
        (fun rest => by simp [ha, hs1])]
      rw [count_prod (gNAND s0 act) (fun rest2 : (Fin 3 → C) × ((Fin 4 → Fin 3 → C) × ((Fin t → Fin 3 → C) ×
          ((Fin (bits + 1) → C) × (Fin bits → Fin 2 → C)))) =>
          gOR s0 act s1 rest2.1 ∧
          (∀ k : Fin 4, gCondEq (pinTarget (eps j) k) act (p k) (rest2.2.1 k)) ∧
          (∀ u : Fin t, gCondEq (x_list j u) act (x' u) (rest2.2.2.1 u)) ∧
          ((∀ r : Fin (bits + 1), rest2.2.2.2.1 r ≠ 2) ∧ rest2.2.2.2.1 0 ≠ act ∧
            rest2.2.2.2.1 ⟨bits, Nat.lt_succ_self bits⟩ = 1 ∧
            ∀ r : Fin bits, gStep (Nat.testBit (z_list j) r.val)
              (rest2.2.2.2.1 r.castSucc) (rest2.2.2.2.1 r.succ) (rest2.2.2.2.2 r)))]
      congr 1
      rw [count_prod (gOR s0 act s1) (fun rest3 : (Fin 4 → Fin 3 → C) × ((Fin t → Fin 3 → C) ×
          ((Fin (bits + 1) → C) × (Fin bits → Fin 2 → C))) =>
          (∀ k : Fin 4, gCondEq (pinTarget (eps j) k) act (p k) (rest3.1 k)) ∧
          (∀ u : Fin t, gCondEq (x_list j u) act (x' u) (rest3.2.1 u)) ∧
          ((∀ r : Fin (bits + 1), rest3.2.2.1 r ≠ 2) ∧ rest3.2.2.1 0 ≠ act ∧
            rest3.2.2.1 ⟨bits, Nat.lt_succ_self bits⟩ = 1 ∧
            ∀ r : Fin bits, gStep (Nat.testBit (z_list j) r.val)
              (rest3.2.2.1 r.castSucc) (rest3.2.2.1 r.succ) (rest3.2.2.2 r)))]
      congr 1
      rw [count_prod (fun pinA : Fin 4 → Fin 3 → C => ∀ k : Fin 4, gCondEq (pinTarget (eps j) k) act (p k) (pinA k))
        (fun rest4 : (Fin t → Fin 3 → C) × ((Fin (bits + 1) → C) × (Fin bits → Fin 2 → C)) =>
          (∀ u : Fin t, gCondEq (x_list j u) act (x' u) (rest4.1 u)) ∧
          ((∀ r : Fin (bits + 1), rest4.2.1 r ≠ 2) ∧ rest4.2.1 0 ≠ act ∧
            rest4.2.1 ⟨bits, Nat.lt_succ_self bits⟩ = 1 ∧
            ∀ r : Fin bits, gStep (Nat.testBit (z_list j) r.val)
              (rest4.2.1 r.castSucc) (rest4.2.1 r.succ) (rest4.2.2 r)))]
      congr 1
      · exact count_pi _
      · rw [count_prod (fun wordA : Fin t → Fin 3 → C => ∀ u : Fin t, gCondEq (x_list j u) act (x' u) (wordA u))
          (fun rest5 : (Fin (bits + 1) → C) × (Fin bits → Fin 2 → C) =>
            (∀ r : Fin (bits + 1), rest5.1 r ≠ 2) ∧ rest5.1 0 ≠ act ∧
            rest5.1 ⟨bits, Nat.lt_succ_self bits⟩ = 1 ∧
            ∀ r : Fin bits, gStep (Nat.testBit (z_list j) r.val)
              (rest5.1 r.castSucc) (rest5.1 r.succ) (rest5.2 r))]
        congr 1
        · exact count_pi _
        · exact multOK_count bits (z_list j) (hz j) act ha
    · rw [dite_eq_right ha]
      exact count_zero (fun _ h => ha h.1)
  simp_rw [hact, Fin.sum_univ_three]
  have d0 : (0 : C) ≠ 2 := by decide
  have d1 : (1 : C) ≠ 2 := by decide
  have d2 : ¬ (2 : C) ≠ 2 := by decide
  rw [dite_eq_left d0, dite_eq_left d1, dite_eq_right d2, add_zero]
  rw [gNAND_count s0 0 hs0 (by decide), gNAND_count s0 1 hs0 (by decide)]
  rw [gOR_count s0 0 s1 hs0 (by decide) hs1, gOR_count s0 1 s1 hs0 (by decide) hs1]
  have hp0 : (∏ k : Fin 4, count (gCondEq (pinTarget (eps j) k) 0 (p k))) = 1 := by
    apply Finset.prod_eq_one; intro k _; rw [gCondEq_count _ 0 _ (by decide)]; simp
  have hx0 : (∏ u : Fin t, count (gCondEq (x_list j u) 0 (x' u))) = 1 := by
    apply Finset.prod_eq_one; intro u _; rw [gCondEq_count _ 0 _ (by decide)]; simp
  have hp1 : (∏ k : Fin 4, count (gCondEq (pinTarget (eps j) k) 1 (p k))) =
      if ∀ k : Fin 4, p k = pinTarget (eps j) k then 1 else 0 := by
    have heach : ∀ k : Fin 4, count (gCondEq (pinTarget (eps j) k) 1 (p k)) =
        if p k = pinTarget (eps j) k then 1 else 0 := by
      intro k; rw [gCondEq_count _ 1 _ (by decide)]; simp
    simp_rw [heach]
    by_cases hp : ∀ k : Fin 4, p k = pinTarget (eps j) k
    · rw [ite_eq_left hp]; apply Finset.prod_eq_one; intro k _; rw [ite_eq_left (hp k)]
    · rw [ite_eq_right hp]; rw [not_forall] at hp; rcases hp with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
  have hx1 : (∏ u : Fin t, count (gCondEq (x_list j u) 1 (x' u))) =
      if x' = x_list j then 1 else 0 := by
    have heach : ∀ u : Fin t, count (gCondEq (x_list j u) 1 (x' u)) =
        if x' u = x_list j u then 1 else 0 := by
      intro u; rw [gCondEq_count _ 1 _ (by decide)]; simp
    simp_rw [heach]
    by_cases hx : x' = x_list j
    · rw [ite_eq_left hx]; apply Finset.prod_eq_one; intro u _; rw [ite_eq_left (congrFun hx u)]
    · rw [ite_eq_right hx]
      have hne : ∃ u : Fin t, x' u ≠ x_list j u := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      rcases hne with ⟨u, hu⟩
      exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)
  rw [hp0, hx0, hp1, hx1]
  rcases (show s0 = 0 ∨ s0 = 1 by fin_cases s0 <;> simp_all) with rfl | rfl <;>
  rcases (show s1 = 0 ∨ s1 = 1 by fin_cases s1 <;> simp_all) with rfl | rfl
  · simp
  · by_cases hp : ∀ k : Fin 4, p k = pinTarget (eps j) k <;>
      by_cases hx : x' = x_list j <;> simp [hp, hx]
  · simp
  · simp

theorem realize_branches {m1 t bits : ℕ} (hm1 : 0 < m1)
    (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool) (z_list : Fin m1 → ℕ)
    (hz : ∀ j, z_list j < 2 ^ bits) (isH : Bool) (x : Fin t → C) :
    count (fun y : Tag m1 t bits → C =>
      Proper (mkGraph (gbRel x_list eps z_list isH)) (Sum.elim x y)) =
    ∑ σ : Equiv.Perm C, ∑ j0 : Fin m1,
      if eps j0 = !isH ∧ (fun v => σ (x_list j0 v)) = x then z_list j0 else 0 := by
  classical
  rw [count_congr (privEquiv m1 t bits).symm (q := fun pr : Priv m1 t bits =>
    Proper (mkGraph (gbRel x_list eps z_list isH)) (Sum.elim x (privEquiv m1 t bits pr)))
    (fun y => by simp)]
  rw [count_split (A := Fin 3 → C) (B := (Fin 4 → C) × (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits))
    (fun g rest => Proper (mkGraph (gbRel x_list eps z_list isH))
      (Sum.elim x (privEquiv m1 t bits (g, rest))))]
  have htri : ∀ g : Fin 3 → C, ¬ (g 0 ≠ g 1 ∧ g 1 ≠ g 2 ∧ g 0 ≠ g 2) →
      count (fun rest : (Fin 4 → C) × (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits) =>
        Proper (mkGraph (gbRel x_list eps z_list isH))
          (Sum.elim x (privEquiv m1 t bits (g, rest)))) = 0 := by
    intro g hnot
    apply count_zero
    intro rest hprop
    rw [Proper_mkGraph _ (gbRel_irrefl x_list eps z_list isH)] at hprop
    apply hnot
    refine ⟨?_, ?_, ?_⟩
    · simpa [vG, tG, privEquiv] using hprop (vG 0) (vG 1) (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · simpa [vG, tG, privEquiv] using hprop (vG 1) (vG 2) (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · simpa [vG, tG, privEquiv] using hprop (vG 0) (vG 2) (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  let permG : Equiv.Perm C → (Fin 3 → C) := fun σ a => σ a
  have hpermG_inj : Function.Injective permG := by
    intro σ₁ σ₂ h
    exact Equiv.ext fun a => congrFun h a
  have hsum_perm : (∑ g : Fin 3 → C,
      count (fun rest : (Fin 4 → C) × (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits) =>
        Proper (mkGraph (gbRel x_list eps z_list isH))
          (Sum.elim x (privEquiv m1 t bits (g, rest))))) =
      ∑ σ : Equiv.Perm C,
        count (fun rest : (Fin 4 → C) × (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits) =>
          Proper (mkGraph (gbRel x_list eps z_list isH))
            (Sum.elim x (privEquiv m1 t bits (permG σ, rest)))) := by
    rw [← Finset.sum_image (f := fun g : Fin 3 → C =>
        count (fun rest : (Fin 4 → C) × (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits) =>
          Proper (mkGraph (gbRel x_list eps z_list isH))
            (Sum.elim x (privEquiv m1 t bits (g, rest)))))
      (g := permG) (s := (Finset.univ : Finset (Equiv.Perm C))) (fun σ₁ _ σ₂ _ h => hpermG_inj h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro g _ hg
    apply htri g
    intro ⟨h01, h12, h02⟩
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ := exists_perm_of_distinct (g 0) (g 1) (g 2) h01 h12 h02
    apply hg
    rw [Finset.mem_image]
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    funext a
    fin_cases a <;> simp [permG, hσ0, hσ1, hσ2]
  rw [hsum_perm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let x' : Fin t → C := fun v => σ.symm (x v)
  let actRest : ((Fin 4 → C) × (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits)) ≃
      ((Fin 4 → C) × (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits)) :=
    { toFun := fun rest => (fun k => σ.symm (rest.1 k), fun r => σ.symm (rest.2.1 r),
        fun j => (σ.symm (rest.2.2 j).1, fun i => σ.symm ((rest.2.2 j).2.1 i),
          fun i => σ.symm ((rest.2.2 j).2.2.1 i),
          fun k i => σ.symm ((rest.2.2 j).2.2.2.1 k i),
          fun u i => σ.symm ((rest.2.2 j).2.2.2.2.1 u i),
          fun r => σ.symm ((rest.2.2 j).2.2.2.2.2.1 r),
          fun r i => σ.symm ((rest.2.2 j).2.2.2.2.2.2 r i)))
      invFun := fun rest => (fun k => σ (rest.1 k), fun r => σ (rest.2.1 r),
        fun j => (σ (rest.2.2 j).1, fun i => σ ((rest.2.2 j).2.1 i),
          fun i => σ ((rest.2.2 j).2.2.1 i),
          fun k i => σ ((rest.2.2 j).2.2.2.1 k i),
          fun u i => σ ((rest.2.2 j).2.2.2.2.1 u i),
          fun r => σ ((rest.2.2 j).2.2.2.2.2.1 r),
          fun r i => σ ((rest.2.2 j).2.2.2.2.2.2 r i)))
      left_inv := fun ⟨p, s, br⟩ => by
        ext <;> simp [σ.apply_symm_apply]
      right_inv := fun ⟨p, s, br⟩ => by
        ext <;> simp [σ.symm_apply_apply] }
  have htrans : count (fun rest : (Fin 4 → C) × (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits) =>
        Proper (mkGraph (gbRel x_list eps z_list isH))
          (Sum.elim x (privEquiv m1 t bits (permG σ, rest)))) =
      count (fun rest : (Fin 4 → C) × (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits) =>
        (∀ r, rest.2.1 r ≠ 2) ∧ rest.2.1 0 = 0 ∧ rest.2.1 ⟨m1, Nat.lt_succ_self m1⟩ = 1 ∧
        (if isH then rest.1 2 ≠ rest.1 3 else rest.1 0 ≠ rest.1 1) ∧
        ∀ j : Fin m1, branchOK x_list eps z_list j (rest.2.1 j.castSucc) (rest.2.1 j.succ)
          rest.1 x' (rest.2.2 j)) := by
    apply count_congr actRest
    intro rest
    have hsum : (fun z : Vtx m1 t bits => σ.symm (Sum.elim x (privEquiv m1 t bits (permG σ, rest)) z)) =
        Sum.elim x' (privEquiv m1 t bits (fun a => a, actRest rest)) := by
      funext z
      rcases z with u | a | k | r | ⟨j, bt⟩
      · rfl
      · simp [permG, privEquiv]
      · simp [privEquiv, actRest]
      · simp [privEquiv, actRest]
      · rcases bt with ⟨⟩ | i | i | ⟨k, i⟩ | ⟨u, i⟩ | r | ⟨r, i⟩ <;>
          simp [privEquiv, branchPrivEquiv, actRest]
    rw [← Proper_perm (mkGraph (gbRel x_list eps z_list isH)) σ.symm, hsum]
    let c := Sum.elim x' (privEquiv m1 t bits (fun a => a, actRest rest))
    change Proper (mkGraph (gbRel x_list eps z_list isH)) c ↔ _
    rw [Proper_mkGraph _ (gbRel_irrefl x_list eps z_list isH)]
    have hg0 : c (vG 0) = 0 := rfl
    have hg1 : c (vG 1) = 1 := rfl
    have hg2 : c (vG 2) = 2 := rfl
    let p := (actRest rest).1
    let s := (actRest rest).2.1
    let br := (actRest rest).2.2
    have h_s : ∀ r, c (vS r) = s r := fun _ => rfl
    have h_p : ∀ k, c (vP k) = p k := fun _ => rfl
    have h_in : ∀ u, c (vIn u) = x' u := fun _ => rfl
    have h_act : ∀ j, c (vAct j) = (br j).1 := fun _ => rfl
    have h_nand : ∀ j i, c (vNand j i) = (br j).2.1 i := fun _ _ => rfl
    have h_or : ∀ j i, c (vOr j i) = (br j).2.2.1 i := fun _ _ => rfl
    have h_pin : ∀ j k i, c (vPin j k i) = (br j).2.2.2.1 k i := fun _ _ _ => rfl
    have h_word : ∀ j u i, c (vWord j u i) = (br j).2.2.2.2.1 u i := fun _ _ _ => rfl
    have h_carry : ∀ j r, c (vCarry j r) = (br j).2.2.2.2.2.1 r := fun _ _ => rfl
    have h_mult : ∀ j r i, c (vMult j r i) = (br j).2.2.2.2.2.2 r i := fun _ _ _ => rfl
    constructor
    · intro h
      have hs0 : s 0 = 0 := by
        have h1 := h _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        have h2 := h _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        rw [hg1, h_s] at h1; rw [hg2, h_s] at h2
        exact ne_two_of_distinct 0 1 2 _ (by decide) (by decide) (by decide) h1 h2
      have hslast : s ⟨m1, Nat.lt_succ_self m1⟩ = 1 := by
        have h0 := h _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
        have h2 := h _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
        rw [hg0, h_s] at h0; rw [hg2, h_s] at h2
        exact ne_two_of_distinct 1 0 2 _ (by decide) (by decide) (by decide) h0 h2
      have hne2 : ∀ r, s r ≠ 2 := by
        intro r
        cases r using Fin.cases with
        | zero => rw [hs0]; decide
        | succ r' =>
          have hb := h _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))))))))
          rwa [hg2, h_s] at hb
      have hswap : if isH then p 2 ≠ p 3 else p 0 ≠ p 1 := by
        have hb : ∀ a b : Vtx m1 t bits,
            (if isH then a = vP 2 ∧ b = vP 3 else a = vP 0 ∧ b = vP 1) → c a ≠ c b :=
          fun a b h' => h a b (Or.inr h')
        cases isH
        · simp only [Bool.false_eq_true, ite_false] at hb ⊢
          exact hb (vP 0) (vP 1) ⟨rfl, rfl⟩
        · simp only [ite_true] at hb ⊢
          exact hb (vP 2) (vP 3) ⟨rfl, rfl⟩
      refine ⟨hne2, hs0, hslast, hswap, fun j => ?_⟩
      have hj := fun a b h' => h a b (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h'⟩))))))))
      refine ⟨?_, hne2 j.succ, ?_, ?_, fun k => ?_, fun u => ?_, fun r => ?_, ?_, ?_, fun r => ?_⟩
      · have h' := hj _ _ (Or.inl ⟨rfl, rfl⟩); rwa [hg2, h_act] at h'
      · exact (nandEdges_iff c hg0 hg2).mp (fun a b hab => hj a b (Or.inr (Or.inr (Or.inl hab))))
      · exact (orEdges_iff c hg0 hg1).mp (fun a b hab => hj a b (Or.inr (Or.inr (Or.inr (Or.inl hab)))))
      · exact (condEqEdges_iff c hg0 hg1 hg2).mp (fun a b hab => hj a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hab⟩))))))
      · exact (condEqEdges_iff c hg0 hg1 hg2).mp (fun a b hab => hj a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hab⟩)))))))
      · have h' := hj _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl, rfl⟩))))))))); rwa [hg2, h_carry] at h'
      · exact hj _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
      · have h0 := hj _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
        have h2 := hj _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨bits, Nat.lt_succ_self bits⟩, rfl, rfl⟩)))))))))
        rw [hg0, h_carry] at h0; rw [hg2, h_carry] at h2
        exact ne_two_of_distinct 1 0 2 _ (by decide) (by decide) (by decide) h0 h2
      · exact (stepEdges_iff c hg0 hg2).mp (fun a b hab => hj a b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, hab⟩))))))))))
    · rintro ⟨hne2, hs0, hslast, hswap, hbr⟩ a b hab
      change ∀ r, s r ≠ 2 at hne2
      change s 0 = 0 at hs0
      change s ⟨m1, Nat.lt_succ_self m1⟩ = 1 at hslast
      change (if isH then p 2 ≠ p 3 else p 0 ≠ p 1) at hswap
      rcases hab with hab | hab
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj⟩
        · change c (vG 0) ≠ c (vG 1); rw [hg0, hg1]; decide
        · change c (vG 1) ≠ c (vG 2); rw [hg1, hg2]; decide
        · change c (vG 0) ≠ c (vG 2); rw [hg0, hg2]; decide
        · change c (vS 0) ≠ c (vG 1); rw [h_s, hs0, hg1]; decide
        · change c (vS 0) ≠ c (vG 2); rw [h_s, hs0, hg2]; decide
        · change c (vS ⟨m1, Nat.lt_succ_self m1⟩) ≠ c (vG 0); rw [h_s, hslast, hg0]; decide
        · change c (vS ⟨m1, Nat.lt_succ_self m1⟩) ≠ c (vG 2); rw [h_s, hslast, hg2]; decide
        · obtain ⟨ha2, _, hnand, hor, hpin, hword, hcn2, hc0, hcl, hmult⟩ := hbr j
          change (br j).1 ≠ 2 at ha2
          change gNAND (s j.castSucc) (br j).1 (br j).2.1 at hnand
          change gOR (s j.castSucc) (br j).1 (s j.succ) (br j).2.2.1 at hor
          change ∀ k : Fin 4, gCondEq (pinTarget (eps j) k) (br j).1 (p k) ((br j).2.2.2.1 k) at hpin
          change ∀ u : Fin t, gCondEq (x_list j u) (br j).1 (x' u) ((br j).2.2.2.2.1 u) at hword
          change ∀ r, (br j).2.2.2.2.2.1 r ≠ 2 at hcn2
          change (br j).2.2.2.2.2.1 0 ≠ (br j).1 at hc0
          change (br j).2.2.2.2.2.1 ⟨bits, Nat.lt_succ_self bits⟩ = 1 at hcl
          change ∀ r : Fin bits, gStep (Nat.testBit (z_list j) r.val)
            ((br j).2.2.2.2.2.1 r.castSucc) ((br j).2.2.2.2.2.1 r.succ) ((br j).2.2.2.2.2.2 r) at hmult
          rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hn | ho | ⟨k, hp⟩ | ⟨u, hw⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨r, rfl, rfl⟩ | ⟨r, hs⟩
          · change c (vAct j) ≠ c (vG 2); rw [h_act, hg2]; exact ha2
          · change c (vS j.succ) ≠ c (vG 2); rw [h_s, hg2]; exact hne2 j.succ
          · have hnand' : gNAND (c (vS j.castSucc)) (c (vAct j)) (fun i => c (vNand j i)) := hnand
            exact (nandEdges_iff c hg0 hg2).mpr hnand' a b hn
          · have hor' : gOR (c (vS j.castSucc)) (c (vAct j)) (c (vS j.succ)) (fun i => c (vOr j i)) := hor
            exact (orEdges_iff c hg0 hg1).mpr hor' a b ho
          · exact (condEqEdges_iff c hg0 hg1 hg2).mpr (hpin k) a b hp
          · exact (condEqEdges_iff c hg0 hg1 hg2).mpr (hword u) a b hw
          · change c (vCarry j 0) ≠ c (vAct j); rw [h_carry, h_act]; exact hc0
          · change c (vCarry j ⟨bits, Nat.lt_succ_self bits⟩) ≠ c (vG 0); rw [h_carry, hcl, hg0]; decide
          · change c (vCarry j r) ≠ c (vG 2); rw [h_carry, hg2]; exact hcn2 r
          · exact (stepEdges_iff c hg0 hg2).mpr (hmult r) a b hs
      · cases isH
        · simp only [Bool.false_eq_true, ite_false] at hab hswap
          rcases hab with ⟨rfl, rfl⟩; exact hswap
        · simp only [ite_true] at hab hswap
          rcases hab with ⟨rfl, rfl⟩; exact hswap
  rw [htrans]
  rw [count_split (A := Fin 4 → C) (B := (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits))
    (fun p sbr => (∀ r, sbr.1 r ≠ 2) ∧ sbr.1 0 = 0 ∧ sbr.1 ⟨m1, Nat.lt_succ_self m1⟩ = 1 ∧
      (if isH then p 2 ≠ p 3 else p 0 ≠ p 1) ∧
      ∀ j : Fin m1, branchOK x_list eps z_list j (sbr.1 j.castSucc) (sbr.1 j.succ) p x' (sbr.2 j))]
  have hp_split : (∑ p : Fin 4 → C,
      count (fun sbr : (Fin (m1 + 1) → C) × (Fin m1 → BranchPriv t bits) =>
        (∀ r, sbr.1 r ≠ 2) ∧ sbr.1 0 = 0 ∧ sbr.1 ⟨m1, Nat.lt_succ_self m1⟩ = 1 ∧
        (if isH then p 2 ≠ p 3 else p 0 ≠ p 1) ∧
        ∀ j : Fin m1, branchOK x_list eps z_list j (sbr.1 j.castSucc) (sbr.1 j.succ) p x' (sbr.2 j))) =
      ∑ p : Fin 4 → C, ∑ s : Fin (m1 + 1) → C,
        if (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨m1, Nat.lt_succ_self m1⟩ = 1 ∧
           (if isH then p 2 ≠ p 3 else p 0 ≠ p 1)
        then ∏ j : Fin m1, count (@branchOK m1 t bits x_list eps z_list j (s j.castSucc) (s j.succ) p x')
        else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [count_split (A := Fin (m1 + 1) → C) (B := Fin m1 → BranchPriv t bits)
      (fun s br => (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨m1, Nat.lt_succ_self m1⟩ = 1 ∧
        (if isH then p 2 ≠ p 3 else p 0 ≠ p 1) ∧
        ∀ j : Fin m1, branchOK x_list eps z_list j (s j.castSucc) (s j.succ) p x' (br j))]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨m1, Nat.lt_succ_self m1⟩ = 1 ∧
        (if isH then p 2 ≠ p 3 else p 0 ≠ p 1)
    · rw [ite_eq_left hs]
      rw [count_iff (q := fun br : Fin m1 → BranchPriv t bits =>
        ∀ j : Fin m1, branchOK x_list eps z_list j (s j.castSucc) (s j.succ) p x' (br j))
        (fun br => by simp [hs])]
      exact count_pi _
    · rw [ite_eq_right hs]
      exact count_zero (fun _ h => hs ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  rw [hp_split, Finset.sum_comm]
  have hs_eval : ∀ s : Fin (m1 + 1) → C,
      (∑ p : Fin 4 → C,
        if (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨m1, Nat.lt_succ_self m1⟩ = 1 ∧
           (if isH then p 2 ≠ p 3 else p 0 ≠ p 1)
        then ∏ j : Fin m1, count (@branchOK m1 t bits x_list eps z_list j (s j.castSucc) (s j.succ) p x')
        else 0) =
      ∑ j0 : Fin m1, if s = canonS m1 j0 ∧ x' = x_list j0 ∧ eps j0 = !isH then z_list j0 else 0 := by
    intro s
    by_cases hs_base : (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨m1, Nat.lt_succ_self m1⟩ = 1
    · rcases hs_base with ⟨hne2, hs0, hslast⟩
      by_cases hcan : ∃ j0 : Fin m1, s = canonS m1 j0
      · rcases hcan with ⟨j0, rfl⟩
        have huniq : ∀ j1 : Fin m1, (canonS m1 j0 = canonS m1 j1 ∧ x' = x_list j1 ∧ eps j1 = !isH) → j1 = j0 := by
          intro j1 ⟨heq, _⟩
          have hstep_c : ∀ j : Fin m1, ∃ act : C, act ≠ 2 ∧
              ¬ (canonS m1 j0 j.castSucc = 1 ∧ act = 1) ∧
              (canonS m1 j0 j.succ = 1 ↔ canonS m1 j0 j.castSucc = 1 ∨ act = 1) := by
            intro j
            by_cases hj : j = j0
            · subst hj; refine ⟨1, by decide, ?_, ?_⟩
              · simp [canonS]
              · simp [canonS]
            · refine ⟨0, by decide, by simp, ?_⟩
              simp [canonS]
              have hne_val : j.val ≠ j0.val := Fin.val_ne_iff.mpr hj
              omega
          exact (trans_chain_unique hm1 (canonS m1 j0) hne2 hs0 hslast hstep_c).unique heq rfl
        rw [Finset.sum_eq_single j0]
        swap
        · intro j1 _ hj1; rw [ite_eq_right]; intro h; exact hj1 (huniq j1 h)
        swap
        · simp
        have hprod : ∀ p : Fin 4 → C,
            (∏ j : Fin m1, count (@branchOK m1 t bits x_list eps z_list j (canonS m1 j0 j.castSucc) (canonS m1 j0 j.succ) p x')) =
            if (∀ k : Fin 4, p k = pinTarget (eps j0) k) ∧ x' = x_list j0 then z_list j0 else 0 := by
          intro p
          rw [Finset.prod_eq_single j0]
          · rw [branchOK_count bits x_list eps z_list hz j0 _ _ (hne2 _) (hne2 _)]
            have hsj0 : canonS m1 j0 j0.castSucc = 0 ∧ canonS m1 j0 j0.succ = 1 := by
              simp [canonS]
            simp [hsj0.1, hsj0.2]
          · intro j _ hj
            rw [branchOK_count bits x_list eps z_list hz j _ _ (hne2 _) (hne2 _)]
            have hne_val : j.val ≠ j0.val := Fin.val_ne_iff.mpr hj
            by_cases hlt : j.val < j0.val
            · have h0 : canonS m1 j0 j.castSucc = 0 ∧ canonS m1 j0 j.succ = 0 := by
                simp [canonS]; omega
              simp [h0.1, h0.2]
            · have h1 : canonS m1 j0 j.castSucc = 1 ∧ canonS m1 j0 j.succ = 1 := by
                simp [canonS]; omega
              simp [h1.1, h1.2]
          · simp
        simp only [show (∀ r, canonS m1 j0 r ≠ 2) ↔ True from iff_true_intro hne2, hs0, hslast, true_and, hprod]
        rw [Finset.sum_eq_single (pinTarget (eps j0))]
        · have hpin_swap : (if isH then pinTarget (eps j0) 2 ≠ pinTarget (eps j0) 3 else
              pinTarget (eps j0) 0 ≠ pinTarget (eps j0) 1) ↔ eps j0 = !isH := by
            cases isH <;> cases eps j0 <;> simp [pinTarget]
          by_cases he : eps j0 = !isH
          · have hsw := hpin_swap.mpr he
            rw [ite_eq_left hsw]
            by_cases hx : x' = x_list j0
            · simp [he, hx]
            · simp [hx]
          · have hsw : ¬ (if isH then pinTarget (eps j0) 2 ≠ pinTarget (eps j0) 3 else
                pinTarget (eps j0) 0 ≠ pinTarget (eps j0) 1) := fun h => he (hpin_swap.mp h)
            simp [hsw, he]
        · intro p _ hp
          by_cases hsw : if isH then p 2 ≠ p 3 else p 0 ≠ p 1
          · rw [ite_eq_left hsw]
            have hnot : ¬ ((∀ k : Fin 4, p k = pinTarget (eps j0) k) ∧ x' = x_list j0) := by
              rintro ⟨hall, _⟩; exact hp (funext hall)
            rw [ite_eq_right hnot]
          · rw [ite_eq_right hsw]
        · simp
      · have hzero_s : ∀ p : Fin 4 → C,
            (∏ j : Fin m1, count (@branchOK m1 t bits x_list eps z_list j (s j.castSucc) (s j.succ) p x')) = 0 := by
          intro p
          by_contra hnz
          have hall : ∀ j : Fin m1, count (@branchOK m1 t bits x_list eps z_list j (s j.castSucc) (s j.succ) p x') ≠ 0 :=
            fun j h0 => hnz (Finset.prod_eq_zero (Finset.mem_univ j) h0)
          have hstep_s : ∀ j : Fin m1, ∃ act : C, act ≠ 2 ∧
              ¬ (s j.castSucc = 1 ∧ act = 1) ∧ (s j.succ = 1 ↔ s j.castSucc = 1 ∨ act = 1) := by
            intro j
            have hj := hall j
            rw [branchOK_count bits x_list eps z_list hz j _ _ (hne2 _) (hne2 _)] at hj
            by_cases h00 : (s j.castSucc = 0 ∧ s j.succ = 0) ∨ (s j.castSucc = 1 ∧ s j.succ = 1)
            · rcases h00 with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact ⟨0, by decide, by simp [ha], by simp [ha, hb]⟩
              · exact ⟨0, by decide, by simp, by simp [ha, hb]⟩
            · rw [ite_eq_right h00] at hj
              by_cases h01 : s j.castSucc = 0 ∧ s j.succ = 1
              · exact ⟨1, by decide, by simp [h01.1], by simp [h01.2]⟩
              · rw [ite_eq_right h01] at hj; exact absurd rfl hj
          obtain ⟨j0, hj0, _⟩ := trans_chain_unique hm1 s hne2 hs0 hslast hstep_s
          exact hcan ⟨j0, hj0⟩
        have hL : (∑ p : Fin 4 → C,
            if (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨m1, Nat.lt_succ_self m1⟩ = 1 ∧
               (if isH then p 2 ≠ p 3 else p 0 ≠ p 1)
            then ∏ j : Fin m1, count (@branchOK m1 t bits x_list eps z_list j (s j.castSucc) (s j.succ) p x')
            else 0) = 0 := by
          apply Finset.sum_eq_zero; intro p _; rw [hzero_s p]; split_ifs <;> rfl
        have hR : (∑ j0 : Fin m1, if s = canonS m1 j0 ∧ x' = x_list j0 ∧ eps j0 = !isH then z_list j0 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro j0 _; rw [ite_eq_right]; rintro ⟨hs, _⟩; exact hcan ⟨j0, hs⟩
        rw [hL, hR]
    · have hL : (∑ p : Fin 4 → C,
          if (∀ r, s r ≠ 2) ∧ s 0 = 0 ∧ s ⟨m1, Nat.lt_succ_self m1⟩ = 1 ∧
             (if isH then p 2 ≠ p 3 else p 0 ≠ p 1)
          then ∏ j : Fin m1, count (@branchOK m1 t bits x_list eps z_list j (s j.castSucc) (s j.succ) p x')
          else 0) = 0 := by
        apply Finset.sum_eq_zero; intro p _; rw [ite_eq_right]; rintro ⟨h1, h2, h3, _⟩; exact hs_base ⟨h1, h2, h3⟩
      have hR : (∑ j0 : Fin m1, if s = canonS m1 j0 ∧ x' = x_list j0 ∧ eps j0 = !isH then z_list j0 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j0 _; rw [ite_eq_right]; rintro ⟨rfl, _⟩
        exact hs_base ⟨canonS_ne2 m1 j0, canonS_zero m1 j0, canonS_last m1 j0⟩
      rw [hL, hR]
  simp_rw [hs_eval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j0 _ => ?_
  rw [Finset.sum_eq_single (canonS m1 j0)]
  · have hx_iff : x' = x_list j0 ↔ (fun v => σ (x_list j0 v)) = x := by
      constructor <;> intro h <;> funext v
      · have hv := congrFun h v; dsimp [x'] at hv; rw [← hv, σ.apply_symm_apply]
      · have hv := congrFun h v; dsimp [x']; rw [← hv, σ.symm_apply_apply]
    by_cases h1 : eps j0 = !isH ∧ (fun v => σ (x_list j0 v)) = x
    · simp [hx_iff.mpr h1.2, h1.1, h1.2]
    · have h2 : ¬ (canonS m1 j0 = canonS m1 j0 ∧ x' = x_list j0 ∧ eps j0 = !isH) := by
        rintro ⟨_, hx', he'⟩; exact h1 ⟨he', hx_iff.mp hx'⟩
      rw [ite_eq_right (fun h => absurd h h2), ite_eq_right (fun h => absurd h h1)]
  · intro s _ hs
    rw [ite_eq_right]; rintro ⟨heq, _⟩; exact hs heq
  · simp

theorem swap_branches {m1 t bits : ℕ} (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool)
    (z_list : Fin m1 → ℕ) :
    let h := Fintype.card (Tag m1 t bits)
    let tag : Tag m1 t bits ≃ Fin h := Fintype.equivFin (Tag m1 t bits)
    let trans : Vtx m1 t bits ≃ Fin t ⊕ Fin h := Equiv.sumCongr (Equiv.refl _) tag
    let G := SimpleGraph.comap trans.symm (mkGraph (gbRel x_list eps z_list false))
    let H := SimpleGraph.comap trans.symm (mkGraph (gbRel x_list eps z_list true))
    ∃ p : Fin 4 ↪ Fin h,
      let edge := fun (i j : Fin 4) (v w : Fin t ⊕ Fin h) =>
        (v = Sum.inr (p i) ∧ w = Sum.inr (p j)) ∨
        (v = Sum.inr (p j) ∧ w = Sum.inr (p i))
      ∀ v w, ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge 0 1 v w) ∧
        ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge 2 3 v w) := by
  intro h tag trans G H
  let p : Fin 4 ↪ Fin h := ⟨fun k => tag (tP k), fun a b e =>
    Sum.inl.inj (Sum.inr.inj (tag.injective e))⟩
  refine ⟨p, fun v w => ?_⟩
  have hvp : ∀ k : Fin 4, trans.symm (.inr (p k)) = vP k := fun k => by
    change Sum.inr (tag.symm (tag (tP k))) = vP k
    rw [tag.symm_apply_apply]; rfl
  have hg0_no_p : ∀ k1 k2 : Fin 4, ¬ @g0Rel m1 t bits x_list eps z_list (vP k1) (vP k2) := by
    intro k1 k2 hrel
    rcases hrel with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
      ⟨j, hrel⟩
    · cases h1
    · cases h1
    · cases h1
    · cases h1
    · cases h1
    · cases h1
    · cases h1
    · rcases hrel with ⟨h1, _⟩ | ⟨h1, _⟩ | hn | ho | ⟨k, hc⟩ | ⟨u, hw⟩ |
        ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨r, h1, _⟩ | ⟨r, hs⟩
      · cases h1
      · cases h1
      · rcases hn with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · rcases ho with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · unfold condEqEdges at hc; split_ifs at hc <;>
          rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · unfold condEqEdges at hw; split_ifs at hw <;>
          rcases hw with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · cases h1
      · cases h1
      · cases h1
      · unfold stepEdges at hs; split_ifs at hs <;>
          rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  have hp_ne : ∀ k1 k2 : Fin 4, k1 ≠ k2 → (Sum.inr (p k1) : Fin t ⊕ Fin h) ≠ Sum.inr (p k2) :=
    fun k1 k2 hne heq => hne (p.injective (Sum.inr.inj heq))
  constructor
  · constructor
    · rintro ⟨⟨hne, hG | hG⟩, hnH⟩
      · rcases hG with hg0 | hg0
        · exfalso; exact hnH ⟨hne, Or.inl (Or.inl hg0)⟩
        · simp only [Bool.false_eq_true, ite_false] at hg0
          rcases hg0 with ⟨hv, hw⟩
          left; refine ⟨?_, ?_⟩
          · rw [← hvp 0] at hv; exact trans.symm.injective hv
          · rw [← hvp 1] at hw; exact trans.symm.injective hw
      · rcases hG with hg0 | hg0
        · exfalso; exact hnH ⟨hne, Or.inr (Or.inl hg0)⟩
        · simp only [Bool.false_eq_true, ite_false] at hg0
          rcases hg0 with ⟨hw, hv⟩
          right; refine ⟨?_, ?_⟩
          · rw [← hvp 1] at hv; exact trans.symm.injective hv
          · rw [← hvp 0] at hw; exact trans.symm.injective hw
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨⟨trans.symm.injective.ne (hp_ne 0 1 (by decide)), Or.inl (Or.inr (by simp [hvp]))⟩, ?_⟩
        rintro ⟨_, (hg0 | hH) | (hg0 | hH)⟩
        · rw [hvp, hvp] at hg0; exact hg0_no_p 0 1 hg0
        · simp only [ite_true] at hH; rw [hvp] at hH; cases hH.1
        · rw [hvp, hvp] at hg0; exact hg0_no_p 1 0 hg0
        · simp only [ite_true] at hH; rw [hvp] at hH; cases hH.1
      · refine ⟨⟨trans.symm.injective.ne (hp_ne 1 0 (by decide)), Or.inr (Or.inr (by simp [hvp]))⟩, ?_⟩
        rintro ⟨_, (hg0 | hH) | (hg0 | hH)⟩
        · rw [hvp, hvp] at hg0; exact hg0_no_p 1 0 hg0
        · simp only [ite_true] at hH; rw [hvp] at hH; cases hH.1
        · rw [hvp, hvp] at hg0; exact hg0_no_p 0 1 hg0
        · simp only [ite_true] at hH; rw [hvp] at hH; cases hH.1
  · constructor
    · rintro ⟨⟨hne, hH | hH⟩, hnG⟩
      · rcases hH with hg0 | hg0
        · exfalso; exact hnG ⟨hne, Or.inl (Or.inl hg0)⟩
        · simp only [ite_true] at hg0
          rcases hg0 with ⟨hv, hw⟩
          left; refine ⟨?_, ?_⟩
          · rw [← hvp 2] at hv; exact trans.symm.injective hv
          · rw [← hvp 3] at hw; exact trans.symm.injective hw
      · rcases hH with hg0 | hg0
        · exfalso; exact hnG ⟨hne, Or.inr (Or.inl hg0)⟩
        · simp only [ite_true] at hg0
          rcases hg0 with ⟨hw, hv⟩
          right; refine ⟨?_, ?_⟩
          · rw [← hvp 3] at hv; exact trans.symm.injective hv
          · rw [← hvp 2] at hw; exact trans.symm.injective hw
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · refine ⟨⟨trans.symm.injective.ne (hp_ne 2 3 (by decide)), Or.inl (Or.inr (by simp [hvp]))⟩, ?_⟩
        rintro ⟨_, (hg0 | hG) | (hg0 | hG)⟩
        · rw [hvp, hvp] at hg0; exact hg0_no_p 2 3 hg0
        · simp only [Bool.false_eq_true, ite_false] at hG; rw [hvp] at hG; cases hG.1
        · rw [hvp, hvp] at hg0; exact hg0_no_p 3 2 hg0
        · simp only [Bool.false_eq_true, ite_false] at hG; rw [hvp] at hG; cases hG.1
      · refine ⟨⟨trans.symm.injective.ne (hp_ne 3 2 (by decide)), Or.inr (Or.inr (by simp [hvp]))⟩, ?_⟩
        rintro ⟨_, (hg0 | hG) | (hg0 | hG)⟩
        · rw [hvp, hvp] at hg0; exact hg0_no_p 3 2 hg0
        · simp only [Bool.false_eq_true, ite_false] at hG; rw [hvp] at hG; cases hG.1
        · rw [hvp, hvp] at hg0; exact hg0_no_p 2 3 hg0
        · simp only [Bool.false_eq_true, ite_false] at hG; rw [hvp] at hG; cases hG.1

def firstBag (m1 t bits : ℕ) : Tag m1 t bits → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl r)) =>
      if r.val = 0 then 0 else 1 + (r.val - 1) * (6 + t + bits)
  | .inr (.inr (.inr (j, bt))) =>
      let b := 1 + j.val * (6 + t + bits)
      match bt with
      | .inl () => b
      | .inr (.inl _) => b
      | .inr (.inr (.inl _)) => b
      | .inr (.inr (.inr (.inl (k, _)))) => b + 1 + k.val
      | .inr (.inr (.inr (.inr (.inl (u, _))))) => b + 5 + u.val
      | .inr (.inr (.inr (.inr (.inr (.inl r))))) =>
          if r.val = 0 then b + 5 + t else b + 5 + t + r.val
      | .inr (.inr (.inr (.inr (.inr (.inr (r, _)))))) => b + 6 + t + r.val

def lastBag (m1 t bits : ℕ) : Tag m1 t bits → ℕ
  | .inl _ => m1 * (6 + t + bits)
  | .inr (.inl _) => m1 * (6 + t + bits)
  | .inr (.inr (.inl r)) =>
      if r.val < m1 then 1 + r.val * (6 + t + bits) else m1 * (6 + t + bits)
  | .inr (.inr (.inr (j, bt))) =>
      let b := 1 + j.val * (6 + t + bits)
      match bt with
      | .inl () => b + 5 + t
      | .inr (.inl _) => b
      | .inr (.inr (.inl _)) => b
      | .inr (.inr (.inr (.inl (k, _)))) => b + 1 + k.val
      | .inr (.inr (.inr (.inr (.inl (u, _))))) => b + 5 + u.val
      | .inr (.inr (.inr (.inr (.inr (.inl r))))) =>
          if r.val < bits then b + 6 + t + r.val else b + 5 + t + bits
      | .inr (.inr (.inr (.inr (.inr (.inr (r, _)))))) => b + 6 + t + r.val

theorem firstBag_le_lastBag {m1 t bits : ℕ} (hm1 : 0 < m1) (hbits : 0 < bits)
    (v : Tag m1 t bits) :
    firstBag m1 t bits v ≤ lastBag m1 t bits v ∧
    lastBag m1 t bits v < 1 + m1 * (6 + t + bits) := by
  have hstride : 7 ≤ 6 + t + bits := by omega
  rcases v with a | k | r | ⟨j, bt⟩
  · simp [firstBag, lastBag]
  · simp [firstBag, lastBag]
  · dsimp only [firstBag, lastBag]
    by_cases hr0 : r.val = 0
    · simp [hr0, hm1]
    · by_cases hrm : r.val < m1
      · simp only [hr0, ite_false, hrm, ite_true]
        have h1 : r.val - 1 ≤ r.val := Nat.sub_le _ _
        have h2 : (r.val - 1) * (6 + t + bits) ≤ r.val * (6 + t + bits) := Nat.mul_le_mul_right _ h1
        have h3 : r.val * (6 + t + bits) + (6 + t + bits) ≤ m1 * (6 + t + bits) := by
          calc r.val * (6 + t + bits) + (6 + t + bits) = (r.val + 1) * (6 + t + bits) := by ring
            _ ≤ m1 * (6 + t + bits) := Nat.mul_le_mul_right _ hrm
        omega
      · simp only [hr0, ite_false, hrm]
        have hrm' : r.val = m1 := by omega
        rw [hrm']
        have h1 : (m1 - 1) * (6 + t + bits) + (6 + t + bits) = m1 * (6 + t + bits) := by
          calc (m1 - 1) * (6 + t + bits) + (6 + t + bits) = (m1 - 1 + 1) * (6 + t + bits) := by ring
            _ = m1 * (6 + t + bits) := by rw [Nat.sub_add_cancel hm1]
        omega
  · have h3 : j.val * (6 + t + bits) + (6 + t + bits) ≤ m1 * (6 + t + bits) := by
      calc j.val * (6 + t + bits) + (6 + t + bits) = (j.val + 1) * (6 + t + bits) := by ring
        _ ≤ m1 * (6 + t + bits) := Nat.mul_le_mul_right _ j.isLt
    rcases bt with ⟨⟩ | i | i | ⟨k, i⟩ | ⟨u, i⟩ | r | ⟨r, i⟩ <;>
      dsimp only [firstBag, lastBag]
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hr_le : r.val ≤ bits := Nat.le_of_lt_succ r.isLt
      split_ifs <;> omega
    · omega

theorem tBr_bag_range {m1 t bits : ℕ} (hbits : 0 < bits)
    (j : Fin m1) (bt : BranchTag t bits) (i : ℕ)
    (h1 : firstBag m1 t bits (tBr j bt) ≤ i) (h2 : i ≤ lastBag m1 t bits (tBr j bt)) :
    1 + j.val * (6 + t + bits) ≤ i ∧ i < 1 + (j.val + 1) * (6 + t + bits) := by
  have heq : (j.val + 1) * (6 + t + bits) = j.val * (6 + t + bits) + (6 + t + bits) := by ring
  rcases bt with ⟨⟩ | _ | _ | ⟨k, _⟩ | ⟨u, _⟩ | r | ⟨r, _⟩ <;>
    dsimp only [tBr, firstBag, lastBag] at h1 h2
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hr_le : r.val ≤ bits := Nat.le_of_lt_succ r.isLt
    split_ifs at h1 h2 <;> omega
  · omega

theorem gbRel_snd_is_inr {m1 t bits : ℕ} (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool)
    (z_list : Fin m1 → ℕ) (isH : Bool) (a : Vtx m1 t bits) (u : Fin t) :
    ¬ gbRel x_list eps z_list isH a (.inl u) := by
  intro h
  rcases h with h | h
  · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨j, h⟩
    · cases h2
    · cases h2
    · cases h2
    · cases h2
    · cases h2
    · cases h2
    · cases h2
    · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | hn | ho | ⟨k, hc⟩ | ⟨u', hw⟩ |
        ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨r, _, h2⟩ | ⟨r, hs⟩
      · cases h2
      · cases h2
      · rcases hn with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · rcases ho with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · unfold condEqEdges at hc; split_ifs at hc <;>
          rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · unfold condEqEdges at hw; split_ifs at hw <;>
          rcases hw with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      · cases h2
      · cases h2
      · cases h2
      · unfold stepEdges at hs; split_ifs at hs <;>
          rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  · cases isH <;> simp at h <;> cases h.2

theorem no_inl_gbRel {m1 t bits : ℕ} (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool)
    (z_list : Fin m1 → ℕ) (isH : Bool) (u v : Fin t) :
    ¬ @gbRel m1 t bits x_list eps z_list isH (.inl u) (.inl v) :=
  @gbRel_snd_is_inr m1 t bits x_list eps z_list isH (.inl u) v

theorem gbRel_inl_nbr {m1 t bits : ℕ} (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool)
    (z_list : Fin m1 → ℕ) (isH : Bool) (u : Fin t) (a : Tag m1 t bits) :
    (gbRel x_list eps z_list isH (.inl u) (.inr a) ∨
      gbRel x_list eps z_list isH (.inr a) (.inl u)) →
    ∃ j : Fin m1, ∃ idx : Fin 3, a = tBr j (btWord u idx) := by
  rintro (h | h)
  · rcases h with h | h
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, h⟩
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | hn | ho | ⟨k, hc⟩ | ⟨u', hw⟩ |
          ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨r, h1, _⟩ | ⟨r, hs⟩
        · cases h1
        · cases h1
        · rcases hn with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        · rcases ho with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        · unfold condEqEdges at hc; split_ifs at hc <;>
            rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        · unfold condEqEdges at hw; split_ifs at hw <;>
            rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            { cases h1; first | done | { cases h2; exact ⟨j, _, rfl⟩ } }
        · cases h1
        · cases h1
        · cases h1
        · unfold stepEdges at hs; split_ifs at hs <;>
            rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · cases isH <;> simp at h <;> cases h.1
  · exact absurd h (gbRel_snd_is_inr x_list eps z_list isH (.inr a) u)

theorem gbRel_bag_overlap {m1 t bits : ℕ} (hm1 : 0 < m1) (hbits : 0 < bits)
    (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool) (z_list : Fin m1 → ℕ)
    (isH : Bool) (a b : Tag m1 t bits)
    (hrel : gbRel x_list eps z_list isH (.inr a) (.inr b)) :
    firstBag m1 t bits a ≤ lastBag m1 t bits b ∧
    firstBag m1 t bits b ≤ lastBag m1 t bits a := by
  have ha := firstBag_le_lastBag hm1 hbits a
  have hb := firstBag_le_lastBag hm1 hbits b
  have hGt : ∀ c : Fin 3, firstBag m1 t bits (tG c) = 0 ∧ lastBag m1 t bits (tG c) = m1 * (6 + t + bits) :=
    fun _ => ⟨rfl, rfl⟩
  have hPt : ∀ k : Fin 4, firstBag m1 t bits (tP k) = 0 ∧ lastBag m1 t bits (tP k) = m1 * (6 + t + bits) :=
    fun _ => ⟨rfl, rfl⟩
  unfold gbRel g0Rel at hrel
  dsimp only [vG, vP, vS, vAct, vNand, vOr, vPin, vWord, vCarry, vMult,
    btAct, btNand, btOr, btPin, btWord, btCarry, btMult, vIn] at hrel
  rcases hrel with hrel | hrel
  · rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨j, hrel⟩
    · cases Sum.inr.inj h1; cases Sum.inr.inj h2; have := hGt 0; have := hGt 1; omega
    · cases Sum.inr.inj h1; cases Sum.inr.inj h2; have := hGt 1; have := hGt 2; omega
    · cases Sum.inr.inj h1; cases Sum.inr.inj h2; have := hGt 0; have := hGt 2; omega
    · cases Sum.inr.inj h1; cases Sum.inr.inj h2; have := hGt 1; omega
    · cases Sum.inr.inj h1; cases Sum.inr.inj h2; have := hGt 2; omega
    · cases Sum.inr.inj h1; cases Sum.inr.inj h2; have := hGt 0; omega
    · cases Sum.inr.inj h1; cases Sum.inr.inj h2; have := hGt 2; omega
    · have hj1 : (j.val + 1) * (6 + t + bits) ≤ m1 * (6 + t + bits) := Nat.mul_le_mul_right _ j.isLt
      have hjS : (j.val + 1) * (6 + t + bits) = j.val * (6 + t + bits) + (6 + t + bits) := by ring
      have hj0 : (j.val - 1) * (6 + t + bits) ≤ j.val * (6 + t + bits) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have hjlt : j.val < m1 := j.isLt
      rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hn | ho | ⟨k, hc⟩ | ⟨u', hw⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨r, h1, h2⟩ | ⟨r, hs⟩
      · cases Sum.inr.inj h1; cases Sum.inr.inj h2; have := hGt 2; omega
      · cases Sum.inr.inj h1; cases Sum.inr.inj h2; have := hGt 2; omega
      · rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          { cases Sum.inr.inj h1
            cases Sum.inr.inj h2
            dsimp only [tG, tS, tBr, btAct, btNand, firstBag, lastBag] at ha hb ⊢
            try simp only [Fin.val_castSucc] at ha hb ⊢
            have := hGt 0; have := hGt 2
            try split_ifs at ha hb ⊢
            all_goals omega }
      · rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
          ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          { cases Sum.inr.inj h1
            cases Sum.inr.inj h2
            dsimp only [tG, tS, tBr, btAct, btOr, firstBag, lastBag] at ha hb ⊢
            try simp only [Fin.val_castSucc] at ha hb ⊢
            try simp only [Fin.val_succ, Nat.add_sub_cancel] at ha hb ⊢
            have := hGt 0; have := hGt 1
            try split_ifs at ha hb ⊢
            all_goals omega }
      · have hk4 : k.val < 4 := k.isLt
        unfold condEqEdges at hc
        split_ifs at hc <;>
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          { cases Sum.inr.inj h1
            cases Sum.inr.inj h2
            dsimp only [tG, tP, tBr, btAct, btPin, firstBag, lastBag] at ha hb ⊢
            have := hGt 0; have := hGt 1; have := hGt 2; have := hPt k
            omega }
      · have hu't : u'.val < t := u'.isLt
        unfold condEqEdges at hw
        split_ifs at hw <;>
          rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          { cases h1
            first | done |
              { cases Sum.inr.inj h2
                dsimp only [tG, tBr, btAct, btWord, firstBag, lastBag] at ha hb ⊢
                have := hGt 0; have := hGt 1; have := hGt 2
                omega } }
      · cases Sum.inr.inj h1; cases Sum.inr.inj h2
        dsimp only [tBr, btAct, btCarry, firstBag, lastBag] at ha hb ⊢
        simp only [Fin.val_zero] at ha hb ⊢
        split_ifs at ha hb ⊢ <;> omega
      · cases Sum.inr.inj h1; cases Sum.inr.inj h2; have := hGt 0; omega
      · cases Sum.inr.inj h1; cases Sum.inr.inj h2; have := hGt 2; omega
      · have hrlt : r.val < bits := r.isLt
        unfold stepEdges at hs
        split_ifs at hs <;>
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          { cases Sum.inr.inj h1
            cases Sum.inr.inj h2
            dsimp only [tG, tBr, btCarry, btMult, firstBag, lastBag] at ha hb ⊢
            try simp only [Fin.val_castSucc] at ha hb ⊢
            try simp only [Fin.val_succ] at ha hb ⊢
            have := hGt 0; have := hGt 2
            try split_ifs at ha hb ⊢
            all_goals omega }
  · cases isH <;> simp at hrel <;> rcases hrel with ⟨h1, h2⟩ <;>
      { cases h1; cases h2; dsimp only [tP, firstBag, lastBag] at *; omega }

theorem card_filter_fin_le_two {N : ℕ} (S : Finset (Fin N))
    (hgap : ∀ a ∈ S, ∀ b ∈ S, b.val ≤ a.val + 1) : S.card ≤ 2 := by
  by_cases hne : S.Nonempty
  · let V := S.image Fin.val
    have hVne : V.Nonempty := hne.image Fin.val
    let m := V.min' hVne
    have hm_mem : m ∈ V := Finset.min'_mem V hVne
    obtain ⟨a0, ha0, ha0_eq⟩ := Finset.mem_image.mp hm_mem
    have hsub : V ⊆ {m, m + 1} := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      have hle : m ≤ b.val := Finset.min'_le V b.val hx
      have hle2 : b.val ≤ a0.val + 1 := hgap a0 ha0 b hb
      rw [ha0_eq] at hle2
      have hcases : b.val = m ∨ b.val = m + 1 := by omega
      rcases hcases with heq | heq <;> simp [heq]
    have hcard : V.card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    rw [Finset.card_image_of_injective S Fin.val_injective] at hcard
    exact hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

theorem card_filter_fin_le_one {N : ℕ} (S : Finset (Fin N))
    (hgap : ∀ a ∈ S, ∀ b ∈ S, a = b) : S.card ≤ 1 :=
  Finset.card_le_one.mpr hgap

theorem Btag_card_le_30 {m1 t bits : ℕ} (_hm1 : 0 < m1) (hbits : 0 < bits)
    (i : Fin (1 + m1 * (6 + t + bits)))
    [DecidablePred (fun v : Tag m1 t bits => firstBag m1 t bits v ≤ i.val ∧ i.val ≤ lastBag m1 t bits v)] :
    (Finset.univ.filter (fun v : Tag m1 t bits =>
      firstBag m1 t bits v ≤ i.val ∧ i.val ≤ lastBag m1 t bits v)).card ≤ 30 := by
  classical
  rw [Finset.filter_congr_decidable]
  let pTag (v : Tag m1 t bits) : Prop := firstBag m1 t bits v ≤ i.val ∧ i.val ≤ lastBag m1 t bits v
  let Btag := Finset.univ.filter pTag
  let S3 : Finset (Fin 3) := Finset.univ.filter (fun a => pTag (tG a))
  let S4 : Finset (Fin 4) := Finset.univ.filter (fun k => pTag (tP k))
  let Ss : Finset (Fin (m1 + 1)) := Finset.univ.filter (fun r => pTag (tS r))
  let Sbr : Finset (Fin m1 × BranchTag t bits) := Finset.univ.filter (fun jb => pTag (tBr jb.1 jb.2))
  have hsub_tag : Btag ⊆ S3.image tG ∪
      (S4.image tP ∪ (Ss.image tS ∪ Sbr.image (fun jb => tBr jb.1 jb.2))) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rcases v with a | k | r | jb
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨jb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩)))
  have hS3 : S3.card ≤ 3 := (Finset.card_filter_le _ _).trans (by simp)
  have hS4 : S4.card ≤ 4 := (Finset.card_filter_le _ _).trans (by simp)
  have hSs : Ss.card ≤ 2 := by
    apply card_filter_fin_le_two
    intro r1 hr1 r2 hr2
    rw [Finset.mem_filter] at hr1 hr2
    by_contra hgt
    have hgap : r1.val + 2 ≤ r2.val := by omega
    have hr1_lt : r1.val < m1 := by omega
    have hr2_pos : r2.val ≠ 0 := by omega
    have h1 : lastBag m1 t bits (tS r1) = 1 + r1.val * (6 + t + bits) := by
      dsimp only [tS, lastBag]; simp [hr1_lt]
    have h2 : firstBag m1 t bits (tS r2) = 1 + (r2.val - 1) * (6 + t + bits) := by
      dsimp only [tS, firstBag]; simp [hr2_pos]
    have hmul : (r1.val + 1) * (6 + t + bits) ≤ (r2.val - 1) * (6 + t + bits) :=
      Nat.mul_le_mul_right _ (by omega)
    have hstr : (r1.val + 1) * (6 + t + bits) = r1.val * (6 + t + bits) + (6 + t + bits) := by ring
    have h1i : i.val ≤ lastBag m1 t bits (tS r1) := hr1.2.2
    have h2i : firstBag m1 t bits (tS r2) ≤ i.val := hr2.2.1
    omega
  have hSbr : Sbr.card ≤ 17 := by
    by_cases hne_br : Sbr.Nonempty
    · obtain ⟨⟨j0, bt0⟩, hjb0⟩ := hne_br
      have hjb0' := (Finset.mem_filter.mp hjb0).2
      have hj0_bound := tBr_bag_range hbits j0 bt0 i.val hjb0'.1 hjb0'.2
      have hj_uniq : ∀ jb ∈ Sbr, jb.1 = j0 := by
        rintro ⟨j1, bt1⟩ hjb1
        have hjb1' := (Finset.mem_filter.mp hjb1).2
        have hj1_bound := tBr_bag_range hbits j1 bt1 i.val hjb1'.1 hjb1'.2
        apply Fin.ext
        by_contra hne
        rcases Nat.lt_or_gt.mp hne with hlt | hlt
        · have : (j1.val + 1) * (6 + t + bits) ≤ j0.val * (6 + t + bits) :=
            Nat.mul_le_mul_right _ hlt
          omega
        · have : (j0.val + 1) * (6 + t + bits) ≤ j1.val * (6 + t + bits) :=
            Nat.mul_le_mul_right _ hlt
          omega
      let Bfilt : Finset (BranchTag t bits) := Finset.univ.filter (fun bt => pTag (tBr j0 bt))
      have hSbr_le : Sbr.card ≤ Bfilt.card := by
        apply Finset.card_le_card_of_injOn Prod.snd
        · intro ⟨j, bt⟩ hmem
          simp only [Finset.mem_coe, Bfilt, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hj_uniq (j, bt) hmem]; exact (Finset.mem_filter.mp hmem).2
        · intro a ha b hb hab
          ext
          · exact Fin.ext_iff.mp ((hj_uniq a ha).trans (hj_uniq b hb).symm)
          · exact hab
      let B_act : Finset Unit := Finset.univ.filter (fun _ => pTag (tBr j0 btAct))
      let B_nand : Finset (Fin 3) := Finset.univ.filter (fun q => pTag (tBr j0 (btNand q)))
      let B_or : Finset (Fin 3) := Finset.univ.filter (fun q => pTag (tBr j0 (btOr q)))
      let B_pin : Finset (Fin 4 × Fin 3) := Finset.univ.filter (fun q => pTag (tBr j0 (btPin q.1 q.2)))
      let B_word : Finset (Fin t × Fin 3) := Finset.univ.filter (fun q => pTag (tBr j0 (btWord q.1 q.2)))
      let B_carry : Finset (Fin (bits + 1)) := Finset.univ.filter (fun r => pTag (tBr j0 (btCarry r)))
      let B_mult : Finset (Fin bits × Fin 2) := Finset.univ.filter (fun q => pTag (tBr j0 (btMult q.1 q.2)))
      have hBsub : Bfilt ⊆ B_act.image (fun _ => btAct) ∪ (B_nand.image btNand ∪
          (B_or.image btOr ∪ (B_pin.image (fun q => btPin q.1 q.2) ∪
          (B_word.image (fun q => btWord q.1 q.2) ∪ (B_carry.image btCarry ∪
          B_mult.image (fun q => btMult q.1 q.2)))))) := by
        intro bt hbt
        rw [Finset.mem_filter] at hbt
        rcases bt with ⟨⟩ | q | q | ⟨k, c⟩ | ⟨u, c⟩ | r | ⟨r, c⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt.2⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt.2⟩, rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt.2⟩, rfl⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(k, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt.2⟩, rfl⟩))))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt.2⟩, rfl⟩)))))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt.2⟩, rfl⟩))))))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt.2⟩, rfl⟩))))))
      have h1 : B_act.card ≤ 1 := (Finset.card_filter_le _ _).trans (by simp)
      have h2 : B_nand.card ≤ 3 := (Finset.card_filter_le _ _).trans (by simp)
      have h3 : B_or.card ≤ 3 := (Finset.card_filter_le _ _).trans (by simp)
      have h4 : B_pin.card ≤ 3 := by
        let K : Finset (Fin 4) := Finset.univ.filter (fun k => ∃ c : Fin 3, (k, c) ∈ B_pin)
        have hK1 : K.card ≤ 1 := by
          apply card_filter_fin_le_one
          intro k1 hk1 k2 hk2
          obtain ⟨c1, hc1⟩ := (Finset.mem_filter.mp hk1).2
          obtain ⟨c2, hc2⟩ := (Finset.mem_filter.mp hk2).2
          have hm1' := (Finset.mem_filter.mp hc1).2
          have hm2' := (Finset.mem_filter.mp hc2).2
          dsimp only [pTag, tBr, btPin, firstBag, lastBag] at hm1' hm2'
          exact Fin.ext (by omega)
        have hsubK : B_pin ⊆ K ×ˢ (Finset.univ : Finset (Fin 3)) := by
          intro ⟨k, c⟩ hmem
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hmem⟩⟩, Finset.mem_univ _⟩
        calc B_pin.card ≤ (K ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_le_card hsubK
          _ = K.card * 3 := by simp
          _ ≤ 1 * 3 := Nat.mul_le_mul_right _ hK1
          _ = 3 := by simp
      have h5 : B_word.card ≤ 3 := by
        let U : Finset (Fin t) := Finset.univ.filter (fun u => ∃ c : Fin 3, (u, c) ∈ B_word)
        have hU1 : U.card ≤ 1 := by
          apply card_filter_fin_le_one
          intro u1 hu1 u2 hu2
          obtain ⟨c1, hc1⟩ := (Finset.mem_filter.mp hu1).2
          obtain ⟨c2, hc2⟩ := (Finset.mem_filter.mp hu2).2
          have hm1' := (Finset.mem_filter.mp hc1).2
          have hm2' := (Finset.mem_filter.mp hc2).2
          dsimp only [pTag, tBr, btWord, firstBag, lastBag] at hm1' hm2'
          exact Fin.ext (by omega)
        have hsubU : B_word ⊆ U ×ˢ (Finset.univ : Finset (Fin 3)) := by
          intro ⟨u, c⟩ hmem
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hmem⟩⟩, Finset.mem_univ _⟩
        calc B_word.card ≤ (U ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_le_card hsubU
          _ = U.card * 3 := by simp
          _ ≤ 1 * 3 := Nat.mul_le_mul_right _ hU1
          _ = 3 := by simp
      have h6 : B_carry.card ≤ 2 := by
        apply card_filter_fin_le_two
        intro r1 hr1 r2 hr2
        rw [Finset.mem_filter] at hr1 hr2
        by_contra hgt
        have hm1' : i.val ≤ lastBag m1 t bits (tBr j0 (btCarry r1)) := hr1.2.2
        have hm2' : firstBag m1 t bits (tBr j0 (btCarry r2)) ≤ i.val := hr2.2.1
        have h1_le : lastBag m1 t bits (tBr j0 (btCarry r1)) ≤ 1 + j0.val * (6 + t + bits) + 6 + t + r1.val := by
          dsimp only [tBr, btCarry, lastBag]; split_ifs <;> omega
        have h2_ge : 1 + j0.val * (6 + t + bits) + 5 + t + r2.val = firstBag m1 t bits (tBr j0 (btCarry r2)) := by
          dsimp only [tBr, btCarry, firstBag]; split_ifs <;> omega
        omega
      have h7 : B_mult.card ≤ 2 := by
        let R : Finset (Fin bits) := Finset.univ.filter (fun r => ∃ c : Fin 2, (r, c) ∈ B_mult)
        have hR1 : R.card ≤ 1 := by
          apply card_filter_fin_le_one
          intro r1 hr1 r2 hr2
          obtain ⟨c1, hc1⟩ := (Finset.mem_filter.mp hr1).2
          obtain ⟨c2, hc2⟩ := (Finset.mem_filter.mp hr2).2
          have hm1' := (Finset.mem_filter.mp hc1).2
          have hm2' := (Finset.mem_filter.mp hc2).2
          dsimp only [pTag, tBr, btMult, firstBag, lastBag] at hm1' hm2'
          exact Fin.ext (by omega)
        have hsubR : B_mult ⊆ R ×ˢ (Finset.univ : Finset (Fin 2)) := by
          intro ⟨r, c⟩ hmem
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hmem⟩⟩, Finset.mem_univ _⟩
        calc B_mult.card ≤ (R ×ˢ (Finset.univ : Finset (Fin 2))).card := Finset.card_le_card hsubR
          _ = R.card * 2 := by simp
          _ ≤ 1 * 2 := Nat.mul_le_mul_right _ hR1
          _ = 2 := by simp
      have hBcard : Bfilt.card ≤ 17 := by
        calc Bfilt.card ≤ (B_act.image (fun _ => btAct (t := t) (bits := bits))).card +
            ((B_nand.image btNand).card + ((B_or.image btOr).card +
            ((B_pin.image (fun q => btPin q.1 q.2)).card +
            ((B_word.image (fun q => btWord q.1 q.2)).card +
            ((B_carry.image btCarry).card + (B_mult.image (fun q => btMult q.1 q.2)).card))))) := by
              refine (Finset.card_le_card hBsub).trans ?_
              refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
              refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
              refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
              refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
              refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
              exact Finset.card_union_le _ _
          _ ≤ B_act.card + (B_nand.card + (B_or.card + (B_pin.card + (B_word.card + (B_carry.card + B_mult.card))))) := by
              gcongr <;> exact Finset.card_image_le
          _ ≤ 17 := by omega
      exact hSbr_le.trans hBcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_br]; simp
  calc Btag.card ≤ (S3.image tG).card + ((S4.image tP).card +
        ((Ss.image tS).card + (Sbr.image (fun jb => tBr jb.1 jb.2)).card)) := by
          refine (Finset.card_le_card hsub_tag).trans ?_
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
          exact Finset.card_union_le _ _
    _ ≤ S3.card + (S4.card + (Ss.card + Sbr.card)) := by
          gcongr <;> exact Finset.card_image_le
    _ ≤ 30 := by omega

theorem narrow_branches {m1 t bits q : ℕ} (hm1 : 0 < m1) (hm1q : m1 ≤ q + 1) (hbits : 0 < bits)
    (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool) (z_list : Fin m1 → ℕ) :
    let h := Fintype.card (Tag m1 t bits)
    let tag : Tag m1 t bits ≃ Fin h := Fintype.equivFin (Tag m1 t bits)
    let trans : Vtx m1 t bits ≃ Fin t ⊕ Fin h := Equiv.sumCongr (Equiv.refl _) tag
    let G := SimpleGraph.comap trans.symm (mkGraph (gbRel x_list eps z_list false))
    let H := SimpleGraph.comap trans.symm (mkGraph (gbRel x_list eps z_list true))
    let E := fun v w => G.Adj v w ∨ H.Adj v w
    (∀ u v : Fin t, ¬ E (.inl u) (.inl v)) ∧
    ∃ (l : ℕ) (B : Fin l → Finset (Fin h)),
      h + l ≤ 30 * (1 + (q + 1) * (t + bits + 1)) ∧
      (∀ v, ∃ i, v ∈ B i) ∧
      (∀ u v : Fin h, E (.inr u) (.inr v) → ∃ i, u ∈ B i ∧ v ∈ B i) ∧
      (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ B i → v ∈ B k → v ∈ B j) ∧
      (∀ i, (B i).card ≤ 30 ∧
        ∀ u1 u2 : Fin t, (∃ v ∈ B i, E (.inl u1) (.inr v)) → (∃ v ∈ B i, E (.inl u2) (.inr v)) → u1 = u2) := by
  intro h tag trans G H E
  refine ⟨?_, ?_⟩
  · intro u v hE
    rcases hE with ⟨_, hG | hG⟩ | ⟨_, hH | hH⟩
    · exact no_inl_gbRel x_list eps z_list false u v (by simpa [trans] using hG)
    · exact no_inl_gbRel x_list eps z_list false v u (by simpa [trans] using hG)
    · exact no_inl_gbRel x_list eps z_list true u v (by simpa [trans] using hH)
    · exact no_inl_gbRel x_list eps z_list true v u (by simpa [trans] using hH)
  let l := 1 + m1 * (6 + t + bits)
  let Btag : Fin l → Finset (Tag m1 t bits) := fun i =>
    Finset.univ.filter (fun v => firstBag m1 t bits v ≤ i.val ∧ i.val ≤ lastBag m1 t bits v)
  let B : Fin l → Finset (Fin h) := fun i => (Btag i).map tag.toEmbedding
  refine ⟨l, B, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : h = 8 + m1 + m1 * (20 + 3 * t + 3 * bits) := by
      dsimp only [h, Tag, BranchTag]
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_unit]
      ring
    have hl : l = 1 + m1 * (6 + t + bits) := rfl
    have hsum_le : h + l ≤ 9 + m1 * (27 + 4 * t + 4 * bits) := by
      rw [hh, hl]; ring_nf; omega
    have hm1_le : m1 * (27 + 4 * t + 4 * bits) ≤ (q + 1) * (27 + 4 * t + 4 * bits) :=
      Nat.mul_le_mul_right _ hm1q
    nlinarith
  · intro v
    have hv := firstBag_le_lastBag hm1 hbits (tag.symm v)
    refine ⟨⟨firstBag m1 t bits (tag.symm v), by dsimp only [l]; omega⟩, ?_⟩
    rw [Finset.mem_map]
    refine ⟨tag.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hv.1⟩, ?_⟩
    simp
  · intro u v hE
    have hE_rel : gbRel x_list eps z_list false (.inr (tag.symm u)) (.inr (tag.symm v)) ∨
        gbRel x_list eps z_list false (.inr (tag.symm v)) (.inr (tag.symm u)) ∨
        gbRel x_list eps z_list true (.inr (tag.symm u)) (.inr (tag.symm v)) ∨
        gbRel x_list eps z_list true (.inr (tag.symm v)) (.inr (tag.symm u)) := by
      rcases hE with ⟨_, hG | hG⟩ | ⟨_, hH | hH⟩
      · left; simpa [trans] using hG
      · right; left; simpa [trans] using hG
      · right; right; left; simpa [trans] using hH
      · right; right; right; simpa [trans] using hH
    have hbound : firstBag m1 t bits (tag.symm u) ≤ lastBag m1 t bits (tag.symm v) ∧
        firstBag m1 t bits (tag.symm v) ≤ lastBag m1 t bits (tag.symm u) := by
      rcases hE_rel with hr | hr | hr | hr
      · exact gbRel_bag_overlap hm1 hbits x_list eps z_list false _ _ hr
      · exact (gbRel_bag_overlap hm1 hbits x_list eps z_list false _ _ hr).symm
      · exact gbRel_bag_overlap hm1 hbits x_list eps z_list true _ _ hr
      · exact (gbRel_bag_overlap hm1 hbits x_list eps z_list true _ _ hr).symm
    let idx := max (firstBag m1 t bits (tag.symm u)) (firstBag m1 t bits (tag.symm v))
    have hu := firstBag_le_lastBag hm1 hbits (tag.symm u)
    have hv := firstBag_le_lastBag hm1 hbits (tag.symm v)
    have hidx_lt : idx < l := by dsimp [idx, l]; omega
    refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
    · rw [Finset.mem_map]; refine ⟨tag.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · exact le_max_left _ _
      · dsimp [idx]; omega
    · rw [Finset.mem_map]; refine ⟨tag.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
      · exact le_max_right _ _
      · dsimp [idx]; omega
  · intro i j k hij hjk v hvi hvk
    rw [Finset.mem_map] at hvi hvk ⊢
    rcases hvi with ⟨a, ha, rfl⟩
    rcases hvk with ⟨b, hb, hab⟩
    have heq : a = b := (tag.injective hab).symm
    subst heq
    rw [Finset.mem_filter] at ha hb
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
    · have : i.val ≤ j.val := hij; omega
    · have : j.val ≤ k.val := hjk; omega
  · intro i
    constructor
    · rw [Finset.card_map]
      exact Btag_card_le_30 hm1 hbits i
    · rintro u1 u2 ⟨v1, hv1, hE1⟩ ⟨v2, hv2, hE2⟩
      rw [Finset.mem_map] at hv1 hv2
      rcases hv1 with ⟨a1, ha1, rfl⟩
      rcases hv2 with ⟨a2, ha2, rfl⟩
      rw [Finset.mem_filter] at ha1 ha2
      have hnbr : ∀ (u : Fin t) (a : Tag m1 t bits),
          E (.inl u) (.inr (tag a)) → ∃ j : Fin m1, ∃ idx : Fin 3, a = tBr j (btWord u idx) := by
        intro u a hE'
        rcases hE' with ⟨_, hG | hG⟩ | ⟨_, hH | hH⟩
        · exact gbRel_inl_nbr x_list eps z_list false u a (Or.inl (by simpa [trans] using hG))
        · exact gbRel_inl_nbr x_list eps z_list false u a (Or.inr (by simpa [trans] using hG))
        · exact gbRel_inl_nbr x_list eps z_list true u a (Or.inl (by simpa [trans] using hH))
        · exact gbRel_inl_nbr x_list eps z_list true u a (Or.inr (by simpa [trans] using hH))
      obtain ⟨j1, idx1, rfl⟩ := hnbr u1 a1 hE1
      obtain ⟨j2, idx2, rfl⟩ := hnbr u2 a2 hE2
      have hj1 := tBr_bag_range hbits j1 (btWord u1 idx1) i.val ha1.2.1 ha1.2.2
      have hj2 := tBr_bag_range hbits j2 (btWord u2 idx2) i.val ha2.2.1 ha2.2.2
      have hj_eq : j1 = j2 := by
        apply Fin.ext
        by_contra hne
        rcases Nat.lt_or_gt.mp hne with hlt | hlt
        · have : (j1.val + 1) * (6 + t + bits) ≤ j2.val * (6 + t + bits) :=
            Nat.mul_le_mul_right _ hlt
          omega
        · have : (j2.val + 1) * (6 + t + bits) ≤ j1.val * (6 + t + bits) :=
            Nat.mul_le_mul_right _ hlt
          omega
      subst hj_eq
      have hb1 : i.val = 1 + j1.val * (6 + t + bits) + 5 + u1.val := by
        have := ha1.2.1; have := ha1.2.2; dsimp only [tBr, btWord, firstBag, lastBag] at *; omega
      have hb2 : i.val = 1 + j1.val * (6 + t + bits) + 5 + u2.val := by
        have := ha2.2.1; have := ha2.2.2; dsimp only [tBr, btWord, firstBag, lastBag] at *; omega
      exact Fin.ext (by omega)


def rename {t : ℕ} (σ : Equiv.Perm C) (x : Fin t → C) (v : Fin t) : C := σ (x v)

theorem rename_one {t : ℕ} (x : Fin t → C) : rename 1 x = x := rfl

theorem rename_mul {t : ℕ} (σ τ : Equiv.Perm C) (x : Fin t → C) :
    rename σ (rename τ x) = rename (σ * τ) x := rfl

def orb {t : ℕ} (x : Fin t → C) : Finset (Fin t → C) :=
  Finset.univ.image (fun σ : Equiv.Perm C => rename σ x)

theorem mem_orb_self {t : ℕ} (x : Fin t → C) : x ∈ orb x :=
  Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩

theorem mem_orb_iff {t : ℕ} {x y : Fin t → C} :
    y ∈ orb x ↔ ∃ σ : Equiv.Perm C, rename σ x = y := by
  simp [orb]

theorem orb_eq_of_mem {t : ℕ} {x y : Fin t → C} (h : y ∈ orb x) : orb y = orb x := by
  obtain ⟨σ, rfl⟩ := mem_orb_iff.mp h
  ext z
  simp only [mem_orb_iff]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ * σ, rfl⟩
  · rintro ⟨τ, rfl⟩
    refine ⟨τ * σ⁻¹, ?_⟩
    funext v
    simp [rename]

theorem orb_disjoint_or_eq {t : ℕ} (x y : Fin t → C) :
    orb x = orb y ∨ Disjoint (orb x) (orb y) := by
  by_cases h : (orb x ∩ orb y).Nonempty
  · obtain ⟨z, hz⟩ := h
    rw [Finset.mem_inter] at hz
    left
    exact (orb_eq_of_mem hz.1).symm.trans (orb_eq_of_mem hz.2)
  · right
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact Finset.disjoint_iff_inter_eq_empty.mpr h

noncomputable def rep {t : ℕ} (O : Finset (Fin t → C)) : Fin t → C :=
  if h : O.Nonempty then Classical.choose h else fun _ => 0

theorem rep_mem {t : ℕ} {O : Finset (Fin t → C)} (h : O.Nonempty) : rep O ∈ O := by
  unfold rep
  rw [dite_eq_left h]
  exact Classical.choose_spec h

theorem sum_eq_sum_orbits {t : ℕ} (f : (Fin t → C) → ℤ)
    (hf : ∀ σ x, f (rename σ x) = f x) :
    let Orbits : Finset (Finset (Fin t → C)) := Finset.univ.image orb
    (∑ x : Fin t → C, f x) = ∑ O ∈ Orbits, (O.card : ℤ) * f (rep O) := by
  intro Orbits
  have hpart : (Finset.univ : Finset (Fin t → C)) = Orbits.biUnion id := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, id_eq, true_iff, Orbits]
    exact ⟨orb x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, mem_orb_self x⟩
  have hdisj : Set.PairwiseDisjoint (Orbits : Set (Finset (Fin t → C))) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hO₂
    rcases orb_disjoint_or_eq x₁ x₂ with heq | hdis
    · exact absurd heq hne
    · exact hdis
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun O hO => ?_
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hO
  have hne : (orb x).Nonempty := ⟨x, mem_orb_self x⟩
  have hrep : rep (orb x) ∈ orb x := rep_mem hne
  have horb : orb (rep (orb x)) = orb x := orb_eq_of_mem hrep
  have hconst : ∀ y ∈ orb x, f y = f (rep (orb x)) := by
    intro y hy
    rw [← horb] at hy
    obtain ⟨σ, rfl⟩ := mem_orb_iff.mp hy
    exact hf σ _
  simp only [id_eq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

theorem caratheodory_pos {q : ℕ} {α : Type} [DecidableEq α]
    (S : Finset α) (w : α → (Fin q → ℚ)) (v0 : Fin q → ℚ)
    (hrep : ∃ c : α → ℚ, (∀ a ∈ S, 0 < c a) ∧ ∑ a ∈ S, c a • w a = -v0) :
    ∃ A : Finset α, A ⊆ S ∧ LinearIndependent ℚ (fun a : A => w a.1) ∧
      ∃ c : α → ℚ, (∀ a ∈ A, 0 < c a) ∧ ∑ a ∈ A, c a • w a = -v0 := by
  classical
  let Cands := S.powerset.filter (fun A => ∃ c : α → ℚ, (∀ a ∈ A, 0 < c a) ∧ ∑ a ∈ A, c a • w a = -v0)
  have hSne : Cands.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, hrep⟩⟩
  obtain ⟨A, hAC, hAmin⟩ := Finset.exists_min_image Cands Finset.card hSne
  rw [Finset.mem_filter, Finset.mem_powerset] at hAC
  obtain ⟨hAS, c, hcpos, hcsum⟩ := hAC
  refine ⟨A, hAS, ?_, c, hcpos, hcsum⟩
  by_contra hnot
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨d0, hd0_sum, a0, ha0_ne⟩ := hnot
  have hex_pos : ∃ d : A → ℚ, (∑ a : A, d a • w a.1 = 0) ∧ ∃ a : A, 0 < d a := by
    by_cases hlt : 0 < d0 a0
    · exact ⟨d0, hd0_sum, a0, hlt⟩
    · refine ⟨fun a => -d0 a, ?_, a0, ?_⟩
      · simp only [neg_smul, Finset.sum_neg_distrib]; exact neg_eq_zero.mpr hd0_sum
      · have hle : d0 a0 ≤ 0 := le_of_not_gt hlt
        exact neg_pos.mpr (lt_of_le_of_ne hle ha0_ne)
  obtain ⟨d, hd_sum, a_pos, ha_pos⟩ := hex_pos
  let Pos : Finset A := Finset.univ.filter (fun a : A => 0 < d a)
  have hPne : Pos.Nonempty := ⟨a_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_pos⟩⟩
  let ratios := Pos.image (fun a : A => c a.1 / d a)
  have hRne : ratios.Nonempty := hPne.image _
  let μ := ratios.min' hRne
  have hμ_mem : μ ∈ ratios := Finset.min'_mem ratios hRne
  obtain ⟨a_star, ha_starP, hμ_eq⟩ := Finset.mem_image.mp hμ_mem
  have ha_star_pos : 0 < d a_star := (Finset.mem_filter.mp ha_starP).2
  have hμ_pos : 0 < μ := by rw [← hμ_eq]; exact div_pos (hcpos a_star.1 a_star.2) ha_star_pos
  let c' : α → ℚ := fun x =>
    if hx : x ∈ A then c x - μ * d ⟨x, hx⟩ else 0
  have hc'_nonneg : ∀ x ∈ A, 0 ≤ c' x := by
    intro x hx
    dsimp only [c']
    rw [dite_eq_left hx]
    by_cases hdx : 0 < d ⟨x, hx⟩
    · have hmem : c x / d ⟨x, hx⟩ ∈ ratios :=
        Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdx⟩, rfl⟩
      have hle : μ ≤ c x / d ⟨x, hx⟩ := Finset.min'_le ratios _ hmem
      have hmul : μ * d ⟨x, hx⟩ ≤ c x := (le_div_iff₀ hdx).mp hle
      linarith
    · have hle : d ⟨x, hx⟩ ≤ 0 := le_of_not_gt hdx
      have h1 : μ * d ⟨x, hx⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ_pos.le hle
      have h2 : 0 < c x := hcpos x hx
      linarith
  have hc'_star : c' a_star.1 = 0 := by
    dsimp only [c']
    rw [dite_eq_left a_star.2, ← hμ_eq, div_mul_cancel₀ _ ha_star_pos.ne']
    exact sub_self _
  let A' := A.filter (fun x => 0 < c' x)
  have hA'_sub : A' ⊆ A.erase a_star.1 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_erase]
    refine ⟨?_, hx.1⟩
    intro heq
    rw [heq, hc'_star] at hx
    exact lt_irrefl 0 hx.2
  have hA'_sum : ∑ x ∈ A', c' x • w x = -v0 := by
    have hsum1 : ∑ x ∈ A', c' x • w x = ∑ x ∈ A, c' x • w x := by
      rw [← Finset.sum_filter_add_sum_filter_not A (fun x => 0 < c' x) (fun x => c' x • w x)]
      have hzero : ∑ x ∈ A.filter (fun x => ¬ 0 < c' x), c' x • w x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_filter] at hx
        have hle : c' x ≤ 0 := le_of_not_gt hx.2
        have hge : 0 ≤ c' x := hc'_nonneg x hx.1
        rw [le_antisymm hle hge, zero_smul]
      rw [hzero, add_zero]
    rw [hsum1]
    have hsum2 : ∑ x ∈ A, c' x • w x = (∑ x ∈ A, c x • w x) - μ • ∑ a : A, d a • w a.1 := by
      have hlhs : ∑ x ∈ A, c' x • w x = ∑ a : A, c' a.1 • w a.1 := by
        symm
        exact Finset.sum_coe_sort A (fun x => c' x • w x)
      have hrhs : ∑ x ∈ A, c x • w x = ∑ a : A, c a.1 • w a.1 := by
        symm
        exact Finset.sum_coe_sort A (fun x => c x • w x)
      rw [hlhs, hrhs, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [c']
      rw [dite_eq_left a.2, sub_smul, mul_smul]
    rw [hsum2, hcsum, hd_sum, smul_zero, sub_zero]
  have hA'_C : A' ∈ Cands := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨(Finset.filter_subset _ _).trans hAS, c', fun a ha => (Finset.mem_filter.mp ha).2, hA'_sum⟩
  have hle_card := hAmin A' hA'_C
  have hlt_card : A'.card < A.card :=
    (Finset.card_le_card hA'_sub).trans_lt (Finset.card_erase_lt_of_mem a_star.2)
  omega

theorem exists_det_ne_zero : ∀ (m q : ℕ) (v : Fin m → (Fin q → ℚ)),
    LinearIndependent ℚ v →
    ∃ r : Fin m ↪ Fin q, (Matrix.of (fun i j : Fin m => v j (r i))).det ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro q v _
    refine ⟨⟨Fin.elim0, fun a _ _ => Fin.elim0 a⟩, ?_⟩
    simp [Matrix.det_fin_zero]
  | succ m ih =>
    intro q v hv
    have hv' : LinearIndependent ℚ (fun i : Fin m => v i.succ) :=
      hv.comp Fin.succ (Fin.succ_injective m)
    obtain ⟨r', hdet'⟩ := ih q (fun i => v i.succ) hv'
    let rCons : Fin q → Fin (m + 1) → Fin q := fun k => @Fin.cons m (fun _ => Fin q) k r'
    let M : Fin q → Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := fun k =>
      Matrix.of (fun i j : Fin (m + 1) => v j (rCons k i))
    have hex_k : ∃ k : Fin q, (M k).det ≠ 0 := by
      by_contra hzero
      push Not at hzero
      let c : Fin (m + 1) → ℚ := fun j =>
        (-1 : ℚ) ^ (j : ℕ) *
          ((Matrix.of (fun i : Fin m => fun j' : Fin m => v (j.succAbove j') (r' i)))).det
      have hc0 : c 0 = (Matrix.of (fun i j : Fin m => v j.succ (r' i))).det := by
        simp [c]
      have hsum : ∑ j : Fin (m + 1), c j • v j = 0 := by
        funext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hk := hzero k
        rw [Matrix.det_succ_row_zero] at hk
        rw [← hk]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c, M]
        have hsub : (Matrix.of fun i j => v j (rCons k i)).submatrix Fin.succ j.succAbove =
            Matrix.of (fun i j' : Fin m => v (j.succAbove j') (r' i)) := by
          ext i j'; rfl
        rw [hsub]
        change ((-1 : ℚ) ^ (j : ℕ) * _) * v j k = _
        simp only [Matrix.of_apply, rCons, Fin.cons_zero]
        ring
      have hci : ∀ j, c j = 0 := (Fintype.linearIndependent_iff.mp hv) c hsum
      have := hci 0
      rw [hc0] at this
      exact hdet' this
    obtain ⟨k, hk_det⟩ := hex_k
    have hk_notin : ∀ i : Fin m, r' i ≠ k := by
      intro i hik
      apply hk_det
      apply Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
      funext j
      simp [M, rCons, hik]
    let rFun : Fin (m + 1) → Fin q := rCons k
    have hrInj : Function.Injective rFun := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ b' =>
          exfalso
          exact hk_notin b' (by simpa [rFun, rCons] using hab.symm)
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          exfalso
          exact hk_notin a' (by simpa [rFun, rCons] using hab)
        | succ b' =>
          exact congrArg Fin.succ (r'.injective (by simpa [rFun, rCons] using hab))
    exact ⟨⟨rFun, hrInj⟩, hk_det⟩

theorem cramer_kernel_bound {m q b : ℕ} (hmq : m ≤ q)
    (Mℤ : Matrix (Fin m) (Fin (m + 1)) ℤ)
    (hM_bound : ∀ i j, (Mℤ i j).natAbs < 2 ^ (b + 3))
    (B : Matrix (Fin m) (Fin m) ℚ)
    (hB_eq : B = (Mℤ.submatrix id Fin.succ).map (Int.cast : ℤ → ℚ))
    (hB_det : B.det ≠ 0)
    (u : Fin (m + 1) → ℚ) (hu0 : u 0 = 1) (hupos : ∀ j, 0 < u j)
    (hu_ker : ∀ i : Fin m, ∑ j : Fin (m + 1), (Mℤ i j : ℚ) * u j = 0) :
    let bits := (q + 1) * (b + Nat.log 2 (q + 1) + 5)
    let z_int : Fin (m + 1) → ℤ := fun j => (-1 : ℤ) ^ (j : ℕ) * (Mℤ.submatrix id j.succAbove).det
    (∀ i : Fin m, ∑ j : Fin (m + 1), Mℤ i j * z_int j = 0) ∧
    (∀ j : Fin (m + 1), (z_int j : ℚ) = (z_int 0 : ℚ) * u j) ∧
    (∀ j : Fin (m + 1), 0 < (z_int j).natAbs ∧ (z_int j).natAbs < 2 ^ bits) ∧
    (∃ σ₀ : ℤ, (σ₀ = 1 ∨ σ₀ = -1) ∧ ∀ j : Fin (m + 1), ((z_int j).natAbs : ℤ) = σ₀ * z_int j) := by
  intro bits z_int
  have hkerℤ : ∀ i : Fin m, ∑ j : Fin (m + 1), Mℤ i j * z_int j = 0 := by
    intro i
    let N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.of (fun r c => Fin.cases (Mℤ i c) (fun r' => Mℤ r' c) r)
    have hdet0 : N.det = 0 := by
      apply Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
      funext c
      rfl
    rw [Matrix.det_succ_row_zero] at hdet0
    rw [← hdet0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : N.submatrix Fin.succ j.succAbove = Mℤ.submatrix id j.succAbove := by
      ext r c; rfl
    rw [hsub]
    dsimp only [z_int, N, Matrix.of_apply]
    simp only [Fin.cases_zero]
    ring
  have hprop : ∀ j : Fin (m + 1), (z_int j : ℚ) = (z_int 0 : ℚ) * u j := by
    let vℚ : Fin (m + 1) → ℚ := fun j => (z_int j : ℚ) - (z_int 0 : ℚ) * u j
    have hv0 : vℚ 0 = 0 := by simp [vℚ, hu0]
    have hB_mv : Matrix.mulVec B (fun k : Fin m => vℚ k.succ) = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have h1 : ∑ j : Fin (m + 1), (Mℤ i j : ℚ) * (z_int j : ℚ) = 0 := by
        have h := congrArg (Int.cast : ℤ → ℚ) (hkerℤ i)
        simpa using h
      have h2 : ∑ j : Fin (m + 1), (Mℤ i j : ℚ) * vℚ j = 0 := by
        calc ∑ j : Fin (m + 1), (Mℤ i j : ℚ) * ((z_int j : ℚ) - (z_int 0 : ℚ) * u j)
            = (∑ j, (Mℤ i j : ℚ) * (z_int j : ℚ)) -
                (z_int 0 : ℚ) * (∑ j, (Mℤ i j : ℚ) * u j) := by
              simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 - (z_int 0 : ℚ) * 0 := by rw [h1, hu_ker i]
          _ = 0 := by ring
      rw [Fin.sum_univ_succ, hv0, mul_zero, zero_add] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hB_eq]
      rfl
    have hv_succ : (fun k : Fin m => vℚ k.succ) = 0 := by
      have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
      calc (fun k : Fin m => vℚ k.succ)
          = Matrix.mulVec (1 : Matrix (Fin m) (Fin m) ℚ) (fun k : Fin m => vℚ k.succ) := (Matrix.one_mulVec _).symm
        _ = Matrix.mulVec (B⁻¹ * B) (fun k : Fin m => vℚ k.succ) := by rw [Matrix.nonsing_inv_mul B hunit]
        _ = Matrix.mulVec B⁻¹ (Matrix.mulVec B (fun k : Fin m => vℚ k.succ)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Matrix.mulVec B⁻¹ 0 := by rw [hB_mv]
        _ = 0 := Matrix.mulVec_zero _
    intro j
    cases j using Fin.cases with
    | zero =>
      have := hv0
      dsimp only [vℚ] at this
      linarith
    | succ k =>
      have := congrFun hv_succ k
      dsimp only [vℚ, Pi.zero_apply] at this
      linarith
  have hz0_ne : z_int 0 ≠ 0 := by
    intro h0
    apply hB_det
    have hq : (z_int 0 : ℚ) = B.det := by
      dsimp only [z_int]
      have hsucc : (0 : Fin (m + 1)).succAbove = Fin.succ := rfl
      rw [Fin.val_zero, pow_zero, one_mul, hB_eq, hsucc]
      simpa using RingHom.map_det (Int.castRingHom ℚ) (Mℤ.submatrix id Fin.succ)
    rw [← hq, h0, Int.cast_zero]
  have hpos_bnd : ∀ j : Fin (m + 1), 0 < (z_int j).natAbs ∧ (z_int j).natAbs < 2 ^ bits := by
    intro j
    constructor
    · rw [Int.natAbs_pos]
      intro hj0
      have h1 := hprop j
      rw [hj0, Int.cast_zero] at h1
      have h0 : (z_int 0 : ℚ) = 0 ∨ u j = 0 := mul_eq_zero.mp h1.symm
      rcases h0 with h0 | h0
      · exact hz0_ne (Int.cast_eq_zero.mp h0)
      · exact (hupos j).ne' h0
    · let A := Mℤ.submatrix id j.succAbove
      have hdet_nat : (z_int j).natAbs = A.det.natAbs := by
        dsimp only [z_int, A]
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
      have hdet_le : A.det.natAbs ≤ m.factorial * (2 ^ (b + 3)) ^ m := by
        rw [Matrix.det_apply]
        have htri : (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i).natAbs ≤
            ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i).natAbs :=
          Int.natAbs_sum_le _ _
        refine htri.trans ?_
        have hterm : ∀ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i).natAbs ≤ (2 ^ (b + 3)) ^ m := by
          intro σ
          have hunit : (Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i).natAbs =
              (∏ i : Fin m, A (σ i) i).natAbs := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
          rw [hunit, Int.natAbs_prod]
          calc ∏ i : Fin m, (A (σ i) i).natAbs
              ≤ ∏ _i : Fin m, 2 ^ (b + 3) := Finset.prod_le_prod fun i _ =>
                Nat.le_of_lt (hM_bound (σ i) (j.succAbove i))
            _ = (2 ^ (b + 3)) ^ m := by simp
        calc ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i).natAbs
            ≤ ∑ _σ : Equiv.Perm (Fin m), (2 ^ (b + 3)) ^ m := Finset.sum_le_sum fun σ _ => hterm σ
          _ = Fintype.card (Equiv.Perm (Fin m)) * (2 ^ (b + 3)) ^ m := by simp
          _ = m.factorial * (2 ^ (b + 3)) ^ m := by rw [Fintype.card_perm, Fintype.card_fin]
      have hlog : q + 1 < 2 ^ (Nat.log 2 (q + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (q + 1)
      have hfact : m.factorial ≤ (2 ^ (Nat.log 2 (q + 1) + 1)) ^ m := by
        calc m.factorial ≤ m ^ m := Nat.factorial_le_pow m
          _ ≤ (q + 1) ^ m := Nat.pow_le_pow_left (by omega) m
          _ ≤ (2 ^ (Nat.log 2 (q + 1) + 1)) ^ m := Nat.pow_le_pow_left hlog.le m
      have hpow_le : m.factorial * (2 ^ (b + 3)) ^ m ≤ 2 ^ (m * (b + Nat.log 2 (q + 1) + 4)) := by
        calc m.factorial * (2 ^ (b + 3)) ^ m
            ≤ (2 ^ (Nat.log 2 (q + 1) + 1)) ^ m * (2 ^ (b + 3)) ^ m := Nat.mul_le_mul_right _ hfact
          _ = 2 ^ (m * (Nat.log 2 (q + 1) + 1)) * 2 ^ (m * (b + 3)) := by
              rw [← pow_mul, ← pow_mul, Nat.mul_comm m _, Nat.mul_comm m _]
          _ = 2 ^ (m * (Nat.log 2 (q + 1) + 1) + m * (b + 3)) := (pow_add _ _ _).symm
          _ = 2 ^ (m * (b + Nat.log 2 (q + 1) + 4)) := by congr 1; ring
      have hexp_lt : m * (b + Nat.log 2 (q + 1) + 4) < bits := by
        dsimp only [bits]
        have hm1 : m * (b + Nat.log 2 (q + 1) + 4) ≤ q * (b + Nat.log 2 (q + 1) + 4) :=
          Nat.mul_le_mul_right _ hmq
        nlinarith
      calc (z_int j).natAbs = A.det.natAbs := hdet_nat
        _ ≤ m.factorial * (2 ^ (b + 3)) ^ m := hdet_le
        _ ≤ 2 ^ (m * (b + Nat.log 2 (q + 1) + 4)) := hpow_le
        _ < 2 ^ bits := Nat.pow_lt_pow_right (by decide) hexp_lt
  refine ⟨hkerℤ, hprop, hpos_bnd, ?_⟩
  by_cases hs : 0 < z_int 0
  · refine ⟨1, Or.inl rfl, fun j => ?_⟩
    have hj_pos : 0 < z_int j := by
      have hq : (0 : ℚ) < z_int j := by
        rw [hprop j]
        exact mul_pos (Int.cast_pos.mpr hs) (hupos j)
      exact Int.cast_pos.mp hq
    rw [one_mul, Int.natAbs_of_nonneg hj_pos.le]
  · refine ⟨-1, Or.inr rfl, fun j => ?_⟩
    have hz0_neg : z_int 0 < 0 := lt_of_le_of_ne (le_of_not_gt hs) hz0_ne
    have hj_neg : z_int j < 0 := by
      have hq : (z_int j : ℚ) < 0 := by
        rw [hprop j]
        exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hz0_neg) (hupos j)
      exact Int.cast_lt_zero.mp hq
    omega



theorem cntWrap_comap_tag {m1 t bits : ℕ} (x_list : Fin m1 → Fin t → C) (eps : Fin m1 → Bool)
    (z_list : Fin m1 → ℕ) (isH : Bool) (x : Fin t → C) :
    let h := Fintype.card (Tag m1 t bits)
    let tag : Tag m1 t bits ≃ Fin h := Fintype.equivFin (Tag m1 t bits)
    let trans : Vtx m1 t bits ≃ Fin t ⊕ Fin h := Equiv.sumCongr (Equiv.refl _) tag
    let G := SimpleGraph.comap trans.symm (mkGraph (gbRel x_list eps z_list isH))
    cntWrap G x = count (fun y : Tag m1 t bits → C =>
      Proper (mkGraph (gbRel x_list eps z_list isH)) (Sum.elim x y)) := by
  intro h tag trans G
  unfold cntWrap
  let e : (Fin h → C) ≃ (Tag m1 t bits → C) :=
    { toFun := fun y a => y (tag a)
      invFun := fun f b => f (tag.symm b)
      left_inv := fun y => funext fun b => by simp
      right_inv := fun f => funext fun a => by simp }
  apply count_congr e
  intro y
  have hsum : ∀ w : Vtx m1 t bits, Sum.elim x (e y) w = Sum.elim x y (trans w) := by
    intro w
    rcases w with u | a <;> rfl
  constructor
  · intro hp v w hadj
    rw [hsum v, hsum w]
    apply hp (trans v) (trans w)
    change (mkGraph (gbRel x_list eps z_list isH)).Adj (trans.symm (trans v)) (trans.symm (trans w))
    rwa [trans.symm_apply_apply, trans.symm_apply_apply]
  · intro hp v w hadj
    have hv : Sum.elim x y v = Sum.elim x (e y) (trans.symm v) := by
      rw [hsum, trans.apply_symm_apply]
    have hw : Sum.elim x y w = Sum.elim x (e y) (trans.symm w) := by
      rw [hsum, trans.apply_symm_apply]
    rw [hv, hw]
    exact hp (trans.symm v) (trans.symm w) hadj

theorem part1_clean (t q b : ℕ) (p : Fin q → (Fin t → C) → ℤ)
    (T : (Fin t → C) → Prop) (hTinv : ∀ (σ : Equiv.Perm C) x, T (rename σ x) ↔ T x)
    (hb : ∀ i x, (p i x).natAbs < 2 ^ b)
    (hcol₀ : ∃ (h₀ k₀ : ℕ) (G₀ : SimpleGraph (Fin t ⊕ Fin h₀)) (H₀ : SimpleGraph (Fin t ⊕ Fin k₀)),
      (∀ i, Finset.univ.sum (fun x => (cntWrap G₀ x : ℤ) * p i x) =
        Finset.univ.sum (fun x => (cntWrap H₀ x : ℤ) * p i x)) ∧
      (∃ x, T x ∧ 0 < cntWrap G₀ x) ∧ (∀ x, T x → cntWrap H₀ x = 0)) :
    let bits := (q + 1) * (b + Nat.log 2 (q + 1) + 5)
    ∃ (h : ℕ) (G H : SimpleGraph (Fin t ⊕ Fin h)),
      ((∀ i, Finset.univ.sum (fun x => (cntWrap G x : ℤ) * p i x) =
        Finset.univ.sum (fun x => (cntWrap H x : ℤ) * p i x)) ∧
       (∃ x, T x ∧ 0 < cntWrap G x) ∧ (∀ x, T x → cntWrap H x = 0)) ∧
      (∃ U : Finset (Fin t → C), U.card ≤ q + 1 ∧ ∀ x, 0 < cntWrap G x + cntWrap H x →
        ∃ y ∈ U, ∃ σ : Equiv.Perm C, rename σ y = x) ∧
      (∃ p4 : Fin 4 ↪ Fin h,
        let edge := fun (i j : Fin 4) (v w : Fin t ⊕ Fin h) =>
          (v = Sum.inr (p4 i) ∧ w = Sum.inr (p4 j)) ∨
          (v = Sum.inr (p4 j) ∧ w = Sum.inr (p4 i))
        ∀ v w, ((G.Adj v w ∧ ¬ H.Adj v w) ↔ edge 0 1 v w) ∧
          ((H.Adj v w ∧ ¬ G.Adj v w) ↔ edge 2 3 v w)) ∧
      (let E := fun v w => G.Adj v w ∨ H.Adj v w
       (∀ u v : Fin t, ¬ E (.inl u) (.inl v)) ∧
       ∃ (l : ℕ) (B : Fin l → Finset (Fin h)),
         h + l ≤ 30 * (1 + (q + 1) * (t + bits + 1)) ∧
         (∀ v, ∃ i, v ∈ B i) ∧
         (∀ u v : Fin h, E (.inr u) (.inr v) → ∃ i, u ∈ B i ∧ v ∈ B i) ∧
         (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ B i → v ∈ B k → v ∈ B j) ∧
         (∀ i, (B i).card ≤ 30 ∧
           ∀ u1 u2 : Fin t, (∃ v ∈ B i, E (.inl u1) (.inr v)) → (∃ v ∈ B i, E (.inl u2) (.inr v)) → u1 = u2)) := by
  classical
  intro bits
  rcases hcol₀ with ⟨h₀, k₀, G₀, H₀, hprobe₀, ⟨x₀, hx₀T, hx₀pos⟩, hzero₀⟩
  let Δ₀ : (Fin t → C) → ℤ := fun x => (cntWrap G₀ x : ℤ) - (cntWrap H₀ x : ℤ)
  let P : Fin q → (Fin t → C) → ℤ := fun i x => ∑ σ : Equiv.Perm C, p i (rename σ x)
  have hΔ_inv : ∀ σ x, Δ₀ (rename σ x) = Δ₀ x := fun σ x => by
    change (cntWrap G₀ (fun v => σ (x v)) : ℤ) - (cntWrap H₀ (fun v => σ (x v)) : ℤ) =
      (cntWrap G₀ x : ℤ) - (cntWrap H₀ x : ℤ)
    rw [cntWrap_rename G₀ σ x, cntWrap_rename H₀ σ x]
  have hP_inv : ∀ i σ x, P i (rename σ x) = P i x := fun i σ x => by
    dsimp only [P]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun τ => by
      change p i (rename τ (rename σ x)) = p i (rename (τ * σ) x)
      rfl)
  have hP_bnd : ∀ i x, (P i x).natAbs < 2 ^ (b + 3) := fun i x => by
    have htri : (P i x).natAbs ≤ ∑ σ : Equiv.Perm C, (p i (rename σ x)).natAbs :=
      Int.natAbs_sum_le _ _
    have hle1 : ∑ σ : Equiv.Perm C, (p i (rename σ x)).natAbs ≤ ∑ _σ : Equiv.Perm C, (2 ^ b - 1) :=
      Finset.sum_le_sum fun σ _ => Nat.le_pred_of_lt (hb i (rename σ x))
    have hcard6 : (Finset.univ : Finset (Equiv.Perm C)).card = 6 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    have hpow8 : 2 ^ (b + 3) = 8 * 2 ^ b := by rw [pow_add]; ring
    have hposb : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have hsum_le : ∑ _σ : Equiv.Perm C, (2 ^ b - 1) = 6 * (2 ^ b - 1) := by
      simp [hcard6]
    omega
  have hΔ_orth : ∀ i : Fin q, ∑ x : Fin t → C, Δ₀ x * P i x = 0 := fun i => by
    calc ∑ x : Fin t → C, Δ₀ x * P i x
        = ∑ x : Fin t → C, ∑ σ : Equiv.Perm C, Δ₀ x * p i (rename σ x) := by
            refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = ∑ σ : Equiv.Perm C, ∑ x : Fin t → C, Δ₀ x * p i (rename σ x) := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm C, ∑ x : Fin t → C, Δ₀ x * p i x := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            let eσ : (Fin t → C) ≃ (Fin t → C) :=
              { toFun := rename σ
                invFun := rename σ.symm
                left_inv := fun x => by funext v; simp [rename]
                right_inv := fun x => by funext v; simp [rename] }
            exact Fintype.sum_equiv eσ (fun x => Δ₀ x * p i (rename σ x)) (fun x => Δ₀ x * p i x)
              (fun x => by change Δ₀ x * p i (rename σ x) = Δ₀ (rename σ x) * p i (rename σ x); rw [hΔ_inv])
      _ = 0 := by
            apply Finset.sum_eq_zero; intro σ _
            simp only [Δ₀, sub_mul, Finset.sum_sub_distrib, hprobe₀ i, sub_self]
  let Orbits : Finset (Finset (Fin t → C)) := Finset.univ.image orb
  have hO_ne : ∀ O ∈ Orbits, O.Nonempty := fun O hO => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hO
    exact ⟨x, mem_orb_self x⟩
  have hrep_orb : ∀ O ∈ Orbits, ∃ σ : Equiv.Perm C, ∀ x ∈ O, ∃ τ : Equiv.Perm C, rename τ x = rep O := by
    intro O hO
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hO
    have hr := rep_mem (hO_ne (orb x) hO)
    obtain ⟨σ, hσ⟩ := mem_orb_iff.mp hr
    refine ⟨σ, fun y hy => ?_⟩
    obtain ⟨ρ, hρ⟩ := mem_orb_iff.mp hy
    refine ⟨σ * ρ⁻¹, ?_⟩
    rw [← hσ, ← hρ]
    funext v; simp [rename]
  let O₀ := orb x₀
  have hO₀_mem : O₀ ∈ Orbits := Finset.mem_image.mpr ⟨x₀, Finset.mem_univ _, rfl⟩
  have hx₀_rep_eq : ∃ σ : Equiv.Perm C, rename σ x₀ = rep O₀ :=
    mem_orb_iff.mp (rep_mem (hO_ne O₀ hO₀_mem))
  have hTO₀ : T (rep O₀) := by
    obtain ⟨σ, hσ⟩ := hx₀_rep_eq
    rw [← hσ]
    exact (hTinv σ x₀).mpr hx₀T
  have hΔO₀_pos : 0 < Δ₀ (rep O₀) := by
    obtain ⟨σ, hσ⟩ := hx₀_rep_eq
    have hG : cntWrap G₀ (rep O₀) = cntWrap G₀ x₀ := by rw [← hσ]; exact cntWrap_rename G₀ σ x₀
    have hH : cntWrap H₀ (rep O₀) = 0 := hzero₀ _ hTO₀
    dsimp only [Δ₀]
    omega
  let S : Finset (Finset (Fin t → C)) := Orbits.filter (fun O => Δ₀ (rep O) ≠ 0)
  have hO₀_S : O₀ ∈ S := Finset.mem_filter.mpr ⟨hO₀_mem, hΔO₀_pos.ne'⟩
  let sgnO : Finset (Fin t → C) → ℤ := fun O => if 0 < Δ₀ (rep O) then 1 else -1
  have hsgn_O₀ : sgnO O₀ = 1 := by simp [sgnO, hΔO₀_pos]
  let w : Finset (Fin t → C) → (Fin q → ℚ) := fun O i => (sgnO O : ℚ) * (P i (rep O) : ℚ)
  let α₀ : Finset (Fin t → C) → ℚ := fun O => (O.card : ℚ) * ((Δ₀ (rep O)).natAbs : ℚ)
  have hα₀_pos : ∀ O ∈ S, 0 < α₀ O := by
    intro O hO
    rw [Finset.mem_filter] at hO
    have hcard : (0 : ℚ) < O.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hO_ne O hO.1))
    have hna : (0 : ℚ) < (Δ₀ (rep O)).natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hO.2)
    exact mul_pos hcard hna
  have hS_sum : ∑ O ∈ S, α₀ O • w O = 0 := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have horb := sum_eq_sum_orbits (fun x => Δ₀ x * P i x) (fun σ x => by rw [hΔ_inv, hP_inv])
    have horb' : ∑ O ∈ Orbits, (O.card : ℤ) * (Δ₀ (rep O) * P i (rep O)) = 0 := by
      have horth := hΔ_orth i
      rw [horb] at horth
      exact horth
    have hsplit : ∑ O ∈ S, (O.card : ℤ) * (Δ₀ (rep O) * P i (rep O)) = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Orbits (fun O => Δ₀ (rep O) ≠ 0)
        (fun O => (O.card : ℤ) * (Δ₀ (rep O) * P i (rep O)))] at horb'
      have h0 : ∑ O ∈ Orbits.filter (fun O => ¬ Δ₀ (rep O) ≠ 0),
          (O.card : ℤ) * (Δ₀ (rep O) * P i (rep O)) = 0 := by
        apply Finset.sum_eq_zero; intro O hO
        have hnz : Δ₀ (rep O) = 0 := not_not.mp (Finset.mem_filter.mp hO).2
        simp [hnz]
      rw [h0, add_zero] at horb'
      exact horb'
    have hq := congrArg (Int.cast : ℤ → ℚ) hsplit
    rw [Int.cast_sum, Int.cast_zero] at hq
    rw [← hq]
    refine Finset.sum_congr rfl fun O hO => ?_
    have hΔeq : ((Δ₀ (rep O)).natAbs : ℤ) * sgnO O = Δ₀ (rep O) := by
      have hne : Δ₀ (rep O) ≠ 0 := (Finset.mem_filter.mp hO).2
      dsimp only [sgnO]
      split_ifs <;> omega
    have hΔq : ((Δ₀ (rep O)).natAbs : ℚ) * (sgnO O : ℚ) = (Δ₀ (rep O) : ℚ) := by
      rw [← Int.cast_natCast, ← Int.cast_mul, hΔeq]
    dsimp only [α₀, w]
    calc (O.card : ℚ) * ((Δ₀ (rep O)).natAbs : ℚ) * ((sgnO O : ℚ) * (P i (rep O) : ℚ))
        = (O.card : ℚ) * (((Δ₀ (rep O)).natAbs : ℚ) * (sgnO O : ℚ)) * (P i (rep O) : ℚ) := by ring
      _ = (O.card : ℚ) * (Δ₀ (rep O) : ℚ) * (P i (rep O) : ℚ) := by rw [hΔq]
      _ = (((O.card : ℤ) * (Δ₀ (rep O) * P i (rep O)) : ℤ) : ℚ) := by push_cast; ring
  have hrep_erase : ∃ c : Finset (Fin t → C) → ℚ,
      (∀ a ∈ S.erase O₀, 0 < c a) ∧ ∑ a ∈ S.erase O₀, c a • w a = -w O₀ := by
    let c : Finset (Fin t → C) → ℚ := fun a => α₀ a / α₀ O₀
    have ha0 : 0 < α₀ O₀ := hα₀_pos O₀ hO₀_S
    refine ⟨c, fun a ha => div_pos (hα₀_pos a (Finset.mem_of_mem_erase ha)) ha0, ?_⟩
    have h1 := Finset.add_sum_erase S (fun O => α₀ O • w O) hO₀_S
    rw [hS_sum] at h1
    have hsum_er : ∑ a ∈ S.erase O₀, α₀ a • w a = (-α₀ O₀) • w O₀ := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h1
    calc ∑ a ∈ S.erase O₀, c a • w a
        = ∑ a ∈ S.erase O₀, (α₀ O₀)⁻¹ • (α₀ a • w a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [smul_smul]; congr 1; dsimp only [c]; rw [div_eq_inv_mul]
      _ = (α₀ O₀)⁻¹ • ∑ a ∈ S.erase O₀, α₀ a • w a := Finset.smul_sum.symm
      _ = (α₀ O₀)⁻¹ • ((-α₀ O₀) • w O₀) := by rw [hsum_er]
      _ = -w O₀ := by rw [smul_smul, mul_neg, inv_mul_cancel₀ ha0.ne', neg_one_smul]
  obtain ⟨A, hAS, hA_ind, c, hc_pos, hc_sum⟩ := caratheodory_pos (S.erase O₀) w (w O₀) hrep_erase
  let m := A.card
  let eA : Fin m ≃ A := (Finset.equivFin A).symm
  let O_list : Fin (m + 1) → Finset (Fin t → C) := Fin.cons O₀ (fun j : Fin m => (eA j).1)
  have hO_S : ∀ j : Fin (m + 1), O_list j ∈ S := by
    intro j
    cases j using Fin.cases with
    | zero => exact hO₀_S
    | succ j' =>
      exact Finset.mem_of_mem_erase (hAS (eA j').2)
  have hv_ind : LinearIndependent ℚ (fun j : Fin m => w (O_list j.succ)) := by
    change LinearIndependent ℚ ((fun a : A => w a.1) ∘ eA)
    exact hA_ind.comp eA eA.injective
  obtain ⟨r, hB_det⟩ := exists_det_ne_zero m q (fun j => w (O_list j.succ)) hv_ind
  have hmq : m ≤ q := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective r r.injective
  let Mℤ : Matrix (Fin m) (Fin (m + 1)) ℤ :=
    Matrix.of (fun i j => sgnO (O_list j) * P (r i) (rep (O_list j)))
  have hM_bnd : ∀ i j, (Mℤ i j).natAbs < 2 ^ (b + 3) := by
    intro i j
    dsimp only [Mℤ, Matrix.of_apply]
    have hsgn1 : (sgnO (O_list j)).natAbs = 1 := by
      dsimp only [sgnO]; split_ifs <;> decide
    rw [Int.natAbs_mul, hsgn1, one_mul]
    exact hP_bnd (r i) (rep (O_list j))
  let B : Matrix (Fin m) (Fin m) ℚ := Matrix.of (fun i j => w (O_list j.succ) (r i))
  have hB_eq : B = (Mℤ.submatrix id Fin.succ).map (Int.cast : ℤ → ℚ) := by
    ext i j; simp [B, Mℤ, w]
  let u : Fin (m + 1) → ℚ := Fin.cons 1 (fun j : Fin m => c (eA j).1)
  have hu0 : u 0 = 1 := rfl
  have hupos : ∀ j, 0 < u j := by
    intro j
    cases j using Fin.cases with
    | zero => exact one_pos
    | succ j' => exact hc_pos (eA j').1 (eA j').2
  have hu_vec : ∑ j : Fin (m + 1), u j • w (O_list j) = 0 := by
    rw [Fin.sum_univ_succ]
    have hsucc : ∑ j : Fin m, u j.succ • w (O_list j.succ) = ∑ a ∈ A, c a • w a := by
      calc ∑ j : Fin m, u j.succ • w (O_list j.succ)
          = ∑ a : A, c a.1 • w a.1 := Fintype.sum_equiv eA (fun j => c (eA j).1 • w (eA j).1)
              (fun a => c a.1 • w a.1) (fun _ => rfl)
        _ = ∑ a ∈ A, c a • w a := Finset.sum_coe_sort A (fun a => c a • w a)
    change 1 • w O₀ + ∑ j : Fin m, u j.succ • w (O_list j.succ) = 0
    rw [one_smul, hsucc, hc_sum, add_neg_cancel]
  have hu_ker : ∀ i : Fin m, ∑ j : Fin (m + 1), (Mℤ i j : ℚ) * u j = 0 := by
    intro i
    have hi := congrFun hu_vec (r i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [Mℤ, Matrix.of_apply, w]
    push_cast; ring
  obtain ⟨hkerℤ, hprop, hz_bnd, σ₀, hσ₀_sign, hσ₀_eq⟩ :=
    cramer_kernel_bound hmq Mℤ hM_bnd B hB_eq hB_det u hu0 hupos hu_ker
  let z_int : Fin (m + 1) → ℤ := fun j => (-1 : ℤ) ^ (j : ℕ) * (Mℤ.submatrix id j.succAbove).det
  let x_list : Fin (m + 1) → Fin t → C := fun j => rep (O_list j)
  let eps : Fin (m + 1) → Bool := fun j => decide (0 < Δ₀ (x_list j))
  let z_list : Fin (m + 1) → ℕ := fun j => (z_int j).natAbs
  have hz_lt : ∀ j, z_list j < 2 ^ bits := fun j => (hz_bnd j).2
  have hz_pos : ∀ j, 0 < z_list j := fun j => (hz_bnd j).1
  have hz_all_ker : ∀ i : Fin q, ∑ j : Fin (m + 1), (z_list j : ℤ) * (sgnO (O_list j) * P i (x_list j)) = 0 := by
    intro i
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, Int.cast_zero]
    have hq_sum : ∑ j : Fin (m + 1), ((z_list j : ℤ) : ℚ) * ((sgnO (O_list j) : ℚ) * (P i (x_list j) : ℚ)) =
        ((σ₀ : ℚ) * (z_int 0 : ℚ)) * ∑ j : Fin (m + 1), u j * w (O_list j) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq1 := congrArg (Int.cast : ℤ → ℚ) (hσ₀_eq j)
      have heq2 := hprop j
      dsimp only [z_list, x_list, w]
      rw [heq1, Int.cast_mul, heq2]
      ring
    have hcoord := congrFun hu_vec i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    simpa [Int.cast_mul] using (hq_sum.trans (by rw [hcoord, mul_zero]))
  have hm1_pos : 0 < m + 1 := Nat.succ_pos m
  have hm1_le : m + 1 ≤ q + 1 := Nat.succ_le_succ hmq
  have hbits_pos : 0 < bits := by
    dsimp only [bits]
    have : 5 ≤ b + Nat.log 2 (q + 1) + 5 := by omega
    have : 1 ≤ q + 1 := by omega
    nlinarith
  let h := Fintype.card (Tag (m + 1) t bits)
  let tag : Tag (m + 1) t bits ≃ Fin h := Fintype.equivFin (Tag (m + 1) t bits)
  let trans : Vtx (m + 1) t bits ≃ Fin t ⊕ Fin h := Equiv.sumCongr (Equiv.refl _) tag
  let G := SimpleGraph.comap trans.symm (mkGraph (gbRel x_list eps z_list false))
  let H := SimpleGraph.comap trans.symm (mkGraph (gbRel x_list eps z_list true))
  have hcG : ∀ x : Fin t → C, cntWrap G x =
      ∑ σ : Equiv.Perm C, ∑ j0 : Fin (m + 1),
        if eps j0 = true ∧ rename σ (x_list j0) = x then z_list j0 else 0 := by
    intro x
    rw [cntWrap_comap_tag x_list eps z_list false x]
    exact realize_branches hm1_pos x_list eps z_list hz_lt false x
  have hcH : ∀ x : Fin t → C, cntWrap H x =
      ∑ σ : Equiv.Perm C, ∑ j0 : Fin (m + 1),
        if eps j0 = false ∧ rename σ (x_list j0) = x then z_list j0 else 0 := by
    intro x
    rw [cntWrap_comap_tag x_list eps z_list true x]
    exact realize_branches hm1_pos x_list eps z_list hz_lt true x
  refine ⟨h, G, H, ⟨?_, ?_, ?_⟩, ?_, swap_branches x_list eps z_list,
    narrow_branches hm1_pos hm1_le hbits_pos x_list eps z_list⟩
  · intro i
    have hdiff_zero : ∑ x : Fin t → C, ((cntWrap G x : ℤ) - (cntWrap H x : ℤ)) * p i x = 0 := by
      have heach_x : ∀ x : Fin t → C, ((cntWrap G x : ℤ) - (cntWrap H x : ℤ)) =
          ∑ σ : Equiv.Perm C, ∑ j0 : Fin (m + 1),
            if rename σ (x_list j0) = x then (z_list j0 : ℤ) * sgnO (O_list j0) else 0 := by
        intro x
        rw [hcG x, hcH x]
        push_cast
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j0 _ => ?_
        have hΔnz : Δ₀ (x_list j0) ≠ 0 := (Finset.mem_filter.mp (hO_S j0)).2
        by_cases hren : rename σ (x_list j0) = x
        · by_cases hposΔ : 0 < Δ₀ (x_list j0)
          · have heps : eps j0 = true := by simp [eps, hposΔ]
            have hsgn : sgnO (O_list j0) = 1 := by simp [sgnO, x_list] at *; exact hposΔ
            simp [hren, heps, hsgn]
          · have heps : eps j0 = false := by simp [eps, hposΔ]
            have hsgn : sgnO (O_list j0) = -1 := by simp [sgnO, x_list] at *; exact hposΔ
            simp [hren, heps, hsgn]
        · simp [hren]
      calc ∑ x : Fin t → C, ((cntWrap G x : ℤ) - (cntWrap H x : ℤ)) * p i x
          = ∑ x : Fin t → C, ∑ σ : Equiv.Perm C, ∑ j0 : Fin (m + 1),
              (if rename σ (x_list j0) = x then (z_list j0 : ℤ) * sgnO (O_list j0) else 0) * p i x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [heach_x x, Finset.sum_mul]
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_mul _ _ _
        _ = ∑ σ : Equiv.Perm C, ∑ j0 : Fin (m + 1), ∑ x : Fin t → C,
              (if rename σ (x_list j0) = x then (z_list j0 : ℤ) * sgnO (O_list j0) * p i x else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun x _ => by
                split_ifs <;> ring
        _ = ∑ σ : Equiv.Perm C, ∑ j0 : Fin (m + 1),
              (z_list j0 : ℤ) * sgnO (O_list j0) * p i (rename σ (x_list j0)) := by
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j0 _ => ?_
              rw [Finset.sum_eq_single (rename σ (x_list j0))]
              · simp
              · intro x _ hx; simp [Ne.symm hx]
              · simp
        _ = ∑ j0 : Fin (m + 1), (z_list j0 : ℤ) * (sgnO (O_list j0) * P i (x_list j0)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j0 _ => ?_
              dsimp only [P]
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ _ => by ring
        _ = 0 := hz_all_ker i
    have hsub : ∑ x : Fin t → C, ((cntWrap G x : ℤ) * p i x - (cntWrap H x : ℤ) * p i x) = 0 := by
      rw [← hdiff_zero]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hsub
    exact hsub
  · refine ⟨x_list 0, hTO₀, ?_⟩
    rw [hcG (x_list 0)]
    have heps0 : eps 0 = true := by simp [eps, x_list, O_list, hΔO₀_pos]
    have hterm : z_list 0 ≤ ∑ σ : Equiv.Perm C, ∑ j0 : Fin (m + 1),
        if eps j0 = true ∧ rename σ (x_list j0) = x_list 0 then z_list j0 else 0 := by
      have h1 : z_list 0 ≤ ∑ j0 : Fin (m + 1),
          if eps j0 = true ∧ rename (1 : Equiv.Perm C) (x_list j0) = x_list 0 then z_list j0 else 0 := by
        have hsingle : (if eps 0 = true ∧ rename (1 : Equiv.Perm C) (x_list 0) = x_list 0 then z_list 0 else 0) ≤
            ∑ j0 : Fin (m + 1),
              if eps j0 = true ∧ rename (1 : Equiv.Perm C) (x_list j0) = x_list 0 then z_list j0 else 0 :=
          Finset.single_le_sum (f := fun j0 =>
            if eps j0 = true ∧ rename (1 : Equiv.Perm C) (x_list j0) = x_list 0 then z_list j0 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        simpa [heps0, rename_one] using hsingle
      have h2 : (∑ j0 : Fin (m + 1),
            if eps j0 = true ∧ rename (1 : Equiv.Perm C) (x_list j0) = x_list 0 then z_list j0 else 0) ≤
          ∑ σ : Equiv.Perm C, ∑ j0 : Fin (m + 1),
            if eps j0 = true ∧ rename σ (x_list j0) = x_list 0 then z_list j0 else 0 :=
        Finset.single_le_sum (f := fun σ => ∑ j0 : Fin (m + 1),
          if eps j0 = true ∧ rename σ (x_list j0) = x_list 0 then z_list j0 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
      exact h1.trans h2
    exact (hz_pos 0).trans_le hterm
  · intro x hxT
    rw [hcH x]
    apply Finset.sum_eq_zero; intro σ _
    apply Finset.sum_eq_zero; intro j0 _
    split_ifs with hcond
    · exfalso
      have hTx0 : T (x_list j0) := by
        rw [← hcond.2] at hxT
        exact (hTinv σ (x_list j0)).mp hxT
      have hH0 : cntWrap H₀ (x_list j0) = 0 := hzero₀ (x_list j0) hTx0
      have hnonneg : 0 ≤ Δ₀ (x_list j0) := by
        dsimp only [Δ₀]; omega
      have hne0 : Δ₀ (x_list j0) ≠ 0 := (Finset.mem_filter.mp (hO_S j0)).2
      have hpos : 0 < Δ₀ (x_list j0) := lt_of_le_of_ne hnonneg (Ne.symm hne0)
      have heps : eps j0 = true := by simp [eps, hpos]
      rw [heps] at hcond
      exact absurd hcond.1 (by decide)
    · rfl
  · refine ⟨Finset.univ.image x_list, ?_, ?_⟩
    · calc (Finset.univ.image x_list).card ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
        _ = m + 1 := Fintype.card_fin (m + 1)
        _ ≤ q + 1 := hm1_le
    · intro x hpos
      rw [hcG x, hcH x] at hpos
      by_contra hnone
      push Not at hnone
      have hzero : ∀ isT : Bool, (∑ σ : Equiv.Perm C, ∑ j0 : Fin (m + 1),
          if eps j0 = isT ∧ rename σ (x_list j0) = x then z_list j0 else 0) = 0 := by
        intro isT
        apply Finset.sum_eq_zero; intro σ _
        apply Finset.sum_eq_zero; intro j0 _
        split_ifs with hcond
        · exfalso
          exact hnone (x_list j0) (Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩) σ hcond.2
        · rfl
      rw [hzero true, hzero false] at hpos
      exact Nat.lt_irrefl 0 hpos


theorem univ_eq_univ {α : Type*} (i₁ i₂ : Fintype α) :
    @Finset.univ α i₁ = @Finset.univ α i₂ := by
  ext x
  exact ⟨fun _ => @Finset.mem_univ α i₂ x, fun _ => @Finset.mem_univ α i₁ x⟩

theorem filter_card_le_one {α : Type*} (s : Finset α) (P : α → Prop)
    (inst : DecidablePred P) (h : ∀ a b, P a → P b → a = b) :
    (@Finset.filter α P inst s).card ≤ 1 := by
  let _inst := inst
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  exact h a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem cnt_eq_cntWrap {t h : ℕ} (G : SimpleGraph (Fin t ⊕ Fin h)) (x : Fin t → C)
    (instFin : Fintype (Fin h → C))
    (instPred : DecidablePred (fun y : Fin h → C =>
      ∀ v w, G.Adj v w → Sum.elim x y v ≠ Sum.elim x y w)) :
    (@Finset.filter (Fin h → C) (fun y : Fin h → C =>
        ∀ v w, G.Adj v w → Sum.elim x y v ≠ Sum.elim x y w)
      instPred (@Finset.univ (Fin h → C) instFin)).card = cntWrap G x := by
  let _inst := instPred
  rw [univ_eq_univ instFin inferInstance]
  unfold cntWrap count solutions Proper
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem sum_eq_iff {α : Type*} (i₁ i₂ : Fintype α) (f g : α → ℤ) :
    (@Finset.univ α i₁).sum f = (@Finset.univ α i₁).sum g ↔
    (@Finset.univ α i₂).sum f = (@Finset.univ α i₂).sum g := by
  rw [univ_eq_univ i₁ i₂]

end PEqualNP.Outside.L_pcx_678

theorem PEqualNP.Outside.L_pcx_678 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ (t q : ℕ),
  let V := Fin t
  let Word := V → Fin 3
  let rename := fun (σ : Equiv.Perm (Fin 3)) (x : Word) (v : V) => σ (x v)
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
  let narrow := fun (h limit : ℕ) (G H : SimpleGraph (V ⊕ Fin h)) =>
    let E := fun v w => G.Adj v w ∨ H.Adj v w
    (∀ u v : V, ¬ E (.inl u) (.inl v)) ∧
    ∃ (l : ℕ) (B : Fin l → Finset (Fin h)), h + l ≤ limit ∧
      (∀ v, ∃ i, v ∈ B i) ∧
      (∀ u v : Fin h, E (.inr u) (.inr v) → ∃ i, u ∈ B i ∧ v ∈ B i) ∧
      (∀ i j k, i ≤ j → j ≤ k → ∀ v, v ∈ B i → v ∈ B k → v ∈ B j) ∧
      (∀ i, (B i).card ≤ C ∧ (Finset.univ.filter (fun u : V =>
        ∃ v ∈ B i, E (.inl u) (.inr v))).card ≤ 1)
  let Probe := Fin q → Word → ℤ
  let invariant := fun (T : Word → Prop) => ∀ σ x, T (rename σ x) ↔ T x
  let collide := fun (p : Probe) (T : Word → Prop) (h k : ℕ)
      (G : SimpleGraph (V ⊕ Fin h)) (H : SimpleGraph (V ⊕ Fin k)) =>
    (∀ i, Finset.univ.sum (fun x => (cnt h G x : ℤ) * p i x) =
      Finset.univ.sum (fun x => (cnt k H x : ℤ) * p i x)) ∧
    (∃ x, T x ∧ 0 < cnt h G x) ∧ (∀ x, T x → cnt k H x = 0)
  let cover := fun (j h k : ℕ) (G : SimpleGraph (V ⊕ Fin h))
      (H : SimpleGraph (V ⊕ Fin k)) =>
    ∃ U : Finset Word, U.card ≤ j ∧ ∀ x, 0 < cnt h G x + cnt k H x →
      ∃ y ∈ U, ∃ σ : Equiv.Perm (Fin 3), rename σ y = x
  (∀ (b : ℕ) (p : Probe) (T : Word → Prop), invariant T →
    (∀ i x, (p i x).natAbs < 2 ^ b) →
    (∃ h k G H, collide p T h k G H) →
    let bits := (q+1) * (b + Nat.log 2 (q+1) + 5)
    ∃ h G H, collide p T h h G H ∧ cover (q+1) h h G H ∧
      swap h G H ∧ narrow h (C * (1 + (q+1) * (t + bits + 1))) G H) ∧
  (q+3 ≤ t → ∃ (p : Probe) (T : Word → Prop), invariant T ∧
    (∀ i, ∃ (h : ℕ) (G : SimpleGraph (V ⊕ Fin h)), ∀ x,
      p i x = (cnt h G x : ℤ) ∧ (p i x = 0 ∨ p i x = 1)) ∧
    (∃ h k G H, collide p T h k G H) ∧
    ∀ h k G H, collide p T h k G H → ¬ cover q h k G H)) := by
  refine ⟨30, Nat.zero_lt_succ 29, fun t q => ?_⟩
  dsimp only
  have hcnt : ∀ (h : ℕ) (G : SimpleGraph (Fin t ⊕ Fin h)) (x : Fin t → Fin 3)
      (instFin : Fintype (Fin h → Fin 3))
      (instPred : DecidablePred (fun y : Fin h → Fin 3 =>
        ∀ v w, G.Adj v w → Sum.elim x y v ≠ Sum.elim x y w)),
      (@Finset.filter (Fin h → Fin 3) (fun y : Fin h → Fin 3 =>
        ∀ v w, G.Adj v w → Sum.elim x y v ≠ Sum.elim x y w) instPred
        (@Finset.univ (Fin h → Fin 3) instFin)).card =
      PEqualNP.Outside.L_pcx_678.cntWrap G x :=
    fun h G x instFin instPred => PEqualNP.Outside.L_pcx_678.cnt_eq_cntWrap G x instFin instPred
  constructor
  · intro b p T hTinv hb hcol₀
    have hcol₀' : ∃ (h₀ k₀ : ℕ) (G₀ : SimpleGraph (Fin t ⊕ Fin h₀)) (H₀ : SimpleGraph (Fin t ⊕ Fin k₀)),
        (∀ i, Finset.univ.sum (fun x => (PEqualNP.Outside.L_pcx_678.cntWrap G₀ x : ℤ) * p i x) =
          Finset.univ.sum (fun x => (PEqualNP.Outside.L_pcx_678.cntWrap H₀ x : ℤ) * p i x)) ∧
        (∃ x, T x ∧ 0 < PEqualNP.Outside.L_pcx_678.cntWrap G₀ x) ∧
        (∀ x, T x → PEqualNP.Outside.L_pcx_678.cntWrap H₀ x = 0) := by
      rcases hcol₀ with ⟨h₀, k₀, G₀, H₀, hp₀, ⟨x₀, hx₀, hx₀p⟩, hz₀⟩
      simp_rw [hcnt] at hp₀ hx₀p hz₀
      exact ⟨h₀, k₀, G₀, H₀,
        fun i => (PEqualNP.Outside.L_pcx_678.sum_eq_iff _ inferInstance _ _).mp (hp₀ i),
        ⟨x₀, hx₀, hx₀p⟩, hz₀⟩
    obtain ⟨h, G, H, hcol, hcov, hswap, hE0, l, B, hhl, hBcov, hBadj, hBint, hBcard⟩ :=
      PEqualNP.Outside.L_pcx_678.part1_clean t q b p T hTinv hb hcol₀'
    refine ⟨h, G, H, ?_, ?_, hswap, hE0, l, B, hhl, hBcov, hBadj, hBint, fun i => ?_⟩
    · simp_rw [hcnt]
      exact ⟨fun i => (PEqualNP.Outside.L_pcx_678.sum_eq_iff _ inferInstance _ _).mpr (hcol.1 i), hcol.2⟩
    · simp_rw [hcnt]
      exact hcov
    · exact ⟨(hBcard i).1, PEqualNP.Outside.L_pcx_678.filter_card_le_one _ _ _ (hBcard i).2⟩
  · intro ht
    obtain ⟨p, T, hTinv, hp, ⟨h₀, k₀, G₀, H₀, hcol₀⟩, hnocov⟩ :=
      PEqualNP.Outside.L_pcx_678.part2_clean t q ht
    dsimp only at hnocov
    refine ⟨p, T, hTinv, fun i => ?_, ⟨h₀, k₀, G₀, H₀, ?_⟩, fun h k G H hcol => ?_⟩
    · obtain ⟨hᵢ, Gᵢ, hGᵢ⟩ := hp i
      refine ⟨hᵢ, Gᵢ, fun x => ?_⟩
      simp_rw [hcnt]
      exact hGᵢ x
    · simp_rw [hcnt]
      exact ⟨fun i => (PEqualNP.Outside.L_pcx_678.sum_eq_iff _ inferInstance _ _).mpr (hcol₀.1 i), hcol₀.2⟩
    · simp_rw [hcnt] at hcol ⊢
      exact hnocov h k G H
        ⟨fun i => (PEqualNP.Outside.L_pcx_678.sum_eq_iff _ inferInstance _ _).mp (hcol.1 i), hcol.2⟩
