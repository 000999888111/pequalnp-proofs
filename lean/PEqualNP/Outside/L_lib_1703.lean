import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1703_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Represents

noncomputable section
open Classical

def vxor {k : Nat} (u v : Fin k → Bool) : Fin k → Bool :=
  fun a => Bool.xor (u a) (v a)

lemma vxor_self {k : Nat} (u : Fin k → Bool) : vxor u u = fun _ => false := by
  funext a
  simp [vxor]

lemma vxor_assoc {k : Nat} (u v w : Fin k → Bool) :
    vxor (vxor u v) w = vxor u (vxor v w) := by
  funext a
  simp only [vxor]
  cases u a <;> cases v a <;> cases w a <;> rfl

lemma vxor_comm {k : Nat} (u v : Fin k → Bool) : vxor u v = vxor v u := by
  funext a
  simp only [vxor]
  cases u a <;> cases v a <;> rfl

lemma vxor_false_left {k : Nat} (u : Fin k → Bool) : vxor (fun _ => false) u = u := by
  funext a
  simp only [vxor]
  cases u a <;> rfl

lemma vxor_false_right {k : Nat} (u : Fin k → Bool) : vxor u (fun _ => false) = u := by
  funext a
  simp only [vxor]
  cases u a <;> rfl

lemma vxor_cancel_left {k : Nat} (u v : Fin k → Bool) : vxor u (vxor u v) = v := by
  rw [← vxor_assoc, vxor_self, vxor_false_left]

lemma vxor_cancel_right {k : Nat} (u v : Fin k → Bool) : vxor (vxor u v) v = u := by
  rw [vxor_assoc, vxor_self, vxor_false_right]

lemma vxor_eq_iff {k : Nat} (u v w : Fin k → Bool) : vxor u v = w ↔ u = vxor w v := by
  constructor
  · intro h; rw [← h, vxor_cancel_right]
  · intro h; rw [h, vxor_cancel_right]

def Tmap (k : Nat) (x : Fin k → Bool) (a : Fin k) : Bool :=
  if hodd : k % 2 = 1 ∧ k - 3 ≤ a.val then
    if h0 : a.val = k - 3 then
      x ⟨k - 2, by have := a.isLt; omega⟩
    else if h1 : a.val = k - 2 then
      x ⟨k - 1, by have := a.isLt; omega⟩
    else
      Bool.xor (x ⟨k - 3, by have := a.isLt; omega⟩) (x ⟨k - 2, by have := a.isLt; omega⟩)
  else if hev : a.val % 2 = 0 then
    if hlt : a.val + 1 < k then x ⟨a.val + 1, hlt⟩ else false
  else
    Bool.xor (x ⟨a.val - 1, by have := a.isLt; omega⟩) (x a)

def Tinv (k : Nat) (y : Fin k → Bool) (a : Fin k) : Bool :=
  if hodd : k % 2 = 1 ∧ k - 3 ≤ a.val then
    if h0 : a.val = k - 3 then
      Bool.xor (y ⟨k - 3, by have := a.isLt; omega⟩) (y ⟨k - 1, by have := a.isLt; omega⟩)
    else if h1 : a.val = k - 2 then
      y ⟨k - 3, by have := a.isLt; omega⟩
    else
      y ⟨k - 2, by have := a.isLt; omega⟩
  else if hev : a.val % 2 = 0 then
    if hlt : a.val + 1 < k then Bool.xor (y a) (y ⟨a.val + 1, hlt⟩) else false
  else
    y ⟨a.val - 1, by have := a.isLt; omega⟩

lemma Tinv_Tmap (k : Nat) (hk : 3 ≤ k) (x : Fin k → Bool) :
    Tinv k (Tmap k x) = x := by
  funext a
  have ha := a.isLt
  by_cases hodd : k % 2 = 1 ∧ k - 3 ≤ a.val
  · simp only [Tinv, hodd, and_self, ↓reduceDIte]
    by_cases h0 : a.val = k - 3
    · have ha_eq : x a = x ⟨k - 3, by omega⟩ := congrArg x (Fin.ext h0)
      simp only [h0, ↓reduceDIte, Tmap]
      have h1 : k % 2 = 1 ∧ k - 3 ≤ k - 3 := ⟨hodd.1, le_refl _⟩
      have h2 : k % 2 = 1 ∧ k - 3 ≤ k - 1 := ⟨hodd.1, by omega⟩
      have hne1 : k - 1 ≠ k - 3 := by omega
      have hne2 : k - 1 ≠ k - 2 := by omega
      simp only [h1, h2, hne1, hne2, and_self, ↓reduceDIte]
      rw [ha_eq]
      cases x ⟨k - 3, by omega⟩ <;> cases x ⟨k - 2, by omega⟩ <;> rfl
    · by_cases h1 : a.val = k - 2
      · have ha_eq : x a = x ⟨k - 2, by omega⟩ := congrArg x (Fin.ext h1)
        have hne : k - 2 ≠ k - 3 := by omega
        simp only [h1, hne, ↓reduceDIte, Tmap]
        have hc : k % 2 = 1 ∧ k - 3 ≤ k - 3 := ⟨hodd.1, le_refl _⟩
        simp only [hc, and_self, ↓reduceDIte]
        rw [ha_eq]
      · have h2 : a.val = k - 1 := by omega
        have ha_eq : x a = x ⟨k - 1, by omega⟩ := congrArg x (Fin.ext h2)
        simp only [h0, h1, ↓reduceDIte, Tmap]
        have hc : k % 2 = 1 ∧ k - 3 ≤ k - 2 := ⟨hodd.1, by omega⟩
        have hne : k - 2 ≠ k - 3 := by omega
        simp only [hc, hne, and_self, ↓reduceDIte]
        rw [ha_eq]
  · simp only [Tinv, hodd, ↓reduceDIte]
    by_cases hev : a.val % 2 = 0
    · have hlt : a.val + 1 < k := by omega
      have hnot1 : ¬ (k % 2 = 1 ∧ k - 3 ≤ a.val + 1) := by omega
      have hodd1 : ¬ ((a.val + 1) % 2 = 0) := by omega
      simp only [hev, hlt, ↓reduceDIte, Tmap, hodd, hnot1, hodd1]
      have hsub : a.val + 1 - 1 = a.val := by omega
      have hfin : (⟨a.val + 1 - 1, by omega⟩ : Fin k) = a := Fin.ext hsub
      rw [hfin]
      cases x a <;> cases x ⟨a.val + 1, hlt⟩ <;> rfl
    · have hnot1 : ¬ (k % 2 = 1 ∧ k - 3 ≤ a.val - 1) := by omega
      have hev1 : (a.val - 1) % 2 = 0 := by omega
      have hlt1 : a.val - 1 + 1 < k := by omega
      simp only [hev, ↓reduceDIte, Tmap, hnot1, hev1, hlt1]
      have hsub : a.val - 1 + 1 = a.val := by omega
      have hfin : (⟨a.val - 1 + 1, hlt1⟩ : Fin k) = a := Fin.ext hsub
      rw [hfin]

lemma Tmap_bijective (k : Nat) (hk : 3 ≤ k) : Function.Bijective (Tmap k) := by
  rw [← Finite.injective_iff_bijective]
  intro x y h
  have := congrArg (Tinv k) h
  rw [Tinv_Tmap k hk, Tinv_Tmap k hk] at this
  exact this

def ITinv (k : Nat) (z : Fin k → Bool) (a : Fin k) : Bool :=
  if hodd : k % 2 = 1 ∧ k - 3 ≤ a.val then
    if h0 : a.val = k - 3 then
      Bool.xor (z ⟨k - 2, by have := a.isLt; omega⟩) (z ⟨k - 1, by have := a.isLt; omega⟩)
    else if h1 : a.val = k - 2 then
      Bool.xor (Bool.xor (z ⟨k - 3, by have := a.isLt; omega⟩) (z ⟨k - 2, by have := a.isLt; omega⟩))
        (z ⟨k - 1, by have := a.isLt; omega⟩)
    else
      Bool.xor (z ⟨k - 3, by have := a.isLt; omega⟩) (z ⟨k - 1, by have := a.isLt; omega⟩)
  else if hev : a.val % 2 = 0 then
    if hlt : a.val + 1 < k then z ⟨a.val + 1, hlt⟩ else false
  else
    Bool.xor (z ⟨a.val - 1, by have := a.isLt; omega⟩) (z a)

lemma ITinv_IT (k : Nat) (hk : 3 ≤ k) (x : Fin k → Bool) :
    ITinv k (vxor x (Tmap k x)) = x := by
  funext a
  have ha := a.isLt
  by_cases hodd : k % 2 = 1 ∧ k - 3 ≤ a.val
  · simp only [ITinv, hodd, and_self, ↓reduceDIte]
    have hc0 : k % 2 = 1 ∧ k - 3 ≤ k - 3 := ⟨hodd.1, le_refl _⟩
    have hc1 : k % 2 = 1 ∧ k - 3 ≤ k - 2 := ⟨hodd.1, by omega⟩
    have hc2 : k % 2 = 1 ∧ k - 3 ≤ k - 1 := ⟨hodd.1, by omega⟩
    have hne10 : k - 2 ≠ k - 3 := by omega
    have hne20 : k - 1 ≠ k - 3 := by omega
    have hne21 : k - 1 ≠ k - 2 := by omega
    by_cases h0 : a.val = k - 3
    · have ha_eq : x a = x ⟨k - 3, by omega⟩ := congrArg x (Fin.ext h0)
      simp only [h0, ↓reduceDIte, vxor, Tmap, hc1, hc2, hne10, hne20, hne21, and_self]
      rw [ha_eq]
      cases x ⟨k - 3, by omega⟩ <;> cases x ⟨k - 2, by omega⟩ <;> cases x ⟨k - 1, by omega⟩ <;> rfl
    · by_cases h1 : a.val = k - 2
      · have ha_eq : x a = x ⟨k - 2, by omega⟩ := congrArg x (Fin.ext h1)
        simp only [h1, ↓reduceDIte, vxor, Tmap, hc0, hc1, hc2, hne10, hne20, hne21, and_self]
        rw [ha_eq]
        cases x ⟨k - 3, by omega⟩ <;> cases x ⟨k - 2, by omega⟩ <;> cases x ⟨k - 1, by omega⟩ <;> rfl
      · have h2 : a.val = k - 1 := by omega
        have ha_eq : x a = x ⟨k - 1, by omega⟩ := congrArg x (Fin.ext h2)
        simp only [h0, h1, ↓reduceDIte, vxor, Tmap, hc0, hc2, hne20, hne21, and_self]
        rw [ha_eq]
        cases x ⟨k - 3, by omega⟩ <;> cases x ⟨k - 2, by omega⟩ <;> cases x ⟨k - 1, by omega⟩ <;> rfl
  · simp only [ITinv, hodd, ↓reduceDIte]
    by_cases hev : a.val % 2 = 0
    · have hlt : a.val + 1 < k := by omega
      have hnot1 : ¬ (k % 2 = 1 ∧ k - 3 ≤ a.val + 1) := by omega
      have hodd1 : ¬ ((a.val + 1) % 2 = 0) := by omega
      simp only [hev, hlt, ↓reduceDIte, vxor, Tmap, hnot1, hodd1]
      have hsub : a.val + 1 - 1 = a.val := by omega
      have hfin : (⟨a.val + 1 - 1, by omega⟩ : Fin k) = a := Fin.ext hsub
      rw [hfin]
      cases x a <;> cases x ⟨a.val + 1, hlt⟩ <;> rfl
    · have hnot1 : ¬ (k % 2 = 1 ∧ k - 3 ≤ a.val - 1) := by omega
      have hev1 : (a.val - 1) % 2 = 0 := by omega
      have hlt1 : a.val - 1 + 1 < k := by omega
      simp only [hev, ↓reduceDIte, vxor, Tmap, hodd, hnot1, hev1, hlt1]
      have hsub : a.val - 1 + 1 = a.val := by omega
      have hfin : (⟨a.val - 1 + 1, hlt1⟩ : Fin k) = a := Fin.ext hsub
      rw [hfin]
      cases x ⟨a.val - 1, by omega⟩ <;> cases x a <;> rfl

lemma IT_bijective (k : Nat) (hk : 3 ≤ k) :
    Function.Bijective (fun x : Fin k → Bool => vxor x (Tmap k x)) := by
  rw [← Finite.injective_iff_bijective]
  intro x y h
  have := congrArg (ITinv k) h
  rw [ITinv_IT k hk, ITinv_IT k hk] at this
  exact this

def xorSum {α : Type*} (s : Finset α) (f : α → Bool) : Bool :=
  decide ((s.filter (fun a => f a = true)).card % 2 = 1)

lemma xorSum_empty {α : Type*} (f : α → Bool) : xorSum (∅ : Finset α) f = false := by
  simp [xorSum]

lemma xorSum_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s) (f : α → Bool) :
    xorSum (insert a s) f = Bool.xor (f a) (xorSum s f) := by
  unfold xorSum
  rw [Finset.filter_insert]
  cases hfa : f a
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
  · simp only [↓reduceIte, Bool.true_xor]
    have hna : a ∉ s.filter (fun x => f x = true) := fun h => ha (Finset.mem_filter.mp h).1
    rw [Finset.card_insert_of_notMem hna]
    by_cases hmod : (s.filter (fun x => f x = true)).card % 2 = 1
    · have h0 : ((s.filter (fun x => f x = true)).card + 1) % 2 ≠ 1 := by omega
      simp [hmod, h0]
    · have h1 : ((s.filter (fun x => f x = true)).card + 1) % 2 = 1 := by omega
      simp [hmod, h1]

lemma xorSum_singleton {α : Type*} (a : α) (f : α → Bool) : xorSum {a} f = f a := by
  unfold xorSum
  cases hfa : f a <;> simp [hfa, Finset.filter_singleton]

lemma xorSum_congr {α : Type*} {s : Finset α} {f g : α → Bool} (h : ∀ a ∈ s, f a = g a) :
    xorSum s f = xorSum s g := by
  unfold xorSum
  have hf : s.filter (fun a => f a = true) = s.filter (fun a => g a = true) := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, hfa⟩; exact ⟨ha, by rw [← h a ha]; exact hfa⟩
    · rintro ⟨ha, hga⟩; exact ⟨ha, by rw [h a ha]; exact hga⟩
  rw [hf]

lemma xorSum_vxor {α : Type*} (s : Finset α) (f g : α → Bool) :
    xorSum s (fun a => Bool.xor (f a) (g a)) = Bool.xor (xorSum s f) (xorSum s g) := by
  induction s using Finset.induction_on with
  | empty => simp [xorSum_empty]
  | insert a s ha ih =>
    rw [xorSum_insert ha, xorSum_insert ha, xorSum_insert ha, ih]
    cases f a <;> cases g a <;> cases xorSum s f <;> cases xorSum s g <;> rfl

lemma xorSum_eq_false_of_all {α : Type*} (s : Finset α) (f : α → Bool)
    (h : ∀ a ∈ s, f a = false) : xorSum s f = false := by
  have heq : s.filter (fun a => f a = true) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro ha
    rw [h a ha]
    decide
  simp [xorSum, heq]

lemma xorSum_comm {α β : Type*} (s : Finset α) (t : Finset β) (M : α → β → Bool) :
    xorSum s (fun i => xorSum t (fun j => M i j)) =
      xorSum t (fun j => xorSum s (fun i => M i j)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [xorSum_empty]
    symm
    exact xorSum_eq_false_of_all t _ (fun j _ => xorSum_empty _)
  | insert a s ha ih =>
    rw [xorSum_insert ha, ih, ← xorSum_vxor]
    apply xorSum_congr
    intro j _
    rw [xorSum_insert ha]

lemma xorSum_eq_single {α : Type*} {s : Finset α} {a₀ : α} (ha₀ : a₀ ∈ s) (f : α → Bool)
    (h : ∀ a ∈ s, a ≠ a₀ → f a = false) : xorSum s f = f a₀ := by
  have h1 : s = insert a₀ (s.erase a₀) := (Finset.insert_erase ha₀).symm
  rw [h1, xorSum_insert (Finset.notMem_erase a₀ s)]
  have h2 : xorSum (s.erase a₀) f = false :=
    xorSum_eq_false_of_all _ _ (fun a ha => h a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha))
  rw [h2]
  cases f a₀ <;> rfl

abbrev Check (k b : Nat) := (Fin b × Fin 4) ⊕ {a : Fin k // 8 * b ≤ a.val}

def checkSupp (k b : Nat) (hb : 8 * b ≤ k) : Check k b → Finset (Fin k)
  | Sum.inl (r, u) =>
    let b0 : Fin k := ⟨8 * r.val + 0, by have := r.isLt; omega⟩
    let b1 : Fin k := ⟨8 * r.val + 1, by have := r.isLt; omega⟩
    let b2 : Fin k := ⟨8 * r.val + 2, by have := r.isLt; omega⟩
    let b3 : Fin k := ⟨8 * r.val + 3, by have := r.isLt; omega⟩
    let b4 : Fin k := ⟨8 * r.val + 4, by have := r.isLt; omega⟩
    let b5 : Fin k := ⟨8 * r.val + 5, by have := r.isLt; omega⟩
    let b6 : Fin k := ⟨8 * r.val + 6, by have := r.isLt; omega⟩
    let b7 : Fin k := ⟨8 * r.val + 7, by have := r.isLt; omega⟩
    if u.val = 0 then {b0, b1, b4}
    else if u.val = 1 then {b1, b2, b5}
    else if u.val = 2 then {b2, b3, b6}
    else {b3, b0, b7}
  | Sum.inr a => {a.1}

lemma card_checkSupp_le_three (k b : Nat) (hb : 8 * b ≤ k) (c : Check k b) :
    (checkSupp k b hb c).card ≤ 3 := by
  cases c with
  | inl p =>
    rcases p with ⟨r, u⟩
    unfold checkSupp
    dsimp only
    split_ifs <;>
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  | inr a =>
    simp [checkSupp]

def syn (k b : Nat) (hb : 8 * b ≤ k) (v : Fin k → Bool) (c : Check k b) : Bool :=
  xorSum (checkSupp k b hb c) v

lemma syn_vxor (k b : Nat) (hb : 8 * b ≤ k) (u v : Fin k → Bool) (c : Check k b) :
    syn k b hb (vxor u v) c = Bool.xor (syn k b hb u c) (syn k b hb v c) :=
  xorSum_vxor (checkSupp k b hb c) u v

def inCode (k b : Nat) (hb : 8 * b ≤ k) (e : Fin k → Bool) : Prop :=
  ∀ c : Check k b, syn k b hb e c = false

lemma xorSum_triple {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : α → Bool) :
    xorSum ({a, b, c} : Finset α) f = Bool.xor (f a) (Bool.xor (f b) (f c)) := by
  have ha : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset α) := by simp [hbc]
  rw [xorSum_insert ha, xorSum_insert hb, xorSum_singleton]

lemma inCode_iff_explicit (k b : Nat) (hb : 8 * b ≤ k) (e : Fin k → Bool) :
    inCode k b hb e ↔
      (∀ (r : Fin b),
        e ⟨8 * r.val + 4, by have := r.isLt; omega⟩ =
          Bool.xor (e ⟨8 * r.val + 0, by have := r.isLt; omega⟩)
            (e ⟨8 * r.val + 1, by have := r.isLt; omega⟩) ∧
        e ⟨8 * r.val + 5, by have := r.isLt; omega⟩ =
          Bool.xor (e ⟨8 * r.val + 1, by have := r.isLt; omega⟩)
            (e ⟨8 * r.val + 2, by have := r.isLt; omega⟩) ∧
        e ⟨8 * r.val + 6, by have := r.isLt; omega⟩ =
          Bool.xor (e ⟨8 * r.val + 2, by have := r.isLt; omega⟩)
            (e ⟨8 * r.val + 3, by have := r.isLt; omega⟩) ∧
        e ⟨8 * r.val + 7, by have := r.isLt; omega⟩ =
          Bool.xor (e ⟨8 * r.val + 3, by have := r.isLt; omega⟩)
            (e ⟨8 * r.val + 0, by have := r.isLt; omega⟩)) ∧
      (∀ a : Fin k, 8 * b ≤ a.val → e a = false) := by
  have htriple_eq : ∀ x y z : Bool, Bool.xor x (Bool.xor y z) = false ↔ z = Bool.xor x y := by
    intro x y z; cases x <;> cases y <;> cases z <;> decide
  constructor
  · intro hc
    refine ⟨fun r => ?_, fun a ha => ?_⟩
    · have hr := r.isLt
      have h0 := hc (Sum.inl (r, ⟨0, by omega⟩))
      have h1 := hc (Sum.inl (r, ⟨1, by omega⟩))
      have h2 := hc (Sum.inl (r, ⟨2, by omega⟩))
      have h3 := hc (Sum.inl (r, ⟨3, by omega⟩))
      simp only [syn, checkSupp, ↓reduceIte, Nat.reduceEqDiff] at h0 h1 h2 h3
      rw [xorSum_triple (by intro h; rw [Fin.mk.injEq] at h; omega)
        (by intro h; rw [Fin.mk.injEq] at h; omega)
        (by intro h; rw [Fin.mk.injEq] at h; omega)] at h0 h1 h2 h3
      exact ⟨(htriple_eq _ _ _).mp h0, (htriple_eq _ _ _).mp h1,
        (htriple_eq _ _ _).mp h2, (htriple_eq _ _ _).mp h3⟩
    · have ha' := hc (Sum.inr ⟨a, ha⟩)
      simp only [syn, checkSupp, xorSum_singleton] at ha'
      exact ha'
  · rintro ⟨hblk, htail⟩ c
    cases c with
    | inl p =>
      rcases p with ⟨r, u⟩
      rcases hblk r with ⟨h0, h1, h2, h3⟩
      have hr := r.isLt
      have hu := u.isLt
      simp only [syn, checkSupp]
      have hcases : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 := by omega
      rcases hcases with hu0 | hu1 | hu2 | hu3
      · rw [hu0]; simp only [↓reduceIte]
        rw [xorSum_triple (by intro h; rw [Fin.mk.injEq] at h; omega)
          (by intro h; rw [Fin.mk.injEq] at h; omega)
          (by intro h; rw [Fin.mk.injEq] at h; omega)]
        exact (htriple_eq _ _ _).mpr h0
      · rw [hu1]; simp only [Nat.reduceEqDiff, ↓reduceIte]
        rw [xorSum_triple (by intro h; rw [Fin.mk.injEq] at h; omega)
          (by intro h; rw [Fin.mk.injEq] at h; omega)
          (by intro h; rw [Fin.mk.injEq] at h; omega)]
        exact (htriple_eq _ _ _).mpr h1
      · rw [hu2]; simp only [Nat.reduceEqDiff, ↓reduceIte]
        rw [xorSum_triple (by intro h; rw [Fin.mk.injEq] at h; omega)
          (by intro h; rw [Fin.mk.injEq] at h; omega)
          (by intro h; rw [Fin.mk.injEq] at h; omega)]
        exact (htriple_eq _ _ _).mpr h2
      · rw [hu3]; simp only [Nat.reduceEqDiff, ↓reduceIte]
        rw [xorSum_triple (by intro h; rw [Fin.mk.injEq] at h; omega)
          (by intro h; rw [Fin.mk.injEq] at h; omega)
          (by intro h; rw [Fin.mk.injEq] at h; omega)]
        exact (htriple_eq _ _ _).mpr h3
    | inr a =>
      simp only [syn, checkSupp, xorSum_singleton]
      exact htail a.1 a.2

lemma card_inCode (k b : Nat) (hb : 8 * b ≤ k) :
    (Finset.univ.filter (inCode k b hb)).card = 2 ^ (4 * b) := by
  let encode : (Fin b × Fin 4 → Bool) → (Fin k → Bool) := fun m a =>
    if hlt : a.val < 8 * b then
      let r : Fin b := ⟨a.val / 8, by omega⟩
      let u := a.val % 8
      if hu : u < 4 then m (r, ⟨u, hu⟩)
      else if u = 4 then Bool.xor (m (r, ⟨0, by omega⟩)) (m (r, ⟨1, by omega⟩))
      else if u = 5 then Bool.xor (m (r, ⟨1, by omega⟩)) (m (r, ⟨2, by omega⟩))
      else if u = 6 then Bool.xor (m (r, ⟨2, by omega⟩)) (m (r, ⟨3, by omega⟩))
      else Bool.xor (m (r, ⟨3, by omega⟩)) (m (r, ⟨0, by omega⟩))
    else false
  have henc_in : ∀ m, inCode k b hb (encode m) := by
    intro m
    rw [inCode_iff_explicit]
    refine ⟨fun r => ?_, fun a ha => by simp [encode, show ¬ (a.val < 8 * b) by omega]⟩
    have hr := r.isLt
    have hm : ∀ (j : Nat) (hj : j < 4),
        encode m ⟨8 * r.val + j, by omega⟩ = m (r, ⟨j, hj⟩) := by
      intro j hj
      have hlt : 8 * r.val + j < 8 * b := by omega
      have hdiv : (8 * r.val + j) / 8 = r.val := by omega
      have hmod : (8 * r.val + j) % 8 = j := by omega
      simp only [encode, hlt, ↓reduceDIte, hmod, hj]
      congr 1
      exact Prod.ext (Fin.ext hdiv) rfl
    have hp : ∀ (j : Nat) (hj : 4 ≤ j ∧ j < 8),
        encode m ⟨8 * r.val + j, by omega⟩ =
          if j = 4 then Bool.xor (m (r, ⟨0, by omega⟩)) (m (r, ⟨1, by omega⟩))
          else if j = 5 then Bool.xor (m (r, ⟨1, by omega⟩)) (m (r, ⟨2, by omega⟩))
          else if j = 6 then Bool.xor (m (r, ⟨2, by omega⟩)) (m (r, ⟨3, by omega⟩))
          else Bool.xor (m (r, ⟨3, by omega⟩)) (m (r, ⟨0, by omega⟩)) := by
      intro j hj
      have hlt : 8 * r.val + j < 8 * b := by omega
      have hdiv : (8 * r.val + j) / 8 = r.val := by omega
      have hmod : (8 * r.val + j) % 8 = j := by omega
      have hnot : ¬ (j < 4) := by omega
      simp only [encode, hlt, ↓reduceDIte, hmod, hnot]
      have hr_eq : (⟨(8 * r.val + j) / 8, by omega⟩ : Fin b) = r := Fin.ext hdiv
      rw [hr_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp 4 ⟨by omega, by omega⟩, hm 0 (by omega), hm 1 (by omega)]; rfl
    · rw [hp 5 ⟨by omega, by omega⟩, hm 1 (by omega), hm 2 (by omega)]; rfl
    · rw [hp 6 ⟨by omega, by omega⟩, hm 2 (by omega), hm 3 (by omega)]; rfl
    · rw [hp 7 ⟨by omega, by omega⟩, hm 3 (by omega), hm 0 (by omega)]; rfl
  let e : {v : Fin k → Bool // inCode k b hb v} ≃ (Fin b × Fin 4 → Bool) :=
    { toFun := fun v p => v.1 ⟨8 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun m => ⟨encode m, henc_in m⟩
      left_inv := by
        rintro ⟨v, hv⟩
        apply Subtype.ext
        funext a
        rcases (inCode_iff_explicit k b hb v).mp hv with ⟨hblk, htail⟩
        by_cases hlt : a.val < 8 * b
        · set r : Fin b := ⟨a.val / 8, by omega⟩
          have ha_eq : a.val = 8 * r.val + a.val % 8 := by dsimp [r]; omega
          simp only [encode, hlt, ↓reduceDIte]
          by_cases hu : a.val % 8 < 4
          · simp only [hu, ↓reduceDIte]
            congr 1; apply Fin.ext; exact ha_eq.symm
          · simp only [hu, ↓reduceDIte]
            rcases hblk r with ⟨h4, h5, h6, h7⟩
            have hr_lt : r.val < b := r.isLt
            have hu4 : a.val % 8 = 4 ∨ a.val % 8 = 5 ∨ a.val % 8 = 6 ∨ a.val % 8 = 7 := by omega
            rcases hu4 with hmod | hmod | hmod | hmod
            · have hval : a.val = 8 * r.val + 4 := by omega
              have ha_val : v a = v ⟨8 * r.val + 4, by omega⟩ := congrArg v (Fin.ext hval)
              simp only [hmod, ↓reduceIte]
              rw [ha_val, h4]
            · have hval : a.val = 8 * r.val + 5 := by omega
              have ha_val : v a = v ⟨8 * r.val + 5, by omega⟩ := congrArg v (Fin.ext hval)
              simp only [hmod, Nat.reduceEqDiff, ↓reduceIte]
              rw [ha_val, h5]
            · have hval : a.val = 8 * r.val + 6 := by omega
              have ha_val : v a = v ⟨8 * r.val + 6, by omega⟩ := congrArg v (Fin.ext hval)
              simp only [hmod, Nat.reduceEqDiff, ↓reduceIte]
              rw [ha_val, h6]
            · have hval : a.val = 8 * r.val + 7 := by omega
              have ha_val : v a = v ⟨8 * r.val + 7, by omega⟩ := congrArg v (Fin.ext hval)
              simp only [hmod, Nat.reduceEqDiff, ↓reduceIte]
              rw [ha_val, h7]
        · simp only [encode, hlt, ↓reduceDIte]
          exact (htail a (by omega)).symm
      right_inv := by
        intro m
        funext ⟨r, u⟩
        have hr := r.isLt
        have hu := u.isLt
        have hlt : 8 * r.val + u.val < 8 * b := by omega
        have hdiv : (8 * r.val + u.val) / 8 = r.val := by omega
        have hmod : (8 * r.val + u.val) % 8 = u.val := by omega
        simp only [encode, hlt, ↓reduceDIte, hmod, hu]
        congr 1
        exact Prod.ext (Fin.ext hdiv) rfl }
  have hcard : Fintype.card {v : Fin k → Bool // inCode k b hb v} = 2 ^ (4 * b) := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm b 4]
  rw [← Fintype.card_subtype]
  exact hcard

lemma mem_checkSupp_inl (k b : Nat) (hb : 8 * b ≤ k) (r : Fin b) (u : Fin 4) (a : Fin k) :
    a ∈ checkSupp k b hb (Sum.inl (r, u)) ↔
      a.val / 8 = r.val ∧
      ((u.val = 0 ∧ (a.val % 8 = 0 ∨ a.val % 8 = 1 ∨ a.val % 8 = 4)) ∨
       (u.val = 1 ∧ (a.val % 8 = 1 ∨ a.val % 8 = 2 ∨ a.val % 8 = 5)) ∨
       (u.val = 2 ∧ (a.val % 8 = 2 ∨ a.val % 8 = 3 ∨ a.val % 8 = 6)) ∨
       (u.val = 3 ∧ (a.val % 8 = 3 ∨ a.val % 8 = 0 ∨ a.val % 8 = 7))) := by
  have hu := u.isLt
  have hr := r.isLt
  have ha := a.isLt
  unfold checkSupp
  dsimp only
  have hcases : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [h0]
    simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Nat.reduceEqDiff, false_and, true_and, or_false]
    constructor <;> intro h <;> omega
  · rw [h1]
    simp only [Nat.reduceEqDiff, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      false_and, true_and, or_false, false_or]
    constructor <;> intro h <;> omega
  · rw [h2]
    simp only [Nat.reduceEqDiff, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      false_and, true_and, or_false, false_or]
    constructor <;> intro h <;> omega
  · rw [h3]
    simp only [Nat.reduceEqDiff, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      false_and, true_and, false_or]
    constructor <;> intro h <;> omega

lemma exists_check_mem (k b : Nat) (hb : 8 * b ≤ k) (a : Fin k) :
    ∃ c : Check k b, a ∈ checkSupp k b hb c := by
  by_cases hlt : a.val < 8 * b
  · set r : Fin b := ⟨a.val / 8, by omega⟩
    have hmod : a.val % 8 < 8 := Nat.mod_lt _ (by omega)
    let u : Fin 4 := ⟨a.val % 4, Nat.mod_lt _ (by omega)⟩
    refine ⟨Sum.inl (r, u), ?_⟩
    rw [mem_checkSupp_inl]
    refine ⟨rfl, ?_⟩
    dsimp [u]
    omega
  · refine ⟨Sum.inr ⟨a, by omega⟩, ?_⟩
    simp [checkSupp]

lemma exists_check_sep (k b : Nat) (hb : 8 * b ≤ k) {a₁ a₂ : Fin k} (hne : a₁ ≠ a₂) :
    ∃ c : Check k b, (a₁ ∈ checkSupp k b hb c) ≠ (a₂ ∈ checkSupp k b hb c) := by
  have hvne : a₁.val ≠ a₂.val := fun h => hne (Fin.ext h)
  by_cases h1 : a₁.val < 8 * b
  · by_cases h2 : a₂.val < 8 * b
    · by_cases hblk : a₁.val / 8 = a₂.val / 8
      · set r : Fin b := ⟨a₁.val / 8, by omega⟩
        by_contra hall
        push Not at hall
        have hmne : a₁.val % 8 ≠ a₂.val % 8 := by omega
        have hc : ∀ (u : Fin 4),
            (a₁ ∈ checkSupp k b hb (Sum.inl (r, u))) ↔ (a₂ ∈ checkSupp k b hb (Sum.inl (r, u))) :=
          fun u => eq_iff_iff.mp (hall (Sum.inl (r, u)))
        have h0 := hc ⟨0, by omega⟩
        have h1' := hc ⟨1, by omega⟩
        have h2' := hc ⟨2, by omega⟩
        have h3' := hc ⟨3, by omega⟩
        rw [mem_checkSupp_inl, mem_checkSupp_inl] at h0 h1' h2' h3'
        have hd1 : a₁.val / 8 = r.val := rfl
        have hd2 : a₂.val / 8 = r.val := hblk.symm
        simp only [hd1, hd2, true_and, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
          false_and, or_false, false_or] at h0 h1' h2' h3'
        set x1 := a₁.val % 8
        set x2 := a₂.val % 8
        have hx1 : x1 = 0 ∨ x1 = 1 ∨ x1 = 2 ∨ x1 = 3 ∨ x1 = 4 ∨ x1 = 5 ∨ x1 = 6 ∨ x1 = 7 := by omega
        have hx2 : x2 = 0 ∨ x2 = 1 ∨ x2 = 2 ∨ x2 = 3 ∨ x2 = 4 ∨ x2 = 5 ∨ x2 = 6 ∨ x2 = 7 := by omega
        rcases hx1 with h1x | h1x | h1x | h1x | h1x | h1x | h1x | h1x <;>
          rcases hx2 with h2x | h2x | h2x | h2x | h2x | h2x | h2x | h2x <;>
          simp_all
      · rcases exists_check_mem k b hb a₁ with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        intro heq
        have hc2 : a₂ ∈ checkSupp k b hb c := heq ▸ hc
        cases c with
        | inl p =>
          rw [mem_checkSupp_inl] at hc hc2
          exact hblk (hc.1.trans hc2.1.symm)
        | inr a =>
          simp only [checkSupp, Finset.mem_singleton] at hc hc2
          exact hne (hc.trans hc2.symm)
    · refine ⟨Sum.inr ⟨a₂, by omega⟩, ?_⟩
      simp only [checkSupp, Finset.mem_singleton]
      intro heq
      have : a₁ = a₂ := (eq_iff_iff.mp heq).mpr trivial
      exact hne this
  · refine ⟨Sum.inr ⟨a₁, by omega⟩, ?_⟩
    simp only [checkSupp, Finset.mem_singleton]
    intro heq
    have : a₂ = a₁ := (eq_iff_iff.mp heq).mp trivial
    exact hne this.symm

lemma syn_ind_ne_zero (k b : Nat) (hb : 8 * b ≤ k) {U : Finset (Fin k)}
    (hUne : U.Nonempty) (hUle : U.card ≤ 2) :
    ∃ c : Check k b, syn k b hb (fun a => decide (a ∈ U)) c = true := by
  have hcard : U.card = 1 ∨ U.card = 2 := by
    have := Finset.Nonempty.card_pos hUne
    omega
  rcases hcard with h1 | h2
  · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    rcases exists_check_mem k b hb a with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    unfold syn
    rw [xorSum_eq_single hc _ (fun x _ hne => by simp [hne])]
    simp
  · rcases Finset.card_eq_two.mp h2 with ⟨a₁, a₂, hne, rfl⟩
    rcases exists_check_sep k b hb hne with ⟨c, hsep⟩
    refine ⟨c, ?_⟩
    unfold syn xorSum
    have hflt : (checkSupp k b hb c).filter (fun a => decide (a ∈ ({a₁, a₂} : Finset (Fin k))) = true) =
        checkSupp k b hb c ∩ {a₁, a₂} := by
      ext a
      simp
    rw [hflt]
    by_cases h1 : a₁ ∈ checkSupp k b hb c
    · have h2 : a₂ ∉ checkSupp k b hb c := fun h => hsep (propext ⟨fun _ => h, fun _ => h1⟩)
      have heq : checkSupp k b hb c ∩ {a₁, a₂} = {a₁} := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, rfl | rfl⟩
          · rfl
          · exact absurd ha h2
        · rintro rfl; exact ⟨h1, Or.inl rfl⟩
      rw [heq]; simp
    · have h2 : a₂ ∈ checkSupp k b hb c := by
        by_contra h2'
        exact hsep (propext ⟨fun h => absurd h h1, fun h => absurd h h2'⟩)
      have heq : checkSupp k b hb c ∩ {a₁, a₂} = {a₂} := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, rfl | rfl⟩
          · exact absurd ha h1
          · rfl
        · rintro rfl; exact ⟨h2, Or.inr rfl⟩
      rw [heq]; simp

def Srel (k b : Nat) (hb : 8 * b ≤ k) (x y : Fin k → Bool) : Prop :=
  inCode k b hb (vxor y (Tmap k x))

lemma degree_counts (k b : Nat) (hk : 3 ≤ k) (hb : 8 * b ≤ k) (f : Fin k → Bool) :
    (Finset.univ.filter (fun y => Srel k b hb f y)).card = 2 ^ (4 * b) ∧
    (Finset.univ.filter (fun x => Srel k b hb x f)).card = 2 ^ (4 * b) ∧
    (Finset.univ.filter (fun x => Srel k b hb x (vxor x f))).card = 2 ^ (4 * b) := by
  have hcode := card_inCode k b hb
  refine ⟨?_, ?_, ?_⟩
  · let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun y => vxor y (Tmap k f)
        invFun := fun z => vxor z (Tmap k f)
        left_inv := fun y => vxor_cancel_right y (Tmap k f)
        right_inv := fun z => vxor_cancel_right z (Tmap k f) }
    rw [← hcode]
    apply Finset.card_bij (fun y _ => e y)
    · intro y hy
      have hy' : inCode k b hb (vxor y (Tmap k f)) := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'⟩
    · intro y₁ _ y₂ _ h; exact e.injective h
    · intro z hz
      have hz' : inCode k b hb z := (Finset.mem_filter.mp hz).2
      refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply z⟩
      simpa only [Srel, e, Equiv.coe_fn_symm_mk, vxor_cancel_right] using hz'
  · let eT : (Fin k → Bool) ≃ (Fin k → Bool) := Equiv.ofBijective (Tmap k) (Tmap_bijective k hk)
    let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun x => vxor f (eT x)
        invFun := fun z => eT.symm (vxor f z)
        left_inv := fun x => by simp [vxor_cancel_left]
        right_inv := fun z => by simp [vxor_cancel_left] }
    rw [← hcode]
    apply Finset.card_bij (fun x _ => e x)
    · intro x hx
      have hx' : inCode k b hb (vxor f (Tmap k x)) := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro z hz
      have hz' : inCode k b hb z := (Finset.mem_filter.mp hz).2
      refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply z⟩
      have heq : vxor f (Tmap k (e.symm z)) = z := e.apply_symm_apply z
      change inCode k b hb (vxor f (Tmap k (e.symm z)))
      rw [heq]
      exact hz'
  · let eIT : (Fin k → Bool) ≃ (Fin k → Bool) :=
      Equiv.ofBijective (fun x => vxor x (Tmap k x)) (IT_bijective k hk)
    let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun x => vxor f (eIT x)
        invFun := fun z => eIT.symm (vxor f z)
        left_inv := fun x => by simp [vxor_cancel_left]
        right_inv := fun z => by simp [vxor_cancel_left] }
    rw [← hcode]
    apply Finset.card_bij (fun x _ => e x)
    · intro x hx
      have hx' : inCode k b hb (vxor (vxor x f) (Tmap k x)) := (Finset.mem_filter.mp hx).2
      have heq : vxor (vxor x f) (Tmap k x) = e x := by
        change vxor (vxor x f) (Tmap k x) = vxor f (vxor x (Tmap k x))
        rw [vxor_comm x f, vxor_assoc]
      rw [heq] at hx'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro z hz
      have hz' : inCode k b hb z := (Finset.mem_filter.mp hz).2
      refine ⟨e.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply z⟩
      have heq : vxor (vxor (e.symm z) f) (Tmap k (e.symm z)) = z := by
        rw [vxor_comm (e.symm z) f, vxor_assoc]
        exact e.apply_symm_apply z
      change inCode k b hb (vxor (vxor (e.symm z) f) (Tmap k (e.symm z)))
      rw [heq]
      exact hz'

lemma greedy_pivots {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Active : Finset α) (M : α → β → Bool)
    (hcol : ∀ i ∈ Active, ∃ c : β, M i c = true)
    (hrow : ∀ c : β, (Active.filter (fun i => M i c = true)).card ≤ 3) :
    ∀ Rem : Finset α, Rem ⊆ Active →
      ∃ L : List (α × β),
        (L.map Prod.fst).Nodup ∧
        (∀ p ∈ L, p.1 ∈ Rem ∧ M p.1 p.2 = true) ∧
        (∀ (i j : Nat) (hi : i < L.length) (hj : j < L.length), i < j →
          M (L[j]).1 (L[i]).2 = false) ∧
        Rem.card ≤ 3 * L.length := by
  intro Rem
  induction hsz : Rem.card using Nat.strong_induction_on generalizing Rem with
  | ind n ih =>
    intro hsub
    by_cases hemp : Rem = ∅
    · subst hemp
      refine ⟨[], by simp, by simp, fun i _ hi => by simp at hi, by rw [← hsz]; simp⟩
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨i₀, hi₀⟩
      rcases hcol i₀ (hsub hi₀) with ⟨c₀, hc₀⟩
      let Kill := Rem.filter (fun i => M i c₀ = true)
      let Rem' := Rem \ Kill
      have hi₀_kill : i₀ ∈ Kill := Finset.mem_filter.mpr ⟨hi₀, hc₀⟩
      have hKill_le : Kill.card ≤ 3 :=
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hrow c₀)
      have hRem'_sub : Rem' ⊆ Active := Finset.Subset.trans Finset.sdiff_subset hsub
      have hKill_sub : Kill ⊆ Rem := Finset.filter_subset _ _
      have hcard_split : Rem'.card + Kill.card = Rem.card := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hKill_sub]
      have hKill_pos : 0 < Kill.card := Finset.Nonempty.card_pos ⟨i₀, hi₀_kill⟩
      have hlt : Rem'.card < n := by omega
      rcases ih Rem'.card hlt Rem' rfl hRem'_sub with ⟨L', hnodup', hmem', htri', hcard'⟩
      refine ⟨(i₀, c₀) :: L', ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnodup'⟩
        intro hi₀_in
        rcases List.mem_map.mp hi₀_in with ⟨p, hpL, hp1⟩
        have hp_rem' : p.1 ∈ Rem' := (hmem' p hpL).1
        rw [hp1] at hp_rem'
        exact (Finset.mem_sdiff.mp hp_rem').2 hi₀_kill
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · exact ⟨hi₀, hc₀⟩
        · exact ⟨(Finset.mem_sdiff.mp (hmem' p hp').1).1, (hmem' p hp').2⟩
      · intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hj' : j' < L'.length := by simp at hj; omega
            have hmem : L'[j']'hj' ∈ L' := List.getElem_mem hj'
            have hnotKill : (L'[j']'hj').1 ∉ Kill := (Finset.mem_sdiff.mp (hmem' _ hmem).1).2
            have hinRem : (L'[j']'hj').1 ∈ Rem := (Finset.mem_sdiff.mp (hmem' _ hmem).1).1
            by_cases hm : M (L'[j']'hj').1 c₀ = true
            · exact absurd (Finset.mem_filter.mpr ⟨hinRem, hm⟩) hnotKill
            · exact Bool.eq_false_iff.mpr hm
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_succ]
            exact htri' i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
      · simp only [List.length_cons]
        omega

lemma localPair_bound (k b : Nat) (hb : 8 * b ≤ k)
    (R : (Fin k → Bool) → (Fin k → Bool) → Prop)
    (hR : ∀ x, ∃ (base : Fin k → Bool) (q : Nat) (ed : Fin q → Finset (Fin k)),
      q ≤ (k + 1) / 2 ∧ (∀ i, (ed i).card ≤ 2) ∧
      (∀ i j, i ≠ j → Disjoint (ed i) (ed j)) ∧
      ∀ y, R x y → ∃ on : Fin q → Bool, ∀ a,
        y a = Bool.xor (base a) (decide (∃ i, on i = true ∧ a ∈ ed i)))
    (x : Fin k → Bool) :
    (Finset.univ.filter (fun y => Srel k b hb x y ∧ R x y)).card ≤ 2 ^ ((k + 1) / 3) := by
  rcases hR x with ⟨base, q, ed, hq_le, hed_le, hed_disj, hRy⟩
  let Active : Finset (Fin q) := Finset.univ.filter (fun i => (ed i).Nonempty)
  let M : Fin q → Check k b → Bool := fun i c => syn k b hb (fun a => decide (a ∈ ed i)) c
  have hcol : ∀ i ∈ Active, ∃ c : Check k b, M i c = true := by
    intro i hi
    exact syn_ind_ne_zero k b hb (Finset.mem_filter.mp hi).2 (hed_le i)
  have hrow : ∀ c : Check k b, (Active.filter (fun i => M i c = true)).card ≤ 3 := by
    intro c
    have hex_a : ∀ i ∈ Active.filter (fun i => M i c = true),
        ∃ a : Fin k, a ∈ checkSupp k b hb c ∧ a ∈ ed i := by
      intro i hi
      have hM : M i c = true := (Finset.mem_filter.mp hi).2
      by_contra hno
      push Not at hno
      have h0 : syn k b hb (fun a => decide (a ∈ ed i)) c = false :=
        xorSum_eq_false_of_all _ _ (fun a ha => by simp [hno a ha])
      dsimp only [M] at hM
      rw [h0] at hM
      exact Bool.false_ne_true hM
    let pick : {i : Fin q // i ∈ Active.filter (fun i => M i c = true)} →
        {a : Fin k // a ∈ checkSupp k b hb c} :=
      fun i => ⟨Classical.choose (hex_a i.1 i.2), (Classical.choose_spec (hex_a i.1 i.2)).1⟩
    have hpick_ed : ∀ i, (pick i).1 ∈ ed i.1 :=
      fun i => (Classical.choose_spec (hex_a i.1 i.2)).2
    have hpick_inj : Function.Injective pick := by
      intro i₁ i₂ h
      apply Subtype.ext
      by_contra hne
      have h1 : (pick i₁).1 ∈ ed i₁.1 := hpick_ed i₁
      have h2 : (pick i₁).1 ∈ ed i₂.1 := by rw [h]; exact hpick_ed i₂
      exact Finset.disjoint_left.mp (hed_disj i₁.1 i₂.1 hne) h1 h2
    have hle := Fintype.card_le_of_injective pick hpick_inj
    rw [Fintype.card_coe, Fintype.card_coe] at hle
    exact le_trans hle (card_checkSupp_le_three k b hb c)
  rcases greedy_pivots Active M hcol hrow Active (Finset.Subset.refl _) with
    ⟨L, hnodup, hmem, htri, hcardL⟩
  let Piv : Finset (Fin q) := (L.map Prod.fst).toFinset
  have hPiv_sub : Piv ⊆ Active := by
    intro i hi
    simp only [Piv, List.mem_toFinset, List.mem_map] at hi
    rcases hi with ⟨p, hpL, rfl⟩
    exact (hmem p hpL).1
  have hPiv_card : Piv.card = L.length := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  let Free : Finset (Fin q) := Active \ Piv
  have hFree_card : Free.card ≤ (k + 1) / 3 := by
    have hact_le : Active.card ≤ q := by
      calc Active.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = q := by simp
    have hsplit : Free.card + Piv.card = Active.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hPiv_sub]
    omega
  let Sol := Finset.univ.filter (fun y : Fin k → Bool => Srel k b hb x y ∧ R x y)
  have hphi_ex : ∀ y ∈ Sol, ∃ on : Fin q → Bool,
      (∀ i, i ∉ Active → on i = false) ∧
      (∀ a, y a = Bool.xor (base a) (xorSum Active (fun i => on i && decide (a ∈ ed i)))) := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨_, hRxy⟩
    rcases hRy y hRxy with ⟨on₀, hon₀⟩
    let on : Fin q → Bool := fun i => if i ∈ Active then on₀ i else false
    refine ⟨on, fun i hi => by simp [on, hi], fun a => ?_⟩
    rw [hon₀ a]
    congr 1
    by_cases hex : ∃ i : Fin q, on₀ i = true ∧ a ∈ ed i
    · rcases hex with ⟨i₀, hi₀_on, hi₀_ed⟩
      have hi₀_act : i₀ ∈ Active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, hi₀_ed⟩⟩
      have hdec : decide (∃ i : Fin q, on₀ i = true ∧ a ∈ ed i) = true :=
        decide_eq_true_eq.mpr ⟨i₀, hi₀_on, hi₀_ed⟩
      rw [hdec]
      rw [xorSum_eq_single hi₀_act]
      · simp [on, hi₀_act, hi₀_on, hi₀_ed]
      · intro i _ hne
        have hnot : a ∉ ed i := fun h => Finset.disjoint_left.mp (hed_disj i₀ i (Ne.symm hne)) hi₀_ed h
        simp [hnot]
    · simp only [decide_eq_false hex]
      symm
      apply xorSum_eq_false_of_all
      intro i hi
      simp only [on, hi, ↓reduceIte]
      by_cases hon : on₀ i = true
      · have hnot : a ∉ ed i := fun h => hex ⟨i, hon, h⟩
        simp [hon, hnot]
      · have hf : on₀ i = false := Bool.eq_false_iff.mpr hon
        simp [hf]
  let onOf : {y : Fin k → Bool // y ∈ Sol} → (Fin q → Bool) :=
    fun y => Classical.choose (hphi_ex y.1 y.2)
  have hon_zero : ∀ y i, i ∉ Active → onOf y i = false :=
    fun y => (Classical.choose_spec (hphi_ex y.1 y.2)).1
  have hon_eq : ∀ y a, y.1 a = Bool.xor (base a) (xorSum Active (fun i => onOf y i && decide (a ∈ ed i))) :=
    fun y => (Classical.choose_spec (hphi_ex y.1 y.2)).2
  have hon_syn : ∀ y c, xorSum Active (fun i => onOf y i && M i c) = syn k b hb (vxor base (Tmap k x)) c := by
    intro y c
    have hS : inCode k b hb (vxor y.1 (Tmap k x)) := (Finset.mem_filter.mp y.2).2.1
    have h0 : syn k b hb (vxor y.1 (Tmap k x)) c = false := hS c
    have h1 : vxor y.1 (Tmap k x) =
        vxor (vxor base (Tmap k x)) (fun a => xorSum Active (fun i => onOf y i && decide (a ∈ ed i))) := by
      funext a
      simp only [vxor, hon_eq y a]
      cases base a <;> cases Tmap k x a <;>
        cases xorSum Active (fun i => onOf y i && decide (a ∈ ed i)) <;> rfl
    rw [h1, syn_vxor] at h0
    have h2 : syn k b hb (fun a => xorSum Active (fun i => onOf y i && decide (a ∈ ed i))) c =
        xorSum Active (fun i => onOf y i && M i c) := by
      unfold syn
      rw [xorSum_comm]
      apply xorSum_congr
      intro i _
      cases hon : onOf y i
      · simp only [Bool.false_and]
        exact xorSum_eq_false_of_all _ _ (fun _ _ => rfl)
      · simp only [Bool.true_and, M, syn]
    rw [h2] at h0
    cases ha : syn k b hb (vxor base (Tmap k x)) c <;>
      cases hb' : xorSum Active (fun i => onOf y i && M i c) <;>
      simp [ha, hb'] at h0 ⊢
  let restrict : {y : Fin k → Bool // y ∈ Sol} → ({i : Fin q // i ∈ Free} → Bool) :=
    fun y i => onOf y i.1
  have hrestrict_inj : Function.Injective restrict := by
    intro y₁ y₂ heq
    let z : Fin q → Bool := vxor (onOf y₁) (onOf y₂)
    have hz_free : ∀ i ∈ Free, z i = false := by
      intro i hi
      have h12 : onOf y₁ i = onOf y₂ i := congrFun heq ⟨i, hi⟩
      simp [z, vxor, h12]
    have hz_syn : ∀ c, xorSum Active (fun i => z i && M i c) = false := by
      intro c
      have h1 : (fun i => z i && M i c) =
          fun i => Bool.xor (onOf y₁ i && M i c) (onOf y₂ i && M i c) := by
        funext i
        simp only [z, vxor]
        cases onOf y₁ i <;> cases onOf y₂ i <;> cases M i c <;> rfl
      rw [h1, xorSum_vxor, hon_syn y₁ c, hon_syn y₂ c]
      cases syn k b hb (vxor base (Tmap k x)) c <;> rfl
    have hz_piv : ∀ (idx : Nat) (hidx : idx < L.length), z (L[idx]).1 = false := by
      intro idx
      induction idx using Nat.strong_induction_on with
      | ind idx ih =>
        intro hidx
        have hmem_i := hmem L[idx] (List.getElem_mem hidx)
        have hzero := hz_syn (L[idx]).2
        have hsing := xorSum_eq_single hmem_i.1 (fun i => z i && M i (L[idx]).2) (by
          intro i hi hne
          by_cases hipiv : i ∈ Piv
          · simp only [Piv, List.mem_toFinset, List.mem_map] at hipiv
            rcases hipiv with ⟨p, hpL, rfl⟩
            rcases List.mem_iff_getElem.mp hpL with ⟨j, hj, rfl⟩
            have hne_idx : j ≠ idx := fun h => hne (by subst h; rfl)
            rcases lt_or_gt_of_ne hne_idx with hlt | hgt
            · rw [ih j hlt hj]; rfl
            · rw [htri idx j hidx hj hgt]; simp
          · have hifree : i ∈ Free := Finset.mem_sdiff.mpr ⟨hi, hipiv⟩
            rw [hz_free i hifree]; rfl)
        rw [hsing, hmem_i.2, Bool.and_true] at hzero
        exact hzero
    have hz_act : ∀ i ∈ Active, z i = false := by
      intro i hi
      by_cases hipiv : i ∈ Piv
      · simp only [Piv, List.mem_toFinset, List.mem_map] at hipiv
        rcases hipiv with ⟨p, hpL, rfl⟩
        rcases List.mem_iff_getElem.mp hpL with ⟨idx, hidx, rfl⟩
        exact hz_piv idx hidx
      · exact hz_free i (Finset.mem_sdiff.mpr ⟨hi, hipiv⟩)
    apply Subtype.ext
    funext a
    rw [hon_eq y₁ a, hon_eq y₂ a]
    congr 1
    apply xorSum_congr
    intro i hi
    have hz0 := hz_act i hi
    have h12 : onOf y₁ i = onOf y₂ i := by
      simp only [z, vxor] at hz0
      cases h1 : onOf y₁ i <;> cases h2 : onOf y₂ i <;> simp [h1, h2] at hz0 ⊢
    rw [h12]
  have hcard := Fintype.card_le_of_injective restrict hrestrict_inj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcard
  exact le_trans hcard (Nat.pow_le_pow_right (by omega) hFree_card)

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma foldl_stepWires_length (gs : List Gate) :
    ∀ x : List Bool, (gs.foldl stepWires x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp
  | cons g gs ih =>
    intro x
    simp only [List.foldl_cons, ih, stepWires, List.length_append, List.length_cons, List.length_nil]
    omega

lemma foldl_stepWires_getD_lt (gs : List Gate) :
    ∀ (x : List Bool) (v : Nat), v < x.length →
      (gs.foldl stepWires x).getD v false = x.getD v false := by
  induction gs with
  | nil => intro x v _; rfl
  | cons g gs ih =>
    intro x v hv
    simp only [List.foldl_cons]
    have hv' : v < (stepWires x g).length := by
      simp only [stepWires, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [ih (stepWires x g) v hv']
    simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hv]

lemma wires_getD_lt (gs : List Gate) (x : List Bool) (v : Nat) (hv : v < x.length) :
    ((Circuit.mk gs 0).wires x).getD v false = x.getD v false :=
  foldl_stepWires_getD_lt gs x v hv

def Extends (gs₁ gs₂ : List Gate) : Prop :=
  ∃ extra : List Gate, gs₂ = gs₁ ++ extra

lemma Extends.refl (gs : List Gate) : Extends gs gs :=
  ⟨[], by simp⟩

lemma Extends.trans {gs₁ gs₂ gs₃ : List Gate} (h1 : Extends gs₁ gs₂) (h2 : Extends gs₂ gs₃) :
    Extends gs₁ gs₃ := by
  rcases h1 with ⟨e1, rfl⟩
  rcases h2 with ⟨e2, rfl⟩
  exact ⟨e1 ++ e2, by rw [List.append_assoc]⟩

lemma Extends.eval {gs₁ gs₂ : List Gate} (h : Extends gs₁ gs₂) (x : List Bool) (v : Nat)
    (hv : v < x.length + gs₁.length) :
    ((Circuit.mk gs₂ 0).wires x).getD v false = ((Circuit.mk gs₁ 0).wires x).getD v false := by
  rcases h with ⟨extra, rfl⟩
  change ((gs₁ ++ extra).foldl stepWires x).getD v false = (gs₁.foldl stepWires x).getD v false
  rw [List.foldl_append]
  have hlen : v < (gs₁.foldl stepWires x).length := by
    rw [foldl_stepWires_length]
    exact hv
  exact foldl_stepWires_getD_lt extra _ v hlen

lemma Extends.le_length {gs₁ gs₂ : List Gate} (h : Extends gs₁ gs₂) :
    gs₁.length ≤ gs₂.length := by
  rcases h with ⟨extra, rfl⟩
  simp

lemma pushGate_eval (gs : List Gate) (g : Gate) (x : List Bool) :
    ((Circuit.mk (gs ++ [g]) 0).wires x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map (fun v => ((Circuit.mk gs 0).wires x).getD v false)) := by
  change ((gs ++ [g]).foldl stepWires x).getD (x.length + gs.length) false = _
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  set w := gs.foldl stepWires x
  have hw : w.length = x.length + gs.length := foldl_stepWires_length gs x
  simp only [stepWires, List.getD_eq_getElem?_getD, ← hw,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]
  rfl

def bitsOf {k : Nat} (x : Fin (2 ^ k)) (i : Fin k) : Bool :=
  x.val.testBit i.val

def ofBits : (k : Nat) → (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by simp⟩
  | k + 1, f =>
    ⟨2 * (ofBits k (fun j => f j.succ)).val + if f 0 then 1 else 0, by
      have h := (ofBits k (fun j => f j.succ)).isLt
      rw [pow_succ']
      split_ifs <;> omega⟩

lemma testBit_ofBits : ∀ (k : Nat) (f : Fin k → Bool) (j : Fin k),
    Nat.testBit (ofBits k f).val j.val = f j
  | 0, _, j => Fin.elim0 j
  | k + 1, f, j => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [ofBits, Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp
    · simp only [ofBits, Fin.val_succ, Nat.testBit_succ]
      have hdiv : (2 * (ofBits k (fun i => f i.succ)).val + if f 0 then 1 else 0) / 2 =
          (ofBits k (fun i => f i.succ)).val := by
        split_ifs <;> omega
      rw [hdiv]
      exact testBit_ofBits k (fun i => f i.succ) j'

lemma bitsOf_bijective (k : Nat) : Function.Bijective (bitsOf (k := k)) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < k
    · exact congrFun h ⟨j, hj⟩
    · have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le y.isLt hpow)]
  · intro f
    refine ⟨ofBits k f, ?_⟩
    funext j
    exact testBit_ofBits k f j

def monoOrList (n : Nat) (gs : List Gate) : List Nat → List Gate × Nat
  | [] => (gs, 0)
  | [w] => (gs, w)
  | w :: w' :: ws =>
    let res := monoOrList n gs (w' :: ws)
    (res.1 ++ [⟨GateOp.or, [w, res.2]⟩], n + res.1.length)

lemma monoOrList_spec (n : Nat) (gs : List Gate) (hM : Monotone2 ⟨gs, 0⟩) :
    ∀ (ws : List Nat), ws ≠ [] → (∀ w ∈ ws, w < n + gs.length) →
      let res := monoOrList n gs ws
      Monotone2 ⟨res.1, 0⟩ ∧
      Extends gs res.1 ∧
      res.1.length = gs.length + (ws.length - 1) ∧
      res.2 < n + res.1.length ∧
      ∀ x : List Bool, x.length = n →
        ((Circuit.mk res.1 0).wires x).getD res.2 false =
          ws.any (fun w => ((Circuit.mk gs 0).wires x).getD w false) := by
  intro ws
  induction ws with
  | nil => intro h; exact absurd rfl h
  | cons w rest ih =>
    cases rest with
    | nil =>
      intro _ hlt
      refine ⟨hM, Extends.refl gs, by simp [monoOrList], hlt w (by simp), ?_⟩
      intro x _
      simp [monoOrList]
    | cons w' ws' =>
      intro _ hlt
      dsimp only [monoOrList]
      have ih' := ih (List.cons_ne_nil _ _) (fun v hv => hlt v (List.mem_cons_of_mem _ hv))
      rcases ih' with ⟨hM1, hExt1, hlen1, hw1, heval1⟩
      set res1 := monoOrList n gs (w' :: ws')
      let g : Gate := ⟨GateOp.or, [w, res1.2]⟩
      have hM2 : Monotone2 ⟨res1.1 ++ [g], 0⟩ := by
        intro g' hg'
        simp only [List.mem_append, List.mem_singleton] at hg'
        rcases hg' with h1 | rfl
        · exact hM1 g' h1
        · exact ⟨Or.inr rfl, by simp [g]⟩
      have hExt2 : Extends gs (res1.1 ++ [g]) := hExt1.trans ⟨[g], rfl⟩
      have hlen2 : (res1.1 ++ [g]).length = gs.length + ((w :: w' :: ws').length - 1) := by
        rw [List.length_append, List.length_singleton, hlen1]
        simp only [List.length_cons]
        omega
      have hw2 : n + res1.1.length < n + (res1.1 ++ [g]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      refine ⟨hM2, hExt2, hlen2, hw2, ?_⟩
      intro x hx
      change ((Circuit.mk (res1.1 ++ [g]) 0).wires x).getD (n + res1.1.length) false = _
      rw [← hx, pushGate_eval]
      simp only [g, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq,
        Bool.or_false]
      have hw_old : ((Circuit.mk res1.1 0).wires x).getD w false =
          ((Circuit.mk gs 0).wires x).getD w false :=
        hExt1.eval x w (by rw [hx]; exact hlt w (by simp))
      rw [hw_old, heval1 x hx]
      rfl

lemma rep_size_bound (k b : Nat) (hk : 3 ≤ k) (hb : 8 * b ≤ k) :
    RepSizeAtMost (fun x y : Fin (2 ^ k) => decide (Srel k b hb (bitsOf x) (bitsOf y)))
      (2 * 2 ^ k - 1) := by
  set N := 2 ^ k
  have hN_pos : 1 ≤ N := Nat.one_le_pow k 2 (by omega)
  let eBits : Fin N ≃ (Fin k → Bool) := Equiv.ofBijective (bitsOf (k := k)) (bitsOf_bijective k)
  let eT : (Fin k → Bool) ≃ (Fin k → Bool) := Equiv.ofBijective (Tmap k) (Tmap_bijective k hk)
  let labL : Fin N → (Check k b → Bool) := fun u => syn k b hb (Tmap k (bitsOf u))
  let labR : Fin N → (Check k b → Bool) := fun v => syn k b hb (bitsOf v)
  let cosetSet : Finset (Check k b → Bool) := Finset.univ.image labR
  let cosets : List (Check k b → Bool) := cosetSet.toList
  have hcosets_nodup : cosets.Nodup := Finset.nodup_toList _
  have hcosets_ne : cosets ≠ [] := by
    intro h
    have hmem : labR ⟨0, hN_pos⟩ ∈ cosets := by
      simp [cosets, cosetSet]
    rw [h] at hmem
    exact List.not_mem_nil hmem
  have hL_list_ne : ∀ c ∈ cosets,
      ((List.finRange N).filter (fun u => decide (labL u = c))) ≠ [] := by
    intro c hc
    have hc' : c ∈ cosetSet := Finset.mem_toList.mp hc
    rcases Finset.mem_image.mp hc' with ⟨v, _, rfl⟩
    let u : Fin N := eBits.symm (eT.symm (bitsOf v))
    have hu_eq : labL u = labR v := by
      dsimp only [labL, labR, u]
      have h1 : bitsOf (eBits.symm (eT.symm (bitsOf v))) = eT.symm (bitsOf v) :=
        eBits.apply_symm_apply _
      rw [h1]
      have h2 : Tmap k (eT.symm (bitsOf v)) = bitsOf v := eT.apply_symm_apply _
      rw [h2]
    intro hemp
    have hmem : u ∈ (List.finRange N).filter (fun u => decide (labL u = labR v)) := by
      simp [hu_eq]
    rw [hemp] at hmem
    exact List.not_mem_nil hmem
  have hR_list_ne : ∀ c ∈ cosets,
      ((List.finRange N).filter (fun v => decide (labR v = c))) ≠ [] := by
    intro c hc
    have hc' : c ∈ cosetSet := Finset.mem_toList.mp hc
    rcases Finset.mem_image.mp hc' with ⟨v, _, rfl⟩
    intro hemp
    have hmem : v ∈ (List.finRange N).filter (fun v' => decide (labR v' = labR v)) := by
      simp
    rw [hemp] at hmem
    exact List.not_mem_nil hmem
  let Lws : (Check k b → Bool) → List Nat := fun c =>
    ((List.finRange N).filter (fun u => decide (labL u = c))).map (fun u => u.val)
  let Rws : (Check k b → Bool) → List Nat := fun c =>
    ((List.finRange N).filter (fun v => decide (labR v = c))).map (fun v => N + v.val)
  have buildCosets : ∀ (cs : List (Check k b → Bool)),
      (∀ c ∈ cs, c ∈ cosets) →
      ∃ (gs : List Gate) (andWs : List Nat),
        Monotone2 ⟨gs, 0⟩ ∧
        gs.length = (cs.map (fun c => (Lws c).length + (Rws c).length - 1)).sum ∧
        andWs.length = cs.length ∧
        (∀ w ∈ andWs, w < 2 * N + gs.length) ∧
        ∀ (u v : Fin N),
          andWs.any (fun w => ((Circuit.mk gs 0).wires (oneEach u v)).getD w false) =
            decide (∃ c ∈ cs, labL u = c ∧ labR v = c) := by
    intro cs
    induction cs with
    | nil =>
      intro _
      refine ⟨[], [], (fun _ h => nomatch h), by simp, rfl, by simp, ?_⟩
      intro u v
      simp
    | cons c rest ih =>
      intro hcs
      have hc_mem : c ∈ cosets := hcs c (by simp)
      rcases ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) with
        ⟨gs0, andWs0, hM0, hlen0, hlenW0, hltW0, heval0⟩
      have hLne : Lws c ≠ [] := by
        simp only [Lws, ne_eq, List.map_eq_nil_iff]
        exact hL_list_ne c hc_mem
      have hRne : Rws c ≠ [] := by
        simp only [Rws, ne_eq, List.map_eq_nil_iff]
        exact hR_list_ne c hc_mem
      have hLlt : ∀ w ∈ Lws c, w < 2 * N + gs0.length := by
        intro w hw
        simp only [Lws, List.mem_map] at hw
        rcases hw with ⟨u, _, rfl⟩
        have := u.isLt
        omega
      have hRlt0 : ∀ w ∈ Rws c, w < 2 * N + gs0.length := by
        intro w hw
        simp only [Rws, List.mem_map] at hw
        rcases hw with ⟨v, _, rfl⟩
        have := v.isLt
        omega
      rcases monoOrList_spec (2 * N) gs0 hM0 (Lws c) hLne hLlt with
        ⟨hM1, hExt1, hlen1, hwL, hevalL⟩
      set res1 := monoOrList (2 * N) gs0 (Lws c)
      have hRlt1 : ∀ w ∈ Rws c, w < 2 * N + res1.1.length :=
        fun w hw => lt_of_lt_of_le (hRlt0 w hw) (Nat.add_le_add_left hExt1.le_length _)
      rcases monoOrList_spec (2 * N) res1.1 hM1 (Rws c) hRne hRlt1 with
        ⟨hM2, hExt2, hlen2, hwR, hevalR⟩
      set res2 := monoOrList (2 * N) res1.1 (Rws c)
      let gAnd : Gate := ⟨GateOp.and, [res1.2, res2.2]⟩
      let gs3 := res2.1 ++ [gAnd]
      let wAnd := 2 * N + res2.1.length
      have hM3 : Monotone2 ⟨gs3, 0⟩ := by
        intro g hg
        simp only [gs3, List.mem_append, List.mem_singleton] at hg
        rcases hg with h | rfl
        · exact hM2 g h
        · exact ⟨Or.inl rfl, by simp [gAnd]⟩
      have hLpos : 1 ≤ (Lws c).length := Nat.pos_of_ne_zero (by intro h; exact hLne (List.eq_nil_of_length_eq_zero h))
      have hRpos : 1 ≤ (Rws c).length := Nat.pos_of_ne_zero (by intro h; exact hRne (List.eq_nil_of_length_eq_zero h))
      have hlen3 : gs3.length = ((c :: rest).map (fun c => (Lws c).length + (Rws c).length - 1)).sum := by
        simp only [gs3, List.length_append, List.length_singleton, hlen2, hlen1, hlen0,
          List.map_cons, List.sum_cons]
        omega
      have hExt03 : Extends gs0 gs3 := (hExt1.trans hExt2).trans ⟨[gAnd], rfl⟩
      have hExt12 : Extends res1.1 res2.1 := hExt2
      refine ⟨gs3, wAnd :: andWs0, hM3, hlen3, by simp [hlenW0], ?_, ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw0
        · simp [wAnd, gs3]
        · exact lt_of_lt_of_le (hltW0 w hw0) (Nat.add_le_add_left hExt03.le_length _)
      · intro u v
        have hlen_in : (oneEach u v).length = 2 * N := by
          simp [oneEach, N]; omega
        have hold : andWs0.any (fun w => ((Circuit.mk gs3 0).wires (oneEach u v)).getD w false) =
            andWs0.any (fun w => ((Circuit.mk gs0 0).wires (oneEach u v)).getD w false) := by
          rw [Bool.eq_iff_iff]
          simp only [List.any_eq_true]
          constructor
          · rintro ⟨w, hw, hval⟩
            rw [hExt03.eval (oneEach u v) w (by rw [hlen_in]; exact hltW0 w hw)] at hval
            exact ⟨w, hw, hval⟩
          · rintro ⟨w, hw, hval⟩
            refine ⟨w, hw, ?_⟩
            rw [hExt03.eval (oneEach u v) w (by rw [hlen_in]; exact hltW0 w hw)]
            exact hval
        have hnew : ((Circuit.mk gs3 0).wires (oneEach u v)).getD wAnd false =
            decide (labL u = c ∧ labR v = c) := by
          dsimp only [gs3, wAnd]
          rw [← hlen_in, pushGate_eval]
          simp only [gAnd, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
            id_eq, Bool.and_true]
          have hL_val : ((Circuit.mk res2.1 0).wires (oneEach u v)).getD res1.2 false =
              decide (labL u = c) := by
            rw [hExt12.eval (oneEach u v) res1.2 (by rw [hlen_in]; exact hwL),
              hevalL (oneEach u v) hlen_in]
            have hLany : (Lws c).any (fun w => ((Circuit.mk gs0 0).wires (oneEach u v)).getD w false) =
                decide (labL u = c) := by
              rw [Bool.eq_iff_iff]
              simp only [List.any_eq_true, Lws, List.mem_map, List.mem_filter, List.mem_finRange,
                true_and, decide_eq_true_eq]
              constructor
              · rintro ⟨w, ⟨u', hu', rfl⟩, hval⟩
                have hlt_in : u'.val < (oneEach u v).length := by rw [hlen_in]; have := u'.isLt; omega
                rw [wires_getD_lt gs0 (oneEach u v) u'.val hlt_in] at hval
                have hu'_eq : u' = u := by
                  simp only [oneEach, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by simp [u'.isLt] : u'.val < (List.ofFn (fun i : Fin N => decide (i = u))).length),
                    List.getElem?_ofFn, u'.isLt, ↓reduceDIte, Option.getD_some,
                    decide_eq_true_eq] at hval
                  exact hval
                rw [← hu'_eq]
                exact hu'
              · intro hu_eq
                refine ⟨u.val, ⟨u, hu_eq, rfl⟩, ?_⟩
                have hlt_in : u.val < (oneEach u v).length := by rw [hlen_in]; have := u.isLt; omega
                rw [wires_getD_lt gs0 (oneEach u v) u.val hlt_in]
                simp only [oneEach, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by simp [u.isLt] : u.val < (List.ofFn (fun i : Fin N => decide (i = u))).length),
                  List.getElem?_ofFn, u.isLt, ↓reduceDIte, Option.getD_some, decide_eq_true_eq]
            exact hLany
          have hR_val : ((Circuit.mk res2.1 0).wires (oneEach u v)).getD res2.2 false =
              decide (labR v = c) := by
            rw [hevalR (oneEach u v) hlen_in]
            rw [Bool.eq_iff_iff]
            simp only [List.any_eq_true, Rws, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq]
            constructor
            · rintro ⟨w, ⟨v', hv', rfl⟩, hval⟩
              have hlt_in : N + v'.val < (oneEach u v).length := by rw [hlen_in]; have := v'.isLt; omega
              rw [wires_getD_lt res1.1 (oneEach u v) (N + v'.val) hlt_in] at hval
              have hv'_eq : v' = v := by
                simp only [oneEach, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by simp : (List.ofFn (fun i : Fin N => decide (i = u))).length ≤ N + v'.val),
                  List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn, v'.isLt,
                  ↓reduceDIte, Option.getD_some, decide_eq_true_eq] at hval
                exact hval
              rw [← hv'_eq]
              exact hv'
            · intro hv_eq
              refine ⟨N + v.val, ⟨v, hv_eq, rfl⟩, ?_⟩
              have hlt_in : N + v.val < (oneEach u v).length := by rw [hlen_in]; have := v.isLt; omega
              rw [wires_getD_lt res1.1 (oneEach u v) (N + v.val) hlt_in]
              simp only [oneEach, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by simp : (List.ofFn (fun i : Fin N => decide (i = u))).length ≤ N + v.val),
                List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_ofFn, v.isLt,
                ↓reduceDIte, Option.getD_some, decide_eq_true_eq]
          rw [hL_val, hR_val]
          cases h1 : decide (labL u = c) <;> cases h2 : decide (labR v = c) <;> simp_all
        simp only [List.any_cons, hnew, hold, heval0 u v]
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨c', hc', h1, h2⟩)
          · exact ⟨c, Or.inl rfl, h1, h2⟩
          · exact ⟨c', Or.inr hc', h1, h2⟩
        · rintro ⟨c', rfl | hc', h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨c', hc', h1, h2⟩
  rcases buildCosets cosets (fun _ h => h) with ⟨gs, andWs, hM, hlen_gs, hlen_W, hlt_W, heval_W⟩
  have hWne : andWs ≠ [] := by
    intro h
    rw [h] at hlen_W
    exact hcosets_ne (List.eq_nil_of_length_eq_zero hlen_W.symm)
  rcases monoOrList_spec (2 * N) gs hM andWs hWne hlt_W with
    ⟨hMf, _, hlen_f, _, heval_f⟩
  set resf := monoOrList (2 * N) gs andWs
  have hsum_L : (cosets.map (fun c => (Lws c).length)).sum = N := by
    have h1 : (cosets.map (fun c => (Lws c).length)).sum =
        cosetSet.sum (fun c => (Finset.univ.filter (fun u : Fin N => labL u = c)).card) := by
      have hto : cosets.toFinset = cosetSet := Finset.toList_toFinset cosetSet
      rw [← hto, List.sum_toFinset _ hcosets_nodup]
      congr 1
      apply List.map_congr_left
      intro c _
      simp only [Lws, List.length_map]
      have hnd : ((List.finRange N).filter (fun u => decide (labL u = c))).Nodup :=
        (List.nodup_finRange N).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext u
      simp
    rw [h1]
    have hmaps : ∀ u ∈ (Finset.univ : Finset (Fin N)), labL u ∈ cosetSet := by
      intro u _
      simp only [cosetSet, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨eBits.symm (Tmap k (bitsOf u)), ?_⟩
      dsimp only [labR, labL]
      have hbits : bitsOf (eBits.symm (Tmap k (bitsOf u))) = Tmap k (bitsOf u) :=
        eBits.apply_symm_apply _
      rw [hbits]
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ, Fintype.card_fin] at hfib
    exact hfib.symm
  have hsum_R : (cosets.map (fun c => (Rws c).length)).sum = N := by
    have h1 : (cosets.map (fun c => (Rws c).length)).sum =
        cosetSet.sum (fun c => (Finset.univ.filter (fun v : Fin N => labR v = c)).card) := by
      have hto : cosets.toFinset = cosetSet := Finset.toList_toFinset cosetSet
      rw [← hto, List.sum_toFinset _ hcosets_nodup]
      congr 1
      apply List.map_congr_left
      intro c _
      simp only [Rws, List.length_map]
      have hnd : ((List.finRange N).filter (fun v => decide (labR v = c))).Nodup :=
        (List.nodup_finRange N).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext v
      simp
    rw [h1]
    have hmaps : ∀ v ∈ (Finset.univ : Finset (Fin N)), labR v ∈ cosetSet :=
      fun v _ => Finset.mem_image_of_mem labR (Finset.mem_univ v)
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ, Fintype.card_fin] at hfib
    exact hfib.symm
  have hsum_sub : (cosets.map (fun c => (Lws c).length + (Rws c).length - 1)).sum + cosets.length =
      (cosets.map (fun c => (Lws c).length)).sum + (cosets.map (fun c => (Rws c).length)).sum := by
    have hgen : ∀ (l : List (Check k b → Bool)),
        (∀ c ∈ l, 1 ≤ (Lws c).length + (Rws c).length) →
        (l.map (fun c => (Lws c).length + (Rws c).length - 1)).sum + l.length =
          (l.map (fun c => (Lws c).length)).sum + (l.map (fun c => (Rws c).length)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons c rest ih =>
        intro hl
        have h1 := hl c (by simp)
        have h2 := ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    apply hgen cosets
    intro c hc
    have hLne : Lws c ≠ [] := by
      simp only [Lws, ne_eq, List.map_eq_nil_iff]
      exact hL_list_ne c hc
    have hpos : 1 ≤ (Lws c).length :=
      Nat.pos_of_ne_zero (fun h => hLne (List.eq_nil_of_length_eq_zero h))
    omega
  have hcosets_pos : 1 ≤ cosets.length :=
    Nat.pos_of_ne_zero (fun h => hcosets_ne (List.eq_nil_of_length_eq_zero h))
  refine ⟨⟨resf.1, resf.2⟩, hMf, ?_, ?_⟩
  · change resf.1.length ≤ 2 * N - 1
    rw [hlen_f, hlen_gs, hlen_W]
    omega
  · intro u v
    change ((Circuit.mk resf.1 0).wires (oneEach u v)).getD resf.2 false = _
    have hlen_in : (oneEach u v).length = 2 * N := by simp [oneEach, N]; omega
    rw [heval_f (oneEach u v) hlen_in, heval_W u v]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨c, _, hL, hR⟩
      intro chk
      rw [syn_vxor]
      have h1 : syn k b hb (Tmap k (bitsOf u)) chk = c chk := congrFun hL chk
      have h2 : syn k b hb (bitsOf v) chk = c chk := congrFun hR chk
      rw [h1, h2]
      cases c chk <;> rfl
    · intro hS
      refine ⟨labR v, Finset.mem_toList.mpr (Finset.mem_image_of_mem labR (Finset.mem_univ v)), ?_, rfl⟩
      funext chk
      have h0 : syn k b hb (vxor (bitsOf v) (Tmap k (bitsOf u))) chk = false := hS chk
      rw [syn_vxor] at h0
      dsimp only [labL, labR]
      cases h1 : syn k b hb (bitsOf v) chk <;> cases h2 : syn k b hb (Tmap k (bitsOf u)) chk <;>
        simp [h1, h2] at h0 ⊢

def ValidC (n : Nat) (gs : List Gate) : Prop :=
  FanInTwo ⟨gs, 0⟩ ∧ ReadsBack n ⟨gs, 0⟩

lemma ValidC_nil (n : Nat) : ValidC n [] := by
  refine ⟨(fun _ h => nomatch h), fun j hj => by simp at hj⟩

lemma ValidC_push {n : Nat} {gs : List Gate} (hV : ValidC n gs) (g : Gate)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : g.inputs.length ≤ 2)
    (hread : ∀ v ∈ g.inputs, v < n + gs.length) :
    ValidC n (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro g' hg'
    simp only [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with h1 | rfl
    · exact hV.1 g' h1
    · exact ⟨hop, hlen⟩
  · intro j hj v hv
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hget : gateAt ⟨gs ++ [g], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget] at hv
      exact hV.2 j hlt v hv
    · have hj_eq : j = gs.length := by omega
      subst hj_eq
      have hget : gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
        simp only [gateAt, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
      rw [hget] at hv
      exact hread v hv

def rawInput (t : Nat) {k : Nat} (a : Fin k) : List Bool :=
  List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false, true]

lemma rawInput_length (t : Nat) {k : Nat} (a : Fin k) : (rawInput t a).length = t + 2 := by
  simp [rawInput]

lemma rawInput_bit (t : Nat) {k : Nat} (a : Fin k) (j : Nat) (hj : j < t) :
    (rawInput t a).getD j false = a.val.testBit j := by
  simp only [rawInput, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hj] : j < (List.ofFn (fun j : Fin t => a.val.testBit j.val)).length),
    List.getElem?_ofFn, hj, ↓reduceDIte, Option.getD_some]

lemma rawInput_false (t : Nat) {k : Nat} (a : Fin k) : (rawInput t a).getD t false = false := by
  simp only [rawInput, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp : (List.ofFn (fun j : Fin t => a.val.testBit j.val)).length ≤ t),
    List.length_ofFn, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

lemma rawInput_true (t : Nat) {k : Nat} (a : Fin k) : (rawInput t a).getD (t + 1) false = true := by
  simp only [rawInput, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp : (List.ofFn (fun j : Fin t => a.val.testBit j.val)).length ≤ t + 1),
    List.length_ofFn, Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some]

def evalWire (t : Nat) {k : Nat} (gs : List Gate) (w : Nat) (a : Fin k) : Bool :=
  ((Circuit.mk gs 0).wires (rawInput t a)).getD w false

lemma evalWire_input (t : Nat) {k : Nat} (gs : List Gate) (j : Nat) (hj : j < t) (a : Fin k) :
    evalWire t gs j a = a.val.testBit j := by
  unfold evalWire
  rw [wires_getD_lt gs (rawInput t a) j (by rw [rawInput_length]; omega)]
  exact rawInput_bit t a j hj

lemma evalWire_false (t : Nat) {k : Nat} (gs : List Gate) (a : Fin k) :
    evalWire t gs t a = false := by
  unfold evalWire
  rw [wires_getD_lt gs (rawInput t a) t (by rw [rawInput_length]; omega)]
  exact rawInput_false t a

lemma evalWire_true (t : Nat) {k : Nat} (gs : List Gate) (a : Fin k) :
    evalWire t gs (t + 1) a = true := by
  unfold evalWire
  rw [wires_getD_lt gs (rawInput t a) (t + 1) (by rw [rawInput_length]; omega)]
  exact rawInput_true t a

lemma evalWire_extends (t : Nat) {k : Nat} {gs₁ gs₂ : List Gate} (h : Extends gs₁ gs₂)
    (w : Nat) (hw : w < t + 2 + gs₁.length) (a : Fin k) :
    evalWire t gs₂ w a = evalWire t gs₁ w a :=
  h.eval (rawInput t a) w (by rw [rawInput_length]; exact hw)

def pushNot (t : Nat) (gs : List Gate) (w : Nat) : List Gate × Nat :=
  (gs ++ [⟨GateOp.not, [w]⟩], t + 2 + gs.length)

def pushAnd (t : Nat) (gs : List Gate) (w₁ w₂ : Nat) : List Gate × Nat :=
  (gs ++ [⟨GateOp.and, [w₁, w₂]⟩], t + 2 + gs.length)

def pushOr (t : Nat) (gs : List Gate) (w₁ w₂ : Nat) : List Gate × Nat :=
  (gs ++ [⟨GateOp.or, [w₁, w₂]⟩], t + 2 + gs.length)

def pushXor (t : Nat) (gs : List Gate) (w₁ w₂ : Nat) : List Gate × Nat :=
  let r1 := pushOr t gs w₁ w₂
  let r2 := pushAnd t r1.1 w₁ w₂
  let r3 := pushNot t r2.1 r2.2
  pushAnd t r3.1 r1.2 r3.2

lemma pushNot_spec (t : Nat) {k : Nat} {gs : List Gate} (hV : ValidC (t + 2) gs)
    {w : Nat} (hw : w < t + 2 + gs.length) :
    let res := pushNot t gs w
    ValidC (t + 2) res.1 ∧ Extends gs res.1 ∧ res.1.length = gs.length + 1 ∧
      res.2 < t + 2 + res.1.length ∧
      ∀ a : Fin k, evalWire t res.1 res.2 a = !(evalWire t gs w a) := by
  refine ⟨ValidC_push hV _ (Or.inr (Or.inr rfl)) (by simp) (by simp [hw]),
    ⟨[_], rfl⟩, by simp [pushNot], by simp [pushNot], ?_⟩
  intro a
  dsimp only [pushNot, evalWire]
  rw [← rawInput_length t a, pushGate_eval]
  simp [GateOp.eval]

lemma pushAnd_spec (t : Nat) {k : Nat} {gs : List Gate} (hV : ValidC (t + 2) gs)
    {w₁ w₂ : Nat} (hw₁ : w₁ < t + 2 + gs.length) (hw₂ : w₂ < t + 2 + gs.length) :
    let res := pushAnd t gs w₁ w₂
    ValidC (t + 2) res.1 ∧ Extends gs res.1 ∧ res.1.length = gs.length + 1 ∧
      res.2 < t + 2 + res.1.length ∧
      ∀ a : Fin k, evalWire t res.1 res.2 a = (evalWire t gs w₁ a && evalWire t gs w₂ a) := by
  refine ⟨ValidC_push hV _ (Or.inl rfl) (by simp) (by simp [hw₁, hw₂]),
    ⟨[_], rfl⟩, by simp [pushAnd], by simp [pushAnd], ?_⟩
  intro a
  dsimp only [pushAnd, evalWire]
  rw [← rawInput_length t a, pushGate_eval]
  simp [GateOp.eval]

lemma pushOr_spec (t : Nat) {k : Nat} {gs : List Gate} (hV : ValidC (t + 2) gs)
    {w₁ w₂ : Nat} (hw₁ : w₁ < t + 2 + gs.length) (hw₂ : w₂ < t + 2 + gs.length) :
    let res := pushOr t gs w₁ w₂
    ValidC (t + 2) res.1 ∧ Extends gs res.1 ∧ res.1.length = gs.length + 1 ∧
      res.2 < t + 2 + res.1.length ∧
      ∀ a : Fin k, evalWire t res.1 res.2 a = (evalWire t gs w₁ a || evalWire t gs w₂ a) := by
  refine ⟨ValidC_push hV _ (Or.inr (Or.inl rfl)) (by simp) (by simp [hw₁, hw₂]),
    ⟨[_], rfl⟩, by simp [pushOr], by simp [pushOr], ?_⟩
  intro a
  dsimp only [pushOr, evalWire]
  rw [← rawInput_length t a, pushGate_eval]
  simp [GateOp.eval]

lemma pushXor_spec (t : Nat) {k : Nat} {gs : List Gate} (hV : ValidC (t + 2) gs)
    {w₁ w₂ : Nat} (hw₁ : w₁ < t + 2 + gs.length) (hw₂ : w₂ < t + 2 + gs.length) :
    let res := pushXor t gs w₁ w₂
    ValidC (t + 2) res.1 ∧ Extends gs res.1 ∧ res.1.length = gs.length + 4 ∧
      res.2 < t + 2 + res.1.length ∧
      ∀ a : Fin k, evalWire t res.1 res.2 a = Bool.xor (evalWire t gs w₁ a) (evalWire t gs w₂ a) := by
  dsimp only [pushXor]
  rcases pushOr_spec t (k := k) hV hw₁ hw₂ with ⟨hV1, hE1, hl1, hw1, hev1⟩
  set r1 := pushOr t gs w₁ w₂
  have hw₁' : w₁ < t + 2 + r1.1.length := by omega
  have hw₂' : w₂ < t + 2 + r1.1.length := by omega
  rcases pushAnd_spec t (k := k) hV1 hw₁' hw₂' with ⟨hV2, hE2, hl2, hw2, hev2⟩
  set r2 := pushAnd t r1.1 w₁ w₂
  rcases pushNot_spec t (k := k) hV2 hw2 with ⟨hV3, hE3, hl3, hw3, hev3⟩
  set r3 := pushNot t r2.1 r2.2
  have hr1_lt : r1.2 < t + 2 + r3.1.length := by omega
  rcases pushAnd_spec t (k := k) hV3 hr1_lt hw3 with ⟨hV4, hE4, hl4, hw4, hev4⟩
  refine ⟨hV4, ((hE1.trans hE2).trans hE3).trans hE4, by omega, hw4, ?_⟩
  intro a
  rw [hev4 a, evalWire_extends t (hE2.trans hE3) r1.2 hw1 a, hev1 a, hev3 a, hev2 a,
    evalWire_extends t hE1 w₁ hw₁ a, evalWire_extends t hE1 w₂ hw₂ a]
  cases evalWire t gs w₁ a <;> cases evalWire t gs w₂ a <;> rfl

def pushOrList (t : Nat) (gs : List Gate) : List Nat → List Gate × Nat
  | [] => (gs, t)
  | [w] => (gs, w)
  | w :: w' :: ws =>
    let res := pushOrList t gs (w' :: ws)
    pushOr t res.1 w res.2

lemma pushOrList_spec (t : Nat) {k : Nat} {gs : List Gate} (hV : ValidC (t + 2) gs) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < t + 2 + gs.length) →
      let res := pushOrList t gs ws
      ValidC (t + 2) res.1 ∧ Extends gs res.1 ∧ res.1.length ≤ gs.length + ws.length ∧
      res.2 < t + 2 + res.1.length ∧
      ∀ a : Fin k, evalWire t res.1 res.2 a = ws.any (fun w => evalWire t gs w a) := by
  intro ws
  induction ws with
  | nil =>
    intro _
    refine ⟨hV, Extends.refl gs, by simp [pushOrList], by simp [pushOrList]; omega, ?_⟩
    intro a
    simp [pushOrList, evalWire_false]
  | cons w rest ih =>
    cases rest with
    | nil =>
      intro hlt
      refine ⟨hV, Extends.refl gs, by simp [pushOrList], hlt w (by simp), ?_⟩
      intro a
      simp [pushOrList]
    | cons w' ws' =>
      intro hlt
      dsimp only [pushOrList]
      rcases ih (fun v hv => hlt v (List.mem_cons_of_mem _ hv)) with
        ⟨hV1, hE1, hl1, hw1, hev1⟩
      set r1 := pushOrList t gs (w' :: ws')
      have hw_lt : w < t + 2 + r1.1.length :=
        lt_of_lt_of_le (hlt w (by simp)) (Nat.add_le_add_left hE1.le_length _)
      rcases pushOr_spec t (k := k) hV1 hw_lt hw1 with ⟨hV2, hE2, hl2, hw2, hev2⟩
      refine ⟨hV2, hE1.trans hE2, by simp only [List.length_cons] at hl1 ⊢; omega, hw2, ?_⟩
      intro a
      rw [hev2 a, evalWire_extends t hE1 w (hlt w (by simp)) a, hev1 a]
      rfl

def pushNegInputs (t : Nat) (gs : List Gate) : Nat → List Gate × List Nat
  | 0 => (gs, [])
  | m + 1 =>
    let r1 := pushNegInputs t gs m
    let r2 := pushNot t r1.1 m
    (r2.1, r1.2 ++ [r2.2])

lemma pushNegInputs_spec (t : Nat) {k : Nat} {gs : List Gate} (hV : ValidC (t + 2) gs) :
    ∀ m ≤ t,
      let res := pushNegInputs t gs m
      ValidC (t + 2) res.1 ∧ Extends gs res.1 ∧ res.1.length = gs.length + m ∧
      res.2.length = m ∧
      ∀ (j : Nat) (hj : j < res.2.length),
        res.2[j]'hj < t + 2 + res.1.length ∧
        ∀ a : Fin k, evalWire t res.1 (res.2[j]'hj) a = !(a.val.testBit j) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨hV, Extends.refl gs, by simp [pushNegInputs], rfl, fun j hj => by simp [pushNegInputs] at hj⟩
  | succ m ih =>
    intro hm
    dsimp only [pushNegInputs]
    rcases ih (by omega) with ⟨hV1, hE1, hl1, hlen1, hget1⟩
    set r1 := pushNegInputs t gs m
    have hm_lt : m < t + 2 + r1.1.length := by omega
    rcases pushNot_spec t (k := k) hV1 hm_lt with ⟨hV2, hE2, hl2, hw2, hev2⟩
    set r2 := pushNot t r1.1 m
    refine ⟨hV2, hE1.trans hE2, by omega, by simp [hlen1], ?_⟩
    intro j hj
    have hj_lt : j < m + 1 := by simp only [List.length_append, List.length_singleton, hlen1] at hj; omega
    by_cases hjm : j < m
    · have hget_eq : (r1.2 ++ [r2.2])[j]'hj = r1.2[j]'(by omega) :=
        List.getElem_append_left (by omega)
      rcases hget1 j (by omega) with ⟨hwj, hevj⟩
      refine ⟨by rw [hget_eq]; omega, fun a => ?_⟩
      rw [hget_eq, evalWire_extends t hE2 _ hwj a, hevj a]
    · have hjeq : j = m := by omega
      have hget_eq : (r1.2 ++ [r2.2])[j]'hj = r2.2 := by
        rw [List.getElem_append_right (by omega)]
        simp [hlen1, hjeq]
      refine ⟨by rw [hget_eq]; exact hw2, fun a => ?_⟩
      rw [hget_eq, hev2 a, evalWire_input t r1.1 m (by omega) a, hjeq]

def pushMintermStep (t : Nat) (posW negW : Nat) (prev : List Nat) (gs : List Gate) :
    List Nat → List Gate × List Nat
  | [] => (gs, [])
  | w :: ws =>
    let r0 := pushAnd t gs w negW
    let r1 := pushAnd t r0.1 w posW
    let rest := pushMintermStep t posW negW prev r1.1 ws
    (rest.1, r0.2 :: r1.2 :: rest.2)

def pushAndMap (t : Nat) (bitW : Nat) (gs : List Gate) : List Nat → List Gate × List Nat
  | [] => (gs, [])
  | w :: ws =>
    let r1 := pushAnd t gs w bitW
    let rest := pushAndMap t bitW r1.1 ws
    (rest.1, r1.2 :: rest.2)

lemma pushAndMap_spec (t : Nat) {k : Nat} (bitW : Nat) (gs : List Gate)
    (hV : ValidC (t + 2) gs) (hbit : bitW < t + 2 + gs.length) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < t + 2 + gs.length) →
      let res := pushAndMap t bitW gs ws
      ValidC (t + 2) res.1 ∧ Extends gs res.1 ∧ res.1.length = gs.length + ws.length ∧
      res.2.length = ws.length ∧
      ∀ (i : Nat) (hi : i < ws.length) (hi2 : i < res.2.length),
        res.2[i]'hi2 < t + 2 + res.1.length ∧
        ∀ a : Fin k, evalWire t res.1 (res.2[i]'hi2) a =
          (evalWire t gs (ws[i]'hi) a && evalWire t gs bitW a) := by
  intro ws
  induction ws generalizing gs with
  | nil =>
    intro _
    refine ⟨hV, Extends.refl gs, by simp [pushAndMap], rfl, fun i hi => by simp at hi⟩
  | cons w ws ih =>
    intro hlt
    dsimp only [pushAndMap]
    rcases pushAnd_spec t (k := k) hV (hlt w (by simp)) hbit with ⟨hV1, hE1, hl1, hw1, hev1⟩
    set r1 := pushAnd t gs w bitW
    have hbit1 : bitW < t + 2 + r1.1.length := by omega
    have hlt1 : ∀ v ∈ ws, v < t + 2 + r1.1.length :=
      fun v hv => lt_of_lt_of_le (hlt v (List.mem_cons_of_mem _ hv)) (Nat.add_le_add_left hE1.le_length _)
    rcases ih r1.1 hV1 hbit1 hlt1 with ⟨hV2, hE2, hl2, hlen2, hget2⟩
    refine ⟨hV2, hE1.trans hE2, by simp only [List.length_cons]; omega,
      by simp [hlen2], ?_⟩
    intro i hi hi2
    cases i with
    | zero =>
      refine ⟨by simp only [List.getElem_cons_zero]; omega, fun a => ?_⟩
      simp only [List.getElem_cons_zero]
      rw [evalWire_extends t hE2 r1.2 hw1 a, hev1 a]
    | succ i' =>
      have hi' : i' < ws.length := by simp at hi; omega
      rcases hget2 i' hi' (by omega) with ⟨hw', hev'⟩
      refine ⟨by simp only [List.getElem_cons_succ]; exact hw', fun a => ?_⟩
      simp only [List.getElem_cons_succ]
      rw [hev' a, evalWire_extends t hE1 (ws[i']'hi') (hlt _ (List.mem_cons_of_mem w (List.getElem_mem hi'))) a,
        evalWire_extends t hE1 bitW hbit a]

def pushMinterms (t : Nat) (gs : List Gate) : List (Nat × Nat) → List Gate × List Nat
  | [] => (gs, [t + 1])
  | (posW, negW) :: rest =>
    let rSub := pushMinterms t gs rest
    let r0 := pushAndMap t negW rSub.1 rSub.2
    let r1 := pushAndMap t posW r0.1 rSub.2
    (r1.1, r0.2 ++ r1.2)

lemma pushMinterms_spec (t : Nat) {k : Nat} (gs : List Gate) (hV : ValidC (t + 2) gs) :
    ∀ (bits : List (Nat × Nat)),
      (∀ p ∈ bits, p.1 < t + 2 + gs.length ∧ p.2 < t + 2 + gs.length) →
      let res := pushMinterms t gs bits
      ValidC (t + 2) res.1 ∧ Extends gs res.1 ∧
      res.1.length ≤ gs.length + 2 * 2 ^ bits.length ∧
      res.2.length = 2 ^ bits.length ∧
      ∀ (mask : Nat) (hmask : mask < res.2.length),
        res.2[mask]'hmask < t + 2 + res.1.length ∧
        ∀ a : Fin k, evalWire t res.1 (res.2[mask]'hmask) a =
          decide (∀ (j : Nat) (hj : j < bits.length),
            let p := bits[bits.length - 1 - j]'(by omega)
            (if mask.testBit j then evalWire t gs p.1 a else evalWire t gs p.2 a) = true) := by
  intro bits
  induction bits with
  | nil =>
    intro _
    refine ⟨hV, Extends.refl gs, by simp [pushMinterms], by simp [pushMinterms], ?_⟩
    intro mask hmask
    have hm0 : mask = 0 := by simp [pushMinterms] at hmask; omega
    subst hm0
    refine ⟨by simp [pushMinterms]; omega, fun a => ?_⟩
    simp [pushMinterms, evalWire_true]
  | cons p rest ih =>
    rcases p with ⟨posW, negW⟩
    intro hlt
    dsimp only [pushMinterms]
    have hp_lt := hlt (posW, negW) (by simp)
    rcases ih (fun q hq => hlt q (List.mem_cons_of_mem _ hq)) with
      ⟨hV1, hE1, hl1, hlen1, hget1⟩
    set rSub := pushMinterms t gs rest
    have hneg1 : negW < t + 2 + rSub.1.length :=
      lt_of_lt_of_le hp_lt.2 (Nat.add_le_add_left hE1.le_length _)
    have hsub_lt : ∀ w ∈ rSub.2, w < t + 2 + rSub.1.length := by
      intro w hw
      rcases List.mem_iff_getElem.mp hw with ⟨m, hm, rfl⟩
      exact (hget1 m hm).1
    rcases pushAndMap_spec t (k := k) negW rSub.1 hV1 hneg1 rSub.2 hsub_lt with
      ⟨hV2, hE2, hl2, hlen2, hget2⟩
    set r0 := pushAndMap t negW rSub.1 rSub.2
    have hpos2 : posW < t + 2 + r0.1.length :=
      lt_of_lt_of_le hp_lt.1 (Nat.add_le_add_left (hE1.trans hE2).le_length _)
    have hsub_lt2 : ∀ w ∈ rSub.2, w < t + 2 + r0.1.length :=
      fun w hw => lt_of_lt_of_le (hsub_lt w hw) (Nat.add_le_add_left hE2.le_length _)
    rcases pushAndMap_spec t (k := k) posW r0.1 hV2 hpos2 rSub.2 hsub_lt2 with
      ⟨hV3, hE3, hl3, hlen3, hget3⟩
    set r1 := pushAndMap t posW r0.1 rSub.2
    have hlen_tot : (r0.2 ++ r1.2).length = 2 ^ ((posW, negW) :: rest).length := by
      simp only [List.length_append, hlen2, hlen3, hlen1, List.length_cons, pow_succ']
      omega
    have hl_tot : r1.1.length ≤ gs.length + 2 * 2 ^ ((posW, negW) :: rest).length := by
      simp only [hl3, hl2, hlen1, List.length_cons, pow_succ']
      omega
    refine ⟨hV3, (hE1.trans hE2).trans hE3, hl_tot, hlen_tot, ?_⟩
    intro mask hmask
    have hmask_lt : mask < 2 ^ rest.length + 2 ^ rest.length := by
      rw [hlen_tot] at hmask
      simp only [List.length_cons, pow_succ'] at hmask
      omega
    by_cases hlow : mask < 2 ^ rest.length
    · have hget_eq : (r0.2 ++ r1.2)[mask]'hmask = r0.2[mask]'(by omega) :=
        List.getElem_append_left (by omega)
      rcases hget2 mask (by omega) (by omega) with ⟨hwm, hevm⟩
      refine ⟨by rw [hget_eq]; exact lt_of_lt_of_le hwm (Nat.add_le_add_left hE3.le_length _), fun a => ?_⟩
      rw [hget_eq, evalWire_extends t hE3 _ hwm a, hevm a,
        evalWire_extends t hE1 negW hp_lt.2 a, (hget1 mask (by omega)).2 a]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have htop_bit : mask.testBit rest.length = false := Nat.testBit_lt_two_pow hlow
      constructor
      · rintro ⟨hall, hneg⟩ j hj
        simp only [List.length_cons] at hj ⊢
        by_cases hjr : j < rest.length
        · have hidx : rest.length + 1 - 1 - j = (rest.length - 1 - j) + 1 := by omega
          have hget_b : ((posW, negW) :: rest)[rest.length + 1 - 1 - j]'(by simp only [List.length_cons]; omega) =
              rest[rest.length - 1 - j]'(by omega) := by
            simp only [hidx, List.getElem_cons_succ]
          rw [hget_b]
          exact hall j hjr
        · have hjeq : j = rest.length := by omega
          subst hjeq
          have hidx : rest.length + 1 - 1 - rest.length = 0 := by omega
          have hget_b : ((posW, negW) :: rest)[rest.length + 1 - 1 - rest.length]'(by simp only [List.length_cons]; omega) =
              (posW, negW) := by simp only [hidx, List.getElem_cons_zero]
          rw [hget_b, htop_bit]
          simpa using hneg
      · intro hall
        refine ⟨fun j hj => ?_, ?_⟩
        · have h := hall j (by simp only [List.length_cons]; omega)
          have hidx : ((posW, negW) :: rest).length - 1 - j = (rest.length - 1 - j) + 1 := by
            simp only [List.length_cons]; omega
          have hget_b : ((posW, negW) :: rest)[((posW, negW) :: rest).length - 1 - j]'(by simp only [List.length_cons]; omega) =
              rest[rest.length - 1 - j]'(by omega) := by simp only [hidx, List.getElem_cons_succ]
          rw [hget_b] at h
          exact h
        · have h := hall rest.length (by simp)
          have hidx : ((posW, negW) :: rest).length - 1 - rest.length = 0 := by simp
          have hget_b : ((posW, negW) :: rest)[((posW, negW) :: rest).length - 1 - rest.length]'(by simp) =
              (posW, negW) := by simp only [hidx, List.getElem_cons_zero]
          rw [hget_b, htop_bit] at h
          simpa using h
    · set m' := mask - 2 ^ rest.length
      have hm'_lt : m' < 2 ^ rest.length := by omega
      have hget_eq : (r0.2 ++ r1.2)[mask]'hmask = r1.2[m']'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rcases hget3 m' (by omega) (by omega) with ⟨hwm, hevm⟩
      refine ⟨by rw [hget_eq]; exact hwm, fun a => ?_⟩
      rw [hget_eq, hevm a, evalWire_extends t hE2 _ (hget1 m' (by omega)).1 a,
        evalWire_extends t (hE1.trans hE2) posW hp_lt.1 a, (hget1 m' (by omega)).2 a]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hmask_eq : mask = 2 ^ rest.length + m' := by omega
      have htop_bit : mask.testBit rest.length = true := by
        rw [hmask_eq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm'_lt]
        rfl
      have hlow_bit : ∀ j < rest.length, mask.testBit j = m'.testBit j := by
        intro j hj
        rw [hmask_eq, Nat.testBit_two_pow_add_gt hj]
      constructor
      · rintro ⟨hall, hpos⟩ j hj
        simp only [List.length_cons] at hj ⊢
        by_cases hjr : j < rest.length
        · have hidx : rest.length + 1 - 1 - j = (rest.length - 1 - j) + 1 := by omega
          have hget_b : ((posW, negW) :: rest)[rest.length + 1 - 1 - j]'(by simp only [List.length_cons]; omega) =
              rest[rest.length - 1 - j]'(by omega) := by simp only [hidx, List.getElem_cons_succ]
          rw [hget_b, hlow_bit j hjr]
          exact hall j hjr
        · have hjeq : j = rest.length := by omega
          subst hjeq
          have hidx : rest.length + 1 - 1 - rest.length = 0 := by omega
          have hget_b : ((posW, negW) :: rest)[rest.length + 1 - 1 - rest.length]'(by simp only [List.length_cons]; omega) =
              (posW, negW) := by simp only [hidx, List.getElem_cons_zero]
          rw [hget_b, htop_bit]
          simpa using hpos
      · intro hall
        refine ⟨fun j hj => ?_, ?_⟩
        · have h := hall j (by simp only [List.length_cons]; omega)
          have hidx : ((posW, negW) :: rest).length - 1 - j = (rest.length - 1 - j) + 1 := by
            simp only [List.length_cons]; omega
          have hget_b : ((posW, negW) :: rest)[((posW, negW) :: rest).length - 1 - j]'(by simp only [List.length_cons]; omega) =
              rest[rest.length - 1 - j]'(by omega) := by simp only [hidx, List.getElem_cons_succ]
          rw [hget_b, hlow_bit j hj] at h
          exact h
        · have h := hall rest.length (by simp)
          have hidx : ((posW, negW) :: rest).length - 1 - rest.length = 0 := by simp
          have hget_b : ((posW, negW) :: rest)[((posW, negW) :: rest).length - 1 - rest.length]'(by simp) =
              (posW, negW) := by simp only [hidx, List.getElem_cons_zero]
          rw [hget_b, htop_bit] at h
          simpa using h

def pushOrMap (t : Nat) (w0 : Nat) (gs : List Gate) : List Nat → List Gate × List Nat
  | [] => (gs, [])
  | w :: ws =>
    let r1 := pushOr t gs w w0
    let rest := pushOrMap t w0 r1.1 ws
    (rest.1, r1.2 :: rest.2)

lemma pushOrMap_spec (t : Nat) {k : Nat} (w0 : Nat) (gs : List Gate)
    (hV : ValidC (t + 2) gs) (hw0 : w0 < t + 2 + gs.length) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < t + 2 + gs.length) →
      let res := pushOrMap t w0 gs ws
      ValidC (t + 2) res.1 ∧ Extends gs res.1 ∧ res.1.length = gs.length + ws.length ∧
      res.2.length = ws.length ∧
      ∀ (i : Nat) (hi : i < ws.length) (hi2 : i < res.2.length),
        res.2[i]'hi2 < t + 2 + res.1.length ∧
        ∀ a : Fin k, evalWire t res.1 (res.2[i]'hi2) a =
          (evalWire t gs (ws[i]'hi) a || evalWire t gs w0 a) := by
  intro ws
  induction ws generalizing gs with
  | nil =>
    intro _
    refine ⟨hV, Extends.refl gs, by simp [pushOrMap], rfl, fun i hi => by simp at hi⟩
  | cons w ws ih =>
    intro hlt
    dsimp only [pushOrMap]
    rcases pushOr_spec t (k := k) hV (hlt w (by simp)) hw0 with ⟨hV1, hE1, hl1, hw1, hev1⟩
    set r1 := pushOr t gs w w0
    have hw0' : w0 < t + 2 + r1.1.length := by omega
    have hlt1 : ∀ v ∈ ws, v < t + 2 + r1.1.length :=
      fun v hv => lt_of_lt_of_le (hlt v (List.mem_cons_of_mem _ hv)) (Nat.add_le_add_left hE1.le_length _)
    rcases ih r1.1 hV1 hw0' hlt1 with ⟨hV2, hE2, hl2, hlen2, hget2⟩
    refine ⟨hV2, hE1.trans hE2, by simp only [List.length_cons]; omega,
      by simp [hlen2], ?_⟩
    intro i hi hi2
    cases i with
    | zero =>
      refine ⟨by simp only [List.getElem_cons_zero]; omega, fun a => ?_⟩
      simp only [List.getElem_cons_zero]
      rw [evalWire_extends t hE2 r1.2 hw1 a, hev1 a]
    | succ i' =>
      have hi' : i' < ws.length := by simp at hi; omega
      rcases hget2 i' hi' (by omega) with ⟨hw', hev'⟩
      refine ⟨by simp only [List.getElem_cons_succ]; exact hw', fun a => ?_⟩
      simp only [List.getElem_cons_succ]
      rw [hev' a, evalWire_extends t hE1 (ws[i']'hi') (hlt _ (List.mem_cons_of_mem w (List.getElem_mem hi'))) a,
        evalWire_extends t hE1 w0 hw0 a]

def pushSubsetOrs (t : Nat) (gs : List Gate) : List Nat → List Gate × List Nat
  | [] => (gs, [t])
  | w :: rest =>
    let rSub := pushSubsetOrs t gs rest
    let r1 := pushOrMap t w rSub.1 rSub.2
    (r1.1, rSub.2 ++ r1.2)

lemma pushSubsetOrs_spec (t : Nat) {k : Nat} (gs : List Gate) (hV : ValidC (t + 2) gs) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < t + 2 + gs.length) →
      let res := pushSubsetOrs t gs ws
      ValidC (t + 2) res.1 ∧ Extends gs res.1 ∧
      res.1.length ≤ gs.length + 2 ^ ws.length ∧
      res.2.length = 2 ^ ws.length ∧
      ∀ (mask : Nat) (hmask : mask < res.2.length),
        res.2[mask]'hmask < t + 2 + res.1.length ∧
        ∀ a : Fin k, evalWire t res.1 (res.2[mask]'hmask) a =
          decide (∃ (j : Nat) (hj : j < ws.length),
            mask.testBit j = true ∧
            evalWire t gs (ws[ws.length - 1 - j]'(by omega)) a = true) := by
  intro ws
  induction ws with
  | nil =>
    intro _
    refine ⟨hV, Extends.refl gs, by simp [pushSubsetOrs], by simp [pushSubsetOrs], ?_⟩
    intro mask hmask
    have hm0 : mask = 0 := by simp [pushSubsetOrs] at hmask; omega
    subst hm0
    refine ⟨by simp [pushSubsetOrs]; omega, fun a => ?_⟩
    simp [pushSubsetOrs, evalWire_false]
  | cons w rest ih =>
    intro hlt
    dsimp only [pushSubsetOrs]
    have hw_lt := hlt w (by simp)
    rcases ih (fun v hv => hlt v (List.mem_cons_of_mem _ hv)) with ⟨hV1, hE1, hl1, hlen1, hget1⟩
    set rSub := pushSubsetOrs t gs rest
    have hw1 : w < t + 2 + rSub.1.length :=
      lt_of_lt_of_le hw_lt (Nat.add_le_add_left hE1.le_length _)
    have hsub_lt : ∀ v ∈ rSub.2, v < t + 2 + rSub.1.length := by
      intro v hv
      rcases List.mem_iff_getElem.mp hv with ⟨m, hm, rfl⟩
      exact (hget1 m hm).1
    rcases pushOrMap_spec t (k := k) w rSub.1 hV1 hw1 rSub.2 hsub_lt with
      ⟨hV2, hE2, hl2, hlen2, hget2⟩
    set r1 := pushOrMap t w rSub.1 rSub.2
    have hlen_tot : (rSub.2 ++ r1.2).length = 2 ^ (w :: rest).length := by
      simp only [List.length_append, hlen1, hlen2, List.length_cons, pow_succ']
      omega
    have hl_tot : r1.1.length ≤ gs.length + 2 ^ (w :: rest).length := by
      simp only [hl2, hlen1, List.length_cons, pow_succ']
      omega
    refine ⟨hV2, hE1.trans hE2, hl_tot, hlen_tot, ?_⟩
    intro mask hmask
    have hmask_lt : mask < 2 ^ rest.length + 2 ^ rest.length := by
      rw [hlen_tot] at hmask
      simp only [List.length_cons, pow_succ'] at hmask
      omega
    by_cases hlow : mask < 2 ^ rest.length
    · have hget_eq : (rSub.2 ++ r1.2)[mask]'hmask = rSub.2[mask]'(by omega) :=
        List.getElem_append_left (by omega)
      rcases hget1 mask (by omega) with ⟨hwm, hevm⟩
      refine ⟨by rw [hget_eq]; exact lt_of_lt_of_le hwm (Nat.add_le_add_left hE2.le_length _), fun a => ?_⟩
      rw [hget_eq, evalWire_extends t hE2 _ hwm a, hevm a]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      have htop_bit : mask.testBit rest.length = false := Nat.testBit_lt_two_pow hlow
      constructor
      · rintro ⟨j, hj, hbit, hev⟩
        refine ⟨j, by simp only [List.length_cons]; omega, hbit, ?_⟩
        have hidx : (w :: rest).length - 1 - j = (rest.length - 1 - j) + 1 := by
          simp only [List.length_cons]; omega
        have hget_w : (w :: rest)[(w :: rest).length - 1 - j]'(by simp only [List.length_cons]; omega) =
            rest[rest.length - 1 - j]'(by omega) := by simp only [hidx, List.getElem_cons_succ]
        rw [hget_w]
        exact hev
      · rintro ⟨j, hj, hbit, hev⟩
        simp only [List.length_cons] at hj
        have hjr : j < rest.length := by
          by_contra hge
          have hjeq : j = rest.length := by omega
          subst hjeq
          rw [htop_bit] at hbit
          exact Bool.false_ne_true hbit
        refine ⟨j, hjr, hbit, ?_⟩
        have hidx : (w :: rest).length - 1 - j = (rest.length - 1 - j) + 1 := by
          simp only [List.length_cons]; omega
        have hget_w : (w :: rest)[(w :: rest).length - 1 - j]'(by simp only [List.length_cons]; omega) =
            rest[rest.length - 1 - j]'(by omega) := by simp only [hidx, List.getElem_cons_succ]
        rw [hget_w] at hev
        exact hev
    · set m' := mask - 2 ^ rest.length
      have hm'_lt : m' < 2 ^ rest.length := by omega
      have hget_eq : (rSub.2 ++ r1.2)[mask]'hmask = r1.2[m']'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      rcases hget2 m' (by omega) (by omega) with ⟨hwm, hevm⟩
      refine ⟨by rw [hget_eq]; exact hwm, fun a => ?_⟩
      rw [hget_eq, hevm a, evalWire_extends t hE1 w hw_lt a, (hget1 m' (by omega)).2 a]
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      have hmask_eq : mask = 2 ^ rest.length + m' := by omega
      have htop_bit : mask.testBit rest.length = true := by
        rw [hmask_eq, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm'_lt]
        rfl
      have hlow_bit : ∀ j < rest.length, mask.testBit j = m'.testBit j := by
        intro j hj
        rw [hmask_eq, Nat.testBit_two_pow_add_gt hj]
      constructor
      · rintro (⟨j, hj, hbit, hev⟩ | hwtrue)
        · refine ⟨j, by simp only [List.length_cons]; omega, by rw [hlow_bit j hj]; exact hbit, ?_⟩
          have hidx : (w :: rest).length - 1 - j = (rest.length - 1 - j) + 1 := by
            simp only [List.length_cons]; omega
          have hget_w : (w :: rest)[(w :: rest).length - 1 - j]'(by simp only [List.length_cons]; omega) =
              rest[rest.length - 1 - j]'(by omega) := by simp only [hidx, List.getElem_cons_succ]
          rw [hget_w]
          exact hev
        · refine ⟨rest.length, by simp, htop_bit, ?_⟩
          have hidx : (w :: rest).length - 1 - rest.length = 0 := by simp
          have hget_w : (w :: rest)[(w :: rest).length - 1 - rest.length]'(by simp) = w := by
            simp only [hidx, List.getElem_cons_zero]
          rw [hget_w]
          exact hwtrue
      · rintro ⟨j, hj, hbit, hev⟩
        simp only [List.length_cons] at hj
        by_cases hjr : j < rest.length
        · left
          refine ⟨j, hjr, by rw [← hlow_bit j hjr]; exact hbit, ?_⟩
          have hidx : (w :: rest).length - 1 - j = (rest.length - 1 - j) + 1 := by
            simp only [List.length_cons]; omega
          have hget_w : (w :: rest)[(w :: rest).length - 1 - j]'(by simp only [List.length_cons]; omega) =
              rest[rest.length - 1 - j]'(by omega) := by simp only [hidx, List.getElem_cons_succ]
          rw [hget_w] at hev
          exact hev
        · right
          have hjeq : j = rest.length := by omega
          subst hjeq
          have hidx : (w :: rest).length - 1 - rest.length = 0 := by simp
          have hget_w : (w :: rest)[(w :: rest).length - 1 - rest.length]'(by simp) = w := by
            simp only [hidx, List.getElem_cons_zero]
          rw [hget_w] at hev
          exact hev

lemma pushPatchPoint (t : Nat) {k : Nat} (hk : k ≤ 2 ^ t) (gs : List Gate)
    (hV : ValidC (t + 2) gs)
    (negW : List Nat) (hneg_len : negW.length = t)
    (hneg_lt : ∀ (j : Nat) (hj : j < t), negW[j]'(by omega) < t + 2 + gs.length)
    (hneg_ev : ∀ (j : Nat) (hj : j < t) (a : Fin k),
      evalWire t gs (negW[j]'(by omega)) a = !(a.val.testBit j))
    (wOld : Nat) (hwOld : wOld < t + 2 + gs.length)
    (a₀ : Fin k) (val : Bool) :
    ∃ (gs' : List Gate) (wNew : Nat),
      ValidC (t + 2) gs' ∧ Extends gs gs' ∧ gs'.length ≤ gs.length + t + 2 ∧
      wNew < t + 2 + gs'.length ∧
      ∀ a : Fin k, evalWire t gs' wNew a =
        if a = a₀ then val else evalWire t gs wOld a := by
  have buildEq : ∀ (m : Nat), m ≤ t →
      ∃ (gs1 : List Gate) (wEq : Nat),
        ValidC (t + 2) gs1 ∧ Extends gs gs1 ∧ gs1.length ≤ gs.length + m ∧
        wEq < t + 2 + gs1.length ∧
        ∀ a : Fin k, evalWire t gs1 wEq a =
          decide (∀ j < m, a.val.testBit j = a₀.val.testBit j) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨gs, t + 1, hV, Extends.refl gs, by omega, by omega, ?_⟩
      intro a
      simp [evalWire_true]
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨gs1, wEq1, hV1, hE1, hl1, hw1, hev1⟩
      let wBit : Nat := if a₀.val.testBit m then m else negW[m]'(by omega)
      have hwBit_lt : wBit < t + 2 + gs1.length := by
        dsimp only [wBit]
        split_ifs
        · omega
        · exact lt_of_lt_of_le (hneg_lt m (by omega)) (Nat.add_le_add_left hE1.le_length _)
      have hwBit_ev : ∀ a : Fin k, evalWire t gs1 wBit a = decide (a.val.testBit m = a₀.val.testBit m) := by
        intro a
        dsimp only [wBit]
        cases h0 : a₀.val.testBit m
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalWire_extends t hE1 _ (hneg_lt m (by omega)) a, hneg_ev m (by omega) a]
          cases a.val.testBit m <;> rfl
        · simp only [↓reduceIte, evalWire_input t gs1 m (by omega) a]
          cases a.val.testBit m <;> rfl
      rcases pushAnd_spec t (k := k) hV1 hw1 hwBit_lt with ⟨hV2, hE2, hl2, hw2, hev2⟩
      refine ⟨(pushAnd t gs1 wEq1 wBit).1, (pushAnd t gs1 wEq1 wBit).2, hV2, hE1.trans hE2,
        by omega, hw2, ?_⟩
      intro a
      rw [hev2 a, hev1 a, hwBit_ev a]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjm : j < m
        · exact h1 j hjm
        · have : j = m := by omega
          subst this
          exact h2
      · intro hall
        exact ⟨fun j hj => hall j (by omega), hall m (by omega)⟩
  rcases buildEq t (le_refl t) with ⟨gs1, wEq, hV1, hE1, hl1, hwEq, hevEq⟩
  have heq_iff : ∀ a : Fin k, evalWire t gs1 wEq a = decide (a = a₀) := by
    intro a
    rw [hevEq a, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < t
      · exact h j hj
      · have hpow : 2 ^ t ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (lt_of_lt_of_le a.isLt hk) hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (lt_of_lt_of_le a₀.isLt hk) hpow)]
    · rintro rfl j _; rfl
  have hwOld1 : wOld < t + 2 + gs1.length :=
    lt_of_lt_of_le hwOld (Nat.add_le_add_left hE1.le_length _)
  cases val
  · rcases pushNot_spec t (k := k) hV1 hwEq with ⟨hV2, hE2, hl2, hwNot, hevNot⟩
    set r2 := pushNot t gs1 wEq
    have hwOld2 : wOld < t + 2 + r2.1.length := by omega
    rcases pushAnd_spec t (k := k) hV2 hwOld2 hwNot with ⟨hV3, hE3, hl3, hw3, hev3⟩
    refine ⟨(pushAnd t r2.1 wOld r2.2).1, (pushAnd t r2.1 wOld r2.2).2,
      hV3, (hE1.trans hE2).trans hE3, by omega, hw3, ?_⟩
    intro a
    rw [hev3 a, evalWire_extends t (hE1.trans hE2) wOld hwOld a, hevNot a, heq_iff a]
    by_cases ha : a = a₀ <;> simp [ha]
  · rcases pushOr_spec t (k := k) hV1 hwOld1 hwEq with ⟨hV2, hE2, hl2, hw2, hev2⟩
    refine ⟨(pushOr t gs1 wOld wEq).1, (pushOr t gs1 wOld wEq).2,
      hV2, hE1.trans hE2, by omega, hw2, ?_⟩
    intro a
    rw [hev2 a, evalWire_extends t hE1 wOld hwOld a, heq_iff a]
    by_cases ha : a = a₀ <;> simp [ha]

lemma sq_lt_two_pow : ∀ n : Nat, 5 ≤ n → n ^ 2 < 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by norm_num
  | n + 6, _ => by
    have ih := sq_lt_two_pow (n + 5) (by omega)
    have h1 : (n + 6) ^ 2 ≤ 2 * (n + 5) ^ 2 := by nlinarith
    calc (n + 6) ^ 2 ≤ 2 * (n + 5) ^ 2 := h1
      _ < 2 * 2 ^ (n + 5) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 2 ^ (n + 6) := by rw [← pow_succ']

lemma lupanov_buildBands (t k r g p Bhi : Nat) (hk_le : k ≤ 2 ^ t) (h2r_mul : 2 ^ r * 2 ^ g = 2 ^ t)
    (gs3 : List Gate) (hV3 : ValidC (t + 2) gs3) (hiW : List Nat) (hhi_len' : hiW.length = 2 ^ g)
    (hhi_lt : ∀ (hi : Nat) (hhi : hi < 2 ^ g), hiW[hi]'(by omega) < t + 2 + gs3.length)
    (hhi_ev : ∀ (hi : Nat) (hhi : hi < 2 ^ g) (a : Fin k),
      evalWire t gs3 (hiW[hi]'(by omega)) a = decide (a.val / 2 ^ r = hi)) :
    ∀ (nb : Nat), nb ≤ Bhi →
      ∃ (gsB : List Gate) (bandW : Fin nb → Fin (2 ^ p) → Nat),
        ValidC (t + 2) gsB ∧ Extends gs3 gsB ∧ gsB.length ≤ gs3.length + nb * 2 ^ p ∧
        (∀ β mask, bandW β mask < t + 2 + gsB.length) ∧
        ∀ (β : Fin nb) (mask : Fin (2 ^ p)) (a : Fin k),
          evalWire t gsB (bandW β mask) a =
            decide (∃ j < p, mask.val.testBit j = true ∧ a.val / 2 ^ r = β.val * p + j) := by
  have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  intro nb
  induction nb with
  | zero =>
    intro _
    refine ⟨gs3, fun β => Fin.elim0 β, hV3, Extends.refl gs3, by simp, fun β => Fin.elim0 β,
      fun β => Fin.elim0 β⟩
  | succ nb ih =>
    intro hnb
    rcases ih (by omega) with ⟨gsB, bandW0, hVB, hEB, hlB, hwB, hevB⟩
    let rowW : List Nat :=
      (List.range p).reverse.map (fun j =>
        if hlt : nb * p + j < 2 ^ g then hiW[nb * p + j]'(by omega) else t)
    have hrow_len : rowW.length = p := by simp [rowW]
    have hrow_get : ∀ (j : Nat) (hj : j < p),
        rowW[p - 1 - j]'(by rw [hrow_len]; omega) =
          if hlt : nb * p + j < 2 ^ g then hiW[nb * p + j]'(by omega) else t := by
      intro j hj
      have h1 : (List.range p).reverse[p - 1 - j]'(by simp; omega) = j := by
        rw [List.getElem_reverse]
        simp only [List.length_range, List.getElem_range]
        omega
      simp only [rowW, List.getElem_map, h1]
    have hrow_lt : ∀ w ∈ rowW, w < t + 2 + gsB.length := by
      intro w hw
      simp only [rowW, List.mem_map] at hw
      rcases hw with ⟨j, _, rfl⟩
      split_ifs with hlt
      · exact lt_of_lt_of_le (hhi_lt (nb * p + j) hlt) (Nat.add_le_add_left hEB.le_length _)
      · omega
    rcases pushSubsetOrs_spec t (k := k) gsB hVB rowW hrow_lt with
      ⟨hVB', hEB', hlB', hsub_len, hsub_get⟩
    set gsB' := (pushSubsetOrs t gsB rowW).1
    set subW := (pushSubsetOrs t gsB rowW).2
    let bandW : Fin (nb + 1) → Fin (2 ^ p) → Nat := fun β mask =>
      if hlt : β.val < nb then bandW0 ⟨β.val, hlt⟩ mask
      else subW[mask.val]'(by rw [hsub_len, hrow_len]; exact mask.isLt)
    refine ⟨gsB', bandW, hVB', hEB.trans hEB', ?_, ?_, ?_⟩
    · rw [hrow_len] at hlB'
      calc gsB'.length ≤ gsB.length + 2 ^ p := hlB'
        _ ≤ gs3.length + nb * 2 ^ p + 2 ^ p := Nat.add_le_add_right hlB _
        _ = gs3.length + (nb + 1) * 2 ^ p := by ring
    · intro β mask
      dsimp only [bandW]
      split_ifs with hlt
      · exact lt_of_lt_of_le (hwB ⟨β.val, hlt⟩ mask) (Nat.add_le_add_left hEB'.le_length _)
      · exact (hsub_get mask.val (by rw [hsub_len, hrow_len]; exact mask.isLt)).1
    · intro β mask a
      dsimp only [bandW]
      split_ifs with hlt
      · rw [evalWire_extends t hEB' _ (hwB ⟨β.val, hlt⟩ mask) a, hevB ⟨β.val, hlt⟩ mask a]
      · have hβ : β.val = nb := by omega
        rw [hβ, (hsub_get mask.val (by rw [hsub_len, hrow_len]; exact mask.isLt)).2 a]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, hrow_len]
        have hdiv_lt : a.val / 2 ^ r < 2 ^ g := by
          apply (Nat.div_lt_iff_lt_mul h2r_pos).mpr
          rw [mul_comm (2 ^ g) (2 ^ r), h2r_mul]
          exact lt_of_lt_of_le a.isLt hk_le
        constructor
        · rintro ⟨j, hj, hbit, hev⟩
          rw [hrow_get j hj] at hev
          split_ifs at hev with hltg
          · rw [evalWire_extends t hEB _ (hhi_lt _ hltg) a, hhi_ev _ hltg a,
              decide_eq_true_eq] at hev
            exact ⟨j, hj, hbit, hev⟩
          · rw [evalWire_false] at hev
            exact absurd hev (by decide)
        · rintro ⟨j, hj, hbit, hdiv⟩
          refine ⟨j, hj, hbit, ?_⟩
          rw [hrow_get j hj]
          have hltg : nb * p + j < 2 ^ g := by omega
          simp only [hltg, ↓reduceDIte]
          rw [evalWire_extends t hEB _ (hhi_lt _ hltg) a, hhi_ev _ hltg a, decide_eq_true_eq]
          exact hdiv

lemma lupanov_buildCols (t k r p Bhi : Nat) (hp : 0 < p)
    (gs4 : List Gate) (bandW : Fin Bhi → Fin (2 ^ p) → Nat)
    (hwBand : ∀ β mask, bandW β mask < t + 2 + gs4.length)
    (hevBand : ∀ (β : Fin Bhi) (mask : Fin (2 ^ p)) (a : Fin k),
      evalWire t gs4 (bandW β mask) a =
        decide (∃ j < p, mask.val.testBit j = true ∧ a.val / 2 ^ r = β.val * p + j))
    (nCol nBands : Nat) (hnB : nBands ≤ Bhi) (fn : Nat → Nat → Bool)
    (gsIn : List Gate) (hVIn : ValidC (t + 2) gsIn) (hEIn : Extends gs4 gsIn) :
    ∃ (gsOut : List Gate) (colW : Fin nCol → Nat),
      ValidC (t + 2) gsOut ∧ Extends gsIn gsOut ∧ gsOut.length ≤ gsIn.length + nCol * nBands ∧
      (∀ c, colW c < t + 2 + gsOut.length) ∧
      ∀ (c : Fin nCol) (a : Fin k),
        evalWire t gsOut (colW c) a =
          if a.val / 2 ^ r < nBands * p then fn c.val (a.val / 2 ^ r) else false := by
  induction nCol generalizing gsIn with
  | zero =>
    refine ⟨gsIn, fun c => Fin.elim0 c, hVIn, Extends.refl gsIn, by simp,
      fun c => Fin.elim0 c, fun c => Fin.elim0 c⟩
  | succ nCol ih =>
    rcases ih gsIn hVIn hEIn with ⟨gsMid, colW0, hVM, hEM, hlM, hwM, hevM⟩
    let ws : List Nat :=
      (List.finRange nBands).map (fun β =>
        let mask : Fin (2 ^ p) := ofBits p (fun j => fn nCol (β.val * p + j.val))
        bandW ⟨β.val, lt_of_lt_of_le β.isLt hnB⟩ mask)
    have hws_len : ws.length = nBands := by simp [ws]
    have hws_lt : ∀ w ∈ ws, w < t + 2 + gsMid.length := by
      intro w hw
      simp only [ws, List.mem_map] at hw
      rcases hw with ⟨β, _, rfl⟩
      exact lt_of_lt_of_le (hwBand _ _) (Nat.add_le_add_left (hEIn.trans hEM).le_length _)
    rcases pushOrList_spec t (k := k) hVM ws hws_lt with ⟨hVO, hEO, hlO, hwO, hevO⟩
    set resO := pushOrList t gsMid ws
    let colW : Fin (nCol + 1) → Nat := fun c =>
      if hlt : c.val < nCol then colW0 ⟨c.val, hlt⟩ else resO.2
    refine ⟨resO.1, colW, hVO, hEM.trans hEO, ?_, ?_, ?_⟩
    · rw [hws_len] at hlO
      calc resO.1.length ≤ gsMid.length + nBands := hlO
        _ ≤ gsIn.length + nCol * nBands + nBands := Nat.add_le_add_right hlM _
        _ = gsIn.length + (nCol + 1) * nBands := by ring
    · intro c
      dsimp only [colW]
      split_ifs with hlt
      · exact lt_of_lt_of_le (hwM ⟨c.val, hlt⟩) (Nat.add_le_add_left hEO.le_length _)
      · exact hwO
    · intro c a
      dsimp only [colW]
      by_cases hlt : c.val < nCol
      · simp only [hlt, ↓reduceDIte]
        rw [evalWire_extends t hEO _ (hwM ⟨c.val, hlt⟩) a, hevM ⟨c.val, hlt⟩ a]
      · simp only [hlt, ↓reduceDIte]
        have hc : c.val = nCol := by omega
        rw [hc, hevO a]
        by_cases ha_lt : a.val / 2 ^ r < nBands * p
        · simp only [ha_lt, ↓reduceIte]
          rw [Bool.eq_iff_iff]
          simp only [List.any_eq_true, ws, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨w, ⟨β, rfl⟩, hev⟩
            rw [evalWire_extends t (hEIn.trans hEM) _ (hwBand _ _) a, hevBand, decide_eq_true_eq] at hev
            rcases hev with ⟨j, hj, hbit, hdiv⟩
            rw [testBit_ofBits p (fun j : Fin p => fn nCol (β.val * p + j.val)) ⟨j, hj⟩] at hbit
            rw [hdiv]
            exact hbit
          · intro hfn
            set q := a.val / 2 ^ r
            have hβ_lt : q / p < nBands := (Nat.div_lt_iff_lt_mul hp).mpr ha_lt
            have hj_lt : q % p < p := Nat.mod_lt q hp
            refine ⟨_, ⟨⟨q / p, hβ_lt⟩, rfl⟩, ?_⟩
            rw [evalWire_extends t (hEIn.trans hEM) _ (hwBand _ _) a, hevBand, decide_eq_true_eq]
            have hq_eq : (q / p) * p + q % p = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q p
            refine ⟨q % p, hj_lt, ?_, hq_eq.symm⟩
            rw [testBit_ofBits p (fun j : Fin p => fn nCol ((q / p) * p + j.val)) ⟨q % p, hj_lt⟩]
            rw [hq_eq]
            exact hfn
        · simp only [ha_lt, ↓reduceIte]
          cases h : ws.any (fun w => evalWire t gsMid w a)
          · rfl
          · exfalso
            simp only [List.any_eq_true, ws, List.mem_map, List.mem_finRange, true_and] at h
            rcases h with ⟨w, ⟨β, rfl⟩, hev⟩
            rw [evalWire_extends t (hEIn.trans hEM) _ (hwBand _ _) a, hevBand, decide_eq_true_eq] at hev
            rcases hev with ⟨j, hj, _, hdiv⟩
            have hlt_bp : β.val * p + j < nBands * p := by
              have hβ := β.isLt
              have h1 : (β.val + 1) * p ≤ nBands * p := Nat.mul_le_mul_right p hβ
              have h2 : (β.val + 1) * p = β.val * p + p := by ring
              omega
            dsimp only at hdiv
            omega

lemma lupanov_buildXorVec (t k : Nat) :
    ∀ (n : Nat) (f1 f2 : Fin n → Nat) (gsIn : List Gate),
      ValidC (t + 2) gsIn → (∀ i, f1 i < t + 2 + gsIn.length) → (∀ i, f2 i < t + 2 + gsIn.length) →
      ∃ (gsOut : List Gate) (outW : Fin n → Nat),
        ValidC (t + 2) gsOut ∧ Extends gsIn gsOut ∧ gsOut.length = gsIn.length + 4 * n ∧
        (∀ i, outW i < t + 2 + gsOut.length) ∧
        ∀ (i : Fin n) (a : Fin k),
          evalWire t gsOut (outW i) a =
            Bool.xor (evalWire t gsIn (f1 i) a) (evalWire t gsIn (f2 i) a) := by
  intro n
  induction n with
  | zero =>
    intro _ _ gsIn hVIn _ _
    refine ⟨gsIn, fun i => Fin.elim0 i, hVIn, Extends.refl gsIn, by simp,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro f1 f2 gsIn hVIn hf1 hf2
    rcases ih (fun i => f1 i.castSucc) (fun i => f2 i.castSucc) gsIn hVIn
      (fun i => hf1 i.castSucc) (fun i => hf2 i.castSucc) with
      ⟨gsMid, outW0, hVM, hEM, hlM, hwM, hevM⟩
    have h1 : f1 (Fin.last n) < t + 2 + gsMid.length :=
      lt_of_lt_of_le (hf1 (Fin.last n)) (Nat.add_le_add_left hEM.le_length _)
    have h2 : f2 (Fin.last n) < t + 2 + gsMid.length :=
      lt_of_lt_of_le (hf2 (Fin.last n)) (Nat.add_le_add_left hEM.le_length _)
    rcases pushXor_spec t (k := k) hVM h1 h2 with ⟨hVO, hEO, hlO, hwO, hevO⟩
    set resO := pushXor t gsMid (f1 (Fin.last n)) (f2 (Fin.last n))
    let outW : Fin (n + 1) → Nat := Fin.lastCases resO.2 outW0
    refine ⟨resO.1, outW, hVO, hEM.trans hEO, by omega, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [outW, Fin.lastCases_last]; exact hwO
      · simp only [outW, Fin.lastCases_castSucc]
        exact lt_of_lt_of_le (hwM i') (Nat.add_le_add_left hEO.le_length _)
    · intro i a
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [outW, Fin.lastCases_last]
        rw [hevO a, evalWire_extends t hEM _ (hf1 (Fin.last n)) a,
          evalWire_extends t hEM _ (hf2 (Fin.last n)) a]
      · simp only [outW, Fin.lastCases_castSucc]
        rw [evalWire_extends t hEO _ (hwM i') a, hevM i' a]

lemma lupanov_buildMux (t k r : Nat) (gs2 : List Gate) (loW : List Nat)
    (hlo_len' : loW.length = 2 ^ r)
    (hlo_lt : ∀ (m : Nat) (hm : m < 2 ^ r), loW[m]'(by omega) < t + 2 + gs2.length)
    (hlo_ev : ∀ (lo : Nat) (hlo : lo < 2 ^ r) (a : Fin k),
      evalWire t gs2 (loW[lo]'(by omega)) a = decide (a.val % 2 ^ r = lo))
    (colW : Fin (2 ^ r) → Nat) (gsIn : List Gate)
    (hVIn : ValidC (t + 2) gsIn) (hEIn : Extends gs2 gsIn)
    (hwCol : ∀ lo, colW lo < t + 2 + gsIn.length) :
    ∃ (gsOut : List Gate) (wOut : Nat),
      ValidC (t + 2) gsOut ∧ Extends gsIn gsOut ∧ gsOut.length ≤ gsIn.length + 2 * 2 ^ r ∧
      wOut < t + 2 + gsOut.length ∧
      ∀ a : Fin k, evalWire t gsOut wOut a =
        evalWire t gsIn (colW ⟨a.val % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩) a := by
  have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  have buildPairs : ∀ (m : Nat) (hm : m ≤ 2 ^ r),
      ∃ (gsP : List Gate) (pw : List Nat),
        ValidC (t + 2) gsP ∧ Extends gsIn gsP ∧ gsP.length = gsIn.length + m ∧
        pw.length = m ∧ (∀ w ∈ pw, w < t + 2 + gsP.length) ∧
        ∀ a : Fin k, pw.any (fun w => evalWire t gsP w a) =
          if h : a.val % 2 ^ r < m then
            evalWire t gsIn (colW ⟨a.val % 2 ^ r, lt_of_lt_of_le h hm⟩) a
          else false := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨gsIn, [], hVIn, Extends.refl gsIn, by simp, rfl, by simp, fun a => by simp⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with ⟨gsP, pw, hVP, hEP, hlP, hlenP, hwP, hevP⟩
      have hlo_m : loW[m]'(by omega) < t + 2 + gsP.length :=
        lt_of_lt_of_le (hlo_lt m (by omega))
          (Nat.add_le_add_left (hEIn.trans hEP).le_length _)
      have hcol_lt : colW ⟨m, by omega⟩ < t + 2 + gsP.length :=
        lt_of_lt_of_le (hwCol ⟨m, by omega⟩) (Nat.add_le_add_left hEP.le_length _)
      rcases pushAnd_spec t (k := k) hVP hlo_m hcol_lt with ⟨hVP', hEP', hlP', hwP', hevP'⟩
      set rA := pushAnd t gsP (loW[m]'(by omega)) (colW ⟨m, by omega⟩)
      refine ⟨rA.1, rA.2 :: pw, hVP', hEP.trans hEP', by omega, by simp [hlenP], ?_, ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact hwP'
        · exact lt_of_lt_of_le (hwP w hw') (Nat.add_le_add_left hEP'.le_length _)
      · intro a
        have hpw_eq : pw.any (fun w => evalWire t rA.1 w a) =
            pw.any (fun w => evalWire t gsP w a) := by
          rw [Bool.eq_iff_iff]
          simp only [List.any_eq_true]
          exact exists_congr (fun w => and_congr_right (fun hw => by rw [evalWire_extends t hEP' w (hwP w hw) a]))
        simp only [List.any_cons, hpw_eq, hevP a, hevP' a]
        rw [evalWire_extends t (hEIn.trans hEP) _ (hlo_lt m (by omega)) a,
          hlo_ev m (by omega) a, evalWire_extends t hEP _ (hwCol ⟨m, by omega⟩) a]
        by_cases hlt : a.val % 2 ^ r < m
        · have hne : a.val % 2 ^ r ≠ m := by omega
          have hlt' : a.val % 2 ^ r < m + 1 := by omega
          simp [hne, hlt, hlt']
        · by_cases heq : a.val % 2 ^ r = m
          · have hlt' : a.val % 2 ^ r < m + 1 := by omega
            have hfin : (⟨a.val % 2 ^ r, lt_of_lt_of_le hlt' hm⟩ : Fin (2 ^ r)) = ⟨m, by omega⟩ :=
              Fin.ext heq
            simp only [hlt, hlt', ↓reduceDIte, Bool.or_false, hfin]
            simp only [heq, decide_true, Bool.true_and]
          · have hnot' : ¬ (a.val % 2 ^ r < m + 1) := by omega
            simp [heq, hlt, hnot']
  rcases buildPairs (2 ^ r) (le_refl _) with ⟨gsP, pw, hVP, hEP, hlP, hlenP, hwP, hevP⟩
  rcases pushOrList_spec t (k := k) hVP pw hwP with ⟨hVO, hEO, hlO, hwO, hevO⟩
  set resO := pushOrList t gsP pw
  refine ⟨resO.1, resO.2, hVO, hEP.trans hEO, by omega, hwO, ?_⟩
  intro a
  rw [hevO a, hevP a]
  simp only [Nat.mod_lt _ h2r_pos, ↓reduceDIte]

lemma lupanov_buildLoHi (t k r g : Nat) (hrg : r + g = t) (hk_le : k ≤ 2 ^ t)
    (h2r_mul : 2 ^ r * 2 ^ g = 2 ^ t) :
    ∃ (gs1 gs2 gs3 : List Gate) (negW loW hiW : List Nat),
      ValidC (t + 2) gs1 ∧ ValidC (t + 2) gs2 ∧ ValidC (t + 2) gs3 ∧
      Extends gs1 gs2 ∧ Extends gs2 gs3 ∧
      gs1.length = t ∧ gs2.length ≤ t + 2 * 2 ^ r ∧ gs3.length ≤ t + 2 * 2 ^ r + 2 * 2 ^ g ∧
      negW.length = t ∧ loW.length = 2 ^ r ∧ hiW.length = 2 ^ g ∧
      (∀ (j : Nat) (hj : j < negW.length),
        negW[j]'hj < t + 2 + gs1.length ∧
        ∀ a : Fin k, evalWire t gs1 (negW[j]'hj) a = !(a.val.testBit j)) ∧
      (∀ (lo : Nat) (hlo : lo < loW.length),
        loW[lo]'hlo < t + 2 + gs2.length ∧
        ∀ a : Fin k, evalWire t gs2 (loW[lo]'hlo) a = decide (a.val % 2 ^ r = lo)) ∧
      (∀ (hi : Nat) (hhi : hi < hiW.length),
        hiW[hi]'hhi < t + 2 + gs3.length ∧
        ∀ a : Fin k, evalWire t gs3 (hiW[hi]'hhi) a = decide (a.val / 2 ^ r = hi)) := by
  have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  obtain ⟨gs1, negW, hV1, _, hl1, hneg_len, hneg_get⟩ :
      ∃ (gs1 : List Gate) (negW : List Nat),
        ValidC (t + 2) gs1 ∧ Extends [] gs1 ∧ gs1.length = ([] : List Gate).length + t ∧
        negW.length = t ∧
        ∀ (j : Nat) (hj : j < negW.length),
          negW[j]'hj < t + 2 + gs1.length ∧
          ∀ a : Fin k, evalWire t gs1 (negW[j]'hj) a = !(a.val.testBit j) :=
    ⟨(pushNegInputs t [] t).1, (pushNegInputs t [] t).2,
      pushNegInputs_spec t (k := k) (ValidC_nil (t + 2)) t (le_refl t)⟩
  let loPairs : List (Nat × Nat) :=
    (List.range r).reverse.map (fun j => (j, negW.getD j 0))
  have hloP_len : loPairs.length = r := by simp [loPairs]
  have hloP_get : ∀ (j : Nat) (hj : j < r),
      loPairs[r - 1 - j]'(by rw [hloP_len]; omega) = (j, negW[j]'(by omega)) := by
    intro j hj
    have h1 : (List.range r).reverse[r - 1 - j]'(by simp; omega) = j := by
      rw [List.getElem_reverse]
      simp only [List.length_range, List.getElem_range]
      omega
    simp only [loPairs, List.getElem_map, h1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j < negW.length), Option.getD_some]
  have hloP_lt : ∀ q ∈ loPairs, q.1 < t + 2 + gs1.length ∧ q.2 < t + 2 + gs1.length := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨idx, hidx, rfl⟩
    have hj : r - 1 - idx < r := by rw [hloP_len] at hidx; omega
    have hidx' : idx = r - 1 - (r - 1 - idx) := by rw [hloP_len] at hidx; omega
    have heq := hloP_get (r - 1 - idx) hj
    have hget_eq : loPairs[idx]'hidx = (r - 1 - idx, negW[r - 1 - idx]'(by omega)) := by
      simpa only [← hidx'] using heq
    rw [hget_eq]
    exact ⟨by omega, (hneg_get (r - 1 - idx) (by omega)).1⟩
  obtain ⟨gs2, loW, hV2, hE12, hl2, hlo_len, hlo_get⟩ :
      ∃ (gs2 : List Gate) (loW : List Nat),
        ValidC (t + 2) gs2 ∧ Extends gs1 gs2 ∧
        gs2.length ≤ gs1.length + 2 * 2 ^ loPairs.length ∧
        loW.length = 2 ^ loPairs.length ∧
        ∀ (mask : Nat) (hmask : mask < loW.length),
          loW[mask]'hmask < t + 2 + gs2.length ∧
          ∀ a : Fin k, evalWire t gs2 (loW[mask]'hmask) a =
            decide (∀ (j : Nat) (hj : j < loPairs.length),
              let p := loPairs[loPairs.length - 1 - j]'(by omega)
              (if mask.testBit j then evalWire t gs1 p.1 a else evalWire t gs1 p.2 a) = true) :=
    ⟨(pushMinterms t gs1 loPairs).1, (pushMinterms t gs1 loPairs).2,
      pushMinterms_spec t (k := k) gs1 hV1 loPairs hloP_lt⟩
  have hlo_len' : loW.length = 2 ^ r := by rw [hlo_len, hloP_len]
  have hlo_ev : ∀ (lo : Nat) (hlo : lo < loW.length) (a : Fin k),
      evalWire t gs2 (loW[lo]'hlo) a = decide (a.val % 2 ^ r = lo) := by
    intro lo hlo a
    have hlo_lt : lo < 2 ^ r := by rw [← hlo_len']; exact hlo
    rw [(hlo_get lo hlo).2 a, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < r
      · have h := hall j (by rw [hloP_len]; exact hj)
        have hget : loPairs[loPairs.length - 1 - j]'(by rw [hloP_len]; omega) =
            (j, negW[j]'(by omega)) := by
          simpa only [hloP_len] using hloP_get j hj
        rw [hget] at h
        rw [Nat.testBit_mod_two_pow]
        simp only [hj, decide_true, Bool.true_and]
        cases hbit : lo.testBit j
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at h
          rw [(hneg_get j (by omega)).2 a] at h
          cases ha : a.val.testBit j <;> simp [ha] at h ⊢
        · simp only [hbit, ↓reduceIte, evalWire_input t gs1 j (by omega) a] at h
          exact h
      · rw [Nat.testBit_mod_two_pow]
        have hnot : ¬ (j < r) := hj
        simp only [hnot, decide_false, Bool.false_and]
        have hpow : 2 ^ r ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo_lt hpow)).symm
    · intro hmod j hj
      rw [hloP_len] at hj
      have hget : loPairs[loPairs.length - 1 - j]'(by rw [hloP_len]; omega) =
          (j, negW[j]'(by omega)) := by
        simpa only [hloP_len] using hloP_get j hj
      rw [hget]
      have hbit : a.val.testBit j = lo.testBit j := by
        rw [← hmod, Nat.testBit_mod_two_pow]
        simp [hj]
      cases hlo_b : lo.testBit j
      · simp only [Bool.false_eq_true, ↓reduceIte, (hneg_get j (by omega)).2 a, hbit, hlo_b]; rfl
      · simp only [↓reduceIte, evalWire_input t gs1 j (by omega) a, hbit, hlo_b]
  let hiPairs : List (Nat × Nat) :=
    (List.range g).reverse.map (fun j => (r + j, negW.getD (r + j) 0))
  have hhiP_len : hiPairs.length = g := by simp [hiPairs]
  have hhiP_get : ∀ (j : Nat) (hj : j < g),
      hiPairs[g - 1 - j]'(by rw [hhiP_len]; omega) = (r + j, negW[r + j]'(by omega)) := by
    intro j hj
    have h1 : (List.range g).reverse[g - 1 - j]'(by simp; omega) = j := by
      rw [List.getElem_reverse]
      simp only [List.length_range, List.getElem_range]
      omega
    simp only [hiPairs, List.getElem_map, h1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : r + j < negW.length), Option.getD_some]
  have hhiP_lt : ∀ q ∈ hiPairs, q.1 < t + 2 + gs2.length ∧ q.2 < t + 2 + gs2.length := by
    intro q hq
    rcases List.mem_iff_getElem.mp hq with ⟨idx, hidx, rfl⟩
    have hj : g - 1 - idx < g := by rw [hhiP_len] at hidx; omega
    have hidx' : idx = g - 1 - (g - 1 - idx) := by rw [hhiP_len] at hidx; omega
    have heq := hhiP_get (g - 1 - idx) hj
    have hget_eq : hiPairs[idx]'hidx = (r + (g - 1 - idx), negW[r + (g - 1 - idx)]'(by omega)) := by
      simpa only [← hidx'] using heq
    rw [hget_eq]
    exact ⟨by omega,
      lt_of_lt_of_le (hneg_get (r + (g - 1 - idx)) (by omega)).1 (Nat.add_le_add_left hE12.le_length _)⟩
  obtain ⟨gs3, hiW, hV3, hE23, hl3, hhi_len, hhi_get⟩ :
      ∃ (gs3 : List Gate) (hiW : List Nat),
        ValidC (t + 2) gs3 ∧ Extends gs2 gs3 ∧
        gs3.length ≤ gs2.length + 2 * 2 ^ hiPairs.length ∧
        hiW.length = 2 ^ hiPairs.length ∧
        ∀ (mask : Nat) (hmask : mask < hiW.length),
          hiW[mask]'hmask < t + 2 + gs3.length ∧
          ∀ a : Fin k, evalWire t gs3 (hiW[mask]'hmask) a =
            decide (∀ (j : Nat) (hj : j < hiPairs.length),
              let p := hiPairs[hiPairs.length - 1 - j]'(by omega)
              (if mask.testBit j then evalWire t gs2 p.1 a else evalWire t gs2 p.2 a) = true) :=
    ⟨(pushMinterms t gs2 hiPairs).1, (pushMinterms t gs2 hiPairs).2,
      pushMinterms_spec t (k := k) gs2 hV2 hiPairs hhiP_lt⟩
  have hhi_len' : hiW.length = 2 ^ g := by rw [hhi_len, hhiP_len]
  have hhi_ev : ∀ (hi : Nat) (hhi : hi < hiW.length) (a : Fin k),
      evalWire t gs3 (hiW[hi]'hhi) a = decide (a.val / 2 ^ r = hi) := by
    intro hi hhi a
    have hhi_lt : hi < 2 ^ g := by rw [← hhi_len']; exact hhi
    rw [(hhi_get hi hhi).2 a, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    have hdiv_lt : a.val / 2 ^ r < 2 ^ g := by
      apply (Nat.div_lt_iff_lt_mul h2r_pos).mpr
      rw [mul_comm (2 ^ g) (2 ^ r), h2r_mul]
      exact lt_of_lt_of_le a.isLt hk_le
    constructor
    · intro hall
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < g
      · have h := hall j (by rw [hhiP_len]; exact hj)
        have hget : hiPairs[hiPairs.length - 1 - j]'(by rw [hhiP_len]; omega) =
            (r + j, negW[r + j]'(by omega)) := by
          simpa only [hhiP_len] using hhiP_get j hj
        rw [hget] at h
        rw [Nat.testBit_div_two_pow, Nat.add_comm j r]
        cases hbit : hi.testBit j
        · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at h
          rw [evalWire_extends t hE12 _ (hneg_get (r + j) (by omega)).1 a,
            (hneg_get (r + j) (by omega)).2 a] at h
          cases ha : a.val.testBit (r + j) <;> simp [ha] at h ⊢
        · simp only [hbit, ↓reduceIte, evalWire_input t gs2 (r + j) (by omega) a] at h
          exact h
      · have hpow : 2 ^ g ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hdiv_lt hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hhi_lt hpow)]
    · intro hdiv j hj
      rw [hhiP_len] at hj
      have hget : hiPairs[hiPairs.length - 1 - j]'(by rw [hhiP_len]; omega) =
          (r + j, negW[r + j]'(by omega)) := by
        simpa only [hhiP_len] using hhiP_get j hj
      rw [hget]
      have hbit : a.val.testBit (r + j) = hi.testBit j := by
        rw [← hdiv, Nat.testBit_div_two_pow, Nat.add_comm j r]
      cases hhi_b : hi.testBit j
      · simp only [Bool.false_eq_true, ↓reduceIte,
          evalWire_extends t hE12 _ (hneg_get (r + j) (by omega)).1 a,
          (hneg_get (r + j) (by omega)).2 a, hbit, hhi_b]; rfl
      · simp only [↓reduceIte, evalWire_input t gs2 (r + j) (by omega) a, hbit, hhi_b]
  have hgs1 : gs1.length = t := by simpa using hl1
  have hgs2 : gs2.length ≤ t + 2 * 2 ^ r := by rw [hloP_len] at hl2; omega
  have hgs3 : gs3.length ≤ t + 2 * 2 ^ r + 2 * 2 ^ g := by rw [hhiP_len] at hl3; omega
  exact ⟨gs1, gs2, gs3, negW, loW, hiW, hV1, hV2, hV3, hE12, hE23, hgs1, hgs2, hgs3,
    hneg_len, hlo_len', hhi_len', hneg_get,
    fun lo hlo => ⟨(hlo_get lo hlo).1, hlo_ev lo hlo⟩,
    fun hi hhi => ⟨(hhi_get hi hhi).1, hhi_ev hi hhi⟩⟩

lemma lupanov_size_bound (d k t b r p lenF : Nat) (hd : 1 ≤ d) (ht : 1 ≤ t) (hp : 2 ≤ p)
    (hp_le_t : p ≤ t) (h4b : 16 * d * (k + 4 * b) ≤ (24 * d - 1) * k)
    (hp_big : (64 * d - 1) * t ≤ 64 * d * p)
    (h2r_small : 2048 * d * t * 2 ^ r < k)
    (hlenF_le : lenF ≤ (k + 4 * b) / p + 20 * 2 ^ r) :
    lenF ≤ 3 * k / (2 * t) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have hmul_p : lenF * p ≤ (k + 4 * b) + 20 * 2 ^ r * p := by
    have h1 : ((k + 4 * b) / p) * p ≤ k + 4 * b := Nat.div_mul_le_self (k + 4 * b) p
    calc lenF * p ≤ ((k + 4 * b) / p + 20 * 2 ^ r) * p := Nat.mul_le_mul_right p hlenF_le
      _ = ((k + 4 * b) / p) * p + 20 * 2 ^ r * p := by ring
      _ ≤ (k + 4 * b) + 20 * 2 ^ r * p := Nat.add_le_add_right h1 _
  have hstep1 : 64 * d * (lenF * (2 * t) * p) ≤ 64 * d * (3 * k * p) := by
    have hA : 64 * d * (lenF * (2 * t) * p) = 128 * d * t * (lenF * p) := by ring
    have hB : 128 * d * t * (lenF * p) ≤
        128 * d * t * (k + 4 * b) + 2560 * d * t * 2 ^ r * p := by
      calc 128 * d * t * (lenF * p)
          ≤ 128 * d * t * ((k + 4 * b) + 20 * 2 ^ r * p) := Nat.mul_le_mul_left _ hmul_p
        _ = 128 * d * t * (k + 4 * b) + 2560 * d * t * 2 ^ r * p := by ring
    have hC : 128 * d * t * (k + 4 * b) ≤ 8 * t * ((24 * d - 1) * k) := by
      calc 128 * d * t * (k + 4 * b) = 8 * t * (16 * d * (k + 4 * b)) := by ring
        _ ≤ 8 * t * ((24 * d - 1) * k) := Nat.mul_le_mul_left _ h4b
    have hD : 2560 * d * t * 2 ^ r * p ≤ 2 * k * t := by
      have h1 : 2048 * d * t * 2 ^ r ≤ k := le_of_lt h2r_small
      have h3 : 2560 * d * t * 2 ^ r * p ≤ 2560 * d * t * 2 ^ r * t := Nat.mul_le_mul_left _ hp_le_t
      have h4 : 2560 * d * t * 2 ^ r ≤ 2 * (2048 * d * t * 2 ^ r) := by
        have h4a : 2 * (2048 * d * t * 2 ^ r) = 4096 * d * t * 2 ^ r := by ring
        have h4b' : 2560 * d * t * 2 ^ r ≤ 4096 * d * t * 2 ^ r :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 2560 ≤ 4096)))
        omega
      have h5 : 2 * (2048 * d * t * 2 ^ r) ≤ 2 * k := Nat.mul_le_mul_left 2 h1
      exact le_trans h3 (Nat.mul_le_mul_right t (le_trans h4 h5))
    have hE : 3 * k * ((64 * d - 1) * t) ≤ 64 * d * (3 * k * p) := by
      calc 3 * k * ((64 * d - 1) * t) ≤ 3 * k * (64 * d * p) := Nat.mul_le_mul_left _ hp_big
        _ = 64 * d * (3 * k * p) := by ring
    have hF : 8 * t * ((24 * d - 1) * k) + 2 * k * t ≤ 3 * k * ((64 * d - 1) * t) := by
      have hL : 8 * t * ((24 * d - 1) * k) + 2 * k * t + 6 * k * t = 192 * d * k * t := by
        calc 8 * t * ((24 * d - 1) * k) + 2 * k * t + 6 * k * t
            = 8 * t * (((24 * d - 1) + 1) * k) := by ring
          _ = 8 * t * (24 * d * k) := by rw [show (24 * d - 1) + 1 = 24 * d by omega]
          _ = 192 * d * k * t := by ring
      have hR : 3 * k * ((64 * d - 1) * t) + 3 * k * t = 192 * d * k * t := by
        calc 3 * k * ((64 * d - 1) * t) + 3 * k * t
            = 3 * k * (((64 * d - 1) + 1) * t) := by ring
          _ = 3 * k * (64 * d * t) := by rw [show (64 * d - 1) + 1 = 64 * d by omega]
          _ = 192 * d * k * t := by ring
      have h36 : 3 * k * t ≤ 6 * k * t := by
        have : 6 * k * t = 2 * (3 * k * t) := by ring
        omega
      omega
    omega
  have hpos_fac : 0 < 64 * d * p := Nat.mul_pos (Nat.mul_pos (by omega) hd) (by omega)
  have hstep2 : (64 * d * p) * (lenF * (2 * t)) ≤ (64 * d * p) * (3 * k) := by
    have hL : (64 * d * p) * (lenF * (2 * t)) = 64 * d * (lenF * (2 * t) * p) := by ring
    have hR : (64 * d * p) * (3 * k) = 64 * d * (3 * k * p) := by ring
    rw [hL, hR]
    exact hstep1
  exact Nat.le_of_mul_le_mul_left hstep2 hpos_fac

lemma lupanov_joined (d k t : Nat) (hd : 1 ≤ d)
    (ht_big : (1024 * d) ^ 3 ≤ t) (hk_gt : 2 ^ (t - 1) < k) (hk_le : k ≤ 2 ^ t)
    (x y : Fin k → Bool)
    (hS : Srel k ((8 * d - 1) * k / (64 * d))
      (by have h1 : 64 * d * ((8 * d - 1) * k / (64 * d)) ≤ (8 * d - 1) * k := Nat.mul_div_le _ _
          have h2 : (8 * d - 1) * k ≤ 8 * d * k := Nat.mul_le_mul_right k (by omega)
          have h3 : (8 * d) * (8 * ((8 * d - 1) * k / (64 * d))) = 64 * d * ((8 * d - 1) * k / (64 * d)) := by ring
          exact Nat.le_of_mul_le_mul_left (by rw [h3]; exact le_trans h1 h2) (by omega)) x y) :
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ 3 * k / (2 * t) ∧
      ∃ i j : Fin (t + 2 + C.size),
        (fun a : Fin k => (C.wires (rawInput t a)).getD i.val false) = x ∧
        (fun a : Fin k => (C.wires (rawInput t a)).getD j.val false) = y := by
  set b := (8 * d - 1) * k / (64 * d)
  have hb8 : 8 * b ≤ k := by
    have h1 : 64 * d * b ≤ (8 * d - 1) * k := Nat.mul_div_le _ _
    have h2 : (8 * d - 1) * k ≤ 8 * d * k := Nat.mul_le_mul_right k (by omega)
    have h3 : (8 * d) * (8 * b) = 64 * d * b := by ring
    exact Nat.le_of_mul_le_mul_left (by rw [h3]; exact le_trans h1 h2) (by omega)
  have h4b : 16 * d * (k + 4 * b) ≤ (24 * d - 1) * k := by
    have h1 : 64 * d * b ≤ (8 * d - 1) * k := Nat.mul_div_le _ _
    have h2 : 16 * d * (k + 4 * b) = 16 * d * k + 64 * d * b := by ring
    have h3 : 16 * d * k + (8 * d - 1) * k = (24 * d - 1) * k := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  have hd_le_d2 : d ≤ d ^ 2 := by
    calc d = d * 1 := (Nat.mul_one d).symm
      _ ≤ d * d := Nat.mul_le_mul_left d hd
      _ = d ^ 2 := (sq d).symm
  have hd2_le_d3 : d ^ 2 ≤ d ^ 3 := by
    calc d ^ 2 = d ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ d ^ 2 * d := Nat.mul_le_mul_left _ hd
      _ = d ^ 3 := by ring
  have ht_d3 : 1073741824 * d ^ 3 ≤ t := by
    have : (1024 * d) ^ 3 = 1073741824 * d ^ 3 := by ring
    omega
  have ht_d2 : 1073741824 * d ^ 2 ≤ t := le_trans (Nat.mul_le_mul_left _ hd2_le_d3) ht_d3
  have ht_d : 1073741824 * d ≤ t := le_trans (Nat.mul_le_mul_left _ hd_le_d2) ht_d2
  have ht_const : 1073741824 ≤ t := by
    have : 1073741824 * 1 ≤ 1073741824 * d := Nat.mul_le_mul_left _ hd
    omega
  have h4096_pos : 0 < 4096 * d * t := Nat.mul_pos (Nat.mul_pos (by omega) hd) (by omega)
  set g := Nat.log 2 (4096 * d * t) + 1
  have hg_pos : 1 ≤ g := by omega
  have h2g_gt : 4096 * d * t < 2 ^ g := Nat.lt_pow_succ_log_self (by omega) _
  have h2g_le : 2 ^ g ≤ 8192 * d * t := by
    have hlog : 2 ^ Nat.log 2 (4096 * d * t) ≤ 4096 * d * t :=
      Nat.pow_log_le_self 2 (by omega)
    have h2_eq : 2 * (4096 * d * t) = 8192 * d * t := by ring
    dsimp only [g]
    rw [pow_succ']
    omega
  have hg_small : 256 * d * g ≤ t := by
    set m := t / (256 * d)
    have hm_ge : 4 * 1024 * 1024 * d ^ 2 ≤ m := by
      have h1 : 4 * 1024 * 1024 * d ^ 2 * (256 * d) = (1024 * d) ^ 3 := by ring
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [h1]; exact ht_big)
    have hm5 : 5 ≤ m := by
      have h1 : 1 ≤ d ^ 2 := le_trans hd hd_le_d2
      have h2 : 4 * 1024 * 1024 * 1 ≤ 4 * 1024 * 1024 * d ^ 2 := Nat.mul_le_mul_left _ h1
      omega
    have hm_sq : m ^ 2 < 2 ^ m := sq_lt_two_pow m hm5
    have ht_le_m : t < 256 * d * (m + 1) := by
      have h : t < m * (256 * d) + 256 * d := Nat.lt_div_mul_add (by omega)
      have hmul : 256 * d * (m + 1) = m * (256 * d) + 256 * d := by ring
      omega
    have hlt_sq : 4096 * d * t < m ^ 2 := by
      have h1 : 4096 * d * t < 4096 * d * (256 * d * (m + 1)) :=
        Nat.mul_lt_mul_of_pos_left ht_le_m (Nat.mul_pos (by omega) hd)
      have h2 : 4096 * d * (256 * d * (m + 1)) = 1048576 * d ^ 2 * (m + 1) := by ring
      have h3 : 2 * (1048576 * d ^ 2) ≤ m := by
        have : 4 * 1024 * 1024 * d ^ 2 = 4 * (1048576 * d ^ 2) := by ring
        omega
      have h4 : 1048576 * d ^ 2 * (m + 1) ≤ m ^ 2 := by
        calc 1048576 * d ^ 2 * (m + 1)
            ≤ 1048576 * d ^ 2 * (2 * m) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 * (1048576 * d ^ 2)) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m h3
          _ = m ^ 2 := (sq m).symm
      rw [h2] at h1
      exact lt_of_lt_of_le h1 h4
    have hlog_lt : Nat.log 2 (4096 * d * t) < m :=
      (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr (lt_trans hlt_sq hm_sq)
    have hg_le_m : g ≤ m := by omega
    have hm_mul : 256 * d * m ≤ t := Nat.mul_div_le t (256 * d)
    exact le_trans (Nat.mul_le_mul_left (256 * d) hg_le_m) hm_mul
  have hg_t : 256 * g ≤ t := by
    have : 256 * 1 ≤ 256 * d := Nat.mul_le_mul_left 256 hd
    exact le_trans (Nat.mul_le_mul_right g (by omega)) hg_small
  set r := t - g
  set p := t - 2 * g
  have hr_ge3 : 3 ≤ r := by omega
  have hp_ge2 : 2 ≤ p := by omega
  have hp_big : (64 * d - 1) * t ≤ 64 * d * p := by
    have h1 : 128 * d * g ≤ t := by
      have : 128 * d * g ≤ 256 * d * g :=
        Nat.mul_le_mul_right g (Nat.mul_le_mul_right d (by omega))
      omega
    have h2 : 64 * d * p + 128 * d * g = 64 * d * t := by
      have hpg : p + 2 * g = t := by dsimp only [p]; omega
      calc 64 * d * p + 128 * d * g = 64 * d * (p + 2 * g) := by ring
        _ = 64 * d * t := by rw [hpg]
    have h3 : (64 * d - 1) * t + t = 64 * d * t := by
      calc (64 * d - 1) * t + t = ((64 * d - 1) + 1) * t := by ring
        _ = 64 * d * t := by congr 1; omega
    omega
  have h2r_mul : 2 ^ r * 2 ^ g = 2 ^ t := by
    rw [← pow_add, show r + g = t by omega]
  have h2r_small : 2048 * d * t * 2 ^ r < k := by
    have h2t : 2 ^ t < 2 * k := by
      have h1 : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
      omega
    have h1 : 4096 * d * t * 2 ^ r < 2 ^ g * 2 ^ r :=
      Nat.mul_lt_mul_of_pos_right h2g_gt (Nat.two_pow_pos r)
    rw [mul_comm (2 ^ g) (2 ^ r), h2r_mul] at h1
    have hmul_eq : 4096 * d * t * 2 ^ r = 2 * (2048 * d * t * 2 ^ r) := by ring
    omega
  have h2r_ge_dt : 2 * 2 ^ g + 4 * t + 10 ≤ 2 ^ r := by
    have hr_half : t / 2 ≤ r := by omega
    have hhalf5 : 5 ≤ t / 2 := by omega
    have hsq : (t / 2) ^ 2 < 2 ^ (t / 2) := sq_lt_two_pow (t / 2) hhalf5
    have hpow_le : 2 ^ (t / 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_half
    have hbig : 16384 * d * t + 4 * t + 10 ≤ (t / 2) ^ 2 := by
      have ht_half : 3 * (16384 * d + 5) ≤ t / 2 := by omega
      have h1 : 16384 * d * t + 4 * t + 10 ≤ (16384 * d + 5) * t := by
        have : (16384 * d + 5) * t = 16384 * d * t + 5 * t := by ring
        omega
      have h2 : t ≤ 3 * (t / 2) := by omega
      calc 16384 * d * t + 4 * t + 10
          ≤ (16384 * d + 5) * t := h1
        _ ≤ (16384 * d + 5) * (3 * (t / 2)) := Nat.mul_le_mul_left _ h2
        _ = (3 * (16384 * d + 5)) * (t / 2) := by ring
        _ ≤ (t / 2) * (t / 2) := Nat.mul_le_mul_right _ ht_half
        _ = (t / 2) ^ 2 := (sq (t / 2)).symm
    have h2_2g : 2 * 2 ^ g ≤ 16384 * d * t := by
      have : 2 * (8192 * d * t) = 16384 * d * t := by ring
      omega
    omega
  have h2g_mul_2p : 2 ^ g * 2 ^ p = 2 ^ r := by
    rw [← pow_add, show g + p = r by omega]
  have h2r_ge8 : 8 ∣ 2 ^ r := by
    have : 2 ^ r = 8 * 2 ^ (r - 3) := by
      calc 2 ^ r = 2 ^ (3 + (r - 3)) := by rw [Nat.add_sub_cancel' hr_ge3]
        _ = 2 ^ 3 * 2 ^ (r - 3) := pow_add 2 3 (r - 3)
        _ = 8 * 2 ^ (r - 3) := by norm_num
    exact ⟨2 ^ (r - 3), this⟩
  have h2r_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  set M := (k + 2 ^ r - 1) / 2 ^ r
  have hM_le : M ≤ 2 ^ g := by
    apply (Nat.div_le_iff_le_mul_add_pred h2r_pos).mpr
    rw [h2r_mul]
    omega
  have hk_le_M : k ≤ M * 2 ^ r := by
    have h : k + 2 ^ r - 1 < M * 2 ^ r + 2 ^ r := Nat.lt_div_mul_add h2r_pos
    omega
  have hM_mul_le : M * 2 ^ r ≤ k + 2 ^ r := by
    have h : M * 2 ^ r ≤ k + 2 ^ r - 1 := Nat.div_mul_le_self (k + 2 ^ r - 1) (2 ^ r)
    omega
  set Mb := (8 * b + 2 ^ r - 1) / 2 ^ r
  have hMb_le_M : Mb ≤ M := Nat.div_le_div_right (by omega)
  have h8b_le_Mb : 8 * b ≤ Mb * 2 ^ r := by
    have h : 8 * b + 2 ^ r - 1 < Mb * 2 ^ r + 2 ^ r := Nat.lt_div_mul_add h2r_pos
    omega
  have hMb_mul_le : Mb * 2 ^ r ≤ 8 * b + 2 ^ r := by
    have h : Mb * 2 ^ r ≤ 8 * b + 2 ^ r - 1 := Nat.div_mul_le_self (8 * b + 2 ^ r - 1) (2 ^ r)
    omega
  set Bhi := (M + p - 1) / p
  set Bb := (Mb + p - 1) / p
  have hBb_le_Bhi : Bb ≤ Bhi := Nat.div_le_div_right (by omega)
  have hM_le_Bhi : M ≤ Bhi * p := by
    have h : M + p - 1 < Bhi * p + p := Nat.lt_div_mul_add (by omega)
    omega
  have hMb_le_Bb : Mb ≤ Bb * p := by
    have h : Mb + p - 1 < Bb * p + p := Nat.lt_div_mul_add (by omega)
    omega
  have hBhi_le_2g : Bhi ≤ 2 ^ g := by
    have h1 : Bhi * p ≤ M + p - 1 := Nat.div_mul_le_self (M + p - 1) p
    by_contra hgt
    have hge : 2 ^ g + 1 ≤ Bhi := by omega
    have h2 : (2 ^ g + 1) * p ≤ Bhi * p := Nat.mul_le_mul_right p hge
    have h3 : (2 ^ g + 1) * p = 2 ^ g * p + p := by ring
    have h4 : M ≤ 2 ^ g * p := le_trans hM_le (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hBhi_mul : 2 ^ r * Bhi ≤ k / p + 2 * 2 ^ r := by
    have h1 : Bhi ≤ M / p + 1 := by
      have hdiv := Nat.div_le_div_right (c := p) (Nat.sub_le (M + p) 1)
      rw [Nat.add_div_right M (by omega)] at hdiv
      exact hdiv
    have h2 : 2 ^ r * (M / p) ≤ (k + 2 ^ r) / p := by
      have hm1 : p * (2 ^ r * (M / p)) = 2 ^ r * (p * (M / p)) := by ring
      have hm2 : p * (M / p) ≤ M := Nat.mul_div_le M p
      have hm3 : p * (2 ^ r * (M / p)) ≤ 2 ^ r * M := by
        rw [hm1]; exact Nat.mul_le_mul_left _ hm2
      have hm4 : 2 ^ r * M ≤ k + 2 ^ r := by rw [mul_comm]; exact hM_mul_le
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact le_trans hm3 hm4)
    have h3 : (k + 2 ^ r) / p ≤ k / p + 2 ^ r := by
      have : (k + 2 ^ r) / p ≤ (k + 2 ^ r * p) / p :=
        Nat.div_le_div_right (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) k)
      rw [Nat.add_mul_div_right k (2 ^ r) (by omega)] at this
      exact this
    calc 2 ^ r * Bhi ≤ 2 ^ r * (M / p + 1) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ r * (M / p) + 2 ^ r := by ring
      _ ≤ (k + 2 ^ r) / p + 2 ^ r := Nat.add_le_add_right h2 _
      _ ≤ k / p + 2 * 2 ^ r := by omega
  have hBb_mul : 2 ^ (r - 1) * Bb ≤ 4 * b / p + 2 ^ r := by
    have h2r_half : 2 * 2 ^ (r - 1) = 2 ^ r := by
      conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have h1 : Bb ≤ Mb / p + 1 := by
      have hdiv := Nat.div_le_div_right (c := p) (Nat.sub_le (Mb + p) 1)
      rw [Nat.add_div_right Mb (by omega)] at hdiv
      exact hdiv
    have h2 : 2 ^ (r - 1) * (Mb / p) ≤ (4 * b + 2 ^ (r - 1)) / p := by
      have hm1 : p * (2 ^ (r - 1) * (Mb / p)) = 2 ^ (r - 1) * (p * (Mb / p)) := by ring
      have hm2 : p * (Mb / p) ≤ Mb := Nat.mul_div_le Mb p
      have hm3 : 2 * (2 ^ (r - 1) * Mb) = Mb * 2 ^ r := by
        rw [← h2r_half]; ring
      have hm4 : 2 ^ (r - 1) * Mb ≤ 4 * b + 2 ^ (r - 1) := by
        have : 2 * (2 ^ (r - 1) * Mb) ≤ 2 * (4 * b + 2 ^ (r - 1)) := by
          rw [hm3]
          have : 2 * (4 * b + 2 ^ (r - 1)) = 8 * b + 2 ^ r := by rw [← h2r_half]; ring
          rw [this]
          exact hMb_mul_le
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
        rw [mul_comm, hm1]
        exact le_trans (Nat.mul_le_mul_left _ hm2) hm4)
    have h3 : (4 * b + 2 ^ (r - 1)) / p ≤ 4 * b / p + 2 ^ (r - 1) := by
      have : (4 * b + 2 ^ (r - 1)) / p ≤ (4 * b + 2 ^ (r - 1) * p) / p :=
        Nat.div_le_div_right (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _)
      rw [Nat.add_mul_div_right (4 * b) (2 ^ (r - 1)) (by omega)] at this
      exact this
    calc 2 ^ (r - 1) * Bb ≤ 2 ^ (r - 1) * (Mb / p + 1) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (r - 1) * (Mb / p) + 2 ^ (r - 1) := by ring
      _ ≤ (4 * b + 2 ^ (r - 1)) / p + 2 ^ (r - 1) := Nat.add_le_add_right h2 _
      _ ≤ 4 * b / p + 2 ^ (r - 1) + 2 ^ (r - 1) := Nat.add_le_add_right h3 _
      _ = 4 * b / p + 2 ^ r := by omega
  rcases lupanov_buildLoHi t k r g (by omega) hk_le h2r_mul with
    ⟨gs1, gs2, gs3, negW, loW, hiW, hV1, hV2, hV3, hE12, hE23, hgs1, hgs2, hgs3,
      hneg_len, hlo_len', hhi_len', hneg_get, hlo_get, hhi_get⟩
  have hlo_ev : ∀ (lo : Nat) (hlo : lo < 2 ^ r) (a : Fin k),
      evalWire t gs2 (loW[lo]'(by omega)) a = decide (a.val % 2 ^ r = lo) :=
    fun lo hlo a => (hlo_get lo (by rw [hlo_len']; exact hlo)).2 a
  have hhi_ev : ∀ (hi : Nat) (hhi : hi < 2 ^ g) (a : Fin k),
      evalWire t gs3 (hiW[hi]'(by omega)) a = decide (a.val / 2 ^ r = hi) :=
    fun hi hhi a => (hhi_get hi (by rw [hhi_len']; exact hhi)).2 a
  rcases lupanov_buildBands t k r g p Bhi hk_le h2r_mul gs3 hV3 hiW hhi_len'
      (fun hi hhi => (hhi_get hi (by rw [hhi_len']; exact hhi)).1) hhi_ev Bhi (le_refl Bhi) with
    ⟨gs4, bandW, hV4, hE34, hl4, hwBand, hevBand⟩
  let xPad : Nat → Bool := fun a => if h : a < k then x ⟨a, h⟩ else false
  let eVec : Fin k → Bool := vxor y (Tmap k x)
  have heCode : inCode k b hb8 eVec := hS
  let ePad : Nat → Bool := fun a => if h : a < k then eVec ⟨a, h⟩ else false
  rcases lupanov_buildCols t k r p Bhi (by omega) gs4 bandW hwBand hevBand
      (2 ^ r) Bhi (le_refl Bhi) (fun lo hi => xPad (hi * 2 ^ r + lo)) gs4 hV4 (Extends.refl gs4) with
    ⟨gs5, colX, hV5, hE45, hl5, hwX, hevX_if⟩
  have hevX : ∀ (c : Fin (2 ^ r)) (a : Fin k), a.val / 2 ^ r < Bhi * p →
      evalWire t gs5 (colX c) a = xPad ((a.val / 2 ^ r) * 2 ^ r + c.val) := by
    intro c a ha
    rw [hevX_if c a]
    simp only [ha, ↓reduceIte]
  let msgLo : Nat → Nat := fun idx => (idx / 4) * 8 + idx % 4
  let eFn : Nat → Nat → Bool := fun idx hi => ePad (hi * 2 ^ r + msgLo idx)
  rcases lupanov_buildCols t k r p Bhi (by omega) gs4 bandW hwBand hevBand
      (2 ^ (r - 1)) Bb hBb_le_Bhi eFn gs5 hV5 hE45 with
    ⟨gs6', colEMsg', hV6', hE56', hl6', hwEMsg', hevEMsg'⟩
  have hevEMsg_exact : ∀ (idx : Fin (2 ^ (r - 1))) (a : Fin k),
      evalWire t gs6' (colEMsg' idx) a = ePad ((a.val / 2 ^ r) * 2 ^ r + msgLo idx.val) := by
    intro idx a
    rw [hevEMsg' idx a]
    split_ifs with hlt
    · rfl
    · dsimp only [ePad]
      split_ifs with hltk
      · symm
        exact ((inCode_iff_explicit k b hb8 eVec).mp heCode).2 _ (by
          have h1 : Mb ≤ a.val / 2 ^ r := by omega
          have h2 : Mb * 2 ^ r ≤ (a.val / 2 ^ r) * 2 ^ r := Nat.mul_le_mul_right _ h1
          exact le_trans h8b_le_Mb (le_trans h2 (Nat.le_add_right _ _)))
      · rfl
  have h2r_half : 2 * 2 ^ (r - 1) = 2 ^ r := by
    conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  let parIdx1 : Fin (2 ^ (r - 1)) → Fin (2 ^ (r - 1)) := fun idx => idx
  let parIdx2 : Fin (2 ^ (r - 1)) → Fin (2 ^ (r - 1)) := fun idx =>
    ⟨(idx.val / 4) * 4 + (idx.val + 1) % 4, by
      have h1 : 4 ∣ 2 ^ (r - 1) := by
        have : 2 ^ (r - 1) = 4 * 2 ^ (r - 3) := by
          calc 2 ^ (r - 1) = 2 ^ (2 + (r - 3)) := by rw [show 2 + (r - 3) = r - 1 by omega]
            _ = 2 ^ 2 * 2 ^ (r - 3) := pow_add 2 2 (r - 3)
            _ = 4 * 2 ^ (r - 3) := by norm_num
        exact ⟨2 ^ (r - 3), this⟩
      rcases h1 with ⟨q, hq⟩
      have := idx.isLt
      omega⟩
  rcases lupanov_buildXorVec t k (2 ^ (r - 1)) (fun idx => colEMsg' (parIdx1 idx))
    (fun idx => colEMsg' (parIdx2 idx)) gs6' hV6'
    (fun idx => hwEMsg' (parIdx1 idx)) (fun idx => hwEMsg' (parIdx2 idx)) with
    ⟨gs7, colEPar, hV7, hE67, hl7, hwEPar, hevEPar⟩
  let colE : Fin (2 ^ r) → Nat := fun lo =>
    let idx : Fin (2 ^ (r - 1)) := ⟨(lo.val / 8) * 4 + lo.val % 4, by
      have := lo.isLt
      omega⟩
    if lo.val % 8 < 4 then colEMsg' idx else colEPar idx
  have hwE : ∀ lo, colE lo < t + 2 + gs7.length := by
    intro lo
    dsimp only [colE]
    split_ifs
    · exact lt_of_lt_of_le (hwEMsg' _) (Nat.add_le_add_left hE67.le_length _)
    · exact hwEPar _
  have hevE : ∀ (lo : Fin (2 ^ r)) (a : Fin k),
      evalWire t gs7 (colE lo) a = ePad ((a.val / 2 ^ r) * 2 ^ r + lo.val) := by
    intro lo a
    dsimp only [colE]
    set idx : Fin (2 ^ (r - 1)) := ⟨(lo.val / 8) * 4 + lo.val % 4, by have := lo.isLt; omega⟩
    by_cases hlt4 : lo.val % 8 < 4
    · simp only [hlt4, ↓reduceIte]
      rw [evalWire_extends t hE67 _ (hwEMsg' idx) a, hevEMsg_exact idx a]
      congr 2
      dsimp only [msgLo, idx]
      omega
    · simp only [hlt4, ↓reduceIte]
      rw [hevEPar idx a, hevEMsg_exact (parIdx1 idx) a, hevEMsg_exact (parIdx2 idx) a]
      rcases h2r_ge8 with ⟨q8, hq8⟩
      set blk := (a.val / 2 ^ r) * q8 + lo.val / 8
      have hbase : (a.val / 2 ^ r) * 2 ^ r + (lo.val / 8) * 8 = 8 * blk := by
        have hq_mul : (a.val / 2 ^ r) * 2 ^ r = (a.val / 2 ^ r) * (8 * q8) :=
          congrArg ((a.val / 2 ^ r) * ·) hq8
        dsimp only [blk]
        rw [hq_mul]
        ring
      have hlo_val : (a.val / 2 ^ r) * 2 ^ r + lo.val = 8 * blk + lo.val % 8 := by omega
      have hm1 : (a.val / 2 ^ r) * 2 ^ r + msgLo (parIdx1 idx).val = 8 * blk + lo.val % 4 := by
        dsimp only [msgLo, parIdx1, idx]; omega
      have hm2 : (a.val / 2 ^ r) * 2 ^ r + msgLo (parIdx2 idx).val = 8 * blk + (lo.val + 1) % 4 := by
        dsimp only [msgLo, parIdx2, idx]; omega
      rw [hlo_val, hm1, hm2]
      by_cases hblk_lt : blk < b
      · have hlt_all : ∀ j < 8, 8 * blk + j < k := fun j hj => by omega
        have h1 := ((inCode_iff_explicit k b hb8 eVec).mp heCode).1 ⟨blk, hblk_lt⟩
        have hlo_cases : lo.val % 8 = 4 ∨ lo.val % 8 = 5 ∨ lo.val % 8 = 6 ∨ lo.val % 8 = 7 := by omega
        rcases hlo_cases with hc | hc | hc | hc
        · have hm1' : lo.val % 4 = 0 := by omega
          have hm2' : (lo.val + 1) % 4 = 1 := by omega
          simp only [hc, hm1', hm2', ePad, hlt_all 4 (by omega), hlt_all 0 (by omega),
            hlt_all 1 (by omega), ↓reduceDIte]
          exact h1.1.symm
        · have hm1' : lo.val % 4 = 1 := by omega
          have hm2' : (lo.val + 1) % 4 = 2 := by omega
          simp only [hc, hm1', hm2', ePad, hlt_all 5 (by omega), hlt_all 1 (by omega),
            hlt_all 2 (by omega), ↓reduceDIte]
          exact h1.2.1.symm
        · have hm1' : lo.val % 4 = 2 := by omega
          have hm2' : (lo.val + 1) % 4 = 3 := by omega
          simp only [hc, hm1', hm2', ePad, hlt_all 6 (by omega), hlt_all 2 (by omega),
            hlt_all 3 (by omega), ↓reduceDIte]
          exact h1.2.2.1.symm
        · have hm1' : lo.val % 4 = 3 := by omega
          have hm2' : (lo.val + 1) % 4 = 0 := by omega
          simp only [hc, hm1', hm2', ePad, hlt_all 7 (by omega), hlt_all 3 (by omega),
            hlt_all 0 (by omega), ↓reduceDIte]
          exact h1.2.2.2.symm
      · have he0 : ∀ j < 8, ePad (8 * blk + j) = false := by
          intro j hj
          dsimp only [ePad]
          split_ifs with hlt
          · exact ((inCode_iff_explicit k b hb8 eVec).mp heCode).2 _ (by change 8 * b ≤ 8 * blk + j; omega)
          · rfl
        rw [he0 (lo.val % 8) (by omega), he0 (lo.val % 4) (by omega),
          he0 ((lo.val + 1) % 4) (by omega)]
        rfl
  have hE57 : Extends gs5 gs7 := hE56'.trans hE67
  have hwX7 : ∀ lo : Fin (2 ^ r), colX lo < t + 2 + gs7.length :=
    fun lo => lt_of_lt_of_le (hwX lo) (Nat.add_le_add_left hE57.le_length _)
  rcases lupanov_buildXorVec t k (2 ^ (r - 1))
    (fun j => colX ⟨2 * j.val, by have := j.isLt; omega⟩)
    (fun j => colX ⟨2 * j.val + 1, by have := j.isLt; omega⟩)
    gs7 hV7 (fun j => hwX7 _) (fun j => hwX7 _) with
    ⟨gs8, colTxOdd, hV8, hE78, hl8, hwTxOdd, hevTxOdd⟩
  let colTx : Fin (2 ^ r) → Nat := fun lo =>
    if h : lo.val % 2 = 0 then
      colX ⟨lo.val + 1, by have := lo.isLt; omega⟩
    else
      colTxOdd ⟨lo.val / 2, by have := lo.isLt; omega⟩
  have hwTx8 : ∀ lo, colTx lo < t + 2 + gs8.length := by
    intro lo
    dsimp only [colTx]
    split_ifs
    · exact lt_of_lt_of_le (hwX7 _) (Nat.add_le_add_left hE78.le_length _)
    · exact hwTxOdd _
  have hwE8 : ∀ lo, colE lo < t + 2 + gs8.length :=
    fun lo => lt_of_lt_of_le (hwE lo) (Nat.add_le_add_left hE78.le_length _)
  rcases lupanov_buildXorVec t k (2 ^ r) colTx colE gs8 hV8 hwTx8 hwE8 with
    ⟨gs9, colY, hV9, hE89, hl9, hwY9, hevY9⟩
  have hE29 : Extends gs2 gs9 := ((((hE23.trans hE34).trans hE45).trans hE56').trans hE67).trans (hE78.trans hE89)
  have hwX9 : ∀ lo, colX lo < t + 2 + gs9.length :=
    fun lo => lt_of_lt_of_le (hwX7 lo) (Nat.add_le_add_left (hE78.trans hE89).le_length _)
  rcases lupanov_buildMux t k r gs2 loW hlo_len'
      (fun m hm => (hlo_get m (by rw [hlo_len']; exact hm)).1) hlo_ev colX gs9 hV9 hE29 hwX9 with
    ⟨gs10, wX, hV10, hE910, hl10, hwX10, hevX10⟩
  have hwY10 : ∀ lo, colY lo < t + 2 + gs10.length :=
    fun lo => lt_of_lt_of_le (hwY9 lo) (Nat.add_le_add_left hE910.le_length _)
  rcases lupanov_buildMux t k r gs2 loW hlo_len'
      (fun m hm => (hlo_get m (by rw [hlo_len']; exact hm)).1) hlo_ev colY gs10 hV10 (hE29.trans hE910) hwY10 with
    ⟨gs11, wY0, hV11, hE1011, hl11, hwY11, hevY11⟩
  have hX_exact : ∀ a : Fin k, evalWire t gs11 wX a = x a := by
    intro a
    rw [evalWire_extends t hE1011 wX hwX10 a, hevX10 a,
      evalWire_extends t ((hE56'.trans hE67).trans (hE78.trans hE89)) _ (hwX _) a]
    have ha_div : a.val / 2 ^ r < Bhi * p := by
      have h1 : a.val / 2 ^ r < M := (Nat.div_lt_iff_lt_mul h2r_pos).mpr (lt_of_lt_of_le a.isLt hk_le_M)
      exact lt_of_lt_of_le h1 hM_le_Bhi
    rw [hevX _ a ha_div]
    have hre : (a.val / 2 ^ r) * 2 ^ r + a.val % 2 ^ r = a.val := by
      rw [mul_comm]; exact Nat.div_add_mod a.val (2 ^ r)
    simp only [xPad, hre, a.isLt, ↓reduceDIte]
  have hY0_almost : ∀ a : Fin k, ¬ (k % 2 = 1 ∧ k - 3 ≤ a.val) → evalWire t gs11 wY0 a = y a := by
    intro a hnot
    rw [hevY11 a, evalWire_extends t hE910 _ (hwY9 _) a, hevY9 _ a]
    set lo : Fin (2 ^ r) := ⟨a.val % 2 ^ r, Nat.mod_lt _ h2r_pos⟩
    have hre : (a.val / 2 ^ r) * 2 ^ r + lo.val = a.val := by
      dsimp only [lo]; rw [mul_comm]; exact Nat.div_add_mod a.val (2 ^ r)
    have hE_val : evalWire t gs8 (colE lo) a = eVec a := by
      rw [evalWire_extends t hE78 _ (hwE lo) a, hevE lo a]
      simp only [ePad, hre, a.isLt, ↓reduceDIte]
    have ha_div : a.val / 2 ^ r < Bhi * p := by
      have h1 : a.val / 2 ^ r < M := (Nat.div_lt_iff_lt_mul h2r_pos).mpr (lt_of_lt_of_le a.isLt hk_le_M)
      exact lt_of_lt_of_le h1 hM_le_Bhi
    have hTx_val : evalWire t gs8 (colTx lo) a = Tmap k x a := by
      dsimp only [colTx]
      have hmod2 : lo.val % 2 = a.val % 2 := by
        dsimp only [lo]
        rcases h2r_ge8 with ⟨q8, hq8⟩
        have : 2 ∣ 2 ^ r := ⟨4 * q8, by rw [hq8]; ring⟩
        exact Nat.mod_mod_of_dvd a.val this
      by_cases hev : lo.val % 2 = 0
      · have ha_ev : a.val % 2 = 0 := by clear * - hmod2 hev; omega
        have hlt_k : a.val + 1 < k := by have ha := a.isLt; clear * - ha ha_ev hnot; omega
        simp only [hev, ↓reduceDIte]
        rw [evalWire_extends t hE78 _ (hwX7 _) a, evalWire_extends t hE57 _ (hwX _) a,
          hevX _ a ha_div]
        have hadd1 : (a.val / 2 ^ r) * 2 ^ r + (lo.val + 1) = a.val + 1 := by clear * - hre; omega
        simp only [xPad, hadd1, hlt_k, ↓reduceDIte, Tmap, hnot, ha_ev]
      · have ha_odd : ¬ (a.val % 2 = 0) := by clear * - hmod2 hev; omega
        simp only [hev, ↓reduceDIte, hevTxOdd _ a]
        rw [evalWire_extends t hE57 _ (hwX _) a, evalWire_extends t hE57 _ (hwX _) a,
          hevX _ a ha_div, hevX _ a ha_div]
        have hsub1 : (a.val / 2 ^ r) * 2 ^ r + 2 * (lo.val / 2) = a.val - 1 := by
          clear * - hre hev; omega
        have hsame : (a.val / 2 ^ r) * 2 ^ r + (2 * (lo.val / 2) + 1) = a.val := by
          clear * - hre hev; omega
        have hlt_sub : a.val - 1 < k := by have ha := a.isLt; clear * - ha; omega
        simp only [xPad, hsub1, hsame, hlt_sub, a.isLt, ↓reduceDIte, Tmap, hnot, ha_odd]
    rw [hTx_val, hE_val]
    dsimp only [eVec, vxor]
    cases y a <;> cases Tmap k x a <;> rfl
  have hE1_11 : Extends gs1 gs11 :=
    hE12.trans ((hE29.trans hE910).trans hE1011)
  have hneg11_lt : ∀ (j : Nat) (hj : j < t), negW[j]'(by omega) < t + 2 + gs11.length :=
    fun j hj => lt_of_lt_of_le (hneg_get j (by omega)).1 (Nat.add_le_add_left hE1_11.le_length _)
  have hneg11_ev : ∀ (j : Nat) (hj : j < t) (a : Fin k),
      evalWire t gs11 (negW[j]'(by omega)) a = !(a.val.testBit j) := fun j hj a => by
    rw [evalWire_extends t hE1_11 _ (hneg_get j (by omega)).1 a, (hneg_get j (by omega)).2 a]
  have hk_ge3 : 3 ≤ k := by
    have h1 : 3 ≤ t := by omega
    have h2 : 4 ≤ 2 ^ (t - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpatch : ∃ (gsF : List Gate) (wY : Nat),
      ValidC (t + 2) gsF ∧ Extends gs11 gsF ∧ gsF.length ≤ gs11.length + 3 * t + 6 ∧
      wY < t + 2 + gsF.length ∧ ∀ a : Fin k, evalWire t gsF wY a = y a := by
    by_cases hodd : k % 2 = 1
    · let a0 : Fin k := ⟨k - 3, by omega⟩
      let a1 : Fin k := ⟨k - 2, by omega⟩
      let a2 : Fin k := ⟨k - 1, by omega⟩
      rcases pushPatchPoint t hk_le gs11 hV11 negW hneg_len hneg11_lt hneg11_ev wY0 hwY11 a0 (y a0) with
        ⟨gsA, wYA, hVA, hEA, hlA, hwYA, hevA⟩
      have hnegA_lt : ∀ (j : Nat) (hj : j < t), negW[j]'(by omega) < t + 2 + gsA.length :=
        fun j hj => lt_of_lt_of_le (hneg11_lt j hj) (Nat.add_le_add_left hEA.le_length _)
      have hnegA_ev : ∀ (j : Nat) (hj : j < t) (a : Fin k),
          evalWire t gsA (negW[j]'(by omega)) a = !(a.val.testBit j) := fun j hj a => by
        rw [evalWire_extends t hEA _ (hneg11_lt j hj) a, hneg11_ev j hj a]
      rcases pushPatchPoint t hk_le gsA hVA negW hneg_len hnegA_lt hnegA_ev wYA hwYA a1 (y a1) with
        ⟨gsB, wYB, hVB, hEB, hlB, hwYB, hevB⟩
      have hnegB_lt : ∀ (j : Nat) (hj : j < t), negW[j]'(by omega) < t + 2 + gsB.length :=
        fun j hj => lt_of_lt_of_le (hnegA_lt j hj) (Nat.add_le_add_left hEB.le_length _)
      have hnegB_ev : ∀ (j : Nat) (hj : j < t) (a : Fin k),
          evalWire t gsB (negW[j]'(by omega)) a = !(a.val.testBit j) := fun j hj a => by
        rw [evalWire_extends t hEB _ (hnegA_lt j hj) a, hnegA_ev j hj a]
      rcases pushPatchPoint t hk_le gsB hVB negW hneg_len hnegB_lt hnegB_ev wYB hwYB a2 (y a2) with
        ⟨gsC, wYC, hVC, hEC, hlC, hwYC, hevC⟩
      refine ⟨gsC, wYC, hVC, (hEA.trans hEB).trans hEC, by omega, hwYC, ?_⟩
      intro a
      rw [hevC a]
      by_cases h2 : a = a2
      · simp [h2]
      · simp only [h2, ↓reduceIte, hevB a]
        by_cases h1 : a = a1
        · simp [h1]
        · simp only [h1, ↓reduceIte, hevA a]
          by_cases h0 : a = a0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            apply hY0_almost a
            rintro ⟨_, hge⟩
            have ha := a.isLt
            have : a.val = k - 3 ∨ a.val = k - 2 ∨ a.val = k - 1 := by omega
            rcases this with hv | hv | hv
            · exact h0 (Fin.ext hv)
            · exact h1 (Fin.ext hv)
            · exact h2 (Fin.ext hv)
    · refine ⟨gs11, wY0, hV11, Extends.refl gs11, by omega, hwY11, ?_⟩
      intro a
      exact hY0_almost a (fun h => hodd h.1)
  rcases hpatch with ⟨gsF, wY, hVF, hE11F, hlF, hwYF, hevYF⟩
  have hwXF : wX < t + 2 + gsF.length :=
    lt_of_lt_of_le (lt_of_lt_of_le hwX10 (Nat.add_le_add_left hE1011.le_length _))
      (Nat.add_le_add_left hE11F.le_length _)
  have hlen_tot : gsF.length ≤ 3 * k / (2 * t) := by
    have hBhi_2p : Bhi * 2 ^ p ≤ 2 ^ r := by
      calc Bhi * 2 ^ p ≤ 2 ^ g * 2 ^ p := Nat.mul_le_mul_right _ hBhi_le_2g
        _ = 2 ^ r := h2g_mul_2p
    have hdiv_add : k / p + 4 * b / p ≤ (k + 4 * b) / p := by
      have hp0 : 0 < p := by clear * - hp_ge2; omega
      apply (Nat.le_div_iff_mul_le hp0).mpr
      have h1 : k / p * p ≤ k := Nat.div_mul_le_self k p
      have h2 : 4 * b / p * p ≤ 4 * b := Nat.div_mul_le_self (4 * b) p
      rw [Nat.add_mul]
      clear * - h1 h2
      omega
    have hgsF_le : gsF.length ≤ (k + 4 * b) / p + 20 * 2 ^ r := by
      clear * - hgs3 hl4 hBhi_2p hl5 hBhi_mul hl6' hBb_mul hl7 hl8 hl9 hl10 hl11 hlF h2r_half h2r_ge_dt hdiv_add
      omega
    exact lupanov_size_bound d k t b r p gsF.length hd (by clear * - ht_const; omega) hp_ge2
      (by dsimp only [p]; clear * -; omega) h4b hp_big h2r_small hgsF_le
  refine ⟨⟨gsF, 0⟩, hVF.1, hVF.2, hlen_tot, ⟨wX, hwXF⟩, ⟨wY, hwYF⟩, ?_, ?_⟩
  · funext a
    exact (evalWire_extends t hE11F wX (lt_of_lt_of_le hwX10 (Nat.add_le_add_left hE1011.le_length _)) a).trans
      (hX_exact a)
  · funext a
    exact hevYF a

theorem main_aux (d : Nat) (hd : 1 ≤ d) :
    ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2 ^ (t - 1) < k → k ≤ 2 ^ t →
      let s := 3 * k / (2 * t)
      let b := (8 * d - 1) * k / (64 * d)
      let names : Finset (Fin k → Bool) := Finset.univ
      let localPair := fun (R : (Fin k → Bool) → (Fin k → Bool) → Prop) =>
        ∀ x, ∃ (base : Fin k → Bool) (q : Nat) (ed : Fin q → Finset (Fin k)),
          q ≤ (k + 1) / 2 ∧ (∀ i, (ed i).card ≤ 2) ∧
          (∀ i j, i ≠ j → Disjoint (ed i) (ed j)) ∧
          ∀ y, R x y → ∃ on : Fin q → Bool, ∀ a,
            y a = Bool.xor (base a) (decide (∃ i, on i = true ∧ a ∈ ed i))
      ∃ S : (Fin k → Bool) → (Fin k → Bool) → Prop,
        (∀ x y, S x y → ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ s ∧
          ∃ i j : Fin (t + 2 + C.size),
            (fun a : Fin k => (C.wires (rawInput t a)).getD i.val false) = x ∧
            (fun a : Fin k => (C.wires (rawInput t a)).getD j.val false) = y) ∧
        (∀ f : Fin k → Bool,
          (names.filter (fun y => S f y)).card = 2 ^ (4 * b) ∧
          (names.filter (fun x => S x f)).card = 2 ^ (4 * b) ∧
          (names.filter (fun x => S x (fun a => Bool.xor (x a) (f a)))).card = 2 ^ (4 * b)) ∧
        RepSizeAtMost (fun x y : Fin (2 ^ k) => decide (S (bitsOf x) (bitsOf y))) (2 * 2 ^ k - 1) ∧
        ∀ R, localPair R → ∀ x, (names.filter (fun y => S x y ∧ R x y)).card ≤ 2 ^ ((k + 1) / 3) := by
  refine ⟨2 ^ ((1024 * d) ^ 3), ?_⟩
  intro k t hk_big hk_gt hk_le
  have ht_big : (1024 * d) ^ 3 ≤ t := by
    have hpow : 2 ^ ((1024 * d) ^ 3) ≤ 2 ^ t := le_trans hk_big hk_le
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  have hk_ge3 : 3 ≤ k := by
    have h1 : 3 ≤ (1024 * d) ^ 3 := by
      have : 1024 ≤ 1024 * d := Nat.le_mul_of_pos_right 1024 hd
      calc 3 ≤ 1024 ^ 3 := by norm_num
        _ ≤ (1024 * d) ^ 3 := Nat.pow_le_pow_left this 3
    have h2 : 8 ≤ 2 ^ ((1024 * d) ^ 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ ((1024 * d) ^ 3) := Nat.pow_le_pow_right (by omega) h1
    omega
  set b := (8 * d - 1) * k / (64 * d)
  have hb8 : 8 * b ≤ k := by
    have h1 : 64 * d * b ≤ (8 * d - 1) * k := Nat.mul_div_le _ _
    have h2 : (8 * d - 1) * k ≤ 8 * d * k := Nat.mul_le_mul_right k (by omega)
    have h3 : (8 * d) * (8 * b) = 64 * d * b := by ring
    exact Nat.le_of_mul_le_mul_left (by rw [h3]; exact le_trans h1 h2) (by omega)
  refine ⟨Srel k b hb8, ?_, ?_, ?_, ?_⟩
  · intro x y hS
    exact lupanov_joined d k t hd ht_big hk_gt hk_le x y hS
  · intro f
    exact degree_counts k b hk_ge3 hb8 f
  · exact rep_size_bound k b hk_ge3 hb8
  · intro R hR x
    exact localPair_bound k b hb8 R hR x

end

end PEqualNP.Outside.L_lib_1703_aux

theorem PEqualNP.Outside.L_lib_1703 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : Nat, 1 ≤ d → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let s := 3*k/(2*t)
  let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
  let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
  let atWire := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (i : Fin (t+2+C.size))
      (a : Fin k) => (C.wires (raw a)).getD i.val false
  let joined := fun (f g : Fin k → Bool) =>
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size ≤ s ∧
      ∃ i j, atWire C i = f ∧ atWire C j = g
  let b := (8*d-1)*k/(64*d)
  let names : Finset (Fin k → Bool) := Finset.univ
  let bits := fun (x : Fin (2^k)) (i : Fin k) => x.val.testBit i.val
  let localPair := fun (R : (Fin k → Bool) → (Fin k → Bool) → Prop) =>
    ∀ x, ∃ (base : Fin k → Bool) (q : Nat) (ed : Fin q → Finset (Fin k)),
      q ≤ (k+1)/2 ∧ (∀ i, (ed i).card ≤ 2) ∧
      (∀ i j, i ≠ j → Disjoint (ed i) (ed j)) ∧
      ∀ y, R x y → ∃ on : Fin q → Bool, ∀ a,
        y a = Bool.xor (base a) (decide (∃ i, on i = true ∧ a ∈ ed i))
  ∃ S : (Fin k → Bool) → (Fin k → Bool) → Prop,
    (∀ x y, S x y → joined x y) ∧
    (∀ f : Fin k → Bool,
      (names.filter (fun y => S f y)).card = 2^(4*b) ∧
      (names.filter (fun x => S x f)).card = 2^(4*b) ∧
      (names.filter (fun x => S x (fun a => Bool.xor (x a) (f a)))).card = 2^(4*b)) ∧
    PEqualNP.Represents.RepSizeAtMost
      (fun x y : Fin (2^k) => decide (S (bits x) (bits y))) (2*2^k-1) ∧
    ∀ R, localPair R → ∀ x, (names.filter (fun y => S x y ∧ R x y)).card ≤ 2^((k+1)/3) := by
  intro d hd
  rcases PEqualNP.Outside.L_lib_1703_aux.main_aux d hd with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro k t hk_big hk_gt hk_le s raw legal atWire joined b names bits localPair
  rcases hK k t hk_big hk_gt hk_le with ⟨S, h1, h2, h3, h4⟩
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro x y hS
    rcases h1 x y hS with ⟨C, hfan, hrb, hsz, i, j, hi, hj⟩
    exact ⟨C, ⟨hfan, hrb⟩, hsz, i, j, hi, hj⟩
  · intro f
    rcases h2 f with ⟨hc1, hc2, hc3⟩
    refine ⟨?_, ?_, ?_⟩
    · convert hc1 using 2; ext y; simp [names]
    · convert hc2 using 2; ext x; simp [names]
    · convert hc3 using 2; ext x; simp [names]
  · convert h3 using 1
    funext x y
    apply decide_eq_decide.mpr
    rfl
  · intro R hR x
    have hR' : ∀ x, ∃ (base : Fin k → Bool) (q : Nat) (ed : Fin q → Finset (Fin k)),
        q ≤ (k + 1) / 2 ∧ (∀ i, (ed i).card ≤ 2) ∧
        (∀ i j, i ≠ j → Disjoint (ed i) (ed j)) ∧
        ∀ y, R x y → ∃ on : Fin q → Bool, ∀ a,
          y a = Bool.xor (base a) (decide (∃ i, on i = true ∧ a ∈ ed i)) := by
      intro x0
      rcases hR x0 with ⟨base, q, ed, hq, hed, hdisj, hRy⟩
      refine ⟨base, q, ed, hq, hed, hdisj, fun y hy => ?_⟩
      rcases hRy y hy with ⟨on, hon⟩
      refine ⟨on, fun a => ?_⟩
      rw [hon a]
      congr 1
      exact decide_eq_decide.mpr Iff.rfl
    have hb := h4 R hR' x
    convert hb using 2
    ext y
    simp [names]
