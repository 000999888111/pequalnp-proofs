import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2359

def zz (x : Fin 3) : ℤ := (x.val : ℤ) - 1

def lab : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]

def cp0 : Fin 5 → Bool := ![true, true, true, true, false]

def cl (i : Fin 4) (c b : Bool) : Fin 5 :=
  if i.val = 0 then (if b then 1 else 0)
  else if i.val = 1 then (if b then 2 else 1)
  else if i.val = 2 then (if b then 3 else 2)
  else if c then (if b then 0 else 3)
  else (if b then 4 else 2)

def Dm (x y : Fin 5) : Fin 4 :=
  if x = y then 0 else if x.val < 4 ∧ y.val < 4 then 1
  else if x.val + y.val = 5 ∧ (x.val = 1 ∨ y.val = 1) then 1 else 3

theorem Dm_diag (x : Fin 5) : (Dm x x).val = 0 := by simp [Dm]

def Hc (a b c d : Fin 3) : Fin 5 → ℤ :=
  ![0, zz a, zz a + zz b, zz a + zz b + zz c, zz a + zz b + zz d]

def CC (dx dy : Fin 3) (i : Fin 4) (ci : Bool) (j : Fin 4) (cj : Bool) : ℤ :=
  min (min (((Dm (cl i ci false) (cl j cj false)).val : ℤ) + 0 - 0)
           (((Dm (cl i ci false) (cl j cj true)).val : ℤ) + 0 - zz dy))
      (min (((Dm (cl i ci true) (cl j cj false)).val : ℤ) + zz dx - 0)
           (((Dm (cl i ci true) (cl j cj true)).val : ℤ) + zz dx - zz dy))

def Cc (a b c d : Fin 3) (i j : Fin 5) : ℤ :=
  CC (![a, b, c, d] (lab i)) (![a, b, c, d] (lab j)) (lab i) (cp0 i) (lab j) (cp0 j)

theorem F1 : ∀ a b c d : Fin 3, zz a + zz b + zz c + zz d = 0 →
    max 0 (zz a) + max 0 (zz b) + max 0 (zz c) + max 0 (zz d) ≤ 1 →
    ∀ x y : Fin 5, Hc a b c d y - Hc a b c d x ≤ ((Dm x y).val : ℤ) := by
  decide +kernel

theorem F2 : ∀ a b c d : Fin 3, zz a + zz b + zz c + zz d = 0 →
    ∀ i : Fin 4, ∀ cb : Bool,
      Hc a b c d (cl i cb true) - Hc a b c d (cl i cb false) = zz (![a, b, c, d] i) := by
  decide +kernel

theorem F3 : ∀ a b c d : Fin 3, ¬ (zz a + zz b + zz c + zz d = 0 ∧
    max 0 (zz a) + max 0 (zz b) + max 0 (zz c) + max 0 (zz d) ≤ 1) →
    (∃ i j : Fin 5, i ≠ j ∧ Cc a b c d i j + Cc a b c d j i < 0) ∨
    (∃ i j l : Fin 5, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      Cc a b c d i j + Cc a b c d j l + Cc a b c d l i < 0) ∨
    (Cc a b c d 0 1 + Cc a b c d 1 2 + Cc a b c d 2 3 + Cc a b c d 3 0 < 0) ∨
    (Cc a b c d 0 3 + Cc a b c d 3 2 + Cc a b c d 2 1 + Cc a b c d 1 0 < 0) := by
  decide +kernel

theorem key_inj : ∀ i j : Fin 5, (lab i, cp0 i) = (lab j, cp0 j) → i = j := by
  decide

theorem CC_bound (H : Fin 5 → ℤ) (hD : ∀ x y, H y - H x ≤ ((Dm x y).val : ℤ))
    (dx dy : Fin 3) (i : Fin 4) (ci : Bool) (j : Fin 4) (cj : Bool)
    (hi : H (cl i ci true) - H (cl i ci false) = zz dx)
    (hj : H (cl j cj true) - H (cl j cj false) = zz dy) :
    H (cl j cj false) - H (cl i ci false) ≤ CC dx dy i ci j cj := by
  unfold CC
  have h1 := hD (cl i ci false) (cl j cj false)
  have h2 := hD (cl i ci false) (cl j cj true)
  have h3 := hD (cl i ci true) (cl j cj false)
  have h4 := hD (cl i ci true) (cl j cj true)
  simp only [le_min_iff]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem perm_nonneg {α : Type*} [Fintype α] (c : α → α → ℤ) (φ : α → ℤ)
    (h : ∀ a b, φ b - φ a ≤ c a b) (σ : α ≃ α) : 0 ≤ ∑ a, c a (σ a) := by
  have h1 : ∑ a, (φ (σ a) - φ a) ≤ ∑ a, c a (σ a) :=
    Finset.sum_le_sum (fun a _ => h a (σ a))
  have h2 : ∑ a, (φ (σ a) - φ a) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ φ, sub_self]
  linarith

theorem sum_le_supp {α : Type*} [Fintype α] [DecidableEq α] (c : α → α → ℤ)
    (hc : ∀ o, c o o ≤ 0) (σ : α ≃ α) (S : Finset α) (hS : ∀ o, o ∉ S → σ o = o) :
    ∑ o, c o (σ o) ≤ ∑ o ∈ S, c o (σ o) := by
  rw [← Finset.sum_add_sum_compl S (fun o => c o (σ o))]
  have : ∑ o ∈ Sᶜ, c o (σ o) ≤ 0 :=
    Finset.sum_nonpos (fun o ho => by rw [hS o (Finset.mem_compl.1 ho)]; exact hc o)
  linarith

theorem neg2 {α : Type*} [Fintype α] [DecidableEq α] (c : α → α → ℤ)
    (hc : ∀ o, c o o ≤ 0) (a b : α) (hab : a ≠ b) (h : c a b + c b a < 0) :
    ∃ σ : α ≃ α, ∑ o, c o (σ o) < 0 := by
  refine ⟨Equiv.swap a b, lt_of_le_of_lt (sum_le_supp c hc _ {a, b} ?_) ?_⟩
  · intro o ho
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
    exact Equiv.swap_apply_of_ne_of_ne ho.1 ho.2
  · rw [Finset.sum_pair hab, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact h

theorem neg3 {α : Type*} [Fintype α] [DecidableEq α] (c : α → α → ℤ)
    (hc : ∀ o, c o o ≤ 0) (a b d : α) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (h : c a b + c b d + c d a < 0) :
    ∃ σ : α ≃ α, ∑ o, c o (σ o) < 0 := by
  have e1 : ((Equiv.swap b d).trans (Equiv.swap a b)) a = b := by
    simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hab had, Equiv.swap_apply_left]
  have e2 : ((Equiv.swap b d).trans (Equiv.swap a b)) b = d := by
    simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd)]
  have e3 : ((Equiv.swap b d).trans (Equiv.swap a b)) d = a := by
    simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  refine ⟨(Equiv.swap b d).trans (Equiv.swap a b),
    lt_of_le_of_lt (sum_le_supp c hc _ {a, b, d} ?_) ?_⟩
  · intro o ho
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
    simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne ho.2.1 ho.2.2, Equiv.swap_apply_of_ne_of_ne ho.1 ho.2.1]
  · have hn : a ∉ ({b, d} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, had⟩
    rw [Finset.sum_insert hn, Finset.sum_pair hbd, e1, e2, e3]
    linarith

theorem neg4 {α : Type*} [Fintype α] [DecidableEq α] (c : α → α → ℤ)
    (hc : ∀ o, c o o ≤ 0) (a b d e : α) (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e)
    (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e)
    (h : c a b + c b d + c d e + c e a < 0) :
    ∃ σ : α ≃ α, ∑ o, c o (σ o) < 0 := by
  let σ := (Equiv.swap d e).trans ((Equiv.swap b d).trans (Equiv.swap a b))
  have e1 : σ a = b := by
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne had hae, Equiv.swap_apply_of_ne_of_ne hab had,
      Equiv.swap_apply_left]
  have e2 : σ b = d := by
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hbd hbe, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd)]
  have e3 : σ d = e := by
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hbe) (Ne.symm hde),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hae) (Ne.symm hbe)]
  have e4 : σ e = a := by
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
  refine ⟨σ, lt_of_le_of_lt (sum_le_supp c hc _ {a, b, d, e} ?_) ?_⟩
  · intro o ho
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
    simp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne ho.2.2.1 ho.2.2.2,
      Equiv.swap_apply_of_ne_of_ne ho.2.1 ho.2.2.1, Equiv.swap_apply_of_ne_of_ne ho.1 ho.2.1]
  · have hn1 : a ∉ ({b, d, e} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, had, hae⟩
    have hn2 : b ∉ ({d, e} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbd, hbe⟩
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_pair hde, e1, e2, e3, e4]
    linarith

def key {m : Fin 4 → ℕ} (o : (i : Fin 4) × Fin (m i)) : Fin 4 × Bool :=
  (o.1, decide (o.2.val = 0))

def tb {m : Fin 4 → ℕ} (u v : ((i : Fin 4) × Fin (m i)) × Bool) : Fin 4 :=
  Dm (cl (key u.1).1 (key u.1).2 u.2) (cl (key v.1).1 (key v.1).2 v.2)

def eO (m : Fin 4 → ℕ) (h0 : ∀ i, 0 < m i) (h3 : 1 < m 3) (i : Fin 5) :
    (i : Fin 4) × Fin (m i) :=
  if h : i.val < 4 then ⟨⟨i.val, h⟩, ⟨0, h0 _⟩⟩ else ⟨3, ⟨1, h3⟩⟩

theorem key_eO (m : Fin 4 → ℕ) (h0 : ∀ i, 0 < m i) (h3 : 1 < m 3) (i : Fin 5) :
    key (eO m h0 h3 i) = (lab i, cp0 i) := by
  fin_cases i <;> rfl

theorem eO_ne (m : Fin 4 → ℕ) (h0 : ∀ i, 0 < m i) (h3 : 1 < m 3) (i j : Fin 5)
    (hij : i ≠ j) : eO m h0 h3 i ≠ eO m h0 h3 j := by
  intro h
  apply hij
  apply key_inj
  rw [← key_eO m h0 h3 i, ← key_eO m h0 h3 j, h]

theorem test2_gen (m : Fin 4 → ℕ) (h0 : ∀ i, 0 < m i) (h3 : 1 < m 3) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let O := (i : Fin 4) × Fin (m i)
    let E := O × Bool
    ∃ table : E → E → Fin 4,
    (∀ u, (table u u).val = 0) ∧ ∀ digits : Fin 4 → Fin 3,
      let z := fun i : Fin 4 => ((digits i).val : ℤ) - 1
      let off := fun (o : O) (bit : Bool) => if bit then z o.1 else 0
      let w := fun (o next : O) (bit side : Bool) =>
        ((table (o,bit) (next,side)).val : ℤ) + off o bit - off next side
      let cost := fun o next => min (min (w o next false false) (w o next false true))
                                  (min (w o next true false) (w o next true true))
      ((∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ ((2 : ℕ) : ℤ)-1) ↔
        ∀ perm : O ≃ O, 0 ≤ ∑ o, cost o (perm o)) := by
  intro O E
  refine ⟨tb, fun u => Dm_diag _, ?_⟩
  intro digits z off w cost
  have hd : ∀ i, digits i = ![digits 0, digits 1, digits 2, digits 3] i := by
    intro i; fin_cases i <;> rfl
  have hoff : ∀ (o : O) (b : Bool), off o b = cond b (z o.1) 0 := by
    intro o b; cases b <;> simp only [off] <;> simp
  have hcost : ∀ o n : O, cost o n =
      CC (digits (key o).1) (digits (key n).1) (key o).1 (key o).2 (key n).1 (key n).2 := by
    intro o n
    simp only [cost, w, hoff, Bool.cond_false, Bool.cond_true]
    rfl
  have hcd : ∀ o, cost o o ≤ 0 := by
    intro o
    rw [hcost]
    unfold CC
    refine min_le_of_left_le (min_le_of_left_le ?_)
    simp [Dm_diag]
  have hce : ∀ i j : Fin 5, cost (eO m h0 h3 i) (eO m h0 h3 j) =
      Cc (digits 0) (digits 1) (digits 2) (digits 3) i j := by
    intro i j
    rw [hcost, key_eO, key_eO]
    show CC (digits (lab i)) (digits (lab j)) (lab i) (cp0 i) (lab j) (cp0 j) = _
    rw [hd (lab i), hd (lab j)]
    rfl
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  change (zz (digits 0) + zz (digits 1) + zz (digits 2) + zz (digits 3) = 0 ∧
    max 0 (zz (digits 0)) + max 0 (zz (digits 1)) + max 0 (zz (digits 2)) +
      max 0 (zz (digits 3)) ≤ 1) ↔ _
  constructor
  · rintro ⟨hs, hp⟩ perm
    have hF1 := F1 _ _ _ _ hs hp
    have hF2 := F2 _ _ _ _ hs
    have hz : ∀ o : O, Hc (digits 0) (digits 1) (digits 2) (digits 3) (cl (key o).1 (key o).2 true)
        - Hc (digits 0) (digits 1) (digits 2) (digits 3) (cl (key o).1 (key o).2 false)
        = zz (digits (key o).1) := by
      intro o; rw [hF2, ← hd]
    refine perm_nonneg cost
      (fun o => Hc (digits 0) (digits 1) (digits 2) (digits 3) (cl (key o).1 (key o).2 false))
      (fun o n => ?_) perm
    rw [hcost]
    exact CC_bound _ hF1 _ _ _ _ _ _ (hz o) (hz n)
  · intro hall
    by_contra hng
    have hne : ∀ i j : Fin 5, i ≠ j → eO m h0 h3 i ≠ eO m h0 h3 j := eO_ne m h0 h3
    rcases F3 _ _ _ _ hng with ⟨i, j, hij, h⟩ | ⟨i, j, l, hij, hil, hjl, h⟩ | h | h
    · obtain ⟨σ, hσ⟩ := neg2 cost hcd _ _ (hne i j hij) (by rw [hce, hce]; exact h)
      exact absurd (hall σ) (not_le.2 hσ)
    · obtain ⟨σ, hσ⟩ := neg3 cost hcd _ _ _ (hne i j hij) (hne i l hil) (hne j l hjl)
        (by rw [hce, hce, hce]; exact h)
      exact absurd (hall σ) (not_le.2 hσ)
    · obtain ⟨σ, hσ⟩ := neg4 cost hcd (eO m h0 h3 0) (eO m h0 h3 1) (eO m h0 h3 2)
        (eO m h0 h3 3) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
        (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
        (by rw [hce, hce, hce, hce]; exact h)
      exact absurd (hall σ) (not_le.2 hσ)
    · obtain ⟨σ, hσ⟩ := neg4 cost hcd (eO m h0 h3 0) (eO m h0 h3 3) (eO m h0 h3 2)
        (eO m h0 h3 1) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
        (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
        (by rw [hce, hce, hce, hce]; exact h)
      exact absurd (hall σ) (not_le.2 hσ)

theorem ite12_pos (p : Prop) (inst : Decidable p) : 0 < @ite ℕ p inst 1 2 := by
  split <;> omega

theorem test2 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let test := fun t : ℕ =>
  let I := Fin (2*t)
  let mult := fun i : I => if i.val < 3 then 1 else 2
  let O := (i : I) × Fin (mult i)
  let E := O × Bool
  ∃ table : E → E → Fin (4*t-4),
    (∀ u, (table u u).val = 0) ∧ ∀ digits : I → Fin 3,
      let z := fun i : I => ((digits i).val : ℤ) - 1
      let off := fun (o : O) (bit : Bool) => if bit then z o.1 else 0
      let w := fun (o next : O) (bit side : Bool) =>
        ((table (o,bit) (next,side)).val : ℤ) + off o bit - off next side
      let cost := fun o next => min (min (w o next false false) (w o next false true))
                                  (min (w o next true false) (w o next true true))
      ((∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (t : ℤ)-1) ↔
        ∀ perm : O ≃ O, 0 ≤ ∑ o, cost o (perm o)
test 2) := by
  intro test
  exact test2_gen (fun i : Fin 4 => @ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2)
    (fun i => ite12_pos _ _) (by rw [if_neg (by decide)]; decide)

section DC
variable {Q A : Type} (tl hd : A → Q) (wt : A → ℤ)

def PFT : Q → Q → List A → Prop
  | q, q0, [] => q = q0
  | q, q0, a :: p => hd a = q ∧ PFT (tl a) q0 p

def wsum (l : List A) : ℤ := (l.map wt).sum

lemma wsum_cons (a : A) (l : List A) : wsum wt (a :: l) = wt a + wsum wt l := by
  simp [wsum]

lemma wsum_append (l1 l2 : List A) : wsum wt (l1 ++ l2) = wsum wt l1 + wsum wt l2 := by
  simp [wsum]

lemma pft_append (l1 l2 : List A) : ∀ q q0 : Q,
    PFT tl hd q q0 (l1 ++ l2) ↔ ∃ m, PFT tl hd q m l1 ∧ PFT tl hd m q0 l2 := by
  induction l1 with
  | nil =>
    intro q q0
    constructor
    · intro h; exact ⟨q, rfl, h⟩
    · rintro ⟨m, hm, h⟩
      have : q = m := hm
      subst this; exact h
  | cons a l ih =>
    intro q q0
    show (hd a = q ∧ PFT tl hd (tl a) q0 (l ++ l2)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h1, m, h2, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨h1, m, h2, h3⟩

lemma pft_wsum (κ : Q → ℤ) (hκ : ∀ a, κ (hd a) - κ (tl a) ≤ wt a) :
    ∀ (p : List A) (q q0 : Q), PFT tl hd q q0 p → κ q - κ q0 ≤ wsum wt p := by
  intro p
  induction p with
  | nil =>
    intro q q0 h
    have : q = q0 := h
    subst this; simp [wsum]
  | cons a l ih =>
    intro q q0 h
    obtain ⟨h1, h2⟩ := h
    have := ih _ _ h2
    have := hκ a
    rw [wsum_cons]; subst h1; linarith

def IsCyc (c : List A) : Prop := c ≠ [] ∧ ∃ q, PFT tl hd q q c ∧ (c.map tl).Nodup

def SP (q : Q) (p : List A) : Prop := (∃ q0, PFT tl hd q q0 p) ∧ (q :: p.map tl).Nodup

theorem dc_feasible [Fintype A] (hc : ∀ c, IsCyc tl hd c → 0 ≤ wsum wt c) :
    ∃ κ : Q → ℤ, ∀ a, κ (hd a) - κ (tl a) ≤ wt a := by
  classical
  let S : Q → Finset ℤ := fun q =>
    ((Finset.univ : Finset {l : List A // l.Nodup}).filter (fun l => SP tl hd q l.1)).image
      (fun l => wsum wt l.1)
  have hne : ∀ q, (S q).Nonempty := by
    intro q
    refine ⟨wsum wt [], Finset.mem_image.2 ⟨⟨[], List.nodup_nil⟩, ?_, rfl⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨q, rfl⟩, by simp⟩
  let κ : Q → ℤ := fun q => (S q).min' (hne q)
  have hle : ∀ q p, SP tl hd q p → κ q ≤ wsum wt p := by
    intro q p hp
    apply Finset.min'_le
    have hnd : p.Nodup := List.Nodup.of_map tl (List.nodup_cons.1 hp.2).2
    exact Finset.mem_image.2 ⟨⟨p, hnd⟩, by simpa using hp, rfl⟩
  have hex : ∀ q, ∃ p, SP tl hd q p ∧ wsum wt p = κ q := by
    intro q
    have := Finset.min'_mem (S q) (hne q)
    obtain ⟨l, hl, he⟩ := Finset.mem_image.1 this
    exact ⟨l.1, by simpa using hl, he⟩
  refine ⟨κ, fun a => ?_⟩
  obtain ⟨p, ⟨⟨q0, hp⟩, hnd⟩, hw⟩ := hex (tl a)
  by_cases hm : hd a ∈ tl a :: p.map tl
  · rcases List.mem_cons.1 hm with h | h
    ·
      have hcyc : IsCyc tl hd [a] := by
        refine ⟨by simp, hd a, ?_, by simp⟩
        exact ⟨rfl, h.symm⟩
      have := hc _ hcyc
      rw [wsum_cons] at this
      simp [wsum] at this
      rw [h]; linarith
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
      obtain ⟨m, hs, hxt⟩ := (pft_append tl hd s (x :: t) _ _).1 hp
      obtain ⟨hxm, ht⟩ := hxt
      have hnd' : (tl a :: (s.map tl ++ tl x :: t.map tl)).Nodup := by simpa using hnd
      have hcyc : IsCyc tl hd (a :: (s ++ [x])) := by
        refine ⟨by simp, hd a, ?_, ?_⟩
        · refine ⟨rfl, (pft_append tl hd s [x] _ _).2 ⟨m, hs, hxm, ?_⟩⟩
          exact hxe
        · have hsub : (tl a :: (s.map tl ++ [tl x])).Sublist
              (tl a :: (s.map tl ++ tl x :: t.map tl)) := by
            apply List.Sublist.cons_cons
            apply List.Sublist.append_left
            simp
          have := hnd'.sublist hsub
          simpa using this
      have h1 := hc _ hcyc
      have hsp : SP tl hd (hd a) t := by
        refine ⟨⟨q0, by rw [← hxe]; exact ht⟩, ?_⟩
        have hsub : (tl x :: t.map tl).Sublist (tl a :: (s.map tl ++ tl x :: t.map tl)) := by
          apply List.Sublist.cons
          exact List.sublist_append_right _ _
        rw [← hxe]; exact hnd'.sublist hsub
      have h2 := hle _ _ hsp
      have hx1 : wsum wt [x] = wt x := by simp [wsum]
      rw [wsum_cons, wsum_append, hx1] at h1
      rw [wsum_append, wsum_cons] at hw
      linarith
  · have hsp : SP tl hd (hd a) (a :: p) := by
      refine ⟨⟨q0, rfl, hp⟩, ?_⟩
      rw [List.map_cons]; exact List.nodup_cons.2 ⟨hm, hnd⟩
    have := hle _ _ hsp
    rw [wsum_cons] at this
    linarith

theorem dc_cycle [Fintype A] (hinf : ¬ ∃ κ : Q → ℤ, ∀ a, κ (hd a) - κ (tl a) ≤ wt a) :
    ∃ c, IsCyc tl hd c ∧ wsum wt c < 0 := by
  by_contra h
  exact hinf (dc_feasible tl hd wt (fun c hc => by
    by_contra h'
    exact h ⟨c, hc, lt_of_not_ge h'⟩))

lemma pft_perm : ∀ (l : List A) (q q0 : Q), PFT tl hd q q0 l →
    (q0 :: l.map hd).Perm (q :: l.map tl) := by
  intro l
  induction l with
  | nil => intro q q0 h; have : q = q0 := h; subst this; exact List.Perm.refl _
  | cons a p ih =>
    intro q q0 h
    obtain ⟨h1, h2⟩ := h
    have := ih _ _ h2
    simp only [List.map_cons]
    subst h1
    exact (List.Perm.swap _ _ _).symm.trans (List.Perm.cons _ this)

lemma cyc_perm (c : List A) (hc : IsCyc tl hd c) : (c.map hd).Perm (c.map tl) := by
  obtain ⟨_, q, hq, _⟩ := hc
  exact (List.perm_cons q).1 (pft_perm tl hd c q q hq)

end DC

theorem cyc_to_perm {α : Type} [Fintype α] (c : α → α → ℤ) (hc : ∀ o, c o o ≤ 0)
    (cyc : List (α × α)) (hcyc : IsCyc Prod.fst Prod.snd cyc) :
    ∃ σ : α ≃ α, ∑ o, c o (σ o) ≤ wsum (fun a : α × α => c a.1 a.2) cyc := by
  classical
  have hperm := cyc_perm Prod.fst Prod.snd cyc hcyc
  obtain ⟨hne, q, hq, hnd⟩ := hcyc
  have hndh : (cyc.map Prod.snd).Nodup := hperm.nodup_iff.2 hnd
  let f : α → α := fun o => if h : ∃ a ∈ cyc, a.1 = o then (Classical.choose h).2 else o
  have hf_in : ∀ a ∈ cyc, f a.1 = a.2 := by
    intro a ha
    have h : ∃ a' ∈ cyc, a'.1 = a.1 := ⟨a, ha, rfl⟩
    have hs := Classical.choose_spec h
    have he : Classical.choose h = a := List.inj_on_of_nodup_map hnd hs.1 ha hs.2
    simp only [f, dif_pos h, he]
  have hf_out : ∀ o, (¬ ∃ a ∈ cyc, a.1 = o) → f o = o := by
    intro o h; simp only [f, dif_neg h]
  have hhead : ∀ a ∈ cyc, ∃ a' ∈ cyc, a'.1 = a.2 := by
    intro a ha
    have : a.2 ∈ cyc.map Prod.fst := hperm.mem_iff.1 (List.mem_map.2 ⟨a, ha, rfl⟩)
    obtain ⟨a', ha', he⟩ := List.mem_map.1 this
    exact ⟨a', ha', he⟩
  have hinj : Function.Injective f := by
    intro o1 o2 he
    by_cases h1 : ∃ a ∈ cyc, a.1 = o1 <;> by_cases h2 : ∃ a ∈ cyc, a.1 = o2
    · obtain ⟨a1, ha1, rfl⟩ := h1
      obtain ⟨a2, ha2, rfl⟩ := h2
      rw [hf_in a1 ha1, hf_in a2 ha2] at he
      rw [List.inj_on_of_nodup_map hndh ha1 ha2 he]
    · obtain ⟨a1, ha1, rfl⟩ := h1
      rw [hf_in a1 ha1, hf_out _ h2] at he
      exfalso; apply h2
      obtain ⟨a', ha', he'⟩ := hhead a1 ha1
      exact ⟨a', ha', he'.trans he⟩
    · obtain ⟨a2, ha2, rfl⟩ := h2
      rw [hf_in a2 ha2, hf_out _ h1] at he
      exfalso; apply h1
      obtain ⟨a', ha', he'⟩ := hhead a2 ha2
      exact ⟨a', ha', he'.trans he.symm⟩
    · rw [hf_out _ h1, hf_out _ h2] at he; exact he
  let σ : α ≃ α := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hσ : ∀ o, σ o = f o := fun o => rfl
  refine ⟨σ, le_trans (sum_le_supp c hc σ ((cyc.map Prod.fst).toFinset) (fun o ho => ?_)) ?_⟩
  · rw [hσ]; apply hf_out
    rintro ⟨a, ha, rfl⟩
    exact ho (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩))
  · rw [List.sum_toFinset _ hnd, List.map_map]
    unfold wsum
    apply le_of_eq
    congr 1
    apply List.map_congr_left
    intro a ha
    simp only [Function.comp, hσ, hf_in a ha]

theorem perm_iff_pot {α : Type} [Fintype α] (c : α → α → ℤ) (hc : ∀ o, c o o ≤ 0) :
    (∀ σ : α ≃ α, 0 ≤ ∑ o, c o (σ o)) ↔ ∃ φ : α → ℤ, ∀ a b, φ b - φ a ≤ c a b := by
  constructor
  · intro h
    obtain ⟨κ, hκ⟩ := dc_feasible (Q := α) (A := α × α) Prod.fst Prod.snd
      (fun a => c a.1 a.2) (fun cyc hcyc => by
        obtain ⟨σ, hσ⟩ := cyc_to_perm c hc cyc hcyc
        exact le_trans (h σ) hσ)
    exact ⟨κ, fun a b => hκ (a, b)⟩
  · rintro ⟨φ, hφ⟩ σ
    exact perm_nonneg c φ hφ σ

section bDC
variable {Q A : Type} (tl hd : A → Q) (wt : A → ℤ)

def bPFT : Q → Q → List A → Prop
  | q, q0, [] => q = q0
  | q, q0, a :: p => hd a = q ∧ bPFT (tl a) q0 p

def bwsum (l : List A) : ℤ := (l.map wt).sum

lemma bwsum_cons (a : A) (l : List A) : bwsum wt (a :: l) = wt a + bwsum wt l := by
  simp [bwsum]

lemma bwsum_append (l1 l2 : List A) : bwsum wt (l1 ++ l2) = bwsum wt l1 + bwsum wt l2 := by
  simp [bwsum]

lemma bpft_append (l1 l2 : List A) : ∀ q q0 : Q,
    bPFT tl hd q q0 (l1 ++ l2) ↔ ∃ m, bPFT tl hd q m l1 ∧ bPFT tl hd m q0 l2 := by
  induction l1 with
  | nil =>
    intro q q0
    constructor
    · intro h; exact ⟨q, rfl, h⟩
    · rintro ⟨m, hm, h⟩
      have : q = m := hm
      subst this; exact h
  | cons a l ih =>
    intro q q0
    show (hd a = q ∧ bPFT tl hd (tl a) q0 (l ++ l2)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h1, m, h2, h3⟩; exact ⟨m, ⟨h1, h2⟩, h3⟩
    · rintro ⟨m, ⟨h1, h2⟩, h3⟩; exact ⟨h1, m, h2, h3⟩

lemma bpft_wsum (κ : Q → ℤ) (hκ : ∀ a, κ (hd a) - κ (tl a) ≤ wt a) :
    ∀ (p : List A) (q q0 : Q), bPFT tl hd q q0 p → κ q - κ q0 ≤ bwsum wt p := by
  intro p
  induction p with
  | nil =>
    intro q q0 h
    have : q = q0 := h
    subst this; simp [bwsum]
  | cons a l ih =>
    intro q q0 h
    obtain ⟨h1, h2⟩ := h
    have := ih _ _ h2
    have := hκ a
    rw [bwsum_cons]; subst h1; linarith

def bIsCyc (c : List A) : Prop := c ≠ [] ∧ ∃ q, bPFT tl hd q q c ∧ (c.map tl).Nodup

def bSP (q : Q) (p : List A) : Prop := (∃ q0, bPFT tl hd q q0 p) ∧ (q :: p.map tl).Nodup

theorem bdc_feasible [Fintype A] (hc : ∀ c, bIsCyc tl hd c → 0 ≤ bwsum wt c) :
    ∃ κ : Q → ℤ, ∀ a, κ (hd a) - κ (tl a) ≤ wt a := by
  classical
  let S : Q → Finset ℤ := fun q =>
    ((Finset.univ : Finset {l : List A // l.Nodup}).filter (fun l => bSP tl hd q l.1)).image
      (fun l => bwsum wt l.1)
  have hne : ∀ q, (S q).Nonempty := by
    intro q
    refine ⟨bwsum wt [], Finset.mem_image.2 ⟨⟨[], List.nodup_nil⟩, ?_, rfl⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨q, rfl⟩, by simp⟩
  let κ : Q → ℤ := fun q => (S q).min' (hne q)
  have hle : ∀ q p, bSP tl hd q p → κ q ≤ bwsum wt p := by
    intro q p hp
    apply Finset.min'_le
    have hnd : p.Nodup := List.Nodup.of_map tl (List.nodup_cons.1 hp.2).2
    exact Finset.mem_image.2 ⟨⟨p, hnd⟩, by simpa using hp, rfl⟩
  have hex : ∀ q, ∃ p, bSP tl hd q p ∧ bwsum wt p = κ q := by
    intro q
    have := Finset.min'_mem (S q) (hne q)
    obtain ⟨l, hl, he⟩ := Finset.mem_image.1 this
    exact ⟨l.1, by simpa using hl, he⟩
  refine ⟨κ, fun a => ?_⟩
  obtain ⟨p, ⟨⟨q0, hp⟩, hnd⟩, hw⟩ := hex (tl a)
  by_cases hm : hd a ∈ tl a :: p.map tl
  · rcases List.mem_cons.1 hm with h | h
    ·
      have hcyc : bIsCyc tl hd [a] := by
        refine ⟨by simp, hd a, ?_, by simp⟩
        exact ⟨rfl, h.symm⟩
      have := hc _ hcyc
      rw [bwsum_cons] at this
      simp [bwsum] at this
      rw [h]; linarith
    · obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
      obtain ⟨m, hs, hxt⟩ := (bpft_append tl hd s (x :: t) _ _).1 hp
      obtain ⟨hxm, ht⟩ := hxt
      have hnd' : (tl a :: (s.map tl ++ tl x :: t.map tl)).Nodup := by simpa using hnd
      have hcyc : bIsCyc tl hd (a :: (s ++ [x])) := by
        refine ⟨by simp, hd a, ?_, ?_⟩
        · refine ⟨rfl, (bpft_append tl hd s [x] _ _).2 ⟨m, hs, hxm, ?_⟩⟩
          exact hxe
        · have hsub : (tl a :: (s.map tl ++ [tl x])).Sublist
              (tl a :: (s.map tl ++ tl x :: t.map tl)) := by
            apply List.Sublist.cons_cons
            apply List.Sublist.append_left
            simp
          have := hnd'.sublist hsub
          simpa using this
      have h1 := hc _ hcyc
      have hsp : bSP tl hd (hd a) t := by
        refine ⟨⟨q0, by rw [← hxe]; exact ht⟩, ?_⟩
        have hsub : (tl x :: t.map tl).Sublist (tl a :: (s.map tl ++ tl x :: t.map tl)) := by
          apply List.Sublist.cons
          exact List.sublist_append_right _ _
        rw [← hxe]; exact hnd'.sublist hsub
      have h2 := hle _ _ hsp
      have hx1 : bwsum wt [x] = wt x := by simp [bwsum]
      rw [bwsum_cons, bwsum_append, hx1] at h1
      rw [bwsum_append, bwsum_cons] at hw
      linarith
  · have hsp : bSP tl hd (hd a) (a :: p) := by
      refine ⟨⟨q0, rfl, hp⟩, ?_⟩
      rw [List.map_cons]; exact List.nodup_cons.2 ⟨hm, hnd⟩
    have := hle _ _ hsp
    rw [bwsum_cons] at this
    linarith

theorem bdc_cycle [Fintype A] (hinf : ¬ ∃ κ : Q → ℤ, ∀ a, κ (hd a) - κ (tl a) ≤ wt a) :
    ∃ c, bIsCyc tl hd c ∧ bwsum wt c < 0 := by
  by_contra h
  exact hinf (bdc_feasible tl hd wt (fun c hc => by
    by_contra h'
    exact h ⟨c, hc, lt_of_not_ge h'⟩))

lemma bpft_perm : ∀ (l : List A) (q q0 : Q), bPFT tl hd q q0 l →
    (q0 :: l.map hd).Perm (q :: l.map tl) := by
  intro l
  induction l with
  | nil => intro q q0 h; have : q = q0 := h; subst this; exact List.Perm.refl _
  | cons a p ih =>
    intro q q0 h
    obtain ⟨h1, h2⟩ := h
    have := ih _ _ h2
    simp only [List.map_cons]
    subst h1
    exact (List.Perm.swap _ _ _).symm.trans (List.Perm.cons _ this)

lemma bcyc_perm (c : List A) (hc : bIsCyc tl hd c) : (c.map hd).Perm (c.map tl) := by
  obtain ⟨_, q, hq, _⟩ := hc
  exact (List.perm_cons q).1 (bpft_perm tl hd c q q hq)

end bDC

theorem bperm_nonneg {α : Type*} [Fintype α] (c : α → α → ℤ) (φ : α → ℤ)
    (h : ∀ a b, φ b - φ a ≤ c a b) (σ : α ≃ α) : 0 ≤ ∑ a, c a (σ a) := by
  have h1 : ∑ a, (φ (σ a) - φ a) ≤ ∑ a, c a (σ a) :=
    Finset.sum_le_sum (fun a _ => h a (σ a))
  have h2 : ∑ a, (φ (σ a) - φ a) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ φ, sub_self]
  linarith

theorem bsum_le_supp {α : Type*} [Fintype α] [DecidableEq α] (c : α → α → ℤ)
    (hc : ∀ o, c o o ≤ 0) (σ : α ≃ α) (S : Finset α) (hS : ∀ o, o ∉ S → σ o = o) :
    ∑ o, c o (σ o) ≤ ∑ o ∈ S, c o (σ o) := by
  rw [← Finset.sum_add_sum_compl S (fun o => c o (σ o))]
  have : ∑ o ∈ Sᶜ, c o (σ o) ≤ 0 :=
    Finset.sum_nonpos (fun o ho => by rw [hS o (Finset.mem_compl.1 ho)]; exact hc o)
  linarith

theorem bcyc_to_perm {α : Type} [Fintype α] (c : α → α → ℤ) (hc : ∀ o, c o o ≤ 0)
    (cyc : List (α × α)) (hcyc : bIsCyc Prod.fst Prod.snd cyc) :
    ∃ σ : α ≃ α, ∑ o, c o (σ o) ≤ bwsum (fun a : α × α => c a.1 a.2) cyc := by
  classical
  have hperm := bcyc_perm Prod.fst Prod.snd cyc hcyc
  obtain ⟨hne, q, hq, hnd⟩ := hcyc
  have hndh : (cyc.map Prod.snd).Nodup := hperm.nodup_iff.2 hnd
  let f : α → α := fun o => if h : ∃ a ∈ cyc, a.1 = o then (Classical.choose h).2 else o
  have hf_in : ∀ a ∈ cyc, f a.1 = a.2 := by
    intro a ha
    have h : ∃ a' ∈ cyc, a'.1 = a.1 := ⟨a, ha, rfl⟩
    have hs := Classical.choose_spec h
    have he : Classical.choose h = a := List.inj_on_of_nodup_map hnd hs.1 ha hs.2
    simp only [f, dif_pos h, he]
  have hf_out : ∀ o, (¬ ∃ a ∈ cyc, a.1 = o) → f o = o := by
    intro o h; simp only [f, dif_neg h]
  have hhead : ∀ a ∈ cyc, ∃ a' ∈ cyc, a'.1 = a.2 := by
    intro a ha
    have : a.2 ∈ cyc.map Prod.fst := hperm.mem_iff.1 (List.mem_map.2 ⟨a, ha, rfl⟩)
    obtain ⟨a', ha', he⟩ := List.mem_map.1 this
    exact ⟨a', ha', he⟩
  have hinj : Function.Injective f := by
    intro o1 o2 he
    by_cases h1 : ∃ a ∈ cyc, a.1 = o1 <;> by_cases h2 : ∃ a ∈ cyc, a.1 = o2
    · obtain ⟨a1, ha1, rfl⟩ := h1
      obtain ⟨a2, ha2, rfl⟩ := h2
      rw [hf_in a1 ha1, hf_in a2 ha2] at he
      rw [List.inj_on_of_nodup_map hndh ha1 ha2 he]
    · obtain ⟨a1, ha1, rfl⟩ := h1
      rw [hf_in a1 ha1, hf_out _ h2] at he
      exfalso; apply h2
      obtain ⟨a', ha', he'⟩ := hhead a1 ha1
      exact ⟨a', ha', he'.trans he⟩
    · obtain ⟨a2, ha2, rfl⟩ := h2
      rw [hf_in a2 ha2, hf_out _ h1] at he
      exfalso; apply h1
      obtain ⟨a', ha', he'⟩ := hhead a2 ha2
      exact ⟨a', ha', he'.trans he.symm⟩
    · rw [hf_out _ h1, hf_out _ h2] at he; exact he
  let σ : α ≃ α := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hσ : ∀ o, σ o = f o := fun o => rfl
  refine ⟨σ, le_trans (bsum_le_supp c hc σ ((cyc.map Prod.fst).toFinset) (fun o ho => ?_)) ?_⟩
  · rw [hσ]; apply hf_out
    rintro ⟨a, ha, rfl⟩
    exact ho (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩))
  · rw [List.sum_toFinset _ hnd, List.map_map]
    unfold bwsum
    apply le_of_eq
    congr 1
    apply List.map_congr_left
    intro a ha
    simp only [Function.comp, hσ, hf_in a ha]

theorem bperm_iff_pot {α : Type} [Fintype α] (c : α → α → ℤ) (hc : ∀ o, c o o ≤ 0) :
    (∀ σ : α ≃ α, 0 ≤ ∑ o, c o (σ o)) ↔ ∃ φ : α → ℤ, ∀ a b, φ b - φ a ≤ c a b := by
  constructor
  · intro h
    obtain ⟨κ, hκ⟩ := bdc_feasible (Q := α) (A := α × α) Prod.fst Prod.snd
      (fun a => c a.1 a.2) (fun cyc hcyc => by
        obtain ⟨σ, hσ⟩ := bcyc_to_perm c hc cyc hcyc
        exact le_trans (h σ) hσ)
    exact ⟨κ, fun a b => hκ (a, b)⟩
  · rintro ⟨φ, hφ⟩ σ
    exact bperm_nonneg c φ hφ σ

noncomputable def bW {O : Type} (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (o n : O) : ℤ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let off := fun (o : O) (bit : Bool) => if bit then zz o else 0
  let w := fun (o next : O) (bit side : Bool) => T (o,bit) (next,side) + off o bit - off next side
  min (min (w o n false false) (w o n false true)) (min (w o n true false) (w o n true true))

lemma bW_eq {O : Type} (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (o n : O) :
    bW T zz o n = min (min (T (o,false) (n,false)) (T (o,false) (n,true) - zz n))
      (min (T (o,true) (n,false) + zz o) (T (o,true) (n,true) + zz o - zz n)) := by
  simp [bW]

def bcb (c : ℤ) (b : Bool) : ℤ := if b then c else 0

section bGen
variable {O : Type} [Fintype O] [DecidableEq O]

def bPnn (W : O → O → ℤ) : Prop := ∀ perm : O ≃ O, 0 ≤ ∑ o, W o (perm o)

def bFK (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (K : Finset O) : Prop :=
  ∃ ν : O × Bool → ℤ, (∀ u v : O × Bool, u.1 ∈ K → v.1 ∈ K → ν v - ν u ≤ T u v) ∧
    ∀ o ∈ K, ν (o,true) - ν (o,false) = zz o

lemma bW_le (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (o n : O) (b s : Bool) :
    bW T zz o n ≤ T (o,b) (n,s) + bcb (zz o) b - bcb (zz n) s := by
  rw [bW_eq]
  cases b <;> cases s <;> simp only [bcb] <;> simp <;> omega

lemma bW_self (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (o : O) (h : T (o,false) (o,false) = 0) :
    bW T zz o o ≤ 0 := by
  rw [bW_eq]; exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_of_eq h))

lemma bfeasO_iff (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) :
    (∃ φ : O → ℤ, ∀ a b, φ b - φ a ≤ bW T zz a b) ↔ bFK T zz Finset.univ := by
  constructor
  · rintro ⟨κ, hκ⟩
    refine ⟨fun q => κ q.1 + bcb (zz q.1) q.2, ?_, ?_⟩
    · rintro ⟨o, b⟩ ⟨n, s⟩ _ _
      have h1 := hκ o n
      have h2 := bW_le T zz o n b s
      show κ n + bcb (zz n) s - (κ o + bcb (zz o) b) ≤ T (o, b) (n, s)
      linarith
    · intro o _
      show κ o + bcb (zz o) true - (κ o + bcb (zz o) false) = zz o
      simp [bcb]
  · rintro ⟨ν, h1, h2⟩
    refine ⟨fun o => ν (o,false), fun o n => ?_⟩
    have e1 := h2 o (Finset.mem_univ _)
    have e2 := h2 n (Finset.mem_univ _)
    have a1 := h1 (o,false) (n,false) (Finset.mem_univ _) (Finset.mem_univ _)
    have a2 := h1 (o,false) (n,true) (Finset.mem_univ _) (Finset.mem_univ _)
    have a3 := h1 (o,true) (n,false) (Finset.mem_univ _) (Finset.mem_univ _)
    have a4 := h1 (o,true) (n,true) (Finset.mem_univ _) (Finset.mem_univ _)
    show ν (n,false) - ν (o,false) ≤ bW T zz o n
    rw [bW_eq]
    simp only [le_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma bpnn_iff_FK (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ)
    (hd : ∀ o, T (o,false) (o,false) = 0) : bPnn (bW T zz) ↔ bFK T zz Finset.univ :=
  (bperm_iff_pot (bW T zz) (fun o => bW_self T zz o (hd o))).trans (bfeasO_iff T zz)

def bET (T : O × Bool → O × Bool → ℤ) (x : O) (c : ℤ) (u v : O × Bool) : ℤ :=
  min (T u v) (min (min (T u (x,false) + T (x,false) v) (T u (x,true) + T (x,false) v - c))
                   (min (T u (x,false) + T (x,true) v + c) (T u (x,true) + T (x,true) v)))

lemma bET_le (T : O × Bool → O × Bool → ℤ) (x : O) (c : ℤ) (u v : O × Bool) (s b : Bool) :
    bET T x c u v ≤ T u (x,s) + T (x,b) v + bcb c b - bcb c s := by
  cases s <;> cases b <;> simp only [bET, bcb] <;> simp <;> omega

lemma bET_le' (T : O × Bool → O × Bool → ℤ) (x : O) (c : ℤ) (u v : O × Bool) :
    bET T x c u v ≤ T u v := min_le_left _ _

def bCOK (T : O × Bool → O × Bool → ℤ) (x : O) (c : ℤ) : Prop :=
  ∀ b s : Bool, bcb c s - bcb c b ≤ T (x,b) (x,s)

lemma belim_fwd (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (K : Finset O) (x : O) (c : ℤ)
    (hx : x ∈ K) (hc : zz x = c) (h : bFK T zz K) :
    bCOK T x c ∧ bFK (bET T x c) zz (K.erase x) := by
  obtain ⟨ν, h1, h2⟩ := h
  have e : ν (x,true) - ν (x,false) = c := (h2 x hx).trans hc
  refine ⟨fun b s => ?_, ν, fun u v hu hv => ?_, fun o ho => h2 o (Finset.mem_of_mem_erase ho)⟩
  · have := h1 (x,b) (x,s) hx hx
    cases b <;> cases s <;> simp only [bcb] <;> simp <;> linarith
  · have hu' := Finset.mem_of_mem_erase hu
    have hv' := Finset.mem_of_mem_erase hv
    have k1 := h1 u v hu' hv'
    have a1 := h1 u (x,false) hu' hx
    have a2 := h1 u (x,true) hu' hx
    have a3 := h1 (x,false) v hx hv'
    have a4 := h1 (x,true) v hx hv'
    simp only [bET, le_min_iff]
    refine ⟨k1, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

lemma belim_bwd (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (K : Finset O) (x : O) (c : ℤ)
    (hx : x ∈ K) (hc : zz x = c) (hok : bCOK T x c) (h : bFK (bET T x c) zz (K.erase x)) :
    bFK T zz K := by
  obtain ⟨ν, h1, h2⟩ := h
  let S : Finset ((O × Bool) × Bool) := ((K.erase x) ×ˢ (Finset.univ : Finset Bool)) ×ˢ Finset.univ
  let g : (O × Bool) × Bool → ℤ := fun p => ν p.1 - bcb c p.2 + T p.1 (x, p.2)
  have hmemS : ∀ (u : O × Bool) (s : Bool), u.1 ∈ K.erase x → (u, s) ∈ S := fun u s hu =>
    Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hu, Finset.mem_univ _⟩, Finset.mem_univ _⟩
  have hy : ∃ y : ℤ, (∀ p ∈ S, y ≤ g p) ∧ (∀ v : O × Bool, v.1 ∈ K.erase x → ∀ b : Bool,
      ν v - T (x,b) v - bcb c b ≤ y) := by
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨0, fun p hp => ?_, fun v hv b => ?_⟩
      · rw [hS] at hp; simp at hp
      · have := hmemS v b hv
        rw [hS] at this; simp at this
    · obtain ⟨p, hp, hmin⟩ := S.exists_min_image g hS
      refine ⟨g p, hmin, fun v hv b => ?_⟩
      have hp' : p.1.1 ∈ K.erase x := (Finset.mem_product.1 (Finset.mem_product.1 hp).1).1
      have q1 := h1 p.1 v hp' hv
      have q2 := bET_le T x c p.1 v p.2 b
      show ν v - T (x,b) v - bcb c b ≤ ν p.1 - bcb c p.2 + T p.1 (x, p.2)
      linarith
  obtain ⟨y, hy1, hy2⟩ := hy
  refine ⟨fun q => if q.1 = x then y + bcb c q.2 else ν q, ?_, ?_⟩
  · rintro ⟨o, b⟩ ⟨n, s⟩ ho hn
    show (if n = x then y + bcb c s else ν (n, s)) - (if o = x then y + bcb c b else ν (o, b))
      ≤ T (o, b) (n, s)
    by_cases hox : o = x <;> by_cases hnx : n = x
    · rw [if_pos hnx, if_pos hox, hox, hnx]
      have := hok b s; linarith
    · rw [if_neg hnx, if_pos hox, hox]
      have := hy2 (n,s) (Finset.mem_erase.2 ⟨hnx, hn⟩) b
      linarith
    · rw [if_pos hnx, if_neg hox, hnx]
      have := hy1 ((o,b),s) (hmemS (o,b) s (Finset.mem_erase.2 ⟨hox, ho⟩))
      have e : g ((o,b),s) = ν (o,b) - bcb c s + T (o,b) (x,s) := rfl
      linarith
    · rw [if_neg hnx, if_neg hox]
      have := h1 (o,b) (n,s) (Finset.mem_erase.2 ⟨hox, ho⟩) (Finset.mem_erase.2 ⟨hnx, hn⟩)
      have := bET_le' T x c (o,b) (n,s)
      linarith
  · intro o ho
    show (if o = x then y + bcb c true else ν (o, true)) -
      (if o = x then y + bcb c false else ν (o, false)) = zz o
    by_cases hox : o = x
    · rw [if_pos hox, if_pos hox, hox, hc]; simp [bcb]
    · rw [if_neg hox, if_neg hox]; exact h2 o (Finset.mem_erase.2 ⟨hox, ho⟩)

lemma belim_iff (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (K : Finset O) (x : O) (c : ℤ)
    (hx : x ∈ K) (hc : zz x = c) (hok : bCOK T x c) :
    bFK T zz K ↔ bFK (bET T x c) zz (K.erase x) :=
  ⟨fun h => (belim_fwd T zz K x c hx hc h).2, belim_bwd T zz K x c hx hc hok⟩

lemma bFK_transport {P : Type} [Fintype P] [DecidableEq P] (ι : P → O)
    (K : Finset O) (hK : ∀ o, o ∈ K ↔ ∃ p, ι p = o) (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) :
    bFK T zz K ↔ bFK (fun u v => T (ι u.1, u.2) (ι v.1, v.2)) (fun p => zz (ι p)) Finset.univ := by
  constructor
  · rintro ⟨ν, h1, h2⟩
    exact ⟨fun q => ν (ι q.1, q.2), fun u v _ _ => h1 _ _ ((hK _).2 ⟨u.1, rfl⟩) ((hK _).2 ⟨v.1, rfl⟩),
      fun p _ => h2 _ ((hK _).2 ⟨p, rfl⟩)⟩
  · rintro ⟨ν, h1, h2⟩
    have key : ∀ o ∈ K, ∃ p, ι p = o := fun o ho => (hK o).1 ho
    refine ⟨fun q => if hq : q.1 ∈ K then ν (Classical.choose (key q.1 hq), q.2) else 0, ?_, ?_⟩
    · rintro ⟨o, b⟩ ⟨n, s⟩ ho hn
      show (if hq : n ∈ K then ν (Classical.choose (key n hq), s) else 0) -
        (if hq : o ∈ K then ν (Classical.choose (key o hq), b) else 0) ≤ T (o, b) (n, s)
      rw [dif_pos hn, dif_pos ho]
      have e1 := Classical.choose_spec (key n hn)
      have e2 := Classical.choose_spec (key o ho)
      have := h1 (Classical.choose (key o ho), b) (Classical.choose (key n hn), s)
        (Finset.mem_univ _) (Finset.mem_univ _)
      simp only [e1, e2] at this
      exact this
    · intro o ho
      show (if hq : o ∈ K then ν (Classical.choose (key o hq), true) else 0) -
        (if hq : o ∈ K then ν (Classical.choose (key o hq), false) else 0) = zz o
      rw [dif_pos ho, dif_pos ho]
      have := h2 (Classical.choose (key o ho)) (Finset.mem_univ _)
      simp only [Classical.choose_spec (key o ho)] at this
      exact this

lemma bFK_shift (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (ρ : O → ℤ) :
    bFK (fun u v => T u v + ρ u.1 - ρ v.1) zz Finset.univ ↔ bFK T zz Finset.univ := by
  constructor
  · rintro ⟨ν, h1, h2⟩
    refine ⟨fun q => ν q + ρ q.1, fun u v hu hv => ?_, fun o ho => ?_⟩
    · have : ν v - ν u ≤ T u v + ρ u.1 - ρ v.1 := h1 u v hu hv
      show ν v + ρ v.1 - (ν u + ρ u.1) ≤ T u v
      linarith
    · have : ν (o,true) - ν (o,false) = zz o := h2 o ho
      show ν (o,true) + ρ o - (ν (o,false) + ρ o) = zz o
      linarith
  · rintro ⟨ν, h1, h2⟩
    refine ⟨fun q => ν q - ρ q.1, fun u v hu hv => ?_, fun o ho => ?_⟩
    · have : ν v - ν u ≤ T u v := h1 u v hu hv
      show ν v - ρ v.1 - (ν u - ρ u.1) ≤ T u v + ρ u.1 - ρ v.1
      linarith
    · have : ν (o,true) - ν (o,false) = zz o := h2 o ho
      show ν (o,true) - ρ o - (ν (o,false) - ρ o) = zz o
      linarith

lemma bshift_nonneg (T : O × Bool → O × Bool → ℤ) (h : bFK T (fun _ => 0) Finset.univ) :
    ∃ ρ : O → ℤ, ∀ u v, 0 ≤ T u v + ρ u.1 - ρ v.1 := by
  obtain ⟨ν, h1, h2⟩ := h
  refine ⟨fun o => ν (o,false), fun u v => ?_⟩
  have hb : ∀ q : O × Bool, ν q = ν (q.1, false) := by
    rintro ⟨o, b⟩
    cases b
    · rfl
    · have : ν (o,true) - ν (o,false) = 0 := h2 o (Finset.mem_univ _)
      show ν (o,true) = ν (o,false)
      linarith
  have := h1 u v (Finset.mem_univ _) (Finset.mem_univ _)
  have := hb u
  have := hb v
  show 0 ≤ T u v + ν (u.1,false) - ν (v.1,false)
  linarith

lemma bW_mono (T1 T2 : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (h : ∀ u v, T1 u v ≤ T2 u v)
    (o n : O) : bW T1 zz o n ≤ bW T2 zz o n := by
  have := h (o,false) (n,false); have := h (o,false) (n,true)
  have := h (o,true) (n,false); have := h (o,true) (n,true)
  rw [bW_eq, bW_eq]; omega

lemma bpnn_mono (T1 T2 : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (h : ∀ u v, T1 u v ≤ T2 u v)
    (hp : bPnn (bW T1 zz)) : bPnn (bW T2 zz) := fun perm =>
  le_trans (hp perm) (Finset.sum_le_sum (fun o _ => bW_mono T1 T2 zz h o (perm o)))

lemma bmin4 (f1 f2 f3 f4 a1 a2 a3 a4 L : ℤ) (h1 : f1 ≤ a1) (h2 : f2 ≤ a2) (h3 : f3 ≤ a3)
    (h4 : f4 ≤ a4) (k1 : f1 = a1 ∨ L ≤ f1) (k2 : f2 = a2 ∨ L ≤ f2) (k3 : f3 = a3 ∨ L ≤ f3)
    (k4 : f4 = a4 ∨ L ≤ f4) :
    min (min f1 f2) (min f3 f4) = min (min a1 a2) (min a3 a4) ∨ L ≤ min (min f1 f2) (min f3 f4) := by
  by_cases hL : L ≤ min (min f1 f2) (min f3 f4)
  · exact Or.inr hL
  · left
    simp only [le_min_iff, not_and_or, not_le] at hL
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rcases k3 with k3 | k3 <;>
      rcases k4 with k4 | k4 <;> omega

lemma bW_cap (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (M : ℤ) (hT : ∀ u v, 0 ≤ T u v)
    (hM : 0 ≤ M) (o n : O) :
    (-(max 0 (-zz o)) - max 0 (zz n) ≤ bW (fun u v => min (T u v) M) zz o n) ∧
    (bW (fun u v => min (T u v) M) zz o n = bW T zz o n ∨
      M - max 0 (-zz o) - max 0 (zz n) ≤ bW (fun u v => min (T u v) M) zz o n) := by
  have t1 := hT (o,false) (n,false); have t2 := hT (o,false) (n,true)
  have t3 := hT (o,true) (n,false); have t4 := hT (o,true) (n,true)
  rw [bW_eq, bW_eq]
  constructor
  · simp only [le_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · apply bmin4
    all_goals omega

lemma bpnn_cap (T : O × Bool → O × Bool → ℤ) (zz : O → ℤ) (M : ℤ) (hT : ∀ u v, 0 ≤ T u v)
    (hM : 0 ≤ M) (hz : ∑ o, (max 0 (-zz o) + max 0 (zz o)) ≤ M) (h : bPnn (bW T zz)) :
    bPnn (bW (fun u v => min (T u v) M) zz) := by
  intro perm
  by_cases hall : ∀ o, bW (fun u v => min (T u v) M) zz o (perm o) = bW T zz o (perm o)
  · rw [Finset.sum_congr rfl (fun o _ => hall o)]; exact h perm
  · push_neg at hall
    obtain ⟨o0, ho0⟩ := hall
    have hlow : ∀ o, -(max 0 (-zz o)) - max 0 (zz (perm o)) + (if o = o0 then M else 0)
        ≤ bW (fun u v => min (T u v) M) zz o (perm o) := by
      intro o
      have hc := bW_cap T zz M hT hM o (perm o)
      by_cases he : o = o0
      · rw [if_pos he]
        rw [he] at hc ⊢
        rcases hc.2 with h' | h'
        · exact absurd h' ho0
        · linarith
      · rw [if_neg he]; linarith [hc.1]
    have hsum := Finset.sum_le_sum (fun o (_ : o ∈ (Finset.univ : Finset O)) => hlow o)
    have e1 : ∑ o, (-(max 0 (-zz o)) - max 0 (zz (perm o)) + (if o = o0 then M else 0))
        = -(∑ o, max 0 (-zz o)) - ∑ o, max 0 (zz o) + M := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        Equiv.sum_comp perm (fun o => max 0 (zz o))]
      simp
    have e2 : ∑ o, (max 0 (-zz o) + max 0 (zz o)) = ∑ o, max 0 (-zz o) + ∑ o, max 0 (zz o) :=
      Finset.sum_add_distrib
    linarith

end bGen

abbrev bO (t : ℕ) : Type :=
  (i : Fin (2*t)) × Fin (@ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2)

def btest (t : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let I := Fin (2*t)
  let mult := fun i : I => if i.val < 3 then 1 else 2
  let O := (i : I) × Fin (mult i)
  let E := O × Bool
  ∃ table : E → E → Fin (4*t-4),
    (∀ u, (table u u).val = 0) ∧ ∀ digits : I → Fin 3,
      let z := fun i : I => ((digits i).val : ℤ) - 1
      let off := fun (o : O) (bit : Bool) => if bit then z o.1 else 0
      let w := fun (o next : O) (bit side : Bool) =>
        ((table (o,bit) (next,side)).val : ℤ) + off o bit - off next side
      let cost := fun o next => min (min (w o next false false) (w o next false true))
                                  (min (w o next true false) (w o next true true))
      ((∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (t : ℤ)-1) ↔
        ∀ perm : O ≃ O, 0 ≤ ∑ o, cost o (perm o)

lemma btest_iff (t : ℕ) : btest t ↔ ∃ T : bO t × Bool → bO t × Bool → Fin (4*t-4),
    (∀ u, (T u u).val = 0) ∧ ∀ d : Fin (2*t) → Fin 3,
      ((∑ i, ((((d i).val : ℕ) : ℤ) - 1)) = 0 ∧
        (∑ i, max 0 ((((d i).val : ℕ) : ℤ) - 1)) ≤ (t : ℤ) - 1) ↔
        bPnn (bW (fun u v => (((T u v).val : ℕ) : ℤ)) (fun o : bO t => (((d o.1).val : ℕ) : ℤ) - 1)) :=
  Iff.rfl

lemma bmult_le (i : ℕ) : @ite ℕ (i < 3) (Classical.propDecidable (i < 3)) 1 2 ≤ 2 := by
  split <;> omega

lemma bmult_ge (i : ℕ) : 1 ≤ @ite ℕ (i < 3) (Classical.propDecidable (i < 3)) 1 2 := by
  split <;> omega

lemma bmult_eq2 (i : ℕ) (h : 3 ≤ i) : @ite ℕ (i < 3) (Classical.propDecidable (i < 3)) 1 2 = 2 :=
  if_neg (by omega)

lemma bmult_two (i : ℕ) (h : 3 ≤ i) : 1 < @ite ℕ (i < 3) (Classical.propDecidable (i < 3)) 1 2 := by
  rw [bmult_eq2 i h]; omega

lemma bsig_eq {t : ℕ} (o o' : bO t) (h1 : o.1.val = o'.1.val) (h2 : o.2.val = o'.2.val) :
    o = o' := by
  obtain ⟨i, j⟩ := o
  obtain ⟨i', j'⟩ := o'
  obtain rfl : i = i' := Fin.ext h1
  obtain rfl : j = j' := Fin.ext h2
  rfl

lemma bsum_split (t : ℕ) (F : ℕ → ℤ) :
    ∑ i : Fin (2*(t+1)), F i.val = ∑ i : Fin (2*t), F i.val + F (2*t) + F (2*t+1) := by
  rw [Fin.sum_univ_eq_sum_range F, Fin.sum_univ_eq_sum_range F,
    show 2*(t+1) = 2*t+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]

def bext (t : ℕ) (d : Fin (2*t) → Fin 3) (i : Fin (2*(t+1))) : Fin 3 :=
  if h : i.val < 2*t then d ⟨i.val, h⟩ else if i.val = 2*t then 2 else 0

def bF (t : ℕ) (d : Fin (2*t) → Fin 3) (n : ℕ) : ℤ :=
  if h : n < 2*t then (((d ⟨n,h⟩).val : ℕ) : ℤ) - 1 else if n = 2*t then 1 else -1

def bG (t : ℕ) (d : Fin (2*t) → Fin 3) (n : ℕ) : ℤ := max 0 (bF t d n)

lemma bF_lt (t : ℕ) (d : Fin (2*t) → Fin 3) (i : Fin (2*t)) :
    bF t d i.val = (((d i).val : ℕ) : ℤ) - 1 := by
  unfold bF; rw [dif_pos i.isLt] <;> rfl

lemma bF_a (t : ℕ) (d : Fin (2*t) → Fin 3) : bF t d (2*t) = 1 := by
  unfold bF; rw [dif_neg (lt_irrefl _), if_pos rfl]

lemma bF_b (t : ℕ) (d : Fin (2*t) → Fin 3) : bF t d (2*t+1) = -1 := by
  unfold bF; rw [dif_neg (by omega), if_neg (by omega)]

lemma bext_val (t : ℕ) (d : Fin (2*t) → Fin 3) (i : Fin (2*(t+1))) :
    (((bext t d i).val : ℕ) : ℤ) - 1 = bF t d i.val := by
  unfold bext bF
  split_ifs <;> simp

lemma bLHS (t : ℕ) (d : Fin (2*t) → Fin 3) :
    ((∑ i, ((((d i).val : ℕ) : ℤ) - 1)) = 0 ∧
      (∑ i, max 0 ((((d i).val : ℕ) : ℤ) - 1)) ≤ (t : ℤ) - 1) ↔
    ((∑ i, ((((bext t d i).val : ℕ) : ℤ) - 1)) = 0 ∧
      (∑ i, max 0 ((((bext t d i).val : ℕ) : ℤ) - 1)) ≤ ((t+1 : ℕ) : ℤ) - 1) := by
  have e1 : ∑ i, ((((bext t d i).val : ℕ) : ℤ) - 1) = ∑ i, ((((d i).val : ℕ) : ℤ) - 1) := by
    rw [Finset.sum_congr rfl (fun i _ => bext_val t d i), bsum_split t (bF t d), bF_a, bF_b,
      Finset.sum_congr rfl (fun i _ => bF_lt t d i)]
    ring
  have e2 : ∑ i, max 0 ((((bext t d i).val : ℕ) : ℤ) - 1) =
      ∑ i, max 0 ((((d i).val : ℕ) : ℤ) - 1) + 1 := by
    have : ∀ i : Fin (2*(t+1)), max 0 ((((bext t d i).val : ℕ) : ℤ) - 1) = bG t d i.val := by
      intro i; rw [bext_val]; rfl
    rw [Finset.sum_congr rfl (fun i _ => this i), bsum_split t (bG t d)]
    have ga : bG t d (2*t) = 1 := by unfold bG; rw [bF_a] <;> simp
    have gb : bG t d (2*t+1) = 0 := by unfold bG; rw [bF_b] <;> simp
    have gl : ∀ i : Fin (2*t), bG t d i.val = max 0 ((((d i).val : ℕ) : ℤ) - 1) := by
      intro i; unfold bG; rw [bF_lt]
    rw [ga, gb, Finset.sum_congr rfl (fun i _ => gl i)]
    ring
  rw [e1, e2]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

lemma bmult_sum3 (n : ℕ) :
    ∑ i ∈ Finset.range (n+3), ((@ite ℕ (i < 3) (Classical.propDecidable (i < 3)) 1 2 : ℕ) : ℤ)
      = 2*n+3 := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ n ih =>
    rw [show n+1+3 = (n+3)+1 by ring, Finset.sum_range_succ, ih, bmult_eq2 (n+3) (by omega)]
    push_cast; ring

lemma bhz (t : ℕ) (ht : 2 ≤ t) (d : Fin (2*t) → Fin 3)
    (hL : (∑ i, ((((d i).val : ℕ) : ℤ) - 1)) = 0 ∧
      (∑ i, max 0 ((((d i).val : ℕ) : ℤ) - 1)) ≤ (t : ℤ) - 1) :
    ∑ o : bO t, (max 0 (-((((d o.1).val : ℕ) : ℤ) - 1)) + max 0 ((((d o.1).val : ℕ) : ℤ) - 1))
      ≤ 4*(t:ℤ) - 5 := by
  let f : Fin (2*t) → ℤ := fun i =>
    max 0 (-((((d i).val : ℕ) : ℤ) - 1)) + max 0 ((((d i).val : ℕ) : ℤ) - 1)
  let m : Fin (2*t) → ℤ := fun i =>
    ((@ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2 : ℕ) : ℤ)
  show ∑ o : bO t, f o.1 ≤ 4*(t:ℤ) - 5
  have e1 : ∑ o : bO t, f o.1 = ∑ i, m i * f i := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show ∑ _y : Fin (@ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2), f i = m i * f i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e2 : ∑ i, m i = 4*(t:ℤ) - 3 := by
    have := bmult_sum3 (2*t-3)
    rw [show 2*t-3+3 = 2*t by omega] at this
    have e3 : ∑ i, m i = ∑ i ∈ Finset.range (2*t),
        ((@ite ℕ (i < 3) (Classical.propDecidable (i < 3)) 1 2 : ℕ) : ℤ) :=
      Fin.sum_univ_eq_sum_range (fun i => ((@ite ℕ (i < 3) (Classical.propDecidable (i < 3)) 1 2 : ℕ) : ℤ)) (2*t)
    rw [e3, this]
    have : ((2*t-3 : ℕ) : ℤ) = 2*(t:ℤ) - 3 := by omega
    rw [this]; ring
  have hfi : ∀ i, 0 ≤ f i ∧ f i ≤ 1 := by
    intro i; have := (d i).isLt
    show 0 ≤ max 0 (-((((d i).val : ℕ) : ℤ) - 1)) + max 0 ((((d i).val : ℕ) : ℤ) - 1) ∧
      max 0 (-((((d i).val : ℕ) : ℤ) - 1)) + max 0 ((((d i).val : ℕ) : ℤ) - 1) ≤ 1
    omega
  have hsumf : ∑ i, f i ≤ 2*(t:ℤ) - 2 := by
    have : ∀ i, f i = 2 * max 0 ((((d i).val : ℕ) : ℤ) - 1) - ((((d i).val : ℕ) : ℤ) - 1) := by
      intro i
      show max 0 (-((((d i).val : ℕ) : ℤ) - 1)) + max 0 ((((d i).val : ℕ) : ℤ) - 1) = _
      omega
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hL.1, hL.2]
  have hm : ∀ i, m i * f i ≤ m i - 1 + f i := by
    intro i
    have h1 : (1 : ℤ) ≤ m i := by
      show (1:ℤ) ≤ ((@ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2 : ℕ) : ℤ)
      exact_mod_cast bmult_ge i.val
    have := hfi i
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 this.2)]
  have hsum1 : ∑ i, (m i - 1 + f i) = ∑ i, m i - 2*(t:ℤ) + ∑ i, f i := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp
  calc ∑ o : bO t, f o.1 = ∑ i, m i * f i := e1
    _ ≤ ∑ i, (m i - 1 + f i) := Finset.sum_le_sum (fun i _ => hm i)
    _ = ∑ i, m i - 2*(t:ℤ) + ∑ i, f i := hsum1
    _ ≤ 4*(t:ℤ) - 5 := by linarith

theorem bdesc (t : ℕ) (ht : 2 ≤ t) (h : btest (t+1)) : btest t := by
  rw [btest_iff] at h
  rw [btest_iff]
  obtain ⟨T', hd', hP'⟩ := h
  let Tz : bO (t+1) × Bool → bO (t+1) × Bool → ℤ := fun u v => (((T' u v).val : ℕ) : ℤ)
  have hTzd : ∀ o, Tz (o,false) (o,false) = 0 := by
    intro o; show (((T' (o,false) (o,false)).val : ℕ) : ℤ) = 0; simp [hd']
  have h2t : 2*t < 2*(t+1) := by omega
  have h2t1 : 2*t+1 < 2*(t+1) := by omega
  let x1 : bO (t+1) := ⟨⟨2*t, h2t⟩, ⟨0, bmult_ge _⟩⟩
  let x2 : bO (t+1) := ⟨⟨2*t, h2t⟩, ⟨1, bmult_two _ (show 3 ≤ 2*t by omega)⟩⟩
  let x3 : bO (t+1) := ⟨⟨2*t+1, h2t1⟩, ⟨0, bmult_ge _⟩⟩
  let x4 : bO (t+1) := ⟨⟨2*t+1, h2t1⟩, ⟨1, bmult_two _ (show 3 ≤ 2*t+1 by omega)⟩⟩
  let T1 := bET Tz x1 1
  let T2 := bET T1 x2 1
  let T3 := bET T2 x3 (-1)
  let T4 := bET T3 x4 (-1)
  let K1 : Finset (bO (t+1)) := Finset.univ.erase x1
  let K2 := K1.erase x2
  let K3 := K2.erase x3
  let K4 := K3.erase x4
  let ι : bO t → bO (t+1) := fun o => ⟨⟨o.1.val, lt_of_lt_of_le o.1.isLt (by omega)⟩, o.2⟩
  have ne21 : x2 ≠ x1 := fun h =>
    absurd (congrArg (fun o : bO (t+1) => o.2.val) h) (show ¬ (1 = 0) by omega)
  have ne31 : x3 ≠ x1 := fun h =>
    absurd (congrArg (fun o : bO (t+1) => o.1.val) h) (show ¬ (2*t+1 = 2*t) by omega)
  have ne32 : x3 ≠ x2 := fun h =>
    absurd (congrArg (fun o : bO (t+1) => o.1.val) h) (show ¬ (2*t+1 = 2*t) by omega)
  have ne41 : x4 ≠ x1 := fun h =>
    absurd (congrArg (fun o : bO (t+1) => o.1.val) h) (show ¬ (2*t+1 = 2*t) by omega)
  have ne42 : x4 ≠ x2 := fun h =>
    absurd (congrArg (fun o : bO (t+1) => o.1.val) h) (show ¬ (2*t+1 = 2*t) by omega)
  have ne43 : x4 ≠ x3 := fun h =>
    absurd (congrArg (fun o : bO (t+1) => o.2.val) h) (show ¬ (1 = 0) by omega)
  have hx2 : x2 ∈ K1 := Finset.mem_erase.2 ⟨ne21, Finset.mem_univ _⟩
  have hx3 : x3 ∈ K2 := Finset.mem_erase.2 ⟨ne32, Finset.mem_erase.2 ⟨ne31, Finset.mem_univ _⟩⟩
  have hx4 : x4 ∈ K3 := Finset.mem_erase.2 ⟨ne43, Finset.mem_erase.2 ⟨ne42,
    Finset.mem_erase.2 ⟨ne41, Finset.mem_univ _⟩⟩⟩
  have hK4 : ∀ o, o ∈ K4 ↔ ∃ p, ι p = o := by
    intro o
    constructor
    · intro ho
      have h4 : o ≠ x4 := (Finset.mem_erase.1 ho).1
      have h3 : o ≠ x3 := (Finset.mem_erase.1 (Finset.mem_erase.1 ho).2).1
      have h2 : o ≠ x2 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 ho).2).2).1
      have h1 : o ≠ x1 := (Finset.mem_erase.1 (Finset.mem_erase.1
        (Finset.mem_erase.1 (Finset.mem_erase.1 ho).2).2).2).1
      have hlt : o.1.val < 2*t := by
        by_contra hge
        have hv : o.1.val = 2*t ∨ o.1.val = 2*t+1 := by have := o.1.isLt; omega
        have hj : o.2.val = 0 ∨ o.2.val = 1 := by
          have := o.2.isLt; have := bmult_le o.1.val; omega
        rcases hv with hv | hv <;> rcases hj with hj | hj
        · exact h1 (bsig_eq _ _ hv hj)
        · exact h2 (bsig_eq _ _ hv hj)
        · exact h3 (bsig_eq _ _ hv hj)
        · exact h4 (bsig_eq _ _ hv hj)
      exact ⟨⟨⟨o.1.val, hlt⟩, o.2⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      have hp := p.1.isLt
      have n4 : ι p ≠ x4 := fun h =>
        absurd (congrArg (fun o : bO (t+1) => o.1.val) h) (show ¬ (p.1.val = 2*t+1) by omega)
      have n3 : ι p ≠ x3 := fun h =>
        absurd (congrArg (fun o : bO (t+1) => o.1.val) h) (show ¬ (p.1.val = 2*t+1) by omega)
      have n2 : ι p ≠ x2 := fun h =>
        absurd (congrArg (fun o : bO (t+1) => o.1.val) h) (show ¬ (p.1.val = 2*t) by omega)
      have n1 : ι p ≠ x1 := fun h =>
        absurd (congrArg (fun o : bO (t+1) => o.1.val) h) (show ¬ (p.1.val = 2*t) by omega)
      exact Finset.mem_erase.2 ⟨n4, Finset.mem_erase.2 ⟨n3, Finset.mem_erase.2 ⟨n2,
        Finset.mem_erase.2 ⟨n1, Finset.mem_univ _⟩⟩⟩⟩
  let zzE : (Fin (2*t) → Fin 3) → bO (t+1) → ℤ := fun d o => (((bext t d o.1).val : ℕ) : ℤ) - 1
  let zzS : (Fin (2*t) → Fin 3) → bO t → ℤ := fun d o => (((d o.1).val : ℕ) : ℤ) - 1
  have hb2 : ∀ d, bext t d ⟨2*t, h2t⟩ = 2 := by
    intro d; simp only [bext, Fin.val_mk]; split_ifs <;> first | rfl | omega
  have hb0 : ∀ d, bext t d ⟨2*t+1, h2t1⟩ = 0 := by
    intro d; simp only [bext, Fin.val_mk]; split_ifs <;> first | rfl | omega
  have hz1 : ∀ d, zzE d x1 = 1 := fun d => by
    show (((bext t d ⟨2*t, h2t⟩).val : ℕ) : ℤ) - 1 = 1; rw [hb2] <;> decide
  have hz2 : ∀ d, zzE d x2 = 1 := fun d => by
    show (((bext t d ⟨2*t, h2t⟩).val : ℕ) : ℤ) - 1 = 1; rw [hb2] <;> decide
  have hz3 : ∀ d, zzE d x3 = -1 := fun d => by
    show (((bext t d ⟨2*t+1, h2t1⟩).val : ℕ) : ℤ) - 1 = -1; rw [hb0] <;> decide
  have hz4 : ∀ d, zzE d x4 = -1 := fun d => by
    show (((bext t d ⟨2*t+1, h2t1⟩).val : ℕ) : ℤ) - 1 = -1; rw [hb0] <;> decide
  have hzι : ∀ d, (fun p => zzE d (ι p)) = zzS d := by
    intro d; funext p
    have : bext t d ⟨p.1.val, lt_of_lt_of_le p.1.isLt (by omega)⟩ = d p.1 := by
      unfold bext; rw [dif_pos p.1.isLt] <;> rfl
    show (((bext t d ⟨p.1.val, lt_of_lt_of_le p.1.isLt (by omega)⟩).val : ℕ) : ℤ) - 1
      = (((d p.1).val : ℕ) : ℤ) - 1
    rw [this] <;> rfl
  let d0 : Fin (2*t) → Fin 3 := fun _ => (1 : Fin 3)
  have hL0 := (bLHS t d0).1 ⟨by simp [d0], by simp [d0] <;> omega⟩
  have F0 : bFK Tz (zzE d0) Finset.univ :=
    (bpnn_iff_FK Tz (zzE d0) hTzd).1 ((hP' (bext t d0)).1 hL0)
  have r1 := belim_fwd Tz (zzE d0) _ x1 1 (Finset.mem_univ _) (hz1 d0) F0
  have r2 := belim_fwd T1 (zzE d0) _ x2 1 hx2 (hz2 d0) r1.2
  have r3 := belim_fwd T2 (zzE d0) _ x3 (-1) hx3 (hz3 d0) r2.2
  have r4 := belim_fwd T3 (zzE d0) _ x4 (-1) hx4 (hz4 d0) r3.2
  have chain : ∀ d, bFK Tz (zzE d) Finset.univ ↔ bFK T4 (zzE d) K4 := fun d =>
    (belim_iff Tz (zzE d) Finset.univ x1 1 (Finset.mem_univ _) (hz1 d) r1.1).trans
    ((belim_iff T1 (zzE d) K1 x2 1 hx2 (hz2 d) r2.1).trans
    ((belim_iff T2 (zzE d) K2 x3 (-1) hx3 (hz3 d) r3.1).trans
    (belim_iff T3 (zzE d) K3 x4 (-1) hx4 (hz4 d) r4.1)))
  let Tr : bO t × Bool → bO t × Bool → ℤ := fun u v => T4 (ι u.1, u.2) (ι v.1, v.2)
  have tr : ∀ d, bFK T4 (zzE d) K4 ↔ bFK Tr (zzS d) Finset.univ := fun d => by
    rw [bFK_transport ι K4 hK4 T4 (zzE d), hzι d] <;> exact Iff.rfl
  have F0r : bFK Tr (fun _ => 0) Finset.univ := by
    have := (tr d0).1 r4.2
    have e : zzS d0 = fun _ => 0 := by
      funext o; show (((1 : Fin 3).val : ℕ) : ℤ) - 1 = 0; decide
    rw [e] at this; exact this
  obtain ⟨ρ, hρ⟩ := bshift_nonneg Tr F0r
  let Ta : bO t × Bool → bO t × Bool → ℤ := fun u v => Tr u v + ρ u.1 - ρ v.1
  have hT4le : ∀ q r, T4 q r ≤ Tz q r := fun q r =>
    le_trans (bET_le' T3 x4 (-1) q r) (le_trans (bET_le' T2 x3 (-1) q r)
      (le_trans (bET_le' T1 x2 1 q r) (bET_le' Tz x1 1 q r)))
  have hTad : ∀ u, Ta u u = 0 := by
    intro u
    obtain ⟨ν, h1, _⟩ := r4.2
    have a : ν (ι u.1, u.2) - ν (ι u.1, u.2) ≤ T4 (ι u.1, u.2) (ι u.1, u.2) :=
      h1 (ι u.1, u.2) (ι u.1, u.2) ((hK4 _).2 ⟨u.1, rfl⟩) ((hK4 _).2 ⟨u.1, rfl⟩)
    have b := hT4le (ι u.1, u.2) (ι u.1, u.2)
    have c : Tz (ι u.1, u.2) (ι u.1, u.2) = 0 := by
      show (((T' (ι u.1, u.2) (ι u.1, u.2)).val : ℕ) : ℤ) = 0; simp [hd']
    show T4 (ι u.1, u.2) (ι u.1, u.2) + ρ u.1 - ρ u.1 = 0
    linarith
  have hTad' : ∀ o, Ta (o,false) (o,false) = 0 := fun o => hTad (o,false)
  have hM : (0:ℤ) ≤ 4*(t:ℤ) - 5 := by omega
  have hTfb : ∀ u v, (min (Ta u v) (4*(t:ℤ) - 5)).toNat < 4*t-4 := by
    intro u v
    have h0 : 0 ≤ min (Ta u v) (4*(t:ℤ) - 5) := le_min (hρ u v) hM
    have h1 : min (Ta u v) (4*(t:ℤ) - 5) ≤ 4*(t:ℤ) - 5 := min_le_right _ _
    have h2 : (((min (Ta u v) (4*(t:ℤ) - 5)).toNat : ℕ) : ℤ) = min (Ta u v) (4*(t:ℤ) - 5) :=
      Int.toNat_of_nonneg h0
    omega
  let Tf : bO t × Bool → bO t × Bool → Fin (4*t-4) := fun u v =>
    ⟨(min (Ta u v) (4*(t:ℤ) - 5)).toNat, hTfb u v⟩
  have hTf : (fun u v => (((Tf u v).val : ℕ) : ℤ)) = fun u v => min (Ta u v) (4*(t:ℤ) - 5) := by
    funext u v; exact Int.toNat_of_nonneg (le_min (hρ u v) hM)
  refine ⟨Tf, fun u => ?_, fun d => ?_⟩
  · show (min (Ta u u) (4*(t:ℤ) - 5)).toNat = 0
    simp [hTad u, min_eq_left hM]
  · rw [hTf]
    have key : ((∑ i, ((((d i).val : ℕ) : ℤ) - 1)) = 0 ∧
        (∑ i, max 0 ((((d i).val : ℕ) : ℤ) - 1)) ≤ (t : ℤ) - 1) ↔ bPnn (bW Ta (zzS d)) :=
      (bLHS t d).trans ((hP' (bext t d)).trans ((bpnn_iff_FK Tz (zzE d) hTzd).trans
        ((chain d).trans ((tr d).trans ((bFK_shift Tr (zzS d) ρ).symm.trans
        (bpnn_iff_FK Ta (zzS d) hTad').symm)))))
    constructor
    · intro hL
      exact bpnn_cap Ta (zzS d) (4*(t:ℤ) - 5) hρ hM (bhz t ht d hL) (key.1 hL)
    · intro hP
      exact key.2 (bpnn_mono (fun u v => min (Ta u v) (4*(t:ℤ) - 5)) Ta (zzS d)
        (fun u v => min_le_left _ _) hP)

theorem bpart2 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let test := fun t : ℕ =>
      let I := Fin (2*t)
      let mult := fun i : I => if i.val < 3 then 1 else 2
      let O := (i : I) × Fin (mult i)
      let E := O × Bool
      ∃ table : E → E → Fin (4*t-4),
        (∀ u, (table u u).val = 0) ∧ ∀ digits : I → Fin 3,
          let z := fun i : I => ((digits i).val : ℤ) - 1
          let off := fun (o : O) (bit : Bool) => if bit then z o.1 else 0
          let w := fun (o next : O) (bit side : Bool) =>
            ((table (o,bit) (next,side)).val : ℤ) + off o bit - off next side
          let cost := fun o next => min (min (w o next false false) (w o next false true))
                                      (min (w o next true false) (w o next true true))
          ((∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (t : ℤ)-1) ↔
            ∀ perm : O ≃ O, 0 ≤ ∑ o, cost o (perm o)
    ∀ t : ℕ, 2 ≤ t → test (t+1) → test t) := by
  intro test t ht h
  exact bdesc t ht h

open Finset

def GoodZ (k : ℕ) (z : Fin (2*k) → ℤ) : Prop :=
  (∀ i, -1 ≤ z i ∧ z i ≤ 1) ∧ ∑ i, z i = 0 ∧
    ∀ P : Finset (Fin (2*k)), ∑ i ∈ P, z i ≤ (k : ℤ) - 1

def EncM (k : ℕ) (m : Fin (2*k) → ℕ) (Acc : (Fin (2*k) → ℤ) → Prop) : Prop := (∀ i, 0 < m i) ∧
  ∃ (N : ℕ) (bound : Fin N → Fin N → Option ℤ) (src dst : (i : Fin (2*k)) → Fin (m i) → Fin N)
    (shift : (i : Fin (2*k)) → Fin (m i) → ℤ), ∀ z, Acc z ↔ ∃ H : Fin N → ℤ,
      (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧ ∀ i j, z i = shift i j + H (dst i j) - H (src i j)

lemma encM_of_nat {k : ℕ} {m : Fin (2*k) → ℕ} {Acc : (Fin (2*k) → ℤ) → Prop} (hm : ∀ i, 0 < m i)
    (N : ℕ) (bnd : ℕ → ℕ → Option ℤ) (src dst : (i : Fin (2*k)) → Fin (m i) → ℕ)
    (shift : (i : Fin (2*k)) → Fin (m i) → ℤ)
    (hs : ∀ i j, src i j < N) (hd : ∀ i j, dst i j < N)
    (h : ∀ z, Acc z ↔ ∃ H : ℕ → ℤ, (∀ u v c, u < N → v < N → bnd u v = some c → H v - H u ≤ c) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)) : EncM k m Acc := by
  refine ⟨hm, N, fun u v => bnd u.val v.val, fun i j => ⟨src i j, hs i j⟩, fun i j => ⟨dst i j, hd i j⟩,
    shift, fun z => ?_⟩
  rw [h z]
  constructor
  · rintro ⟨H, hb, hr⟩
    exact ⟨fun u => H u.val, fun u v c huv => hb u.val v.val c u.isLt v.isLt huv, fun i j => hr i j⟩
  · rintro ⟨H, hb, hr⟩
    refine ⟨fun u => if hu : u < N then H ⟨u, hu⟩ else 0, fun u v c hu hv huv => ?_, fun i j => ?_⟩
    · simp only
      rw [dif_pos hu, dif_pos hv]
      exact hb ⟨u, hu⟩ ⟨v, hv⟩ c huv
    · simp only
      rw [dif_pos (hs i j), dif_pos (hd i j)]
      exact hr i j

section U2
variable (k : ℕ)

def zq2 (z : Fin (2*k) → ℤ) (l : ℕ) : ℤ := if h : l < 2*k then z ⟨l, h⟩ else 0

def xn2 (j : ℕ) : ℕ := if j = 0 ∨ 2*k ≤ j then 0 else j
def tn2 (j : ℕ) : ℕ := if j = 0 then 0 else 2*k - 1 + j
def dn2 (i : ℕ) : ℕ := if i = 0 then 1 else 4*k - 2 + i

def bnd2 (u v : ℕ) : Option ℤ :=
  if u < 2*k ∧ v < 2*k ∧ (v = u+1 ∨ u = v+1 ∨ (u = 0 ∧ v = 2*k-1) ∨ (u = 2*k-1 ∧ v = 0)) then some 1
  else if (u = 2*k ∧ (v = 0 ∨ v = 1)) ∨ (2*k < u ∧ u ≤ 4*k-2 ∧ (v = u - 1 ∨ v = u + 2*k - 2)) then some 0
  else if v = 4*k-2 ∧ (u = 0 ∨ u = 2*k-1) then some ((k:ℤ)-1)
  else none

def m2 (i : Fin (2*k)) : ℕ := if i.val = 0 ∨ i.val = 2*k-1 then 1 else 2

def src2 (i : Fin (2*k)) (j : Fin (m2 k i)) : ℕ := if j.val = 0 then xn2 k i.val else tn2 k i.val
def dst2 (i : Fin (2*k)) (j : Fin (m2 k i)) : ℕ := if j.val = 0 then xn2 k (i.val+1) else dn2 k i.val

def Sx2 (z : Fin (2*k) → ℤ) (j : ℕ) : ℤ := ∑ l ∈ range j, zq2 k z l
def Sp2 (z : Fin (2*k) → ℤ) (j : ℕ) : ℤ := ∑ l ∈ range j, max 0 (zq2 k z l)
def Hq2 (z : Fin (2*k) → ℤ) (c : ℕ) : ℤ :=
  if c < 2*k then Sx2 k z c else if c ≤ 4*k-2 then Sp2 k z (c - (2*k-1))
  else Sp2 k z (c - (4*k-2)) + zq2 k z (c - (4*k-2))

end U2

lemma src2_zero (k : ℕ) (i : Fin (2*k)) (j : Fin (m2 k i)) (h : j.val = 0) :
    src2 k i j = xn2 k i.val := by unfold src2; rw [if_pos h]
lemma dst2_zero (k : ℕ) (i : Fin (2*k)) (j : Fin (m2 k i)) (h : j.val = 0) :
    dst2 k i j = xn2 k (i.val+1) := by unfold dst2; rw [if_pos h]
lemma src2_one (k : ℕ) (i : Fin (2*k)) (j : Fin (m2 k i)) (h : j.val ≠ 0) :
    src2 k i j = tn2 k i.val := by unfold src2; rw [if_neg h]
lemma dst2_one (k : ℕ) (i : Fin (2*k)) (j : Fin (m2 k i)) (h : j.val ≠ 0) :
    dst2 k i j = dn2 k i.val := by unfold dst2; rw [if_neg h]

lemma xn2_lt (k j : ℕ) (h : j < 2*k) : xn2 k j = j := by unfold xn2; split_ifs <;> omega
lemma xn2_top (k : ℕ) : xn2 k (2*k) = 0 := by unfold xn2; rw [if_pos (Or.inr le_rfl)]

lemma tn2_zero (k : ℕ) : tn2 k 0 = 0 := by unfold tn2; rw [if_pos rfl]
lemma tn2_pos (k j : ℕ) (h : j ≠ 0) : tn2 k j = 2*k - 1 + j := by unfold tn2; rw [if_neg h]
lemma dn2_zero (k : ℕ) : dn2 k 0 = 1 := by unfold dn2; rw [if_pos rfl]
lemma dn2_pos (k j : ℕ) (h : j ≠ 0) : dn2 k j = 4*k - 2 + j := by unfold dn2; rw [if_neg h]

lemma zq2_fin (k : ℕ) (z : Fin (2*k) → ℤ) (i : Fin (2*k)) : zq2 k z i.val = z i := by
  unfold zq2; rw [dif_pos i.isLt]

lemma m2_pos (k : ℕ) (i : Fin (2*k)) : 0 < m2 k i := by unfold m2; split_ifs <;> omega

lemma sum_m2 (k : ℕ) (hk : 2 ≤ k) : ∑ i, m2 k i = 4*k-2 := by
  have e : ∑ i, m2 k i = ∑ i : Fin (2*k), (fun l : ℕ => if l = 0 ∨ l = 2*k-1 then 1 else 2) i.val := rfl
  rw [e, Fin.sum_univ_eq_sum_range (fun l : ℕ => if l = 0 ∨ l = 2*k-1 then 1 else 2) (2*k)]
  have h1 := Finset.sum_range_succ (fun l : ℕ => if l = 0 ∨ l = 2*k-1 then 1 else 2) (2*k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)] at h1
  rw [h1]
  have h2 := Finset.sum_range_succ' (fun l : ℕ => if l = 0 ∨ l = 2*k-1 then 1 else 2) (2*k-2)
  rw [show 2*k-2+1 = 2*k-1 by omega] at h2
  rw [h2]
  have h3 : ∑ i ∈ range (2*k-2), (fun l : ℕ => if l = 0 ∨ l = 2*k-1 then 1 else 2) (i+1)
      = ∑ i ∈ range (2*k-2), 2 := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    simp only
    rw [if_neg (by omega)]
  rw [h3, sum_const, card_range, if_pos (Or.inl rfl), if_pos (Or.inr rfl), smul_eq_mul]
  omega

lemma src2_lt (k : ℕ) (hk : 2 ≤ k) (i : Fin (2*k)) (j : Fin (m2 k i)) : src2 k i j < 6*k := by
  have := i.isLt
  unfold src2 xn2 tn2; split_ifs <;> omega

lemma dst2_lt (k : ℕ) (hk : 2 ≤ k) (i : Fin (2*k)) (j : Fin (m2 k i)) : dst2 k i j < 6*k := by
  have := i.isLt
  unfold dst2 xn2 dn2; split_ifs <;> omega

lemma sound2 (k : ℕ) (hk : 2 ≤ k) (z : Fin (2*k) → ℤ) (H : ℕ → ℤ)
    (hb : ∀ u v c, u < 6*k → v < 6*k → bnd2 k u v = some c → H v - H u ≤ c)
    (hr : ∀ i j, z i = 0 + H (dst2 k i j) - H (src2 k i j)) : GoodZ k z := by
  have B1 : ∀ u v, u < 2*k → v < 2*k →
      (v = u+1 ∨ u = v+1 ∨ (u = 0 ∧ v = 2*k-1) ∨ (u = 2*k-1 ∧ v = 0)) → H v - H u ≤ 1 := by
    intro u v hu hv h
    exact hb u v 1 (by omega) (by omega) (by unfold bnd2; rw [if_pos ⟨hu, hv, h⟩])
  have B0 : ∀ u v, ((u = 2*k ∧ (v = 0 ∨ v = 1)) ∨
      (2*k < u ∧ u ≤ 4*k-2 ∧ (v = u - 1 ∨ v = u + 2*k - 2))) → H v - H u ≤ 0 := by
    intro u v h
    refine hb u v 0 (by omega) (by omega) ?_
    unfold bnd2
    split_ifs <;> first | rfl | (exfalso; omega)
  have B3 : ∀ u, (u = 0 ∨ u = 2*k-1) → H (4*k-2) - H u ≤ (k:ℤ)-1 := by
    intro u h
    refine hb u (4*k-2) _ (by omega) (by omega) ?_
    unfold bnd2
    split_ifs <;> first | rfl | (exfalso; omega)
  have hXi : ∀ i : Fin (2*k), z i = H (xn2 k (i.val+1)) - H (xn2 k i.val) := by
    intro i
    have h := hr i ⟨0, m2_pos k i⟩
    rw [src2_zero k i _ rfl, dst2_zero k i _ rfl] at h
    linarith
  have hTi : ∀ i : Fin (2*k), i.val ≠ 0 → i.val ≠ 2*k-1 → z i = H (dn2 k i.val) - H (tn2 k i.val) := by
    intro i h0 h1
    have h2 : 1 < m2 k i := by unfold m2; split_ifs <;> omega
    have h := hr i ⟨1, h2⟩
    rw [src2_one k i _ Nat.one_ne_zero, dst2_one k i _ Nat.one_ne_zero] at h
    linarith
  refine ⟨fun i => ?_, ?_, fun P => ?_⟩
  · have hz := hXi i
    have hi := i.isLt
    rcases Nat.lt_or_ge (i.val+1) (2*k) with h | h
    · rw [xn2_lt k _ h, xn2_lt k _ (by omega)] at hz
      have a1 := B1 i.val (i.val+1) (by omega) h (Or.inl rfl)
      have a2 := B1 (i.val+1) i.val h (by omega) (Or.inr (Or.inl rfl))
      constructor <;> linarith
    · have e : i.val + 1 = 2*k := by omega
      have e2 : i.val = 2*k-1 := by omega
      rw [e, xn2_top, xn2_lt k _ (by omega), e2] at hz
      have a1 := B1 (2*k-1) 0 (by omega) (by omega) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      have a2 := B1 0 (2*k-1) (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      constructor <;> linarith
  · calc ∑ i, z i = ∑ i : Fin (2*k), (fun l : ℕ => H (xn2 k (l+1)) - H (xn2 k l)) i.val :=
          sum_congr rfl (fun i _ => hXi i)
      _ = ∑ l ∈ range (2*k), (H (xn2 k (l+1)) - H (xn2 k l)) :=
          Fin.sum_univ_eq_sum_range (fun l : ℕ => H (xn2 k (l+1)) - H (xn2 k l)) (2*k)
      _ = H (xn2 k (2*k)) - H (xn2 k 0) := Finset.sum_range_sub (fun l => H (xn2 k l)) (2*k)
      _ = 0 := by rw [xn2_top, xn2_lt k 0 (by omega)]; ring
  ·
    have hT : ∀ l, l < 2*k-1 → max 0 (zq2 k z l) ≤ H (tn2 k (l+1)) - H (tn2 k l) := by
      intro l hl
      have hl2 : l < 2*k := by omega
      have ez : zq2 k z l = z ⟨l, hl2⟩ := by unfold zq2; rw [dif_pos hl2]
      have et1 : tn2 k (l+1) = 2*k + l := by rw [tn2_pos k (l+1) (by omega)]; omega
      rw [et1, ez]
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · subst h0
        rw [tn2_zero]
        have a1 := B0 (2*k+0) 0 (Or.inl ⟨by omega, Or.inl rfl⟩)
        have a2 := B0 (2*k+0) 1 (Or.inl ⟨by omega, Or.inr rfl⟩)
        have h' : z ⟨0, hl2⟩ = H (xn2 k (0+1)) - H (xn2 k 0) := hXi ⟨0, hl2⟩
        rw [xn2_lt k (0+1) (by omega), xn2_lt k 0 (by omega), zero_add] at h'
        exact max_le (by linarith) (by linarith)
      · rw [tn2_pos k l (by omega)]
        have a1 := B0 (2*k+l) (2*k-1+l) (Or.inr ⟨by omega, by omega, Or.inl (by omega)⟩)
        have a2 := B0 (2*k+l) (4*k-2+l) (Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩)
        have a3 : z ⟨l, hl2⟩ = H (dn2 k l) - H (tn2 k l) :=
          hTi ⟨l, hl2⟩ (show l ≠ 0 by omega) (show l ≠ 2*k-1 by omega)
        rw [dn2_pos k l (by omega), tn2_pos k l (by omega)] at a3
        exact max_le (by linarith) (by linarith)
    have hsum1 : ∑ l ∈ range (2*k-1), max 0 (zq2 k z l) ≤ H (tn2 k (2*k-1)) - H (tn2 k 0) := by
      calc ∑ l ∈ range (2*k-1), max 0 (zq2 k z l)
          ≤ ∑ l ∈ range (2*k-1), (H (tn2 k (l+1)) - H (tn2 k l)) :=
            sum_le_sum (fun l hl => hT l (mem_range.mp hl))
        _ = _ := Finset.sum_range_sub (fun l => H (tn2 k l)) _
    have et1 : tn2 k (2*k-1) = 4*k-2 := by rw [tn2_pos k _ (by omega)]; omega
    have et0 : tn2 k 0 = 0 := tn2_zero k
    rw [et1, et0] at hsum1
    have hc1 := B3 0 (Or.inl rfl)
    have hc2 := B3 (2*k-1) (Or.inr rfl)
    have hlast : zq2 k z (2*k-1) = H 0 - H (2*k-1) := by
      have hl2 : 2*k-1 < 2*k := by omega
      have h := hXi ⟨2*k-1, hl2⟩
      have h' : z ⟨2*k-1, hl2⟩ = H (xn2 k (2*k-1+1)) - H (xn2 k (2*k-1)) := h
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k), xn2_top, xn2_lt k _ hl2] at h'
      unfold zq2; rw [dif_pos hl2]; exact h'
    have key : ∑ l ∈ range (2*k), max 0 (zq2 k z l) ≤ (k:ℤ) - 1 := by
      have h1 := Finset.sum_range_succ (fun l => max 0 (zq2 k z l)) (2*k-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*k)] at h1
      rw [h1]
      rcases le_or_gt (zq2 k z (2*k-1)) 0 with hneg | hpos
      · rw [max_eq_left hneg]; linarith
      · rw [max_eq_right hpos.le]; linarith
    have e3 : ∑ i, max 0 (z i) = ∑ l ∈ range (2*k), max 0 (zq2 k z l) := by
      rw [← Fin.sum_univ_eq_sum_range (fun l => max 0 (zq2 k z l)) (2*k)]
      exact sum_congr rfl (fun i _ => by rw [zq2_fin])
    calc ∑ i ∈ P, z i ≤ ∑ i ∈ P, max 0 (z i) := sum_le_sum (fun i _ => le_max_right _ _)
      _ ≤ ∑ i, max 0 (z i) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun i _ _ => le_max_left _ _)
      _ ≤ (k:ℤ) - 1 := by rw [e3]; exact key

lemma Sx2_succ (k : ℕ) (z : Fin (2*k) → ℤ) (j : ℕ) : Sx2 k z (j+1) = Sx2 k z j + zq2 k z j := by
  unfold Sx2; rw [sum_range_succ]
lemma Sp2_succ (k : ℕ) (z : Fin (2*k) → ℤ) (j : ℕ) :
    Sp2 k z (j+1) = Sp2 k z j + max 0 (zq2 k z j) := by
  unfold Sp2; rw [sum_range_succ]
lemma Sx2_zero (k : ℕ) (z : Fin (2*k) → ℤ) : Sx2 k z 0 = 0 := by unfold Sx2; simp
lemma Sp2_zero (k : ℕ) (z : Fin (2*k) → ℤ) : Sp2 k z 0 = 0 := by unfold Sp2; simp
lemma Hq2_lt (k : ℕ) (z : Fin (2*k) → ℤ) (c : ℕ) (h : c < 2*k) : Hq2 k z c = Sx2 k z c := by
  unfold Hq2; rw [if_pos h]
lemma Hq2_mid (k : ℕ) (z : Fin (2*k) → ℤ) (c : ℕ) (h1 : 2*k ≤ c) (h2 : c ≤ 4*k-2) :
    Hq2 k z c = Sp2 k z (c - (2*k-1)) := by
  unfold Hq2; rw [if_neg (by omega), if_pos h2]
lemma Hq2_hi (k : ℕ) (z : Fin (2*k) → ℤ) (c : ℕ) (h1 : 2*k ≤ c) (h2 : 4*k-2 < c) :
    Hq2 k z c = Sp2 k z (c - (4*k-2)) + zq2 k z (c - (4*k-2)) := by
  unfold Hq2; rw [if_neg (by omega), if_neg (by omega)]

lemma compl2 (k : ℕ) (hk : 2 ≤ k) (z : Fin (2*k) → ℤ) (hz : GoodZ k z) :
    (∀ u v c, u < 6*k → v < 6*k → bnd2 k u v = some c → Hq2 k z v - Hq2 k z u ≤ c) ∧
    ∀ i j, z i = 0 + Hq2 k z (dst2 k i j) - Hq2 k z (src2 k i j) := by
  have zb : ∀ l, -1 ≤ zq2 k z l ∧ zq2 k z l ≤ 1 := by
    intro l; unfold zq2; split_ifs
    · exact hz.1 _
    · norm_num
  have Sx2_top : Sx2 k z (2*k) = 0 := by
    unfold Sx2
    rw [← Fin.sum_univ_eq_sum_range (fun l => zq2 k z l) (2*k)]
    simp only [zq2_fin]
    exact hz.2.1
  have Sp2_top : Sp2 k z (2*k) ≤ (k:ℤ) - 1 := by
    unfold Sp2
    rw [← Fin.sum_univ_eq_sum_range (fun l => max 0 (zq2 k z l)) (2*k)]
    simp only [zq2_fin]
    have e : ∑ i, max 0 (z i) = ∑ i, (if 0 < z i then z i else 0) := by
      apply sum_congr rfl
      intro i _
      split_ifs with h
      · exact max_eq_right h.le
      · exact max_eq_left (not_lt.mp h)
    rw [e, ← sum_filter]
    exact hz.2.2 _
  have hS : Sx2 k z (2*k-1) + zq2 k z (2*k-1) = 0 := by
    rw [← Sx2_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]; exact Sx2_top
  have hP : Sp2 k z (2*k-1) + max 0 (zq2 k z (2*k-1)) ≤ (k:ℤ) - 1 := by
    rw [← Sp2_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2*k)]; exact Sp2_top
  have Hq20 : Hq2 k z 0 = 0 := by rw [Hq2_lt k z 0 (by omega), Sx2_zero]
  refine ⟨fun u v c hu hv h => ?_, fun i j => ?_⟩
  · unfold bnd2 at h
    split_ifs at h with h1 h2 h3
    · obtain rfl : (1:ℤ) = c := Option.some.inj h
      rw [Hq2_lt k z u h1.1, Hq2_lt k z v h1.2.1]
      rcases h1.2.2 with e | e | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · subst e; rw [Sx2_succ]; linarith [zb u]
      · subst e; rw [Sx2_succ]; linarith [zb v]
      · subst e1 e2; rw [Sx2_zero]; linarith [zb (2*k-1)]
      · subst e1 e2; rw [Sx2_zero]; linarith [zb (2*k-1)]
    · obtain rfl : (0:ℤ) = c := Option.some.inj h
      rcases h2 with ⟨e1, e2 | e2⟩ | ⟨g1, g2, e | e⟩
      · subst e1 e2
        rw [Hq20, Hq2_mid k z (2*k) le_rfl (by omega), show 2*k - (2*k-1) = 0+1 by omega, Sp2_succ,
          Sp2_zero]
        linarith [le_max_left 0 (zq2 k z 0)]
      · subst e1 e2
        rw [Hq2_lt k z 1 (by omega), Hq2_mid k z (2*k) le_rfl (by omega),
          show 2*k - (2*k-1) = 0+1 by omega, Sp2_succ, Sp2_zero, show (1:ℕ) = 0+1 from rfl, Sx2_succ,
          Sx2_zero]
        linarith [le_max_right 0 (zq2 k z 0)]
      · subst e
        rw [Hq2_mid k z u (by omega) g2, Hq2_mid k z (u-1) (by omega) (by omega),
          show u - (2*k-1) = (u-1-(2*k-1)) + 1 by omega, Sp2_succ]
        linarith [le_max_left 0 (zq2 k z (u-1-(2*k-1)))]
      · subst e
        rw [Hq2_mid k z u (by omega) g2, Hq2_hi k z (u+2*k-2) (by omega) (by omega),
          show u + 2*k - 2 - (4*k-2) = u - 2*k by omega, show u - (2*k-1) = (u-2*k) + 1 by omega,
          Sp2_succ]
        linarith [le_max_right 0 (zq2 k z (u-2*k))]
    · obtain rfl : ((k:ℤ)-1) = c := Option.some.inj h
      obtain ⟨e1, e2 | e2⟩ := h3
      · subst e1 e2
        rw [Hq20, Hq2_mid k z (4*k-2) (by omega) le_rfl, show 4*k-2-(2*k-1) = 2*k-1 by omega]
        linarith [le_max_left 0 (zq2 k z (2*k-1))]
      · subst e1 e2
        rw [Hq2_lt k z (2*k-1) (by omega), Hq2_mid k z (4*k-2) (by omega) le_rfl,
          show 4*k-2-(2*k-1) = 2*k-1 by omega]
        linarith [le_max_right 0 (zq2 k z (2*k-1))]
  · have hi := i.isLt
    have Hq2_xn : ∀ j, j ≤ 2*k → Hq2 k z (xn2 k j) = Sx2 k z j := by
      intro j hj
      rcases Nat.lt_or_ge j (2*k) with h | h
      · rw [xn2_lt k j h, Hq2_lt k z j h]
      · have : j = 2*k := by omega
        subst this
        rw [xn2_top, Hq20, Sx2_top]
    by_cases hj : j.val = 0
    · rw [src2_zero k i j hj, dst2_zero k i j hj, Hq2_xn _ (by omega), Hq2_xn _ (by omega), Sx2_succ,
        zq2_fin]
      ring
    · have hjl := j.isLt
      have hc : ¬ (i.val = 0 ∨ i.val = 2*k-1) := by
        intro hc
        have hm1 : m2 k i = 1 := by unfold m2; rw [if_pos hc]
        have h2 : j.val < 1 := lt_of_lt_of_eq hjl hm1
        omega
      rw [src2_one k i j hj, dst2_one k i j hj, dn2_pos k _ (by omega), tn2_pos k _ (by omega)]
      rw [Hq2_hi k z _ (by omega) (by omega), Hq2_mid k z _ (by omega) (by omega),
        show 4*k-2+i.val-(4*k-2) = i.val by omega, show 2*k-1+i.val-(2*k-1) = i.val by omega, zq2_fin]
      ring

theorem upper_2 (k : ℕ) (hk : 2 ≤ k) : ∃ m, EncM k m (GoodZ k) ∧ ∑ i, m i = 4*k-2 := by
  refine ⟨m2 k, encM_of_nat (m2_pos k) (6*k) (bnd2 k) (src2 k) (dst2 k)
    (fun _ _ => 0) (src2_lt k hk) (dst2_lt k hk) ?_, sum_m2 k hk⟩
  intro z
  constructor
  · intro hz
    exact ⟨Hq2 k z, compl2 k hk z hz⟩
  · rintro ⟨H, hb, hr⟩
    exact sound2 k hk z H hb hr

lemma encM_of_types {k : ℕ} {m : Fin (2*k) → ℕ} {Acc : (Fin (2*k) → ℤ) → Prop} (hm : ∀ i, 0 < m i)
    {Nd : Type} [Fintype Nd] (bnd : Nd → Nd → Option ℤ) (src dst : (i : Fin (2*k)) → Fin (m i) → Nd)
    (shift : (i : Fin (2*k)) → Fin (m i) → ℤ)
    (h : ∀ z, Acc z ↔ ∃ H : Nd → ℤ, (∀ u v c, bnd u v = some c → H v - H u ≤ c) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)) : EncM k m Acc := by
  let e := Fintype.equivFin Nd
  refine ⟨hm, Fintype.card Nd, fun u v => bnd (e.symm u) (e.symm v), fun i j => e (src i j),
    fun i j => e (dst i j), shift, fun z => ?_⟩
  rw [h z]
  constructor
  · rintro ⟨H, hb, hr⟩
    refine ⟨fun u => H (e.symm u), fun u v c huv => hb _ _ c huv, fun i j => ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hr i j
  · rintro ⟨H, hb, hr⟩
    refine ⟨fun u => H (e u), fun u v c huv => ?_, fun i j => hr i j⟩
    have := hb (e u) (e v) c (by simp only [Equiv.symm_apply_apply]; exact huv)
    exact this

lemma possum_of_good {k : ℕ} (z : Fin (2*k) → ℤ) (hz : GoodZ k z) :
    ∑ i, max 0 (z i) ≤ (k:ℤ) - 1 := by
  classical
  have e : ∑ i, max 0 (z i) = ∑ i, (if 0 < z i then z i else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · exact max_eq_right h.le
    · exact max_eq_left (not_lt.mp h)
  rw [e, ← Finset.sum_filter]
  exact hz.2.2 _

lemma good_of {k : ℕ} (z : Fin (2*k) → ℤ) (h1 : ∀ i, -1 ≤ z i ∧ z i ≤ 1) (h2 : ∑ i, z i = 0)
    (h3 : ∑ i, max 0 (z i) ≤ (k:ℤ) - 1) : GoodZ k z :=
  ⟨h1, h2, fun P => (Finset.sum_le_sum (fun i _ => le_max_right 0 (z i))).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
      (fun i _ _ => le_max_left 0 (z i))).trans h3)⟩

noncomputable def cW {O : Type} (T : O × Bool → O × Bool → ℤ) (zo : O → ℤ) (o n : O) : ℤ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let off := fun (o : O) (bit : Bool) => if bit then zo o else 0
  let w := fun (o next : O) (bit side : Bool) => T (o,bit) (next,side) + off o bit - off next side
  min (min (w o n false false) (w o n false true)) (min (w o n true false) (w o n true true))

lemma cW_eq {O : Type} (T : O × Bool → O × Bool → ℤ) (zo : O → ℤ) (o n : O) :
    cW T zo o n = min (min (T (o,false) (n,false)) (T (o,false) (n,true) - zo n))
      (min (T (o,true) (n,false) + zo o) (T (o,true) (n,true) + zo o - zo n)) := by
  simp [cW]

lemma enc_core {k : ℕ} (m : Fin (2*k) → ℕ) (hm : ∀ i, 0 < m i)
    (T : ((i : Fin (2*k)) × Fin (m i)) × Bool → ((i : Fin (2*k)) × Fin (m i)) × Bool → ℤ)
    (hd : ∀ u, T u u = 0)
    (hc : ∀ z : Fin (2*k) → ℤ, (∀ i, -1 ≤ z i ∧ z i ≤ 1) →
      (((∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (k:ℤ)-1) ↔
        ∀ perm : ((i : Fin (2*k)) × Fin (m i)) ≃ ((i : Fin (2*k)) × Fin (m i)),
          0 ≤ ∑ o, cW T (fun o => z o.1) o (perm o))) :
    EncM k m (GoodZ k) := by
  classical
  have hself : ∀ (zo : ((i : Fin (2*k)) × Fin (m i)) → ℤ) o, cW T zo o o ≤ 0 := by
    intro zo o
    rw [cW_eq, hd]
    exact (min_le_left _ _).trans (min_le_left _ _)
  refine encM_of_types hm (fun u v => some (if u.1 = v.1 then min (T u v) 1 else T u v))
    (fun i j => ((⟨i, j⟩ : (i : Fin (2*k)) × Fin (m i)), false))
    (fun i j => ((⟨i, j⟩ : (i : Fin (2*k)) × Fin (m i)), true)) (fun _ _ => 0) (fun z => ?_)
  constructor
  · intro hz
    have ht := hz.1
    obtain ⟨φ, hφ⟩ := (perm_iff_pot (cW T (fun o => z o.1)) (hself _)).mp
      ((hc z ht).mp ⟨hz.2.1, possum_of_good z hz⟩)
    refine ⟨fun q => φ q.1 + (if q.2 then z q.1.1 else 0), fun u v c huv => ?_, fun i j => ?_⟩
    · obtain ⟨o, b⟩ := u
      obtain ⟨n, s⟩ := v
      have hcv := hφ o n
      rw [cW_eq] at hcv
      have c1 : φ n - φ o ≤ T (o,false) (n,false) := hcv.trans ((min_le_left _ _).trans (min_le_left _ _))
      have c2 : φ n - φ o ≤ T (o,false) (n,true) - z n.1 :=
        hcv.trans ((min_le_left _ _).trans (min_le_right _ _))
      have c3 : φ n - φ o ≤ T (o,true) (n,false) + z o.1 :=
        hcv.trans ((min_le_right _ _).trans (min_le_left _ _))
      have c4 : φ n - φ o ≤ T (o,true) (n,true) + z o.1 - z n.1 :=
        hcv.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : (φ n + (if s then z n.1 else 0)) - (φ o + (if b then z o.1 else 0)) ≤ T (o,b) (n,s) := by
        cases b <;> cases s <;> simp <;> linarith
      obtain rfl := Option.some.inj huv
      show (φ n + (if s then z n.1 else 0)) - (φ o + (if b then z o.1 else 0)) ≤
        (if o = n then min (T (o,b) (n,s)) 1 else T (o,b) (n,s))
      by_cases he : o = n
      · rw [if_pos he]
        refine le_min h1 ?_
        subst he
        have := ht o.1
        cases b <;> cases s <;> simp <;> linarith
      · rw [if_neg he]
        exact h1
    · show z i = 0 + (φ ⟨i, j⟩ + (if true then z i else 0)) - (φ ⟨i, j⟩ + (if false then z i else 0))
      simp
  · rintro ⟨H, hb, hr⟩
    have hrd : ∀ o : ((i : Fin (2*k)) × Fin (m i)), H (o, true) = H (o, false) + z o.1 := by
      intro o
      have h : z o.1 = 0 + H (o, true) - H (o, false) := hr o.1 o.2
      linarith
    have hbd : ∀ u v, H v - H u ≤ T u v := by
      intro u v
      have h := hb u v _ rfl
      split_ifs at h
      · exact h.trans (min_le_left _ _)
      · exact h
    have htern : ∀ i, -1 ≤ z i ∧ z i ≤ 1 := by
      intro i
      have e : H (⟨i, ⟨0, hm i⟩⟩, true) = H (⟨i, ⟨0, hm i⟩⟩, false) + z i := hrd ⟨i, ⟨0, hm i⟩⟩
      have b1 : H (⟨i, ⟨0, hm i⟩⟩, true) - H (⟨i, ⟨0, hm i⟩⟩, false) ≤
          min (T (⟨i, ⟨0, hm i⟩⟩, false) (⟨i, ⟨0, hm i⟩⟩, true)) 1 := by
        have h := hb (⟨i, ⟨0, hm i⟩⟩, false) (⟨i, ⟨0, hm i⟩⟩, true) _ rfl
        rwa [if_pos rfl] at h
      have b2 : H (⟨i, ⟨0, hm i⟩⟩, false) - H (⟨i, ⟨0, hm i⟩⟩, true) ≤
          min (T (⟨i, ⟨0, hm i⟩⟩, true) (⟨i, ⟨0, hm i⟩⟩, false)) 1 := by
        have h := hb (⟨i, ⟨0, hm i⟩⟩, true) (⟨i, ⟨0, hm i⟩⟩, false) _ rfl
        rwa [if_pos rfl] at h
      have b3 := min_le_right (T (⟨i, ⟨0, hm i⟩⟩, false) (⟨i, ⟨0, hm i⟩⟩, true)) 1
      have b4 := min_le_right (T (⟨i, ⟨0, hm i⟩⟩, true) (⟨i, ⟨0, hm i⟩⟩, false)) 1
      constructor <;> linarith
    have hpot : ∀ o n, H (n,false) - H (o,false) ≤ cW T (fun o => z o.1) o n := by
      intro o n
      rw [cW_eq]
      show _ ≤ min (min (T (o,false) (n,false)) (T (o,false) (n,true) - z n.1))
        (min (T (o,true) (n,false) + z o.1) (T (o,true) (n,true) + z o.1 - z n.1))
      have a1 := hbd (o,false) (n,false)
      have a2 := hbd (o,false) (n,true)
      have a3 := hbd (o,true) (n,false)
      have a4 := hbd (o,true) (n,true)
      have e1 := hrd o
      have e2 := hrd n
      refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> linarith
    have hperm := fun σ => perm_nonneg (cW T (fun o => z o.1)) (fun o => H (o,false)) hpot σ
    obtain ⟨h2, h3⟩ := (hc z htern).mpr hperm
    exact good_of z htern h2 h3

theorem upper_3 (k : ℕ) (hk : 2 ≤ k) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let test := fun t : ℕ =>
  let I := Fin (2*t)
  let mult := fun i : I => if i.val < 3 then 1 else 2
  let O := (i : I) × Fin (mult i)
  let E := O × Bool
  ∃ table : E → E → Fin (4*t-4),
    (∀ u, (table u u).val = 0) ∧ ∀ digits : I → Fin 3,
      let z := fun i : I => ((digits i).val : ℤ) - 1
      let off := fun (o : O) (bit : Bool) => if bit then z o.1 else 0
      let w := fun (o next : O) (bit side : Bool) =>
        ((table (o,bit) (next,side)).val : ℤ) + off o bit - off next side
      let cost := fun o next => min (min (w o next false false) (w o next false true))
                                  (min (w o next true false) (w o next true true))
      ((∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (t : ℤ)-1) ↔
        ∀ perm : O ≃ O, 0 ≤ ∑ o, cost o (perm o)
test k → ∃ m : Fin (2*k) → ℕ, EncM k m (GoodZ k) ∧ ∑ i, m i = 4*k-3) := by
  intro test htest
  obtain ⟨table, hdiag, hcond⟩ := htest
  refine ⟨fun i => @ite ℕ (i.val < 3) (Classical.propDecidable _) 1 2, ?_, ?_⟩
  · refine enc_core _ (fun i => by
        show 0 < @ite ℕ (i.val < 3) (Classical.propDecidable _) 1 2
        split_ifs <;> omega)
      (fun u v => ((table u v).val : ℤ)) (fun u => by simp [hdiag u]) ?_
    intro z hz
    obtain ⟨d, rfl⟩ : ∃ d : Fin (2*k) → Fin 3, z = fun i => ((d i).val : ℤ) - 1 :=
      ⟨fun i => ⟨(z i + 1).toNat, by have := hz i; omega⟩, funext fun i => by
        show z i = (((z i + 1).toNat : ℕ) : ℤ) - 1
        have := hz i
        omega⟩
    exact hcond d
  · have e : ∑ i : Fin (2*k), @ite ℕ (i.val < 3) (Classical.propDecidable _) 1 2 =
        ∑ i : Fin (2*k), (fun l : ℕ => @ite ℕ (l < 3) (Classical.propDecidable _) 1 2) i.val := rfl
    rw [e, Fin.sum_univ_eq_sum_range (fun l : ℕ => @ite ℕ (l < 3) (Classical.propDecidable _) 1 2) (2*k),
      show 2*k = 3 + (2*k-3) by omega, Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range 3, (fun l : ℕ => @ite ℕ (l < 3) (Classical.propDecidable _) 1 2) x =
        ∑ x ∈ Finset.range 3, 1 :=
      Finset.sum_congr rfl (fun x hx => if_pos (Finset.mem_range.mp hx))
    have h2 : ∑ x ∈ Finset.range (2*k-3),
        (fun l : ℕ => @ite ℕ (l < 3) (Classical.propDecidable _) 1 2) (3 + x) =
        ∑ x ∈ Finset.range (2*k-3), 2 :=
      Finset.sum_congr rfl (fun x _ => if_neg (by omega))
    rw [h1, h2, Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range, smul_eq_mul,
      smul_eq_mul]
    omega

namespace R

open Finset

def GoodZ (k : ℕ) (z : Fin (2*k) → ℤ) : Prop :=
  (∀ i, -1 ≤ z i ∧ z i ≤ 1) ∧ ∑ i, z i = 0 ∧
    ∀ P : Finset (Fin (2*k)), ∑ i ∈ P, z i ≤ (k : ℤ) - 1

def EncP (k g r : ℕ) (Acc : (Fin (2*k) → ℤ) → Prop) : Prop :=
  ∃ (N : ℕ) (label : Fin r → Fin (2*k)) (src dst : Fin r → Fin N)
      (shift : Fin r → ℤ) (bound : Fin N → Fin N → Option ℤ) (part : Fin r → Fin g),
      Function.Surjective label ∧ Function.Surjective part ∧
      (∀ a b', part a = part b' ↔ Relation.EqvGen
        (fun u v => ∃ t : Fin r, src t = u ∧ dst t = v) (src a) (src b')) ∧
      ∀ z, Acc z ↔ ∃ H : Fin N → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ a, z (label a) = shift a + H (dst a) - H (src a)

lemma encP_congr {k g r : ℕ} {A B : (Fin (2*k) → ℤ) → Prop} (h : ∀ z, A z ↔ B z)
    (hA : EncP k g r A) : EncP k g r B := by
  obtain ⟨N, label, src, dst, shift, bound, part, h1, h2, h3, h4⟩ := hA
  exact ⟨N, label, src, dst, shift, bound, part, h1, h2, h3, fun z => (h z).symm.trans (h4 z)⟩

def omin : Option ℤ → Option ℤ → Option ℤ
  | none, y => y
  | some a, none => some a
  | some a, some b => some (min a b)

lemma omin_some {x y : Option ℤ} {c : ℤ} (h : omin x y = some c) : x = some c ∨ y = some c := by
  match x, y, h with
  | none, y, h => exact Or.inr h
  | some a, none, h => exact Or.inl h
  | some a, some b, h =>
    simp only [omin, Option.some.injEq] at h
    rcases min_choice a b with h' | h'
    · left; rw [← h, h']
    · right; rw [← h, h']

lemma om_l {x y : Option ℤ} {b : ℤ} (hx : ∃ c, x = some c ∧ c ≤ b) :
    ∃ c, omin x y = some c ∧ c ≤ b := by
  obtain ⟨c, rfl, hc⟩ := hx
  cases y with
  | none => exact ⟨c, rfl, hc⟩
  | some d => exact ⟨min c d, rfl, (min_le_left _ _).trans hc⟩

lemma om_r {x y : Option ℤ} {b : ℤ} (hy : ∃ c, y = some c ∧ c ≤ b) :
    ∃ c, omin x y = some c ∧ c ≤ b := by
  obtain ⟨c, rfl, hc⟩ := hy
  cases x with
  | none => exact ⟨c, rfl, hc⟩
  | some d => exact ⟨min d c, rfl, (min_le_right _ _).trans hc⟩

lemma om_b {x : Option ℤ} {b : ℤ} (h : x = some b) : ∃ c, x = some c ∧ c ≤ b := ⟨b, h, le_rfl⟩

lemma ext_of {N : Type*} {H : N → ℤ} {bound : N → N → Option ℤ}
    (hb : ∀ u v c, bound u v = some c → H v - H u ≤ c) {u v : N} {a : ℤ}
    (h : ∃ c, bound u v = some c ∧ c ≤ a) : H v - H u ≤ a := by
  obtain ⟨c, h1, h2⟩ := h
  exact (hb u v c h1).trans h2

lemma eqv_map {α β : Type*} (f : α → β) {r : α → α → Prop} {s : β → β → Prop}
    (h : ∀ a b, r a b → s (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction hab with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (h x y hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma encP_of_types {k g : ℕ} {Acc : (Fin (2*k) → ℤ) → Prop} {Nd E : Type} [Fintype Nd] [Fintype E]
    (label : E → Fin (2*k)) (src dst : E → Nd) (shift : E → ℤ) (bound : Nd → Nd → Option ℤ)
    (part : E → Fin g) (h1 : Function.Surjective label) (h2 : Function.Surjective part)
    (h3 : ∀ a b', part a = part b' ↔ Relation.EqvGen
        (fun u v => ∃ t : E, src t = u ∧ dst t = v) (src a) (src b'))
    (h4 : ∀ z, Acc z ↔ ∃ H : Nd → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ a, z (label a) = shift a + H (dst a) - H (src a)) :
    EncP k g (Fintype.card E) Acc := by
  classical
  let eN := Fintype.equivFin Nd
  let eE := Fintype.equivFin E
  refine ⟨Fintype.card Nd, fun a => label (eE.symm a), fun a => eN (src (eE.symm a)),
    fun a => eN (dst (eE.symm a)), fun a => shift (eE.symm a),
    fun u v => bound (eN.symm u) (eN.symm v), fun a => part (eE.symm a), ?_, ?_, ?_, ?_⟩
  · exact h1.comp eE.symm.surjective
  · exact h2.comp eE.symm.surjective
  · intro a b'
    rw [h3]
    constructor
    · intro h
      refine eqv_map eN (fun u v huv => ?_) h
      obtain ⟨t, rfl, rfl⟩ := huv
      exact ⟨eE t, by simp, by simp⟩
    · intro h
      have := eqv_map eN.symm (s := fun u v => ∃ t : E, src t = u ∧ dst t = v)
        (fun u v huv => ?_) h
      · simpa using this
      obtain ⟨t, rfl, rfl⟩ := huv
      exact ⟨eE.symm t, by simp, by simp⟩
  · intro z
    rw [h4]
    constructor
    · rintro ⟨H, hb, hr⟩
      refine ⟨fun u => H (eN.symm u), fun u v c h => hb _ _ c h, fun a => ?_⟩
      simp only [Equiv.symm_apply_apply]
      exact hr _
    · rintro ⟨H, hb, hr⟩
      refine ⟨fun u => H (eN u), fun u v c h => ?_, fun a => ?_⟩
      · have := hb (eN u) (eN v) c (by simpa using h)
        simpa using this
      · have := hr (eE a)
        simpa using this

def Ac {k : ℕ} (i : Fin k) : Fin (2*k) := ⟨i.val, by have := i.isLt; omega⟩
def Bc {k : ℕ} (i : Fin k) : Fin (2*k) := ⟨k + i.val, by have := i.isLt; omega⟩

lemma coord_cases {k : ℕ} (x : Fin (2*k)) : (∃ i, x = Ac i) ∨ ∃ i, x = Bc i := by
  by_cases h : x.val < k
  · exact Or.inl ⟨⟨x.val, h⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨x.val - k, by have := x.isLt; omega⟩, Fin.ext ?_⟩
    simp only [Bc]
    omega

lemma sum_split {k : ℕ} (f : Fin (2*k) → ℤ) :
    ∑ x, f x = ∑ i : Fin k, f (Ac i) + ∑ i : Fin k, f (Bc i) := by
  rw [← Fintype.sum_equiv (finCongr (two_mul k)).symm
    (fun x : Fin (k+k) => f ((finCongr (two_mul k)).symm x)) f (fun x => rfl)]
  rw [Fin.sum_univ_add]
  rfl

lemma sum_split_P {k : ℕ} (f : Fin (2*k) → ℤ) (P : Finset (Fin (2*k))) :
    ∑ x ∈ P, f x = ∑ i ∈ univ.filter (fun i => Ac i ∈ P), f (Ac i)
      + ∑ i ∈ univ.filter (fun i => Bc i ∈ P), f (Bc i) := by
  have : ∑ x ∈ P, f x = ∑ x, if x ∈ P then f x else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  rw [this, sum_split, Finset.sum_filter, Finset.sum_filter]

lemma sum_le_pos {α : Type*} (f : α → ℤ) (S D : Finset α) (h : S ⊆ D) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ D, max (f i) 0 :=
  (Finset.sum_le_sum (fun i _ => le_max_left _ _)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => le_max_right _ _))

lemma pos_total {k : ℕ} (z : Fin (2*k) → ℤ) (hz : GoodZ k z) :
    ∑ i : Fin k, max (z (Ac i)) 0 + ∑ i : Fin k, max (z (Bc i)) 0 ≤ (k : ℤ) - 1 := by
  rw [← sum_split (fun x => max (z x) 0)]
  have : ∑ x, max (z x) 0 = ∑ x ∈ univ.filter (fun x => 0 < z x), z x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> omega
  rw [this]
  exact hz.2.2 _

lemma diff_le {α : Type*} [DecidableEq α] (f : α → ℤ) (hf : ∀ i, -1 ≤ f i ∧ f i ≤ 1)
    (U V : Finset α) :
    ∑ i ∈ V, f i - ∑ i ∈ U, f i ≤ (((U \ V).card + (V \ U).card : ℕ) : ℤ) := by
  rw [← Finset.sum_sdiff_sub_sum_sdiff]
  have h1 : ∑ i ∈ V \ U, f i ≤ ∑ i ∈ V \ U, (1 : ℤ) := Finset.sum_le_sum (fun i _ => (hf i).2)
  have h2 : ∑ i ∈ U \ V, (-1 : ℤ) ≤ ∑ i ∈ U \ V, f i := Finset.sum_le_sum (fun i _ => (hf i).1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h1 h2
  push_cast
  linarith

lemma tree_sum {α N : Type*} [LinearOrder α] (node : Finset α → N) (H : N → ℤ) (w : α → ℤ)
    (D : Finset α)
    (hstep : ∀ S ⊆ D, ∀ h : S.Nonempty,
      H (node S) = H (node (S.erase (S.min' h))) + w (S.min' h)) :
    ∀ S ⊆ D, H (node S) = H (node ∅) + ∑ i ∈ S, w i := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [hstep S hS hne, ih _ (Finset.erase_ssubset (S.min'_mem hne))
        ((Finset.erase_subset _ _).trans hS),
        ← Finset.add_sum_erase S w (S.min'_mem hne)]
      ring

lemma tree_conn {α N : Type*} [LinearOrder α] (node : Finset α → N) (R : N → N → Prop)
    (D : Finset α)
    (hstep : ∀ S ⊆ D, ∀ h : S.Nonempty,
      R (node (S.erase (S.min' h))) (node S) ∨ R (node S) (node (S.erase (S.min' h)))) :
    ∀ S ⊆ D, Relation.EqvGen R (node S) (node ∅) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact Relation.EqvGen.refl _
    · have ih' := ih _ (Finset.erase_ssubset (S.min'_mem hne))
        ((Finset.erase_subset _ _).trans hS)
      refine Relation.EqvGen.trans _ _ _ ?_ ih'
      rcases hstep S hS hne with h | h
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)
      · exact Relation.EqvGen.rel _ _ h

lemma card_nonempty_sub (k : ℕ) :
    Fintype.card {S : Finset (Fin k) // S.Nonempty} = 2^k - 1 := by
  classical
  rw [Fintype.card_subtype]
  have : (univ.filter (fun S : Finset (Fin k) => S.Nonempty)) = univ.erase ∅ := by
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

section P3
variable (k : ℕ)

abbrev N3 := Bool × Finset (Fin k)
abbrev E3 := Bool × {S : Finset (Fin k) // S.Nonempty}

def nB3 (T : Finset (Fin k)) : N3 k := if T = ∅ then (false, ∅) else (true, T)

def lab3 : E3 k → Fin (2*k)
  | (false, S) => Ac (S.1.min' S.2)
  | (true, S) => Bc (S.1.min' S.2)

def src3 : E3 k → N3 k
  | (false, S) => (false, S.1.erase (S.1.min' S.2))
  | (true, S) => nB3 k S.1

def dst3 : E3 k → N3 k
  | (false, S) => (false, S.1)
  | (true, S) => nB3 k (S.1.erase (S.1.min' S.2))

def wB3 (u v : N3 k) : Option ℤ :=
  if u.1 = v.1 then some ((((u.2 \ v.2).card + (v.2 \ u.2).card : ℕ) : ℤ)) else none
def tB3 (u v : N3 k) : Option ℤ :=
  if (u = (true, ∅) ∧ v = (false, ∅)) ∨ (u = (false, ∅) ∧ v = (true, ∅)) then some 0 else none
def aB3 (u v : N3 k) : Option ℤ :=
  if u.1 = true ∧ v.1 = false then some ((k : ℤ) - 1) else none
def bB3 (u v : N3 k) : Option ℤ :=
  if (u = (true, univ) ∧ v = (false, univ)) ∨ (u = (false, univ) ∧ v = (true, univ))
  then some 0 else none
def bnd3 (u v : N3 k) : Option ℤ :=
  omin (wB3 k u v) (omin (tB3 k u v) (omin (aB3 k u v) (bB3 k u v)))

def Hs3 (z : Fin (2*k) → ℤ) (u : N3 k) : ℤ :=
  if u.1 = true then -(∑ i ∈ u.2, z (Bc i)) else ∑ i ∈ u.2, z (Ac i)

end P3

lemma Hs3_nB3 (k : ℕ) (z : Fin (2*k) → ℤ) (T : Finset (Fin k)) :
    Hs3 k z (nB3 k T) = -(∑ i ∈ T, z (Bc i)) := by
  unfold nB3
  split_ifs with h
  · subst h; simp [Hs3]
  · simp [Hs3]

theorem upper_1 (k : ℕ) (hk : 2 ≤ k) : ∃ r ≤ 2*(2^k-1), EncP k 1 r (GoodZ k) := by
  classical
  refine ⟨Fintype.card (E3 k), ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_bool, card_nonempty_sub, le_refl]
  refine encP_of_types (lab3 k) (src3 k) (dst3 k) (fun _ => 0) (bnd3 k) (fun _ => 0)
    ?_ ?_ ?_ ?_
  · intro x
    rcases coord_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨(false, ⟨{i}, singleton_nonempty i⟩), by simp [lab3]⟩
    · exact ⟨(true, ⟨{i}, singleton_nonempty i⟩), by simp [lab3]⟩
  · intro j
    exact ⟨(false, ⟨{⟨0, by omega⟩}, singleton_nonempty _⟩), Subsingleton.elim _ _⟩
  · intro a b'
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    have hA : ∀ S : Finset (Fin k), Relation.EqvGen
        (fun u v => ∃ t : E3 k, src3 k t = u ∧ dst3 k t = v) ((false, S) : N3 k) (false, ∅) :=
      fun S => tree_conn (fun S => ((false, S) : N3 k)) _ univ
        (fun S _ h => Or.inl ⟨(false, ⟨S, h⟩), rfl, rfl⟩) S (subset_univ _)
    have hB : ∀ T : Finset (Fin k), Relation.EqvGen
        (fun u v => ∃ t : E3 k, src3 k t = u ∧ dst3 k t = v) (nB3 k T) (nB3 k ∅) :=
      fun T => tree_conn (nB3 k) _ univ
        (fun T _ h => Or.inr ⟨(true, ⟨T, h⟩), rfl, rfl⟩) T (subset_univ _)
    have hroot : nB3 k ∅ = ((false, ∅) : N3 k) := by simp [nB3]
    have hsrc : ∀ a : E3 k, Relation.EqvGen
        (fun u v => ∃ t : E3 k, src3 k t = u ∧ dst3 k t = v) (src3 k a) (false, ∅) := by
      rintro ⟨_ | _, S, hS⟩
      · exact hA _
      · rw [← hroot]; exact hB _
    exact Relation.EqvGen.trans _ _ _ (hsrc a) (Relation.EqvGen.symm _ _ (hsrc b'))
  · intro z
    constructor
    · intro hz
      have hzA : ∀ i, -1 ≤ z (Ac i) ∧ z (Ac i) ≤ 1 := fun i => hz.1 _
      have hzB : ∀ i, -1 ≤ z (Bc i) ∧ z (Bc i) ≤ 1 := fun i => hz.1 _
      have hpos := pos_total z hz
      refine ⟨Hs3 k z, ?_, ?_⟩
      · intro u v c h
        unfold bnd3 at h
        rcases omin_some h with h | h
        · unfold wB3 at h
          split_ifs at h with h1
          cases h
          obtain ⟨bu, U⟩ := u
          obtain ⟨bv, V⟩ := v
          simp only at h1
          subst h1
          cases bu
          · simp only [Hs3, Bool.false_eq_true, ite_false]
            exact diff_le _ hzA U V
          · simp only [Hs3, ite_true]
            have := diff_le _ hzB V U
            push_cast at this ⊢
            linarith
        rcases omin_some h with h | h
        · unfold tB3 at h
          split_ifs at h with h1
          cases h
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Hs3]
        rcases omin_some h with h | h
        · unfold aB3 at h
          split_ifs at h with h1
          cases h
          obtain ⟨bu, U⟩ := u
          obtain ⟨bv, V⟩ := v
          obtain ⟨rfl, rfl⟩ := h1
          simp only [Hs3, Bool.false_eq_true, ite_false, ite_true]
          have e1 := sum_le_pos (fun i => z (Ac i)) V univ (subset_univ _)
          have e2 := sum_le_pos (fun i => z (Bc i)) U univ (subset_univ _)
          linarith
        · unfold bB3 at h
          split_ifs at h with h1
          cases h
          have hs := sum_split z
          rw [hz.2.1] at hs
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp only [Hs3, Bool.false_eq_true, ite_false, ite_true] <;> linarith
      · rintro ⟨_ | _, S, hS⟩
        · simp only [lab3, src3, dst3, Hs3, Bool.false_eq_true, ite_false]
          rw [← Finset.add_sum_erase S _ (S.min'_mem hS)]
          ring
        · simp only [lab3, src3, dst3, Hs3_nB3]
          rw [← Finset.add_sum_erase S _ (S.min'_mem hS)]
          ring
    · rintro ⟨H, hb, hr⟩
      have hAs := tree_sum (fun S => ((false, S) : N3 k)) H (fun i => z (Ac i)) univ
        (fun S _ h => by
          have := hr (false, ⟨S, h⟩)
          simp only [lab3, src3, dst3] at this
          linarith)
      have hBs := tree_sum (nB3 k) H (fun i => -z (Bc i)) univ
        (fun S _ h => by
          have := hr (true, ⟨S, h⟩)
          simp only [lab3, src3, dst3] at this
          linarith)
      have hroot : nB3 k ∅ = ((false, ∅) : N3 k) := by simp [nB3]
      have t1 : H ((true, ∅) : N3 k) - H (false, ∅) ≤ 0 :=
        ext_of hb (om_r (om_l (om_b (by simp [tB3]))))
      have t2 : H ((false, ∅) : N3 k) - H (true, ∅) ≤ 0 :=
        ext_of hb (om_r (om_l (om_b (by simp [tB3]))))
      have hS : ∀ S, H ((false, S) : N3 k) = H (false, ∅) + ∑ i ∈ S, z (Ac i) :=
        fun S => hAs S (subset_univ _)
      have hT : ∀ T, H ((true, T) : N3 k) = H (false, ∅) - ∑ i ∈ T, z (Bc i) := by
        intro T
        by_cases hT0 : T = ∅
        · subst hT0
          simp only [Finset.sum_empty, sub_zero]
          linarith
        · have := hBs T (subset_univ _)
          rw [hroot] at this
          simp only [nB3, if_neg hT0, Finset.sum_neg_distrib] at this
          linarith
      have uA1 : ∀ i, H ((false, {i}) : N3 k) - H (false, ∅) ≤ 1 :=
        fun i => ext_of hb (om_l (om_b (by simp [wB3])))
      have uA2 : ∀ i, H ((false, ∅) : N3 k) - H (false, {i}) ≤ 1 :=
        fun i => ext_of hb (om_l (om_b (by simp [wB3])))
      have uB1 : ∀ i, H ((true, {i}) : N3 k) - H (true, ∅) ≤ 1 :=
        fun i => ext_of hb (om_l (om_b (by simp [wB3])))
      have uB2 : ∀ i, H ((true, ∅) : N3 k) - H (true, {i}) ≤ 1 :=
        fun i => ext_of hb (om_l (om_b (by simp [wB3])))
      have al : ∀ S T, H ((false, S) : N3 k) - H (true, T) ≤ (k : ℤ) - 1 :=
        fun S T => ext_of hb (om_r (om_r (om_l (om_b (by simp [aB3])))))
      have b1 : H ((false, univ) : N3 k) - H (true, univ) ≤ 0 :=
        ext_of hb (om_r (om_r (om_r (om_b (by simp [bB3])))))
      have b2 : H ((true, univ) : N3 k) - H (false, univ) ≤ 0 :=
        ext_of hb (om_r (om_r (om_r (om_b (by simp [bB3])))))
      refine ⟨fun x => ?_, ?_, fun P => ?_⟩
      · rcases coord_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have h1 := uA1 i
          have h2 := uA2 i
          rw [hS {i}] at h1 h2
          simp only [Finset.sum_singleton] at h1 h2
          constructor <;> linarith
        · have h1 := uB1 i
          have h2 := uB2 i
          rw [hT {i}, hT ∅] at h1 h2
          simp only [Finset.sum_singleton, Finset.sum_empty] at h1 h2
          constructor <;> linarith
      · rw [sum_split]
        rw [hS, hT] at b1 b2
        linarith
      · rw [sum_split_P]
        have := al (univ.filter (fun i => Ac i ∈ P)) (univ.filter (fun i => Bc i ∈ P))
        rw [hS, hT] at this
        linarith

lemma cyc_pot (G : ℕ) (d : Fin (G+1) → ℤ) (hd : ∑ j, d j ≤ 0) :
    ∃ t : Fin (G+1) → ℤ, ∀ j, d j ≤ t (j+1) - t j := by
  let d' : ℕ → ℤ := fun i => if h : i < G+1 then d ⟨i, h⟩ else 0
  have hd' : ∀ j : Fin (G+1), d' j.val = d j := fun j => by
    show (if h : j.val < G+1 then d ⟨j.val, h⟩ else 0) = d j
    rw [dif_pos j.isLt]
  refine ⟨fun j => ∑ i ∈ range j.val, d' i, fun j => ?_⟩
  have htot : ∑ j, d j = ∑ i ∈ range (G+1), d' i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun j _ => (hd' j).symm)
  by_cases hj : j = Fin.last G
  · subst hj
    simp only [Fin.last_add_one, Fin.val_zero, Finset.range_zero, Finset.sum_empty, Fin.val_last]
    rw [Finset.sum_range_succ] at htot
    have := hd' (Fin.last G)
    simp only [Fin.val_last] at this
    linarith
  · have hlt : j < Fin.last G := lt_of_le_of_ne (Fin.le_last j) hj
    simp only [Fin.val_add_one_of_lt hlt, Finset.sum_range_succ, hd']
    linarith

lemma sum_lt_succ {n : ℕ} (z : Fin n → ℤ) (m : Fin n) :
    ∑ x ∈ univ.filter (fun x : Fin n => x.val < m.val + 1), z x
      = ∑ x ∈ univ.filter (fun x : Fin n => x.val < m.val), z x + z m := by
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ x : Fin n, (if x.val < m.val + 1 then z x else 0)
      = (if x.val < m.val then z x else 0) + (if x = m then z x else 0) := by
    intro x
    by_cases h : x = m
    · subst h; simp
    · have : x.val ≠ m.val := fun e => h (Fin.ext e)
      by_cases h2 : x.val < m.val
      · simp [h, h2, show x.val < m.val + 1 by omega]
      · simp [h, h2, show ¬ x.val < m.val + 1 by omega]
  rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib]
  simp

section P2
variable (k G : ℕ)

def bI (i : Fin k) : Fin (G+1) := ⟨i.val % (G+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
def blk (j : Fin (G+1)) : Finset (Fin k) := univ.filter (fun i => bI k G i = j)

abbrev N2 := (Fin (G+1) × Bool × Finset (Fin k)) ⊕ Fin (2*k)
abbrev E2 := (Bool × {p : Fin (G+1) × Finset (Fin k) // p.2.Nonempty ∧ p.2 ⊆ blk k G p.1})
  ⊕ Fin (2*k)

def nB2 (j : Fin (G+1)) (T : Finset (Fin k)) : N2 k G :=
  if T = ∅ then Sum.inl (j, false, ∅) else Sum.inl (j, true, T)

def cs2 (m : Fin (2*k)) : N2 k G := if m.val = 0 then Sum.inl (0, false, ∅) else Sum.inr m
def cd2 (m : Fin (2*k)) : N2 k G :=
  if h : m.val + 1 < 2*k then Sum.inr ⟨m.val + 1, h⟩ else Sum.inl (0, false, ∅)

def lab2 : E2 k G → Fin (2*k)
  | Sum.inl (false, p) => Ac (p.1.2.min' p.2.1)
  | Sum.inl (true, p) => Bc (p.1.2.min' p.2.1)
  | Sum.inr m => m

def src2 : E2 k G → N2 k G
  | Sum.inl (false, p) => Sum.inl (p.1.1, false, p.1.2.erase (p.1.2.min' p.2.1))
  | Sum.inl (true, p) => nB2 k G (p.1.1 + 1) p.1.2
  | Sum.inr m => cs2 k G m

def dst2 : E2 k G → N2 k G
  | Sum.inl (false, p) => Sum.inl (p.1.1, false, p.1.2)
  | Sum.inl (true, p) => nB2 k G (p.1.1 + 1) (p.1.2.erase (p.1.2.min' p.2.1))
  | Sum.inr m => cd2 k G m

def cmp2 : N2 k G → Fin (G+1)
  | Sum.inl (j, _, _) => j
  | Sum.inr _ => 0

def al2 (j : Fin (G+1)) : ℤ := if j = 0 then (k : ℤ) - 1 else 0

def wB2 : N2 k G → N2 k G → Option ℤ
  | Sum.inl (j, b, S), Sum.inl (j', b', S') =>
    if j = j' ∧ b = b' then some ((((S \ S').card + (S' \ S).card : ℕ) : ℤ)) else none
  | _, _ => none

def tB2 : N2 k G → N2 k G → Option ℤ
  | Sum.inl (j, b, S), Sum.inl (j', b', S') =>
    if j = j' ∧ S = ∅ ∧ S' = ∅ ∧ b ≠ b' then some 0 else none
  | _, _ => none

def aB2 : N2 k G → N2 k G → Option ℤ
  | Sum.inl (j', b', T), Sum.inl (j, b, S) =>
    if b' = true ∧ b = false ∧ j' = j + 1 ∧ S ⊆ blk k G j ∧ T ⊆ blk k G j
    then some (al2 k G j) else none
  | _, _ => none

def bnd2 (u v : N2 k G) : Option ℤ := omin (wB2 k G u v) (omin (tB2 k G u v) (aB2 k G u v))

def Hs2 (t : Fin (G+1) → ℤ) (z : Fin (2*k) → ℤ) : N2 k G → ℤ
  | Sum.inl (j, b, S) => t j + (if b = true then -(∑ i ∈ S, z (Bc i)) else ∑ i ∈ S, z (Ac i))
  | Sum.inr m => t 0 + ∑ x ∈ univ.filter (fun x : Fin (2*k) => x.val < m.val), z x

end P2

lemma Hs2_nB2 (k G : ℕ) (t : Fin (G+1) → ℤ) (z : Fin (2*k) → ℤ) (j : Fin (G+1))
    (T : Finset (Fin k)) : Hs2 k G t z (nB2 k G j T) = t j - ∑ i ∈ T, z (Bc i) := by
  unfold nB2
  split_ifs with h
  · subst h; simp [Hs2]
  · simp [Hs2, sub_eq_add_neg]

lemma Hs2_cs2 (k G : ℕ) (t : Fin (G+1) → ℤ) (z : Fin (2*k) → ℤ) (m : Fin (2*k)) :
    Hs2 k G t z (cs2 k G m) = t 0 + ∑ x ∈ univ.filter (fun x : Fin (2*k) => x.val < m.val), z x := by
  unfold cs2
  split_ifs with h
  · simp only [Hs2, Bool.false_eq_true, ite_false, Finset.sum_empty, h]
    simp
  · rfl

lemma sum_blk (k G : ℕ) (f : Fin k → ℤ) : ∑ j, ∑ i ∈ blk k G j, f i = ∑ i, f i :=
  Finset.sum_fiberwise _ _ _

lemma cmp2_edge (k G : ℕ) (t : E2 k G) : cmp2 k G (src2 k G t) = cmp2 k G (dst2 k G t) := by
  rcases t with ⟨_ | _, ⟨⟨j, S⟩, hS⟩⟩ | m
  · rfl
  · simp only [src2, dst2, nB2]
    split_ifs <;> rfl
  · simp only [src2, dst2, cs2, cd2]
    split_ifs <;> rfl

lemma blk_card (k G : ℕ) (hk : 1 ≤ k) (j : Fin (G+1)) : (blk k G j).card ≤ (k + (G+1) - 1) / (G+1) := by
  have hc : (k + (G+1) - 1) / (G+1) = (k-1) / (G+1) + 1 := by
    rw [show k + (G+1) - 1 = (k-1) + (G+1) by omega, Nat.add_div_right _ (Nat.succ_pos G)]
  calc (blk k G j).card ≤ (range ((k + (G+1) - 1) / (G+1))).card := by
        refine Finset.card_le_card_of_injOn (fun i => i.val / (G+1)) ?_ ?_
        · intro i _
          simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_range, hc]
          have := Nat.div_le_div_right (c := G+1) (show i.val ≤ k-1 by have := i.isLt; omega)
          omega
        · intro a ha b hb hab
          simp only [blk, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
          simp only at hab
          have h1 : a.val % (G+1) = b.val % (G+1) := by
            have := congrArg Fin.val (ha.trans hb.symm)
            simpa [bI] using this
          apply Fin.ext
          rw [← Nat.div_add_mod a.val (G+1), ← Nat.div_add_mod b.val (G+1), hab, h1]
    _ = _ := Finset.card_range _

lemma card_E2 (k G : ℕ) (hk : 1 ≤ k) :
    Fintype.card (E2 k G) ≤ 2*k + 2*(G+1)*(2^((k+(G+1)-1)/(G+1))-1) := by
  classical
  set c := (k+(G+1)-1)/(G+1)
  have hX : Fintype.card {p : Fin (G+1) × Finset (Fin k) // p.2.Nonempty ∧ p.2 ⊆ blk k G p.1}
      ≤ (G+1) * (2^c - 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    calc ∑ j : Fin (G+1), ∑ S : Finset (Fin k), (if S.Nonempty ∧ S ⊆ blk k G j then 1 else 0)
        ≤ ∑ j : Fin (G+1), (2^c - 1) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [← Finset.card_filter]
          calc (univ.filter (fun S : Finset (Fin k) => S.Nonempty ∧ S ⊆ blk k G j)).card
              ≤ ((blk k G j).powerset.erase ∅).card := by
                refine Finset.card_le_card (fun S hS => ?_)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
                simp only [Finset.mem_erase, Finset.mem_powerset]
                exact ⟨Finset.nonempty_iff_ne_empty.1 hS.1, hS.2⟩
            _ = 2^(blk k G j).card - 1 := by
                rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
            _ ≤ 2^c - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num)
                (blk_card k G hk j)) 1
      _ = (G+1) * (2^c - 1) := by simp
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have : 2*(G+1)*(2^c-1) = 2*((G+1)*(2^c-1)) := by ring
  omega

abbrev rt2 (k G : ℕ) (j : Fin (G+1)) : N2 k G := Sum.inl (j, false, ∅)

lemma cd2_lt (k G : ℕ) (m : Fin (2*k)) (h : m.val + 1 < 2*k) :
    cd2 k G m = Sum.inr ⟨m.val + 1, h⟩ := by
  unfold cd2; rw [dif_pos h]

lemma cd2_last (k G : ℕ) (m : Fin (2*k)) (h : ¬ m.val + 1 < 2*k) :
    cd2 k G m = rt2 k G 0 := by
  unfold cd2; rw [dif_neg h]

lemma cs2_zero (k G : ℕ) (m : Fin (2*k)) (h : m.val = 0) : cs2 k G m = rt2 k G 0 := by
  unfold cs2; rw [if_pos h]

lemma cs2_pos (k G : ℕ) (m : Fin (2*k)) (h : m.val ≠ 0) : cs2 k G m = Sum.inr m := by
  unfold cs2; rw [if_neg h]

theorem upper_g' (k G : ℕ) (hk : 2 ≤ k) (hGk : G + 1 ≤ k) :
    ∃ r ≤ 2*k + 2*(G+1)*(2^((k+(G+1)-1)/(G+1))-1), EncP k (G+1) r (GoodZ k) := by
  classical
  refine ⟨Fintype.card (E2 k G), card_E2 k G (by omega), ?_⟩
  refine encP_of_types (lab2 k G) (src2 k G) (dst2 k G) (fun _ => 0) (bnd2 k G)
    (fun e => cmp2 k G (src2 k G e)) ?_ ?_ ?_ ?_
  · intro x
    exact ⟨Sum.inr x, rfl⟩
  · intro j
    have hi : j.val < k := by have := j.isLt; omega
    have hb : bI k G ⟨j.val, hi⟩ = j := by
      apply Fin.ext
      simp [bI, Nat.mod_eq_of_lt j.isLt]
    refine ⟨Sum.inl (false, ⟨(j, {⟨j.val, hi⟩}), singleton_nonempty _, ?_⟩), rfl⟩
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    simp [blk, hb]
  · have hconn : ∀ a : E2 k G, Relation.EqvGen
        (fun u v => ∃ t : E2 k G, src2 k G t = u ∧ dst2 k G t = v)
        (src2 k G a) (rt2 k G (cmp2 k G (src2 k G a))) := by
      rintro (⟨_ | _, ⟨⟨j, S⟩, hS, hSb⟩⟩ | m)
      · exact tree_conn (fun S => (Sum.inl (j, false, S) : N2 k G)) _ (blk k G j)
          (fun S hS' h => Or.inl ⟨Sum.inl (false, ⟨(j, S), h, hS'⟩), rfl, rfl⟩)
          (S.erase (S.min' hS)) ((Finset.erase_subset _ _).trans hSb)
      · have := tree_conn (nB2 k G (j+1)) (fun u v => ∃ t : E2 k G, src2 k G t = u ∧ dst2 k G t = v)
          (blk k G j)
          (fun T hT' h => Or.inr ⟨Sum.inl (true, ⟨(j, T), h, hT'⟩), rfl, rfl⟩) S hSb
        have e1 : nB2 k G (j+1) ∅ = rt2 k G (j+1) := by simp [nB2]
        have e2 : cmp2 k G (nB2 k G (j+1) S) = j + 1 := by
          unfold nB2; split_ifs <;> rfl
        show Relation.EqvGen _ (nB2 k G (j+1) S) (rt2 k G (cmp2 k G (nB2 k G (j+1) S)))
        rw [e2, ← e1]
        exact this
      · have key : ∀ n (hn : n < 2*k), Relation.EqvGen
            (fun u v => ∃ t : E2 k G, src2 k G t = u ∧ dst2 k G t = v)
            (cs2 k G ⟨n, hn⟩) (rt2 k G 0) := by
          intro n
          induction n with
          | zero =>
            intro hn
            rw [cs2_zero k G _ rfl]
            exact Relation.EqvGen.refl _
          | succ n ih =>
            intro hn
            have h1 := ih (by omega)
            have h2 : ∃ t : E2 k G, src2 k G t = cs2 k G ⟨n, by omega⟩ ∧
                dst2 k G t = cs2 k G ⟨n+1, hn⟩ := by
              refine ⟨Sum.inr ⟨n, by omega⟩, rfl, ?_⟩
              show cd2 k G ⟨n, by omega⟩ = _
              rw [cd2_lt k G _ hn, cs2_pos k G _ (by simp)]
            exact Relation.EqvGen.trans _ _ _
              (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h2)) h1
        have e2 : cmp2 k G (cs2 k G m) = 0 := by unfold cs2; split_ifs <;> rfl
        show Relation.EqvGen _ (cs2 k G m) (rt2 k G (cmp2 k G (cs2 k G m)))
        rw [e2]
        exact key m.val m.isLt
    have hcmp : ∀ u v, Relation.EqvGen
        (fun u v => ∃ t : E2 k G, src2 k G t = u ∧ dst2 k G t = v) u v →
        cmp2 k G u = cmp2 k G v := by
      intro u v h
      induction h with
      | rel x y hxy =>
        obtain ⟨t, rfl, rfl⟩ := hxy
        exact cmp2_edge k G t
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    intro a b'
    constructor
    · intro h
      have h1 := hconn a
      have h2 := hconn b'
      have h' : cmp2 k G (src2 k G a) = cmp2 k G (src2 k G b') := h
      rw [h'] at h1
      exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
    · intro h
      exact hcmp _ _ h
  · intro z
    constructor
    · intro hz
      have hzA : ∀ i, -1 ≤ z (Ac i) ∧ z (Ac i) ≤ 1 := fun i => hz.1 _
      have hzB : ∀ i, -1 ≤ z (Bc i) ∧ z (Bc i) ≤ 1 := fun i => hz.1 _
      have hpos := pos_total z hz
      have hd : ∑ j, (∑ i ∈ blk k G j, max (z (Ac i)) 0 + ∑ i ∈ blk k G j, max (z (Bc i)) 0
          - al2 k G j) ≤ 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          sum_blk k G (fun i => max (z (Ac i)) 0), sum_blk k G (fun i => max (z (Bc i)) 0)]
        have : ∑ j : Fin (G+1), al2 k G j = (k : ℤ) - 1 := by simp [al2]
        linarith
      obtain ⟨t, ht⟩ := cyc_pot G _ hd
      refine ⟨Hs2 k G t z, ?_, ?_⟩
      · intro u v c h
        unfold bnd2 at h
        rcases omin_some h with hw | h'
        · clear h
          rcases u with ⟨j, bu, U⟩ | mu <;> rcases v with ⟨j', bv, V⟩ | mv <;>
            simp only [wB2] at hw
          · split_ifs at hw with h1
            obtain ⟨rfl, rfl⟩ := h1
            obtain rfl := Option.some.inj hw
            cases bu
            · simp only [Hs2, Bool.false_eq_true, ite_false]
              have := diff_le _ hzA U V
              linarith
            · simp only [Hs2, ite_true]
              have := diff_le _ hzB V U
              push_cast at this ⊢
              linarith
          all_goals simp at hw
        clear h
        rcases omin_some h' with htb | hab
        · clear h'
          rcases u with ⟨j, bu, U⟩ | mu <;> rcases v with ⟨j', bv, V⟩ | mv <;>
            simp only [tB2] at htb
          · split_ifs at htb with h1
            obtain ⟨rfl, rfl, rfl, h4⟩ := h1
            obtain rfl := Option.some.inj htb
            cases bu <;> cases bv <;> first | exact absurd rfl h4 | simp [Hs2]
          all_goals simp at htb
        · clear h'
          rcases u with ⟨j', bu, T⟩ | mu <;> rcases v with ⟨j, bv, S⟩ | mv <;>
            simp only [aB2] at hab
          · split_ifs at hab with h1
            obtain ⟨rfl, rfl, rfl, hS, hT⟩ := h1
            obtain rfl := Option.some.inj hab
            simp only [Hs2, Bool.false_eq_true, ite_false, ite_true]
            have e1 := sum_le_pos (fun i => z (Ac i)) S _ hS
            have e2 := sum_le_pos (fun i => z (Bc i)) T _ hT
            have e3 := ht j
            linarith
          all_goals simp at hab
      · rintro (⟨_ | _, ⟨⟨j, S⟩, hS, hSb⟩⟩ | m)
        · simp only [lab2, src2, dst2, Hs2, Bool.false_eq_true, ite_false]
          rw [← Finset.add_sum_erase S _ (S.min'_mem hS)]
          ring
        · simp only [lab2, src2, dst2, Hs2_nB2]
          rw [← Finset.add_sum_erase S _ (S.min'_mem hS)]
          ring
        · simp only [lab2, src2, dst2, Hs2_cs2]
          by_cases h : m.val + 1 < 2*k
          · rw [cd2_lt k G m h]
            simp only [Hs2]
            rw [sum_lt_succ]
            ring
          · rw [cd2_last k G m h]
            simp only [rt2, Hs2, Bool.false_eq_true, ite_false, Finset.sum_empty, add_zero]
            have hall : univ.filter (fun x : Fin (2*k) => x.val < m.val + 1) = univ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              have := x.isLt
              omega
            have := sum_lt_succ z m
            rw [hall, hz.2.1] at this
            linarith
    · rintro ⟨H, hb, hr⟩
      have hAs : ∀ j, ∀ S ⊆ blk k G j,
          H (Sum.inl (j, false, S)) = H (rt2 k G j) + ∑ i ∈ S, z (Ac i) := by
        intro j
        exact tree_sum (fun S => (Sum.inl (j, false, S) : N2 k G)) H (fun i => z (Ac i))
          (blk k G j)
          (fun S hS' h => by
            have := hr (Sum.inl (false, ⟨(j, S), h, hS'⟩))
            simp only [lab2, src2, dst2] at this
            linarith)
      have hBs : ∀ j, ∀ T ⊆ blk k G j,
          H (nB2 k G (j+1) T) = H (nB2 k G (j+1) ∅) + ∑ i ∈ T, -z (Bc i) := by
        intro j
        exact tree_sum (nB2 k G (j+1)) H (fun i => -z (Bc i)) (blk k G j)
          (fun T hT' h => by
            have := hr (Sum.inl (true, ⟨(j, T), h, hT'⟩))
            simp only [lab2, src2, dst2] at this
            linarith)
      have hroot : ∀ j, nB2 k G j ∅ = rt2 k G j := fun j => by simp [nB2]
      have tie : ∀ j, H (Sum.inl (j, true, ∅)) = H (rt2 k G j) := by
        intro j
        have t1 : H (rt2 k G j) - H (Sum.inl (j, true, ∅)) ≤ 0 :=
          ext_of hb (om_r (om_l (om_b (by simp [tB2]))))
        have t2 : H (Sum.inl (j, true, ∅)) - H (rt2 k G j) ≤ 0 :=
          ext_of hb (om_r (om_l (om_b (by simp [tB2]))))
        linarith
      have hT : ∀ j, ∀ T ⊆ blk k G j,
          H (Sum.inl (j+1, true, T)) = H (rt2 k G (j+1)) - ∑ i ∈ T, z (Bc i) := by
        intro j T hT
        by_cases hT0 : T = ∅
        · subst hT0
          simp only [Finset.sum_empty, sub_zero]
          exact tie (j+1)
        · have := hBs j T hT
          rw [hroot] at this
          simp only [nB2, if_neg hT0, Finset.sum_neg_distrib] at this
          linarith
      have hcyc : ∀ n (hn : n < 2*k), H (cs2 k G ⟨n, hn⟩)
          = H (rt2 k G 0) + ∑ x ∈ univ.filter (fun x : Fin (2*k) => x.val < n), z x := by
        intro n
        induction n with
        | zero =>
          intro hn
          rw [cs2_zero k G _ rfl]
          simp
        | succ n ih =>
          intro hn
          have h1 := ih (by omega)
          have h2 := hr (Sum.inr ⟨n, by omega⟩)
          simp only [lab2, src2, dst2] at h2
          rw [cd2_lt k G _ hn] at h2
          rw [cs2_pos k G _ (by simp)]
          have := sum_lt_succ z ⟨n, by omega⟩
          simp only [Fin.val_mk] at this h2
          rw [this]
          linarith
      have hsum : ∑ x, z x = 0 := by
        have hm : 2*k - 1 < 2*k := by omega
        have h2 := hr (Sum.inr ⟨2*k-1, hm⟩)
        simp only [lab2, src2, dst2] at h2
        rw [cd2_last k G _ (show ¬ (2*k - 1 + 1 < 2*k) by omega)] at h2
        have h1 := hcyc (2*k-1) hm
        have := sum_lt_succ z ⟨2*k-1, hm⟩
        have hall : univ.filter
            (fun x : Fin (2*k) => x.val < (⟨2*k-1, hm⟩ : Fin (2*k)).val + 1) = univ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have := x.isLt
          show x.val < 2*k - 1 + 1
          omega
        rw [hall] at this
        linarith
      have al : ∀ j, ∀ S ⊆ blk k G j, ∀ T ⊆ blk k G j,
          H (Sum.inl (j, false, S)) - H (Sum.inl (j+1, true, T)) ≤ al2 k G j := by
        intro j S hS T hT
        exact ext_of hb (om_r (om_r (om_b (by simp [aB2, hS, hT]))))
      have hbI : ∀ i, ({i} : Finset (Fin k)) ⊆ blk k G (bI k G i) := by
        intro i x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        simp [blk]
      refine ⟨fun x => ?_, hsum, fun P => ?_⟩
      · rcases coord_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have u1 : H (Sum.inl (bI k G i, false, {i})) - H (rt2 k G (bI k G i)) ≤ 1 :=
            ext_of hb (om_l (om_b (by simp [wB2])))
          have u2 : H (rt2 k G (bI k G i)) - H (Sum.inl (bI k G i, false, {i})) ≤ 1 :=
            ext_of hb (om_l (om_b (by simp [wB2])))
          rw [hAs _ _ (hbI i)] at u1 u2
          simp only [Finset.sum_singleton] at u1 u2
          constructor <;> linarith
        · have u1 : H (Sum.inl (bI k G i + 1, true, {i}))
              - H (Sum.inl (bI k G i + 1, true, ∅)) ≤ 1 :=
            ext_of hb (om_l (om_b (by simp [wB2])))
          have u2 : H (Sum.inl (bI k G i + 1, true, ∅))
              - H (Sum.inl (bI k G i + 1, true, {i})) ≤ 1 :=
            ext_of hb (om_l (om_b (by simp [wB2])))
          rw [hT _ _ (hbI i), hT _ _ (Finset.empty_subset _)] at u1 u2
          simp only [Finset.sum_singleton, Finset.sum_empty] at u1 u2
          constructor <;> linarith
      · rw [sum_split_P,
          ← Finset.sum_fiberwise (univ.filter (fun i => Ac i ∈ P)) (bI k G) (fun i => z (Ac i)),
          ← Finset.sum_fiberwise (univ.filter (fun i => Bc i ∈ P)) (bI k G) (fun i => z (Bc i)),
          ← Finset.sum_add_distrib]
        have key : ∀ j, ∑ i ∈ (univ.filter (fun i => Ac i ∈ P)).filter (fun i => bI k G i = j),
            z (Ac i) + ∑ i ∈ (univ.filter (fun i => Bc i ∈ P)).filter (fun i => bI k G i = j),
            z (Bc i) ≤ al2 k G j + (H (rt2 k G (j+1)) - H (rt2 k G j)) := by
          intro j
          have hS : (univ.filter (fun i => Ac i ∈ P)).filter (fun i => bI k G i = j)
              ⊆ blk k G j := by
            intro i hi
            simp only [Finset.mem_filter] at hi
            simp [blk, hi.2]
          have hT' : (univ.filter (fun i => Bc i ∈ P)).filter (fun i => bI k G i = j)
              ⊆ blk k G j := by
            intro i hi
            simp only [Finset.mem_filter] at hi
            simp [blk, hi.2]
          have := al j _ hS _ hT'
          rw [hAs j _ hS, hT j _ hT'] at this
          linarith
        calc _ ≤ ∑ j, (al2 k G j + (H (rt2 k G (j+1)) - H (rt2 k G j))) :=
              Finset.sum_le_sum (fun j _ => key j)
          _ = (k : ℤ) - 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Fintype.sum_equiv (Equiv.addRight 1) (fun j => H (rt2 k G (j+1)))
                (fun j => H (rt2 k G j)) (fun _ => rfl)]
            simp [al2]

theorem upper_g (k g : ℕ) (hk : 2 ≤ k) (hg : 0 < g) (hgk : g ≤ k) :
    ∃ r ≤ 2*k + 2*g*(2^((k+g-1)/g)-1), EncP k g r (GoodZ k) := by
  obtain ⟨G, rfl⟩ : ∃ G, g = G + 1 := ⟨g - 1, by omega⟩
  exact upper_g' k G hk hgk

noncomputable def stp (a c : Fin 3) : ℤ :=
  @ite ℤ ((a.val+1) % 3 = c.val) (Classical.propDecidable _) 1 (-1)

lemma stp_eq (a c : Fin 3) : stp a c = if (a.val+1) % 3 = c.val then 1 else -1 := by
  unfold stp
  split_ifs <;> rfl

lemma stp_le (a c : Fin 3) : stp a c ≤ 1 := by
  rw [stp_eq]; split_ifs <;> norm_num

lemma le_stp (a c : Fin 3) : -1 ≤ stp a c := by
  rw [stp_eq]; split_ifs <;> norm_num

lemma stp_plaq (a b c d : Fin 3) (h1 : a ≠ b) (h2 : b ≠ d) (h3 : a ≠ c) (h4 : c ≠ d) :
    stp a b + stp b d - stp c d - stp a c = 0 := by
  simp only [stp_eq]
  revert a b c d
  decide

lemma stp_succ (x : ℕ) : stp ⟨x % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨(x+1) % 3, Nat.mod_lt _ (by norm_num)⟩ = 1 := by
  rw [stp_eq]
  simp only
  simp

noncomputable def hs (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f (x+1) y)
noncomputable def vs (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ := stp (f x y) (f x (y+1))
noncomputable def pl (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  hs f x y + vs f (x+1) y - hs f x (y+1) - vs f x y
noncomputable def VV (f : ℕ → ℕ → Fin 3) (x m : ℕ) : ℤ := ∑ y ∈ Finset.range m, vs f x y

lemma col_sum (f : ℕ → ℕ → Fin 3) (x m : ℕ) :
    ∑ y ∈ Finset.range m, pl f x y = hs f x 0 - hs f x m + VV f (x+1) m - VV f x m := by
  have h := Finset.sum_range_sub' (fun y => hs f x y) m
  simp only [Finset.sum_sub_distrib] at h
  unfold pl VV
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

lemma VV_le (f : ℕ → ℕ → Fin 3) (x m m' : ℕ) (h : m ≤ m') :
    VV f x m' - VV f x m ≤ (m' : ℤ) - m := by
  unfold VV
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have : ∑ y ∈ Finset.range d, vs f x (m + y) ≤ ∑ y ∈ Finset.range d, (1 : ℤ) :=
    Finset.sum_le_sum (fun y _ => stp_le _ _)
  simp at this
  push_cast
  linarith

lemma VV_le' (f : ℕ → ℕ → Fin 3) (x m : ℕ) : VV f x m ≤ m := by
  have := VV_le f x 0 m (Nat.zero_le _)
  simp [VV] at this
  simpa [VV] using this

lemma region_ge (f : ℕ → ℕ → Fin 3) (φ : ℕ → ℕ) (hφ : Monotone φ) :
    ∀ n m, (∀ x < n, φ x ≤ m) →
      (∑ x ∈ Finset.range n, (hs f x 0 : ℤ)) - n + VV f n m - m ≤
        ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range (φ x), pl f x y := by
  intro n
  induction n with
  | zero =>
    intro m _
    have := VV_le' f 0 m
    simp
    linarith
  | succ n ih =>
    intro m hm
    have h1 := ih (φ n) (fun x hx => hφ (by omega))
    have h2 := VV_le f (n+1) (φ n) m (hm n (by omega))
    have h3 := stp_le (f n (φ n)) (f (n+1) (φ n))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, col_sum]
    unfold hs at *
    push_cast
    linarith

lemma region_eq (f : ℕ → ℕ → Fin 3) (n m : ℕ) :
    ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range m, pl f x y =
      (∑ x ∈ Finset.range n, (hs f x 0 - hs f x m)) + VV f n m - VV f 0 m := by
  simp only [col_sum]
  have e : ∀ x, hs f x 0 - hs f x m + VV f (x+1) m - VV f x m
      = (hs f x 0 - hs f x m) + (VV f (x+1) m - VV f x m) := fun x => by ring
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_range_sub (fun x => VV f x m)]
  ring

lemma dm (p k r : ℕ) (h : r < p) : (k*p+r) % p = r ∧ (k*p+r) / p = k := by
  constructor
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  · have hp : 0 < p := by omega
    rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h, zero_add]

lemma mul_le_s (p k s : ℕ) (h : k < s) : k*p + p ≤ s*p := by
  have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at this
  exact this

lemma mul_le_s' (p k s : ℕ) (h : k ≤ s) : k*p ≤ s*p := Nat.mul_le_mul_right p h

def Lg (b D : ℕ) (f : ℕ → ℕ → Fin 3) : Prop := ∀ x ≤ D, ∀ y ≤ D, (x % (b+2) ≤ b ∨ y % (b+2) ≤ b) →
    (x < D → ((x+1) % (b+2) ≤ b ∨ y % (b+2) ≤ b) → f x y ≠ f (x+1) y) ∧
    (y < D → (x % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b) → f x y ≠ f x (y+1))

def Rm (D : ℕ) (f : ℕ → ℕ → Fin 3) : Prop := ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3

lemma pl_zero (b D : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b D f) (x y : ℕ) (hx : x < D) (hy : y < D)
    (h : (x % (b+2) ≤ b ∧ (x+1) % (b+2) ≤ b) ∨ (y % (b+2) ≤ b ∧ (y+1) % (b+2) ≤ b)) :
    pl f x y = 0 := by
  have M1 : x % (b+2) ≤ b ∨ y % (b+2) ≤ b := by tauto
  have M2 : (x+1) % (b+2) ≤ b ∨ y % (b+2) ≤ b := by tauto
  have M3 : x % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b := by tauto
  have M4 : (x+1) % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b := by tauto
  have h1 := (hL x hx.le y hy.le M1).1 hx M2
  have h3 := (hL x hx.le y hy.le M1).2 hy M3
  have h2 := (hL (x+1) hx y hy.le M2).2 hy M4
  have h4 := (hL x hx.le (y+1) hy M3).1 hx M4
  unfold pl hs vs
  exact stp_plaq _ _ _ _ h1 h2 h3 h4

lemma band2 (b k r : ℕ) (h : r < b) :
    (k*(b+2)+r) % (b+2) ≤ b ∧ (k*(b+2)+r+1) % (b+2) ≤ b := by
  rw [(dm (b+2) k r (by omega)).1, Nat.add_assoc, (dm (b+2) k (r+1) (by omega)).1]
  omega

lemma sum_blocks (g : ℕ → ℤ) (p : ℕ) : ∀ c, ∑ y ∈ Finset.range (c*p), g y =
    ∑ c' ∈ Finset.range c, ∑ r ∈ Finset.range p, g (c'*p + r) := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.succ_mul, Finset.sum_range_add]

noncomputable def ar (f : ℕ → ℕ → Fin 3) (x y : ℕ) : ℤ :=
  pl f x y + pl f (x+1) y + pl f x (y+1) + pl f (x+1) (y+1)

lemma col_pair (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (a : ℕ) (ha : a < s)
    (c : ℕ) (hc : c ≤ s) (e : ℕ) (he : e ≤ b) :
    ∑ y ∈ Finset.range (c*(b+2)+e), (pl f (a*(b+2)+b) y + pl f (a*(b+2)+b+1) y) =
      ∑ c' ∈ Finset.range c, ar f (a*(b+2)+b) (c'*(b+2)+b) := by
  have hA := mul_le_s (b+2) a s ha
  have hC := mul_le_s' (b+2) c s hc
  rw [Finset.sum_range_add, sum_blocks]
  have z : ∑ r ∈ Finset.range e, (pl f (a*(b+2)+b) (c*(b+2)+r) + pl f (a*(b+2)+b+1) (c*(b+2)+r)) = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    have bd := band2 b c r (by omega)
    rw [pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd),
      pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd)]
    simp
  rw [z, add_zero]
  refine Finset.sum_congr rfl (fun c' hc' => ?_)
  rw [Finset.mem_range] at hc'
  have hC' := mul_le_s (b+2) c' s (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have z2 : ∑ r ∈ Finset.range b, (pl f (a*(b+2)+b) (c'*(b+2)+r) + pl f (a*(b+2)+b+1) (c'*(b+2)+r)) = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    have bd := band2 b c' r hr
    rw [pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd),
      pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inr bd)]
    simp
  rw [z2, zero_add]
  unfold ar
  have e1 : c'*(b+2)+(b+1) = c'*(b+2)+b+1 := by omega
  rw [e1]
  ring

lemma region_holes (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (c : ℕ → ℕ)
    (hc : ∀ a, c a ≤ s) (e : ℕ) (he : e ≤ b) :
    ∑ x ∈ Finset.range (s*(b+2)+b), ∑ y ∈ Finset.range (c (x/(b+2)) * (b+2) + e), pl f x y =
      ∑ a ∈ Finset.range s, ∑ c' ∈ Finset.range (c a), ar f (a*(b+2)+b) (c'*(b+2)+b) := by
  rw [Finset.sum_range_add, sum_blocks]
  have z : ∑ r ∈ Finset.range b, ∑ y ∈ Finset.range (c ((s*(b+2)+r)/(b+2)) * (b+2) + e),
      pl f (s*(b+2)+r) y = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    refine Finset.sum_eq_zero (fun y hy => ?_)
    rw [Finset.mem_range] at hy
    have hC := mul_le_s' (b+2) (c ((s*(b+2)+r)/(b+2))) s (hc _)
    exact pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inl (band2 b s r hr))
  rw [z, add_zero]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.mem_range] at ha
  have hA := mul_le_s (b+2) a s ha
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have z2 : ∑ r ∈ Finset.range b, ∑ y ∈ Finset.range (c ((a*(b+2)+r)/(b+2)) * (b+2) + e),
      pl f (a*(b+2)+r) y = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    refine Finset.sum_eq_zero (fun y hy => ?_)
    rw [Finset.mem_range] at hy
    have hC := mul_le_s' (b+2) (c ((a*(b+2)+r)/(b+2))) s (hc _)
    exact pl_zero b _ f hL _ _ (by omega) (by omega) (Or.inl (band2 b a r hr))
  rw [z2, zero_add, (dm (b+2) a b (by omega)).2, (dm (b+2) a (b+1) (by omega)).2,
    ← col_pair b s f hL a ha (c a) (hc a) e he, Finset.sum_add_distrib]
  have e1 : a*(b+2)+(b+1) = a*(b+2)+b+1 := by omega
  rw [e1]

lemma rim_one (a c : Fin 3) (n : ℕ) (ha : a.val = n % 3) (hc : c.val = (n+1) % 3) : stp a c = 1 := by
  rw [stp_eq, ha, hc]
  simp only [ite_eq_left_iff]
  omega

lemma bottom_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) :
    ∑ x ∈ Finset.range D, hs f x 0 = D := by
  have : ∀ x ∈ Finset.range D, hs f x 0 = 1 := by
    intro x hx
    rw [Finset.mem_range] at hx
    exact rim_one _ _ x (by have := hR x hx.le 0 (Nat.zero_le _) (by omega); omega)
      (by have := hR (x+1) hx 0 (Nat.zero_le _) (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma top_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) :
    ∑ x ∈ Finset.range D, hs f x D = D := by
  have : ∀ x ∈ Finset.range D, hs f x D = 1 := by
    intro x hx
    rw [Finset.mem_range] at hx
    exact rim_one _ _ (x+D) (hR x hx.le D le_rfl (by omega))
      (by have := hR (x+1) hx D le_rfl (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma right_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) : VV f D D = D := by
  unfold VV
  have : ∀ y ∈ Finset.range D, vs f D y = 1 := by
    intro y hy
    rw [Finset.mem_range] at hy
    exact rim_one _ _ (D+y) (hR D le_rfl y hy.le (by omega))
      (by have := hR D le_rfl (y+1) hy (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma left_sum (D : ℕ) (f : ℕ → ℕ → Fin 3) (hR : Rm D f) : VV f 0 D = D := by
  unfold VV
  have : ∀ y ∈ Finset.range D, vs f 0 y = 1 := by
    intro y hy
    rw [Finset.mem_range] at hy
    exact rim_one _ _ y (by have := hR 0 (Nat.zero_le _) y hy.le (by omega); omega)
      (by have := hR 0 (Nat.zero_le _) (y+1) hy (by omega); omega)
  rw [Finset.sum_congr rfl this]
  simp

lemma staircase (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (hR : Rm (s*(b+2)+b) f)
    (c : ℕ → ℕ) (hc : ∀ a, c a ≤ s) (hm : Monotone c) :
    0 ≤ ∑ a ∈ Finset.range s, ∑ c' ∈ Finset.range (c a), ar f (a*(b+2)+b) (c'*(b+2)+b) := by
  rw [← region_holes b s f hL c hc 0 (Nat.zero_le _)]
  have mono : Monotone (fun x => c (x/(b+2)) * (b+2) + 0) := by
    intro x y hxy
    have := hm (Nat.div_le_div_right (c := b+2) hxy)
    simp only [add_zero]
    exact Nat.mul_le_mul_right _ this
  have key := region_ge f _ mono (s*(b+2)+b) (s*(b+2)+b) (fun x _ => by
    have := mul_le_s' (b+2) (c (x/(b+2))) s (hc _)
    omega)
  rw [bottom_sum _ f hR, right_sum _ f hR] at key
  linarith

lemma total (b s : ℕ) (f : ℕ → ℕ → Fin 3) (hL : Lg b (s*(b+2)+b) f) (hR : Rm (s*(b+2)+b) f) :
    ∑ a ∈ Finset.range s, ∑ c' ∈ Finset.range s, ar f (a*(b+2)+b) (c'*(b+2)+b) = 0 := by
  have := region_holes b s f hL (fun _ => s) (fun _ => le_rfl) b le_rfl
  rw [← this, region_eq, Finset.sum_sub_distrib, bottom_sum _ f hR, top_sum _ f hR,
    right_sum _ f hR, left_sum _ f hR]
  ring

lemma ar_bound (f : ℕ → ℕ → Fin 3) (x y : ℕ) : -8 ≤ ar f x y ∧ ar f x y ≤ 8 := by
  have e : ar f x y = hs f x y + hs f (x+1) y + vs f (x+2) y + vs f (x+2) (y+1)
      - hs f x (y+2) - hs f (x+1) (y+2) - vs f x y - vs f x (y+1) := by
    unfold ar pl
    ring_nf
  rw [e]
  unfold hs vs
  have := stp_le (f x y) (f (x+1) y)
  have := stp_le (f (x+1) y) (f (x+1+1) y)
  have := stp_le (f (x+2) y) (f (x+2) (y+1))
  have := stp_le (f (x+2) (y+1)) (f (x+2) (y+1+1))
  have := le_stp (f x (y+2)) (f (x+1) (y+2))
  have := le_stp (f (x+1) (y+2)) (f (x+1+1) (y+2))
  have := le_stp (f x y) (f x (y+1))
  have := le_stp (f x (y+1)) (f x (y+1+1))
  have := le_stp (f x y) (f (x+1) y)
  have := le_stp (f (x+1) y) (f (x+1+1) y)
  have := le_stp (f (x+2) y) (f (x+2) (y+1))
  have := le_stp (f (x+2) (y+1)) (f (x+2) (y+1+1))
  have := stp_le (f x (y+2)) (f (x+1) (y+2))
  have := stp_le (f (x+1) (y+2)) (f (x+1+1) (y+2))
  have := stp_le (f x y) (f x (y+1))
  have := stp_le (f x (y+1)) (f x (y+1+1))
  constructor <;> linarith

noncomputable def Pr (k : ℕ) (z : Fin (2*k) → ℤ) (a c : ℕ) : ℤ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if a < k-1 ∧ c = 3*k+a then (-1 : ℤ)
  else if c < k-1 ∧ a = 3*k+c then 1
  else if a = c then
    ∑ i : Fin (2*k), if a = k+i.val then z i else 0
  else 0

theorem bridge : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ k b : ℕ, 2 ≤ k → 0 < b →
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, fits (profile z) → ∃ f : ℕ → ℕ → Fin 3, Lg b ((4*k)*(b+2)+b) f ∧ Rm ((4*k)*(b+2)+b) f ∧
    ∀ a c, a < 4*k → c < 4*k → ar f (a*(b+2)+b) (c*(b+2)+b) = 6 * Pr k z a c) := by
  intro k b hk hb
  dsimp only
  intro z hz
  obtain ⟨f, hleg, hrim, har⟩ := hz
  refine ⟨f, hleg, hrim, fun a c ha hc => ?_⟩
  have h := har (⟨a, ha⟩, ⟨c, hc⟩)
  refine Eq.trans ?_ h
  unfold ar pl hs vs stp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  ring_nf

def zz (k : ℕ) (z : Fin (2*k) → ℤ) (a : ℕ) : ℤ := ∑ i : Fin (2*k), if a = k+i.val then z i else 0

lemma Pr_split (k : ℕ) (hk : 1 ≤ k) (z : Fin (2*k) → ℤ) (a c : ℕ) :
    Pr k z a c = (if c = 3*k+a then (if a < k-1 then (-1 : ℤ) else 0) else 0)
      + (if c = a - 3*k then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
      + (if c = a then zz k z a else 0) := by
  unfold Pr zz
  split_ifs <;> first | omega | (simp only [zero_add, add_zero]; exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> rfl)) | ring | skip

lemma sum_ind (m t : ℕ) (v : ℤ) : ∑ c ∈ Finset.range m, (if c = t then v else 0) = if t < m then v else 0 := by
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

lemma colsum (k : ℕ) (hk : 1 ≤ k) (z : Fin (2*k) → ℤ) (a m : ℕ) :
    ∑ c ∈ Finset.range m, Pr k z a c =
      (if 3*k+a < m then (if a < k-1 then (-1 : ℤ) else 0) else 0)
      + (if a - 3*k < m then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
      + (if a < m then zz k z a else 0) := by
  simp only [Pr_split k hk, Finset.sum_add_distrib, sum_ind]

lemma cnt (m : ℕ) : ∀ n, ∑ a ∈ Finset.range n, (if a < m then (1 : ℤ) else 0) = min n m := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

lemma Pr_diag (k : ℕ) (z : Fin (2*k) → ℤ) (i : Fin (2*k)) : Pr k z (k+i.val) (k+i.val) = z i := by
  rw [Pr_split k (by have := i.isLt; omega)]
  have h1 : ¬ (k + i.val = 3*k + (k + i.val)) := by have := i.isLt; omega
  have h2 : zz k z (k+i.val) = z i := by
    unfold zz
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (Fin.ext (by omega))
    · simp
  rw [if_neg h1, h2]
  split_ifs <;> omega

lemma zz_sum (k : ℕ) (z : Fin (2*k) → ℤ) (ε : ℕ → ℤ) :
    ∑ a ∈ Finset.range (4*k), ε a * zz k z a = ∑ i : Fin (2*k), ε (k+i.val) * z i := by
  unfold zz
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : ∀ a, ε a * (if a = k + i.val then z i else 0) = if a = k + i.val then ε (k+i.val) * z i else 0 := by
    intro a
    split_ifs with h
    · rw [h]
    · ring
  simp only [this]
  rw [sum_ind, if_pos (by have := i.isLt; omega)]

lemma eps_ex (k : ℕ) (T : Finset (Fin (2*k))) : ∃ ε : ℕ → ℕ, (∀ a, ε a ≤ 1) ∧
    ∀ i : Fin (2*k), ε (k+i.val) = if i ∈ T then 1 else 0 := by
  refine ⟨fun a => if h : k ≤ a ∧ a - k < 2*k then (if (⟨a-k, h.2⟩ : Fin (2*k)) ∈ T then 1 else 0) else 0,
    fun a => ?_, fun i => ?_⟩
  · simp only
    split_ifs <;> omega
  · have h : k ≤ k + i.val ∧ k + i.val - k < 2*k := by have := i.isLt; omega
    simp only [dif_pos h]
    have e : (⟨k + i.val - k, h.2⟩ : Fin (2*k)) = i := Fin.ext (by simp)
    rw [e]

theorem char_nec (k b : ℕ) (hk : 2 ≤ k) (hb : 0 < b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, fits (profile z) → GoodZ k z) := by
  have hbr := bridge k b hk hb
  dsimp only at hbr ⊢
  intro z hz
  obtain ⟨f, hL, hR, har⟩ := hbr z hz
  have hk1 : 1 ≤ k := by omega
  have key : ∀ c : ℕ → ℕ, (∀ a, c a ≤ 4*k) →
      ∑ a ∈ Finset.range (4*k), ∑ c' ∈ Finset.range (c a), ar f (a*(b+2)+b) (c'*(b+2)+b)
        = 6 * ∑ a ∈ Finset.range (4*k), ∑ c' ∈ Finset.range (c a), Pr k z a c' := by
    intro c hc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c' hc' => ?_)
    rw [Finset.mem_range] at ha hc'
    exact har a c' ha (lt_of_lt_of_le hc' (hc a))
  have hsum : ∑ i, z i = 0 := by
    have t := total b (4*k) f hL hR
    have t2 := key (fun _ => 4*k) (fun _ => le_rfl)
    rw [t2] at t
    simp only [colsum k hk1] at t
    have e : ∀ a ∈ Finset.range (4*k),
        ((if 3*k+a < 4*k then (if a < k-1 then (-1 : ℤ) else 0) else 0)
        + (if a - 3*k < 4*k then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
        + (if a < 4*k then zz k z a else 0)) =
        -(if a < k-1 then (1 : ℤ) else 0) + ((if a < 4*k-1 then (1 : ℤ) else 0) - (if a < 3*k then (1 : ℤ) else 0))
        + (fun _ => (1 : ℤ)) a * zz k z a := by
      intro a ha
      rw [Finset.mem_range] at ha
      simp only [one_mul]
      split_ifs <;> omega
    have zs1 : ∑ a ∈ Finset.range (4*k), zz k z a = ∑ i, z i := by
      have := zz_sum k z (fun _ => 1)
      simpa using this
    rw [Finset.sum_congr rfl e] at t
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, cnt,
      one_mul, zs1] at t
    omega
  refine ⟨fun i => ?_, hsum, fun P => ?_⟩
  · have h1 := ar_bound f ((k+i.val)*(b+2)+b) ((k+i.val)*(b+2)+b)
    rw [har _ _ (by omega) (by omega), Pr_diag] at h1
    omega
  · obtain ⟨ε, hε1, hεi⟩ := eps_ex k Pᶜ
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ a, c a = min (a + ε a) (4*k) := ⟨_, fun _ => rfl⟩
    have hc4 : ∀ a, c a ≤ 4*k := fun a => by rw [hc]; exact min_le_right _ _
    have mono : Monotone c := by
      intro a a' h
      rw [hc, hc]
      have := hε1 a
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [h']
      · omega
    have st := staircase b (4*k) f hL hR c hc4 mono
    rw [key c hc4] at st
    simp only [colsum k hk1] at st
    have e : ∀ a ∈ Finset.range (4*k),
        ((if 3*k+a < c a then (if a < k-1 then (-1 : ℤ) else 0) else 0)
        + (if a - 3*k < c a then (if 3*k ≤ a ∧ a < 4*k-1 then (1 : ℤ) else 0) else 0)
        + (if a < c a then zz k z a else 0)) =
        ((if a < 4*k-1 then (1 : ℤ) else 0) - (if a < 3*k then (1 : ℤ) else 0))
        + (fun a => ((ε a : ℕ) : ℤ)) a * zz k z a := by
      intro a ha
      rw [Finset.mem_range] at ha
      have h1 := hε1 a
      have h2 := hc a
      simp only
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h3 | h3
      · rw [h3] at h2 ⊢
        split_ifs <;> omega
      · rw [h3] at h2 ⊢
        split_ifs <;> omega
    rw [Finset.sum_congr rfl e] at st
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, cnt, zz_sum, hεi] at st
    have e2 : ∑ i : Fin (2*k), (((if i ∈ Pᶜ then 1 else 0 : ℕ)) : ℤ) * z i = ∑ i ∈ Pᶜ, z i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ Pᶜ)]
      have a1 : ∑ i ∈ Finset.univ.filter (fun i => i ∈ Pᶜ), (((if i ∈ Pᶜ then 1 else 0 : ℕ)) : ℤ) * z i
          = ∑ i ∈ Pᶜ, z i := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [if_pos hi]
        simp
      have a2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ Pᶜ), (((if i ∈ Pᶜ then 1 else 0 : ℕ)) : ℤ) * z i
          = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        rw [Finset.mem_filter] at hi
        rw [if_neg hi.2]
        simp
      rw [a1, a2, add_zero]
    rw [e2] at st
    have e3 := Finset.sum_add_sum_compl P z
    omega

def col (z : ℤ) : Fin 3 := ⟨(z % 3).toNat, by omega⟩

lemma col_val (z : ℤ) : ((col z).val : ℤ) = z % 3 := by
  show ((z % 3).toNat : ℤ) = z % 3
  omega

def fN (N : ℕ → ℕ → ℤ) (x y : ℕ) : Fin 3 := col ((x : ℤ) + y - 2 * N x y)

lemma stp_col (u v : ℤ) : stp (col u) (col v) = if (v - u) % 3 = 1 then 1 else -1 := by
  rw [stp_eq]
  have h1 := col_val u
  have h2 := col_val v
  have h3 := (col u).isLt
  have h4 := (col v).isLt
  split_ifs with c1 c2 c2 <;> omega

lemma hs_fN (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N (x+1) y - N x y) % 3 ≠ 2) :
    hs (fN N) x y = 1 - 2 * ((N (x+1) y - N x y) % 3) := by
  unfold hs fN
  rw [stp_col]
  push_cast
  split_ifs with c <;> omega

lemma vs_fN (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N x (y+1) - N x y) % 3 ≠ 2) :
    vs (fN N) x y = 1 - 2 * ((N x (y+1) - N x y) % 3) := by
  unfold vs fN
  rw [stp_col]
  push_cast
  split_ifs with c <;> omega

lemma fN_ne_h (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N (x+1) y - N x y) % 3 ≠ 2) :
    fN N x y ≠ fN N (x+1) y := by
  intro e
  have := congrArg (fun a : Fin 3 => (a.val : ℤ)) e
  simp only [fN, col_val] at this
  push_cast at this
  omega

lemma fN_ne_v (N : ℕ → ℕ → ℤ) (x y : ℕ) (h : (N x (y+1) - N x y) % 3 ≠ 2) :
    fN N x y ≠ fN N x (y+1) := by
  intro e
  have := congrArg (fun a : Fin 3 => (a.val : ℤ)) e
  simp only [fN, col_val] at this
  push_cast at this
  omega

lemma fN_legal (b D : ℕ) (N : ℕ → ℕ → ℤ)
    (hH : ∀ x < D, ∀ y ≤ D, (x % (b+2) ≤ b ∨ y % (b+2) ≤ b) → ((x+1) % (b+2) ≤ b ∨ y % (b+2) ≤ b) →
      (N (x+1) y - N x y) % 3 ≠ 2)
    (hV : ∀ x ≤ D, ∀ y < D, (x % (b+2) ≤ b ∨ y % (b+2) ≤ b) → (x % (b+2) ≤ b ∨ (y+1) % (b+2) ≤ b) →
      (N x (y+1) - N x y) % 3 ≠ 2) : Lg b D (fN N) := by
  intro x hx y hy hm
  exact ⟨fun h1 h2 => fN_ne_h N x y (hH x h1 y hy hm h2), fun h1 h2 => fN_ne_v N x y (hV x hx y h1 hm h2)⟩

lemma fN_rim (D : ℕ) (N : ℕ → ℕ → ℤ)
    (h : ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D → N x y % 3 = 0) : Rm D (fN N) := by
  intro x hx y hy hb
  have h1 := h x hx y hy hb
  have h2 := col_val ((x : ℤ) + y - 2 * N x y)
  unfold fN
  omega

def Nr (Sx Sy Tx Ty : ℕ) (x y : ℕ) : ℤ :=
  if Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1) then
    (if x = Tx ∨ y = Sy then 2 else 1) else 0

lemma Nr_eq0 {Sx Sy Tx Ty x y : ℕ} (h : ¬ (Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1))) :
    Nr Sx Sy Tx Ty x y = 0 := by
  unfold Nr; rw [if_neg h]

lemma Nr_eq1 {Sx Sy Tx Ty x y : ℕ} (h : Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1))
    (h2 : ¬ (x = Tx ∨ y = Sy)) : Nr Sx Sy Tx Ty x y = 1 := by
  unfold Nr; rw [if_pos h, if_neg h2]

lemma Nr_eq2 {Sx Sy Tx Ty x y : ℕ} (h : Sx ≤ x ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy ∧ (Tx ≤ x + 1 ∨ Sy ≤ y + 1))
    (h2 : x = Tx ∨ y = Sy) : Nr Sx Sy Tx Ty x y = 2 := by
  unfold Nr; rw [if_pos h, if_pos h2]

lemma Nr_h (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (x y : ℕ)
    (hS : ¬ (x + 1 = Sx ∧ y = Sy)) :
    (Nr Sx Sy Tx Ty (x+1) y - Nr Sx Sy Tx Ty x y) % 3 ≠ 2 := by
  unfold Nr
  split_ifs <;> omega

lemma Nr_v (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (x y : ℕ)
    (hT : ¬ (x = Tx ∧ y + 1 = Ty)) :
    (Nr Sx Sy Tx Ty x (y+1) - Nr Sx Sy Tx Ty x y) % 3 ≠ 2 := by
  unfold Nr
  split_ifs <;> omega

lemma Nr_h_act (Sx Sy Tx Ty : ℕ) (x y : ℕ) (h : Nr Sx Sy Tx Ty (x+1) y ≠ Nr Sx Sy Tx Ty x y) :
    (Tx ≤ x + 2 ∧ x ≤ Tx ∧ Ty ≤ y ∧ y ≤ Sy) ∨ (x + 1 = Sx ∧ Ty ≤ y ∧ y ≤ Sy) := by
  unfold Nr at h
  split_ifs at h <;> omega

lemma Nr_v_act (Sx Sy Tx Ty : ℕ) (x y : ℕ) (h : Nr Sx Sy Tx Ty x (y+1) ≠ Nr Sx Sy Tx Ty x y) :
    (Sy ≤ y + 2 ∧ y ≤ Sy ∧ Sx ≤ x ∧ x ≤ Tx) ∨ (y + 1 = Ty ∧ Sx ≤ x ∧ x ≤ Tx) := by
  unfold Nr at h
  split_ifs at h <;> omega

lemma Nr_zero_out (Sx Sy Tx Ty : ℕ) (x y : ℕ) (h : x < Sx ∨ Tx < x ∨ y < Ty ∨ Sy < y) :
    Nr Sx Sy Tx Ty x y = 0 := Nr_eq0 (by omega)

def dh (N : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ := (N (x+1) y - N x y) % 3
def dv (N : ℕ → ℕ → ℤ) (x y : ℕ) : ℤ := (N x (y+1) - N x y) % 3
def W8 (N : ℕ → ℕ → ℤ) (X Y : ℕ) : ℤ :=
  dh N X Y + dh N (X+1) Y + dv N (X+2) Y + dv N (X+2) (Y+1)
    - dh N X (Y+2) - dh N (X+1) (Y+2) - dv N X Y - dv N X (Y+1)

lemma W8_S (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (h1 : X + 1 = Sx) (h2 : Y + 1 = Sy) : W8 (Nr Sx Sy Tx Ty) X Y = 3 := by
  unfold W8 dh dv
  simp (disch := omega) only [Nr_eq0, Nr_eq1, Nr_eq2]
  norm_num

lemma W8_T (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (h1 : X + 1 = Tx) (h2 : Y + 1 = Ty) : W8 (Nr Sx Sy Tx Ty) X Y = -3 := by
  unfold W8 dh dv
  simp (disch := omega) only [Nr_eq0, Nr_eq1, Nr_eq2]
  norm_num

lemma W8_O (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (a1 : X + 1 = Sx ∨ X + 4 ≤ Sx ∨ Sx + 3 ≤ X + 1) (a2 : X + 1 = Tx ∨ X + 4 ≤ Tx ∨ Tx + 3 ≤ X + 1)
    (a3 : Y + 1 = Sy ∨ Y + 4 ≤ Sy ∨ Sy + 3 ≤ Y + 1) (a4 : Y + 1 = Ty ∨ Y + 4 ≤ Ty ∨ Ty + 3 ≤ Y + 1)
    (nS : ¬ (X + 1 = Sx ∧ Y + 1 = Sy)) (nT : ¬ (X + 1 = Tx ∧ Y + 1 = Ty)) :
    W8 (Nr Sx Sy Tx Ty) X Y = 0 := by
  unfold W8 dh dv
  rcases a1 with a1|a1|a1 <;> rcases a2 with a2|a2|a2 <;> rcases a3 with a3|a3|a3 <;>
    rcases a4 with a4|a4|a4 <;>
    (try simp (disch := omega) only [Nr_eq0, Nr_eq1, Nr_eq2]) <;> omega

def sep (u v : ℕ) : Prop := u + 3 ≤ v ∨ v + 3 ≤ u

def NS (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (x y : ℕ) : ℤ :=
  ∑ r ∈ Finset.range R, Nr (Sx r) (Sy r) (Tx r) (Ty r) x y

def Fam (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) : Prop :=
  (∀ r < R, Sx r + 3 ≤ Tx r ∧ Ty r + 3 ≤ Sy r) ∧
  (∀ r < R, ∀ r' < R, r ≠ r' →
    sep (Sx r) (Sx r') ∧ sep (Sy r) (Sy r') ∧ sep (Tx r) (Tx r') ∧ sep (Ty r) (Ty r')) ∧
  (∀ r < R, ∀ r' < R, sep (Sx r) (Tx r') ∧ sep (Ty r) (Sy r'))

lemma uniq_h (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y r r' : ℕ)
    (hr : r < R) (hr' : r' < R)
    (h : Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y ≠ Nr (Sx r) (Sy r) (Tx r) (Ty r) x y)
    (h' : Nr (Sx r') (Sy r') (Tx r') (Ty r') (x+1) y ≠ Nr (Sx r') (Sy r') (Tx r') (Ty r') x y) :
    r = r' := by
  by_contra hne
  have a := Nr_h_act _ _ _ _ x y h
  have a' := Nr_h_act _ _ _ _ x y h'
  have b1 := hF.2.1 r hr r' hr' hne
  have b2 := hF.2.2 r hr r' hr'
  have b3 := hF.2.2 r' hr' r hr
  unfold sep at b1 b2 b3
  omega

lemma uniq_v (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y r r' : ℕ)
    (hr : r < R) (hr' : r' < R)
    (h : Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) ≠ Nr (Sx r) (Sy r) (Tx r) (Ty r) x y)
    (h' : Nr (Sx r') (Sy r') (Tx r') (Ty r') x (y+1) ≠ Nr (Sx r') (Sy r') (Tx r') (Ty r') x y) :
    r = r' := by
  by_contra hne
  have a := Nr_v_act _ _ _ _ x y h
  have a' := Nr_v_act _ _ _ _ x y h'
  have b1 := hF.2.1 r hr r' hr' hne
  have b2 := hF.2.2 r hr r' hr'
  have b3 := hF.2.2 r' hr' r hr
  unfold sep at b1 b2 b3
  omega

lemma NS_h (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    (NS R Sx Sy Tx Ty (x+1) y - NS R Sx Sy Tx Ty x y = 0 ∧
      ∀ r < R, Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y) ∨
    ∃ r0 < R, NS R Sx Sy Tx Ty (x+1) y - NS R Sx Sy Tx Ty x y =
      Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) (x+1) y - Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y ∧
      ∀ r < R, r ≠ r0 → Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
  unfold NS
  rw [← Finset.sum_sub_distrib]
  by_cases h : ∃ r0 < R, Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) (x+1) y ≠ Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y
  · obtain ⟨r0, hr0, hne⟩ := h
    have key : ∀ r < R, r ≠ r0 →
        Nr (Sx r) (Sy r) (Tx r) (Ty r) (x+1) y = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
      intro r hr hrr
      by_contra hc
      exact hrr (uniq_h R Sx Sy Tx Ty hF x y r r0 hr hr0 hc hne)
    refine Or.inr ⟨r0, hr0, ?_, key⟩
    rw [Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [Finset.mem_range] at hr
      rw [key r hr hrr, sub_self]
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh
  · push_neg at h
    refine Or.inl ⟨?_, h⟩
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [h r hr, sub_self]

lemma NS_v (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    (NS R Sx Sy Tx Ty x (y+1) - NS R Sx Sy Tx Ty x y = 0 ∧
      ∀ r < R, Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y) ∨
    ∃ r0 < R, NS R Sx Sy Tx Ty x (y+1) - NS R Sx Sy Tx Ty x y =
      Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x (y+1) - Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y ∧
      ∀ r < R, r ≠ r0 → Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
  unfold NS
  rw [← Finset.sum_sub_distrib]
  by_cases h : ∃ r0 < R, Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x (y+1) ≠ Nr (Sx r0) (Sy r0) (Tx r0) (Ty r0) x y
  · obtain ⟨r0, hr0, hne⟩ := h
    have key : ∀ r < R, r ≠ r0 →
        Nr (Sx r) (Sy r) (Tx r) (Ty r) x (y+1) = Nr (Sx r) (Sy r) (Tx r) (Ty r) x y := by
      intro r hr hrr
      by_contra hc
      exact hrr (uniq_v R Sx Sy Tx Ty hF x y r r0 hr hr0 hc hne)
    refine Or.inr ⟨r0, hr0, ?_, key⟩
    rw [Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [Finset.mem_range] at hr
      rw [key r hr hrr, sub_self]
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh
  · push_neg at h
    refine Or.inl ⟨?_, h⟩
    refine Finset.sum_eq_zero (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [h r hr, sub_self]

lemma NS_dh (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    dh (NS R Sx Sy Tx Ty) x y = ∑ r ∈ Finset.range R, dh (Nr (Sx r) (Sy r) (Tx r) (Ty r)) x y := by
  unfold dh
  rcases NS_h R Sx Sy Tx Ty hF x y with ⟨h1, h2⟩ | ⟨r0, hr0, h1, h2⟩
  · rw [h1, Finset.sum_eq_zero (fun r hr => by rw [h2 r (Finset.mem_range.mp hr), sub_self]; rfl)]
    rfl
  · rw [h1, Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [h2 r (Finset.mem_range.mp hr) hrr, sub_self]
      rfl
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh

lemma NS_dv (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ) :
    dv (NS R Sx Sy Tx Ty) x y = ∑ r ∈ Finset.range R, dv (Nr (Sx r) (Sy r) (Tx r) (Ty r)) x y := by
  unfold dv
  rcases NS_v R Sx Sy Tx Ty hF x y with ⟨h1, h2⟩ | ⟨r0, hr0, h1, h2⟩
  · rw [h1, Finset.sum_eq_zero (fun r hr => by rw [h2 r (Finset.mem_range.mp hr), sub_self]; rfl)]
    rfl
  · rw [h1, Finset.sum_eq_single r0]
    · intro r hr hrr
      rw [h2 r (Finset.mem_range.mp hr) hrr, sub_self]
      rfl
    · intro hh
      exact absurd (Finset.mem_range.mpr hr0) hh

lemma NS_W8 (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (X Y : ℕ) :
    W8 (NS R Sx Sy Tx Ty) X Y = ∑ r ∈ Finset.range R, W8 (Nr (Sx r) (Sy r) (Tx r) (Ty r)) X Y := by
  unfold W8
  simp only [NS_dh R Sx Sy Tx Ty hF, NS_dv R Sx Sy Tx Ty hF, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

lemma lat_sep (p u v : ℕ) (hp : 3 ≤ p) (h : u % p = v % p) : u = v ∨ u + 3 ≤ v ∨ v + 3 ≤ u := by
  rcases lt_trichotomy u v with c | c | c
  · right; left
    have h1 : (v - u) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    have h2 : p ≤ v - u := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
    omega
  · left; exact c
  · right; right
    have h1 : (u - v) % p = 0 := Nat.sub_mod_eq_zero_of_mod_eq h
    have h2 : p ≤ u - v := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
    omega

lemma NS_dh_ne (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ)
    (h : ∀ r < R, ¬ (x + 1 = Sx r ∧ y = Sy r)) : dh (NS R Sx Sy Tx Ty) x y ≠ 2 := by
  unfold dh
  rcases NS_h R Sx Sy Tx Ty hF x y with ⟨h1, _⟩ | ⟨r0, hr0, h1, _⟩
  · rw [h1]; decide
  · rw [h1]
    exact Nr_h _ _ _ _ (hF.1 r0 hr0).1 (hF.1 r0 hr0).2 x y (h r0 hr0)

lemma NS_dv_ne (R : ℕ) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty) (x y : ℕ)
    (h : ∀ r < R, ¬ (x = Tx r ∧ y + 1 = Ty r)) : dv (NS R Sx Sy Tx Ty) x y ≠ 2 := by
  unfold dv
  rcases NS_v R Sx Sy Tx Ty hF x y with ⟨h1, _⟩ | ⟨r0, hr0, h1, _⟩
  · rw [h1]; decide
  · rw [h1]
    exact Nr_v _ _ _ _ (hF.1 r0 hr0).1 (hF.1 r0 hr0).2 x y (h r0 hr0)

lemma ar_fN (N : ℕ → ℕ → ℤ) (X Y : ℕ)
    (h1 : dh N X Y ≠ 2) (h2 : dh N (X+1) Y ≠ 2) (h3 : dv N (X+2) Y ≠ 2) (h4 : dv N (X+2) (Y+1) ≠ 2)
    (h5 : dh N X (Y+2) ≠ 2) (h6 : dh N (X+1) (Y+2) ≠ 2) (h7 : dv N X Y ≠ 2) (h8 : dv N X (Y+1) ≠ 2) :
    ar (fN N) X Y = -2 * W8 N X Y := by
  have e : ar (fN N) X Y = hs (fN N) X Y + hs (fN N) (X+1) Y + vs (fN N) (X+2) Y + vs (fN N) (X+2) (Y+1)
      - hs (fN N) X (Y+2) - hs (fN N) (X+1) (Y+2) - vs (fN N) X Y - vs (fN N) X (Y+1) := by
    unfold ar pl
    ring_nf
  unfold dh dv at *
  rw [e, hs_fN N _ _ h1, hs_fN N _ _ h2, vs_fN N _ _ h3, vs_fN N _ _ h4, hs_fN N _ _ h5,
    hs_fN N _ _ h6, vs_fN N _ _ h7, vs_fN N _ _ h8]
  unfold W8 dh dv
  ring

lemma W8_val (b : ℕ) (hb : 0 < b) (Sx Sy Tx Ty : ℕ) (hx : Sx + 3 ≤ Tx) (hy : Ty + 3 ≤ Sy) (X Y : ℕ)
    (hl : Sx % (b+2) = b+1 ∧ Sy % (b+2) = b+1 ∧ Tx % (b+2) = b+1 ∧ Ty % (b+2) = b+1)
    (hX : (X+1) % (b+2) = b+1) (hY : (Y+1) % (b+2) = b+1) :
    W8 (Nr Sx Sy Tx Ty) X Y = 3 * (if X+1 = Sx ∧ Y+1 = Sy then 1 else 0)
      - 3 * (if X+1 = Tx ∧ Y+1 = Ty then 1 else 0) := by
  by_cases hS : X+1 = Sx ∧ Y+1 = Sy
  · have hT : ¬ (X+1 = Tx ∧ Y+1 = Ty) := by omega
    rw [if_pos hS, if_neg hT, W8_S Sx Sy Tx Ty hx hy X Y hS.1 hS.2]
    norm_num
  · by_cases hT : X+1 = Tx ∧ Y+1 = Ty
    · rw [if_neg hS, if_pos hT, W8_T Sx Sy Tx Ty hx hy X Y hT.1 hT.2]
      norm_num
    · rw [if_neg hS, if_neg hT]
      have a1 := lat_sep (b+2) (X+1) Sx (by omega) (by omega)
      have a2 := lat_sep (b+2) (X+1) Tx (by omega) (by omega)
      have a3 := lat_sep (b+2) (Y+1) Sy (by omega) (by omega)
      have a4 := lat_sep (b+2) (Y+1) Ty (by omega) (by omega)
      rw [W8_O Sx Sy Tx Ty hx hy X Y (by omega) (by omega) (by omega) (by omega) hS hT]
      norm_num

theorem NS_fits (b s R : ℕ) (hb : 0 < b) (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty)
    (hlat : ∀ r < R, Sx r % (b+2) = b+1 ∧ Sy r % (b+2) = b+1 ∧ Tx r % (b+2) = b+1 ∧ Ty r % (b+2) = b+1)
    (hbd : ∀ r < R, 1 ≤ Sx r ∧ 1 ≤ Ty r ∧ Tx r < s*(b+2)+b ∧ Sy r < s*(b+2)+b) :
    Lg b (s*(b+2)+b) (fN (NS R Sx Sy Tx Ty)) ∧ Rm (s*(b+2)+b) (fN (NS R Sx Sy Tx Ty)) ∧
    ∀ a c : ℕ, ar (fN (NS R Sx Sy Tx Ty)) (a*(b+2)+b) (c*(b+2)+b) =
      6 * ∑ r ∈ Finset.range R, ((if a*(b+2)+b+1 = Tx r ∧ c*(b+2)+b+1 = Ty r then (1 : ℤ) else 0)
        - (if a*(b+2)+b+1 = Sx r ∧ c*(b+2)+b+1 = Sy r then (1 : ℤ) else 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine fN_legal b _ _ (fun x hx y hy hm hm' => ?_) (fun x hx y hy hm hm' => ?_)
    · have := NS_dh_ne R Sx Sy Tx Ty hF x y (fun r hr ⟨e1, e2⟩ => by
        have h1 := (hlat r hr).1
        have h2 := (hlat r hr).2.1
        rw [← e1] at h1
        rw [← e2] at h2
        omega)
      unfold dh at this
      exact this
    · have := NS_dv_ne R Sx Sy Tx Ty hF x y (fun r hr ⟨e1, e2⟩ => by
        have h1 := (hlat r hr).2.2.1
        have h2 := (hlat r hr).2.2.2
        rw [← e1] at h1
        rw [← e2] at h2
        omega)
      unfold dv at this
      exact this
  · refine fN_rim _ _ (fun x hx y hy hbd' => ?_)
    unfold NS
    rw [Finset.sum_eq_zero (fun r hr => Nr_zero_out _ _ _ _ x y (by
      have := hbd r (Finset.mem_range.mp hr)
      omega))]
    rfl
  · intro a c
    have m0 : ∀ t : ℕ, (t*(b+2)+b) % (b+2) = b := fun t => (dm (b+2) t b (by omega)).1
    have m1 : ∀ t : ℕ, (t*(b+2)+b+1) % (b+2) = b+1 := fun t => by
      rw [Nat.add_assoc]; exact (dm (b+2) t (b+1) (by omega)).1
    have m2 : ∀ t : ℕ, (t*(b+2)+b+2) % (b+2) = 0 := fun t => by
      have : t*(b+2)+b+2 = (t+1)*(b+2) + 0 := by ring
      rw [this]; exact (dm (b+2) (t+1) 0 (by omega)).1
    have nh : ∀ x y : ℕ, y % (b+2) ≠ b+1 → ∀ r < R, ¬ (x + 1 = Sx r ∧ y = Sy r) := by
      intro x y hy r hr ⟨_, e2⟩
      have h2 := (hlat r hr).2.1
      rw [← e2] at h2
      exact hy h2
    have nv : ∀ x y : ℕ, x % (b+2) ≠ b+1 → ∀ r < R, ¬ (x = Tx r ∧ y + 1 = Ty r) := by
      intro x y hx r hr ⟨e1, _⟩
      have h1 := (hlat r hr).2.2.1
      rw [← e1] at h1
      exact hx h1
    have b0 : b ≠ b+1 := by omega
    have b2 : (0 : ℕ) ≠ b+1 := by omega
    rw [ar_fN _ _ _
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m0]; exact b0)))
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m0]; exact b0)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m2]; exact b2)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m2]; exact b2)))
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m2]; exact b2)))
      (NS_dh_ne R Sx Sy Tx Ty hF _ _ (nh _ _ (by rw [m2]; exact b2)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m0]; exact b0)))
      (NS_dv_ne R Sx Sy Tx Ty hF _ _ (nv _ _ (by rw [m0]; exact b0))),
      NS_W8 R Sx Sy Tx Ty hF, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    rw [W8_val b hb _ _ _ _ (hF.1 r hr).1 (hF.1 r hr).2 _ _ (hlat r hr) (m1 a) (m1 c)]
    ring

theorem suff_reduce (k b : ℕ) (hk : 2 ≤ k) (hb : 0 < b) (z : Fin (2*k) → ℤ) (R : ℕ)
    (Sx Sy Tx Ty : ℕ → ℕ) (hF : Fam R Sx Sy Tx Ty)
    (hlat : ∀ r < R, Sx r % (b+2) = b+1 ∧ Sy r % (b+2) = b+1 ∧ Tx r % (b+2) = b+1 ∧ Ty r % (b+2) = b+1)
    (hbd : ∀ r < R, 1 ≤ Sx r ∧ 1 ≤ Ty r ∧ Tx r < (4*k)*(b+2)+b ∧ Sy r < (4*k)*(b+2)+b)
    (hcount : ∀ a c, a < 4*k → c < 4*k →
      ∑ r ∈ Finset.range R, ((if a*(b+2)+b+1 = Tx r ∧ c*(b+2)+b+1 = Ty r then (1 : ℤ) else 0)
        - (if a*(b+2)+b+1 = Sx r ∧ c*(b+2)+b+1 = Sy r then (1 : ℤ) else 0)) = Pr k z a c) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  fits (profile z)) := by
  obtain ⟨hL, hR, hA⟩ := NS_fits b (4*k) R hb Sx Sy Tx Ty hF hlat hbd
  dsimp only
  refine ⟨fN (NS R Sx Sy Tx Ty), hL, hR, fun i => ?_⟩
  have e2 : ar (fN (NS R Sx Sy Tx Ty)) (i.1.val*(b+2)+b) (i.2.val*(b+2)+b) = 6 * Pr k z i.1.val i.2.val := by
    rw [hA, hcount _ _ i.1.isLt i.2.isLt]
  calc _ = ar (fN (NS R Sx Sy Tx Ty)) (i.1.val*(b+2)+b) (i.2.val*(b+2)+b) := by
          unfold ar pl hs vs stp
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
          ring_nf
    _ = 6 * Pr k z i.1.val i.2.val := e2
    _ = _ := rfl

def cl (b u : ℕ) : ℕ := u*(b+2)+b+1

lemma cl_lt (b u v : ℕ) (hb : 0 < b) (h : u < v) : cl b u + 3 ≤ cl b v := by
  have := mul_le_s (b+2) u v h
  unfold cl; omega

lemma cl_sep (b u v : ℕ) (hb : 0 < b) (h : u ≠ v) : sep (cl b u) (cl b v) := by
  unfold sep
  rcases Nat.lt_or_gt_of_ne h with c | c
  · left; exact cl_lt b u v hb c
  · right; exact cl_lt b v u hb c

lemma cl_inj (b u v : ℕ) (hb : 0 < b) : cl b u = cl b v ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    have := cl_sep b u v hb hne
    unfold sep at this; omega
  · intro h; rw [h]

lemma cl_mod (b u : ℕ) : cl b u % (b+2) = b+1 := by
  unfold cl; rw [Nat.add_assoc]; exact (dm (b+2) u (b+1) (by omega)).1

lemma cl_bd (b u s : ℕ) (h : u < s) : 1 ≤ cl b u ∧ cl b u < s*(b+2)+b := by
  have := mul_le_s (b+2) u s h
  unfold cl; omega

def SA (k : ℕ) (mm : ℕ → ℕ) (r : ℕ) : ℕ := if r < k-1 then r else k + mm (r-(k-1))
def SC (k : ℕ) (mm : ℕ → ℕ) (r : ℕ) : ℕ := if r < k-1 then 3*k + r else k + mm (r-(k-1))
def TA (k q : ℕ) (pp : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r < k-1 then (if r < q then k + pp r else 3*k + r) else 3*k + (r-(k-1))
def TC (k q : ℕ) (pp : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r < k-1 then (if r < q then k + pp r else r) else r - (k-1)

section FH
variable (k q : ℕ) (hk : 2 ≤ k) (hq : q ≤ k-1) (pp mm : ℕ → ℕ)
    (pl : ∀ i < q, pp i < 2*k) (ml : ∀ i < q, mm i < 2*k)
    (pi : ∀ i < q, ∀ j < q, pp i = pp j → i = j) (mi : ∀ i < q, ∀ j < q, mm i = mm j → i = j)
    (pm : ∀ i < q, ∀ j < q, pp i ≠ mm j)
include hk hq

include pl ml in
lemma fh1 (r : ℕ) (hr : r < k-1+q) :
    SA k mm r < TA k q pp r ∧ TC k q pp r < SC k mm r ∧ SC k mm r < 4*k ∧ TA k q pp r < 4*k := by
  have A1 : r < q → pp r < 2*k := pl r
  have A3 : r - (k-1) < q → mm (r-(k-1)) < 2*k := ml (r-(k-1))
  unfold SA SC TA TC
  split_ifs <;> omega

include mi in
lemma fhSA (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') : SA k mm r ≠ SA k mm r' := by
  have A6 : r - (k-1) < q → r' - (k-1) < q → mm (r-(k-1)) = mm (r'-(k-1)) → r-(k-1) = r'-(k-1) :=
    fun a b => mi _ a _ b
  unfold SA
  split_ifs <;> omega

include ml mi in
lemma fhSC (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') : SC k mm r ≠ SC k mm r' := by
  have A3 : r - (k-1) < q → mm (r-(k-1)) < 2*k := ml (r-(k-1))
  have A4 : r' - (k-1) < q → mm (r'-(k-1)) < 2*k := ml (r'-(k-1))
  have A6 : r - (k-1) < q → r' - (k-1) < q → mm (r-(k-1)) = mm (r'-(k-1)) → r-(k-1) = r'-(k-1) :=
    fun a b => mi _ a _ b
  unfold SC
  split_ifs <;> omega

include pl pi in
lemma fhTA (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') :
    TA k q pp r ≠ TA k q pp r' := by
  have A1 : r < q → pp r < 2*k := pl r
  have A2 : r' < q → pp r' < 2*k := pl r'
  have A5 : r < q → r' < q → pp r = pp r' → r = r' := fun a b => pi r a r' b
  unfold TA
  split_ifs <;> omega

include pi in
lemma fhTC (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) (hne : r ≠ r') :
    TC k q pp r ≠ TC k q pp r' := by
  have A5 : r < q → r' < q → pp r = pp r' → r = r' := fun a b => pi r a r' b
  unfold TC
  split_ifs <;> omega

include pl ml pm in
lemma fhST (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) : SA k mm r ≠ TA k q pp r' := by
  have A2 : r' < q → pp r' < 2*k := pl r'
  have A3 : r - (k-1) < q → mm (r-(k-1)) < 2*k := ml (r-(k-1))
  have A8 : r' < q → r - (k-1) < q → pp r' ≠ mm (r-(k-1)) := fun a b => pm _ a _ b
  unfold SA TA
  split_ifs <;> omega

include pl ml pm in
lemma fhTS (r r' : ℕ) (hr : r < k-1+q) (hr' : r' < k-1+q) : TC k q pp r ≠ SC k mm r' := by
  have A1 : r < q → pp r < 2*k := pl r
  have A4 : r' - (k-1) < q → mm (r'-(k-1)) < 2*k := ml (r'-(k-1))
  have A7 : r < q → r' - (k-1) < q → pp r ≠ mm (r'-(k-1)) := fun a b => pm _ a _ b
  unfold TC SC
  split_ifs <;> omega

end FH

lemma ind_sum2 (n a c : ℕ) (g : ℕ → ℕ) :
    ∑ r ∈ Finset.range n, (if a = r ∧ c = g r then (1 : ℤ) else 0) = if a < n ∧ c = g a then 1 else 0 := by
  have e : ∀ r ∈ Finset.range n, (if a = r ∧ c = g r then (1 : ℤ) else 0) =
      if r = a then (if c = g a then 1 else 0) else 0 := by
    intro r _
    by_cases h : r = a
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]
  rw [Finset.sum_congr rfl e, sum_ind]
  by_cases h1 : a < n <;> by_cases h2 : c = g a <;> simp [h1, h2]

lemma ind_sum3 (n a c k : ℕ) :
    ∑ j ∈ Finset.range n, (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) =
      if 3*k ≤ a ∧ a - 3*k < n ∧ c = a - 3*k then 1 else 0 := by
  have e : ∀ j ∈ Finset.range n, (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) =
      if j = a - 3*k then (if 3*k ≤ a ∧ c = a - 3*k then 1 else 0) else 0 := by
    intro j _
    by_cases h : j = a - 3*k
    · rw [if_pos h]
      by_cases h2 : 3*k ≤ a ∧ c = a - 3*k
      · rw [if_pos h2, if_pos (by omega)]
      · rw [if_neg h2, if_neg (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [Finset.sum_congr rfl e, sum_ind]
  split_ifs <;> omega

lemma count_holes (k q : ℕ) (hk : 2 ≤ k) (hq : q ≤ k-1) (pp mm : ℕ → ℕ) (z : Fin (2*k) → ℤ)
    (cnt : ∀ a, ∑ i ∈ Finset.range q, ((if a = k + pp i then (1 : ℤ) else 0)
      - (if a = k + mm i then (1 : ℤ) else 0)) = zz k z a) (a c : ℕ) :
    ∑ r ∈ Finset.range (k-1+q), ((if a = TA k q pp r ∧ c = TC k q pp r then (1 : ℤ) else 0)
      - (if a = SA k mm r ∧ c = SC k mm r then (1 : ℤ) else 0)) = Pr k z a c := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_add, Finset.sum_range_add]
  have g2t : ∀ j ∈ Finset.range q, (if a = TA k q pp (k-1+j) ∧ c = TC k q pp (k-1+j) then (1 : ℤ) else 0)
      = if a = 3*k + j ∧ c = j then 1 else 0 := by
    intro j _
    have e1 : TA k q pp (k-1+j) = 3*k + j := by unfold TA; rw [if_neg (by omega)]; congr 1; omega
    have e2 : TC k q pp (k-1+j) = j := by unfold TC; rw [if_neg (by omega)]; omega
    rw [e1, e2]
  have g2s : ∀ j ∈ Finset.range q, (if a = SA k mm (k-1+j) ∧ c = SC k mm (k-1+j) then (1 : ℤ) else 0)
      = if a = c then (if a = k + mm j then 1 else 0) else 0 := by
    intro j _
    have e1 : SA k mm (k-1+j) = k + mm j := by unfold SA; rw [if_neg (by omega)]; congr 2; omega
    have e2 : SC k mm (k-1+j) = k + mm j := by unfold SC; rw [if_neg (by omega)]; congr 2; omega
    rw [e1, e2]
    split_ifs <;> omega
  have g1s : ∀ r ∈ Finset.range (k-1), (if a = SA k mm r ∧ c = SC k mm r then (1 : ℤ) else 0)
      = if a = r ∧ c = 3*k + r then 1 else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    unfold SA SC
    rw [if_pos hr, if_pos hr]
  have hsplit : k - 1 = q + (k-1-q) := by omega
  have g1t : ∑ r ∈ Finset.range (k-1), (if a = TA k q pp r ∧ c = TC k q pp r then (1 : ℤ) else 0) =
      ∑ r ∈ Finset.range q, (if a = c then (if a = k + pp r then (1 : ℤ) else 0) else 0) +
      ∑ j ∈ Finset.range (k-1-q), (if a = 3*k + (q+j) ∧ c = q + j then (1 : ℤ) else 0) := by
    rw [hsplit, Finset.sum_range_add]
    have e3 : q + (k - 1 - q) - q = k - 1 - q := by omega
    rw [e3]
    congr 1
    · refine Finset.sum_congr rfl (fun r hr => ?_)
      rw [Finset.mem_range] at hr
      have t1 : TA k q pp r = k + pp r := by simp [TA, hr, show r < k - 1 from by omega]
      have t2 : TC k q pp r = k + pp r := by simp [TC, hr, show r < k - 1 from by omega]
      rw [t1, t2]
      split_ifs <;> omega
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      have t1 : TA k q pp (q+j) = 3*k + (q+j) := by
        simp [TA, show q + j < k - 1 from by omega]
      have t2 : TC k q pp (q+j) = q + j := by
        simp [TC, show q + j < k - 1 from by omega]
      rw [t1, t2]
  rw [Finset.sum_congr rfl g2t, Finset.sum_congr rfl g2s, Finset.sum_congr rfl g1s, g1t,
    ind_sum2 (k-1) a c (fun r => 3*k + r)]
  have comb : ∑ j ∈ Finset.range (k-1-q), (if a = 3*k + (q+j) ∧ c = q + j then (1 : ℤ) else 0) +
      ∑ j ∈ Finset.range q, (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) =
      ∑ j ∈ Finset.range (k-1), (if a = 3*k + j ∧ c = j then (1 : ℤ) else 0) := by
    rw [hsplit, Finset.sum_range_add, add_comm]
    have e3 : q + (k - 1 - q) - q = k - 1 - q := by omega
    rw [e3]
  rw [ind_sum3 (k-1) a c k] at comb
  have hc := cnt a
  rw [Finset.sum_sub_distrib] at hc
  rw [Pr_split k (by omega)]
  by_cases hac : a = c
  · subst hac
    simp only [if_pos (rfl : a = a)]
    split_ifs <;> omega
  · simp only [if_neg hac, if_neg (Ne.symm hac), Finset.sum_const_zero]
    split_ifs <;> omega

theorem suff_of (k b : ℕ) (hk : 2 ≤ k) (hb : 0 < b) (z : Fin (2*k) → ℤ) (q : ℕ) (hq : q ≤ k-1)
    (pp mm : ℕ → ℕ)
    (pl : ∀ i < q, pp i < 2*k) (ml : ∀ i < q, mm i < 2*k)
    (pi : ∀ i < q, ∀ j < q, pp i = pp j → i = j) (mi : ∀ i < q, ∀ j < q, mm i = mm j → i = j)
    (pm : ∀ i < q, ∀ j < q, pp i ≠ mm j)
    (cnt : ∀ a, ∑ i ∈ Finset.range q, ((if a = k + pp i then (1 : ℤ) else 0)
      - (if a = k + mm i then (1 : ℤ) else 0)) = zz k z a) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  fits (profile z)) := by
  have F1 := fun r hr => fh1 (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (mm := mm) (pl := pl)
    (ml := ml) r hr
  refine suff_reduce k b hk hb z (k-1+q) (fun r => cl b (SA k mm r)) (fun r => cl b (SC k mm r))
    (fun r => cl b (TA k q pp r)) (fun r => cl b (TC k q pp r)) ⟨?_, ?_, ?_⟩ ?_ ?_ ?_
  · intro r hr
    exact ⟨cl_lt b _ _ hb (F1 r hr).1, cl_lt b _ _ hb (F1 r hr).2.1⟩
  · intro r hr r' hr' hne
    exact ⟨cl_sep b _ _ hb (fhSA (k := k) (q := q) (hk := hk) (hq := hq) (mm := mm) (mi := mi) r r' hr hr' hne),
      cl_sep b _ _ hb (fhSC (k := k) (q := q) (hk := hk) (hq := hq) (mm := mm) (ml := ml) (mi := mi)
        r r' hr hr' hne),
      cl_sep b _ _ hb (fhTA (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (pl := pl) (pi := pi)
        r r' hr hr' hne),
      cl_sep b _ _ hb (fhTC (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (pi := pi)
        r r' hr hr' hne)⟩
  · intro r hr r' hr'
    exact ⟨cl_sep b _ _ hb (fhST (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (mm := mm) (pl := pl)
        (ml := ml) (pm := pm) r r' hr hr'),
      cl_sep b _ _ hb (fhTS (k := k) (q := q) (hk := hk) (hq := hq) (pp := pp) (mm := mm) (pl := pl)
        (ml := ml) (pm := pm) r r' hr hr')⟩
  · intro r _
    exact ⟨cl_mod b _, cl_mod b _, cl_mod b _, cl_mod b _⟩
  · intro r hr
    have h := F1 r hr
    exact ⟨(cl_bd b _ (4*k) (by omega)).1, (cl_bd b _ (4*k) (by omega)).1,
      (cl_bd b _ (4*k) h.2.2.2).2, (cl_bd b _ (4*k) h.2.2.1).2⟩
  · intro a c _ _
    show ∑ r ∈ Finset.range (k-1+q), ((if cl b a = cl b (TA k q pp r) ∧ cl b c = cl b (TC k q pp r)
      then (1 : ℤ) else 0) - (if cl b a = cl b (SA k mm r) ∧ cl b c = cl b (SC k mm r) then (1 : ℤ) else 0))
      = Pr k z a c
    simp only [cl_inj b _ _ hb]
    exact count_holes k q hk hq pp mm z cnt a c

lemma enum (k : ℕ) (s : Finset (Fin (2*k))) (n : ℕ) (hn : s.card = n) : ∃ pp : ℕ → ℕ,
    (∀ i < n, pp i < 2*k) ∧ (∀ i < n, ∀ j < n, pp i = pp j → i = j) ∧
    (∀ i < n, ∃ t ∈ s, pp i = t.val) ∧
    (∀ a, ∑ i ∈ Finset.range n, (if a = k + pp i then (1 : ℤ) else 0) =
      ∑ t ∈ s, (if a = k + t.val then (1 : ℤ) else 0)) := by
  let e := s.equivFinOfCardEq hn
  refine ⟨fun i => if h : i < n then (e.symm ⟨i, h⟩).val.val else 0, fun i hi => ?_,
    fun i hi j hj hij => ?_, fun i hi => ?_, fun a => ?_⟩
  · simp only [dif_pos hi]
    exact (e.symm ⟨i, hi⟩).val.isLt
  · simp only [dif_pos hi, dif_pos hj] at hij
    have h1 : e.symm ⟨i, hi⟩ = e.symm ⟨j, hj⟩ := Subtype.ext (Fin.ext hij)
    have h2 := congrArg Fin.val (e.symm.injective h1)
    simpa using h2
  · refine ⟨(e.symm ⟨i, hi⟩).val, (e.symm ⟨i, hi⟩).prop, ?_⟩
    simp only [dif_pos hi]
  · rw [← Fin.sum_univ_eq_sum_range (fun i => if a = k + (if h : i < n then (e.symm ⟨i, h⟩).val.val else 0)
      then (1 : ℤ) else 0) n]
    have e1 : ∀ i : Fin n, (if a = k + (if h : i.val < n then (e.symm ⟨i.val, h⟩).val.val else 0)
        then (1 : ℤ) else 0) = (fun x : s => if a = k + x.val.val then (1 : ℤ) else 0) (e.symm i) := by
      intro i
      simp only [dif_pos i.isLt]
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Equiv.sum_comp e.symm
      (fun x : s => if a = k + x.val.val then (1 : ℤ) else 0)]
    exact Finset.sum_coe_sort s (fun t => if a = k + t.val then (1 : ℤ) else 0)

lemma good_data (k : ℕ) (z : Fin (2*k) → ℤ) (hz : GoodZ k z) : ∃ q : ℕ, ∃ pp mm : ℕ → ℕ, q ≤ k-1 ∧
    (∀ i < q, pp i < 2*k) ∧ (∀ i < q, mm i < 2*k) ∧
    (∀ i < q, ∀ j < q, pp i = pp j → i = j) ∧ (∀ i < q, ∀ j < q, mm i = mm j → i = j) ∧
    (∀ i < q, ∀ j < q, pp i ≠ mm j) ∧
    (∀ a, ∑ i ∈ Finset.range q, ((if a = k + pp i then (1 : ℤ) else 0)
      - (if a = k + mm i then (1 : ℤ) else 0)) = zz k z a) := by
  obtain ⟨h1, h2, h3⟩ := hz
  let P := Finset.univ.filter (fun t : Fin (2*k) => z t = 1)
  let M := Finset.univ.filter (fun t : Fin (2*k) => z t = -1)
  have tern : ∀ t, z t = (if z t = 1 then (1 : ℤ) else 0) - (if z t = -1 then (1 : ℤ) else 0) := by
    intro t
    have := h1 t
    split_ifs <;> omega
  have hPM : P.card = M.card := by
    have e : ∑ t, z t = (P.card : ℤ) - M.card := by
      rw [Finset.sum_congr rfl (fun t _ => tern t), Finset.sum_sub_distrib, Finset.sum_boole,
        Finset.sum_boole]
    rw [h2] at e
    omega
  have hq : P.card ≤ k-1 := by
    have e := h3 P
    have e2 : ∑ i ∈ P, z i = ∑ i ∈ P, (1 : ℤ) := Finset.sum_congr rfl (fun t ht => by
      simp only [P, Finset.mem_filter] at ht
      exact ht.2)
    rw [e2] at e
    simp at e
    omega
  obtain ⟨pp, pl, pi, pmem, psum⟩ := enum k P P.card rfl
  obtain ⟨mm, ml, mi, mmem, msum⟩ := enum k M P.card hPM.symm
  refine ⟨P.card, pp, mm, hq, pl, ml, pi, mi, fun i hi j hj hij => ?_, fun a => ?_⟩
  · obtain ⟨t, ht, e1⟩ := pmem i hi
    obtain ⟨t', ht', e2⟩ := mmem j hj
    have : t = t' := Fin.ext (by omega)
    subst this
    simp only [P, M, Finset.mem_filter] at ht ht'
    rw [ht.2] at ht'
    exact absurd ht'.2 (by norm_num)
  · rw [Finset.sum_sub_distrib, psum, msum]
    simp only [P, M, Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    unfold zz
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have := h1 t
    split_ifs <;> omega

theorem char_suf (k b : ℕ) (hk : 2 ≤ k) (hb : 0 < b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, GoodZ k z → fits (profile z)) := by
  intro s l p D mesh C legal rim step hx vy around F V fits profile z hz
  obtain ⟨q, pp, mm, hq, pl, ml, pi, mi, pm, cnt⟩ := good_data k z hz
  exact suff_of k b hk hb z q hq pp mm pl ml pi mi pm cnt

theorem char_fits (k b : ℕ) (hk : 2 ≤ k) (hb : 0 < b) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  ∀ z, fits (profile z) ↔ GoodZ k z) := by
  have h1 := char_nec k b hk hb
  have h2 := char_suf k b hk hb
  dsimp only at h1 h2 ⊢
  exact fun z => ⟨h1 z, h2 z⟩

end R

lemma encM_congr {k : ℕ} {m : Fin (2*k) → ℕ} {A B : (Fin (2*k) → ℤ) → Prop} (h : ∀ z, A z ↔ B z)
    (hA : EncM k m A) : EncM k m B := by
  obtain ⟨h0, N, bound, src, dst, shift, h1⟩ := hA
  exact ⟨h0, N, bound, src, dst, shift, fun z => (h z).symm.trans (h1 z)⟩

lemma count_lb {k : ℕ} (m : Fin (2*k) → ℕ) (hm : ∀ i, 0 < m i)
    (h3 : (Finset.univ.filter (fun i => m i = 1)).card ≤ 3) : 4*k-3 ≤ ∑ i, m i := by
  have h1 : ∀ i, (if m i = 1 then 1 else 2) ≤ m i := fun i => by
    have := hm i
    split_ifs with h <;> omega
  have h2 : ∑ i, (if m i = 1 then 1 else 2) + (Finset.univ.filter (fun i => m i = 1)).card = 2*(2*k) := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    have e : ∀ i, ((if m i = 1 then 1 else 2) + if m i = 1 then 1 else 0) = 2 := fun i => by
      split_ifs <;> rfl
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h4 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h1 i)
  omega

theorem rc_final (t : ℕ) (ht : 2 ≤ t) (Tr : bO t × Bool → bO t × Bool → ℤ)
    (hdiag : ∀ u, Tr u u ≤ 0)
    (hc : ∀ d : Fin (2*t) → Fin 3, ((∑ i, ((((d i).val : ℕ) : ℤ) - 1)) = 0 ∧
        (∑ i, max 0 ((((d i).val : ℕ) : ℤ) - 1)) ≤ (t : ℤ) - 1) ↔
        bFK Tr (fun o : bO t => (((d o.1).val : ℕ) : ℤ) - 1) Finset.univ) : btest t := by
  rw [btest_iff]
  let zzS : (Fin (2*t) → Fin 3) → bO t → ℤ := fun d o => (((d o.1).val : ℕ) : ℤ) - 1
  let d0 : Fin (2*t) → Fin 3 := fun _ => (1 : Fin 3)
  have hL0 : ((∑ i, ((((d0 i).val : ℕ) : ℤ) - 1)) = 0 ∧
      (∑ i, max 0 ((((d0 i).val : ℕ) : ℤ) - 1)) ≤ (t : ℤ) - 1) :=
    ⟨by simp [d0], by simp [d0] <;> omega⟩
  have F0r : bFK Tr (fun _ => 0) Finset.univ := by
    have := (hc d0).1 hL0
    have e : (fun o : bO t => (((d0 o.1).val : ℕ) : ℤ) - 1) = fun _ => 0 := by
      funext o; show (((1 : Fin 3).val : ℕ) : ℤ) - 1 = 0; decide
    rw [e] at this; exact this
  obtain ⟨ρ, hρ⟩ := bshift_nonneg Tr F0r
  let Ta : bO t × Bool → bO t × Bool → ℤ := fun u v => Tr u v + ρ u.1 - ρ v.1
  have hTad : ∀ u, Ta u u = 0 := by
    intro u
    obtain ⟨ν, h1, _⟩ := F0r
    have a : ν u - ν u ≤ Tr u u := h1 u u (Finset.mem_univ _) (Finset.mem_univ _)
    have b := hdiag u
    show Tr u u + ρ u.1 - ρ u.1 = 0
    linarith
  have hTad' : ∀ o, Ta (o,false) (o,false) = 0 := fun o => hTad (o,false)
  have hM : (0:ℤ) ≤ 4*(t:ℤ) - 5 := by omega
  have hTfb : ∀ u v, (min (Ta u v) (4*(t:ℤ) - 5)).toNat < 4*t-4 := by
    intro u v
    have h0 : 0 ≤ min (Ta u v) (4*(t:ℤ) - 5) := le_min (hρ u v) hM
    have h1 : min (Ta u v) (4*(t:ℤ) - 5) ≤ 4*(t:ℤ) - 5 := min_le_right _ _
    have h2 : (((min (Ta u v) (4*(t:ℤ) - 5)).toNat : ℕ) : ℤ) = min (Ta u v) (4*(t:ℤ) - 5) :=
      Int.toNat_of_nonneg h0
    omega
  let Tf : bO t × Bool → bO t × Bool → Fin (4*t-4) := fun u v =>
    ⟨(min (Ta u v) (4*(t:ℤ) - 5)).toNat, hTfb u v⟩
  have hTf : (fun u v => (((Tf u v).val : ℕ) : ℤ)) = fun u v => min (Ta u v) (4*(t:ℤ) - 5) := by
    funext u v; exact Int.toNat_of_nonneg (le_min (hρ u v) hM)
  refine ⟨Tf, fun u => ?_, fun d => ?_⟩
  · show (min (Ta u u) (4*(t:ℤ) - 5)).toNat = 0
    simp [hTad u, min_eq_left hM]
  · rw [hTf]
    have key : ((∑ i, ((((d i).val : ℕ) : ℤ) - 1)) = 0 ∧
        (∑ i, max 0 ((((d i).val : ℕ) : ℤ) - 1)) ≤ (t : ℤ) - 1) ↔ bPnn (bW Ta (zzS d)) :=
      (hc d).trans ((bFK_shift Tr (zzS d) ρ).symm.trans (bpnn_iff_FK Ta (zzS d) hTad').symm)
    constructor
    · intro hL
      exact bpnn_cap Ta (zzS d) (4*(t:ℤ) - 5) hρ hM (bhz t ht d hL) (key.1 hL)
    · intro hP
      exact key.2 (bpnn_mono (fun u v => min (Ta u v) (4*(t:ℤ) - 5)) Ta (zzS d)
        (fun u v => min_le_left _ _) hP)

section rcGen
variable {O : Type} [Fintype O] [DecidableEq O]

def rcElim (T : O × Bool → O × Bool → ℤ) : List O → (O × Bool → O × Bool → ℤ)
  | [] => T
  | x :: L => rcElim (bET T x 0) L

def rcK (K : Finset O) : List O → Finset O
  | [] => K
  | x :: L => rcK (K.erase x) L

lemma rc_memK (L : List O) : ∀ (K : Finset O) (o : O), o ∈ rcK K L ↔ o ∈ K ∧ o ∉ L := by
  induction L with
  | nil => intro K o; simp [rcK]
  | cons x L ih =>
    intro K o
    rw [rcK, ih, Finset.mem_erase, List.mem_cons]
    tauto

lemma rc_elim_le (L : List O) : ∀ (T : O × Bool → O × Bool → ℤ) (u v : O × Bool),
    rcElim T L u v ≤ T u v := by
  induction L with
  | nil => intro T u v; exact le_refl _
  | cons x L ih =>
    intro T u v
    exact le_trans (ih (bET T x 0) u v) (bET_le' T x 0 u v)

lemma rc_elimL (L : List O) : ∀ (T : O × Bool → O × Bool → ℤ) (K : Finset O) (zz0 : O → ℤ),
    (∀ x ∈ L, x ∈ K) → L.Nodup → (∀ x ∈ L, zz0 x = 0) → bFK T zz0 K →
    bFK (rcElim T L) zz0 (rcK K L) ∧ ∀ zz : O → ℤ, (∀ x ∈ L, zz x = 0) →
      (bFK T zz K ↔ bFK (rcElim T L) zz (rcK K L)) := by
  induction L with
  | nil => intro T K zz0 _ _ _ h; exact ⟨h, fun zz _ => Iff.rfl⟩
  | cons x L ih =>
    intro T K zz0 hK hnd hz0 h
    have hxL : x ∈ x :: L := List.mem_cons.2 (Or.inl rfl)
    have hsub : ∀ y ∈ L, y ∈ x :: L := fun y hy => List.mem_cons.2 (Or.inr hy)
    have hx : x ∈ K := hK x hxL
    have hnd' := List.nodup_cons.1 hnd
    have r := belim_fwd T zz0 K x 0 hx (hz0 x hxL) h
    have hK' : ∀ y ∈ L, y ∈ K.erase x := fun y hy =>
      Finset.mem_erase.2 ⟨fun e => hnd'.1 (by rw [← e]; exact hy), hK y (hsub y hy)⟩
    have IH := ih (bET T x 0) (K.erase x) zz0 hK' hnd'.2 (fun y hy => hz0 y (hsub y hy)) r.2
    refine ⟨IH.1, fun zz hzz => ?_⟩
    exact (belim_iff T zz K x 0 hx (hzz x hxL) r.1).trans (IH.2 zz (fun y hy => hzz y (hsub y hy)))

end rcGen

section rcB2
variable {k N : ℕ}

def rcPi (src dst : (i : Fin (2*k)) →
    Fin (@ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2) → Fin N) :
    (bO k ⊕ Fin N) × Bool → Fin N
  | (Sum.inl o, false) => src o.1 o.2
  | (Sum.inl o, true) => dst o.1 o.2
  | (Sum.inr n, _) => n

def rcS (N : ℕ) (shift : (i : Fin (2*k)) →
    Fin (@ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2) → ℤ) :
    (bO k ⊕ Fin N) × Bool → ℤ
  | (Sum.inl o, true) => shift o.1 o.2
  | (Sum.inl _, false) => 0
  | (Sum.inr _, _) => 0

def rcT (cB : Fin N → Fin N → ℤ)
    (src dst : (i : Fin (2*k)) → Fin (@ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2) → Fin N)
    (shift : (i : Fin (2*k)) → Fin (@ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2) → ℤ)
    (u v : (bO k ⊕ Fin N) × Bool) : ℤ :=
  cB (rcPi src dst u) (rcPi src dst v) + rcS N shift v - rcS N shift u

lemma rc_B2 (cB : Fin N → Fin N → ℤ) (hcB : ∀ a, cB a a = 0)
    (src dst : (i : Fin (2*k)) → Fin (@ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2) → Fin N)
    (shift : (i : Fin (2*k)) → Fin (@ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2) → ℤ)
    (z : Fin (2*k) → ℤ) :
    (∃ H : Fin N → ℤ, (∀ a b, H b - H a ≤ cB a b) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)) ↔
    bFK (rcT cB src dst shift) (Sum.elim (fun o : bO k => z o.1) (fun _ : Fin N => 0))
      Finset.univ := by
  constructor
  · rintro ⟨H, h1, h2⟩
    refine ⟨fun u => H (rcPi src dst u) + rcS N shift u, fun u v _ _ => ?_, ?_⟩
    · have := h1 (rcPi src dst u) (rcPi src dst v)
      show H (rcPi src dst v) + rcS N shift v - (H (rcPi src dst u) + rcS N shift u) ≤
        cB (rcPi src dst u) (rcPi src dst v) + rcS N shift v - rcS N shift u
      linarith
    · rintro (o | n) _
      · have := h2 o.1 o.2
        show H (dst o.1 o.2) + shift o.1 o.2 - (H (src o.1 o.2) + 0) = z o.1
        linarith
      · show H n + 0 - (H n + 0) = 0
        ring
  · rintro ⟨ν, h1, h2⟩
    refine ⟨fun n => ν (Sum.inr n, false), fun a b => ?_, fun i j => ?_⟩
    · have := h1 (Sum.inr a, false) (Sum.inr b, false) (Finset.mem_univ _) (Finset.mem_univ _)
      have e : rcT cB src dst shift (Sum.inr a, false) (Sum.inr b, false) = cB a b := by
        show cB a b + 0 - 0 = cB a b; ring
      rw [e] at this; exact this
    · let p : bO k := ⟨i, j⟩
      have a1 := h1 (Sum.inr (src i j), false) (Sum.inl p, false) (Finset.mem_univ _)
        (Finset.mem_univ _)
      have a2 := h1 (Sum.inl p, false) (Sum.inr (src i j), false) (Finset.mem_univ _)
        (Finset.mem_univ _)
      have a3 := h1 (Sum.inr (dst i j), false) (Sum.inl p, true) (Finset.mem_univ _)
        (Finset.mem_univ _)
      have a4 := h1 (Sum.inl p, true) (Sum.inr (dst i j), false) (Finset.mem_univ _)
        (Finset.mem_univ _)
      have a5 := h2 (Sum.inl p) (Finset.mem_univ _)
      have e1 : rcT cB src dst shift (Sum.inr (src i j), false) (Sum.inl p, false) = 0 := by
        show cB (src i j) (src i j) + 0 - 0 = 0; rw [hcB]; ring
      have e2 : rcT cB src dst shift (Sum.inl p, false) (Sum.inr (src i j), false) = 0 := by
        show cB (src i j) (src i j) + 0 - 0 = 0; rw [hcB]; ring
      have e3 : rcT cB src dst shift (Sum.inr (dst i j), false) (Sum.inl p, true) = shift i j := by
        show cB (dst i j) (dst i j) + shift i j - 0 = shift i j; rw [hcB]; ring
      have e4 : rcT cB src dst shift (Sum.inl p, true) (Sum.inr (dst i j), false) = - shift i j := by
        show cB (dst i j) (dst i j) + 0 - shift i j = - shift i j; rw [hcB]; ring
      have e5 : Sum.elim (fun o : bO k => z o.1) (fun _ : Fin N => 0) (Sum.inl p) = z i := rfl
      rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4; rw [e5] at a5
      show z i = shift i j + ν (Sum.inr (dst i j), false) - ν (Sum.inr (src i j), false)
      linarith

end rcB2

theorem rc_core (k : ℕ) (hk : 2 ≤ k)
    (h : EncM k (fun i : Fin (2*k) => @ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2)
      (GoodZ k)) : btest k := by
  obtain ⟨_, N, bound, src, dst, shift, hE⟩ := h
  let zS : (Fin (2*k) → Fin 3) → Fin (2*k) → ℤ := fun d i => (((d i).val : ℕ) : ℤ) - 1
  let Fe : (Fin (2*k) → ℤ) → (Fin N → ℤ) → Prop := fun z H =>
    (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
      ∀ i j, z i = shift i j + H (dst i j) - H (src i j)
  have hG : ∀ d, GoodZ k (zS d) ↔ ((∑ i, ((((d i).val : ℕ) : ℤ) - 1)) = 0 ∧
        (∑ i, max 0 ((((d i).val : ℕ) : ℤ) - 1)) ≤ (k : ℤ) - 1) := by
    intro d
    constructor
    · intro hg; exact ⟨hg.2.1, possum_of_good _ hg⟩
    · intro hl
      refine good_of _ (fun i => ?_) hl.1 hl.2
      have := (d i).isLt
      show -1 ≤ (((d i).val : ℕ) : ℤ) - 1 ∧ (((d i).val : ℕ) : ℤ) - 1 ≤ 1
      omega
  let d0 : Fin (2*k) → Fin 3 := fun _ => (1 : Fin 3)
  have hG0 : GoodZ k (zS d0) := (hG d0).2 ⟨by simp [d0], by simp [d0] <;> omega⟩
  obtain ⟨H0, hH0⟩ := (hE (zS d0)).1 hG0
  have hbaa : ∀ a c, bound a a = some c → 0 ≤ c := fun a c hc => by
    have := hH0.1 a a c hc; linarith
  let Hd : (Fin (2*k) → Fin 3) → Fin N → ℤ := fun d => Classical.epsilon (fun H => Fe (zS d) H)
  let B : ℤ := ∑ d, ∑ a, ∑ b, |Hd d b - Hd d a|
  have hB : ∀ d a b, Hd d b - Hd d a ≤ B := by
    intro d a b
    calc Hd d b - Hd d a ≤ |Hd d b - Hd d a| := le_abs_self _
      _ ≤ ∑ b', |Hd d b' - Hd d a| :=
          Finset.single_le_sum (f := fun b' => |Hd d b' - Hd d a|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ b)
      _ ≤ ∑ a', ∑ b', |Hd d b' - Hd d a'| :=
          Finset.single_le_sum (f := fun a' => ∑ b', |Hd d b' - Hd d a'|)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ a)
      _ ≤ B :=
          Finset.single_le_sum (f := fun d' => ∑ a', ∑ b', |Hd d' b' - Hd d' a'|)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
            (Finset.mem_univ d)
  let cB : Fin N → Fin N → ℤ := fun a b => if a = b then 0 else (bound a b).getD B
  have hcB : ∀ a, cB a a = 0 := fun a => if_pos rfl
  have B1 : ∀ d, GoodZ k (zS d) ↔ ∃ H : Fin N → ℤ, (∀ a b, H b - H a ≤ cB a b) ∧
      ∀ i j, zS d i = shift i j + H (dst i j) - H (src i j) := by
    intro d
    constructor
    · intro hg
      have hh : ∃ H, Fe (zS d) H := (hE (zS d)).1 hg
      have hspec : Fe (zS d) (Hd d) := Classical.epsilon_spec hh
      refine ⟨Hd d, fun a b => ?_, hspec.2⟩
      show Hd d b - Hd d a ≤ (if a = b then 0 else (bound a b).getD B)
      split_ifs with hab
      · subst hab; simp
      · cases hb : bound a b with
        | none => simp only [Option.getD_none]; exact hB d a b
        | some c => simp only [Option.getD_some]; exact hspec.1 a b c hb
    · rintro ⟨H, h1, h2⟩
      refine (hE (zS d)).2 ⟨H, fun u v c huv => ?_, h2⟩
      by_cases e : u = v
      · subst e; have := hbaa _ c huv; linarith
      · have := h1 u v
        have e2 : cB u v = c := by
          show (if u = v then 0 else (bound u v).getD B) = c
          rw [if_neg e, huv]; rfl
        rw [e2] at this; exact this
  let T' := rcT cB src dst shift
  let zzP : (Fin (2*k) → ℤ) → (bO k ⊕ Fin N) → ℤ := fun z =>
    Sum.elim (fun o : bO k => z o.1) (fun _ : Fin N => 0)
  let L : List (bO k ⊕ Fin N) := (List.finRange N).map Sum.inr
  have hLnd : L.Nodup := (List.nodup_finRange N).map Sum.inr_injective
  have hLmem : ∀ n : Fin N, (Sum.inr n : bO k ⊕ Fin N) ∈ L := fun n =>
    List.mem_map.2 ⟨n, List.mem_finRange n, rfl⟩
  have hLinl : ∀ o : bO k, (Sum.inl o : bO k ⊕ Fin N) ∉ L := fun o h => by
    obtain ⟨n, _, e⟩ := List.mem_map.1 h
    exact Sum.inr_ne_inl e
  have hzL : ∀ z, ∀ x ∈ L, zzP z x = 0 := fun z x hx => by
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hx
    rfl
  have F0 : bFK T' (zzP (zS d0)) Finset.univ :=
    (rc_B2 cB hcB src dst shift (zS d0)).1 ((B1 d0).1 hG0)
  have EL := rc_elimL L T' Finset.univ (zzP (zS d0)) (fun _ _ => Finset.mem_univ _) hLnd (hzL _) F0
  let Tf := rcElim T' L
  let Kf := rcK (Finset.univ : Finset (bO k ⊕ Fin N)) L
  have hKf : ∀ o, o ∈ Kf ↔ ∃ p, Sum.inl p = o := by
    intro o
    rw [rc_memK]
    constructor
    · rintro ⟨_, hno⟩
      cases o with
      | inl p => exact ⟨p, rfl⟩
      | inr n => exact absurd (hLmem n) hno
    · rintro ⟨p, rfl⟩
      exact ⟨Finset.mem_univ _, hLinl p⟩
  let Tr : bO k × Bool → bO k × Bool → ℤ := fun u v => Tf (Sum.inl u.1, u.2) (Sum.inl v.1, v.2)
  have chain : ∀ d, GoodZ k (zS d) ↔
      bFK Tr (fun o : bO k => (((d o.1).val : ℕ) : ℤ) - 1) Finset.univ := by
    intro d
    have c1 := B1 d
    have c2 := rc_B2 cB hcB src dst shift (zS d)
    have c3 := EL.2 (zzP (zS d)) (hzL _)
    have c4 := bFK_transport Sum.inl Kf hKf Tf (zzP (zS d))
    exact c1.trans (c2.trans (c3.trans c4))
  refine rc_final k hk Tr (fun u => ?_) (fun d => (hG d).symm.trans (chain d))
  have h1 := rc_elim_le L T' (Sum.inl u.1, u.2) (Sum.inl u.1, u.2)
  have e : T' (Sum.inl u.1, u.2) (Sum.inl u.1, u.2) = 0 := by
    show cB _ _ + rcS N shift (Sum.inl u.1, u.2) - rcS N shift (Sum.inl u.1, u.2) = 0
    rw [hcB]; ring
  show Tf (Sum.inl u.1, u.2) (Sum.inl u.1, u.2) ≤ 0
  linarith

lemma rc_good_perm {k : ℕ} (σ : Fin (2*k) ≃ Fin (2*k)) (z : Fin (2*k) → ℤ) (hz : GoodZ k z) :
    GoodZ k (fun i => z (σ i)) := by
  refine ⟨fun i => hz.1 (σ i), ?_, fun P => ?_⟩
  · rw [Equiv.sum_comp σ z]; exact hz.2.1
  · have := hz.2.2 (P.map σ.toEmbedding)
    rw [Finset.sum_map] at this
    exact this

lemma rc_encM_perm {k : ℕ} {m m' : Fin (2*k) → ℕ} {Acc : (Fin (2*k) → ℤ) → Prop}
    (σ : Fin (2*k) ≃ Fin (2*k)) (hσ : ∀ i, m (σ i) = m' i) (hA : EncM k m Acc) :
    EncM k m' (fun z => Acc (fun i => z (σ.symm i))) := by
  obtain ⟨hm, N, bound, src, dst, shift, hE⟩ := hA
  refine ⟨fun i => by rw [← hσ i]; exact hm (σ i), N, bound,
    fun i j => src (σ i) (Fin.cast (hσ i).symm j),
    fun i j => dst (σ i) (Fin.cast (hσ i).symm j),
    fun i j => shift (σ i) (Fin.cast (hσ i).symm j), fun z => ?_⟩
  show Acc (fun i => z (σ.symm i)) ↔ _
  rw [hE]
  constructor
  · rintro ⟨H, h1, h2⟩
    refine ⟨H, h1, fun i j => ?_⟩
    have := h2 (σ i) (Fin.cast (hσ i).symm j)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  · rintro ⟨H, h1, h2⟩
    refine ⟨H, h1, fun i' j' => ?_⟩
    obtain ⟨i, rfl⟩ := σ.surjective i'
    have e : Fin.cast (hσ i).symm (Fin.cast (hσ i) j') = j' := Fin.ext rfl
    have := h2 i (Fin.cast (hσ i) j')
    simp only [e] at this
    show z (σ.symm (σ i)) = _
    rw [Equiv.symm_apply_apply]
    exact this

lemma rc_count {k : ℕ} (hk : 2 ≤ k) (m : Fin (2*k) → ℕ) (hm : ∀ i, 0 < m i)
    (h3 : (Finset.univ.filter (fun i => m i = 1)).card ≤ 3) (hs : ∑ i, m i ≤ 4*k-3) :
    (Finset.univ.filter (fun i => m i = 1)).card = 3 ∧ ∀ i, m i = 1 ∨ m i = 2 := by
  have h1 : ∀ i, (if m i = 1 then 1 else 2) ≤ m i := fun i => by
    have := hm i
    split_ifs with h <;> omega
  have h2 : ∑ i, (if m i = 1 then 1 else 2) + (Finset.univ.filter (fun i => m i = 1)).card
      = 2*(2*k) := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    have e : ∀ i, ((if m i = 1 then 1 else 2) + if m i = 1 then 1 else 0) = 2 := fun i => by
      split_ifs <;> rfl
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h4 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h1 i)
  have hc : (Finset.univ.filter (fun i => m i = 1)).card = 3 := le_antisymm h3 (by omega)
  have heq : ∑ i, (if m i = 1 then 1 else 2) = ∑ i, m i := le_antisymm h4 (by omega)
  refine ⟨hc, fun i => ?_⟩
  have := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => h1 i)).1 heq i
    (Finset.mem_univ _)
  split_ifs at this with h <;> omega

lemma rc_perm_exists {k : ℕ} (hk : 2 ≤ k) (m : Fin (2*k) → ℕ)
    (h3 : (Finset.univ.filter (fun i => m i = 1)).card = 3) (h12 : ∀ i, m i = 1 ∨ m i = 2) :
    ∃ σ : Fin (2*k) ≃ Fin (2*k),
      ∀ i, m (σ i) = @ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2 := by
  classical
  have cA : Fintype.card {i : Fin (2*k) // i.val < 3} = 3 := by
    have e : {i : Fin (2*k) // i.val < 3} ≃ Fin 3 :=
      { toFun := fun x => ⟨x.1.val, x.2⟩
        invFun := fun j => ⟨⟨j.val, by have := j.isLt; omega⟩, j.isLt⟩
        left_inv := fun x => rfl
        right_inv := fun j => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have cS : Fintype.card {i : Fin (2*k) // m i = 1} = 3 := by
    rw [Fintype.card_subtype]; exact h3
  have cA' : Fintype.card {i : Fin (2*k) // ¬ i.val < 3} = 2*k-3 := by
    rw [Fintype.card_subtype_compl, cA, Fintype.card_fin]
  have cS' : Fintype.card {i : Fin (2*k) // ¬ m i = 1} = 2*k-3 := by
    rw [Fintype.card_subtype_compl, cS, Fintype.card_fin]
  let e1 : {i : Fin (2*k) // i.val < 3} ≃ {i : Fin (2*k) // m i = 1} :=
    Fintype.equivOfCardEq (cA.trans cS.symm)
  let e2 : {i : Fin (2*k) // ¬ i.val < 3} ≃ {i : Fin (2*k) // ¬ m i = 1} :=
    Fintype.equivOfCardEq (cA'.trans cS'.symm)
  refine ⟨Equiv.subtypeCongr e1 e2, fun i => ?_⟩
  by_cases hi : i.val < 3
  · have ev : (Equiv.subtypeCongr e1 e2) i = (e1 ⟨i, hi⟩).1 := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hi]
    rw [ev, if_pos hi]; exact (e1 ⟨i, hi⟩).2
  · have ev : (Equiv.subtypeCongr e1 e2) i = (e2 ⟨i, hi⟩).1 := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl, hi]
    rw [ev, if_neg hi]
    have := (e2 ⟨i, hi⟩).2
    rcases h12 (e2 ⟨i, hi⟩).1 with h | h
    · exact absurd h this
    · exact h

theorem rc_lower (k : ℕ) (hk : 2 ≤ k) (m : Fin (2*k) → ℕ) (hm : EncM k m (GoodZ k))
    (h3 : (Finset.univ.filter (fun i => m i = 1)).card ≤ 3) (hs : ∑ i, m i ≤ 4*k-3) :
    btest k := by
  obtain ⟨hc3, h12⟩ := rc_count hk m hm.1 h3 hs
  obtain ⟨σ, hσ⟩ := rc_perm_exists hk m hc3 h12
  have h1 := rc_encM_perm σ hσ hm
  have h2 : EncM k (fun i : Fin (2*k) => @ite ℕ (i.val < 3) (Classical.propDecidable (i.val < 3)) 1 2)
      (GoodZ k) := by
    refine encM_congr (fun z => ⟨fun h => ?_, fun h => rc_good_perm σ.symm z h⟩) h1
    have := rc_good_perm σ _ h
    simp only [Equiv.symm_apply_apply] at this
    exact this
  exact rc_core k hk h2

lemma encM_of_fam {k : ℕ} {m : Fin (2*k) → ℕ} {Acc : (Fin (2*k) → ℤ) → Prop} (hm : ∀ i, 0 < m i)
    {N : ℕ} {ι : Type} [Finite ι] (cu cv : ι → Fin N) (cc : ι → ℤ)
    (src dst : (i : Fin (2*k)) → Fin (m i) → Fin N) (shift : (i : Fin (2*k)) → Fin (m i) → ℤ)
    (h : ∀ z, Acc z ↔ ∃ H : Fin N → ℤ, (∀ e, H (cv e) - H (cu e) ≤ cc e) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)) : EncM k m Acc := by
  classical
  haveI := Fintype.ofFinite ι
  let s : Fin N → Fin N → Finset ℤ := fun u v =>
    (Finset.univ.filter (fun e => cu e = u ∧ cv e = v)).image cc
  let bound : Fin N → Fin N → Option ℤ := fun u v =>
    if hs : (s u v).Nonempty then some ((s u v).min' hs) else none
  refine ⟨hm, N, bound, src, dst, shift, fun z => ?_⟩
  rw [h z]
  constructor
  · rintro ⟨H, hb, hr⟩
    refine ⟨H, fun u v c huv => ?_, hr⟩
    simp only [bound] at huv
    split_ifs at huv with hs
    have hc := Option.some.inj huv
    subst hc
    obtain ⟨e, he, hce⟩ := Finset.mem_image.mp ((s u v).min'_mem hs)
    obtain ⟨-, rfl, rfl⟩ := Finset.mem_filter.mp he
    rw [← hce]
    exact hb e
  · rintro ⟨H, hb, hr⟩
    refine ⟨H, fun e => ?_, hr⟩
    have hmem : cc e ∈ s (cu e) (cv e) :=
      Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩
    have hs : (s (cu e) (cv e)).Nonempty := ⟨_, hmem⟩
    have := hb (cu e) (cv e) ((s (cu e) (cv e)).min' hs) (by simp only [bound, dif_pos hs])
    exact this.trans (Finset.min'_le _ _ hmem)

lemma encM_pin {k k' : ℕ} {m : Fin (2*k) → ℕ} {Acc : (Fin (2*k) → ℤ) → Prop}
    {Acc' : (Fin (2*k') → ℤ) → Prop} (a : Fin (2*k') → Fin (2*k)) (p : Fin (2*k) → ℤ)
    (Z : (Fin (2*k') → ℤ) → Fin (2*k) → ℤ) (hZa : ∀ y j, Z y (a j) = y j)
    (hZp : ∀ y i, (∀ j, a j ≠ i) → Z y i = p i) (hAcc : ∀ y, Acc' y ↔ Acc (Z y))
    (h : EncM k m Acc) : EncM k' (fun j => m (a j)) Acc' := by
  classical
  obtain ⟨hm, N, bound, src, dst, shift, hE⟩ := h
  let cu : {uv : Fin N × Fin N // (bound uv.1 uv.2).isSome} ⊕
      ({x : (Σ i : Fin (2*k), Fin (m i)) // ∀ j, a j ≠ x.1} × Bool) → Fin N :=
    Sum.elim (fun e => e.1.1) (fun e => if e.2 then src e.1.1.1 e.1.1.2 else dst e.1.1.1 e.1.1.2)
  let cv : {uv : Fin N × Fin N // (bound uv.1 uv.2).isSome} ⊕
      ({x : (Σ i : Fin (2*k), Fin (m i)) // ∀ j, a j ≠ x.1} × Bool) → Fin N :=
    Sum.elim (fun e => e.1.2) (fun e => if e.2 then dst e.1.1.1 e.1.1.2 else src e.1.1.1 e.1.1.2)
  let cc : {uv : Fin N × Fin N // (bound uv.1 uv.2).isSome} ⊕
      ({x : (Σ i : Fin (2*k), Fin (m i)) // ∀ j, a j ≠ x.1} × Bool) → ℤ :=
    Sum.elim (fun e => (bound e.1.1 e.1.2).get e.2)
      (fun e => if e.2 then p e.1.1.1 - shift e.1.1.1 e.1.1.2 else shift e.1.1.1 e.1.1.2 - p e.1.1.1)
  refine encM_of_fam (fun j => hm (a j)) cu cv cc (fun j r => src (a j) r) (fun j r => dst (a j) r)
    (fun j r => shift (a j) r) (fun y => ?_)
  rw [hAcc y, hE (Z y)]
  constructor
  · rintro ⟨H, hb, hr⟩
    refine ⟨H, ?_, fun j r => ?_⟩
    · rintro (⟨⟨u, v⟩, hs⟩ | ⟨⟨⟨i, r⟩, hi⟩, b⟩)
      · exact hb u v _ (Option.some_get hs).symm
      · have h1 := hr i r
        rw [hZp y i hi] at h1
        cases b
        · simp only [cu, cv, cc, Sum.elim_inr]
          simp only [Bool.false_eq_true, if_false]
          linarith
        · simp only [cu, cv, cc, Sum.elim_inr]
          simp only [if_true]
          linarith
    · have h1 := hr (a j) r
      rw [hZa] at h1
      exact h1
  · rintro ⟨H, hb, hr⟩
    refine ⟨H, fun u v c huv => ?_, fun i r => ?_⟩
    · have h1 := hb (Sum.inl ⟨(u, v), by simp [huv]⟩)
      simp only [cu, cv, cc, Sum.elim_inl] at h1
      have h2 : (bound u v).get (by simp [huv]) = c := by simp [huv]
      rw [h2] at h1
      exact h1
    · by_cases hi : ∃ j, a j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hZa]
        exact hr j r
      · push_neg at hi
        rw [hZp y i hi]
        have h1 := hb (Sum.inr (⟨⟨i, r⟩, hi⟩, true))
        have h2 := hb (Sum.inr (⟨⟨i, r⟩, hi⟩, false))
        simp only [cu, cv, cc, Sum.elim_inr, if_true, Bool.false_eq_true, if_false] at h1 h2
        linarith

lemma goodZ_iff {k : ℕ} (z : Fin (2*k) → ℤ) : GoodZ k z ↔
    (∀ i, -1 ≤ z i ∧ z i ≤ 1) ∧ ∑ i, z i = 0 ∧ ∑ i, max 0 (z i) ≤ (k:ℤ) - 1 :=
  ⟨fun h => ⟨h.1, h.2.1, possum_of_good z h⟩, fun h => good_of z h.1 h.2.1 h.2.2⟩

theorem four_singles (k : ℕ) (hk : 2 ≤ k) (m : Fin (2*k) → ℕ) (h : EncM k m (GoodZ k))
    (h4 : 4 ≤ (Finset.univ.filter (fun i => m i = 1)).card) : EncM 2 (fun _ => 1) (GoodZ 2) := by
  classical
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq h4
  have e1 : {i // i ∈ t} ≃ Fin (2*2) := Fintype.equivOfCardEq (by simp [htc])
  have e2 : {i // i ∉ t} ≃ Fin (k-2) × Bool := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, htc]
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    omega)
  let e : Fin (2*k) ≃ Fin (2*2) ⊕ (Fin (k-2) × Bool) :=
    (Equiv.sumCompl (fun i => i ∈ t)).symm.trans (Equiv.sumCongr e1 e2)
  let q : Fin (k-2) × Bool → ℤ := fun x => if x.2 then 1 else -1
  let Z : (Fin (2*2) → ℤ) → Fin (2*k) → ℤ := fun y i => Sum.elim y q (e i)
  let a : Fin (2*2) → Fin (2*k) := fun j => e.symm (Sum.inl j)
  have hat : ∀ j, a j ∈ t := by
    intro j
    simp [a, e]
  have hma : (fun j => m (a j)) = fun _ => 1 := by
    funext j
    exact (Finset.mem_filter.mp (ht (hat j))).2
  have hZa : ∀ y j, Z y (a j) = y j := by
    intro y j
    simp [Z, a]
  have hZp : ∀ y i, (∀ j, a j ≠ i) → Z y i = Sum.elim (fun _ => 0) q (e i) := by
    intro y i hi
    simp only [Z]
    rcases hx : e i with j | x
    · have : a j = i := by simp only [a, ← hx, Equiv.symm_apply_apply]
      exact absurd this (hi j)
    · rfl
  have hq0 : ∑ x, q x = 0 := by
    rw [Fintype.sum_prod_type]
    simp [q]
  have hq1 : ∑ x, max 0 (q x) = (k:ℤ) - 2 := by
    rw [Fintype.sum_prod_type]
    simp [q]
    omega
  have hsum : ∀ y, ∑ i, Z y i = ∑ j, y j := by
    intro y
    simp only [Z]
    rw [e.sum_comp (fun s => Sum.elim y q s), Fintype.sum_sum_type]
    simp [hq0]
  have hpos : ∀ y, ∑ i, max 0 (Z y i) = ∑ j, max 0 (y j) + ((k:ℤ) - 2) := by
    intro y
    simp only [Z]
    rw [e.sum_comp (fun s => max 0 (Sum.elim y q s)), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hq1]
  have htern : ∀ y, (∀ i, -1 ≤ Z y i ∧ Z y i ≤ 1) ↔ (∀ j, -1 ≤ y j ∧ y j ≤ 1) := by
    intro y
    constructor
    · intro hy j
      have := hy (a j)
      rwa [hZa] at this
    · intro hy i
      simp only [Z]
      rcases e i with j | x
      · exact hy j
      · simp only [Sum.elim_inr, q]
        split_ifs <;> norm_num
  have hAcc : ∀ y, GoodZ 2 y ↔ GoodZ k (Z y) := by
    intro y
    rw [goodZ_iff, goodZ_iff, htern, hsum, hpos]
    push_cast
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by linarith⟩
  have key := encM_pin a (fun i => Sum.elim (fun _ => 0) q (e i)) Z hZa hZp hAcc h
  rw [hma] at key
  exact key

theorem singles_le3_of_noT4 (hT : ¬ EncM 2 (fun _ => 1) (GoodZ 2)) (k : ℕ) (hk : 2 ≤ k)
    (m : Fin (2*k) → ℕ) (h : EncM k m (GoodZ k)) :
    (Finset.univ.filter (fun i => m i = 1)).card ≤ 3 := by
  by_contra hc
  exact hT (four_singles k hk m h (by omega))

def Fe {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (H : Fin N → ℤ) : Prop :=
  ∀ u v c, bound u v = some c → H v - H u ≤ c

def ind (b : Bool) : ℤ := if b then 1 else 0

def thrB {N : ℕ} (O H : Fin N → ℤ) (t : ℤ) (x : Fin N) : Bool := decide (t < H x - O x)

def ev (a b : Fin (2*2)) (i : Fin (2*2)) : ℤ := if i = a then 1 else if i = b then -1 else 0

def t4b (s0 d0 s1 d1 s2 d2 s3 d3 : Bool) : Bool :=
  decide (ind d0 - ind s0 + (ind d1 - ind s1) + (ind d2 - ind s2) + (ind d3 - ind s3) = 0 ∧
    ind d0 - ind s0 + (ind d1 - ind s1) ≤ 1 ∧ ind d0 - ind s0 + (ind d2 - ind s2) ≤ 1 ∧
    ind d0 - ind s0 + (ind d3 - ind s3) ≤ 1 ∧ ind d1 - ind s1 + (ind d2 - ind s2) ≤ 1 ∧
    ind d1 - ind s1 + (ind d3 - ind s3) ≤ 1 ∧ ind d2 - ind s2 + (ind d3 - ind s3) ≤ 1)

lemma sum4 (y : Fin (2*2) → ℤ) : ∑ i, y i = y 0 + y 1 + y 2 + y 3 := Fin.sum_univ_four y

lemma t4b_of_good (y : Fin (2*2) → ℤ) (S D : Fin (2*2) → Bool)
    (hy : ∀ i, y i = ind (D i) - ind (S i)) (h : GoodZ 2 y) :
    t4b (S 0) (D 0) (S 1) (D 1) (S 2) (D 2) (S 3) (D 3) = true := by
  have hs := h.2.1
  rw [sum4] at hs
  have hp : ∀ i j : Fin (2*2), i ≠ j → y i + y j ≤ 1 := by
    intro i j hij
    have := h.2.2 {i, j}
    rw [Finset.sum_pair hij] at this
    push_cast at this
    linarith
  have p01 := hp 0 1 (by decide)
  have p02 := hp 0 2 (by decide)
  have p03 := hp 0 3 (by decide)
  have p12 := hp 1 2 (by decide)
  have p13 := hp 1 3 (by decide)
  have p23 := hp 2 3 (by decide)
  simp only [hy] at hs p01 p02 p03 p12 p13 p23
  simp only [t4b, decide_eq_true_eq]
  exact ⟨hs, p01, p02, p03, p12, p13, p23⟩

lemma good_zero : GoodZ 2 (fun _ => 0) := by
  rw [goodZ_iff]
  refine ⟨fun i => by norm_num, by norm_num, by norm_num⟩

lemma good01 : GoodZ 2 (ev 0 1) := by
  rw [goodZ_iff]
  refine ⟨by decide, by rw [sum4]; decide, by rw [sum4]; decide⟩

lemma good12 : GoodZ 2 (ev 1 2) := by
  rw [goodZ_iff]
  refine ⟨by decide, by rw [sum4]; decide, by rw [sum4]; decide⟩

lemma good23 : GoodZ 2 (ev 2 3) := by
  rw [goodZ_iff]
  refine ⟨by decide, by rw [sum4]; decide, by rw [sum4]; decide⟩

lemma good30 : GoodZ 2 (ev 3 0) := by
  rw [goodZ_iff]
  refine ⟨by decide, by rw [sum4]; decide, by rw [sum4]; decide⟩

lemma fe_thr {N : ℕ} {bound : Fin N → Fin N → Option ℤ} {O H : Fin N → ℤ} (t : ℤ)
    (hO : Fe bound O) (hH : Fe bound H) : Fe bound (fun x => O x + ind (thrB O H t x)) := by
  unfold Fe at *
  intro u v c huv
  have h1 := hO u v c huv
  have h2 := hH u v c huv
  simp only [thrB, ind]
  by_cases hu : t < H u - O u <;> by_cases hv : t < H v - O v <;> simp [hu, hv] <;> linarith

lemma fe_bor {N : ℕ} {bound : Fin N → Fin N → Option ℤ} {O : Fin N → ℤ} {B B' : Fin N → Bool}
    (h : Fe bound (fun x => O x + ind (B x))) (h' : Fe bound (fun x => O x + ind (B' x))) :
    Fe bound (fun x => O x + ind (B x || B' x)) := by
  unfold Fe at *
  intro u v c huv
  have h1 : O v + ind (B v) - (O u + ind (B u)) ≤ c := h u v c huv
  have h2 : O v + ind (B' v) - (O u + ind (B' u)) ≤ c := h' u v c huv
  show O v + ind (B v || B' v) - (O u + ind (B u || B' u)) ≤ c
  revert h1 h2
  cases B u <;> cases B v <;> cases B' u <;> cases B' v <;> simp [ind] <;> intros <;> linarith

lemma fe_band {N : ℕ} {bound : Fin N → Fin N → Option ℤ} {O : Fin N → ℤ} {B B' : Fin N → Bool}
    (h : Fe bound (fun x => O x + ind (B x))) (h' : Fe bound (fun x => O x + ind (B' x))) :
    Fe bound (fun x => O x + ind (B x && B' x)) := by
  unfold Fe at *
  intro u v c huv
  have h1 : O v + ind (B v) - (O u + ind (B u)) ≤ c := h u v c huv
  have h2 : O v + ind (B' v) - (O u + ind (B' u)) ≤ c := h' u v c huv
  show O v + ind (B v && B' v) - (O u + ind (B u && B' u)) ≤ c
  revert h1 h2
  cases B u <;> cases B v <;> cases B' u <;> cases B' v <;> simp [ind] <;> intros <;> linarith

lemma thrB_self {N : ℕ} (O H : Fin N → ℤ) (u : Fin N) : thrB O H (H u - O u) u = false := by
  simp [thrB]

lemma thrB_up {N : ℕ} (O H : Fin N → ℤ) (u v : Fin N) (h : H v - O v = H u - O u + 1) :
    thrB O H (H u - O u) v = true := by
  simp only [thrB, decide_eq_true_eq]
  omega

lemma thrB_eq {N : ℕ} (O H : Fin N → ℤ) (t : ℤ) (u v : Fin N) (h : H v - O v = H u - O u) :
    thrB O H t v = thrB O H t u := by
  simp only [thrB, h]

lemma k2core : ∀ p q u r v w x y : Bool,
    t4b ((false || v) && (u || true)) ((true || v) && (u || false)) ((true || w) && (false || x)) ((false || w) && (true || x)) ((p || false) && (true || y)) ((p || true) && (false || y)) ((q || true) && (r || false)) ((q || false) && (r || true)) = true →
    t4b (false || v) (true || v) (true || w) (false || w) (p || false) (p || true) (q || true) (q || false) = true →
    t4b ((false || u) && (v && true)) ((true || u) && (v && false)) ((true || false) && (w && x)) ((false || true) && (w && x)) ((p || true) && (false && y)) ((p || false) && (true && y)) ((q || r) && (true && false)) ((q || r) && (false && true)) = true →
    t4b ((false || true) || (u && v)) ((true || false) || (u && v)) ((true || x) || (false && w)) ((false || x) || (true && w)) ((p || y) || (true && false)) ((p || y) || (false && true)) ((q || false) || (r && true)) ((q || true) || (r && false)) = true →
    t4b (false && v) (true && v) (true && w) (false && w) (p && false) (p && true) (q && true) (q && false) = true →
    False := by
  decide

lemma k2arm0 : ∀ e f p q : Bool, t4b false true e f p p q q = true → e = true ∧ f = false := by
  decide

lemma k2arm1 : ∀ e f p q : Bool, t4b p p false true e f q q = true → e = true ∧ f = false := by
  decide

lemma k2arm2 : ∀ e f p q : Bool, t4b p p q q false true e f = true → e = true ∧ f = false := by
  decide

lemma k2arm3 : ∀ e f p q : Bool, t4b e f p p q q false true = true → e = true ∧ f = false := by
  decide

lemma k2core32 (g0s0 g0d0 g0s1 g0d1 g0s2 g0d2 g0s3 g0d3 g1s0 g1d0 g1s1 g1d1 g1s2 g1d2 g1s3 g1d3 g2s0 g2d0 g2s1 g2d1 g2s2 g2d2 g2s3 g2d3 g3s0 g3d0 g3s1 g3d1 g3s2 g3d2 g3s3 g3d3 : Bool)
    (h0_0 : g0s0 = false) (h0_1 : g0d0 = true) (h0_2 : g0d2 = g0s2) (h0_3 : g0d3 = g0s3)
    (hg0 : t4b g0s0 g0d0 g0s1 g0d1 g0s2 g0d2 g0s3 g0d3 = true)
    (h1_0 : g1s1 = false) (h1_1 : g1d1 = true) (h1_2 : g1d0 = g1s0) (h1_3 : g1d3 = g1s3)
    (hg1 : t4b g1s0 g1d0 g1s1 g1d1 g1s2 g1d2 g1s3 g1d3 = true)
    (h2_0 : g2s2 = false) (h2_1 : g2d2 = true) (h2_2 : g2d0 = g2s0) (h2_3 : g2d1 = g2s1)
    (hg2 : t4b g2s0 g2d0 g2s1 g2d1 g2s2 g2d2 g2s3 g2d3 = true)
    (h3_0 : g3s3 = false) (h3_1 : g3d3 = true) (h3_2 : g3d1 = g3s1) (h3_3 : g3d2 = g3s2)
    (hg3 : t4b g3s0 g3d0 g3s1 g3d1 g3s2 g3d2 g3s3 g3d3 = true)
    (ht0 : t4b ((g0s0 || g2s0) && (g1s0 || g3s0)) ((g0d0 || g2d0) && (g1d0 || g3d0)) ((g0s1 || g2s1) && (g1s1 || g3s1)) ((g0d1 || g2d1) && (g1d1 || g3d1)) ((g0s2 || g2s2) && (g1s2 || g3s2)) ((g0d2 || g2d2) && (g1d2 || g3d2)) ((g0s3 || g2s3) && (g1s3 || g3s3)) ((g0d3 || g2d3) && (g1d3 || g3d3)) = true)
    (ht1 : t4b (g0s0 || g2s0) (g0d0 || g2d0) (g0s1 || g2s1) (g0d1 || g2d1) (g0s2 || g2s2) (g0d2 || g2d2) (g0s3 || g2s3) (g0d3 || g2d3) = true)
    (ht2 : t4b ((g0s0 || g1s0) && (g2s0 && g3s0)) ((g0d0 || g1d0) && (g2d0 && g3d0)) ((g0s1 || g1s1) && (g2s1 && g3s1)) ((g0d1 || g1d1) && (g2d1 && g3d1)) ((g0s2 || g1s2) && (g2s2 && g3s2)) ((g0d2 || g1d2) && (g2d2 && g3d2)) ((g0s3 || g1s3) && (g2s3 && g3s3)) ((g0d3 || g1d3) && (g2d3 && g3d3)) = true)
    (ht3 : t4b ((g0s0 || g3s0) || (g1s0 && g2s0)) ((g0d0 || g3d0) || (g1d0 && g2d0)) ((g0s1 || g3s1) || (g1s1 && g2s1)) ((g0d1 || g3d1) || (g1d1 && g2d1)) ((g0s2 || g3s2) || (g1s2 && g2s2)) ((g0d2 || g3d2) || (g1d2 && g2d2)) ((g0s3 || g3s3) || (g1s3 && g2s3)) ((g0d3 || g3d3) || (g1d3 && g2d3)) = true)
    (ht4 : t4b (g0s0 && g2s0) (g0d0 && g2d0) (g0s1 && g2s1) (g0d1 && g2d1) (g0s2 && g2s2) (g0d2 && g2d2) (g0s3 && g2s3) (g0d3 && g2d3) = true)
    : False := by
  subst h0_0 h0_1 h0_2 h0_3
  subst h1_0 h1_1 h1_2 h1_3
  subst h2_0 h2_1 h2_2 h2_3
  subst h3_0 h3_1 h3_2 h3_3
  obtain ⟨rfl, rfl⟩ := k2arm0 _ _ _ _ hg0
  obtain ⟨rfl, rfl⟩ := k2arm1 _ _ _ _ hg1
  obtain ⟨rfl, rfl⟩ := k2arm2 _ _ _ _ hg2
  obtain ⟨rfl, rfl⟩ := k2arm3 _ _ _ _ hg3
  exact k2core _ _ _ _ _ _ _ _ ht0 ht1 ht2 ht3 ht4

lemma k2_main {N : ℕ} (bound : Fin N → Fin N → Option ℤ) (s d : Fin (2*2) → Fin N)
    (sh : Fin (2*2) → ℤ)
    (hsound : ∀ G : Fin N → ℤ, Fe bound G → GoodZ 2 (fun i => sh i + G (d i) - G (s i)))
    (hcomp : ∀ y, GoodZ 2 y → ∃ H : Fin N → ℤ, Fe bound H ∧ ∀ i, y i = sh i + H (d i) - H (s i)) :
    False := by
  obtain ⟨O, hO, hO0⟩ := hcomp (fun _ => 0) good_zero
  have hbr : ∀ B : Fin N → Bool, Fe bound (fun x => O x + ind (B x)) →
      t4b (B (s 0)) (B (d 0)) (B (s 1)) (B (d 1)) (B (s 2)) (B (d 2)) (B (s 3)) (B (d 3)) = true := by
    intro B hB
    refine t4b_of_good _ (fun i => B (s i)) (fun i => B (d i)) (fun i => ?_) (hsound _ hB)
    have h2 : (0:ℤ) = sh i + O (d i) - O (s i) := hO0 i
    show sh i + (O (d i) + ind (B (d i))) - (O (s i) + ind (B (s i))) = ind (B (d i)) - ind (B (s i))
    linarith
  have hdiff : ∀ (H : Fin N → ℤ) (y : Fin (2*2) → ℤ), (∀ i, y i = sh i + H (d i) - H (s i)) →
      ∀ i, H (d i) - O (d i) = H (s i) - O (s i) + y i := by
    intro H y hr i
    have h1 := hr i
    have h2 : (0:ℤ) = sh i + O (d i) - O (s i) := hO0 i
    linarith
  obtain ⟨H0, hH0, hr0⟩ := hcomp (ev 0 1) good01
  obtain ⟨H1, hH1, hr1⟩ := hcomp (ev 1 2) good12
  obtain ⟨H2, hH2, hr2⟩ := hcomp (ev 2 3) good23
  obtain ⟨H3, hH3, hr3⟩ := hcomp (ev 3 0) good30
  have q0 := fe_thr (H0 (s 0) - O (s 0)) hO hH0
  have q1 := fe_thr (H1 (s 1) - O (s 1)) hO hH1
  have q2 := fe_thr (H2 (s 2) - O (s 2)) hO hH2
  have q3 := fe_thr (H3 (s 3) - O (s 3)) hO hH3
  have f00 := thrB_self O H0 (s 0)
  have f01 := thrB_up O H0 (s 0) (d 0) (by rw [hdiff H0 _ hr0 0, show ev 0 1 0 = 1 by decide])
  have f02 := thrB_eq O H0 (H0 (s 0) - O (s 0)) (s 2) (d 2) (by rw [hdiff H0 _ hr0 2, show ev 0 1 2 = 0 by decide, add_zero])
  have f03 := thrB_eq O H0 (H0 (s 0) - O (s 0)) (s 3) (d 3) (by rw [hdiff H0 _ hr0 3, show ev 0 1 3 = 0 by decide, add_zero])
  have f10 := thrB_self O H1 (s 1)
  have f11 := thrB_up O H1 (s 1) (d 1) (by rw [hdiff H1 _ hr1 1, show ev 1 2 1 = 1 by decide])
  have f12 := thrB_eq O H1 (H1 (s 1) - O (s 1)) (s 0) (d 0) (by rw [hdiff H1 _ hr1 0, show ev 1 2 0 = 0 by decide, add_zero])
  have f13 := thrB_eq O H1 (H1 (s 1) - O (s 1)) (s 3) (d 3) (by rw [hdiff H1 _ hr1 3, show ev 1 2 3 = 0 by decide, add_zero])
  have f20 := thrB_self O H2 (s 2)
  have f21 := thrB_up O H2 (s 2) (d 2) (by rw [hdiff H2 _ hr2 2, show ev 2 3 2 = 1 by decide])
  have f22 := thrB_eq O H2 (H2 (s 2) - O (s 2)) (s 0) (d 0) (by rw [hdiff H2 _ hr2 0, show ev 2 3 0 = 0 by decide, add_zero])
  have f23 := thrB_eq O H2 (H2 (s 2) - O (s 2)) (s 1) (d 1) (by rw [hdiff H2 _ hr2 1, show ev 2 3 1 = 0 by decide, add_zero])
  have f30 := thrB_self O H3 (s 3)
  have f31 := thrB_up O H3 (s 3) (d 3) (by rw [hdiff H3 _ hr3 3, show ev 3 0 3 = 1 by decide])
  have f32 := thrB_eq O H3 (H3 (s 3) - O (s 3)) (s 1) (d 1) (by rw [hdiff H3 _ hr3 1, show ev 3 0 1 = 0 by decide, add_zero])
  have f33 := thrB_eq O H3 (H3 (s 3) - O (s 3)) (s 2) (d 2) (by rw [hdiff H3 _ hr3 2, show ev 3 0 2 = 0 by decide, add_zero])
  have r0 := hbr _ q0
  have r1 := hbr _ q1
  have r2 := hbr _ q2
  have r3 := hbr _ q3
  have qa := fe_band (fe_bor q0 q2) (fe_bor q1 q3)
  have qb := fe_bor q0 q2
  have qc := fe_band (fe_bor q0 q1) (fe_band q2 q3)
  have qd := fe_bor (fe_bor q0 q3) (fe_band q1 q2)
  have qe := fe_band q0 q2
  have ra := hbr _ qa
  have rb := hbr _ qb
  have rc := hbr _ qc
  have rd := hbr _ qd
  have re := hbr _ qe
  exact k2core32
    (thrB O H0 (H0 (s 0) - O (s 0)) (s 0)) (thrB O H0 (H0 (s 0) - O (s 0)) (d 0)) (thrB O H0 (H0 (s 0) - O (s 0)) (s 1)) (thrB O H0 (H0 (s 0) - O (s 0)) (d 1)) (thrB O H0 (H0 (s 0) - O (s 0)) (s 2)) (thrB O H0 (H0 (s 0) - O (s 0)) (d 2)) (thrB O H0 (H0 (s 0) - O (s 0)) (s 3)) (thrB O H0 (H0 (s 0) - O (s 0)) (d 3))
    (thrB O H1 (H1 (s 1) - O (s 1)) (s 0)) (thrB O H1 (H1 (s 1) - O (s 1)) (d 0)) (thrB O H1 (H1 (s 1) - O (s 1)) (s 1)) (thrB O H1 (H1 (s 1) - O (s 1)) (d 1)) (thrB O H1 (H1 (s 1) - O (s 1)) (s 2)) (thrB O H1 (H1 (s 1) - O (s 1)) (d 2)) (thrB O H1 (H1 (s 1) - O (s 1)) (s 3)) (thrB O H1 (H1 (s 1) - O (s 1)) (d 3))
    (thrB O H2 (H2 (s 2) - O (s 2)) (s 0)) (thrB O H2 (H2 (s 2) - O (s 2)) (d 0)) (thrB O H2 (H2 (s 2) - O (s 2)) (s 1)) (thrB O H2 (H2 (s 2) - O (s 2)) (d 1)) (thrB O H2 (H2 (s 2) - O (s 2)) (s 2)) (thrB O H2 (H2 (s 2) - O (s 2)) (d 2)) (thrB O H2 (H2 (s 2) - O (s 2)) (s 3)) (thrB O H2 (H2 (s 2) - O (s 2)) (d 3))
    (thrB O H3 (H3 (s 3) - O (s 3)) (s 0)) (thrB O H3 (H3 (s 3) - O (s 3)) (d 0)) (thrB O H3 (H3 (s 3) - O (s 3)) (s 1)) (thrB O H3 (H3 (s 3) - O (s 3)) (d 1)) (thrB O H3 (H3 (s 3) - O (s 3)) (s 2)) (thrB O H3 (H3 (s 3) - O (s 3)) (d 2)) (thrB O H3 (H3 (s 3) - O (s 3)) (s 3)) (thrB O H3 (H3 (s 3) - O (s 3)) (d 3))
    f00 f01 f02 f03 r0
    f10 f11 f12 f13 r1
    f20 f21 f22 f23 r2
    f30 f31 f32 f33 r3
    ra rb rc rd re

theorem no_T4 : ¬ EncM 2 (fun _ => 1) (GoodZ 2) := by
  rintro ⟨-, N, bound, src, dst, shift, hE⟩
  let j0 : (i : Fin (2*2)) → Fin ((fun _ => 1) i) := fun i => ⟨0, Nat.one_pos⟩
  have hj : ∀ i (j : Fin ((fun _ => 1) i)), j = j0 i := by
    intro i j
    obtain ⟨jv, hjv⟩ := j
    change jv < 1 at hjv
    apply Fin.ext
    show jv = 0
    omega
  refine k2_main bound (fun i => src i (j0 i)) (fun i => dst i (j0 i)) (fun i => shift i (j0 i))
    (fun G hG => ?_) (fun y hy => ?_)
  · refine (hE _).mpr ⟨G, hG, fun i j => ?_⟩
    rw [hj i j]
  · obtain ⟨H, hH, hr⟩ := (hE y).mp hy
    exact ⟨H, hH, fun i => hr i (j0 i)⟩

theorem singles_le3 (k : ℕ) (hk : 2 ≤ k) (m : Fin (2*k) → ℕ) (h : EncM k m (GoodZ k)) :
    (Finset.univ.filter (fun i => m i = 1)).card ≤ 3 :=
  singles_le3_of_noT4 no_T4 k hk m h

theorem lower_test (k : ℕ) (hk : 2 ≤ k) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let test := fun t : ℕ =>
  let I := Fin (2*t)
  let mult := fun i : I => if i.val < 3 then 1 else 2
  let O := (i : I) × Fin (mult i)
  let E := O × Bool
  ∃ table : E → E → Fin (4*t-4),
    (∀ u, (table u u).val = 0) ∧ ∀ digits : I → Fin 3,
      let z := fun i : I => ((digits i).val : ℤ) - 1
      let off := fun (o : O) (bit : Bool) => if bit then z o.1 else 0
      let w := fun (o next : O) (bit side : Bool) =>
        ((table (o,bit) (next,side)).val : ℤ) + off o bit - off next side
      let cost := fun o next => min (min (w o next false false) (w o next false true))
                                  (min (w o next true false) (w o next true true))
      ((∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (t : ℤ)-1) ↔
        ∀ perm : O ≃ O, 0 ≤ ∑ o, cost o (perm o)
∀ m : Fin (2*k) → ℕ, EncM k m (GoodZ k) → ∑ i, m i ≤ 4*k-3 → test k) := by
  intro test m hm hs
  exact rc_lower k hk m hm (singles_le3 k hk m hm) hs

theorem lower_stub (k : ℕ) (hk : 2 ≤ k) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let test := fun t : ℕ =>
  let I := Fin (2*t)
  let mult := fun i : I => if i.val < 3 then 1 else 2
  let O := (i : I) × Fin (mult i)
  let E := O × Bool
  ∃ table : E → E → Fin (4*t-4),
    (∀ u, (table u u).val = 0) ∧ ∀ digits : I → Fin 3,
      let z := fun i : I => ((digits i).val : ℤ) - 1
      let off := fun (o : O) (bit : Bool) => if bit then z o.1 else 0
      let w := fun (o next : O) (bit side : Bool) =>
        ((table (o,bit) (next,side)).val : ℤ) + off o bit - off next side
      let cost := fun o next => min (min (w o next false false) (w o next false true))
                                  (min (w o next true false) (w o next true true))
      ((∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (t : ℤ)-1) ↔
        ∀ perm : O ≃ O, 0 ≤ ∑ o, cost o (perm o)
∀ m : Fin (2*k) → ℕ, EncM k m (GoodZ k) → (if test k then 4*k-3 else 4*k-2) ≤ ∑ i, m i) := by
  intro test m hm
  have h1 := count_lb m hm.1 (singles_le3 k hk m hm)
  by_cases ht : test k
  · rw [if_pos ht]
    exact h1
  · rw [if_neg ht]
    by_contra hlt
    exact ht (lower_test k hk m hm (by omega))

end PEqualNP.Outside.L_lib_2359

theorem PEqualNP.Outside.L_lib_2359 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let test := fun t : ℕ =>
  let I := Fin (2*t)
  let mult := fun i : I => if i.val < 3 then 1 else 2
  let O := (i : I) × Fin (mult i)
  let E := O × Bool
  ∃ table : E → E → Fin (4*t-4),
    (∀ u, (table u u).val = 0) ∧ ∀ digits : I → Fin 3,
      let z := fun i : I => ((digits i).val : ℤ) - 1
      let off := fun (o : O) (bit : Bool) => if bit then z o.1 else 0
      let w := fun (o next : O) (bit side : Bool) =>
        ((table (o,bit) (next,side)).val : ℤ) + off o bit - off next side
      let cost := fun o next => min (min (w o next false false) (w o next false true))
                                  (min (w o next true false) (w o next true true))
      ((∑ i, z i) = 0 ∧ (∑ i, max 0 (z i)) ≤ (t : ℤ)-1) ↔
        ∀ perm : O ≃ O, 0 ≤ ∑ o, cost o (perm o)
test 2 ∧ (∀ t : ℕ, 2 ≤ t → test (t+1) → test t) ∧
∀ k b : ℕ, 2 ≤ k → 0 < b →
  let s := 4*k
  let l := 2
  let p := b+l
  let D := s*p+b
  let mesh := fun (x y : ℕ) => x % p ≤ b ∨ y % p ≤ b
  let C := ℕ → ℕ → Fin 3
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let rim := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, x=0 ∨ x=D ∨ y=0 ∨ y=D →
    (f x y).val = (x+y) % 3
  let step := fun (a c : Fin 3) => if (a.val+1) % 3 = c.val then (1 : ℤ) else -1
  let hx := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f (x+i) y) (f (x+i+1) y)
  let vy := fun (f : C) (x y : ℕ) => ∑ i ∈ Finset.range l, step (f x (y+i)) (f x (y+i+1))
  let around := fun (f : C) (x y : ℕ) =>
    hx f x y + vy f (x+l) y - hx f x (y+l) - vy f x y
  let F := Fin s × Fin s
  let V := F → ℤ
  let fits := fun (w : V) => ∃ f : C, legal f ∧ rim f ∧
    ∀ i : F, around f (i.1.val*p+b) (i.2.val*p+b) = 6*w i
  let profile := fun (z : Fin (2*k) → ℤ) (h : F) =>
    if h.1.val < k-1 ∧ h.2.val = 3*k+h.1.val then (-1 : ℤ)
    else if h.2.val < k-1 ∧ h.1.val = 3*k+h.2.val then 1
    else if h.1.val = h.2.val then
      ∑ i : Fin (2*k), if h.1.val = k+i.val then z i else 0
    else 0
  let I := Fin (2*k)
  let enc := fun m : I → Nat => (∀ i, 0 < m i) ∧
    ∃ (N : Nat) (bound : Fin N → Fin N → Option ℤ)
      (src dst : (i : I) → Fin (m i) → Fin N) (shift : (i : I) → Fin (m i) → ℤ),
      ∀ z, fits (profile z) ↔ ∃ H : Fin N → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)
  let opt := if test k then 4*k-3 else 4*k-2
  (∃ m, enc m ∧ (∑ i, m i) = opt) ∧ (∀ m, enc m → opt ≤ ∑ i, m i)) := by

  intro test
  refine ⟨PEqualNP.Outside.L_lib_2359.test2, fun t ht h => PEqualNP.Outside.L_lib_2359.bdesc t ht h, ?_⟩
  intro k b hk hb s l p D mesh C legal rim step hx vy around F V fits profile I enc opt
  have hchar : ∀ z, fits (profile z) ↔ PEqualNP.Outside.L_lib_2359.GoodZ k z :=
    PEqualNP.Outside.L_lib_2359.R.char_fits k b hk hb
  have toE : ∀ m, PEqualNP.Outside.L_lib_2359.EncM k m (PEqualNP.Outside.L_lib_2359.GoodZ k) → enc m :=
    fun m h => PEqualNP.Outside.L_lib_2359.encM_congr (B := fun z => fits (profile z))
      (fun z => (hchar z).symm) h
  have ofE : ∀ m, enc m → PEqualNP.Outside.L_lib_2359.EncM k m (PEqualNP.Outside.L_lib_2359.GoodZ k) :=
    fun m h => PEqualNP.Outside.L_lib_2359.encM_congr (A := fun z => fits (profile z)) hchar h
  refine ⟨?_, fun m hm => PEqualNP.Outside.L_lib_2359.lower_stub k hk m (ofE m hm)⟩
  by_cases ht : test k
  · obtain ⟨m, hm, hs⟩ := PEqualNP.Outside.L_lib_2359.upper_3 k hk ht
    have hopt : opt = 4*k-3 := if_pos ht
    exact ⟨m, toE m hm, hs.trans hopt.symm⟩
  · obtain ⟨m, hm, hs⟩ := PEqualNP.Outside.L_lib_2359.upper_2 k hk
    have hopt : opt = 4*k-2 := if_neg ht
    exact ⟨m, toE m hm, hs.trans hopt.symm⟩
