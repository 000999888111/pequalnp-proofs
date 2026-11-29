import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2508

section

abbrev bot (h i : ℕ) : ℕ := 1 + i * (h+1)

lemma bot_succ (h i : ℕ) : bot h (i+1) = bot h i + h + 1 := by unfold bot; ring

lemma bot_mono {h i j : ℕ} (hij : i < j) : bot h i + h + 1 ≤ bot h j := by
  unfold bot
  have : (i+1) * (h+1) ≤ j * (h+1) := Nat.mul_le_mul_right _ hij
  nlinarith

lemma row_split {h m y : ℕ} (h0 : 0 < y) (hY : y < bot h m) :
    (y-1)/(h+1) < m ∧ (y-1)%(h+1) ≤ h ∧ y = bot h ((y-1)/(h+1)) + (y-1)%(h+1) := by
  have hpos : 0 < h+1 := by omega
  refine ⟨?_, by have := Nat.mod_lt (y-1) hpos; omega, ?_⟩
  · unfold bot at hY
    rw [Nat.div_lt_iff_lt_mul hpos]; omega
  · unfold bot; have := Nat.div_add_mod (y-1) (h+1); rw [mul_comm] at this; omega

lemma row_unique {h i j i' j' : ℕ} (hj : j ≤ h) (hj' : j' ≤ h) (e : bot h i + j = bot h i' + j') :
    i = i' ∧ j = j' := by
  rcases lt_trichotomy i i' with c | c | c
  · have := bot_mono (h := h) c; omega
  · subst c; omega
  · have := bot_mono (h := h) c; omega

lemma row_of_block {h m i j : ℕ} (hi : i < m) (hj : j ≤ h) :
    0 < bot h i + j ∧ bot h i + j < bot h m ∧
    (bot h i + j - 1)/(h+1) = i ∧ (bot h i + j - 1)%(h+1) = j := by
  have hm := bot_mono (h := h) hi
  have hpos : 0 < h+1 := by omega
  have e : bot h i + j - 1 = j + (h+1) * i := by unfold bot; ring_nf; omega
  refine ⟨by unfold bot; omega, by omega, ?_, ?_⟩
  · rw [e, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega)]; simp
  · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma interior_iff {h m y : ℕ} (hy : y ≤ bot h m) :
    (∃ i < m, bot h i < y ∧ y < bot h i + h) ↔
      (0 < y ∧ y < bot h m ∧ 0 < (y-1)%(h+1) ∧ (y-1)%(h+1) < h) := by
  constructor
  · rintro ⟨i, hi, a, b⟩
    obtain ⟨_, _, e1, e2⟩ := row_of_block (h := h) (m := m) (j := y - bot h i) hi (by omega)
    have hy' : bot h i + (y - bot h i) = y := by omega
    rw [hy'] at e1 e2
    have := bot_mono (h := h) hi
    refine ⟨by unfold bot at a; omega, by omega, by omega, by omega⟩
  · rintro ⟨a, b, c, d⟩
    obtain ⟨hi, _, e⟩ := row_split (h := h) a b
    exact ⟨_, hi, by omega, by omega⟩

end

section

def step (a b : Fin 3) : ℤ := if (a.val+1) % 3 = b.val then 1 else -1

def live (h m x y : ℕ) : Prop := ∀ i < m, ¬ (x=2 ∧ bot h i < y ∧ y < bot h i+h)

def OKG (n m : ℕ) (nm : ℕ → ℕ) (t : ℕ) (c : ℕ → ℕ → Fin 3) : Prop :=
  let h := 3*n
  let Y := bot h m
  (∀ x ≤ 4, ∀ y ≤ Y,
      (¬ live h m x y → c x y = 0) ∧
      (live h m x y → (x < 4 → live h m (x+1) y → c x y ≠ c (x+1) y) ∧
        (y < Y → live h m x (y+1) → c x y ≠ c x (y+1)))) ∧
  (∀ x ≤ 4, x ≠ 2 →
      let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bot h i) = b ∧ c x (bot h i+h) = u) ∧
  (∀ i < m,
      let y := bot h i
      let rise :=
        (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
          step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
        (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
          step (c 1 (y+j)) (c 1 (y+j+1))))
      rise % (6*((2*n : ℕ) : Int)) = (6*((n : Int) - (nm i : Int) + (t : Int))) % (6*((2*n : ℕ) : Int)))

def IsLad (h : ℕ) (g : Fin (h+1) → Fin 3 × Fin 3) : Prop :=
  (∀ y, (g y).1 ≠ (g y).2) ∧
  (∀ y : Fin h, (g y.castSucc).1 ≠ (g y.succ).1 ∧ (g y.castSucc).2 ≠ (g y.succ).2) ∧
  g 0 = (0, 1) ∧ g (Fin.last h) = (1, 0)

def hgt (h : ℕ) (g : Fin (h+1) → Fin 3 × Fin 3) : ℤ :=
  ∑ y : Fin h, step (g y.castSucc).1 (g y.succ).1

def pairSet : Finset (Fin 3 × Fin 3) := {(0,1), (0,2), (2,1)}

abbrev Lad (h : ℕ) := Fin (h+1) → Fin 3 × Fin 3

def LadOK (n : ℕ) (r : ℤ) (LR : Lad (3*n) × Lad (3*n)) : Prop :=
  IsLad (3*n) LR.1 ∧ IsLad (3*n) LR.2 ∧
    (hgt (3*n) LR.2 - hgt (3*n) LR.1) % (12*(n : ℤ)) = (6*r) % (12*(n : ℤ))

abbrev Data (n m : ℕ) := (Fin (m+1) → Fin 3 × Fin 3) × (Fin m → Lad (3*n) × Lad (3*n))

def Valid (n m : ℕ) (r : ℕ → ℤ) (D : Data n m) : Prop :=
  (∀ k, D.1 k ∈ pairSet) ∧ ∀ i : Fin m, LadOK n (r i.val) (D.2 i)

def urow (h k : ℕ) : ℕ := if k = 0 then 0 else bot h (k-1) + h

def enc (n m : ℕ) (c : ℕ → ℕ → Fin 3) : Data n m :=
  (fun k => (c 2 (urow (3*n) k.val), c 2 (bot (3*n) k.val)),
   fun i => (fun j => (c 1 (bot (3*n) i.val + j.val), c 0 (bot (3*n) i.val + j.val)),
             fun j => (c 3 (bot (3*n) i.val + j.val), c 4 (bot (3*n) i.val + j.val))))

lemma live_ne2 {h m x y : ℕ} (hx : x ≠ 2) : live h m x y := fun i _ ⟨e, _⟩ => hx e

lemma live_edge {h m i : ℕ} (hi : i ≤ m) : live h m 2 (bot h i) := by
  rintro i' hi' ⟨-, a, b⟩
  rcases lt_trichotomy i' i with c | c | c
  · have := bot_mono (h := h) c; omega
  · subst c; omega
  · have := bot_mono (h := h) c; omega

lemma live_top {h m i : ℕ} : live h m 2 (bot h i + h) := by
  rintro i' hi' ⟨-, a, b⟩
  rcases lt_trichotomy i' i with c | c | c
  · have := bot_mono (h := h) c; omega
  · subst c; omega
  · have := bot_mono (h := h) c; omega

lemma live_zero {h m : ℕ} : live h m 2 0 := by
  rintro i' _ ⟨-, a, -⟩; omega

lemma step_cancel (a : Fin 3) (ha : a ≠ 0) : step 0 a + step a 0 = 0 := by
  revert ha; fin_cases a <;> decide

lemma step_cancel1 (a : Fin 3) (ha : a ≠ 1) : step 1 a + step a 1 = 0 := by
  revert ha; fin_cases a <;> decide

end

section

lemma pair_mem : ∀ a b : Fin 3, a ≠ 1 → b ≠ 0 → a ≠ b → (a, b) ∈ pairSet := by decide

lemma urow_succ (h k : ℕ) : urow h k + 1 = bot h k := by
  unfold urow; split_ifs with hk
  · subst hk; simp [bot]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    simp [bot_succ]

lemma bot_le_Y {h i m : ℕ} (hi : i ≤ m) : bot h i ≤ bot h m := by
  rcases Nat.lt_or_ge i m with c | c
  · have := bot_mono (h := h) c; omega
  · rw [show i = m by omega]

lemma sum_fin_range (h : ℕ) (f : ℕ → ℤ) : ∑ y : Fin h, f y.val = ∑ j ∈ Finset.range h, f j :=
  Fin.sum_univ_eq_sum_range f h

section enc
variable {n m : ℕ} {nm : ℕ → ℕ} {t : ℕ} {c : ℕ → ℕ → Fin 3}

lemma bnd (H : OKG n m nm t c) {x : ℕ} (hx : x ≤ 4) (h2 : x ≠ 2) :
    c x 0 = (if x=0 ∨ x=4 then 0 else 1) ∧ c x (bot (3*n) m) = (if x=0 ∨ x=4 then 1 else 0) ∧
    ∀ i < m, c x (bot (3*n) i) = (if x=0 ∨ x=4 then 1 else 0) ∧
      c x (bot (3*n) i + 3*n) = (if x=0 ∨ x=4 then 0 else 1) := H.2.1 x hx h2

lemma brow (H : OKG n m nm t c) {x i : ℕ} (hx : x ≤ 4) (h2 : x ≠ 2) (hi : i ≤ m) :
    c x (bot (3*n) i) = (if x=0 ∨ x=4 then 1 else 0) := by
  rcases Nat.lt_or_ge i m with c' | c'
  · exact ((bnd H hx h2).2.2 i c').1
  · rw [show i = m by omega]; exact (bnd H hx h2).2.1

lemma urow_val (H : OKG n m nm t c) {x k : ℕ} (hx : x ≤ 4) (h2 : x ≠ 2) (hk : k ≤ m) :
    c x (urow (3*n) k) = (if x=0 ∨ x=4 then 0 else 1) := by
  by_cases h0 : k = 0
  · simp only [urow, h0, if_true]; exact (bnd H hx h2).1
  · simp only [urow, h0, if_false]; exact ((bnd H hx h2).2.2 (k-1) (by omega)).2

lemma hor (H : OKG n m nm t c) {x y : ℕ} (hx : x < 4) (hy : y ≤ bot (3*n) m)
    (l1 : live (3*n) m x y) (l2 : live (3*n) m (x+1) y) : c x y ≠ c (x+1) y :=
  ((H.1 x (by omega) y hy).2 l1).1 hx l2

lemma ver (H : OKG n m nm t c) {x y : ℕ} (hx : x ≤ 4) (hy : y < bot (3*n) m)
    (l1 : live (3*n) m x y) (l2 : live (3*n) m x (y+1)) : c x y ≠ c x (y+1) :=
  ((H.1 x hx y (by omega)).2 l1).2 hy l2

lemma enc_pair (H : OKG n m nm t c) (k : Fin (m+1)) : (enc n m c).1 k ∈ pairSet := by
  have hk := k.isLt
  have hu1 := urow_val H (x := 1) (by omega) (by omega) (k := k.val) (by omega)
  have hu3 := urow_val H (x := 3) (by omega) (by omega) (k := k.val) (by omega)
  have hb1 := brow H (x := 1) (by omega) (by omega) (i := k.val) (by omega)
  have hb3 := brow H (x := 3) (by omega) (by omega) (i := k.val) (by omega)
  simp at hu1 hu3 hb1 hb3
  have es := urow_succ (3*n) k.val
  have hbY := bot_le_Y (h := 3*n) (i := k.val) (m := m) (by omega)
  have lu : live (3*n) m 2 (urow (3*n) k.val) := by
    unfold urow; split_ifs; exacts [live_zero, live_top]
  have lb : live (3*n) m 2 (bot (3*n) k.val) := live_edge (by omega)
  have a1 := hor H (x := 1) (y := urow (3*n) k.val) (by omega) (by omega) (live_ne2 (by omega)) lu
  have b1 := hor H (x := 1) (y := bot (3*n) k.val) (by omega) hbY (live_ne2 (by omega)) lb
  have v := ver H (x := 2) (y := urow (3*n) k.val) (by omega) (by omega) lu (by rw [es]; exact lb)
  rw [es] at v
  simp only [enc]
  apply pair_mem
  · rw [hu1] at a1; exact Ne.symm a1
  · rw [hb1] at b1; exact Ne.symm b1
  · exact v

lemma enc_lad (H : OKG n m nm t c) (i : Fin m) :
    LadOK n ((n : ℤ) - nm i.val + t) ((enc n m c).2 i) := by
  have hi := i.isLt
  have hm := bot_mono (h := 3*n) hi
  set y0 := bot (3*n) i.val with hy0
  have inblk : ∀ j ≤ 3*n, y0 + j ≤ bot (3*n) m := fun j hj => by omega
  have lad : ∀ (a b : ℕ), (a = 1 ∧ b = 0 ∨ a = 3 ∧ b = 4) →
      IsLad (3*n) (fun j : Fin (3*n+1) => (c a (y0 + j.val), c b (y0 + j.val))) := by
    intro a b hab
    have ha : a ≤ 4 ∧ a ≠ 2 := by omega
    have hb : b ≤ 4 ∧ b ≠ 2 := by omega
    refine ⟨fun j => ?_, fun j => ?_, ?_, ?_⟩
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Ne.symm (hor H (x := 0) (by omega) (inblk _ (by omega)) (live_ne2 (by omega)) (live_ne2 (by omega)))
      · exact hor H (x := 3) (by omega) (inblk _ (by omega)) (live_ne2 (by omega)) (live_ne2 (by omega))
    · have hj := j.isLt
      simp only [Fin.coe_castSucc, Fin.val_succ]
      rw [← add_assoc]
      exact ⟨ver H ha.1 (by omega) (live_ne2 ha.2) (live_ne2 ha.2),
             ver H hb.1 (by omega) (live_ne2 hb.2) (live_ne2 hb.2)⟩
    · simp only [Fin.val_zero, add_zero]
      rw [((bnd H ha.1 ha.2).2.2 _ hi).1, ((bnd H hb.1 hb.2).2.2 _ hi).1]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · simp only [Fin.val_last]
      rw [((bnd H ha.1 ha.2).2.2 _ hi).2, ((bnd H hb.1 hb.2).2.2 _ hi).2]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  refine ⟨lad 1 0 (Or.inl ⟨rfl, rfl⟩), lad 3 4 (Or.inr ⟨rfl, rfl⟩), ?_⟩
  have R := H.2.2 i.val hi
  simp only at R

  have b1 := ((bnd H (x := 1) (by omega) (by omega)).2.2 _ hi)
  have b3 := ((bnd H (x := 3) (by omega) (by omega)).2.2 _ hi)
  simp at b1 b3
  have l0 : live (3*n) m 2 y0 := live_edge (by omega)
  have lt : live (3*n) m 2 (y0 + 3*n) := live_top
  have c2b : c 2 y0 ≠ 0 := by
    have := hor H (x := 1) (y := y0) (by omega) (by omega) (live_ne2 (by omega)) l0
    rw [b1.1] at this; exact Ne.symm this
  have c2t : c 2 (y0 + 3*n) ≠ 1 := by
    have := hor H (x := 1) (y := y0 + 3*n) (by omega) (by omega) (live_ne2 (by omega)) lt
    rw [b1.2] at this; exact Ne.symm this
  have hz : (∑ x ∈ Finset.range 2, (step (c (1+x) y0) (c (2+x) y0) -
      step (c (1+x) (y0+3*n)) (c (2+x) (y0+3*n)))) = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
    rw [b1.1, b3.1, b1.2, b3.2]
    have e1 := step_cancel _ c2b
    have e2 := step_cancel1 _ c2t
    linarith
  rw [hz, zero_add] at R
  simp only [enc, hgt, Fin.coe_castSucc, Fin.val_succ]
  rw [sum_fin_range (3*n) (fun j => step (c 3 (y0 + j)) (c 3 (y0 + (j+1)))),
      sum_fin_range (3*n) (fun j => step (c 1 (y0 + j)) (c 1 (y0 + (j+1)))),
      ← Finset.sum_sub_distrib]
  simp only [← add_assoc]
  have e : (6 * ((2*n : ℕ) : ℤ)) = 12 * (n : ℤ) := by push_cast; ring
  rw [e] at R
  rw [R]

end enc
end

section

section dec
variable {n m : ℕ}

def PP (D : Data n m) (k : ℕ) : Fin 3 × Fin 3 := if hk : k < m+1 then D.1 ⟨k, hk⟩ else (0, 0)
def LL (D : Data n m) (i j : ℕ) : Fin 3 × Fin 3 :=
  if hi : i < m then (if hj : j < 3*n+1 then (D.2 ⟨i, hi⟩).1 ⟨j, hj⟩ else (0, 0)) else (0, 0)
def RR (D : Data n m) (i j : ℕ) : Fin 3 × Fin 3 :=
  if hi : i < m then (if hj : j < 3*n+1 then (D.2 ⟨i, hi⟩).2 ⟨j, hj⟩ else (0, 0)) else (0, 0)

def rowU (a : Fin 3) (x : ℕ) : Fin 3 := if x = 0 ∨ x = 4 then 0 else if x = 2 then a else 1
def rowB (b : Fin 3) (x : ℕ) : Fin 3 := if x = 0 ∨ x = 4 then 1 else if x = 2 then b else 0

def cellB (D : Data n m) (i j x : ℕ) : Fin 3 :=
  if x = 0 then (LL D i j).2 else if x = 1 then (LL D i j).1 else
  if x = 2 then (if j = 0 then (PP D i).2 else if j = 3*n then (PP D (i+1)).1 else 0) else
  if x = 3 then (RR D i j).1 else (RR D i j).2

def dec (D : Data n m) (x y : ℕ) : Fin 3 :=
  if y = 0 then rowU (PP D 0).1 x else if y = bot (3*n) m then rowB (PP D m).2 x else
  cellB D ((y-1)/(3*n+1)) ((y-1)%(3*n+1)) x

lemma dec_zero (D : Data n m) (x : ℕ) : dec D x 0 = rowU (PP D 0).1 x := by simp [dec]

lemma dec_Y (D : Data n m) (x : ℕ) : dec D x (bot (3*n) m) = rowB (PP D m).2 x := by
  simp [dec, bot]

lemma dec_blk (D : Data n m) {i j : ℕ} (hi : i < m) (hj : j ≤ 3*n) (x : ℕ) :
    dec D x (bot (3*n) i + j) = cellB D i j x := by
  obtain ⟨a, b, e1, e2⟩ := row_of_block (h := 3*n) hi hj
  simp only [dec, show bot (3*n) i + j ≠ 0 by omega, show bot (3*n) i + j ≠ bot (3*n) m by omega,
    if_false, e1, e2]

lemma LL_eq (D : Data n m) (i : Fin m) (j : Fin (3*n+1)) : LL D i.val j.val = (D.2 i).1 j := by
  simp [LL, i.isLt, j.isLt]
lemma RR_eq (D : Data n m) (i : Fin m) (j : Fin (3*n+1)) : RR D i.val j.val = (D.2 i).2 j := by
  simp [RR, i.isLt, j.isLt]
lemma PP_eq (D : Data n m) (k : Fin (m+1)) : PP D k.val = D.1 k := by simp [PP, k.isLt]

lemma enc_dec (hn : 1 ≤ n) (D : Data n m) : enc n m (dec D) = D := by
  obtain ⟨P, L⟩ := D
  ext k
  ·
    simp only [enc]
    by_cases h0 : k.val = 0
    · simp only [urow, h0, if_true, dec_zero, rowU]; simp
      rw [show (0:ℕ) = (k : Fin (m+1)).val from h0.symm, PP_eq]
    · have hk := k.isLt
      simp only [urow, h0, if_false]
      rw [dec_blk _ (by omega) le_rfl]
      simp only [cellB]; simp [show 3*n ≠ 0 by omega]
      rw [show k.val - 1 + 1 = k.val by omega, PP_eq]
  · simp only [enc]
    have hk := k.isLt
    rcases Nat.lt_or_ge k.val m with c | c
    · have := dec_blk (P, L) c (j := 0) (by omega) 2
      rw [add_zero] at this; rw [this]; simp [cellB, PP_eq]
    · have e := PP_eq (P, L) k
      simp only [show (k : ℕ) = m by omega] at e
      rw [show k.val = m by omega, dec_Y]; simp [rowB, e]
  · rename_i j; simp only [enc]; rw [dec_blk _ k.isLt (by have := j.isLt; omega)]
    simp [cellB, LL_eq]
  · rename_i j; simp only [enc]; rw [dec_blk _ k.isLt (by have := j.isLt; omega)]
    simp [cellB, LL_eq]
  · rename_i j; simp only [enc]; rw [dec_blk _ k.isLt (by have := j.isLt; omega)]
    simp [cellB, RR_eq]
  · rename_i j; simp only [enc]; rw [dec_blk _ k.isLt (by have := j.isLt; omega)]
    simp [cellB, RR_eq]

end dec
end

section

lemma PP_enc {n m : ℕ} (c : ℕ → ℕ → Fin 3) {k : ℕ} (hk : k ≤ m) :
    PP (enc n m c) k = (c 2 (urow (3*n) k), c 2 (bot (3*n) k)) := by
  simp [PP, show k < m+1 by omega, enc]

lemma LL_enc {n m : ℕ} (c : ℕ → ℕ → Fin 3) {i j : ℕ} (hi : i < m) (hj : j ≤ 3*n) :
    LL (enc n m c) i j = (c 1 (bot (3*n) i + j), c 0 (bot (3*n) i + j)) := by
  simp [LL, hi, show j < 3*n+1 by omega, enc]

lemma RR_enc {n m : ℕ} (c : ℕ → ℕ → Fin 3) {i j : ℕ} (hi : i < m) (hj : j ≤ 3*n) :
    RR (enc n m c) i j = (c 3 (bot (3*n) i + j), c 4 (bot (3*n) i + j)) := by
  simp [RR, hi, show j < 3*n+1 by omega, enc]

lemma rowU_ne2 {a : Fin 3} {x : ℕ} (h2 : x ≠ 2) : rowU a x = if x = 0 ∨ x = 4 then 0 else 1 := by
  simp [rowU, h2]
lemma rowB_ne2 {b : Fin 3} {x : ℕ} (h2 : x ≠ 2) : rowB b x = if x = 0 ∨ x = 4 then 1 else 0 := by
  simp [rowB, h2]

lemma dec_enc {n m : ℕ} {nm : ℕ → ℕ} {t : ℕ} {c : ℕ → ℕ → Fin 3} (hn : 1 ≤ n)
    (H : OKG n m nm t c) {x y : ℕ} (hx : x ≤ 4) (hy : y ≤ bot (3*n) m) :
    dec (enc n m c) x y = c x y := by
  by_cases y0 : y = 0
  · subst y0; rw [dec_zero, PP_enc c (Nat.zero_le _)]
    by_cases h2 : x = 2
    · subst h2; simp [rowU, urow]
    · rw [rowU_ne2 h2, (bnd H hx h2).1]
  by_cases yY : y = bot (3*n) m
  · subst yY; rw [dec_Y, PP_enc c le_rfl]
    by_cases h2 : x = 2
    · subst h2; simp [rowB]
    · rw [rowB_ne2 h2, (bnd H hx h2).2.1]
  obtain ⟨hi, hj, e⟩ := row_split (h := 3*n) (m := m) (Nat.pos_of_ne_zero y0) (by omega)
  set i := (y-1)/(3*n+1)
  set j := (y-1)%(3*n+1)
  rw [e, dec_blk _ hi hj]
  interval_cases x
  · simp [cellB, LL_enc c hi hj]
  · simp [cellB, LL_enc c hi hj]
  · simp only [cellB]; simp
    by_cases j0 : j = 0
    · simp [j0, PP_enc c (show i ≤ m by omega)]
    by_cases jh : j = 3*n
    · simp only [j0, jh, show ¬ 3*n = 0 by omega, if_false, if_true]
      rw [PP_enc c (show i+1 ≤ m by omega)]
      simp [urow]
    · simp only [j0, jh, if_false]
      have dead : ¬ live (3*n) m 2 (bot (3*n) i + j) := by
        intro hl; exact hl i hi ⟨rfl, by omega, by omega⟩
      exact ((H.1 2 (by omega) _ (by rw [← e]; exact hy)).1 dead).symm
  · simp [cellB, RR_enc c hi hj]
  · simp [cellB, RR_enc c hi hj]

end

section

def ext0 {h : ℕ} (g : Lad h) (j : ℕ) : Fin 3 × Fin 3 := if hj : j < h+1 then g ⟨j, hj⟩ else (0, 0)

lemma LL_ext {n m : ℕ} (D : Data n m) {i : ℕ} (hi : i < m) : LL D i = ext0 (D.2 ⟨i, hi⟩).1 := by
  funext j; simp [LL, ext0, hi]
lemma RR_ext {n m : ℕ} (D : Data n m) {i : ℕ} (hi : i < m) : RR D i = ext0 (D.2 ⟨i, hi⟩).2 := by
  funext j; simp [RR, ext0, hi]

structure LadF {h : ℕ} (g : Lad h) : Prop where
  bot0 : ext0 g 0 = (0, 1)
  topH : ext0 g h = (1, 0)
  hor : ∀ j ≤ h, (ext0 g j).1 ≠ (ext0 g j).2
  ver1 : ∀ j < h, (ext0 g j).1 ≠ (ext0 g (j+1)).1
  ver2 : ∀ j < h, (ext0 g j).2 ≠ (ext0 g (j+1)).2

lemma ladF {h : ℕ} {g : Lad h} (hg : IsLad h g) : LadF g := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  refine ⟨by simpa [ext0] using h3, by simpa [ext0, Fin.last] using h4, fun j hj => ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · simp only [ext0, show j < h+1 by omega, dif_pos]; exact h1 _
  · simp only [ext0, show j < h+1 by omega, show j+1 < h+1 by omega, dif_pos]
    exact (h2 ⟨j, hj⟩).1
  · simp only [ext0, show j < h+1 by omega, show j+1 < h+1 by omega, dif_pos]
    exact (h2 ⟨j, hj⟩).2

lemma pairSet_facts : ∀ p ∈ pairSet, p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by decide

lemma pp_facts {n m : ℕ} {D : Data n m} (hV : ∀ k, D.1 k ∈ pairSet) {k : ℕ} (hk : k ≤ m) :
    (PP D k).1 ≠ 1 ∧ (PP D k).2 ≠ 0 ∧ (PP D k).1 ≠ (PP D k).2 := by
  have := PP_eq D ⟨k, by omega⟩; simp only at this; rw [this]; exact pairSet_facts _ (hV _)

lemma live2_blk {h m i j : ℕ} (hi : i < m) (hj : j ≤ h) :
    live h m 2 (bot h i + j) ↔ (j = 0 ∨ j = h) := by
  obtain ⟨a, b, _, e2⟩ := row_of_block (h := h) hi hj
  have := interior_iff (h := h) (m := m) (y := bot h i + j) (by omega)
  rw [e2] at this
  constructor
  · intro hl; by_contra hc
    exact hl i hi ⟨rfl, by omega, by omega⟩
  · intro hc i' hi' ⟨_, a', b'⟩
    have : 0 < j ∧ j < h := (this.1 ⟨i', hi', a', b'⟩).2.2
    omega

end

section

lemma ycases {h m y : ℕ} (hy : y ≤ bot h m) :
    y = 0 ∨ y = bot h m ∨ ∃ i < m, ∃ j ≤ h, y = bot h i + j := by
  by_cases y0 : y = 0
  · exact Or.inl y0
  by_cases yY : y = bot h m
  · exact Or.inr (Or.inl yY)
  obtain ⟨hi, hj, e⟩ := row_split (h := h) (m := m) (Nat.pos_of_ne_zero y0) (by omega)
  exact Or.inr (Or.inr ⟨_, hi, _, hj, e⟩)

lemma hgt_ext {h : ℕ} (g : Lad h) :
    hgt h g = ∑ j ∈ Finset.range h, step (ext0 g j).1 (ext0 g (j+1)).1 := by
  unfold hgt
  rw [← sum_fin_range h (fun j => step (ext0 g j).1 (ext0 g (j+1)).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : y.val < h+1 := by omega
  have h2 : y.val + 1 < h+1 := by omega
  simp only [ext0, h1, h2, dif_pos]
  rfl

section valid
variable {n m : ℕ} {nm : ℕ → ℕ} {t : ℕ} {D : Data n m}

lemma cell0 {i j : ℕ} (hi : i < m) : cellB D i j 0 = (ext0 (D.2 ⟨i, hi⟩).1 j).2 := by
  simp [cellB, LL_ext D hi]
lemma cell1 {i j : ℕ} (hi : i < m) : cellB D i j 1 = (ext0 (D.2 ⟨i, hi⟩).1 j).1 := by
  simp [cellB, LL_ext D hi]
lemma cell3 {i j : ℕ} (hi : i < m) : cellB D i j 3 = (ext0 (D.2 ⟨i, hi⟩).2 j).1 := by
  simp [cellB, RR_ext D hi]
lemma cell4 {i j : ℕ} (hi : i < m) : cellB D i j 4 = (ext0 (D.2 ⟨i, hi⟩).2 j).2 := by
  simp [cellB, RR_ext D hi]
lemma cell2 (i j : ℕ) : cellB D i j 2 =
    (if j = 0 then (PP D i).2 else if j = 3*n then (PP D (i+1)).1 else 0) := by
  simp [cellB]

theorem dec_ok (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hV : Valid n m (fun i => (n : ℤ) - nm i + t) D) : OKG n m nm t (dec D) := by
  obtain ⟨hP, hL⟩ := hV
  have LF : ∀ i (hi : i < m), LadF (D.2 ⟨i, hi⟩).1 := fun i hi => ladF (hL ⟨i, hi⟩).1
  have RF : ∀ i (hi : i < m), LadF (D.2 ⟨i, hi⟩).2 := fun i hi => ladF (hL ⟨i, hi⟩).2.1
  have p0 := pp_facts hP (k := 0) (by omega)
  have pm := pp_facts hP (k := m) le_rfl
  refine ⟨fun x hx y hy => ⟨?_, fun hl => ⟨?_, ?_⟩⟩, fun x hx h2 => ?_, fun i hi => ?_⟩
  ·
    intro hnl
    have hx2 : x = 2 := by by_contra c; exact hnl (live_ne2 c)
    subst hx2
    have : ∃ i < m, bot (3*n) i < y ∧ y < bot (3*n) i + 3*n := by
      by_contra c; push_neg at c; exact hnl fun i hi ⟨_, a, b⟩ => absurd b (not_lt.2 (c i hi a))
    obtain ⟨i, hi, a, b⟩ := this
    rw [show y = bot (3*n) i + (y - bot (3*n) i) by omega, dec_blk D hi (by omega), cell2]
    simp [show y - bot (3*n) i ≠ 0 by omega, show y - bot (3*n) i ≠ 3*n by omega]
  ·
    intro hx4 hl'
    rcases ycases hy with rfl | rfl | ⟨i, hi, j, hj, rfl⟩
    · rw [dec_zero, dec_zero]; interval_cases x <;> simp [rowU] <;> first | exact Ne.symm p0.1 | exact p0.1
    · rw [dec_Y, dec_Y]; interval_cases x <;> simp [rowB] <;> first | exact Ne.symm pm.2.1 | exact pm.2.1
    · rw [dec_blk D hi hj, dec_blk D hi hj]
      have F := LF i hi; have G := RF i hi
      interval_cases x
      · rw [cell0 hi, cell1 hi]; exact Ne.symm (F.hor j hj)
      · rw [cell1 hi, cell2]
        rcases (live2_blk hi hj).1 hl' with rfl | rfl
        · simp [F.bot0]; exact Ne.symm (pp_facts hP (k := i) (by omega)).2.1
        · simp [show 3*n ≠ 0 by omega, F.topH]; exact Ne.symm (pp_facts hP (k := i+1) (by omega)).1
      · rw [cell2, cell3 hi]
        rcases (live2_blk hi hj).1 hl with rfl | rfl
        · simp [G.bot0]; exact (pp_facts hP (k := i) (by omega)).2.1
        · simp [show 3*n ≠ 0 by omega, G.topH]; exact (pp_facts hP (k := i+1) (by omega)).1
      · rw [cell3 hi, cell4 hi]; exact G.hor j hj
  ·
    intro hyY hl'
    rcases ycases hy with rfl | rfl | ⟨i, hi, j, hj, rfl⟩
    · rw [dec_zero, show 0 + 1 = bot (3*n) 0 + 0 by simp [bot], dec_blk D (by omega) (by omega)]
      have h0m : 0 < m := by omega
      have F := LF 0 h0m; have G := RF 0 h0m
      interval_cases x <;> simp [rowU, cell0 h0m, cell1 h0m, cell3 h0m, cell4 h0m, cell2, F.bot0, G.bot0]
      exact p0.2.2
    · omega
    · have F := LF i hi; have G := RF i hi
      rcases Nat.lt_or_ge j (3*n) with jh | jh
      · rw [dec_blk D hi hj, show bot (3*n) i + j + 1 = bot (3*n) i + (j+1) by ring,
          dec_blk D hi (by omega)]
        interval_cases x
        · rw [cell0 hi, cell0 hi]; exact F.ver2 j jh
        · rw [cell1 hi, cell1 hi]; exact F.ver1 j jh
        · exfalso
          rw [show bot (3*n) i + j + 1 = bot (3*n) i + (j+1) by ring] at hl'
          rcases (live2_blk hi hj).1 hl with a | a <;>
            rcases (live2_blk hi (by omega)).1 hl' with b | b <;> omega
        · rw [cell3 hi, cell3 hi]; exact G.ver1 j jh
        · rw [cell4 hi, cell4 hi]; exact G.ver2 j jh
      · have jh' : j = 3*n := by omega
        subst jh'
        rw [dec_blk D hi hj, show bot (3*n) i + 3*n + 1 = bot (3*n) (i+1) by rw [bot_succ]]
        have pi1 := pp_facts hP (k := i+1) (by omega)
        rcases Nat.lt_or_ge (i+1) m with c | c
        · have F' := LF (i+1) c; have G' := RF (i+1) c
          rw [show bot (3*n) (i+1) = bot (3*n) (i+1) + 0 by simp, dec_blk D c (by omega)]
          interval_cases x <;>
            simp [cell0 hi, cell1 hi, cell3 hi, cell4 hi, cell0 c, cell1 c, cell3 c, cell4 c, cell2,
              F.topH, G.topH, F'.bot0, G'.bot0, show 3*n ≠ 0 by omega]
          exact pi1.2.2
        · rw [show i+1 = m by omega, dec_Y]
          rw [show i+1 = m by omega] at pi1
          interval_cases x <;>
            simp [rowB, cell0 hi, cell1 hi, cell3 hi, cell4 hi, cell2, F.topH, G.topH,
              show 3*n ≠ 0 by omega, show i+1 = m by omega]
          exact pi1.2.2
  ·
    refine ⟨?_, ?_, fun i hi => ⟨?_, ?_⟩⟩
    · rw [dec_zero, rowU_ne2 h2]
    · rw [dec_Y, rowB_ne2 h2]
    · have F := LF i hi; have G := RF i hi
      rw [show bot (3*n) i = bot (3*n) i + 0 by simp, dec_blk D hi (by omega)]
      interval_cases x <;> simp [cell0 hi, cell1 hi, cell3 hi, cell4 hi, F.bot0, G.bot0] at h2 ⊢
    · have F := LF i hi; have G := RF i hi
      rw [dec_blk D hi le_rfl]
      interval_cases x <;> simp [cell0 hi, cell1 hi, cell3 hi, cell4 hi, F.topH, G.topH] at h2 ⊢
  ·
    have F := LF i hi; have G := RF i hi
    have pi0 := pp_facts hP (k := i) (by omega)
    have pi1 := pp_facts hP (k := i+1) (by omega)
    have R := (hL ⟨i, hi⟩).2.2
    simp only
    have e0 := dec_blk D hi (j := 0) (by omega)
    simp only [add_zero] at e0
    have eh := dec_blk D hi (j := 3*n) le_rfl
    have hz : (∑ x ∈ Finset.range 2, (step (dec D (1+x) (bot (3*n) i)) (dec D (2+x) (bot (3*n) i)) -
        step (dec D (1+x) (bot (3*n) i + 3*n)) (dec D (2+x) (bot (3*n) i + 3*n)))) = 0 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num
      rw [e0, e0, e0, eh, eh, eh, cell1 hi, cell3 hi, cell1 hi, cell3 hi, cell2, cell2]
      simp only [F.bot0, G.bot0, F.topH, G.topH, if_true, show 3*n ≠ 0 by omega, if_false]
      have a := step_cancel _ pi0.2.1
      have b := step_cancel1 _ pi1.1
      linarith
    rw [hz, zero_add]
    have hs : (∑ j ∈ Finset.range (3*n), (step (dec D 3 (bot (3*n) i + j)) (dec D 3 (bot (3*n) i + j + 1)) -
        step (dec D 1 (bot (3*n) i + j)) (dec D 1 (bot (3*n) i + j + 1)))) =
        hgt (3*n) (D.2 ⟨i, hi⟩).2 - hgt (3*n) (D.2 ⟨i, hi⟩).1 := by
      rw [hgt_ext, hgt_ext, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [show bot (3*n) i + j + 1 = bot (3*n) i + (j+1) by ring, dec_blk D hi (by omega),
        dec_blk D hi (by omega), dec_blk D hi (by omega), dec_blk D hi (by omega),
        cell3 hi, cell3 hi, cell1 hi, cell1 hi]
    rw [hs]
    have e : (6 * ((2*n : ℕ) : ℤ)) = 12 * (n : ℤ) := by push_cast; ring
    rw [e]; exact R

end valid
end

section

lemma urow_le {h k m : ℕ} (hk : k ≤ m) : urow h k < bot h m := by
  have := urow_succ h k; have := bot_le_Y (h := h) hk; omega

lemma OKG_congr {n m : ℕ} {nm : ℕ → ℕ} {t : ℕ} {c c' : ℕ → ℕ → Fin 3}
    (hc : ∀ x ≤ 4, ∀ y ≤ bot (3*n) m, c x y = c' x y) (H : OKG n m nm t c) : OKG n m nm t c' := by
  obtain ⟨H1, H2, H3⟩ := H
  refine ⟨fun x hx y hy => ?_, fun x hx h2 => ?_, fun i hi => ?_⟩
  · obtain ⟨d, l⟩ := H1 x hx y hy
    refine ⟨fun hnl => (hc x hx y hy) ▸ d hnl, fun hl => ⟨fun hx4 hl' => ?_, fun hyY hl' => ?_⟩⟩
    · rw [← hc x hx y hy, ← hc (x+1) (by omega) y hy]; exact (l hl).1 hx4 hl'
    · rw [← hc x hx y hy, ← hc x hx (y+1) (by omega)]; exact (l hl).2 hyY hl'
  · obtain ⟨a, b, e⟩ := H2 x hx h2
    refine ⟨by rw [← hc x hx 0 (by omega)]; exact a, by rw [← hc x hx _ le_rfl]; exact b,
      fun i hi => ?_⟩
    have hm' := bot_mono (h := 3*n) hi
    rw [← hc x hx _ (by omega), ← hc x hx _ (by omega)]; exact e i hi
  · have hm := bot_mono (h := 3*n) hi
    have R := H3 i hi
    simp only at R ⊢
    convert R using 3
    · refine Finset.sum_congr rfl fun x hx' => ?_
      have := Finset.mem_range.1 hx'
      rw [hc (1+x) (by omega) _ (by omega), hc (2+x) (by omega) _ (by omega),
        hc (1+x) (by omega) _ (by omega), hc (2+x) (by omega) _ (by omega)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [hc 3 (by omega) _ (by omega), hc 3 (by omega) _ (by omega),
        hc 1 (by omega) _ (by omega), hc 1 (by omega) _ (by omega)]

lemma enc_congr {n m : ℕ} {c c' : ℕ → ℕ → Fin 3}
    (hc : ∀ x ≤ 4, ∀ y ≤ bot (3*n) m, c x y = c' x y) : enc n m c = enc n m c' := by
  simp only [enc]
  congr 1
  · funext k
    have hk := k.isLt
    rw [hc 2 (by omega) _ (urow_le (by omega)).le, hc 2 (by omega) _ (bot_le_Y (by omega))]
  · funext i
    have hm := bot_mono (h := 3*n) i.isLt
    congr 1 <;> funext j <;> (have := j.isLt) <;>
      rw [hc _ (by omega) _ (by omega), hc _ (by omega) _ (by omega)]

end

section

noncomputable def mass (l n : Nat) (word : Fin (l+2) → Fin (2*n)) (t : Fin (2*n)) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let m := l+2
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let Y := bottom (m)
  let live := fun (x y : Nat) => ∀ i < m, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
  let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
  let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
    let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
    (∀ x ≤ 4, ∀ y ≤ Y,
      (¬ live x y → c x y = 0) ∧
      (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
        (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
    (∀ x ≤ 4, x ≠ 2 →
      let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
    (∀ i < m,
      let y := bottom i
      let rise :=
        (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
          step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
        (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
          step (c 1 (y+j)) (c 1 (y+j+1))))
      rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
  (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card

open Classical in
noncomputable def Q (n : Nat) (r : Int) : Nat :=
  ((Finset.univ.filter (IsLad (3*n))) ×ˢ (Finset.univ.filter (IsLad (3*n))) |>.filter
    (fun LR => (hgt (3*n) LR.2 - hgt (3*n) LR.1) % (12*(n : Int)) = (6*r) % (12*(n : Int)))).card

open Classical in
lemma mass_as (l n : ℕ) (word : Fin (l+2) → Fin (2*n)) (t : Fin (2*n)) :
    mass l n word t = (Finset.univ.filter (fun f : Fin 5 → Fin (bot (3*n) (l+2) + 1) → Fin 3 =>
      OKG n (l+2) (fun i => (word (Fin.ofNat (l+2) i)).val) t.val
        (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat _ y)))).card := by
  unfold mass
  dsimp only
  refine Finset.card_nbij' (fun f => f) (fun f => f) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    simp only [OKG, live, step, bot] at hf ⊢
    convert hf
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    simp only [OKG, live, step, bot] at hf ⊢
    convert hf

lemma ofNat_val5 (x : Fin 5) : Fin.ofNat 5 x.val = x := by ext; simp [Nat.mod_eq_of_lt x.isLt]
lemma ofNat_valY {Y : ℕ} (y : Fin (Y+1)) : Fin.ofNat (Y+1) y.val = y := by
  ext; simp [Nat.mod_eq_of_lt y.isLt]

open Classical in
lemma Q_eq (n : ℕ) (r : ℤ) : Q n r = (Finset.univ.filter (LadOK n r)).card := by
  unfold Q
  congr 1
  ext LR
  simp [LadOK, and_assoc]

open Classical in
theorem card_ok {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (nm : ℕ → ℕ) (t : ℕ) :
    (Finset.univ.filter (fun f : Fin 5 → Fin (bot (3*n) m + 1) → Fin 3 =>
      OKG n m nm t (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat _ y)))).card =
      3^(m+1) * ∏ i : Fin m, Q n ((n : ℤ) - nm i.val + t) := by
  set r : ℕ → ℤ := fun i => (n : ℤ) - nm i + t with hr
  set Y := bot (3*n) m
  have step1 : (Finset.univ.filter (fun f : Fin 5 → Fin (Y + 1) → Fin 3 =>
      OKG n m nm t (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat _ y)))).card =
      (Finset.univ.filter (Valid n m r)).card := by
    refine Finset.card_nbij' (fun f => enc n m (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat _ y)))
      (fun D => fun x y => dec D x.val y.val) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      exact ⟨enc_pair hf, fun i => enc_lad hf i⟩
    · intro D hD
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hD ⊢
      refine OKG_congr (c := dec D) (fun x hx y hy => ?_) (dec_ok hn hm hD)
      simp [Nat.mod_eq_of_lt (show x < 5 by omega), Nat.mod_eq_of_lt (show y < Y+1 by omega)]
    · intro f hf
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
      funext x y
      dsimp only
      rw [dec_enc hn hf (by have := x.isLt; omega) (by have := y.isLt; omega), ofNat_val5, ofNat_valY]
    · intro D hD
      simp only
      rw [enc_congr (c' := dec D), enc_dec hn]
      intro x hx y hy
      simp [Nat.mod_eq_of_lt (show x < 5 by omega), Nat.mod_eq_of_lt (show y < Y+1 by omega)]
  rw [step1]
  have hsplit : Finset.univ.filter (Valid n m r) =
      (Fintype.piFinset fun _ : Fin (m+1) => pairSet) ×ˢ
        (Fintype.piFinset fun i : Fin m => Finset.univ.filter (LadOK n (r i.val))) := by
    ext ⟨P, L⟩
    simp [Valid, Fintype.mem_piFinset]
  rw [hsplit, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Q_eq]

theorem mass_eq (l n : ℕ) (hn : 1 ≤ n) (word : Fin (l+2) → Fin (2*n)) (t : Fin (2*n)) :
    mass l n word t = 3^(l+3) * ∏ i : Fin (l+2), Q n ((n : ℤ) - (word i).val + t.val) := by
  rw [mass_as, card_ok hn (by omega)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have : Fin.ofNat (l+2) i.val = i := by ext; simp [Nat.mod_eq_of_lt i.isLt]
  rw [this]

end

section
open Complex

abbrev X3 := Fin 3 × Fin 3

def Walk (k : ℕ) (g : Fin (k+1) → X3) : Prop :=
  (∀ y, (g y).1 ≠ (g y).2) ∧
  (∀ y : Fin k, (g y.castSucc).1 ≠ (g y.succ).1 ∧ (g y.castSucc).2 ≠ (g y.succ).2) ∧
  g 0 = (0, 1)

lemma isLad_iff (h : ℕ) (g : Fin (h+1) → X3) : IsLad h g ↔ Walk h g ∧ g (Fin.last h) = (1, 0) := by
  unfold IsLad Walk; tauto

def Comp (s s' : X3) : Prop := s.1 ≠ s'.1 ∧ s.2 ≠ s'.2 ∧ s'.1 ≠ s'.2

open Classical in

noncomputable def Wsum (φ : ℝ) (k : ℕ) (s : X3) : ℂ :=
  ∑ g : Fin (k+1) → X3, if Walk k g ∧ g (Fin.last k) = s then exp (((φ * hgt k g : ℝ) : ℂ) * I) else 0

lemma hgt_snoc (k : ℕ) (g : Fin (k+1) → X3) (x : X3) :
    hgt (k+1) (Fin.snoc g x) = hgt k g + step (g (Fin.last k)).1 x.1 := by
  unfold hgt
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Fin.snoc_castSucc]
    congr 2
    rw [show (y.castSucc.succ : Fin (k+2)) = (y.succ).castSucc from rfl, Fin.snoc_castSucc]
  · simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

lemma walk_snoc (k : ℕ) (g : Fin (k+1) → X3) (x : X3) :
    Walk (k+1) (Fin.snoc g x) ↔ Walk k g ∧ Comp (g (Fin.last k)) x := by
  unfold Walk Comp
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun y => ?_, fun y => ?_, ?_⟩, ?_, ?_, ?_⟩
    · have := h1 y.castSucc; simpa using this
    · have := h2 y.castSucc
      simp only [Fin.snoc_castSucc] at this
      rwa [show (y.castSucc.succ : Fin (k+2)) = (y.succ).castSucc from rfl, Fin.snoc_castSucc] at this
    · have := h3; rwa [show (0 : Fin (k+2)) = (0 : Fin (k+1)).castSucc from rfl, Fin.snoc_castSucc] at this
    · have := (h2 (Fin.last k)).1; simpa [Fin.succ_last] using this
    · have := (h2 (Fin.last k)).2; simpa [Fin.succ_last] using this
    · have := h1 (Fin.last (k+1)); simpa using this
  · rintro ⟨⟨h1, h2, h3⟩, c1, c2, c3⟩
    refine ⟨fun y => ?_, fun y => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun y => ?_) y
      · simpa using c3
      · simpa using h1 y
    · refine Fin.lastCases ?_ (fun y => ?_) y
      · simpa [Fin.succ_last] using And.intro c1 c2
      · simp only [Fin.snoc_castSucc]
        rw [show (y.castSucc.succ : Fin (k+2)) = (y.succ).castSucc from rfl, Fin.snoc_castSucc]
        exact h2 y
    · rw [show (0 : Fin (k+2)) = (0 : Fin (k+1)).castSucc from rfl, Fin.snoc_castSucc]; exact h3

open Classical in
lemma Wsum_succ (φ : ℝ) (k : ℕ) (s' : X3) :
    Wsum φ (k+1) s' = ∑ s : X3, if Comp s s' then
      Wsum φ k s * exp (((φ * step s.1 s'.1 : ℝ) : ℂ) * I) else 0 := by
  unfold Wsum
  rw [← (Fin.snocEquiv (fun _ => X3)).sum_comp, Fintype.sum_prod_type]
  dsimp only [Fin.snocEquiv_apply]
  rw [Finset.sum_comm]
  have key : ∀ g : Fin (k+1) → X3,
      (∑ x : X3, if Walk (k+1) (Fin.snoc g x) ∧ (Fin.snoc g x : Fin (k+2) → X3) (Fin.last (k+1)) = s' then
        exp (((φ * hgt (k+1) (Fin.snoc g x) : ℝ) : ℂ) * I) else 0) =
      ∑ s : X3, if Comp s s' then
        (if Walk k g ∧ g (Fin.last k) = s then exp (((φ * hgt k g : ℝ) : ℂ) * I) else 0) *
          exp (((φ * step s.1 s'.1 : ℝ) : ℂ) * I) else 0 := by
    intro g
    rw [Finset.sum_eq_single s' (fun x _ hx => by simp [Fin.snoc_last, hx]) (by simp)]
    rw [Finset.sum_eq_single (g (Fin.last k)) (fun x _ hx => by
      split_ifs with h1 h2 <;> simp_all [eq_comm]) (by simp)]
    simp only [Fin.snoc_last, and_true, walk_snoc, hgt_snoc]
    by_cases hw : Walk k g <;> by_cases hc : Comp (g (Fin.last k)) s' <;> simp [hw, hc]
    rw [← exp_add]; congr 1; push_cast; ring
  calc _ = ∑ g : Fin (k+1) → X3, ∑ s : X3, (if Comp s s' then
        (if Walk k g ∧ g (Fin.last k) = s then exp (((φ * hgt k g : ℝ) : ℂ) * I) else 0) *
          exp (((φ * step s.1 s'.1 : ℝ) : ℂ) * I) else 0) :=
        Finset.sum_congr rfl fun g _ => by rw [← key g]; rfl
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs with hc
      · rw [Finset.sum_mul]
      · simp

end

section
open Complex

noncomputable def αf (w : ℂ) (k : ℕ) : ℂ := ((w + w⁻¹ + 1)^k + (w + w⁻¹ - 1)^k) / 2
noncomputable def βf (w : ℂ) (k : ℕ) : ℂ := ((w + w⁻¹ + 1)^k - (w + w⁻¹ - 1)^k) / 2

lemma αf_succ (w : ℂ) (k : ℕ) : αf w (k+1) = (w + w⁻¹) * αf w k + βf w k := by
  unfold αf βf; ring
lemma βf_succ (w : ℂ) (k : ℕ) : βf w (k+1) = αf w k + (w + w⁻¹) * βf w k := by
  unfold αf βf; ring
lemma αf_zero (w : ℂ) : αf w 0 = 1 := by unfold αf; norm_num
lemma βf_zero (w : ℂ) : βf w 0 = 0 := by unfold βf; norm_num

noncomputable def V (χ : Fin 3 → ℂ) (w : ℂ) (k : ℕ) (s : X3) : ℂ :=
  if s.1 = s.2 then 0 else if s.2 = s.1 + 1 then χ s.1 * αf w k else χ s.1 * (βf w k * w)

noncomputable def wt (z : ℂ) (a a' : Fin 3) : ℂ := if step a a' = 1 then z else z⁻¹

open Classical in
lemma V_succ {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) {χ : Fin 3 → ℂ}
    (hχ : ∀ a : Fin 3, χ a * z = χ (a+1) * w) (k : ℕ) (s' : X3) :
    V χ w (k+1) s' = ∑ s : X3, if Comp s s' then V χ w k s * wt z s.1 s'.1 else 0 := by
  have h0 := hχ 0; have h1 := hχ 1; have h2 := hχ 2
  simp only [show (0:Fin 3) + 1 = 1 by decide, show (1:Fin 3) + 1 = 2 by decide,
    show (2:Fin 3) + 1 = 0 by decide] at h0 h1 h2
  have hw' : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have hz' : z * z⁻¹ = 1 := mul_inv_cancel₀ hz

  have d0 : χ 1 * z⁻¹ = χ 0 * w⁻¹ := by field_simp; linear_combination -h0
  have d1 : χ 2 * z⁻¹ = χ 1 * w⁻¹ := by field_simp; linear_combination -h1
  have d2 : χ 0 * z⁻¹ = χ 2 * w⁻¹ := by field_simp; linear_combination -h2
  obtain ⟨a', b'⟩ := s'
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  fin_cases a' <;> fin_cases b' <;>
    simp [V, Comp, wt, step, αf_succ, βf_succ]
  · linear_combination (-αf w k) * h2 + (-(βf w k * w + αf w k)) * d0 + (-(χ 0 * βf w k)) * hw'
  · linear_combination (-(αf w k + βf w k * w)) * h2 + (-(βf w k * w)) * d0
  · linear_combination (-(αf w k + βf w k * w)) * h0 + (-(βf w k * w)) * d1
  · linear_combination (-αf w k) * h0 + (-(βf w k * w + αf w k)) * d1 + (-(χ 1 * βf w k)) * hw'
  · linear_combination (-αf w k) * h1 + (-(βf w k * w + αf w k)) * d2 + (-(χ 2 * βf w k)) * hw'
  · linear_combination (-(αf w k + βf w k * w)) * h1 + (-(βf w k * w)) * d2

end

section
open Complex

noncomputable def ζ : ℂ := exp (2 * Real.pi * I / 3)

lemma ζ_cube : ζ ^ 3 = 1 := by
  unfold ζ
  rw [← Complex.exp_nat_mul, show ((3:ℕ):ℂ) * (2 * Real.pi * I / 3) = 2 * Real.pi * I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

lemma ζ_ne_one : ζ ≠ 1 := by
  unfold ζ; intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have e : (1 : ℂ) = 3 * n := by
    have h3 : (2 * Real.pi * I) * (1 - 3 * n) = 0 := by linear_combination 3 * hn
    rcases mul_eq_zero.1 h3 with h3 | h3
    · exact absurd h3 hpi
    · linear_combination h3
  have e' : (1 : ℤ) = 3 * n := by exact_mod_cast e
  omega

lemma ζ_sum : 1 + ζ + ζ^2 = 0 := by
  have h : (ζ - 1) * (1 + ζ + ζ^2) = 0 := by linear_combination ζ_cube
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (sub_eq_zero.1 h) ζ_ne_one
  · exact h

lemma ζ_ne_zero : ζ ≠ 0 := by unfold ζ; exact Complex.exp_ne_zero _

lemma ζ_pow_mod (n : ℕ) : ζ ^ n = ζ ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, ζ_cube, one_pow, one_mul]

noncomputable def χq (q : ℕ) (a : Fin 3) : ℂ := ζ ^ (2 * q * a.val)
noncomputable def wq (φ : ℝ) (q : ℕ) : ℂ := ζ ^ q * exp ((φ : ℂ) * I)

lemma χq_rel (φ : ℝ) (q : ℕ) (a : Fin 3) :
    χq q a * exp ((φ : ℂ) * I) = χq q (a+1) * wq φ q := by
  unfold χq wq
  fin_cases a
  · change ζ ^ (2*q*0) * _ = ζ ^ (2*q*1) * (ζ ^ q * _)
    rw [← mul_assoc, ← pow_add, ζ_pow_mod (2*q*1 + q), show (2*q*1 + q) % 3 = 0 by omega]; simp
  · change ζ ^ (2*q*1) * _ = ζ ^ (2*q*2) * (ζ ^ q * _)
    rw [← mul_assoc, ← pow_add, ζ_pow_mod (2*q*1), ζ_pow_mod (2*q*2 + q),
      show (2*q*2+q) % 3 = (2*q*1) % 3 by omega]
  · change ζ ^ (2*q*2) * _ = ζ ^ (2*q*0) * (ζ ^ q * _)
    rw [← mul_assoc, ← pow_add, ζ_pow_mod (2*q*2), ζ_pow_mod (2*q*0 + q),
      show (2*q*0+q) % 3 = (2*q*2) % 3 by omega]

lemma χq_sum (a : Fin 3) : ∑ q : Fin 3, χq q.val a = if a = 0 then 3 else 0 := by
  rw [Fin.sum_univ_three]; unfold χq
  fin_cases a
  · norm_num
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [ζ_pow_mod (2*2*1)]; norm_num; linear_combination ζ_sum
  · simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [ζ_pow_mod (2*1*2), ζ_pow_mod (2*2*2)]; norm_num; linear_combination ζ_sum

end

section
open Complex

open Classical in
lemma Wsum_zero (φ : ℝ) (s : X3) : Wsum φ 0 s = if s = (0, 1) then 1 else 0 := by
  unfold Wsum
  rw [← (Equiv.funUnique (Fin 1) X3).symm.sum_comp]
  have hh : ∀ x : X3, hgt 0 ((Equiv.funUnique (Fin 1) X3).symm x) = 0 := fun x => by simp [hgt]
  have hw : ∀ x : X3, Walk 0 ((Equiv.funUnique (Fin 1) X3).symm x) ↔ x = (0, 1) := by
    intro x; unfold Walk
    constructor
    · rintro ⟨-, -, h⟩; simpa using h
    · rintro rfl; refine ⟨fun y => ?_, fun y => y.elim0, by simp⟩; simp
  simp only [hh, hw, Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [Finset.sum_eq_single (0, 1) (fun x _ hx => by simp [hx]) (by simp)]
  by_cases h : s = (0, 1) <;> simp [h, eq_comm]

lemma exp_step (φ : ℝ) (a b : Fin 3) :
    exp (((φ * step a b : ℝ) : ℂ) * I) = wt (exp ((φ : ℂ) * I)) a b := by
  unfold wt step
  split_ifs with h1 h2 h2
  · simp
  · simp at h2
  · simp at h2
  · push_cast; rw [← Complex.exp_neg]; congr 1; ring

lemma wq_ne (φ : ℝ) (q : ℕ) : wq φ q ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ ζ_ne_zero) (Complex.exp_ne_zero _)

open Classical in
theorem Wsum_closed (φ : ℝ) (k : ℕ) (s : X3) :
    Wsum φ k s = (1/3) * ∑ q : Fin 3, V (χq q.val) (wq φ q.val) k s := by
  induction k generalizing s with
  | zero =>
    rw [Wsum_zero]
    obtain ⟨a, b⟩ := s
    have hs := χq_sum a
    simp only [V, αf_zero, βf_zero, zero_mul, mul_zero, mul_one]
    by_cases hab : a = b
    · subst hab; fin_cases a <;> simp
    by_cases hb : b = a + 1
    · subst hb
      have hne : a ≠ a + 1 := by fin_cases a <;> decide
      simp only [hne, ite_false, ite_true]
      rw [hs]
      fin_cases a <;> simp
    · simp only [hab, hb, if_false, Finset.sum_const_zero, mul_zero]
      split_ifs with h
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact absurd rfl hb
      · rfl
  | succ k ih =>
    rw [Wsum_succ]
    simp only [ih, exp_step]
    have : ∀ q : Fin 3, V (χq q.val) (wq φ q.val) (k+1) s =
        ∑ s0 : X3, if Comp s0 s then V (χq q.val) (wq φ q.val) k s0 *
          wt (exp ((φ : ℂ) * I)) s0.1 s.1 else 0 :=
      fun q => V_succ (Complex.exp_ne_zero _) (wq_ne φ q) (χq_rel φ q.val) k s
    simp only [this, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    refine Finset.sum_congr rfl fun s0 _ => ?_
    split_ifs
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    · simp

open Classical in

noncomputable def Slad (φ : ℝ) (h : ℕ) : ℂ :=
  ∑ g : Fin (h+1) → X3, if IsLad h g then exp (((φ * hgt h g : ℝ) : ℂ) * I) else 0

theorem Slad_closed (φ : ℝ) (h : ℕ) :
    Slad φ h = exp ((φ : ℂ) * I) / 3 * ∑ q : Fin 3, βf (wq φ q.val) h := by
  have e : Slad φ h = Wsum φ h (1, 0) := by
    unfold Slad Wsum
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : IsLad h g
    · rw [if_pos hg, if_pos ((isLad_iff h g).1 hg)]
    · rw [if_neg hg, if_neg (fun h' => hg ((isLad_iff h g).2 h'))]
  rw [e, Wsum_closed]
  simp only [V, show (1:Fin 3) ≠ 0 by decide, show ¬ ((0:Fin 3) = 1 + 1) by decide, ite_false]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : χq q.val 1 * wq φ q.val = exp ((φ : ℂ) * I) := by
    unfold χq wq
    rw [← mul_assoc, ← pow_add, ζ_pow_mod, show (2 * q.val * (1 : Fin 3).val + q.val) % 3 = 0 by
      simp; omega]
    simp
  rw [← this]; ring

end

section

lemma step_mod3 (a b : Fin 3) (h : a ≠ b) : (3 : ℤ) ∣ step a b - ((b.val : ℤ) - a.val) := by
  fin_cases a <;> fin_cases b <;> simp_all [step] <;> decide

lemma step_odd (a b : Fin 3) : (2 : ℤ) ∣ step a b - 1 := by
  unfold step; split_ifs <;> decide

lemma hgt_mod {h : ℕ} {g : Fin (h+1) → X3}
    (hv : ∀ y : Fin h, (g y.castSucc).1 ≠ (g y.succ).1) :
    (3 : ℤ) ∣ hgt h g - (((g (Fin.last h)).1.val : ℤ) - (g 0).1.val) ∧ (2 : ℤ) ∣ hgt h g - h := by
  constructor
  · have e : ∀ y : Fin h, (((g y.succ).1.val : ℤ) - (g y.castSucc).1.val) =
        ((ext0 g (y.val+1)).1.val : ℤ) - (ext0 g y.val).1.val := by
      intro y
      have h1 : y.val < h+1 := by omega
      have h2 : y.val + 1 < h+1 := by omega
      simp only [ext0, h1, h2, dite_true]; rfl
    have tel : (∑ y : Fin h, (((g y.succ).1.val : ℤ) - (g y.castSucc).1.val)) =
        ((g (Fin.last h)).1.val : ℤ) - (g 0).1.val := by
      rw [Finset.sum_congr rfl (fun y _ => e y),
        Fin.sum_univ_eq_sum_range (fun i => ((ext0 g (i+1)).1.val : ℤ) - (ext0 g i).1.val) h,
        Finset.sum_range_sub (fun i => ((ext0 g i).1.val : ℤ))]
      simp [ext0, Fin.last]
    rw [← tel, hgt, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun y _ => step_mod3 _ _ (hv y)
  · have : hgt h g - h = ∑ y : Fin h, (step (g y.castSucc).1 (g y.succ).1 - 1) := by
      rw [hgt, Finset.sum_sub_distrib]; simp
    rw [this]
    exact Finset.dvd_sum fun y _ => step_odd _ _

lemma lad_hgt_mod {h : ℕ} {g : Fin (h+1) → X3} (hg : IsLad h g) :
    (6 : ℤ) ∣ hgt h g - (4 - 3 * h) := by
  obtain ⟨-, hv, h0, hl⟩ := hg
  obtain ⟨m3, m2⟩ := hgt_mod (g := g) fun y => (hv y).1
  rw [h0, hl] at m3
  simp at m3
  omega

lemma lad_diff_mod {h : ℕ} {g g' : Fin (h+1) → X3} (hg : IsLad h g) (hg' : IsLad h g') :
    (6 : ℤ) ∣ hgt h g' - hgt h g := by
  have := lad_hgt_mod hg; have := lad_hgt_mod hg'; omega

end

section
open Complex

noncomputable def Qhat (n : ℕ) (j : ℤ) : ℂ :=
  ∑ r : Fin (2*n), (Q n r.val : ℂ) * exp (((Real.pi * j * r.val / n : ℝ) : ℂ) * I)

lemma exp_period (x : ℝ) (t : ℤ) : exp (((x + 2 * Real.pi * t : ℝ) : ℂ) * I) = exp ((x : ℂ) * I) := by
  push_cast
  rw [show ((x : ℂ) + 2 * Real.pi * t) * I = (x : ℂ) * I + t * (2 * Real.pi * I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma cond_iff {n : ℕ} (hn : 1 ≤ n) (e : ℤ) (r : Fin (2*n)) :
    (6*e) % (12*(n:ℤ)) = (6*(r.val:ℤ)) % (12*(n:ℤ)) ↔ (r.val : ℤ) = e % (2*n) := by
  have hr := r.isLt
  have hr' : (r.val : ℤ) % (2*n) = r.val := Int.emod_eq_of_lt (by omega) (by omega)
  have a : (6*e) % (12*(n:ℤ)) = (6*(r.val:ℤ)) % (12*(n:ℤ)) ↔ (12*(n:ℤ)) ∣ 6*(r.val:ℤ) - 6*e :=
    (Int.modEq_iff_dvd (n := 12*(n:ℤ)) (a := 6*e) (b := 6*r.val))
  have b : (12*(n:ℤ)) ∣ 6*(r.val:ℤ) - 6*e ↔ (2*(n:ℤ)) ∣ (r.val:ℤ) - e := by
    rw [show (12*(n:ℤ)) = 6*(2*n) by ring, show 6*(r.val:ℤ) - 6*e = 6*((r.val:ℤ) - e) by ring]
    exact mul_dvd_mul_iff_left (by norm_num)
  have c : (2*(n:ℤ)) ∣ (r.val:ℤ) - e ↔ e % (2*n) = (r.val : ℤ) % (2*n) :=
    (Int.modEq_iff_dvd (n := 2*(n:ℤ)) (a := e) (b := r.val)).symm
  rw [a, b, c, hr']
  exact eq_comm

open Classical in
lemma Q_cast (n : ℕ) (r : ℤ) : (Q n r : ℂ) =
    ∑ x ∈ (Finset.univ.filter (IsLad (3*n))) ×ˢ (Finset.univ.filter (IsLad (3*n))),
      if (hgt (3*n) x.2 - hgt (3*n) x.1) % (12*(n:ℤ)) = (6*r) % (12*(n:ℤ)) then (1:ℂ) else 0 := by
  unfold Q
  rw [Finset.natCast_card_filter]

open Classical in
lemma Slad_filter (φ : ℝ) (h : ℕ) :
    Slad φ h = ∑ g ∈ Finset.univ.filter (IsLad h), exp (((φ * hgt h g : ℝ) : ℂ) * I) := by
  unfold Slad; rw [Finset.sum_filter]

lemma conj_expI (x : ℝ) : (starRingEnd ℂ) (exp ((x : ℂ) * I)) = exp (((-x : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

open Classical in
theorem Qhat_eq {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    Qhat n j = Slad (Real.pi * j / (6*n)) (3*n) * (starRingEnd ℂ) (Slad (Real.pi * j / (6*n)) (3*n)) := by
  set φ : ℝ := Real.pi * j / (6*n)
  set LS := Finset.univ.filter (IsLad (3*n))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold Qhat
  simp only [Q_cast, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]

  have pair : ∀ x ∈ LS ×ˢ LS, (∑ r : Fin (2*n),
      if (hgt (3*n) x.2 - hgt (3*n) x.1) % (12*(n:ℤ)) = (6*(r.val:ℤ)) % (12*(n:ℤ)) then
        exp (((Real.pi * j * r.val / n : ℝ) : ℂ) * I) else 0) =
      exp (((φ * hgt (3*n) x.2 : ℝ) : ℂ) * I) * exp (((-(φ * hgt (3*n) x.1) : ℝ) : ℂ) * I) := by
    intro x hx
    simp only [Finset.mem_product, LS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨e, he⟩ := lad_diff_mod hx.1 hx.2
    have h2n : (0:ℤ) < 2*n := by omega
    set r0 : Fin (2*n) := ⟨(e % (2*n)).toNat, by
      have := Int.emod_lt_of_pos e h2n; have := Int.emod_nonneg e (ne_of_gt h2n); omega⟩
    have hr0 : (r0.val : ℤ) = e % (2*n) := by
      simp only [r0]; have := Int.emod_nonneg e (ne_of_gt h2n); omega
    rw [Finset.sum_eq_single r0]
    · rw [if_pos (by rw [he, cond_iff hn]; exact hr0), ← Complex.exp_add]
      have key : (Real.pi * j * r0.val / n : ℝ) + 2 * Real.pi * ((j * (e / (2*n)) : ℤ) : ℝ) =
          φ * hgt (3*n) x.2 + -(φ * hgt (3*n) x.1) := by
        have ediv := Int.mul_ediv_add_emod e (2*n)
        have : (hgt (3*n) x.2 : ℝ) - hgt (3*n) x.1 = 6 * e := by exact_mod_cast he
        have hr0' : (r0.val : ℝ) = (e : ℝ) - 2*n*(e / (2*n) : ℤ) := by
          have : (r0.val : ℤ) = e - 2*n*(e / (2*n)) := by linear_combination hr0 + ediv
          exact_mod_cast this
        calc (Real.pi * j * r0.val / n : ℝ) + 2 * Real.pi * ((j * (e / (2*n)) : ℤ) : ℝ)
            = Real.pi * j * e / n := by rw [hr0']; push_cast; field_simp; ring
          _ = φ * hgt (3*n) x.2 + -(φ * hgt (3*n) x.1) := by
            rw [show φ * hgt (3*n) x.2 + -(φ * hgt (3*n) x.1) =
              φ * ((hgt (3*n) x.2 : ℝ) - hgt (3*n) x.1) by ring, this]
            simp only [φ]; field_simp
      rw [← exp_period _ (j * (e / (2*n))), key]; congr 1; push_cast; ring
    · intro r _ hr
      rw [if_neg]; rw [he, cond_iff hn]; intro hc; exact hr (Fin.ext (by omega))
    · simp
  rw [Finset.sum_congr rfl pair, Finset.sum_product, Slad_filter, map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun R _ => ?_
  rw [conj_expI]

end

section
open Complex

noncomputable def ch (n : ℕ) (x : ℤ) : ℂ := exp (((Real.pi * x / n : ℝ) : ℂ) * I)

lemma ch_add (n : ℕ) (x y : ℤ) : ch n (x + y) = ch n x * ch n y := by
  unfold ch; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ch_period {n : ℕ} (hn : 1 ≤ n) (x t : ℤ) : ch n (x + 2*n*t) = ch n x := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold ch
  have e : (Real.pi * ((x + 2*n*t : ℤ) : ℝ) / n) = Real.pi * x / n + 2 * Real.pi * t := by
    push_cast; field_simp
  rw [e, exp_period]

lemma ch_zero (n : ℕ) : ch n 0 = 1 := by simp [ch]

lemma ch_n {n : ℕ} (hn : 1 ≤ n) (t : ℕ) : ch n (n * t) = (-1) ^ t := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold ch
  have : (Real.pi * ((n * t : ℤ) : ℝ) / n : ℝ) = t * Real.pi := by
    push_cast; field_simp
  rw [this]; push_cast
  rw [show (t : ℂ) * Real.pi * I = t * (Real.pi * I) by ring, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I]

lemma ch_orth {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    ∑ j : Fin (2*n), ch n (j.val * d) = if (2*n : ℤ) ∣ d then (2*n : ℂ) else 0 := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set ω := ch n d
  have hpow : ∀ j : ℕ, ch n (j * d) = ω ^ j := by
    intro j; induction j with
    | zero => simp [ch_zero]
    | succ j ih => push_cast; rw [add_mul, one_mul, ch_add, ih, pow_succ]
  simp only [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j)]
  have hω : ω ^ (2*n) = 1 := by
    rw [← hpow]; push_cast
    rw [show (2*(n:ℤ)) * d = 0 + 2*n*d by ring, ch_period hn, ch_zero]
  split_ifs with hd
  · obtain ⟨t, rfl⟩ := hd
    have : ω = 1 := by simp only [ω]; rw [show (2*(n:ℤ)) * t = 0 + 2*n*t by ring, ch_period hn, ch_zero]
    rw [this]; simp
  · have hne : ω ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
      apply hd
      have him := congrArg Complex.im hk
      simp at him
      field_simp at him
      have h3 : (d : ℝ) = 2 * n * k := by linarith
      exact ⟨k, by exact_mod_cast h3⟩
    rw [geom_sum_eq hne, hω]; simp

end

section
open Complex

noncomputable def fhat (n : ℕ) (f : ℤ → ℂ) (j : ℤ) : ℂ := ∑ s : Fin (2*n), f s.val * ch n (j * s.val)

lemma ch_neg_mul_add (n : ℕ) (j a b : ℤ) : ch n (-(j * (a + b))) = ch n (-(j*a)) * ch n (-(j*b)) := by
  rw [← ch_add]; ring_nf

lemma inversion {n : ℕ} (hn : 1 ≤ n) {f : ℤ → ℂ} (hf : ∀ x t : ℤ, f (x + 2*n*t) = f x) (r : ℤ) :
    f r = (1 / (2*n : ℂ)) * ∑ j : Fin (2*n), fhat n f j.val * ch n (-(j.val * r)) := by
  have hnC : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold fhat
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have inner : ∀ s : Fin (2*n), (∑ j : Fin (2*n), f s.val * ch n (j.val * s.val) * ch n (-(j.val * r))) =
      f s.val * (if (2*n : ℤ) ∣ (s.val - r) then (2*n : ℂ) else 0) := by
    intro s
    rw [← ch_orth hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← ch_add]; ring_nf
  simp only [inner]
  set s0 : Fin (2*n) := ⟨(r % (2*n)).toNat, by
    have := Int.emod_lt_of_pos r (show (0:ℤ) < 2*n by omega)
    have := Int.emod_nonneg r (show (2*n:ℤ) ≠ 0 by omega); omega⟩
  have hs0 : (s0.val : ℤ) = r % (2*n) := by
    simp only [s0]; have := Int.emod_nonneg r (show (2*n:ℤ) ≠ 0 by omega); omega
  rw [Finset.sum_eq_single s0]
  · rw [if_pos (by rw [hs0]; exact ⟨-(r / (2*n)), by linear_combination Int.mul_ediv_add_emod r (2*n)⟩)]
    have : f s0.val = f r := by
      rw [hs0, show r % (2*n) = r + 2*n*(-(r/(2*n))) by linear_combination Int.mul_ediv_add_emod r (2*n), hf]
    rw [this]; field_simp [hnC]
  · intro s _ hs
    rw [if_neg, mul_zero]
    rintro ⟨q, hq⟩
    apply hs; ext
    have hlt := s.isLt
    have : (s.val : ℤ) % (2*n) = r % (2*n) := by
      rw [show (s.val : ℤ) = r + 2*n*q by linarith, Int.add_mul_emod_self_left]
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    omega
  · simp

end

section
open Complex

lemma ch_prod {n m : ℕ} (x : Fin m → ℤ) : ∏ i, ch n (x i) = ch n (∑ i, x i) := by
  induction m with
  | zero => simp [ch_zero]
  | succ m ih => rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih, ch_add]

theorem dsum_formula {n : ℕ} (hn : 1 ≤ n) {f : ℤ → ℂ} (hf : ∀ x t : ℤ, f (x + 2*n*t) = f x)
    (m : ℕ) (a : Fin m → ℤ) :
    ∑ t : Fin (2*n), (-1 : ℂ)^t.val * ∏ i, f (a i + t.val) =
      (1 / (2*n : ℂ))^m * (2*n) * ∑ J : Fin m → Fin (2*n),
        (if (2*n : ℤ) ∣ (n - ∑ i, (J i).val) then ∏ i, (fhat n f (J i).val * ch n (-((J i).val * a i)))
          else 0) := by
  have expand : ∀ t : Fin (2*n), ∏ i, f (a i + t.val) =
      (1 / (2*n : ℂ))^m * ∑ J : Fin m → Fin (2*n),
        (∏ i, (fhat n f (J i).val * ch n (-((J i).val * a i)))) * ch n (-((∑ i, ((J i).val : ℤ)) * t.val)) := by
    intro t
    simp only [inversion hn hf (a _ + t.val)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hc : ch n (-((∑ i, ((J i).val : ℤ)) * t.val)) = ∏ i, ch n (-(((J i).val : ℤ) * t.val)) := by
      rw [ch_prod]; congr 1; rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ch_neg_mul_add]; ring
  simp only [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  have key : ∑ t : Fin (2*n), (-1 : ℂ)^t.val * ch n (-((∑ i, ((J i).val : ℤ)) * t.val)) =
      if (2*n : ℤ) ∣ (n - ∑ i, (J i).val) then (2*n : ℂ) else 0 := by
    rw [← ch_orth hn]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ch_n hn t.val, ← ch_add]; congr 1; push_cast; ring
  have : ∑ t : Fin (2*n), (-1 : ℂ)^t.val * ((1 / (2*n : ℂ))^m *
      ((∏ i, (fhat n f (J i).val * ch n (-((J i).val * a i)))) *
        ch n (-((∑ i, ((J i).val : ℤ)) * t.val)))) =
      (1 / (2*n : ℂ))^m * (∏ i, (fhat n f (J i).val * ch n (-((J i).val * a i)))) *
        ∑ t : Fin (2*n), (-1 : ℂ)^t.val * ch n (-((∑ i, ((J i).val : ℤ)) * t.val)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
  rw [this, key]
  split_ifs <;> ring

end

section
open Complex

lemma Q_period (n : ℕ) (x t : ℤ) : Q n (x + 2*n*t) = Q n x := by
  unfold Q
  congr 2; ext LR
  rw [show 6*(x + 2*n*t) = 6*x + 12*n*t by ring, Int.add_mul_emod_self_left]

lemma fhat_Q {n : ℕ} (j : ℤ) : fhat n (fun r => (Q n r : ℂ)) j = Qhat n j := by
  unfold fhat Qhat ch
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 3; push_cast; ring

noncomputable def qh (n : ℕ) (j : ℤ) : ℝ := Complex.normSq (Slad (Real.pi * j / (6*n)) (3*n))

lemma qh_nonneg (n : ℕ) (j : ℤ) : 0 ≤ qh n j := Complex.normSq_nonneg _

lemma Qhat_qh {n : ℕ} (hn : 1 ≤ n) (j : ℤ) : Qhat n j = (qh n j : ℂ) := by
  rw [Qhat_eq hn, Complex.mul_conj]; rfl

lemma norm_ch (n : ℕ) (x : ℤ) : ‖ch n x‖ = 1 := by
  unfold ch; rw [Complex.norm_exp_ofReal_mul_I]

def good (n m : ℕ) (J : Fin m → Fin (2*n)) : Prop := (2*n : ℤ) ∣ (n - ∑ i, (J i).val)

open Classical in
noncomputable def Gsum (n m : ℕ) : ℝ :=
  ∑ J : Fin m → Fin (2*n), if good n m J then ∏ i, qh n (J i).val else 0

lemma Gsum_nonneg (n m : ℕ) : 0 ≤ Gsum n m := by
  unfold Gsum
  exact Finset.sum_nonneg fun J _ => by
    split_ifs
    · exact Finset.prod_nonneg fun i _ => qh_nonneg _ _
    · exact le_refl _

open Classical in
lemma dsum_Q {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (a : Fin m → ℤ) :
    ∑ t : Fin (2*n), (-1 : ℂ)^t.val * ∏ i, (Q n (a i + t.val) : ℂ) =
      (1 / (2*n : ℂ))^m * (2*n) * ∑ J : Fin m → Fin (2*n),
        (if good n m J then ∏ i, ((qh n (J i).val : ℂ) * ch n (-((J i).val * a i))) else 0) := by
  have hf : ∀ x t : ℤ, (fun r => (Q n r : ℂ)) (x + 2*n*t) = (fun r => (Q n r : ℂ)) x :=
    fun x t => by simp only [Q_period]
  have h := dsum_formula hn (f := fun r => (Q n r : ℂ)) hf m a
  beta_reduce at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  unfold good
  split_ifs
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [fhat_Q, Qhat_qh hn]
  · rfl

lemma two_n_pos {n : ℕ} (hn : 1 ≤ n) : (0:ℝ) < 2*n := by
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma dsum_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (a : Fin m → ℤ) :
    ‖∑ t : Fin (2*n), (-1 : ℂ)^t.val * ∏ i, (Q n (a i + t.val) : ℂ)‖ ≤
      (1 / (2*n : ℝ))^m * (2*n) * Gsum n m := by
  classical
  rw [dsum_Q hn m a, norm_mul, norm_mul, norm_pow]
  have h2 : ‖(1 / (2*n : ℂ))‖ = 1 / (2*n : ℝ) := by
    rw [norm_div, norm_one]; congr 1
    rw [show (2*n : ℂ) = ((2*n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (two_n_pos hn)]
  have h3 : ‖(2*n : ℂ)‖ = 2*n := by
    rw [show (2*n : ℂ) = ((2*n : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (two_n_pos hn)]
  rw [h2, h3]
  gcongr
  unfold Gsum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  split_ifs
  · rw [norm_prod]
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [norm_mul, norm_ch, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qh_nonneg _ _)]
  · simp

lemma dsum_const {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (c : ℤ) :
    ‖∑ t : Fin (2*n), (-1 : ℂ)^t.val * ∏ _i : Fin m, (Q n (c + t.val) : ℂ)‖ =
      (1 / (2*n : ℝ))^m * (2*n) * Gsum n m := by
  classical
  rw [dsum_Q hn m (fun _ => c)]
  have hph : ∀ J : Fin m → Fin (2*n), good n m J →
      ∏ i, ((qh n (J i).val : ℂ) * ch n (-((J i).val * c))) = (∏ i, (qh n (J i).val : ℂ)) * ch n (-(n*c)) := by
    intro J hJ
    rw [Finset.prod_mul_distrib, ch_prod]
    congr 1
    obtain ⟨u, hu⟩ := hJ
    have hs : (∑ i, ((J i).val : ℤ)) = n - 2*n*u := by push_cast at hu ⊢; linarith
    have hs' : (∑ i, -(((J i).val : ℤ) * c)) = -(n*c) + 2*n*(u*c) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hs]; ring
    rw [hs', ch_period hn]
  rw [show (∑ J : Fin m → Fin (2*n), if good n m J then ∏ i, ((qh n (J i).val : ℂ) * ch n (-((J i).val * c))) else 0)
      = (Gsum n m : ℂ) * ch n (-(n*c)) by
    unfold Gsum; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs with hJ
    · rw [hph J hJ]; push_cast; rfl
    · simp]
  have e : (1 / (2*n : ℂ))^m * (2*n) * ((Gsum n m : ℂ) * ch n (-(n*c))) =
      (((1 / (2*n : ℝ))^m * (2*n) * Gsum n m : ℝ) : ℂ) * ch n (-(n*c)) := by push_cast; ring
  rw [e, norm_mul, norm_ch, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (mul_nonneg (pow_nonneg (by have := two_n_pos hn; positivity) _)
    (two_n_pos hn).le) (Gsum_nonneg _ _)

end

section

lemma shift_sum {n : ℕ} (hn : 1 ≤ n) {g : ℤ → ℝ} (hg : ∀ x t : ℤ, g (x + 2*n*t) = g x) (a : ℤ) :
    ∑ t : Fin (2*n), g (a + t.val) = ∑ t : Fin (2*n), g t.val := by
  have h2n : (0:ℤ) < 2*n := by omega
  have mk : ∀ x : ℤ, (x % (2*n)).toNat < 2*n := fun x => by
    have := Int.emod_lt_of_pos x h2n; have := Int.emod_nonneg x (ne_of_gt h2n); omega
  have val : ∀ x : ℤ, (((x % (2*n)).toNat : ℕ) : ℤ) = x % (2*n) := fun x => by
    have := Int.emod_nonneg x (ne_of_gt h2n); omega
  have gm : ∀ x : ℤ, g (x % (2*n)) = g x := fun x => by
    rw [show x % (2*n) = x + 2*n*(-(x / (2*n))) by linear_combination Int.mul_ediv_add_emod x (2*n), hg]
  refine Finset.sum_nbij' (fun t => ⟨((a + t.val) % (2*n)).toNat, mk _⟩)
    (fun s => ⟨((s.val - a) % (2*n)).toNat, mk _⟩) (by simp) (by simp) ?_ ?_ ?_
  · intro t _; ext; simp only
    rw [val]
    have := t.isLt
    have e : ((a + t.val) % (2*n) - a) % (2*n) = (t.val : ℤ) := by
      rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod, add_sub_cancel_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e]; simp
  · intro s _; ext; simp only
    rw [val]
    have := s.isLt
    have e : (a + ((s.val : ℤ) - a) % (2*n)) % (2*n) = (s.val : ℤ) := by
      rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod, add_sub_cancel,
        Int.emod_eq_of_lt (by omega) (by omega)]
    rw [e]; simp
  · intro t _; simp only; rw [val, gm]

end

section

noncomputable def Qs (n : ℕ) : ℝ := ∑ r : Fin (2*n), (Q n r.val : ℝ)

lemma Qs_nonneg (n : ℕ) : 0 ≤ Qs n := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma Qper (n : ℕ) : ∀ x t : ℤ, (Q n (x + 2*n*t) : ℝ) = Q n x := fun x t => by rw [Q_period]

lemma Qshift {n : ℕ} (hn : 1 ≤ n) (a : ℤ) : ∑ t : Fin (2*n), (Q n (a + t.val) : ℝ) = Qs n := by
  have := shift_sum hn (g := fun x => (Q n x : ℝ)) (Qper n) a
  beta_reduce at this
  rw [this]; rfl

lemma tot_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (a : Fin m → ℤ) :
    ∑ t : Fin (2*n), ∏ i, (Q n (a i + t.val) : ℝ) ≤ Qs n ^ m := by
  classical
  have prod_eq : (∏ i : Fin m, ∑ t : Fin (2*n), (Q n (a i + t.val) : ℝ)) = Qs n ^ m := by
    rw [Finset.prod_congr rfl fun i _ => Qshift hn (a i)]
    simp
  rw [← prod_eq, Finset.prod_univ_sum, Fintype.piFinset_univ]
  have inj : Function.Injective (fun t : Fin (2*n) => (fun _ : Fin m => t)) := by
    intro t t' h; exact congrFun h ⟨0, hm⟩
  rw [← Finset.sum_image (f := fun T : Fin m → Fin (2*n) => ∏ i, (Q n (a i + (T i).val) : ℝ))
    (fun x _ y _ h => inj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)

lemma tot_ge {n m : ℕ} (hn : 1 ≤ n) (c : ℤ) :
    (Qs n / (2*n))^m ≤ ∑ t : Fin (2*n), ∏ _i : Fin m, (Q n (c + t.val) : ℝ) := by
  have h2n := two_n_pos hn
  have hne : (Finset.univ : Finset (Fin (2*n))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨t0, -, ht0⟩ := Finset.exists_le_of_sum_le hne (f := fun _ => Qs n / (2*n))
    (g := fun t : Fin (2*n) => (Q n (c + t.val) : ℝ)) (by
      rw [Qshift hn c]; simp; field_simp; rfl)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (Qs n / (2*n))^m ≤ (Q n (c + t0.val) : ℝ)^m :=
        pow_le_pow_left₀ (div_nonneg (Qs_nonneg n) h2n.le) ht0 m
    _ ≤ _ := Finset.single_le_sum (f := fun t : Fin (2*n) => (Q n (c + t.val) : ℝ)^m)
        (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _) (Finset.mem_univ t0)

end

section
open Complex

noncomputable def rate (l : Nat) (k : Nat) : ℝ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let m := l+2
  let n := k+1
  let p := 2*n
  let delta := fun (word : Fin m → Fin p) =>
    (∑ t : Fin p, ((-1 : Int)^t.val) * (mass l n word t : Int)).natAbs
  let total := fun (word : Fin m → Fin p) => ∑ t : Fin p, mass l n word t
  let words : Finset (Fin m → Fin p) := Finset.univ
  let bestDelta : Nat := words.sup delta
  let bestTotal : Nat := words.sup total
  Real.rpow ((bestDelta : ℝ) / (bestTotal : ℝ)) (1 / (n : ℝ))

noncomputable def Dw (l n : ℕ) (word : Fin (l+2) → Fin (2*n)) : ℕ :=
  (∑ t : Fin (2*n), ((-1 : Int)^t.val) * (mass l n word t : Int)).natAbs
noncomputable def Tw (l n : ℕ) (word : Fin (l+2) → Fin (2*n)) : ℕ := ∑ t : Fin (2*n), mass l n word t

lemma rate_eq (l k : ℕ) : rate l k =
    Real.rpow (((Finset.univ.sup (Dw l (k+1)) : ℕ) : ℝ) / ((Finset.univ.sup (Tw l (k+1)) : ℕ) : ℝ))
      (1 / ((k+1 : ℕ) : ℝ)) := by
  unfold rate; dsimp only; congr <;> exact Subsingleton.elim _ _

lemma Dw_val {l n : ℕ} (hn : 1 ≤ n) (word : Fin (l+2) → Fin (2*n)) :
    (Dw l n word : ℝ) = 3^(l+3) *
      ‖∑ t : Fin (2*n), (-1 : ℂ)^t.val * ∏ i, (Q n ((n : ℤ) - (word i).val + t.val) : ℂ)‖ := by
  unfold Dw
  simp only [mass_eq l n hn]
  have e : (∑ t : Fin (2*n), ((-1 : Int)^t.val) *
      ((3^(l+3) * ∏ i : Fin (l+2), Q n ((n : ℤ) - (word i).val + t.val) : ℕ) : ℤ)) =
      3^(l+3) * ∑ t : Fin (2*n), ((-1 : Int)^t.val) * ∏ i : Fin (l+2), (Q n ((n : ℤ) - (word i).val + t.val) : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; push_cast; ring
  rw [e, Int.natAbs_mul, Nat.cast_mul]
  congr 1
  · simp
  · rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast]; push_cast; rfl

lemma Tw_val {l n : ℕ} (hn : 1 ≤ n) (word : Fin (l+2) → Fin (2*n)) :
    (Tw l n word : ℝ) = 3^(l+3) * ∑ t : Fin (2*n), ∏ i, (Q n ((n : ℤ) - (word i).val + t.val) : ℝ) := by
  unfold Tw; simp only [mass_eq l n hn]; push_cast; rw [Finset.mul_sum]

lemma bestDelta_val {l n : ℕ} (hn : 1 ≤ n) :
    ((Finset.univ.sup (Dw l n) : ℕ) : ℝ) = 3^(l+3) * ((1 / (2*n : ℝ))^(l+2) * (2*n) * Gsum n (l+2)) := by
  have : Nonempty (Fin (2*n)) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (l+2) → Fin (2*n)))
      Finset.univ_nonempty (Dw l n)
    rw [hw, Dw_val hn]
    gcongr
    exact dsum_le hn (l+2) (fun i => (n : ℤ) - (w i).val)
  · have h0 := Finset.le_sup (f := Dw l n) (Finset.mem_univ (fun _ => (⟨0, by omega⟩ : Fin (2*n))))
    have : ((Dw l n (fun _ => ⟨0, by omega⟩) : ℕ) : ℝ) =
        3^(l+3) * ((1 / (2*n : ℝ))^(l+2) * (2*n) * Gsum n (l+2)) := by
      rw [Dw_val hn]; congr 1
      have := dsum_const hn (l+2) (n : ℤ)
      simpa using this
    rw [← this]; exact_mod_cast h0

lemma bestTotal_bounds {l n : ℕ} (hn : 1 ≤ n) :
    3^(l+3) * (Qs n / (2*n))^(l+2) ≤ ((Finset.univ.sup (Tw l n) : ℕ) : ℝ) ∧
      ((Finset.univ.sup (Tw l n) : ℕ) : ℝ) ≤ 3^(l+3) * Qs n ^ (l+2) := by
  have : Nonempty (Fin (2*n)) := ⟨⟨0, by omega⟩⟩
  constructor
  · have h0 := Finset.le_sup (f := Tw l n) (Finset.mem_univ (fun _ => (⟨0, by omega⟩ : Fin (2*n))))
    refine le_trans ?_ (show ((Tw l n (fun _ => ⟨0, by omega⟩) : ℕ) : ℝ) ≤ _ by exact_mod_cast h0)
    rw [Tw_val hn]; gcongr
    have := tot_ge hn (m := l+2) (n : ℤ)
    simpa using this
  · obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (l+2) → Fin (2*n)))
      Finset.univ_nonempty (Tw l n)
    rw [hw, Tw_val hn]; gcongr
    exact tot_le hn (by omega) (fun i => (n : ℤ) - (w i).val)

end

section
open Complex

noncomputable def Bq (θ : ℝ) (h : ℕ) : ℝ := ((1 + 2 * Real.cos θ)^h - (2 * Real.cos θ - 1)^h) / 2
noncomputable def Fr (φ : ℝ) (h : ℕ) : ℝ :=
  (Bq φ h + Bq (φ + 2*Real.pi/3) h + Bq (φ + 4*Real.pi/3) h) / 3

lemma wq_exp (φ : ℝ) (q : ℕ) : wq φ q = exp (((φ + 2*Real.pi*q/3 : ℝ) : ℂ) * I) := by
  unfold wq ζ
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring

lemma wq_add_inv (φ : ℝ) (q : ℕ) :
    wq φ q + (wq φ q)⁻¹ = ((2 * Real.cos (φ + 2*Real.pi*q/3) : ℝ) : ℂ) := by
  rw [wq_exp, ← Complex.exp_neg]
  push_cast
  rw [Complex.two_cos]; congr 2; ring

lemma βf_real (φ : ℝ) (q : ℕ) (h : ℕ) :
    βf (wq φ q) h = (Bq (φ + 2*Real.pi*q/3) h : ℂ) := by
  unfold βf Bq; rw [wq_add_inv]; push_cast; ring

lemma Slad_real (φ : ℝ) (h : ℕ) : Slad φ h = exp ((φ : ℂ) * I) * (Fr φ h : ℂ) := by
  rw [Slad_closed, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, βf_real]
  unfold Fr; push_cast
  ring_nf

lemma qh_eq {n : ℕ} (j : ℤ) : qh n j = (Fr (Real.pi * j / (6*n)) (3*n))^2 := by
  unfold qh
  rw [Slad_real, Complex.normSq_mul, Complex.normSq_ofReal]
  rw [show Complex.normSq (exp (((Real.pi * j / (6*n) : ℝ) : ℂ) * I)) = 1 by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num]
  ring

lemma Qs_eq_qh0 {n : ℕ} (hn : 1 ≤ n) : Qs n = qh n 0 := by
  have h1 : Qhat n 0 = (Qs n : ℂ) := by
    unfold Qhat Qs; push_cast; refine Finset.sum_congr rfl fun r _ => by simp
  have h2 := Qhat_qh hn 0
  rw [h1] at h2; exact_mod_cast h2

end

section

noncomputable def Af (φ : ℝ) : ℝ := 1 + 2 * Real.cos φ

lemma sqrt3_bounds : 1.7 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.8 := by
  constructor
  · rw [show (1.7:ℝ) = Real.sqrt (1.7^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (1.8:ℝ) = Real.sqrt (1.8^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma cos_q0 {φ : ℝ} (hφ : |φ| ≤ Real.pi/6) : Real.sqrt 3 / 2 ≤ Real.cos φ := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_six]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hφ

lemma cos_mid {θ : ℝ} (h1 : Real.pi/2 ≤ θ) (h2 : θ ≤ 5*Real.pi/6) :
    -(Real.sqrt 3 / 2) ≤ Real.cos θ ∧ Real.cos θ ≤ 0 := by
  constructor
  · have : Real.cos (5*Real.pi/6) = -(Real.sqrt 3 / 2) := by
      rw [show 5*Real.pi/6 = Real.pi - Real.pi/6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
    rw [← this]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h2
  · rw [← Real.cos_pi_div_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1

lemma cos_q1 {φ : ℝ} (hφ : |φ| ≤ Real.pi/6) :
    -(Real.sqrt 3 / 2) ≤ Real.cos (φ + 2*Real.pi/3) ∧ Real.cos (φ + 2*Real.pi/3) ≤ 0 := by
  have := abs_le.1 hφ
  exact cos_mid (by linarith) (by linarith)

lemma cos_q2 {φ : ℝ} (hφ : |φ| ≤ Real.pi/6) :
    -(Real.sqrt 3 / 2) ≤ Real.cos (φ + 4*Real.pi/3) ∧ Real.cos (φ + 4*Real.pi/3) ≤ 0 := by
  have := abs_le.1 hφ
  have e : Real.cos (φ + 4*Real.pi/3) = Real.cos (2*Real.pi/3 - φ) := by
    rw [← Real.cos_neg, show -(φ + 4*Real.pi/3) = (2*Real.pi/3 - φ) - 2*Real.pi by ring,
      Real.cos_sub_two_pi]
  rw [e]; exact cos_mid (by linarith) (by linarith)

lemma Af_ge {φ : ℝ} (hφ : |φ| ≤ Real.pi/6) : 1 + Real.sqrt 3 ≤ Af φ := by
  unfold Af; have := cos_q0 hφ; linarith

lemma Bq_side {θ : ℝ} {h : ℕ} (hc : -(Real.sqrt 3 / 2) ≤ Real.cos θ ∧ Real.cos θ ≤ 0) :
    |Bq θ h| ≤ (1 + (1 + Real.sqrt 3)^h) / 2 := by
  obtain ⟨c1, c2⟩ := hc
  have s := sqrt3_bounds
  have a1 : |1 + 2 * Real.cos θ| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have a2 : |2 * Real.cos θ - 1| ≤ 1 + Real.sqrt 3 := abs_le.2 ⟨by linarith, by linarith⟩
  unfold Bq
  rw [abs_div, abs_two, div_le_div_iff_of_pos_right two_pos]
  calc |(1 + 2 * Real.cos θ)^h - (2 * Real.cos θ - 1)^h|
      ≤ |(1 + 2 * Real.cos θ)^h| + |(2 * Real.cos θ - 1)^h| := abs_sub _ _
    _ ≤ 1 + (1 + Real.sqrt 3)^h := by
        rw [abs_pow, abs_pow]
        exact add_le_add (pow_le_one₀ (abs_nonneg _) a1) (pow_le_pow_left₀ (abs_nonneg _) a2 h)

lemma Bq_main {φ : ℝ} {h : ℕ} (hφ : |φ| ≤ Real.pi/6) :
    (Af φ ^ h - 1) / 2 ≤ Bq φ h ∧ Bq φ h ≤ Af φ ^ h / 2 := by
  have c0 := cos_q0 hφ
  have s := sqrt3_bounds
  have c1 := Real.cos_le_one φ
  have b0 : 0 ≤ 2 * Real.cos φ - 1 := by linarith
  have b1 : 2 * Real.cos φ - 1 ≤ 1 := by linarith
  unfold Bq Af
  constructor
  · have : (2 * Real.cos φ - 1)^h ≤ 1 := pow_le_one₀ b0 b1
    linarith
  · have : 0 ≤ (2 * Real.cos φ - 1)^h := pow_nonneg b0 h
    linarith

lemma Fr_abs_le {φ : ℝ} {h : ℕ} (hφ : |φ| ≤ Real.pi/6) : |Fr φ h| ≤ Af φ ^ h := by
  have m := Bq_main (h := h) hφ
  have s1 := Bq_side (h := h) (cos_q1 hφ)
  have s2 := Bq_side (h := h) (cos_q2 hφ)
  have hA := Af_ge hφ
  have hs := sqrt3_bounds
  have p1 : (1 + Real.sqrt 3)^h ≤ Af φ ^ h := pow_le_pow_left₀ (by linarith) hA h
  have p2 : 1 ≤ Af φ ^ h := one_le_pow₀ (by linarith)
  unfold Fr
  rw [abs_le] at s1 s2 ⊢
  constructor <;> nlinarith [m.1, m.2, s1.1, s1.2, s2.1, s2.2]

lemma Fr_ge {φ : ℝ} {h : ℕ} (hφ : |φ| ≤ Real.pi/6) :
    (Af φ ^ h - 3 - 2 * (1 + Real.sqrt 3)^h) / 6 ≤ Fr φ h := by
  have m := Bq_main (h := h) hφ
  have s1 := abs_le.1 (Bq_side (h := h) (cos_q1 hφ))
  have s2 := abs_le.1 (Bq_side (h := h) (cos_q2 hφ))
  unfold Fr; linarith [m.1, s1.1, s2.1]

end

section
open Complex

lemma Qhat_period {n : ℕ} (hn : 1 ≤ n) (j t : ℤ) : Qhat n (j + 2*n*t) = Qhat n j := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  unfold Qhat
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [← exp_period (Real.pi * j * r.val / n) (t * r.val)]
  congr 3; push_cast; field_simp

lemma qh_period {n : ℕ} (hn : 1 ≤ n) (j t : ℤ) : qh n (j + 2*n*t) = qh n j := by
  have := Qhat_period hn j t
  rw [Qhat_qh hn, Qhat_qh hn] at this
  exact_mod_cast this

def rep (n : ℕ) (j : Fin (2*n)) : ℤ := if j.val ≤ n then j.val else (j.val : ℤ) - 2*n

lemma rep_abs (n : ℕ) (j : Fin (2*n)) : |rep n j| ≤ n := by
  have := j.isLt; unfold rep; split_ifs with h <;> rw [abs_le] <;> constructor <;> omega

lemma qh_rep {n : ℕ} (hn : 1 ≤ n) (j : Fin (2*n)) : qh n j.val = qh n (rep n j) := by
  unfold rep; split_ifs
  · rfl
  · rw [← qh_period hn ((j.val : ℤ) - 2*n) 1]; ring_nf

lemma rep_sum_ge {n m : ℕ} (hn : 1 ≤ n) (J : Fin m → Fin (2*n)) (hJ : good n m J) :
    (n : ℤ) ≤ ∑ i, |rep n (J i)| := by
  obtain ⟨u, hu⟩ := hJ
  have hdiff : ∀ i, (2*n : ℤ) ∣ (J i).val - rep n (J i) := by
    intro i; unfold rep; split_ifs
    · simp
    · exact ⟨1, by ring⟩
  have hs : (2*n : ℤ) ∣ n - ∑ i, rep n (J i) := by
    have : (n : ℤ) - ∑ i, rep n (J i) = (n - ∑ i, ((J i).val : ℤ)) + ∑ i, (((J i).val : ℤ) - rep n (J i)) := by
      rw [Finset.sum_sub_distrib]; push_cast; ring
    rw [this]; exact dvd_add ⟨u, by push_cast at hu ⊢; linarith⟩ (Finset.dvd_sum fun i _ => hdiff i)
  obtain ⟨v, hv⟩ := hs
  have habs : |∑ i, rep n (J i)| ≤ ∑ i, |rep n (J i)| := Finset.abs_sum_le_sum_abs _ _
  have : (n : ℤ) ≤ |∑ i, rep n (J i)| := by
    rw [show (∑ i, rep n (J i)) = n - 2*n*v by linarith]
    have hn0 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    rcases le_or_gt v 0 with hv0 | hv0
    · rw [abs_of_pos (by nlinarith)]; nlinarith
    · rw [abs_of_neg (by nlinarith)]; nlinarith
  linarith

lemma Af_even (x : ℝ) : Af |x| = Af x := by unfold Af; rw [Real.cos_abs]

lemma Af_pos {x : ℝ} (hx : |x| ≤ Real.pi/6) : 0 < Af x := by
  have := Af_ge hx; have := sqrt3_bounds; linarith

lemma logAf_concave : ConcaveOn ℝ (Set.Icc 0 (Real.pi/6)) (fun x => Real.log (Af x)) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hcos := (strictConcaveOn_cos_Icc.concaveOn).2
    (show x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩)
    (show y ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩)
    ha hb hab
  simp only [smul_eq_mul] at hcos ⊢
  have ax : |x| ≤ Real.pi/6 := abs_le.2 ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have ay : |y| ≤ Real.pi/6 := abs_le.2 ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  have hAx := Af_pos ax; have hAy := Af_pos ay
  have hAf : a * Af x + b * Af y ≤ Af (a * x + b * y) := by unfold Af; nlinarith
  have hlog := (strictConcaveOn_log_Ioi.concaveOn).2 (show Af x ∈ Set.Ioi 0 from hAx)
    (show Af y ∈ Set.Ioi 0 from hAy) ha hb hab
  simp only [smul_eq_mul] at hlog
  have hpos : 0 < a * Af x + b * Af y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab; subst hab; simpa using hAy
    · nlinarith
  exact hlog.trans (Real.log_le_log hpos hAf)

lemma prod_Af_le {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) (hx : ∀ i, x i ∈ Set.Icc 0 (Real.pi/6))
    (hs : Real.pi/6 ≤ ∑ i, x i) : ∏ i, Af (x i) ≤ Af (Real.pi / (6*m)) ^ m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hpos : ∀ i, 0 < Af (x i) := fun i => Af_pos (abs_le.2 ⟨by linarith [(hx i).1, Real.pi_pos], (hx i).2⟩)

  have J := logAf_concave.le_map_sum (t := Finset.univ) (w := fun _ => (1/m : ℝ)) (p := x)
    (fun _ _ => by positivity) (by simp; field_simp) (fun i _ => hx i)
  simp only [smul_eq_mul] at J
  set xb := ∑ i, (1/m : ℝ) * x i
  have hxb : xb = (∑ i, x i) / m := by simp only [xb]; rw [← Finset.mul_sum]; ring
  have hxb1 : Real.pi / (6*m) ≤ xb := by
    rw [hxb, show Real.pi / (6*m) = (Real.pi/6) / m by ring]; exact div_le_div_of_nonneg_right hs hm'.le
  have hxb2 : xb ≤ Real.pi/6 := by
    rw [hxb, div_le_iff₀ hm']
    calc ∑ i, x i ≤ ∑ _i : Fin m, Real.pi/6 := Finset.sum_le_sum fun i _ => (hx i).2
      _ = Real.pi/6 * m := by simp; ring
  have hxb0 : 0 ≤ xb := le_trans (by positivity) hxb1
  have hAxb : 0 < Af xb := Af_pos (abs_le.2 ⟨by linarith [Real.pi_pos], hxb2⟩)

  have h1 : ∏ i, Af (x i) ≤ Af xb ^ m := by
    rw [← Real.log_le_log_iff (Finset.prod_pos fun i _ => hpos i) (pow_pos hAxb m),
      Real.log_prod (fun i _ => (hpos i).ne'), Real.log_pow]
    have : (∑ i, (1/m : ℝ) * Real.log (Af (x i))) = (∑ i, Real.log (Af (x i))) / m := by
      rw [← Finset.mul_sum]; ring
    rw [this, div_le_iff₀ hm'] at J
    linarith

  have h2 : Af xb ≤ Af (Real.pi / (6*m)) := by
    unfold Af
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hxb1
    linarith
  exact h1.trans (pow_le_pow_left₀ hAxb.le h2 m)

end

section

lemma phi_abs {n : ℕ} (hn : 1 ≤ n) (r : ℝ) : |Real.pi * r / (6*n)| = Real.pi * |r| / (6*n) := by
  have h6 : (0:ℝ) < 6*n := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                              linarith
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos h6]

lemma phi_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : |r| ≤ n) : Real.pi * |r| / (6*n) ≤ Real.pi/6 := by
  have h6 : (0:ℝ) < 6*n := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                              linarith
  rw [div_le_iff₀ h6]; nlinarith [Real.pi_pos]

lemma rep_abs_real (n : ℕ) (j : Fin (2*n)) : |(rep n j : ℝ)| ≤ n := by
  have := rep_abs n j
  rw [← Int.cast_abs]; exact_mod_cast this

lemma qh_le {n : ℕ} (hn : 1 ≤ n) (j : Fin (2*n)) :
    qh n j.val ≤ Af (Real.pi * |(rep n j : ℝ)| / (6*n)) ^ (6*n) := by
  rw [qh_rep hn, qh_eq]
  have hb : |Real.pi * (rep n j : ℝ) / (6*n)| ≤ Real.pi/6 := by
    rw [phi_abs hn]; exact phi_le hn (rep_abs_real n j)
  have h1 := Fr_abs_le (h := 3*n) hb
  have e : Af (Real.pi * |(rep n j : ℝ)| / (6*n)) = Af (Real.pi * (rep n j : ℝ) / (6*n)) := by
    rw [← phi_abs hn, Af_even]
  rw [e, show 6*n = 2*(3*n) by ring, pow_mul', ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma Astar_pos {m : ℕ} (hm : 1 ≤ m) : 0 < Af (Real.pi / (6*m)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  apply Af_pos
  rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_pos]

open Classical in
lemma Gsum_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Gsum n m ≤ (2*n : ℝ)^m * (Af (Real.pi / (6*m)) ^ m) ^ (6*n) := by
  have h6 : (0:ℝ) < 6*n := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                              linarith
  have bound : ∀ J : Fin m → Fin (2*n), (if good n m J then ∏ i, qh n (J i).val else 0) ≤
      (Af (Real.pi / (6*m)) ^ m) ^ (6*n) := by
    intro J
    split_ifs with hJ
    · set x : Fin m → ℝ := fun i => Real.pi * |(rep n (J i) : ℝ)| / (6*n)
      have hx : ∀ i, x i ∈ Set.Icc 0 (Real.pi/6) := fun i =>
        ⟨div_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg _)) h6.le, phi_le hn (rep_abs_real n (J i))⟩
      have hs : Real.pi/6 ≤ ∑ i, x i := by
        simp only [x]; rw [← Finset.sum_div, ← Finset.mul_sum, le_div_iff₀ h6]
        have : ((n:ℤ):ℝ) ≤ ((∑ i, |rep n (J i)| : ℤ) : ℝ) := by exact_mod_cast rep_sum_ge hn J hJ
        push_cast at this
        nlinarith [Real.pi_pos]
      calc ∏ i, qh n (J i).val ≤ ∏ i, Af (x i) ^ (6*n) :=
            Finset.prod_le_prod₀ (h0 := fun i _ => qh_nonneg _ _) (h1 := fun i _ => qh_le hn (J i))
        _ = (∏ i, Af (x i)) ^ (6*n) := Finset.prod_pow _ _ _
        _ ≤ _ := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ =>
            (Af_pos (abs_le.2 ⟨by linarith [(hx i).1, Real.pi_pos], (hx i).2⟩)).le)
            (prod_Af_le hm x hx hs) _
    · exact pow_nonneg (pow_nonneg (Astar_pos hm).le _) _
  unfold Gsum
  calc _ ≤ ∑ _J : Fin m → Fin (2*n), (Af (Real.pi / (6*m)) ^ m) ^ (6*n) :=
        Finset.sum_le_sum fun J _ => bound J
    _ = _ := by simp

lemma sqrt3_lt : Real.sqrt 3 < 1.7321 := by
  rw [show (1.7321:ℝ) = Real.sqrt (1.7321^2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma Af_pi8 {φ : ℝ} (hφ : |φ| ≤ Real.pi/8) : 2.84 ≤ Af φ := by
  have h2 : (1.41:ℝ) ≤ Real.sqrt 2 := by
    rw [show (1.41:ℝ) = Real.sqrt (1.41^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h3 : (1.84:ℝ) ≤ Real.sqrt (2 + Real.sqrt 2) := by
    rw [show (1.84:ℝ) = Real.sqrt (1.84^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hc : Real.cos (Real.pi/8) ≤ Real.cos φ := by
    rw [← Real.cos_abs φ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hφ
  rw [Real.cos_pi_div_eight] at hc
  unfold Af; linarith

lemma Fr_big {φ : ℝ} {h : ℕ} (hφ : |φ| ≤ Real.pi/8) (hh : 90 ≤ h) : Af φ ^ h / 12 ≤ Fr φ h := by
  have hφ6 : |φ| ≤ Real.pi/6 := by linarith [Real.pi_pos]
  have hA := Af_pi8 hφ
  have hs := sqrt3_lt
  have hs0 := sqrt3_bounds
  have hlow := Fr_ge (h := h) hφ6
  have hρ : 1 + Real.sqrt 3 ≤ 0.97 * Af φ := by linarith
  have p1 : (1 + Real.sqrt 3)^h ≤ (0.97:ℝ)^h * Af φ ^ h := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hρ h
  have p2 : (0.97:ℝ)^h ≤ 1/8 := by
    calc (0.97:ℝ)^h ≤ (0.97:ℝ)^90 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hh
      _ ≤ 1/8 := by norm_num
  have p3 : (36:ℝ) ≤ Af φ ^ h := by
    calc (36:ℝ) ≤ 2.84^4 := by norm_num
      _ ≤ Af φ ^ 4 := pow_le_pow_left₀ (by norm_num) hA 4
      _ ≤ Af φ ^ h := pow_le_pow_right₀ (by linarith) (by omega)
  have p4 : (1 + Real.sqrt 3)^h ≤ Af φ ^ h / 8 := by nlinarith [pow_nonneg (show (0:ℝ) ≤ Af φ by linarith) h]
  linarith

end

section

lemma count_lt (m r : ℕ) (hr : r ≤ m) : ∑ i : Fin m, (if i.val < r then 1 else 0 : ℕ) = r := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then 1 else 0) m, Finset.sum_boole]
  rw [show (Finset.range m).filter (· < r) = Finset.range r by ext x; simp; omega]
  simp

def Jstar (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) : Fin m → Fin (2*n) := fun i =>
  ⟨n/m + (if i.val < n % m then 1 else 0), by
    have : n/m ≤ n/2 := Nat.div_le_div_left hm (by norm_num)
    have : n/2 < n := Nat.div_lt_self (by omega) (by norm_num)
    split_ifs <;> omega⟩

lemma Jstar_sum (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) : ∑ i, (Jstar n m hn hm i).val = n := by
  simp only [Jstar, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [count_lt m (n % m) (Nat.mod_lt n (by omega)).le]
  exact Nat.div_add_mod n m

lemma Jstar_good (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) : good n m (Jstar n m hn hm) := by
  unfold good
  refine ⟨0, ?_⟩
  rw [Jstar_sum]; ring

lemma Jstar_close (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (i : Fin m) :
    |((Jstar n m hn hm i).val : ℝ) - n / m| ≤ 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have e : (m:ℝ) * ((n/m : ℕ) : ℝ) + ((n % m : ℕ) : ℝ) = n := by exact_mod_cast Nat.div_add_mod n m
  have r1 : ((n % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt n (by omega)
  have r0 : (0:ℝ) ≤ ((n % m : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq : (n : ℝ) / m = ((n/m : ℕ) : ℝ) + ((n % m : ℕ) : ℝ) / m := by
    field_simp; linarith
  have f0 : 0 ≤ ((n % m : ℕ) : ℝ) / m := div_nonneg r0 hm'.le
  have f1 : ((n % m : ℕ) : ℝ) / m < 1 := (div_lt_one hm').2 r1
  simp only [Jstar]
  rw [hq, abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

end

section

noncomputable def c0 : ℝ := (1 - Real.pi/6)^6 / 144

lemma c0_pos : 0 < c0 := by
  unfold c0; have := Real.pi_lt_four; have : 0 < 1 - Real.pi/6 := by linarith
  positivity

lemma Astar_ge {m : ℕ} (hm : 1 ≤ m) : 2 ≤ Af (Real.pi / (6*m)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have := Af_ge (show |Real.pi / (6*m)| ≤ Real.pi/6 by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos])
  have := sqrt3_bounds; linarith

lemma qh_Jstar {n m : ℕ} (hn : 30 ≤ n) (hm : 2 ≤ m) (i : Fin m) :
    Af (Real.pi / (6*m)) ^ (6*n) * c0 ≤ qh n (Jstar n m (by omega) hm i).val := by
  have hn' : (30:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos; have hpi4 := Real.pi_lt_four
  set J := ((Jstar n m (by omega) hm i).val : ℝ)
  have hJ := Jstar_close n m (by omega) hm i
  rw [abs_le] at hJ
  set φ := Real.pi * J / (6*n)
  set xs := Real.pi / (6*m)
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  have hφ0 : 0 ≤ φ := by positivity
  have h6n : (0:ℝ) < 6*n := by linarith
  have hdist : |φ - xs| ≤ Real.pi / (6*n) := by
    have : φ - xs = Real.pi * (J - n/m) / (6*n) := by simp only [φ, xs]; field_simp
    rw [this, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos h6n]
    apply div_le_div_of_nonneg_right _ h6n.le
    have h1 : |J - n/m| ≤ 1 := abs_le.2 hJ
    calc Real.pi * |J - n/m| ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left h1 hpi.le
      _ = Real.pi := mul_one _
  have hφ8 : |φ| ≤ Real.pi/8 := by
    rw [abs_of_nonneg hφ0]
    have hxs : xs ≤ Real.pi/12 := by
      simp only [xs]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hpn : Real.pi / (6*n) ≤ Real.pi / 180 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have := (abs_le.1 hdist).2
    linarith
  have hfr := Fr_big (h := 3*n) hφ8 (by omega)
  have hAφ : Af xs * (1 - Real.pi/(6*n)) ≤ Af φ := by
    have hc := abs_le.1 (Real.abs_cos_sub_cos_le φ xs)
    have hA2 := Astar_ge (show 1 ≤ m by omega)
    unfold Af at hA2 ⊢
    have h1 := (abs_le.1 hdist).1
    have h2 := (abs_le.1 hdist).2
    have hpn : 0 ≤ Real.pi / (6*n) := by positivity
    nlinarith
  have hb : 0 ≤ 1 - Real.pi/(6*n) := by
    have : Real.pi / (6*n) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have bern : 1 - Real.pi/6 ≤ (1 - Real.pi/(6*n))^n := by
    have := one_add_mul_le_pow (a := -(Real.pi/(6*n))) (by
      have : Real.pi / (6*n) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith) n
    rw [show (1:ℝ) + n * -(Real.pi/(6*n)) = 1 - Real.pi/6 by field_simp; ring,
      show (1:ℝ) + -(Real.pi/(6*n)) = 1 - Real.pi/(6*n) by ring] at this
    exact this
  have hAxs := (Astar_pos (show 1 ≤ m by omega)).le
  rw [qh_eq]
  have frpos : 0 ≤ Af φ ^ (3*n) / 12 := div_nonneg (pow_nonneg (by have := Af_pi8 hφ8; linarith) _) (by norm_num)
  calc Af xs ^ (6*n) * c0
      = Af xs ^ (6*n) * (1 - Real.pi/6)^6 / 144 := by unfold c0; ring
    _ ≤ Af xs ^ (6*n) * ((1 - Real.pi/(6*n))^n)^6 / 144 := by
        gcongr
        · have : 0 < 1 - Real.pi/6 := by linarith
          linarith
    _ = (Af xs * (1 - Real.pi/(6*n)))^(6*n) / 144 := by
        rw [mul_pow, ← pow_mul, mul_comm n 6]
    _ ≤ Af φ ^ (6*n) / 144 := by
        gcongr
    _ = (Af φ ^ (3*n) / 12)^2 := by ring
    _ ≤ (Fr φ (3*n))^2 := pow_le_pow_left₀ frpos hfr 2

open Classical in
lemma Gsum_ge {n m : ℕ} (hn : 30 ≤ n) (hm : 2 ≤ m) :
    (Af (Real.pi / (6*m)) ^ m) ^ (6*n) * c0 ^ m ≤ Gsum n m := by
  unfold Gsum
  have hterm := Finset.single_le_sum (f := fun J : Fin m → Fin (2*n) =>
      if good n m J then ∏ i, qh n (J i).val else 0)
    (fun J _ => by
      show 0 ≤ (if good n m J then ∏ i, qh n (J i).val else 0)
      split_ifs
      · exact Finset.prod_nonneg fun i _ => qh_nonneg _ _
      · exact le_refl _) (Finset.mem_univ (Jstar n m (by omega) hm))
  simp only [Jstar_good, if_true] at hterm
  refine le_trans ?_ hterm
  calc (Af (Real.pi / (6*m)) ^ m) ^ (6*n) * c0 ^ m
      = ∏ _i : Fin m, (Af (Real.pi / (6*m)) ^ (6*n) * c0) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul,
          mul_comm m]
    _ ≤ ∏ i, qh n (Jstar n m (by omega) hm i).val :=
        Finset.prod_le_prod₀ (fun i _ => mul_nonneg (pow_nonneg (Astar_pos (by omega)).le _) c0_pos.le)
          (fun i _ => qh_Jstar hn hm i)

lemma Qs_bounds {n : ℕ} (hn : 30 ≤ n) : (3:ℝ)^(6*n) / 144 ≤ Qs n ∧ Qs n ≤ 3^(6*n) := by
  have hn1 : 1 ≤ n := by omega
  rw [Qs_eq_qh0 hn1, qh_eq]
  simp only [Int.cast_zero, mul_zero, zero_div]
  have hA : Af 0 = 3 := by unfold Af; simp; norm_num
  have up := Fr_abs_le (h := 3*n) (φ := 0) (by simp; positivity)
  have lo := Fr_big (h := 3*n) (φ := 0) (by simp; positivity) (by omega)
  rw [hA] at up lo
  constructor
  · calc (3:ℝ)^(6*n) / 144 = (3^(3*n) / 12)^2 := by ring
      _ ≤ (Fr 0 (3*n))^2 := pow_le_pow_left₀ (by positivity) lo 2
  · calc (Fr 0 (3*n))^2 = |Fr 0 (3*n)|^2 := (sq_abs _).symm
      _ ≤ (3^(3*n))^2 := pow_le_pow_left₀ (abs_nonneg _) up 2
      _ = 3^(6*n) := by ring

end

section
open Filter Topology

lemma tend_inv : Tendsto (fun k : ℕ => (1:ℝ) / ((k+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine this.congr fun k => ?_
  push_cast; rfl

lemma tend_const {C : ℝ} (hC : 0 < C) :
    Tendsto (fun k : ℕ => C ^ ((1:ℝ) / ((k+1 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have := (Real.continuousAt_const_rpow hC.ne').tendsto.comp tend_inv
  simpa [Function.comp_def, Real.rpow_zero] using this

lemma tend_nat_cast : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

lemma tend_E : Tendsto (fun k : ℕ => (2 * ((k+1 : ℕ) : ℝ)) ^ ((1:ℝ) / ((k+1 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have h1 := tend_const (C := 2) (by norm_num)
  have h2 := tendsto_rpow_div.comp tend_nat_cast
  have := h1.mul h2
  rw [mul_one] at this
  refine this.congr fun k => ?_
  simp only [Function.comp_def]
  rw [Real.mul_rpow (by norm_num) (by positivity)]

end

section
open Filter Topology

lemma pow_rpow_comm' {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (y : ℝ) : (x^m)^y = (x^y)^m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]

lemma Tpow (A : ℝ) (m n : ℕ) : ((A/3)^(6*m))^n = (A^m)^(6*n) / ((3:ℝ)^(6*n))^m := by
  rw [← pow_mul, ← pow_mul, ← pow_mul, div_pow]; ring_nf

lemma rpow_T {X T : ℝ} (hX : 0 ≤ X) (hT : 0 ≤ T) {n : ℕ} (hn : n ≠ 0) :
    (X * T^n) ^ ((1:ℝ) / n) = X ^ ((1:ℝ) / n) * T := by
  rw [Real.mul_rpow hX (pow_nonneg hT n), one_div, Real.pow_rpow_inv_natCast hT hn]

lemma ratio_bounds (l : ℕ) {n : ℕ} (hn : 30 ≤ n) :
    ((1/(2*n:ℝ))^(l+2) * (2*n) * c0^(l+2)) * ((Af (Real.pi / (6*((l+2:ℕ):ℝ))) / 3)^(6*(l+2)))^n ≤
      ((Finset.univ.sup (Dw l n) : ℕ) : ℝ) / ((Finset.univ.sup (Tw l n) : ℕ) : ℝ) ∧
    ((Finset.univ.sup (Dw l n) : ℕ) : ℝ) / ((Finset.univ.sup (Tw l n) : ℕ) : ℝ) ≤
      ((2*n:ℝ) * (2*n)^(l+2) * 144^(l+2)) * ((Af (Real.pi / (6*((l+2:ℕ):ℝ))) / 3)^(6*(l+2)))^n := by
  have hn1 : 1 ≤ n := by omega
  have h2n : (0:ℝ) < 2*n := two_n_pos hn1
  set A := Af (Real.pi / (6*((l+2:ℕ):ℝ)))
  have hA0 : 0 < A := Astar_pos (by omega)
  obtain ⟨qs1, qs2⟩ := Qs_bounds hn
  have hQs : 0 < Qs n := lt_of_lt_of_le (by positivity) qs1
  have hG1 := Gsum_ge hn (show 2 ≤ l+2 by omega)
  have hG2 := Gsum_le hn1 (show 1 ≤ l+2 by omega)
  have hG0 : 0 ≤ Gsum n (l+2) := Gsum_nonneg _ _
  have hBD := bestDelta_val (l := l) hn1
  obtain ⟨bt1, bt2⟩ := bestTotal_bounds (l := l) hn1
  have hBTpos : 0 < ((Finset.univ.sup (Tw l n) : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) bt1
  have hBD0 : 0 ≤ ((Finset.univ.sup (Dw l n) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hTn : ((A/3)^(6*(l+2)))^n = (A^(l+2))^(6*n) / ((3:ℝ)^(6*n))^(l+2) := Tpow A (l+2) n
  have hX : (0:ℝ) ≤ (1/(2*n:ℝ))^(l+2) * (2*n) := by positivity
  constructor
  · calc ((1/(2*n:ℝ))^(l+2) * (2*n) * c0^(l+2)) * ((A/3)^(6*(l+2)))^n
        = (1/(2*n:ℝ))^(l+2) * (2*n) * (((A^(l+2))^(6*n) * c0^(l+2)) / ((3:ℝ)^(6*n))^(l+2)) := by
          rw [hTn]; ring
      _ ≤ (1/(2*n:ℝ))^(l+2) * (2*n) * (Gsum n (l+2) / Qs n ^ (l+2)) := by
          apply mul_le_mul_of_nonneg_left _ hX
          exact div_le_div₀ hG0 hG1 (pow_pos hQs _) (pow_le_pow_left₀ hQs.le qs2 _)
      _ = ((Finset.univ.sup (Dw l n) : ℕ) : ℝ) / (3^(l+3) * Qs n ^ (l+2)) := by
          rw [hBD]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hBD0 hBTpos bt2
  · calc ((Finset.univ.sup (Dw l n) : ℕ) : ℝ) / ((Finset.univ.sup (Tw l n) : ℕ) : ℝ)
        ≤ ((Finset.univ.sup (Dw l n) : ℕ) : ℝ) / (3^(l+3) * (Qs n / (2*n))^(l+2)) :=
          div_le_div_of_nonneg_left hBD0 (by positivity) bt1
      _ = (2*n) * (Gsum n (l+2) / Qs n ^ (l+2)) := by
          rw [hBD, div_pow, div_pow, one_pow]; field_simp
      _ ≤ (2*n) * (((2*n : ℝ)^(l+2) * (A^(l+2))^(6*n)) / ((3:ℝ)^(6*n) / 144)^(l+2)) := by
          apply mul_le_mul_of_nonneg_left _ h2n.le
          exact div_le_div₀ (by positivity) hG2 (by positivity) (pow_le_pow_left₀ (by positivity) qs1 _)
      _ = ((2*n:ℝ) * (2*n)^(l+2) * 144^(l+2)) * ((A/3)^(6*(l+2)))^n := by
          rw [hTn, div_pow]; field_simp

theorem rate_tendsto' (l : ℕ) :
    Tendsto (rate l) atTop (𝓝 ((Af (Real.pi / (6*((l+2 : ℕ) : ℝ))) / 3)^(6*(l+2)))) := by
  set m := l+2
  set A := Af (Real.pi / (6*(m:ℝ)))
  set T := (A/3)^(6*m)
  have hA0 : 0 < A := Astar_pos (by omega)
  have hT : 0 ≤ T := by positivity
  set E := fun k : ℕ => (2 * ((k+1 : ℕ) : ℝ)) ^ ((1:ℝ) / ((k+1 : ℕ) : ℝ))
  have hE := tend_E
  set g := fun k : ℕ => (((1/(2*((k+1:ℕ):ℝ)))^m * (2*((k+1:ℕ):ℝ)) * c0^m) ^ ((1:ℝ) / ((k+1 : ℕ) : ℝ))) * T
  set hh := fun k : ℕ => ((2*((k+1:ℕ):ℝ) * (2*((k+1:ℕ):ℝ))^m * 144^m) ^ ((1:ℝ) / ((k+1 : ℕ) : ℝ))) * T
  have hg : Tendsto g atTop (𝓝 T) := by
    have key : ∀ k : ℕ, ((1/(2*((k+1:ℕ):ℝ)))^m * (2*((k+1:ℕ):ℝ)) * c0^m) ^ ((1:ℝ) / ((k+1 : ℕ) : ℝ)) =
        E k / (E k)^m * (c0^m) ^ ((1:ℝ) / ((k+1 : ℕ) : ℝ)) := by
      intro k
      have hp : (0:ℝ) < 2*((k+1:ℕ):ℝ) := by positivity
      rw [show (1/(2*((k+1:ℕ):ℝ)))^m * (2*((k+1:ℕ):ℝ)) * c0^m =
        (2*((k+1:ℕ):ℝ)) / (2*((k+1:ℕ):ℝ))^m * c0^m by rw [div_eq_mul_inv, one_mul, inv_pow]; ring]
      rw [Real.mul_rpow (by positivity) (pow_nonneg c0_pos.le _), Real.div_rpow hp.le (by positivity),
        pow_rpow_comm' hp.le]
    have : Tendsto (fun k => E k / (E k)^m * (c0^m) ^ ((1:ℝ) / ((k+1 : ℕ) : ℝ)) * T) atTop (𝓝 (1 / 1^m * 1 * T)) :=
      ((hE.div (hE.pow m) (by simp)).mul (tend_const (pow_pos c0_pos m))).mul tendsto_const_nhds
    simp only [one_pow, div_one, one_mul] at this
    exact this.congr fun k => by simp only [g, key]
  have hh' : Tendsto hh atTop (𝓝 T) := by
    have key : ∀ k : ℕ, (2*((k+1:ℕ):ℝ) * (2*((k+1:ℕ):ℝ))^m * 144^m) ^ ((1:ℝ) / ((k+1 : ℕ) : ℝ)) =
        E k * (E k)^m * ((144:ℝ)^m) ^ ((1:ℝ) / ((k+1 : ℕ) : ℝ)) := by
      intro k
      have hp : (0:ℝ) < 2*((k+1:ℕ):ℝ) := by positivity
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hp.le (by positivity),
        pow_rpow_comm' hp.le]
    have : Tendsto (fun k => E k * (E k)^m * ((144:ℝ)^m) ^ ((1:ℝ) / ((k+1 : ℕ) : ℝ)) * T) atTop (𝓝 (1 * 1^m * 1 * T)) :=
      ((hE.mul (hE.pow m)).mul (tend_const (by positivity))).mul tendsto_const_nhds
    simp only [one_pow, mul_one, one_mul] at this
    exact this.congr fun k => by simp only [hh, key]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh' ?_ ?_
  · refine eventually_atTop.2 ⟨29, fun k hk => ?_⟩
    obtain ⟨b1, -⟩ := ratio_bounds l (n := k+1) (by omega)
    rw [rate_eq]
    simp only [g]
    have hL : (0:ℝ) ≤ (1/(2*((k+1:ℕ):ℝ)))^(l+2) * (2*((k+1:ℕ):ℝ)) * c0^(l+2) :=
      mul_nonneg (by positivity) (pow_nonneg c0_pos.le _)
    rw [← rpow_T hL hT (by omega)]
    exact Real.rpow_le_rpow (mul_nonneg hL (pow_nonneg hT _)) b1 (by positivity)
  · refine eventually_atTop.2 ⟨29, fun k hk => ?_⟩
    obtain ⟨-, b2⟩ := ratio_bounds l (n := k+1) (by omega)
    rw [rate_eq]
    simp only [hh]
    have hU : (0:ℝ) ≤ 2*((k+1:ℕ):ℝ) * (2*((k+1:ℕ):ℝ))^(l+2) * 144^(l+2) := by positivity
    rw [← rpow_T hU hT (by omega)]
    exact Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) b2 (by positivity)

end

end PEqualNP.Outside.L_lib_2508

open PEqualNP.Outside.L_lib_2508 in
theorem PEqualNP.Outside.L_lib_2508 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ l : Nat,
  let m := l+2
  let rate := fun (k : Nat) =>
    let n := k+1
    let p := 2*n
    let h := 3*n
    let bottom := fun (i : Nat) => 1+i*(h+1)
    let mass := fun (word : Fin m → Fin p) (t : Fin p) =>
      let Y := bottom (m)
      let live := fun (x y : Nat) => ∀ i < m, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
      let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
      let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
        let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
        (∀ x ≤ 4, ∀ y ≤ Y,
          (¬ live x y → c x y = 0) ∧
          (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
            (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
        (∀ x ≤ 4, x ≠ 2 →
          let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
          let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
          c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
        (∀ i < m,
          let y := bottom i
          let rise :=
            (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
              step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
            (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
              step (c 1 (y+j)) (c 1 (y+j+1))))
          rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
      (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card
    let delta := fun (word : Fin m → Fin p) =>
      (∑ t : Fin p, ((-1 : Int)^t.val) * (mass word t : Int)).natAbs
    let total := fun (word : Fin m → Fin p) => ∑ t : Fin p, mass word t
    let words : Finset (Fin m → Fin p) := Finset.univ
    let bestDelta : Nat := words.sup delta
    let bestTotal : Nat := words.sup total
    Real.rpow ((bestDelta : ℝ) / (bestTotal : ℝ)) (1 / (n : ℝ))
  Filter.Tendsto rate Filter.atTop
    (nhds (((1 + 2 * Real.cos (Real.pi / (6 * (m : ℝ)))) / 3) ^ (6*m)))) := by
  intro l
  exact rate_tendsto' l
