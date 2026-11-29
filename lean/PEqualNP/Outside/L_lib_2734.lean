import Mathlib

namespace PEqualNP.Outside.L_lib_2734

section

namespace StripModel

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

abbrev X3 := Fin 3 × Fin 3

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

end StripModel

end

section

open Finset
namespace LadderWords

abbrev Color := Fin 3

abbrev Rung := Color × Color

def step (a b : Color) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1 else -1

def rungProper (r : Rung) : Prop := r.1 ≠ r.2

def consecutive (r s : Rung) : Prop := r.1 ≠ s.1 ∧ r.2 ≠ s.2

def potential (r : Rung) : ℤ := if step r.1 r.2 = 1 then 0 else -1

def pathProper (h : ℕ) (shaft : ℕ → Rung) : Prop :=
  (∀ j ≤ h, rungProper (shaft j)) ∧ (∀ j < h, consecutive (shaft j) (shaft (j+1)))

def innerSum (h : ℕ) (shaft : ℕ → Rung) : ℤ :=
  ∑ j ∈ range h, step (shaft j).2 (shaft (j+1)).2

lemma step_color : ∀ a b : Color, a ≠ b → step a b % 3 = ((b.val : ℤ) - a.val) % 3 := by
  decide +kernel

lemma potential_eq (r : Rung) : potential r = 0 ∨ potential r = -1 := by
  unfold potential
  split <;> simp

lemma innerSum_color {h : ℕ} {shaft : ℕ → Rung}
    (proper : ∀ j < h, consecutive (shaft j) (shaft (j+1))) :
    innerSum h shaft % 3 = (((shaft h).2.val:ℤ) - (shaft 0).2.val) % 3 := by
  induction h with
  | zero => simp [innerSum]
  | succ h ih =>
    have before := ih (fun j hj => proper j (by omega))
    unfold innerSum at before ⊢
    rw [sum_range_succ]
    have next := step_color _ _ (proper h (by omega)).2
    omega

def shiftColor (z : ℤ) (a : Color) : Color :=
  ⟨(((a.val:ℤ) + z) % 3).toNat, by omega⟩

def shiftRung (z : ℤ) (r : Rung) : Rung :=
  (shiftColor z r.1, shiftColor z r.2)

lemma sameColor_sameRung : ∀ r s : Rung, rungProper r → rungProper s →
    potential r = potential s → r.2 = s.2 → r = s := by
  unfold rungProper
  decide +kernel

def increment (move : Fin 3) : ℤ :=
  if move = 0 then 0 else if move = 1 then 1 else -1

def advance (r : Rung) (move : Fin 3) : Rung :=
  if move = 0 then r.swap else shiftRung (increment move) r

lemma advance_valid : ∀ (r : Rung) (m : Fin 3), rungProper r →
    rungProper (advance r m) ∧ consecutive r (advance r m) := by
  unfold rungProper consecutive
  decide +kernel

lemma advance_unique : ∀ r s : Rung, rungProper r → rungProper s → consecutive r s →
    ∃! m : Fin 3, advance r m = s := by
  unfold rungProper consecutive ExistsUnique
  decide +kernel

lemma advance_equations : ∀ (r : Rung) (m : Fin 3), rungProper r →
    step r.2 (advance r m).2 = increment m + (potential (advance r m) - potential r) ∧
    (potential (advance r m) - potential r) % 2 = (1 - increment m) % 2 := by
  unfold rungProper
  decide +kernel

def follow (moves : ℕ → Fin 3) (start : Rung) : ℕ → Rung
  | 0 => start
  | i+1 => advance (follow moves start i) (moves i)

lemma follow_rungs {moves : ℕ → Fin 3} {start : Rung} (good : rungProper start) (i : ℕ) :
    rungProper (follow moves start i) := by
  induction i with
  | zero => exact good
  | succ i ih => exact (advance_valid _ _ ih).1

lemma follow_proper (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    pathProper h (follow moves start) :=
  ⟨fun i _ => follow_rungs good i,
    fun i _ => (advance_valid _ _ (follow_rungs good i)).2⟩

def wordScore (moves : ℕ → Fin 3) (h : ℕ) : ℤ :=
  ∑ i ∈ range h, increment (moves i)

lemma follow_score (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    innerSum h (follow moves start) = wordScore moves h +
      (potential (follow moves start h) - potential start) := by
  induction h with
  | zero => simp [innerSum,wordScore,follow]
  | succ i ih =>
    have once := (advance_equations (follow moves start i) (moves i) (follow_rungs good i)).1
    change step (follow moves start i).2 (follow moves start (i+1)).2 =
      increment (moves i) + (potential (follow moves start (i+1)) - potential (follow moves start i)) at once
    unfold innerSum wordScore at *
    rw [sum_range_succ,sum_range_succ,ih,once]
    abel

lemma follow_orientation (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    (potential (follow moves start h) - potential start) % 2 = ((h:ℤ)-wordScore moves h) % 2 := by
  induction h with
  | zero => simp [follow,wordScore]
  | succ i ih =>
    have once := (advance_equations (follow moves start i) (moves i) (follow_rungs good i)).2
    change (potential (follow moves start (i+1)) - potential (follow moves start i)) % 2 =
      (1 - increment (moves i)) % 2 at once
    unfold wordScore at *
    rw [sum_range_succ]
    omega

def markedLow : Rung := (1,0)

def markedHigh : Rung := (0,1)

lemma markedLow_proper : rungProper markedLow := by unfold rungProper markedLow; decide

lemma markedHigh_proper : rungProper markedHigh := by unfold rungProper markedHigh; decide

lemma low_potential : potential markedLow = -1 := by decide

lemma high_potential : potential markedHigh = 0 := by decide

lemma over_three (n : ℕ) (moves : ℕ → Fin 3) :
    follow moves markedLow (3*n) = markedHigh ↔ wordScore moves (3*n) % 6 = (3*(n:ℤ)-3) % 6 := by
  have ori := follow_orientation moves markedLow_proper (3*n)
  have dis := follow_score moves markedLow_proper (3*n)
  have color := innerSum_color (follow_proper moves markedLow_proper (3*n)).2
  have good := follow_rungs (moves:=moves) markedLow_proper (3*n)
  have possible := potential_eq (follow moves markedLow (3*n))
  rw [low_potential] at ori dis
  change innerSum (3*n) (follow moves markedLow) % 3 =
    (((follow moves markedLow (3*n)).2.val:ℤ) - markedLow.2.val) % 3 at color
  rw [dis] at color
  have lowColor : markedLow.2.val = 0 := rfl
  have highColor : markedHigh.2.val = 1 := rfl
  rw [lowColor] at color
  constructor
  · intro same
    rw [same,high_potential] at ori color
    rw [highColor] at color
    omega
  · intro modSix
    have endPot : potential (follow moves markedLow (3*n)) = potential markedHigh := by
      rw [high_potential]
      omega
    have endColor : (follow moves markedLow (3*n)).2 = markedHigh.2 := by
      apply Fin.ext
      have small := (follow moves markedLow (3*n)).2.isLt
      rw [highColor]
      have endpoint := endPot.trans high_potential
      omega
    exact sameColor_sameRung _ _ good markedHigh_proper endPot endColor

def extendWord {h : ℕ} (moves : Fin h → Fin 3) (i : ℕ) : Fin 3 :=
  if hi : i<h then moves ⟨i,hi⟩ else 0

def readScore {h : ℕ} (moves : Fin h → Fin 3) : ℤ :=
  ∑ i : Fin h, increment (moves i)

lemma readScore_eq {h : ℕ} (moves : Fin h → Fin 3) :
    wordScore (extendWord moves) h = readScore moves := by
  unfold wordScore readScore
  rw [← Fin.sum_univ_eq_sum_range (fun j => increment (extendWord moves j))]
  apply sum_congr rfl
  intro i _
  simp [extendWord,i.isLt]

abbrev rungPath (h : ℕ) := Fin (h+1) → Rung

def track {h : ℕ} (moves : Fin h → Fin 3) : rungPath h :=
  fun j => follow (extendWord moves) markedLow j.val

structure fixedEnds (h : ℕ) (v : rungPath h) : Prop where
  good : ∀ i, rungProper (v i)
  steps : ∀ i : Fin h, consecutive (v i.castSucc) (v i.succ)
  beginAt : v 0 = markedLow
  endAt : v (Fin.last h) = markedHigh

def filteredWord (n : ℕ) (moves : Fin (3*n) → Fin 3) : Prop :=
  readScore moves % 6 = (3*(n:ℤ)-3) % 6

lemma track_good {n : ℕ} {moves : Fin (3*n) → Fin 3} (ok : filteredWord n moves) :
    fixedEnds (3*n) (track moves) := by
  constructor
  · intro i
    exact follow_rungs markedLow_proper i.val
  · intro i
    exact (advance_valid _ _ (follow_rungs markedLow_proper i.val)).2
  · rfl
  · apply (over_three n (extendWord moves)).mpr
    rw [readScore_eq]
    exact ok

lemma matching_move {h : ℕ} {v : rungPath h} (valid : fixedEnds h v) (i : Fin h) :
    ∃! m : Fin 3, advance (v i.castSucc) m = v i.succ :=
  advance_unique _ _ (valid.good _) (valid.good _) (valid.steps i)

noncomputable def decodeTrack {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) (i : Fin h) : Fin 3 :=
  Classical.choose (matching_move valid i)

lemma decodeTrack_step {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) (i : Fin h) :
    advance (v i.castSucc) (decodeTrack v valid i) = v i.succ :=
  (Classical.choose_spec (matching_move valid i)).1

lemma track_decode {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) :
    track (decodeTrack v valid) = v := by
  have align (j : ℕ) (inside : j ≤ h) :
      follow (extendWord (decodeTrack v valid)) markedLow j = v ⟨j, by omega⟩ := by
    induction j with
    | zero => exact valid.beginAt.symm
    | succ j ih =>
      let i : Fin h := ⟨j,by omega⟩
      change advance (follow (extendWord (decodeTrack v valid)) markedLow j)
        (extendWord (decodeTrack v valid) j) = v i.succ
      rw [ih (by omega)]
      change advance (v i.castSucc) (extendWord (decodeTrack v valid) j) = v i.succ
      have moves : extendWord (decodeTrack v valid) j = decodeTrack v valid i := by
        have ji : j < h := i.isLt
        simp [extendWord,ji,i]
      rw [moves]
      exact decodeTrack_step v valid i
  funext j
  exact align j.val (by have := j.isLt; omega)

lemma decode_filtered {n : ℕ} (v : rungPath (3*n)) (valid : fixedEnds (3*n) v) :
    filteredWord n (decodeTrack v valid) := by
  have right := congrFun (track_decode v valid) (Fin.last (3*n))
  rw [valid.endAt] at right
  have shape := (over_three n (extendWord (decodeTrack v valid))).mp right
  rw [readScore_eq] at shape
  exact shape

noncomputable def ladderWordsEquiv (n : ℕ) :
    {moves : Fin (3*n) → Fin 3 // filteredWord n moves} ≃
    {path : rungPath (3*n) // fixedEnds (3*n) path} where
  toFun w := ⟨track w.val,track_good w.property⟩
  invFun v := ⟨decodeTrack v.val v.property,decode_filtered v.val v.property⟩
  left_inv := by
    intro w
    apply Subtype.ext
    funext i
    have identifies : advance (track w.val i.castSucc) (w.val i) = track w.val i.succ := by
      change advance (follow (extendWord w.val) markedLow i.val) (w.val i) =
        advance (follow (extendWord w.val) markedLow i.val) (extendWord w.val i.val)
      simp [extendWord,i.isLt]
    exact ((Classical.choose_spec (matching_move (track_good w.property) i)).2 _ identifies).symm
  right_inv := by
    intro p
    apply Subtype.ext
    exact track_decode p.val p.property

end LadderWords

end

section

open Finset Module
namespace Menu

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]

def Free (a : ι → τ → ℝ) (J : Finset ι) : Prop :=
  ∀ y : ι → ℝ, ∃ x : τ → ℝ, (∑ t, x t) = 0 ∧ ∀ i ∈ J, ∑ t, x t * a i t = y i

noncomputable def worst (a : ι → τ → ℝ) (r : ℕ) : ℕ := by
  classical
  exact ((univ : Finset ι).powerset.filter (fun I => ∀ J ∈ I.powerset,
    J.card = r+1 → ¬ Free a J)).sup card

def inside (support : ι → Finset τ) (T : Finset τ) := univ.filter (fun i => support i ⊆ T)

def prediction (support : ι → Finset τ) (r : ℕ) : ℕ :=
  min (Fintype.card ι) (((univ : Finset τ).powerset.filter (fun T => T.card ≤ r)).sup
    (fun T => (inside support T).card + (r-T.card)))

theorem free_cover {a : ι → τ → ℝ} (J : Finset ι) (T : Finset τ) (E : Finset ι)
    (cov : ∀ i ∈ J, i ∉ E → ∀ t ∉ T, a i t = 0) (free : Free a J) :
    J.card ≤ T.card+E.card := by
  classical
  let F : ((↥T → ℝ) × (↥E → ℝ)) →ₗ[ℝ] (↥J → ℝ) := {
    toFun := fun z i => if hi : i.val ∈ E then z.2 ⟨i.val,hi⟩ else ∑ t : ↥T, z.1 t * a i.val t.val
    map_add' := by
      intro x y; ext i
      by_cases h : i.val ∈ E
      · simp [h]
      · simp [h,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro c x; ext i
      by_cases h : i.val ∈ E
      · simp [h]
      · simp [h,Finset.mul_sum,mul_assoc] }
  have sur : Function.Surjective F := by
    intro y
    let z (i : ι) : ℝ := if hi : i ∈ J then y ⟨i,hi⟩ else 0
    obtain ⟨x,_,hx⟩ := free z
    refine ⟨(fun t => x t.val,fun i => z i.val),?_⟩
    funext i
    change (if hi : i.val ∈ E then z i.val else ∑ t : ↥T, x t.val * a i.val t.val) = y i
    have hz : z i.val = y i := by simp [z,i.property]
    split
    · exact hz
    · rename_i hi
      have he : ∑ t ∈ T, x t * a i.val t = ∑ t, x t * a i.val t :=
        Finset.sum_subset (subset_univ T) (fun t _ ht => by rw [cov _ i.property hi t ht,mul_zero])
      rw [Finset.sum_coe_sort T (fun t => x t * a i.val t),he,hx _ i.property,hz]
  have hdim := LinearMap.finrank_le_finrank_of_surjective (f:=F) sur
  simpa only [Module.finrank_pi,Module.finrank_self,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one,Fintype.card_coe,Module.finrank_prod] using hdim

theorem universal_lower (support : ι → Finset τ) (a : ι → τ → ℝ)
    (hzero : ∀ i t, t ∉ support i → a i t = 0) (r : ℕ) :
    prediction support r ≤ worst a r := by
  classical
  let options := (univ : Finset τ).powerset.filter (fun T => T.card ≤ r)
  let score (T : Finset τ) := (inside support T).card+(r-T.card)
  have hopt : options.Nonempty := ⟨∅,by simp [options]⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image options score hopt
  have top : options.sup score = score T := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hT)
  have htr : T.card ≤ r := (Finset.mem_filter.mp hT).2
  change min _ (options.sup score) ≤ _
  rw [top]
  let B := inside support T
  let count := min (Fintype.card ι) (score T)
  have bcnt : B.card ≤ count := le_min (card_le_univ _) (by dsimp [score,B]; omega)
  have hun := Finset.card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ] at hun
  obtain ⟨E,hE,he⟩ := exists_subset_card_eq
    (show count-B.card ≤ (univ \ B).card by have h := min_le_left (Fintype.card ι) (score T); omega)
  let I := B ∪ E
  have sep : Disjoint B E := by
    exact disjoint_left.mpr (fun z hB hz => (mem_sdiff.mp (hE hz)).2 hB)
  have cI : I.card = count := by rw [show I.card = B.card+E.card from card_union_of_disjoint sep,he]; omega
  rw [← show count = min (Fintype.card ι) (score T) from rfl,← cI]
  apply Finset.le_sup (f:=Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (subset_univ _), ?_⟩
  intro J hJI hJ free
  have hh := free_cover J T E (a:=a) (fun i hi hE' t ht => by
    have hb : i ∈ B := (mem_union.mp (Finset.mem_powerset.mp hJI hi)).resolve_right hE'
    have hs : support i ⊆ T := (Finset.mem_filter.mp hb).2
    exact hzero i t (fun h => ht (hs h))) free
  have hcount : count ≤ B.card + (r-T.card) := min_le_right _ _
  omega

end Menu

end

section

open Finset
namespace Menu

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]

def Matched (support : ι → Finset τ) (J : Finset ι) := ∃ f : ↥J ↪ τ, ∀ i, f i ∈ support i.val

theorem matched_subset (support : ι → Finset τ) (I : Finset ι) (r : ℕ)
    (hi : prediction support r < I.card) :
    ∃ J ⊆ I, J.card = r+1 ∧ Matched support J := by
  classical
  let options := (univ : Finset τ).powerset.filter (fun T => T.card ≤ r)
  let score (T : Finset τ) := (inside support T).card+(r-T.card)
  have above : options.sup score < I.card := by
    change min _ (options.sup score) < _ at hi
    exact (min_lt_iff.mp hi).resolve_left (not_lt.mpr (card_le_univ I))
  have bound (T : Finset τ) (ht : T.card ≤ r) : (inside support T).card + (r-T.card) < I.card :=
    (Finset.le_sup (f:=score) (show T ∈ options by simpa [options] using ht)).trans_lt above
  have hr : r < I.card := by have h := bound ∅ (by simp); simp only [card_empty,Nat.sub_zero] at h; omega
  let d := I.card-(r+1)
  let A (i : ↥I) := (support i.val).disjSum (univ : Finset (Fin d))
  have hall (S : Finset ↥I) : S.card ≤ (S.biUnion A).card := by
    by_cases hs : S.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
    let T := S.biUnion (fun i => support i.val)
    have eq : S.biUnion A = T.disjSum (univ : Finset (Fin d)) := by
      ext x
      obtain ⟨i,hi⟩ := hs
      rcases x with t | j
      · simp only [A,T,mem_biUnion,inl_mem_disjSum]
      · simp only [A,mem_biUnion,inr_mem_disjSum,mem_univ,true_iff,iff_true,and_true]
        exact ⟨i,hi⟩
    rw [eq,card_disjSum,card_univ,Fintype.card_fin]
    have sub : S.image Subtype.val ⊆ inside support T := by
      rintro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      apply mem_filter.mpr
      exact ⟨mem_univ _,fun t ht => mem_biUnion.mpr ⟨j,hj,ht⟩⟩
    have cardS := card_le_card sub
    rw [card_image_of_injective _ Subtype.val_injective] at cardS
    have hSI : S.card ≤ I.card := (card_le_univ _).trans_eq (Fintype.card_coe _)
    by_cases ht : T.card ≤ r
    · have hh := bound T ht
      dsimp [d]; omega
    · dsimp [d]; omega
  obtain ⟨v,hv,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  let offsets := (univ : Finset ↥I).filter (fun i => (v i).isLeft)
  let dummies := (univ : Finset ↥I).filter (fun i => ¬(v i).isLeft)
  have cd : dummies.card ≤ d := by
    let f (i : ↥dummies) : Fin d := (v i.val).getRight (by
      have h := (mem_filter.mp i.property).2
      cases e : v i.val <;> simp_all)
    have eq (i : ↥dummies) : Sum.inr (f i) = v i.val := by
      exact Sum.inr_getRight _ _
    have inj : Function.Injective f := by
      intro i j he
      apply Subtype.ext
      apply hv
      rw [←eq i,←eq j,he]
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f inj
  have ce : offsets.card + dummies.card = I.card := by
    simpa only [offsets,dummies,card_univ,Fintype.card_coe] using
      (Finset.card_filter_add_card_filter_not (s:=(univ : Finset ↥I)) (fun i => (v i).isLeft))
  obtain ⟨G,hG,cG⟩ := exists_subset_card_eq (show r+1 ≤ offsets.card by dsimp [d] at cd; omega)
  let J := G.map (Function.Embedding.subtype _)
  have back (j : ↥J) : ∃ i ∈ G, i.val = j.val := Finset.mem_map.mp j.property
  choose b hb he using back
  have bleft (j : ↥J) : (v (b j)).isLeft := (mem_filter.mp (hG (hb j))).2
  let f (j : ↥J) := (v (b j)).getLeft (bleft j)
  have val (j : ↥J) : Sum.inl (f j) = v (b j) := by
    exact Sum.inl_getLeft _ _
  have inj : Function.Injective f := by
    intro i j hij
    have hh : b i = b j := hv (by rw [← val i,← val j,hij])
    exact Subtype.ext ((he i).symm.trans ((congrArg Subtype.val hh).trans (he j)))
  refine ⟨J,?_,by simpa [J] using cG, ⟨f,inj⟩,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact i.property
  · intro j
    have hm := mem (b j)
    rw [← val] at hm
    have h := Finset.inl_mem_disjSum.mp hm
    change f j ∈ support j.val
    simpa only [he j] using h

theorem upper_of_match (support : ι → Finset τ) (a : ι → τ → ℝ) (r : ℕ)
    (good : ∀ J, J.card = r+1 → Matched support J → Free a J) :
    worst a r ≤ prediction support r := by
  classical
  apply Finset.sup_le
  intro I hI
  by_contra! high
  obtain ⟨J,hJI,cJ,mJ⟩ := matched_subset support I r high
  exact (mem_filter.mp hI).2 J (mem_powerset.mpr hJI) cJ (good J cJ mJ)

end Menu

end

section

open Finset
namespace Menu
open StripModel

theorem strict_height {n : ℕ} (g : Lad (3*n)) (hg : IsLad (3*n) g) :
    -(3*(n:ℤ)) < hgt (3*n) g ∧ hgt (3*n) g < 3*(n:ℤ) := by
  have lb : (∑ _ : Fin (3*n), (-1:ℤ)) ≤ hgt (3*n) g := by
    apply Finset.sum_le_sum
    intro i _
    dsimp [step]
    split <;> omega
  have ub : hgt (3*n) g ≤ ∑ _ : Fin (3*n), (1:ℤ) := by
    apply Finset.sum_le_sum
    intro i _
    dsimp [step]
    split <;> omega
  simp at lb ub
  have dv := lad_hgt_mod hg
  push_cast at dv
  omega

theorem Q_vanish (n : ℕ) (hn : 1 ≤ n) : Q n n = 0 := by
  classical
  unfold Q
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ hp
  obtain ⟨ab,he⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp ab
  have x := strict_height a (Finset.mem_filter.mp ha).2
  have y := strict_height b (Finset.mem_filter.mp hb).2
  let d := hgt (3*n) b - hgt (3*n) a
  change d % (12*(n:ℤ)) = (6*(n:ℤ)) % (12*(n:ℤ)) at he
  have hmod : (d+6*(n:ℤ)) % (12*(n:ℤ)) = 0 := by
    rw [Int.add_emod,he,← Int.add_emod]
    rw [show 6*(n:ℤ)+6*n = 12*n by ring,Int.emod_self]
  have pos : 0 < d+6*(n:ℤ) := by dsimp [d]; omega
  have lt : d+6*(n:ℤ) < 12*(n:ℤ) := by dsimp [d]; omega
  rw [Int.emod_eq_of_lt pos.le lt] at hmod
  omega

theorem mass_vanish (l n : ℕ) (hn : 1 ≤ n) (w : Fin (l+2) → Fin (2*n)) (i : Fin (l+2)) :
    mass l n w (w i) = 0 := by
  classical
  rw [mass_eq _ _ hn,mul_eq_zero]
  right
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simpa using Q_vanish n hn

end Menu

end

section

namespace Menu

theorem filter_eq_any {α : Type*} {s : Finset α} {p q : α → Prop}
    {d : DecidablePred p} {e : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    @Finset.filter _ p d s = @Finset.filter _ q e s := by
  have same : p = q := funext fun x => propext (h x)
  subst q
  have eq : d = e := Subsingleton.elim _ _
  subst e
  rfl

set_option maxHeartbeats 1600000 in
theorem lower_actual : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k slots : Nat,
  let n := k+1
  let p := 2*n
  ∀ names : Fin slots → Finset (Fin p), (∀ i, 3 ≤ (names i).card) →
  ∀ length : Nat,
    let m := length+2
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
    let readOut := fun (w : Fin m → Fin p) (x : Fin p → ℝ) =>
      ∑ t : Fin p, x t * (mass w t : ℝ)
    let used := fun (w : Fin m → Fin p) => Finset.univ.image w
    let worst := fun (word : Fin slots → Fin m → Fin p) (r : Nat) =>
      let free := fun (J : Finset (Fin slots)) =>
        ∀ y : Fin slots → ℝ, ∃ x : Fin p → ℝ, (∑ t, x t) = 0 ∧
          ∀ i ∈ J, readOut (word i) x = y i
      let low := fun (I : Finset (Fin slots)) => ∀ J ∈ I.powerset, J.card = r+1 → ¬ free J
      (((Finset.univ : Finset (Fin slots)).powerset).filter low).sup Finset.card
    let pred := fun (r : Nat) =>
      min slots (((((Finset.univ : Finset (Fin p)).powerset).filter (fun T => T.card ≤ r))).sup
        (fun T => ((Finset.univ : Finset (Fin slots)).filter (fun i =>
          ((Finset.univ : Finset (Fin p)) \ names i) ⊆ T)).card + (r - T.card)))
    let fits := fun (word : Fin slots → Fin m → Fin p) =>
      Function.Injective word ∧ ∀ i, used (word i) = names i
    ∀ word, fits word → ∀ r < p-1, pred r ≤ worst word r) := by
  classical
  dsimp only
  intro k slots names _ length word fits r _
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let support (i : Fin slots) := Finset.univ \ names i
  let rows (i : Fin slots) (t : Fin (2*(k+1))) : ℝ := StripModel.mass length (k+1) (word i) t
  have zero (i : Fin slots) (t : Fin (2*(k+1))) (ht : t ∉ support i) : rows i t = 0 := by
    have hm : t ∈ names i := by simpa [support] using ht
    rw [← fits.2 i] at hm
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    simp [rows,mass_vanish length (k+1) (Nat.succ_pos k) (word i) j]
  have h := universal_lower support rows zero r
  simp only [prediction,inside,worst,Free,Fintype.card_fin] at h
  convert! h using 1
  · congr! 6 <;> try apply Subsingleton.elim
  · apply congrArg (fun s : Finset (Finset (Fin slots)) => s.sup Finset.card)
    apply filter_eq_any
    intro I
    rfl

end Menu

end

section

open Finset
namespace Menu

def minor {α β : Type*} (A : α → β → ℤ) (i j : α) (u v : β) : ℤ :=
  A i u * A j v - A i v * A j u

def positive2 {α β : Type*} [LT α] [LT β] (A : α → β → ℤ) : Prop :=
  ∀ ⦃i j u v⦄, i < j → u < v → 0 ≤ minor A i j u v

def compound {α β γ : Type*} (S : Finset β) (A : α → β → ℤ) (B : β → γ → ℤ) (i : α) (j : γ) :=
  ∑ t ∈ S, A i t * B t j

theorem double_minor {α β γ : Type*} (S : Finset β) (A : α → β → ℤ) (B : β → γ → ℤ)
    (i j : α) (u v : γ) :
    (∑ a ∈ S, ∑ b ∈ S, minor A i j a b * minor B a b u v)
      = 2 * minor (compound S A B) i j u v := by
  let f (a b : β) := A i a * B a u * (A j b * B b v)
  let g (a b : β) := A i a * B a v * (A j b * B b u)
  have expand (a b : β) : minor A i j a b * minor B a b u v = f a b - g a b + f b a - g b a := by
    dsimp [minor,f,g]; ring
  simp_rw [expand,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have swap (k : β → β → ℤ) : (∑ a ∈ S, ∑ b ∈ S, k b a) = ∑ a ∈ S, ∑ b ∈ S, k a b :=
    Finset.sum_comm
  rw [swap f,swap g]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [f,g,← Finset.mul_sum,← Finset.sum_mul,minor,compound]
  ring

theorem product_minor_nonneg {α β γ : Type*} [LT α] [LinearOrder β] [LT γ]
    {A : α → β → ℤ} {B : β → γ → ℤ} (ha : positive2 A) (hb : positive2 B)
    {i j : α} {u v : γ} (hij : i < j) (huv : u < v) (a b : β) :
    0 ≤ minor A i j a b * minor B a b u v := by
  rcases lt_trichotomy a b with h | h | h
  · exact mul_nonneg (ha hij h) (hb h huv)
  · subst b; simp [minor]
  · have h1 := ha hij h
    have h2 := hb h huv
    have e1 : minor A i j a b = -minor A i j b a := by dsimp [minor]; ring
    have e2 : minor B a b u v = -minor B b a u v := by dsimp [minor]; ring
    rw [e1,e2,neg_mul_neg]
    exact mul_nonneg h1 h2

theorem compound_nonneg {α β γ : Type*} [LT α] [LinearOrder β] [LT γ]
    (S : Finset β) {A : α → β → ℤ} {B : β → γ → ℤ} (ha : positive2 A) (hb : positive2 B) :
    positive2 (compound S A B) := by
  intro i j u v hij huv
  have h := Finset.sum_nonneg (s:=S) (fun a _ =>
    Finset.sum_nonneg (s:=S) (fun b _ => product_minor_nonneg ha hb hij huv a b))
  rw [double_minor] at h
  omega

theorem compound_strict {α β γ : Type*} [LT α] [LinearOrder β] [LT γ]
    (S : Finset β) {A : α → β → ℤ} {B : β → γ → ℤ} (ha : positive2 A) (hb : positive2 B)
    {i j : α} {u v : γ} (hij : i < j) (huv : u < v)
    {a b : β} (ham : a ∈ S) (hbm : b ∈ S)
    (left : 0 < minor A i j a b) (right : 0 < minor B a b u v) :
    0 < minor (compound S A B) i j u v := by
  have inner := Finset.single_le_sum (s:=S) (fun z _ => product_minor_nonneg ha hb hij huv a z) hbm
  have outer := Finset.single_le_sum (s:=S) (fun x _ =>
    Finset.sum_nonneg (s:=S) (fun y _ => product_minor_nonneg ha hb hij huv x y)) ham
  have pos := (mul_pos left right).trans_le (inner.trans outer)
  rw [double_minor] at pos
  omega

def toe (a : ℤ → ℤ) (i j : ℤ) := a (j-i)

def indicator (z : ℤ) : ℤ := if -1 ≤ z ∧ z ≤ 1 then 1 else 0

theorem step_positive : positive2 (toe indicator) := by
  intro i j u v hij huv
  simp only [minor,toe,indicator]
  split_ifs <;> omega

def walks : ℕ → ℤ → ℤ
  | 0, z => if z = 0 then 1 else 0
  | n+1, z => walks n (z-1) + walks n z + walks n (z+1)

theorem walk_nonneg (n : ℕ) (z : ℤ) : 0 ≤ walks n z := by
  induction n generalizing z with
  | zero => simp [walks]; split <;> omega
  | succ n ih => simp only [walks]; linarith [ih (z-1),ih z,ih (z+1)]

theorem walk_pos (n : ℕ) (z : ℤ) : 0 < walks n z ↔ -(n:ℤ) ≤ z ∧ z ≤ n := by
  induction n generalizing z with
  | zero => simp [walks]; split_ifs <;> omega
  | succ n ih =>
    rw [walks]
    have a := ih (z-1); have b := ih z; have c := ih (z+1)
    have d := walk_nonneg n (z-1); have e := walk_nonneg n z; have f := walk_nonneg n (z+1)
    push_cast
    omega

theorem walk_step (n : ℕ) (i j : ℤ) (S : Finset ℤ)
    (h₀ : j-1 ∈ S) (h₁ : j ∈ S) (h₂ : j+1 ∈ S) :
    compound S (toe (walks n)) (toe indicator) i j = toe (walks (n+1)) i j := by
  classical
  let T : Finset ℤ := {j-1,j,j+1}
  have which {t : ℤ} (ht : t ∈ T) : t=j-1 ∨ t=j ∨ t=j+1 := by simpa [T] using ht
  have sub : T ⊆ S := by
    intro t ht
    rcases which ht with he | he | he <;> subst t <;> assumption
  unfold compound
  rw [← Finset.sum_subset sub (fun t _ ht => by
    have outside : ¬(-1 ≤ j-t ∧ j-t ≤ 1) := by
      intro hb
      have : t=j-1 ∨ t=j ∨ t=j+1 := by omega
      rcases this with he | he | he <;> subst t <;> simp [T] at ht
    simp only [toe,indicator,if_neg outside,mul_zero])]
  have eval (t : ℤ) (ht : t ∈ T) : toe indicator t j = 1 := by
    apply if_pos
    rcases which ht with he | he | he <;> omega
  rw [Finset.sum_congr rfl (fun t ht => show toe (walks n) i t * toe indicator t j = walks n (t-i) by rw [eval t ht,mul_one]; rfl)]
  simp only [T,Finset.sum_insert (show j-1 ∉ ({j,j+1} : Finset ℤ) by simp; omega),
    Finset.sum_insert (show j ∉ ({j+1} : Finset ℤ) by simp),Finset.sum_singleton,toe,walks]
  rw [show j-1-i = j-i-1 by ring,show j+1-i = j-i+1 by ring]
  ring

theorem walks_positive2 (n : ℕ) : positive2 (toe (walks n)) := by
  induction n with
  | zero =>
    intro i j u v hij huv
    simp only [minor,toe,walks]
    split_ifs <;> omega
  | succ n ih =>
    intro i j u v hij huv
    let S := (Finset.Icc (u-1) (v+1) : Finset ℤ)
    have hu (k) : compound S (toe (walks n)) (toe indicator) k u = toe (walks (n+1)) k u :=
      walk_step _ _ _ _ (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
        (mem_Icc.mpr ⟨by omega,by omega⟩)
    have hv (k) : compound S (toe (walks n)) (toe indicator) k v = toe (walks (n+1)) k v :=
      walk_step _ _ _ _ (mem_Icc.mpr ⟨by omega,by omega⟩) (mem_Icc.mpr ⟨by omega,by omega⟩)
        (mem_Icc.mpr ⟨by omega,by omega⟩)
    have h := compound_nonneg S ih step_positive hij huv
    simpa only [minor,hu,hv] using h

end Menu

end

section

open Finset
namespace Menu

def side (n : ℕ) (z : ℤ) := walks (3*n) (6*z-3*n+3)
def revside (n : ℕ) (z : ℤ) := side n (n-1-z)
def bank (n : ℕ) (z : ℤ) := ∑ x : Fin n, side n x.val * revside n (z-x.val)

theorem side_pos (n : ℕ) (z : ℤ) : 0 < side n z ↔ 0 ≤ z ∧ z < n := by
  rw [side,walk_pos]; push_cast; omega

theorem side_nn (n : ℕ) (z : ℤ) : 0 ≤ side n z := walk_nonneg _ _
theorem side_zero (n : ℕ) (z : ℤ) (hz : ¬(0 ≤ z ∧ z < n)) : side n z = 0 := by
  have := side_nn n z; have := (side_pos n z).not.mpr hz; omega

theorem rev_pos (n : ℕ) (z : ℤ) : 0 < revside n z ↔ 0 ≤ z ∧ z < n := by
  rw [revside,side_pos]; omega

theorem rev_zero (n : ℕ) (z : ℤ) (hz : ¬(0 ≤ z ∧ z < n)) : revside n z = 0 :=
  side_zero _ _ (by omega)

theorem tp_side (n : ℕ) : positive2 (toe (side n)) := by
  intro i j u v hij huv
  have h := walks_positive2 (3*n) (show 6*i < 6*j by omega)
    (show 6*u-3*(n:ℤ)+3 < 6*v-3*n+3 by omega)
  dsimp only [minor,toe,side] at h ⊢
  convert h using 2 <;> congr 2 <;> ring

theorem tp_rev (n : ℕ) : positive2 (toe (revside n)) := by
  intro i j u v hij huv
  have h := tp_side n (show -j < -i by omega)
    (show (n:ℤ)-1-v < n-1-u by omega)
  dsimp only [minor,toe,revside] at h ⊢
  simp only [sub_neg_eq_add] at h
  rw [mul_comm (side n (n-1-v+j)),mul_comm (side n (n-1-u+j))] at h
  convert h using 2 <;> congr 2 <;> ring

theorem bank_nn (n : ℕ) (z : ℤ) : 0 ≤ bank n z := by
  exact sum_nonneg fun x _ => mul_nonneg (side_nn _ _) (side_nn _ _)

theorem bank_pos (n : ℕ) (z : ℤ) : 0 < bank n z ↔ 0 ≤ z ∧ z ≤ 2*n-2 := by
  classical
  constructor
  · intro h
    by_contra hn
    have z' : bank n z = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [rev_zero n _ (by have := x.isLt; omega),mul_zero]
    omega
  · rintro ⟨h0,h1⟩
    let k : ℕ := (max 0 (z-(n:ℤ)+1)).toNat
    have hk : (k:ℤ) = max 0 (z-(n:ℤ)+1) := Int.toNat_of_nonneg (le_max_left _ _)
    have hx : k < n := by omega
    let x : Fin n := ⟨k,hx⟩
    have p := (side_pos n x.val).mpr (by dsimp [x]; omega)
    have q := (rev_pos n (z-x.val)).mpr (by dsimp [x]; omega)
    exact (mul_pos p q).trans_le (Finset.single_le_sum (s:=univ) (f:=fun y : Fin n =>
      side n y.val * revside n (z-y.val)) (fun y _ => mul_nonneg (side_nn _ _) (side_nn _ _)) (mem_univ x))

theorem bank_compound (n : ℕ) (S : Finset ℤ) (i j : ℤ)
    (hin : ∀ x : Fin n, i+x.val ∈ S) :
    compound S (toe (side n)) (toe (revside n)) i j = bank n (j-i) := by
  classical
  let f (x : Fin n) : ℤ := i+x.val
  have inj : Function.Injective f := by
    intro a b h; apply Fin.ext; dsimp [f] at h; omega
  let T := univ.image f
  have sub : T ⊆ S := by
    intro x hx; obtain ⟨a,_,rfl⟩ := mem_image.mp hx; exact hin a
  unfold compound
  rw [← Finset.sum_subset sub (fun t _ ht => by
    have hz : ¬ (0 ≤ t-i ∧ t-i < n) := by
      intro hp
      let x : Fin n := ⟨(t-i).toNat, by omega⟩
      apply ht
      apply Finset.mem_image.mpr
      exact ⟨x,mem_univ _,by change i+((t-i).toNat:ℤ) = t; omega⟩
    change side n (t-i) * _ = 0
    rw [side_zero n _ hz,zero_mul])]
  change (∑ x ∈ univ.image f, _) = _
  rw [Finset.sum_image (fun _ _ _ _ h => inj h)]
  unfold bank
  apply sum_congr rfl
  intro x _
  simp only [f,toe,add_sub_cancel_left]
  rw [show j-(i+x.val) = j-i-x.val by ring]

theorem bank_strict (n : ℕ) (z : ℤ) (hz : 0 ≤ z ∧ z ≤ 2*n-2) :
    bank n (z-1) * bank n (z+1) < bank n z * bank n z := by
  let S : Finset ℤ := Finset.Icc 0 n
  have c0 (w : ℤ) := bank_compound n S 0 w (fun x => mem_Icc.mpr (by have := x.isLt; omega))
  have c1 (w : ℤ) := bank_compound n S 1 w (fun x => mem_Icc.mpr (by have := x.isLt; omega))
  suffices pos : 0 < minor (compound S (toe (side n)) (toe (revside n))) 0 1 z (z+1) by
    simp only [minor,c0,c1,sub_zero,add_sub_cancel_right] at pos
    rw [mul_comm (bank n (z-1))]; omega
  by_cases mid : z < n
  · apply compound_strict S (tp_side n) (tp_rev n) (by omega) (by omega)
      (a:=0) (b:=z+1) (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
    · simp only [minor,toe,sub_zero,zero_sub,add_sub_cancel_right]
      rw [side_zero n (-1) (by omega),mul_zero,sub_zero]
      exact mul_pos ((side_pos _ _).mpr (by omega)) ((side_pos _ _).mpr (by omega))
    · simp only [minor,toe,sub_zero,sub_self]
      rw [show z-(z+1) = -1 by ring,rev_zero n (-1) (by omega), mul_zero,sub_zero]
      exact mul_pos ((rev_pos _ _).mpr (by omega)) ((rev_pos _ _).mpr (by omega))
  · let k := z-n+1
    apply compound_strict S (tp_side n) (tp_rev n) (by omega) (by omega)
      (a:=k) (b:=(n:ℤ)) (mem_Icc.mpr (by dsimp [k]; omega)) (mem_Icc.mpr (by omega))
    · simp only [minor,toe,sub_zero]
      rw [side_zero n n (by omega),zero_mul,sub_zero]
      exact mul_pos ((side_pos _ _).mpr (by dsimp [k]; omega)) ((side_pos _ _).mpr (by omega))
    · dsimp only [minor,toe]
      rw [show z+1-k = n by dsimp [k]; ring,rev_zero n n (by omega),zero_mul,sub_zero]
      exact mul_pos ((rev_pos _ _).mpr (by dsimp [k]; omega)) ((rev_pos _ _).mpr (by omega))

end Menu

end

section

open Finset
namespace Menu
open LadderWords

abbrev Fiber (h : ℕ) (z : ℤ) := {w : Fin h → Fin 3 // readScore w = z}
abbrev GoodLad (n : ℕ) := {g : StripModel.Lad (3*n) // StripModel.IsLad (3*n) g}
abbrev Accepted (n : ℕ) := {w : Fin (3*n) → Fin 3 // filteredWord n w}

theorem increment_bound (i : Fin 3) : -1 ≤ increment i ∧ increment i ≤ 1 := by fin_cases i <;> decide

theorem score_bound {h : ℕ} (w : Fin h → Fin 3) : -(h:ℤ) ≤ readScore w ∧ readScore w ≤ h := by
  have l : ∑ _ : Fin h, (-1:ℤ) ≤ readScore w := sum_le_sum fun i _ => (increment_bound _).1
  have u : readScore w ≤ ∑ _ : Fin h, (1:ℤ) := sum_le_sum fun i _ => (increment_bound _).2
  simpa using And.intro l u

theorem fiber_card (h : ℕ) (z : ℤ) : (Nat.card (Fiber h z) : ℤ) = walks h z := by
  classical
  have count (k : ℕ) (u : ℤ) : (Nat.card (Fiber k u) : ℤ) =
      ∑ w : Fin k → Fin 3, if readScore w = u then (1:ℤ) else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _
  rw [count]
  induction h generalizing z with
  | zero => simp [readScore,walks,eq_comm]
  | succ h ih =>
    let e := Fin.consEquiv (fun _ : Fin (h+1) => Fin 3)
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    have eval (i : Fin 3) (w : Fin h → Fin 3) : readScore (e (i,w)) = increment i + readScore w := by
      unfold readScore
      rw [Fin.sum_univ_succ]
      simp [e,Fin.consEquiv_apply]
    simp_rw [eval]
    have peel (i : Fin 3) : (∑ w : Fin h → Fin 3, if increment i + readScore w = z then (1:ℤ) else 0)
        = walks h (z - increment i) := by
      rw [← ih]
      apply sum_congr rfl
      intro w _
      by_cases hz : increment i + readScore w = z
      · simp [hz,show readScore w = z-increment i by omega]
      · simp [hz,show readScore w ≠ z-increment i by omega]
    simp_rw [peel]
    rw [Fin.sum_univ_three]
    simp [increment,walks]
    ring

def swapPath {h : ℕ} (v : rungPath h) : StripModel.Lad h := fun i => (v i).swap

theorem swap_valid {h : ℕ} (g : rungPath h) :
    StripModel.IsLad h (swapPath g) ↔ fixedEnds h g := by
  constructor
  · rintro ⟨hp,hs,h0,hl⟩
    exact ⟨fun i => Ne.symm (hp i),fun i => ⟨(hs i).2,(hs i).1⟩,
      congrArg Prod.swap h0,congrArg Prod.swap hl⟩
  · rintro ⟨hp,hs,h0,hl⟩
    exact ⟨fun i => Ne.symm (hp i),fun i => ⟨(hs i).2,(hs i).1⟩,
      congrArg Prod.swap h0,congrArg Prod.swap hl⟩

def swapEquiv (n : ℕ) : {g : rungPath (3*n) // fixedEnds (3*n) g} ≃ GoodLad n where
  toFun g := ⟨swapPath g.val,(swap_valid _).mpr g.property⟩
  invFun g := ⟨swapPath g.val,(swap_valid _).mp g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def ladderEquiv (n : ℕ) : Accepted n ≃ GoodLad n :=
  (ladderWordsEquiv n).trans (swapEquiv n)

theorem recorded_height (n : ℕ) (w : Accepted n) :
    StripModel.hgt (3*n) (ladderEquiv n w).val = readScore w.val + 1 := by
  let g := follow (extendWord w.val) markedLow
  have hf (i : Fin (3*n)) : StripModel.step ((ladderEquiv n w).val i.castSucc).1
      ((ladderEquiv n w).val i.succ).1 = LadderWords.step (g i.val).2 (g (i.val+1)).2 := rfl
  rw [StripModel.hgt,sum_congr rfl (fun i _ => hf i),Fin.sum_univ_eq_sum_range (fun j => LadderWords.step (g j).2 (g (j+1)).2) (3*n)]
  change innerSum (3*n) g = _
  rw [follow_score _ markedLow_proper,readScore_eq]
  have hend : g (3*n) = markedHigh := (track_good w.property).endAt
  change _ + (potential (g (3*n)) - _) = _
  rw [hend,low_potential,high_potential]
  ring

def keyScore (n : ℕ) (x : Fin n) : ℤ := 6*x.val-3*n+3

theorem score_key (n : ℕ) (w : Accepted n) : ∃! x : Fin n, readScore w.val = keyScore n x := by
  have h := score_bound w.val
  push_cast at h
  have hw := w.property
  change readScore w.val % 6 = (3*(n:ℤ)-3) % 6 at hw
  let a := (readScore w.val+3*n-3)/6
  have ha : 0 ≤ a ∧ a < n ∧ readScore w.val = 6*a-3*n+3 := by dsimp [a]; omega
  let x : Fin n := ⟨a.toNat,by omega⟩
  refine ⟨x,?_,?_⟩
  · dsimp [x,keyScore]; omega
  · intro y hy; apply Fin.ext; dsimp [x,keyScore] at *; omega

noncomputable def slot (n : ℕ) (w : Accepted n) : Fin n := Classical.choose (score_key n w).exists
theorem slot_spec (n : ℕ) (w : Accepted n) : readScore w.val = keyScore n (slot n w) :=
  Classical.choose_spec (score_key n w).exists

theorem accept_score {n : ℕ} {x : Fin n} {w : Fin (3*n) → Fin 3}
    (h : readScore w = keyScore n x) : filteredWord n w := by
  unfold filteredWord
  rw [h]; unfold keyScore; omega

theorem fiber_heq {n : ℕ} {x y : Fin n} (same : x = y) (a : Fiber (3*n) (keyScore n x))
    (b : Fiber (3*n) (keyScore n y)) (he : a.val = b.val) : HEq a b := by
  subst y
  exact heq_of_eq (Subtype.ext he)

noncomputable def splitWords (n : ℕ) : Accepted n ≃ Σ x : Fin n, Fiber (3*n) (keyScore n x) where
  toFun w := ⟨slot n w,⟨w.val,slot_spec n w⟩⟩
  invFun w := ⟨w.2.val,accept_score w.2.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨x,w⟩
    let a : Accepted n := ⟨w.val,accept_score w.property⟩
    have he : slot n a = x := (score_key n a).unique (slot_spec n a) w.property
    apply Sigma.ext he
    exact fiber_heq he _ _ rfl

noncomputable def ladderSplit (n : ℕ) := (ladderEquiv n).symm.trans (splitWords n)

theorem height_class {n : ℕ} (g : GoodLad n) :
    StripModel.hgt (3*n) g.val = keyScore n ((ladderSplit n g).1) + 1 := by
  let w := (ladderEquiv n).symm g
  have h := recorded_height n w
  rw [show ladderEquiv n w = g from (ladderEquiv n).apply_symm_apply _,slot_spec n w] at h
  exact h

end Menu

end

section

open Finset
namespace Menu

open Classical in
theorem fiber_sum {n : ℕ} (f : Fin n → ℤ) :
    ∑ g : GoodLad n, f ((ladderSplit n g).1) = ∑ x : Fin n, side n x.val * f x := by
  classical
  let e := ladderSplit n
  have he := Equiv.sum_comp e (fun u => f u.1)
  rw [show (∑ g : GoodLad n, f ((ladderSplit n g).1)) = ∑ u : (Σ x : Fin n, Fiber (3*n) (keyScore n x)), f u.1 from he]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro x _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Fintype.card_eq_nat_card,fiber_card]
  rfl

open Classical in
theorem Q_sum (n : ℕ) (r : ℤ) :
    (StripModel.Q n r : ℤ) = ∑ g : GoodLad n, ∑ h : GoodLad n,
      if (StripModel.hgt (3*n) h.val - StripModel.hgt (3*n) g.val) % (12*(n:ℤ))
          = (6*r) % (12*(n:ℤ)) then (1:ℤ) else 0 := by
  classical
  let S := univ.filter (StripModel.IsLad (3*n))
  let f (g h : StripModel.Lad (3*n)) : ℤ :=
    if (StripModel.hgt (3*n) h - StripModel.hgt (3*n) g) % (12*(n:ℤ))
          = (6*r) % (12*(n:ℤ)) then 1 else 0
  have sumS (k : StripModel.Lad (3*n) → ℤ) : ∑ a ∈ S, k a = ∑ g : GoodLad n, k g.val :=
    Finset.sum_subtype S (fun _ => by simp [S]) k
  change _ = ∑ g : GoodLad n, ∑ h : GoodLad n, f g.val h.val
  calc
    _ = ∑ a ∈ S ×ˢ S, f a.1 a.2 := by
      unfold f StripModel.Q
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      congr 1
    _ = ∑ a ∈ S, ∑ b ∈ S, f a b := Finset.sum_product _ _ _
    _ = _ := by rw [sumS]; apply sum_congr rfl; intro g _; exact sumS _

theorem representative_eq (n : ℕ) (hn : 0 < n) {a b : ℤ} (ha : -(n:ℤ) < a ∧ a < n)
    (hb : -(n:ℤ) < b ∧ b < n) :
    (6*a) % (12*(n:ℤ)) = (6*b) % (12*(n:ℤ)) ↔ a=b := by
  constructor
  · intro he
    have shifted : (6*a+6*n) % (12*(n:ℤ)) = (6*b+6*n) % (12*n) := by
      rw [Int.add_emod,he,← Int.add_emod]
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at shifted
    omega
  · rintro rfl; rfl

theorem Q_bank (n : ℕ) (hn : 0 < n) (z : ℤ) (hz : 0 ≤ z ∧ z ≤ 2*n-2) :
    (StripModel.Q n (z+1-n) : ℤ) = bank n z := by
  classical
  rw [Q_sum]
  let flag (x y : Fin n) : ℤ := if (y.val:ℤ)-x.val = z+1-n then 1 else 0
  have entry (g h : GoodLad n) :
      (if (StripModel.hgt (3*n) h.val - StripModel.hgt (3*n) g.val) % (12*(n:ℤ))
          = (6*(z+1-n)) % (12*n) then (1:ℤ) else 0) =
        flag (ladderSplit n g).1 (ladderSplit n h).1 := by
    rw [height_class g,height_class h]
    have sub (a b : Fin n) : keyScore n a + 1 - (keyScore n b + 1) = 6*((a.val:ℤ)-b.val) := by
      unfold keyScore; ring
    unfold flag
    rw [sub]
    simp only [representative_eq n hn (a:=((ladderSplit n h).1.val:ℤ)-(ladderSplit n g).1.val) (b:=z+1-n) (by have := (ladderSplit n h).1.isLt; have := (ladderSplit n g).1.isLt; omega)
           (by omega)]
  simp_rw [entry]
  rw [Finset.sum_comm]
  have inner (h : GoodLad n) := fiber_sum (fun x => flag x (ladderSplit n h).1)
  simp_rw [inner]
  rw [fiber_sum (fun y => ∑ x : Fin n, side n x.val * flag x y)]
  unfold bank
  apply sum_congr rfl
  intro y _
  congr 1
  let u := (y.val:ℤ)+n-1-z
  by_cases h : 0 ≤ u ∧ u < n
  · let j : Fin n := ⟨u.toNat,by omega⟩
    have hj : (j.val:ℤ) = u := Int.toNat_of_nonneg h.1
    rw [Finset.sum_eq_single j]
    · have yes : (y.val:ℤ)-j.val = z+1-n := by dsimp [u] at *; omega
      simp only [flag,if_pos yes,mul_one,revside,hj]
      congr 1; dsimp [u]; ring
    · intro x _ hne
      have no : (y.val:ℤ)-x.val ≠ z+1-n := by
        intro he; apply hne; apply Fin.ext; dsimp [u] at *; omega
      simp [flag,no]
    · simp
  · have off : ∀ x : Fin n, (y.val:ℤ)-x.val ≠ z+1-n := by
      intro x; have := x.isLt; dsimp [u] at h; omega
    simp only [flag,if_neg (off _),mul_zero,Finset.sum_const_zero]
    exact (side_zero n _ (by dsimp [u] at h; omega)).symm

end Menu

end

section

open Finset
namespace Menu

def coeff (n : ℕ) (z : ℤ) : ℝ := bank n z

theorem coeff_pos (n : ℕ) {z : ℤ} (hz : 0 ≤ z ∧ z ≤ 2*n-2) : 0 < coeff n z := by
  unfold coeff
  exact_mod_cast (bank_pos n z).mpr hz

theorem ratios_anti (n : ℕ) :
    StrictAntiOn (fun z : ℤ => coeff n (z+1) / coeff n z) (Set.Icc 0 (2*(n:ℤ)-3)) := by
  apply strictAntiOn_of_succ_lt Set.ordConnected_Icc
  intro z _ hz hw
  change 0 ≤ z ∧ z ≤ 2*(n:ℤ)-3 at hz
  change 0 ≤ z+1 ∧ z+1 ≤ 2*(n:ℤ)-3 at hw
  change coeff n (z+1+1) / coeff n (z+1) < coeff n (z+1) / coeff n z
  rw [div_lt_div_iff₀ (coeff_pos _ (by omega)) (coeff_pos _ (by omega))]
  have base := bank_strict n (z+1) (by omega)
  rw [add_sub_cancel_right] at base
  change (bank n (z+1+1):ℝ) * (bank n z:ℝ) < (bank n (z+1):ℝ) * (bank n (z+1):ℝ)
  rw [mul_comm (bank n (z+1+1):ℝ)]
  exact_mod_cast base

theorem fixed_shift (n : ℕ) (d : ℤ) (hd : 0 < d) :
    StrictMonoOn (fun z : ℤ => coeff n z / coeff n (z+d)) (Set.Icc 0 (2*(n:ℤ)-2-d)) := by
  apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
  intro z _ hz hw
  change 0 ≤ z ∧ z ≤ 2*(n:ℤ)-2-d at hz
  change 0 ≤ z+1 ∧ z+1 ≤ 2*(n:ℤ)-2-d at hw
  change coeff n z / coeff n (z+d) < coeff n (z+1) / coeff n (z+1+d)
  have rr := ratios_anti n (a:=z) (b:=z+d) (by constructor <;> omega)
    (by constructor <;> omega) (by omega)
  have a : 0 < coeff n z := coeff_pos _ (by omega)
  have b : 0 < coeff n (z+d) := coeff_pos _ (by omega)
  have c : 0 < coeff n (z+1+d) := coeff_pos _ (by omega)
  rw [div_lt_div_iff₀ b c]
  change coeff n (z+d+1) / coeff n (z+d) < coeff n (z+1) / coeff n z at rr
  rw [div_lt_div_iff₀ b a,show z+d+1 = z+1+d by ring] at rr
  rwa [mul_comm (coeff n z)]

theorem same_shift (n : ℕ) (d x y : ℤ) (hd : d ≠ 0)
    (hx : 0 ≤ x ∧ x ≤ 2*n-2) (hy : 0 ≤ y ∧ y ≤ 2*n-2)
    (hxd : 0 ≤ x+d ∧ x+d ≤ 2*n-2) (hyd : 0 ≤ y+d ∧ y+d ≤ 2*n-2)
    (eq : coeff n x / coeff n (x+d) = coeff n y / coeff n (y+d)) : x=y := by
  by_cases hp : 0 < d
  · exact (fixed_shift n d hp).injOn (by constructor <;> omega) (by constructor <;> omega) eq
  · have inv := congrArg Inv.inv eq
    simp only [inv_div] at inv
    have h := (fixed_shift n (-d) (by omega)).injOn (x₁:=x+d) (x₂:=y+d)
      (by constructor <;> omega) (by constructor <;> omega) (by simpa using inv)
    omega

def delta {p : ℕ} (name t : Fin p) : ℤ :=
  if t.val < name.val then (t.val:ℤ)-name.val+p else (t.val:ℤ)-name.val

theorem delta_range {p : ℕ} (a t : Fin p) : 0 ≤ delta a t ∧ delta a t < p := by
  have := a.isLt; have := t.isLt; unfold delta; split <;> omega

theorem delta_eq_zero {p : ℕ} (a t : Fin p) : delta a t = 0 ↔ a=t := by
  have := a.isLt; have := t.isLt
  constructor
  · intro h; apply Fin.ext; unfold delta at h; split at h <;> omega
  · rintro rfl; simp [delta]

def kernel {n : ℕ} (a t : Fin (2*n)) : ℝ :=
  if a=t then 0 else coeff n (delta a t-1)

theorem kernel_pos {n : ℕ} {a t : Fin (2*n)} (h : a ≠ t) : 0 < kernel a t := by
  rw [kernel,if_neg h]
  have hd := delta_range a t
  have hn := (delta_eq_zero a t).not.mpr h
  apply coeff_pos; push_cast at *; omega

theorem delta_cong {p : ℕ} (a t : Fin p) : delta a t ≡ ((t.val:ℤ)-a.val) [ZMOD (p:ℤ)] := by
  rw [Int.modEq_iff_dvd]
  unfold delta
  split
  · exact ⟨-1,by ring⟩
  · simp

theorem distinguishes {n : ℕ} (N : Finset (Fin (2*n))) (hN : 3 ≤ N.card)
    {t u : Fin (2*n)} (htu : t ≠ u) (ht : t ∉ N) (hu : u ∉ N) :
    ∃ a ∈ N, ∃ b ∈ N, kernel a t / kernel a u ≠ kernel b t / kernel b u := by
  classical
  by_contra! no
  let d := delta t u
  have dr := delta_range t u
  have dn := (delta_eq_zero t u).not.mpr htu
  let cut (a : Fin (2*n)) := decide (delta a t+d ≥ 2*n)
  have shifted (a : Fin (2*n)) :
      delta a u = delta a t + (if cut a then d-2*n else d) := by
    have h := delta_range a t; have h' := delta_range a u
    have ha := a.isLt; have hu := u.isLt; have ht := t.isLt
    let p : ℤ := 2*n
    have eh : delta a t + d ≡ delta a u [ZMOD p] := by
      have e := (delta_cong a t).add (delta_cong t u)
      rw [show (t.val:ℤ)-a.val+((u.val:ℤ)-t.val) = u.val-a.val by ring] at e
      have ee := e.trans (delta_cong a u).symm
      simpa [d,p] using ee
    push_cast at h h' dr
    change 0 ≤ d ∧ d < 2*n at dr
    have uniq (x : ℤ) (hr : 0 ≤ x ∧ x < p) (hh : x ≡ delta a u [ZMOD p]) : delta a u = x := by
      change x % p = delta a u % p at hh
      rw [Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt h'.1 h'.2] at hh
      exact hh.symm
    by_cases wrap : delta a t+d ≥ p
    · have he : delta a t+(d-p) ≡ delta a t+d [ZMOD p] := Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
      simpa [cut,p,show 2*(n:ℤ) ≤ delta a t+d from wrap] using
        uniq _ (by dsimp [p] at *; omega) (he.trans eh)
    · simpa [cut,p,show ¬ 2*(n:ℤ) ≤ delta a t+d from wrap] using
        uniq _ (by dsimp [p] at *; omega) eh
  have inject : Function.Injective (fun a : ↥N => cut a.val) := by
    intro a b eq
    change cut a.val = cut b.val at eq
    have at' : a.val ≠ t := fun he => ht (he ▸ a.property)
    have au' : a.val ≠ u := fun he => hu (he ▸ a.property)
    have bt' : b.val ≠ t := fun he => ht (he ▸ b.property)
    have bu' : b.val ≠ u := fun he => hu (he ▸ b.property)
    let z := if cut a.val then d-2*n else d
    have za : delta a.val u = delta a.val t + z := shifted _
    have zb : delta b.val u = delta b.val t + z := by rw [shifted b.val]; dsimp [z]; rw [eq]
    have hz : z ≠ 0 := by dsimp [z]; split <;> dsimp [d] at * <;> push_cast at * <;> omega
    have range (s v : Fin (2*n)) (ne : s ≠ v) : 0 ≤ delta s v-1 ∧ delta s v-1 ≤ 2*n-2 := by
      have h := delta_range s v; have bad := (delta_eq_zero s v).not.mpr ne
      push_cast at *; omega
    have eqr := no a.val a.property b.val b.property
    simp only [kernel,if_neg at',if_neg au',if_neg bt',if_neg bu'] at eqr
    have xa := range a.val t at'; have xb := range b.val t bt'
    have ua := range a.val u au'; have ub := range b.val u bu'
    have zz := same_shift n z (delta a.val t-1) (delta b.val t-1) hz xa xb
      (by omega) (by omega) (by
        simpa only [show delta a.val t-1+z = delta a.val u-1 by omega,
          show delta b.val t-1+z = delta b.val u-1 by omega] using eqr)
    apply Subtype.ext
    apply Fin.ext
    have ha := a.val.isLt; have hb := b.val.isLt; have ht := t.isLt
    unfold delta at zz
    split_ifs at zz <;> omega
  have hc := Fintype.card_le_of_injective _ inject
  simp only [Fintype.card_coe,Fintype.card_bool] at hc
  omega

end Menu

end

section

open Finset
namespace Menu

theorem periodic_Q (n : ℕ) (a : ℤ) : StripModel.Q n (a+2*n) = StripModel.Q n a := by
  classical
  unfold StripModel.Q
  have he : (6*(a+2*(n:ℤ))) % (12*n) = 6*a % (12*n) := by
    rw [show 6*(a+2*(n:ℤ)) = 6*a+12*n by ring, Int.add_emod,Int.emod_self,add_zero,Int.emod_emod]
  simp only [he]

theorem Q_kernel {n : ℕ} (hn : 0 < n) (a t : Fin (2*n)) :
    (StripModel.Q n ((n:ℤ)-a.val+t.val) : ℝ) = kernel a t := by
  classical
  by_cases eq : a=t
  · subst t
    simp [kernel,Q_vanish n hn]
  have hd := delta_range a t
  have hnz := (delta_eq_zero a t).not.mpr eq
  push_cast at hd
  have hb := Q_bank n hn (delta a t-1) (by omega)
  rw [sub_add_cancel] at hb
  rw [kernel,if_neg eq]
  unfold coeff
  suffices H : StripModel.Q n ((n:ℤ)-a.val+t.val) = StripModel.Q n (delta a t-n) by
    rw [H]
    exact_mod_cast hb
  unfold delta
  split
  · congr 1; push_cast; ring
  · rw [show (n:ℤ)-a.val+t.val = ((t.val:ℤ)-a.val-n)+2*n by ring,periodic_Q]

theorem masses {n l : ℕ} (hn : 0 < n) (w : Fin (l+2) → Fin (2*n)) (t : Fin (2*n)) :
    (StripModel.mass l n w t : ℝ) = (3:ℝ)^(l+3) * ∏ i, kernel (w i) t := by
  rw [StripModel.mass_eq _ _ hn]
  push_cast
  simp only [Q_kernel hn]

end Menu

end

section

open Finset
namespace Menu

theorem linearize_cube {A τ : Type*} [Fintype τ] (T : Finset τ) (K : A → τ → ℝ) (q : τ → ℝ)
    (zero : ∀ b : τ → A, ∑ t ∈ T, q t * ∏ j, K (b j) t = 0)
    (f : τ → Bool → A) (w : τ → Bool → ℝ) :
    ∑ t ∈ T, q t * ∏ j, (∑ b : Bool, w j b * K (f j b) t) = 0 := by
  classical
  simp_rw [Fintype.prod_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro g _
  simp_rw [Finset.prod_mul_distrib]
  have split (t : τ) : q t * ((∏ j, w j (g j)) * ∏ j, K (f j (g j)) t) =
      (∏ j, w j (g j)) * (q t * ∏ j, K (f j (g j)) t) := by ring
  simp_rw [split]
  rw [← Finset.mul_sum,zero,mul_zero]

theorem cube_spans {A τ : Type*} [Nonempty A] [Fintype τ] (T : Finset τ) (K : A → τ → ℝ)
    (pos : ∀ a t, t ∈ T → 0 < K a t)
    (dist : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → ∃ a b, K a t / K a u ≠ K b t / K b u)
    (c : ℕ) (hc : 0 < c) (q : τ → ℝ)
    (zero : ∀ b : τ → A, ∑ t ∈ T, q t * ∏ j, K (b j) t ^ c = 0) :
    ∀ t ∈ T, q t = 0 := by
  classical
  intro t ht
  have chooseTest (u : τ) : ∃ (f : Bool → A) (w : Bool → ℝ),
      (∑ b : Bool, w b * K (f b) t ^ c) ≠ 0 ∧
      (u ∈ T → u ≠ t → (∑ b : Bool, w b * K (f b) u ^ c) = 0) := by
    by_cases h : u ∈ T ∧ u ≠ t
    · obtain ⟨a,b,hab⟩ := dist t ht u h.1 (Ne.symm h.2)
      have cross : K a t * K b u ≠ K b t * K a u :=
        fun he => hab ((div_eq_div_iff (pos a u h.1).ne' (pos b u h.1).ne').mpr he)
      have powered : (K a t * K b u)^c ≠ (K b t * K a u)^c := by
        exact fun he => cross ((pow_left_inj₀ (mul_nonneg (pos a t ht).le (pos b u h.1).le)
          (mul_nonneg (pos b t ht).le (pos a u h.1).le) hc.ne').mp he)
      refine ⟨fun s => if s then a else b,fun s => if s then K b u^c else -(K a u^c),?_,?_⟩
      · simp only [Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true,neg_mul]
        rw [mul_pow,mul_pow] at powered
        intro eq
        exact powered (by linarith [mul_comm (K b u ^ c) (K a t ^ c),mul_comm (K a u ^ c) (K b t ^ c)])
      · intro _ _
        simp [Fintype.sum_bool,mul_comm]
    · let a : A := Classical.choice inferInstance
      refine ⟨fun _ => a,fun b => if b then 1 else 0,?_,fun hU hu => (h ⟨hU,hu⟩).elim⟩
      simpa [Fintype.sum_bool] using (pow_ne_zero c (pos a t ht).ne')
  choose f w nz vanish using chooseTest
  have r := linearize_cube T (fun a t => K a t^c) q zero f w
  rw [Finset.sum_eq_single t] at r
  · exact (mul_eq_zero.mp r).resolve_right (Finset.prod_ne_zero_iff.mpr (fun j _ => nz j))
  · intro u hu ne
    rw [Finset.prod_eq_zero (mem_univ u) (vanish u hu ne),mul_zero]
  · exact fun notin => (notin ht).elim

end Menu

end

section

open Finset Submodule
namespace Menu

variable {τ A : Type*} [Fintype τ] [DecidableEq τ] [Nonempty A]

def cubeAtom (K : A → τ → ℝ) (b : τ → A) (t : τ) := ∏ j, K (b j) t

theorem coordinates (f : (τ → ℝ) →ₗ[ℝ] ℝ) (w : τ → ℝ) :
    f w = ∑ t, f (Pi.single t 1) * w t := by
  have e : w = ∑ t, w t • Pi.single t (1:ℝ) := by
    funext x
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum,map_smul,mul_comm]

theorem row_span (T : Finset τ) (K : A → τ → ℝ)
    (pos : ∀ a t, t ∈ T → 0 < K a t)
    (dist : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → ∃ a b, K a t / K a u ≠ K b t / K b u)
    (c : ℕ) (hc : 0 < c) (base : τ → ℝ) (bpos : ∀ t ∈ T, 0 < base t)
    (row : (τ → A) → (τ → ℝ))
    (inside : ∀ b t, t ∈ T → row b t = base t * ∏ j, K (b j) t ^ c)
    (outside : ∀ b t, t ∉ T → row b t = 0) {v : τ} (hv : v ∈ T) :
    Pi.single v (1:ℝ) ∈ span ℝ (Set.range row) := by
  classical
  by_contra hn
  obtain ⟨f,hnz,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let q (t : τ) := f (Pi.single t 1) * base t
  have zero (b : τ → A) : ∑ t ∈ T, q t * ∏ j, K (b j) t ^ c = 0 := by
    have hz : f (row b) = 0 := hker (subset_span (Set.mem_range_self b))
    rw [coordinates] at hz
    calc
      _ = ∑ t ∈ T, f (Pi.single t 1) * row b t := by
        apply sum_congr rfl; intro t ht; rw [inside _ _ ht]; dsimp [q]; ring
      _ = ∑ t, f (Pi.single t 1) * row b t := sum_subset (subset_univ T)
        (fun t _ ht => by rw [outside _ _ ht,mul_zero])
      _ = 0 := hz
  exact hnz ((mul_eq_zero.mp (cube_spans T K pos dist c hc q zero v hv)).resolve_right (bpos v hv).ne')

theorem det_span {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Set (ι → ℝ))
    (zero : ∀ B : Matrix ι ι ℝ, (∀ i, B i ∈ S i) → B.det = 0) :
    ∀ B : Matrix ι ι ℝ, (∀ i, B i ∈ span ℝ (S i)) → B.det = 0 := by
  classical
  have lift (J : Finset ι) : ∀ B : Matrix ι ι ℝ,
      (∀ i ∈ J, B i ∈ span ℝ (S i)) → (∀ i ∉ J, B i ∈ S i) → B.det=0 := by
    induction J using Finset.induction_on with
    | empty => intro B _ raw; exact zero B (fun i => raw i (by simp))
    | @insert j J hj ih =>
      intro B lin raw
      let F (u : ι → ℝ) := (B.updateRow j u).det
      have hgen (u : ι → ℝ) (hu : u ∈ S j) : F u = 0 := by
        apply ih
        · intro i hi
          rw [Matrix.updateRow_ne (show i ≠ j from fun h => hj (h ▸ hi))]
          exact lin i (mem_insert_of_mem hi)
        · intro i hi
          by_cases eq : i=j
          · subst i; simpa only [Matrix.updateRow_self] using hu
          · rw [Matrix.updateRow_ne eq]
            exact raw i (by simp [eq,hi])
      have all (u : ι → ℝ) (hu : u ∈ span ℝ (S j)) : F u = 0 := by
        induction hu using Submodule.span_induction with
        | mem x hx => exact hgen x hx
        | zero =>
          change (B.updateRow j 0).det = 0
          simpa only [zero_smul,smul_eq_mul,zero_mul] using Matrix.det_updateRow_smul B j (0:ℝ) (0:ι→ℝ)
        | add x y _ _ hx hy =>
          change (B.updateRow j (x+y)).det = 0
          change (B.updateRow j x).det = 0 at hx
          change (B.updateRow j y).det = 0 at hy
          rw [Matrix.det_updateRow_add,hx,hy,add_zero]
        | smul r x _ hx =>
          change (B.updateRow j (r • x)).det = 0
          change (B.updateRow j x).det = 0 at hx
          rw [Matrix.det_updateRow_smul,hx,mul_zero]
      simpa only [F,Matrix.updateRow_eq_self] using all _ (lin j (mem_insert_self _ _))
  exact fun B h => lift univ B (fun i _ => h i) (by simp)

end Menu

end

section

open Finset Submodule Matrix
namespace Menu

variable {τ ι : Type*} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]

def measure (w : τ → ℝ) : (τ → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ t, x t * w t
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by simp [mul_assoc,Finset.mul_sum]

theorem measure_single (w : τ → ℝ) (t : τ) : measure w (Pi.single t 1) = w t := by
  simp [measure,Pi.single_apply]

def contrast {J : Finset ι} (f : ↥J ↪ τ) (a : τ) : (τ → ℝ) →ₗ[ℝ] (↥J → ℝ) where
  toFun w := fun j => w (f j)-w a
  map_add' x y := by ext i; simp; ring
  map_smul' c x := by ext i; simp [mul_sub]

theorem free_of_minor (a : ι → τ → ℝ) (J : Finset ι) (f : ↥J ↪ τ) (b : τ)
    (h : (Matrix.of (fun (i j : ↥J) => a i.val (f j) - a i.val b)).det ≠ 0) : Free a J := by
  classical
  intro target
  let M := Matrix.of (fun (i j : ↥J) => a i.val (f j)-a i.val b)
  let tar (i : ↥J) := target i.val
  let z := M⁻¹ *ᵥ tar
  have hz : M *ᵥ z = tar := by
    rw [show M *ᵥ z = (M*M⁻¹) *ᵥ tar from Matrix.mulVec_mulVec _ _ _,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]
  let x : τ → ℝ := ∑ j : ↥J, z j • (Pi.single (f j) (1:ℝ) - Pi.single b 1)
  refine ⟨x,?_,?_⟩
  · have H : measure (fun _ : τ => 1) x = 0 := by
      dsimp only [x]
      simp [map_sum,map_smul,map_sub,measure_single]
    simpa [measure] using H
  · intro i hi
    let j : ↥J := ⟨i,hi⟩
    change measure (a i) x = target i
    dsimp only [x]
    simp only [map_sum,map_smul,map_sub,measure_single,smul_eq_mul]
    have H := congrFun hz j
    change (∑ k : ↥J, (a i (f k) - a i b)*z k) = target i at H
    simpa only [mul_comm] using H

theorem can_measure {A : ι → Type*} [∀ i, Nonempty (A i)] (J : Finset ι)
    (f : ↥J ↪ τ) (hb : J.card < Fintype.card τ) (R : ∀ i, A i → (τ → ℝ))
    (span_point : ∀ j : ↥J, Pi.single (f j) (1:ℝ) ∈ span ℝ (Set.range (R j.val))) :
    ∃ a : (i : ι) → A i, Free (fun i => R i (a i)) J := by
  classical
  have outside : ∃ b : τ, b ∉ univ.image f := by
    by_contra! hn
    have e : univ.image f = univ := eq_univ_of_forall hn
    have c := congrArg Finset.card e
    rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_coe,card_univ] at c
    omega
  obtain ⟨b,hb⟩ := outside
  let F := contrast f b
  let S (j : ↥J) := F '' Set.range (R j.val)
  have contains (j : ↥J) : (1 : Matrix ↥J ↥J ℝ) j ∈ span ℝ (S j) := by
    have hh := Submodule.apply_mem_span_image_of_mem_span F (span_point j)
    have ne : f j ≠ b := fun e => hb (mem_image.mpr ⟨j,mem_univ _,e⟩)
    have eq : F (Pi.single (f j) (1:ℝ)) = (1 : Matrix ↥J ↥J ℝ) j := by
      funext k
      change (Pi.single (f j) (1:ℝ) : τ → ℝ) (f k) - (Pi.single (f j) (1:ℝ) : τ → ℝ) b = _
      by_cases he : j=k
      · subst k; simp [Pi.single_apply,ne,Matrix.one_apply]
      · simp [Pi.single_apply,ne,Matrix.one_apply,he,fun h => he (f.injective h)]
    exact eq ▸ hh
  by_contra! allbad
  have vanish (B : Matrix ↥J ↥J ℝ) (hB : ∀ i, B i ∈ S i) : B.det=0 := by
    have choices (i : ↥J) : ∃ a, F (R i.val a) = B i := by
      obtain ⟨r,⟨a,rfl⟩,ha⟩ := hB i
      exact ⟨a,ha⟩
    choose v hv using choices
    let a (i : ι) : A i := if hi : i ∈ J then v ⟨i,hi⟩ else Classical.choice inferInstance
    by_contra hn
    apply allbad a
    apply free_of_minor _ J f b
    convert! hn using 2
    ext i j
    have hi : a i.val = v i := by simp [a,i.property]
    change R i.val (a i.val) (f j) - R i.val (a i.val) b = B i j
    rw [hi]
    exact congrFun (hv i) j
  have h := det_span S vanish (1 : Matrix ↥J ↥J ℝ) contains
  simp at h

end Menu

end

section

open Finset Combinatorics
namespace Menu

variable {τ ι : Type*} [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]

def composed {A : ι → Type*} {η : Type*} [Fintype η]
    (K : ∀ i, A i → τ → ℝ) (base : ι → τ → ℝ) (v : η → (i : ι) → τ → A i) (i : ι) (t : τ) :=
  base i t * ∏ e, cubeAtom (K i) (v e i) t

theorem simultaneous (T : ι → Finset τ) {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (K : ∀ i, A i → τ → ℝ)
    (pos : ∀ i a t, t ∈ T i → 0 < K i a t)
    (dist : ∀ i t, t ∈ T i → ∀ u ∈ T i, t ≠ u → ∃ a b, K i a t/K i a u ≠ K i b t/K i b u) :
    ∃ (η : Type) (_ : Fintype η), ∀ base : ι → τ → ℝ,
      (∀ i t, t ∈ T i → 0 < base i t) → (∀ i t, t ∉ T i → base i t = 0) →
      ∃ v : η → (i : ι) → τ → A i, ∀ J : Finset ι,
        J.card < Fintype.card τ → Matched T J → Free (composed K base v) J := by
  classical
  let U := (i : ι) → τ → A i
  obtain ⟨η,inst,hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension U (Finset ι)
  letI : Fintype η := inst
  refine ⟨η,inst,?_⟩
  intro base hpos hout
  by_contra! bad
  choose C small matched fail using bad
  obtain ⟨l,J,mono⟩ := hHJ C
  let defaultU : U := fun i _ => Classical.choice inferInstance
  let D : Finset η := univ.filter (fun e => l.idxFun e = none)
  have hd : 0 < D.card := Finset.card_pos.mpr ⟨l.proper.choose,by simp [D,l.proper.choose_spec]⟩
  let fixed (i : ι) (t : τ) := ∏ e ∈ Dᶜ, cubeAtom (K i) (l defaultU e i) t
  let weight (i : ι) (t : τ) := base i t * fixed i t
  let R (i : ι) (b : τ → A i) (t : τ) := weight i t * ∏ j, K i (b j) t ^ D.card
  have same (b : U) : composed K base (l b) = fun i => R i (b i) := by
    funext i t
    unfold composed
    rw [← Finset.prod_mul_prod_compl D]
    have varying : (∏ e ∈ D, cubeAtom (K i) (l b e i) t) = ∏ j, K i (b i j) t ^ D.card := by
      calc
        _ = ∏ _e ∈ D, cubeAtom (K i) (b i) t := by
          apply prod_congr rfl; intro e he
          rw [l.apply_none b e (mem_filter.mp he).2]
        _ = _ := by rw [prod_const]; simp [cubeAtom,Finset.prod_pow]
    have stable : (∏ e ∈ Dᶜ, cubeAtom (K i) (l b e i) t) = fixed i t := by
      apply prod_congr rfl
      intro e he
      have hs : l.idxFun e ≠ none := fun h => (mem_compl.mp he) (mem_filter.mpr ⟨mem_univ _,h⟩)
      obtain ⟨x,hx⟩ := Option.ne_none_iff_exists.mp hs
      rw [show l b e = x from Combinatorics.Line.apply_some hx.symm,show l defaultU e = x from Combinatorics.Line.apply_some hx.symm]
    rw [varying,stable]
    dsimp only [R,weight]
    ring
  have sel := matched (l defaultU)
  have sz := small (l defaultU)
  rw [mono] at sel sz
  obtain ⟨f,hf⟩ := sel
  have spans (j : ↥J) : Pi.single (f j) (1:ℝ) ∈ Submodule.span ℝ (Set.range (R j.val)) := by
    apply row_span (T j.val) (K j.val) (pos j.val) (dist j.val) D.card hd (weight j.val)
    · intro t ht
      exact mul_pos (hpos _ _ ht) (Finset.prod_pos (fun _ _ =>
        Finset.prod_pos (fun _ _ => pos _ _ t ht)))
    · intro b t _
      rfl
    · intro b t ht
      simp [R,weight,hout _ _ ht]
    · exact hf j
  obtain ⟨b,hb⟩ := can_measure J f sz R spans
  have no := fail (l b)
  rw [mono,same] at no
  exact no hb

end Menu

end

section

open Finset
namespace Menu

theorem eventual_menu (n slots : ℕ) (hn : 0 < n) (N : Fin slots → Finset (Fin (2*n)))
    (hnames : ∀ i, 3 ≤ (N i).card) :
    ∃ M : ℕ, ∀ l, M ≤ l+2 → ∃ w : Fin slots → Fin (l+2) → Fin (2*n),
      Function.Injective w ∧ (∀ i, univ.image (w i) = N i) ∧ ∀ r < 2*n-1,
        worst (fun i t => (StripModel.mass l n (w i) t : ℝ)) r =
        prediction (fun i => univ \ N i) r := by
  classical
  let τ := Fin (2*n)
  let ι := Fin slots
  let T (i : ι) := univ \ N i
  let A (i : ι) := ↥(N i)
  have two (i : ι) : ∃ a ∈ N i, ∃ b ∈ N i, a ≠ b := one_lt_card.mp (by have := hnames i; omega)
  choose a ha b hb hne using two
  letI (i : ι) : Nonempty (A i) := ⟨⟨a i,ha i⟩⟩
  let K (i : ι) (z : A i) (t : τ) := kernel z.val t
  have kp (i z) (t : τ) (ht : t ∈ T i) : 0 < K i z t :=
    kernel_pos (fun he => (mem_sdiff.mp ht).2 (he ▸ z.property))
  have ds (i : ι) (t : τ) (ht : t ∈ T i) (u : τ) (hu : u ∈ T i) (ne : t ≠ u) :
      ∃ x y : A i, K i x t/K i x u ≠ K i y t/K i y u := by
    obtain ⟨x,hx,y,hy,sep⟩ := distinguishes (N i) (hnames i) ne (mem_sdiff.mp ht).2 (mem_sdiff.mp hu).2
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,sep⟩
  obtain ⟨η,inst,make⟩ := simultaneous T K kp ds
  letI : Fintype η := inst
  let start := 1+slots+2*n+Fintype.card η*(2*n)
  refine ⟨start,?_⟩
  intro l enough
  let pad := l+2-start
  let B := (Unit ⊕ ι) ⊕ (τ ⊕ Fin pad)
  let D := B ⊕ (η × τ)
  have card : Fintype.card D = l+2 := by
    simp only [D,B,ι,τ,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin]
    dsimp [pad,start] at *
    omega
  let e : Fin (l+2) ≃ D := (Fintype.equivFinOfCardEq card).symm
  let fixed (i : ι) : B → τ := Sum.elim
    (Sum.elim (fun _ => a i) (fun j => if i=j then b i else a i))
    (Sum.elim (fun t => if t ∈ N i then t else a i) (fun _ => a i))
  have mem_fixed (i : ι) (j : B) : fixed i j ∈ N i := by
    rcases j with (_|j) | (t|_)
    · exact ha i
    · change (if i=j then b i else a i) ∈ N i
      split <;> first | exact ha i | exact hb i
    · change (if t ∈ N i then t else a i) ∈ N i
      split <;> first | assumption | exact ha i
    · exact ha i
  have names_fixed (i : ι) (t : τ) (ht : t ∈ N i) : fixed i (.inr (.inl t)) = t := by
    simp [fixed,ht]
  let base (i : ι) (t : τ) : ℝ := (3:ℝ)^(l+3) * ∏ j : B, kernel (fixed i j) t
  have pbase (i : ι) (t : τ) (ht : t ∈ T i) : 0 < base i t := by
    apply mul_pos (by positivity)
    exact Finset.prod_pos (fun j _ => kernel_pos (fun he => (mem_sdiff.mp ht).2 (he ▸ mem_fixed i j)))
  have obase (i : ι) (t : τ) (ht : t ∉ T i) : base i t = 0 := by
    have hN : t ∈ N i := by simpa [T] using ht
    have he : (∏ j : B, kernel (fixed i j) t) = 0 := by
      apply prod_eq_zero (mem_univ (Sum.inr (Sum.inl t) : B))
      rw [names_fixed i t hN]; simp [kernel]
    simp [base,he]
  obtain ⟨v,good⟩ := make base pbase obase
  let out (i : ι) : D → τ := Sum.elim (fixed i) (fun z => (v z.1 i z.2).val)
  let w (i : ι) (j : Fin (l+2)) := out i (e j)
  have code (i : ι) (j : D) : w i (e.symm j) = out i j := by simp [w]
  have inject : Function.Injective w := by
    intro i j h
    by_contra ne
    have h0 := congrFun h (e.symm (.inl (.inl (.inl ()))))
    simp only [code] at h0
    change a i = a j at h0
    have h1 := congrFun h (e.symm (.inl (.inl (.inr i))))
    simp only [code] at h1
    change (if i=i then b i else a i) = (if j=i then b j else a j) at h1
    simp [Ne.symm ne] at h1
    exact hne i (h0.trans h1.symm)
  have used (i : ι) : univ.image (w i) = N i := by
    ext t
    constructor
    · intro ht; obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      change out i (e j) ∈ N i
      rcases e j with x | z
      · exact mem_fixed i x
      · exact (v z.1 i z.2).property
    · intro ht
      exact mem_image.mpr ⟨e.symm (.inl (.inr (.inl t))),mem_univ _,(code _ _).trans (names_fixed _ _ ht)⟩
  have measure_eq : (fun i t => (StripModel.mass l n (w i) t : ℝ)) = composed K base v := by
    funext i t
    rw [masses hn]
    have reindex := e.prod_comp (fun j : D => kernel (out i j) t)
    change (3:ℝ)^(l+3) * (∏ j, kernel (out i (e j)) t) = _
    rw [reindex,Fintype.prod_sum_type,Fintype.prod_prod_type]
    dsimp only [composed,K,base,cubeAtom,out,Sum.elim_inl,Sum.elim_inr]
    ring
  refine ⟨w,inject,used,?_⟩
  intro r hr
  apply le_antisymm
  · rw [measure_eq]
    apply upper_of_match
    intro J hJ matchJ
    apply good J _ matchJ
    simp only [τ,Fintype.card_fin]
    omega
  · apply universal_lower
    intro i t ht
    have inm : t ∈ N i := by simpa [T] using ht
    rw [← used i] at inm
    obtain ⟨j,_,rfl⟩ := mem_image.mp inm
    exact_mod_cast mass_vanish l n hn (w i) j

end Menu

end

namespace Menu

theorem image_eq_any {α β : Type*} {d e : DecidableEq β} (s : Finset α) (f : α → β) :
    @Finset.image _ _ d f s = @Finset.image _ _ e f s := by
  have same : d=e := Subsingleton.elim _ _
  subst e
  rfl

end Menu

end PEqualNP.Outside.L_lib_2734

set_option maxHeartbeats 1200000 in
theorem PEqualNP.Outside.L_lib_2734 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k slots : Nat,
  let n := k+1
  let p := 2*n
  ∀ names : Fin slots → Finset (Fin p), (∀ i, 3 ≤ (names i).card) →
  ∃ M : Nat, ∀ length : Nat,
    let m := length+2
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
    let readOut := fun (w : Fin m → Fin p) (x : Fin p → ℝ) =>
      ∑ t : Fin p, x t * (mass w t : ℝ)
    let used := fun (w : Fin m → Fin p) => Finset.univ.image w
    let worst := fun (word : Fin slots → Fin m → Fin p) (r : Nat) =>
      let free := fun (J : Finset (Fin slots)) =>
        ∀ y : Fin slots → ℝ, ∃ x : Fin p → ℝ, (∑ t, x t) = 0 ∧
          ∀ i ∈ J, readOut (word i) x = y i
      let low := fun (I : Finset (Fin slots)) => ∀ J ∈ I.powerset, J.card = r+1 → ¬ free J
      (((Finset.univ : Finset (Fin slots)).powerset).filter low).sup Finset.card
    let pred := fun (r : Nat) =>
      min slots (((((Finset.univ : Finset (Fin p)).powerset).filter (fun T => T.card ≤ r))).sup
        (fun T => ((Finset.univ : Finset (Fin slots)).filter (fun i =>
          ((Finset.univ : Finset (Fin p)) \ names i) ⊆ T)).card + (r - T.card)))
    let fits := fun (word : Fin slots → Fin m → Fin p) =>
      Function.Injective word ∧ ∀ i, used (word i) = names i
    (∀ word, fits word → ∀ r < p-1, pred r ≤ worst word r) ∧
      (M ≤ m → ∃ word, fits word ∧ ∀ r < p-1, worst word r = pred r)) := by
  classical
  dsimp only
  intro k slots names hn
  obtain ⟨M,works⟩ := PEqualNP.Outside.L_lib_2734.Menu.eventual_menu (k+1) slots (Nat.succ_pos k) names hn
  refine ⟨M,?_⟩
  intro l
  constructor
  · exact PEqualNP.Outside.L_lib_2734.Menu.lower_actual k slots names hn l
  · intro length
    obtain ⟨w,inject,used,eqs⟩ := works l length
    refine ⟨w,⟨inject,fun i => (PEqualNP.Outside.L_lib_2734.Menu.image_eq_any _ _).trans (used i)⟩,?_⟩
    intro r hr
    have h := eqs r hr
    simp only [PEqualNP.Outside.L_lib_2734.Menu.worst,PEqualNP.Outside.L_lib_2734.Menu.Free,PEqualNP.Outside.L_lib_2734.Menu.prediction,PEqualNP.Outside.L_lib_2734.Menu.inside,Fintype.card_fin] at h
    convert! h using 1
    · apply congrArg (fun s : Finset (Finset (Fin slots)) => s.sup Finset.card)
      apply PEqualNP.Outside.L_lib_2734.Menu.filter_eq_any
      intro I
      rfl
    · congr! 8 <;> first | apply Subsingleton.elim | congr 1 <;> apply Subsingleton.elim
