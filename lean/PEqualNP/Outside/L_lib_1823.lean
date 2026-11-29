import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1823

def seg (b : Bool) (r : Nat) : Fin 3 :=
  if r = 0 then 2 else if b then (if r % 2 = 1 then 0 else 1) else (if r % 2 = 1 then 1 else 0)

def tl (n : Nat) : Fin 3 := if n % 2 = 1 then 0 else 2

def col (t : Nat) (W : Nat → Bool) (v : Nat) : Fin 3 :=
  if v < 5 * t then seg (W (v / 5)) (v % 5) else tl (v - 5 * t)

def hh (t : Nat) : Nat := 5 * t + Fintype.card ((Fin t × Bool) × (Fin t × Bool))

def off : Bool → Bool → Nat
  | false, false => 0
  | false, true => 1
  | true, true => 2
  | true, false => 3

theorem off_lt (b c : Bool) : off b c < 4 := by cases b <;> cases c <;> decide

theorem off_inj : ∀ b c b' c' : Bool, off b c = off b' c' → b = b' ∧ c = c' := by decide

noncomputable def cellN (t : Nat) (i j : Fin t × Bool) : Nat :=
  (Fintype.equivFin ((Fin t × Bool) × (Fin t × Bool)) (i, j)).val

theorem cellN_lt (t : Nat) (i j : Fin t × Bool) :
    cellN t i j < Fintype.card ((Fin t × Bool) × (Fin t × Bool)) :=
  (Fintype.equivFin ((Fin t × Bool) × (Fin t × Bool)) (i, j)).isLt

noncomputable def port (t : Nat) (i j : Fin t × Bool) : Fin (hh t + 1) :=
  if i.1 = j.1 then ⟨5 * i.1.val + 1 + off i.2 j.2, by
      have := off_lt i.2 j.2; have := i.1.isLt; unfold hh; omega⟩
  else ⟨5 * t + 1 + cellN t i j, by have := cellN_lt t i j; unfold hh; omega⟩

def A (t : Nat) (v : Fin (hh t + 1)) (c : Fin 3) : Bool :=
  decide (c = col t (fun _ => false) v.val ∨ c = col t (fun _ => true) v.val)

def Good (t : Nat) (f : Fin (hh t + 1) → Fin 3) : Prop :=
  (∀ e : Fin (hh t), f e.castSucc ≠ f e.succ) ∧ ∀ v, A t v (f v) = true

def Marks (t : Nat) (f : Fin (hh t + 1) → Fin 3) (π : Fin t × Bool → Fin t × Bool) : Prop :=
  ∀ i j, f (port t i j) = 1 ↔ π i = j

def Move (t : Nat) (step : (Fin (hh t + 1) → Fin 3) → Fin (hh t) → Int)
    (a b : Fin (hh t + 1) → Fin 3) : Prop :=
  ∃ p : Fin (hh t + 1) → Fin 4,
    (∀ v, (b v).val = ((a v).val + 2 * (p v).val) % 3) ∧
    ∀ e, step b e - step a e = 2 * (((p e.succ).val : Int) - ((p e.castSucc).val : Int))

def sv (x y : Fin 3) : Int := if (x.val + 1) % 3 = y.val then 1 else -1

theorem seg_zero (b : Bool) : seg b 0 = 2 := by cases b <;> decide

theorem seg_ne : ∀ b : Bool, ∀ r, r < 4 → seg b r ≠ seg b (r + 1) := by decide

theorem seg4_ne : ∀ b : Bool, seg b 4 ≠ 2 := by decide

theorem seg_next : ∀ b : Bool, ∀ r, 1 ≤ r → r < 4 → ∀ x : Fin 3,
    (x = seg false (r + 1) ∨ x = seg true (r + 1)) → seg b r ≠ x → x = seg b (r + 1) := by
  decide

theorem seg_ne1 : ∀ b : Bool, ∀ r, 1 ≤ r → r < 5 → (seg b r = 1 ↔ (r = 1 ∨ r = 3) ≠ (b = true)) := by
  decide

theorem tl_ne (n : Nat) : tl n ≠ tl (n + 1) := by
  unfold tl
  by_cases h : n % 2 = 1
  · rw [if_pos h, if_neg (by omega)]; decide
  · rw [if_neg h, if_pos (by omega)]; decide

theorem tl_ne1 (n : Nat) : tl n ≠ 1 := by
  unfold tl; split_ifs <;> decide

theorem col_blk (t : Nat) (W : Nat → Bool) (k r : Nat) (hk : k < t) (hr : r < 5) :
    col t W (5 * k + r) = seg (W k) r := by
  unfold col
  rw [if_pos (by omega), show (5 * k + r) / 5 = k by omega, show (5 * k + r) % 5 = r by omega]

theorem col_five (t : Nat) (W : Nat → Bool) (m : Nat) (hm : m ≤ t) : col t W (5 * m) = 2 := by
  unfold col
  by_cases h : 5 * m < 5 * t
  · rw [if_pos h, show 5 * m % 5 = 0 by omega, seg_zero]
  · rw [if_neg h, show 5 * m - 5 * t = 0 by omega]; decide

theorem col_tail (t : Nat) (W : Nat → Bool) (v : Nat) (hv : 5 * t ≤ v) :
    col t W v = tl (v - 5 * t) := by
  unfold col; rw [if_neg (by omega)]

theorem col_agree (t : Nat) (W W' : Nat → Bool) (n : Nat)
    (h : n < 5 * t → n % 5 ≠ 0 → W (n / 5) = W' (n / 5)) : col t W n = col t W' n := by
  unfold col
  by_cases h1 : n < 5 * t
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : n % 5 = 0
    · rw [h2, seg_zero, seg_zero]
    · rw [h h1 h2]
  · rw [if_neg h1, if_neg h1]

theorem col_proper (t : Nat) (W : Nat → Bool) (n : Nat) : col t W n ≠ col t W (n + 1) := by
  by_cases h : n < 5 * t
  · have hn : n = 5 * (n / 5) + n % 5 := by omega
    have hk : n / 5 < t := by omega
    by_cases hr : n % 5 < 4
    · rw [hn, col_blk t W _ _ hk (by omega), show 5 * (n / 5) + n % 5 + 1 = 5 * (n / 5) + (n % 5 + 1)
        by omega, col_blk t W _ _ hk (by omega)]
      exact seg_ne _ _ hr
    · rw [hn, col_blk t W _ _ hk (by omega), show 5 * (n / 5) + n % 5 + 1 = 5 * (n / 5 + 1)
        by omega, col_five t W _ (by omega), show n % 5 = 4 by omega]
      exact seg4_ne _
  · rw [col_tail t W n (by omega), col_tail t W (n + 1) (by omega),
      show n + 1 - 5 * t = n - 5 * t + 1 by omega]
    exact tl_ne _

theorem col_allowed (t : Nat) (W : Nat → Bool) (n : Nat) :
    col t W n = col t (fun _ => false) n ∨ col t W n = col t (fun _ => true) n := by
  unfold col
  split_ifs
  · cases W (n / 5)
    · left; rfl
    · right; rfl
  · left; rfl

theorem good_col (t : Nat) (W : Nat → Bool) : Good t (fun v => col t W v.val) := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · simp only [Fin.coe_castSucc, Fin.val_succ]
    exact col_proper t W e.val
  · simp only [A, decide_eq_true_eq]
    exact col_allowed t W v.val

def Wof (t : Nat) (f : Fin (hh t + 1) → Fin 3) (k : Nat) : Bool :=
  if hk : 5 * k + 1 < hh t + 1 then decide (f ⟨5 * k + 1, hk⟩ = 0) else false

theorem good_eq (t : Nat) (f : Fin (hh t + 1) → Fin 3) (hf : Good t f) :
    ∀ v, f v = col t (Wof t f) v.val := by
  have hA : ∀ n (hn : n < hh t + 1),
      f ⟨n, hn⟩ = col t (fun _ => false) n ∨ f ⟨n, hn⟩ = col t (fun _ => true) n := by
    intro n hn
    have := hf.2 ⟨n, hn⟩
    simpa [A] using this
  have hP : ∀ n (hn : n + 1 < hh t + 1), f ⟨n, by omega⟩ ≠ f ⟨n + 1, hn⟩ := by
    intro n hn
    have := hf.1 ⟨n, by omega⟩
    simpa using this
  have h1 : ∀ k, k < t → ∀ hn : 5 * k + 1 < hh t + 1, f ⟨5 * k + 1, hn⟩ = seg (Wof t f k) 1 := by
    intro k hk hn
    have hW : Wof t f k = decide (f ⟨5 * k + 1, hn⟩ = 0) := dif_pos hn
    rcases hA _ hn with h | h <;> rw [col_blk t _ k 1 hk (by norm_num)] at h <;> rw [hW, h] <;> decide
  have hnext : ∀ k, k < t → ∀ r, 1 ≤ r → r < 4 → ∀ hn : 5 * k + (r + 1) < hh t + 1,
      f ⟨5 * k + r, by omega⟩ = seg (Wof t f k) r →
      f ⟨5 * k + (r + 1), hn⟩ = seg (Wof t f k) (r + 1) := by
    intro k hk r hr1 hr4 hn hprev
    have hA' := hA _ hn
    rw [col_blk t _ k (r + 1) hk (by omega), col_blk t _ k (r + 1) hk (by omega)] at hA'
    have hP' := hP (5 * k + r) hn
    rw [hprev] at hP'
    exact seg_next (Wof t f k) r hr1 hr4 _ hA' hP'
  intro v
  by_cases hv : v.val < 5 * t ∧ v.val % 5 ≠ 0
  · obtain ⟨hv1, hv2⟩ := hv
    have hk : v.val / 5 < t := by omega
    have key : ∀ r, 1 ≤ r → r < 5 → ∀ hn : 5 * (v.val / 5) + r < hh t + 1,
        f ⟨5 * (v.val / 5) + r, hn⟩ = seg (Wof t f (v.val / 5)) r := by
      intro r hr1 hr5 hn
      generalize v.val / 5 = k at *
      interval_cases r
      · exact h1 k hk _
      · exact hnext k hk 1 (by norm_num) (by norm_num) _ (h1 k hk _)
      · exact hnext k hk 2 (by norm_num) (by norm_num) _
          (hnext k hk 1 (by norm_num) (by norm_num) _ (h1 k hk _))
      · exact hnext k hk 3 (by norm_num) (by norm_num) _ (hnext k hk 2 (by norm_num) (by norm_num) _
          (hnext k hk 1 (by norm_num) (by norm_num) _ (h1 k hk _)))
    have e1 : f v = f ⟨5 * (v.val / 5) + v.val % 5, by omega⟩ :=
      congrArg f (Fin.ext (by simp only [Fin.val_mk]; omega))
    have e2 : col t (Wof t f) v.val = col t (Wof t f) (5 * (v.val / 5) + v.val % 5) :=
      congrArg _ (by omega)
    rw [e1, e2, col_blk t _ _ _ hk (by omega)]
    exact key _ (by omega) (by omega) _
  · have hfix : ∀ W W' : Nat → Bool, col t W v.val = col t W' v.val := by
      intro W W'
      apply col_agree
      intro h1 h2
      exact absurd ⟨h1, h2⟩ hv
    rcases hA v.val v.isLt with h | h
    · exact h.trans (hfix _ _)
    · exact h.trans (hfix _ _)

theorem port_blk (t : Nat) (k : Fin t) (b c : Bool) :
    (port t (k, b) (k, c)).val = 5 * k.val + (1 + off b c) := by
  simp only [port, if_true]
  omega

theorem marks_col (t : Nat) (W : Nat → Bool) (π : Fin t × Bool → Fin t × Bool)
    (hπ : ∀ i, π i = (i.1, xor (W i.1.val) i.2)) : Marks t (fun v => col t W v.val) π := by
  intro i j
  rw [hπ]
  obtain ⟨k, b⟩ := i
  obtain ⟨k', c⟩ := j
  by_cases hkk : k = k'
  · subst hkk
    simp only [port_blk, Prod.mk.injEq, true_and]
    rw [col_blk t W k.val _ k.isLt (by have := off_lt b c; omega),
      seg_ne1 _ _ (by omega) (by have := off_lt b c; omega)]
    generalize W k.val = a
    revert a b c
    decide
  · have hp : (port t (k, b) (k', c)).val = 5 * t + 1 + cellN t (k, b) (k', c) := by
      simp only [port, hkk, if_false]
    simp only [hp]
    rw [col_tail t W _ (by omega)]
    apply iff_of_false (tl_ne1 _)
    intro h
    exact hkk (congrArg Prod.fst h)

theorem marks_unique (t : Nat) (f : Fin (hh t + 1) → Fin 3) (π π' : Fin t × Bool → Fin t × Bool)
    (h : Marks t f π) (h' : Marks t f π') : ∀ i, π i = π' i := by
  intro i
  exact (h i (π' i)).1 ((h' i (π' i)).2 rfl)

theorem conj1 (t : Nat) :
    Function.Injective (fun ij : (Fin t × Bool) × (Fin t × Bool) => port t ij.1 ij.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only at h
  have hv := congrArg Fin.val h
  by_cases h1 : i.1 = j.1 <;> by_cases h2 : i'.1 = j'.1
  · have e1 : (port t i j).val = 5 * i.1.val + 1 + off i.2 j.2 := by simp only [port, h1, if_true]
    have e2 : (port t i' j').val = 5 * i'.1.val + 1 + off i'.2 j'.2 := by
      simp only [port, h2, if_true]
    rw [e1, e2] at hv
    have o1 := off_lt i.2 j.2
    have o2 := off_lt i'.2 j'.2
    have hk : i.1 = i'.1 := Fin.ext (by omega)
    obtain ⟨hb, hc⟩ := off_inj _ _ _ _ (by omega : off i.2 j.2 = off i'.2 j'.2)
    have hi : i = i' := Prod.ext hk hb
    have hj : j = j' := Prod.ext (by rw [← h1, ← h2, hk]) hc
    rw [hi, hj]
  · have e1 : (port t i j).val = 5 * i.1.val + 1 + off i.2 j.2 := by simp only [port, h1, if_true]
    have e2 : (port t i' j').val = 5 * t + 1 + cellN t i' j' := by simp only [port, h2, if_false]
    rw [e1, e2] at hv
    have := off_lt i.2 j.2
    have := i.1.isLt
    omega
  · have e1 : (port t i j).val = 5 * t + 1 + cellN t i j := by simp only [port, h1, if_false]
    have e2 : (port t i' j').val = 5 * i'.1.val + 1 + off i'.2 j'.2 := by
      simp only [port, h2, if_true]
    rw [e1, e2] at hv
    have := off_lt i'.2 j'.2
    have := i'.1.isLt
    omega
  · have e1 : (port t i j).val = 5 * t + 1 + cellN t i j := by simp only [port, h1, if_false]
    have e2 : (port t i' j').val = 5 * t + 1 + cellN t i' j' := by simp only [port, h2, if_false]
    rw [e1, e2] at hv
    have hc : cellN t i j = cellN t i' j' := by omega
    exact (Fintype.equivFin _).injective (Fin.ext hc)

theorem conj2 (t : Nat) (f : Fin (hh t + 1) → Fin 3) (hf : Good t f) :
    ∃ w : Fin t → Bool, ∀ π : Fin t × Bool → Fin t × Bool,
      (∀ i, π i = (i.1, xor (w i.1) i.2)) → Marks t f π := by
  refine ⟨fun k => Wof t f k.val, fun π hπ => ?_⟩
  have hfe : f = fun v => col t (Wof t f) v.val := funext (good_eq t f hf)
  rw [hfe]
  exact marks_col t _ π hπ

theorem conj3 (t : Nat) (w : Fin t → Bool) :
    ∃ f : Fin (hh t + 1) → Fin 3, Good t f ∧ ∀ π : Fin t × Bool → Fin t × Bool,
      (∀ i, π i = (i.1, xor (w i.1) i.2)) → Marks t f π := by
  let W : Nat → Bool := fun n => if h : n < t then w ⟨n, h⟩ else false
  refine ⟨fun v => col t W v.val, good_col t W, fun π hπ => marks_col t W π ?_⟩
  intro i
  rw [hπ]
  simp [W, i.1.isLt]

def pr (m : Nat) : Fin 4 := if 5 ≤ m then 3 else if m % 2 = 1 then 1 else 2

def pf (s n : Nat) : Fin 4 := if n ≤ 5 * s then 0 else pr (n - 5 * s)

theorem pf_le (s n : Nat) (h : n ≤ 5 * s) : pf s n = 0 := by
  unfold pf; rw [if_pos h]

theorem pf_ge (s n : Nat) (h : 5 * s + 5 ≤ n) : pf s n = 3 := by
  unfold pf pr; rw [if_neg (show ¬ n ≤ 5 * s by omega), if_pos (show 5 ≤ n - 5 * s by omega)]

theorem pf_blk (s r : Nat) : pf s (5 * s + r) = pf 0 r := by
  unfold pf
  by_cases h0 : r = 0
  · subst h0; simp
  rw [if_neg (show ¬ (5 * s + r ≤ 5 * s) by omega), if_neg (show ¬ (r ≤ 5 * 0) by omega),
    show 5 * s + r - 5 * s = r by omega, show r - 5 * 0 = r by omega]

theorem flip_tab : ∀ r, r < 4 →
    sv (seg true r) (seg true (r + 1)) - sv (seg false r) (seg false (r + 1)) =
      2 * (((pf 0 (r + 1)).val : Int) - ((pf 0 r).val : Int)) := by
  decide

theorem flip_tab4 :
    sv (seg true 4) 2 - sv (seg false 4) 2 = 2 * (((pf 0 5).val : Int) - ((pf 0 4).val : Int)) := by
  decide

theorem flip_col : ∀ r, 1 ≤ r → r ≤ 4 →
    (seg true r).val = ((seg false r).val + 2 * (pf 0 r).val) % 3 := by
  decide

theorem move_refl (t : Nat) (step : (Fin (hh t + 1) → Fin 3) → Fin (hh t) → Int)
    (a : Fin (hh t + 1) → Fin 3) : Move t step a a := by
  refine ⟨fun _ => 0, fun v => ?_, fun e => ?_⟩
  · have := (a v).isLt
    simp only [Fin.val_zero]
    omega
  · simp

theorem move_flip (t : Nat) (step : (Fin (hh t + 1) → Fin 3) → Fin (hh t) → Int)
    (hstep : ∀ f e, step f e = sv (f e.castSucc) (f e.succ))
    (W W' : Nat → Bool) (s : Nat) (hs : s < t) (hW : ∀ k, k ≠ s → W k = W' k)
    (h0 : W s = false) (h1 : W' s = true) :
    Move t step (fun v => col t W v.val) (fun v => col t W' v.val) := by
  have agree : ∀ n, (n ≤ 5 * s ∨ 5 * s + 5 ≤ n) → col t W n = col t W' n := by
    intro n hn
    apply col_agree
    intro _ h2
    exact hW _ (by omega)
  refine ⟨fun v => pf s v.val, fun v => ?_, fun e => ?_⟩
  · simp only []
    by_cases ha : v.val ≤ 5 * s
    · rw [agree _ (Or.inl ha), pf_le _ _ ha]
      have := (col t W' v.val).isLt
      simp only [Fin.val_zero]
      omega
    by_cases hb : 5 * s + 5 ≤ v.val
    · rw [agree _ (Or.inr hb), pf_ge _ _ hb]
      have := (col t W' v.val).isLt
      simp only [show ((3 : Fin 4) : Nat) = 3 from rfl]
      omega
    have hvv : v.val = 5 * s + (v.val - 5 * s) := by omega
    rw [hvv, col_blk t W s _ hs (by omega), col_blk t W' s _ hs (by omega), h0, h1,
      pf_blk s _]
    exact flip_col _ (by omega) (by omega)
  · rw [hstep, hstep]
    simp only [Fin.coe_castSucc, Fin.val_succ]
    by_cases ha : e.val + 1 ≤ 5 * s
    · rw [agree _ (Or.inl (by omega)), agree (e.val + 1) (Or.inl ha), pf_le _ _ ha,
        pf_le _ _ (by omega)]
      simp
    by_cases hb : 5 * s + 5 ≤ e.val
    · rw [agree _ (Or.inr hb), agree (e.val + 1) (Or.inr (by omega)), pf_ge _ _ hb,
        pf_ge _ _ (by omega)]
      simp
    have hee : e.val = 5 * s + (e.val - 5 * s) := by omega
    generalize hr : e.val - 5 * s = r at hee
    rw [hee, col_blk t W s _ hs (by omega), col_blk t W' s _ hs (by omega), h0, h1,
      pf_blk s _, show 5 * s + r + 1 = 5 * s + (r + 1) by omega, pf_blk s _]
    by_cases hr4 : r < 4
    · rw [col_blk t W s _ hs (by omega), col_blk t W' s _ hs (by omega), h0, h1]
      exact flip_tab r hr4
    · have : r = 4 := by omega
      subst this
      rw [show 5 * s + (4 + 1) = 5 * (s + 1) by omega, col_five t W _ (by omega),
        col_five t W' _ (by omega)]
      exact flip_tab4

def fN (t : Nat) (f : Fin (hh t + 1) → Fin 3) (n : Nat) : Fin 3 :=
  if hn : n < hh t + 1 then f ⟨n, hn⟩ else 0

def Phi (t : Nat) (f : Fin (hh t + 1) → Fin 3) : Int :=
  ∑ n ∈ Finset.range (5 * t), sv (fN t f n) (fN t f (n + 1))

theorem phi_move (t : Nat) (step : (Fin (hh t + 1) → Fin 3) → Fin (hh t) → Int)
    (hstep : ∀ f e, step f e = sv (f e.castSucc) (f e.succ))
    (a b : Fin (hh t + 1) → Fin 3) (hm : Move t step a b) : Phi t b - Phi t a ≤ 6 := by
  obtain ⟨p, -, hp⟩ := hm
  let P : Nat → Int := fun n => if hn : n < hh t + 1 then ((p ⟨n, hn⟩).val : Int) else 0
  have key : ∀ n ∈ Finset.range (5 * t),
      sv (fN t b n) (fN t b (n + 1)) - sv (fN t a n) (fN t a (n + 1)) = 2 * (P (n + 1) - P n) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hn1 : n < hh t := by unfold hh; omega
    have := hp ⟨n, hn1⟩
    rw [hstep, hstep] at this
    simp only [Fin.castSucc_mk, Fin.succ_mk] at this
    simp only [fN, P, dif_pos (show n < hh t + 1 by omega), dif_pos (show n + 1 < hh t + 1 by omega)]
    exact this
  have hsum : Phi t b - Phi t a = 2 * (P (5 * t) - P 0) := by
    unfold Phi
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl key, ← Finset.mul_sum,
      Finset.sum_range_sub]
  have hP : ∀ n, 0 ≤ P n ∧ P n ≤ 3 := by
    intro n
    simp only [P]
    split_ifs with hn
    · have := (p ⟨n, hn⟩).isLt
      omega
    · omega
  have := hP (5 * t)
  have := hP 0
  omega

theorem phi_col (t : Nat) (W : Nat → Bool) (b : Bool) (hW : ∀ k, k < t → W k = b) :
    Phi t (fun v => col t W v.val) = (if b then 3 else -3) * t := by
  have e1 : Phi t (fun v => col t W v.val) =
      ∑ n ∈ Finset.range (5 * t), sv (col t W n) (col t W (n + 1)) := by
    unfold Phi
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    simp only [fN, dif_pos (show n < hh t + 1 by unfold hh; omega),
      dif_pos (show n + 1 < hh t + 1 by unfold hh; omega)]
  rw [e1]
  have blk : ∀ m, m + 1 ≤ t → ∀ x ∈ Finset.range 5,
      sv (col t W (5 * m + x)) (col t W (5 * m + x + 1)) = sv (seg b x) (seg b ((x + 1) % 5)) := by
    intro m hm x hx
    rw [Finset.mem_range] at hx
    rw [col_blk t W m x (by omega) hx, hW m (by omega)]
    by_cases hx4 : x < 4
    · rw [show 5 * m + x + 1 = 5 * m + (x + 1) by omega, col_blk t W m (x + 1) (by omega)
        (by omega), hW m (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [show 5 * m + x + 1 = 5 * (m + 1) by omega, col_five t W _ hm,
        show (x + 1) % 5 = 0 by omega, seg_zero]
  have tab : ∀ b : Bool, ∑ x ∈ Finset.range 5, sv (seg b x) (seg b ((x + 1) % 5)) =
      if b then 3 else -3 := by decide
  have ind : ∀ m, m ≤ t → ∑ n ∈ Finset.range (5 * m), sv (col t W n) (col t W (n + 1)) =
      (if b then 3 else -3) * m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [show 5 * (m + 1) = 5 * m + 5 by ring, Finset.sum_range_add, ih (by omega),
        Finset.sum_congr rfl (blk m hm), tab]
      push_cast
      ring
  exact ind t le_rfl

theorem phi_end (t : Nat) (f : Fin (hh t + 1) → Fin 3) (hf : Good t f) (b : Bool)
    (hm : Marks t f (fun i => (i.1, xor b i.2))) : Phi t f = (if b then 3 else -3) * t := by
  have hfe : f = fun v => col t (Wof t f) v.val := funext (good_eq t f hf)
  have hm' := marks_col t (Wof t f) _ (fun i => rfl)
  rw [← hfe] at hm'
  have hu := marks_unique t f _ _ hm hm'
  rw [hfe]
  apply phi_col
  intro k hk
  have := hu (⟨k, hk⟩, false)
  simp only [Prod.mk.injEq, true_and, Bool.xor_false] at this
  exact this.symm

theorem conj4_lower (t : Nat) (step : (Fin (hh t + 1) → Fin 3) → Fin (hh t) → Int)
    (hstep : ∀ f e, step f e = sv (f e.castSucc) (f e.succ)) (d : Nat)
    (F : Fin (d + 1) → Fin (hh t + 1) → Fin 3) (hg : ∀ s, Good t (F s))
    (h0 : Marks t (F 0) id) (h1 : Marks t (F (Fin.last d)) (fun i => (i.1, !i.2)))
    (hmv : ∀ s : Fin d, Move t step (F s.castSucc) (F s.succ)) : t ≤ d := by
  have p0 : Phi t (F 0) = -3 * t := by
    have e : (fun i : Fin t × Bool => (i.1, xor false i.2)) = id := by funext i; simp
    have := phi_end t (F 0) (hg 0) false (by rw [e]; exact h0)
    simpa using this
  have p1 : Phi t (F (Fin.last d)) = 3 * t := by
    have e : (fun i : Fin t × Bool => (i.1, xor true i.2)) = (fun i => (i.1, !i.2)) := by
      funext i; simp
    have := phi_end t (F (Fin.last d)) (hg _) true (by rw [e]; exact h1)
    simpa using this
  have tel : ∀ m (hm : m ≤ d), Phi t (F ⟨m, by omega⟩) - Phi t (F 0) ≤ 6 * m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h2 := phi_move t step hstep _ _ (hmv ⟨m, by omega⟩)
      simp only [Fin.castSucc_mk, Fin.succ_mk] at h2
      have h3 := ih (by omega)
      push_cast
      linarith
  have := tel d le_rfl
  have hl : (⟨d, by omega⟩ : Fin (d + 1)) = Fin.last d := rfl
  rw [hl, p0, p1] at this
  omega

theorem conj4_upper (t : Nat) (step : (Fin (hh t + 1) → Fin 3) → Fin (hh t) → Int)
    (hstep : ∀ f e, step f e = sv (f e.castSucc) (f e.succ)) (d : Nat) (htd : t ≤ d) :
    ∃ F : Fin (d + 1) → Fin (hh t + 1) → Fin 3, (∀ s, Good t (F s)) ∧ Marks t (F 0) id ∧
      Marks t (F (Fin.last d)) (fun i => (i.1, !i.2)) ∧
      ∀ s : Fin d, Move t step (F s.castSucc) (F s.succ) := by
  refine ⟨fun s v => col t (fun k => decide (k < s.val)) v.val, fun s => good_col t _, ?_, ?_, ?_⟩
  · apply marks_col
    intro i
    simp
  · apply marks_col
    intro i
    simp [Nat.lt_of_lt_of_le i.1.isLt htd]
  · intro s
    simp only [Fin.coe_castSucc, Fin.val_succ]
    by_cases hs : s.val < t
    · apply move_flip t step hstep _ _ s.val hs
      · intro k hk
        by_cases h : k < s.val
        · simp [h, show k < s.val + 1 by omega]
        · simp [h, show ¬ k < s.val + 1 by omega]
      · simp
      · simp
    · have he : (fun v : Fin (hh t + 1) => col t (fun k => decide (k < s.val + 1)) v.val) =
          (fun v => col t (fun k => decide (k < s.val)) v.val) := by
        funext v
        apply col_agree
        intro h1 _
        have : v.val / 5 < s.val := by omega
        simp [this, show v.val / 5 < s.val + 1 by omega]
      rw [he]
      exact move_refl t step _

theorem conj4 (t : Nat) (step : (Fin (hh t + 1) → Fin 3) → Fin (hh t) → Int)
    (hstep : ∀ f e, step f e = sv (f e.castSucc) (f e.succ)) (d : Nat) :
    (∃ F : Fin (d + 1) → Fin (hh t + 1) → Fin 3, (∀ s, Good t (F s)) ∧ Marks t (F 0) id ∧
      Marks t (F (Fin.last d)) (fun i => (i.1, !i.2)) ∧
      ∀ s : Fin d, Move t step (F s.castSucc) (F s.succ)) ↔ t ≤ d := by
  constructor
  · rintro ⟨F, hg, h0, h1, hmv⟩
    exact conj4_lower t step hstep d F hg h0 h1 hmv
  · exact conj4_upper t step hstep d

end PEqualNP.Outside.L_lib_1823

theorem PEqualNP.Outside.L_lib_1823 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ t : Nat, 0 < t →
      let R := Fin t × Bool
      let flip := fun i : R => (i.1, !i.2)
      ∃ (h : Nat) (port : R → R → Fin (h+1)) (A : Fin (h+1) → Fin 3 → Bool),
        let V := Fin (h+1)
        let proper := fun f : V → Fin 3 => ∀ e : Fin h, f e.castSucc ≠ f e.succ
        let good := fun f : V → Fin 3 => proper f ∧ ∀ v, A v (f v) = true
        let step := fun (f : V → Fin 3) (e : Fin h) =>
          if ((f e.castSucc).val+1) % 3 = (f e.succ).val then (1 : Int) else -1
        let move := fun (a b : V → Fin 3) => ∃ p : V → Fin 4,
          (∀ v, (b v).val = ((a v).val+2*(p v).val) % 3) ∧
          ∀ e, step b e - step a e = 2*(((p e.succ).val : Int) - ((p e.castSucc).val : Int))
        let marks := fun (f : V → Fin 3) (π : R → R) => ∀ i j, f (port i j) = 1 ↔ π i = j
        Function.Injective (fun ij : R × R => port ij.1 ij.2) ∧
        (∀ f, good f → ∃ w : Fin t → Bool,
          marks f (fun i => (i.1, if w i.1 then !i.2 else i.2))) ∧
        (∀ w : Fin t → Bool, ∃ f, good f ∧
          marks f (fun i => (i.1, if w i.1 then !i.2 else i.2))) ∧
        ∀ d : Nat, (∃ F : Fin (d+1) → V → Fin 3,
          (∀ s, good (F s)) ∧ marks (F 0) id ∧ marks (F (Fin.last d)) flip ∧
          ∀ s : Fin d, move (F s.castSucc) (F s.succ)) ↔ t ≤ d := by
  intro t _ R flip
  refine ⟨PEqualNP.Outside.L_lib_1823.hh t, PEqualNP.Outside.L_lib_1823.port t,
    PEqualNP.Outside.L_lib_1823.A t, ?_⟩
  intro V proper good step move marks
  have hstep : ∀ f e, step f e = PEqualNP.Outside.L_lib_1823.sv (f e.castSucc) (f e.succ) := by
    intro f e
    simp only [step, PEqualNP.Outside.L_lib_1823.sv]
    split_ifs <;> rfl
  refine ⟨PEqualNP.Outside.L_lib_1823.conj1 t, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨w, hw⟩ := PEqualNP.Outside.L_lib_1823.conj2 t f hf
    exact ⟨w, hw _ (fun i => by cases hwi : w i.1 <;> simp [hwi])⟩
  · intro w
    obtain ⟨f, hf, hw⟩ := PEqualNP.Outside.L_lib_1823.conj3 t w
    exact ⟨f, hf, hw _ (fun i => by cases hwi : w i.1 <;> simp [hwi])⟩
  · intro d
    exact PEqualNP.Outside.L_lib_1823.conj4 t step hstep d
