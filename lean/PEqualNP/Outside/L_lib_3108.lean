import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3108_aux

namespace Ladder


abbrev Word := Nat → Fin 3

def Up (a c : Fin 3) := (a.val + 1) % 3 = c.val

def Valid (b : Nat) (A : Word) := ∀ j < b, A j ≠ A (j+1)

noncomputable def pref (A : Word) (j : Nat) : Nat := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact ((Finset.range j).filter (fun i => Up (A i) (A (i+1)))).card

noncomputable def options (b l : Nat) (A B : Word) : Finset Nat := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact (Finset.range (l+1)).filter (fun t =>
    (((A 0).val : Int) + 2*(t : Int) - (l : Int)) % 3 = ((B 0).val : Int) ∧
    ∀ j ≤ b, 0 ≤ (t : Int) + (pref B j : Int) - (pref A j : Int) ∧
      (t : Int) + (pref B j : Int) - (pref A j : Int) ≤ (l : Int))

def Occurs (b l : Nat) (A B : Word) (t : Nat) : Prop :=
  ∃ f : Nat → Nat → Fin 3,
    (∀ j ≤ b, f 0 j = A j ∧ f l j = B j) ∧
    (∀ i < l, ∀ j ≤ b, f i j ≠ f (i+1) j) ∧ (∀ i ≤ l, ∀ j < b, f i j ≠ f i (j+1)) ∧
    pref (fun i => f i 0) l = t

lemma pref_zero (A : Word) : pref A 0 = 0 := by
  classical
  simp [pref]

lemma pref_succ (A : Word) (j : Nat) :
    pref A (j+1) = pref A j + (if ((A j).val + 1) % 3 = (A (j+1)).val then 1 else 0) := by
  classical
  by_cases h : Up (A j) (A (j+1))
  · have he : ((A j).val + 1) % 3 = (A (j+1)).val := h
    simp [pref, Finset.range_add_one, Finset.filter_insert, h, he]
  · have he : ¬ ((A j).val + 1) % 3 = (A (j+1)).val := h
    simp [pref, Finset.range_add_one, Finset.filter_insert, h, he]

def rise (a c : Fin 3) : Nat := if (a.val + 1) % 3 = c.val then 1 else 0

theorem square_rises : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ d → c ≠ d →
    rise a b + rise b d = rise a c + rise c d := by decide

theorem color_step : ∀ a c : Fin 3, a ≠ c →
    (((a.val : Int) + 2 * (rise a c : Int) - 1) % 3) = (c.val : Int) := by decide

theorem pref_add_rise (A : Nat → Fin 3) (j : Nat) :
    pref A (j+1) = pref A j + rise (A j) (A (j+1)) := pref_succ A j

theorem adjacent_row_rises (F G : Nat → Fin 3) (b : Nat)
    (hF : ∀ j < b, F j ≠ F (j+1)) (hG : ∀ j < b, G j ≠ G (j+1))
    (hFG : ∀ j ≤ b, F j ≠ G j) (j : Nat) (hj : j ≤ b) :
    pref F j + rise (F j) (G j) = rise (F 0) (G 0) + pref G j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    have hj' : j < b := by omega
    have ha := ih (by omega)
    have hb := square_rises (F j) (F (j+1)) (G j) (G (j+1))
      (hF j hj') (hFG j (by omega)) (hFG (j+1) hj) (hG j hj')
    rw [pref_add_rise F j, pref_add_rise G j]
    omega

theorem grid_rises (f : Nat → Nat → Fin 3) (b l : Nat)
    (hv : ∀ i < l, ∀ j ≤ b, f i j ≠ f (i+1) j)
    (hh : ∀ i ≤ l, ∀ j < b, f i j ≠ f i (j+1))
    (i j : Nat) (hi : i ≤ l) (hj : j ≤ b) :
    pref (f 0) j + pref (fun k => f k j) i =
      pref (fun k => f k 0) i + pref (f i) j := by
  induction i with
  | zero => simp [pref]
  | succ i ih =>
    have hi' : i < l := by omega
    have ha := ih (by omega)
    have hb := adjacent_row_rises (f i) (f (i+1)) b (hh i (by omega)) (hh _ hi) (hv i hi') j hj
    rw [pref_add_rise (fun k => f k j) i, pref_add_rise (fun k => f k 0) i]
    omega

theorem color_from_rises (F : Nat → Fin 3) (l : Nat) (hv : ∀ i < l, F i ≠ F (i+1)) :
    (((F 0).val : Int) + 2 * (pref F l : Int) - (l : Int)) % 3 = ((F l).val : Int) := by
  induction l with
  | zero =>
    have h := (F 0).isLt
    simp only [pref, Finset.range_zero, Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, mul_zero, add_zero, sub_zero]
    omega
  | succ l ih =>
    have ha := ih (fun i hi => hv i (by omega))
    have hb := color_step (F l) (F (l+1)) (hv l (by omega))
    rw [pref_add_rise]
    push_cast
    omega

theorem pref_congr (F G : Nat → Fin 3) (b : Nat) (h : ∀ j ≤ b, F j = G j) (j : Nat)
    (hj : j ≤ b) : pref F j = pref G j := by
  induction j with
  | zero => simp [pref]
  | succ j ih =>
    rw [pref_add_rise, pref_add_rise, ih (by omega), h j (by omega), h _ hj]

lemma pref_bounds (A : Word) {j b : Nat} (h : j ≤ b) :
    pref A j ≤ pref A b ∧ pref A b ≤ pref A j + (b-j) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [pref_succ]
    split <;> omega

theorem pref_le_length (F : Word) (j : Nat) : pref F j ≤ j := by
  simpa only [pref_zero, zero_add, Nat.sub_zero] using (pref_bounds F (Nat.zero_le j)).2

theorem necessary {b l : Nat} {A B : Word} (_ha : Valid b A) (_hb : Valid b B) {t : Nat}
    (ht : Occurs b l A B t) : t ∈ options b l A B := by
  classical
  obtain ⟨f, he, hv, hh, hcount⟩ := ht
  have h0 := he 0 (Nat.zero_le b)
  have hmod := color_from_rises (fun i => f i 0) l (fun i hi => hv i hi 0 (by omega))
  change (((f 0 0).val : Int) + 2 * (pref (fun i => f i 0) l : Int) - (l : Int)) % 3 =
    ((f l 0).val : Int) at hmod
  rw [h0.1, h0.2, hcount] at hmod
  have htbound := pref_le_length (fun i => f i 0) l
  rw [hcount] at htbound
  simp only [options, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, hmod, ?_⟩
  intro j hj
  have grid := grid_rises f b l hv hh l j (le_refl l) hj
  rw [pref_congr (f 0) A b (fun k hk => (he k hk).1) j hj,
    pref_congr (f l) B b (fun k hk => (he k hk).2) j hj, hcount] at grid
  have hcol := pref_le_length (fun i => f i j) l
  omega

def color (x : Int) : Fin 3 := ⟨(x % 3).toNat, by omega⟩

theorem color_eq (x : Int) (a : Fin 3) : color x = a ↔ x % 3 = (a.val : Int) := by
  rw [Fin.ext_iff]
  change (x % 3).toNat = a.val ↔ _
  omega

theorem color_ne (x y : Int) (h : y = x + 1 ∨ y = x - 1) : color x ≠ color y := by
  intro hh
  have he := (color_eq x (color y)).mp hh
  have hy := (color_eq y (color y)).mp rfl
  omega

theorem color_up (x y : Int) (h : y = x + 1 ∨ y = x - 1) :
    Up (color x) (color y) ↔ y = x+1 := by
  unfold Up color
  change ((x % 3).toNat + 1) % 3 = (y % 3).toNat ↔ _
  omega

theorem recover_word (b : Nat) (A : Word) (ha : Valid b A) (x : Int)
    (hx : x % 3 = ((A 0).val : Int)) :
    ∀ j ≤ b, color (x + 2 * (pref A j : Int) - (j : Int)) = A j := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa [pref, color_eq] using hx
  | succ j ih =>
    intro hj
    have h0 := (color_eq _ _).mp (ih (by omega))
    have hn : (A j).val ≠ (A (j+1)).val := fun e => ha j (by omega) (Fin.ext e)
    have ha0 := (A j).isLt
    have ha1 := (A (j+1)).isLt
    rw [color_eq, pref_succ]
    by_cases h : ((A j).val + 1) % 3 = (A (j+1)).val
    · simp only [h, ite_true, Nat.cast_succ]
      omega
    · simp only [h, ite_false, add_zero, Nat.cast_succ]
      omega

theorem sufficient {b l : Nat} {A B : Word} (ha : Valid b A) (hb : Valid b B)
    {t : Nat} (ht : t ∈ options b l A B) : Occurs b l A B t := by
  classical
  simp only [options, Finset.mem_filter] at ht
  obtain ⟨hrt, hres, hbox⟩ := ht
  have htl : t ≤ l := by simpa using Finset.mem_range.mp hrt
  let k (i j : Nat) : Int := min ((pref A j : Int) + i) ((t : Int) + pref B j)
  let z (i j : Nat) : Int := ((A 0).val : Int) + 2 * k i j - i - j
  let f (i j : Nat) := color (z i j)
  have pstep (w : Word) (j : Nat) :
      (pref w j : Int) ≤ pref w (j+1) ∧
      (pref w (j+1) : Int) ≤ (pref w j : Int) + 1 := by
    rw [pref_succ]
    split <;> push_cast <;> omega
  have vstep (i j : Nat) :
      z (i+1) j = z i j + 1 ∨ z (i+1) j = z i j - 1 := by
    dsimp [z, k]
    omega
  have hstep (i j : Nat) :
      z i (j+1) = z i j + 1 ∨ z i (j+1) = z i j - 1 := by
    have hp := pstep A j
    have hq := pstep B j
    dsimp [z, k]
    omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hl, hu⟩ := hbox j hj
    have e0 : k 0 j = (pref A j : Int) := by dsimp [k]; omega
    have e1 : k l j = (t : Int) + pref B j := by dsimp [k]; omega
    constructor
    · change color (((A 0).val : Int) + 2 * k 0 j - 0 - j) = A j
      rw [e0, sub_zero]
      apply recover_word b A ha _ _ j hj
      have hh := (A 0).isLt
      omega
    · change color (((A 0).val : Int) + 2 * k l j - l - j) = B j
      rw [e1]
      convert recover_word b B hb _ hres j hj using 2; ring
  · intro i _ j _
    exact color_ne _ _ (vstep i j)
  · intro i _ j _
    exact color_ne _ _ (hstep i j)
  · have e (i : Nat) : Up (f i 0) (f (i+1) 0) ↔ i < t := by
      change Up (color (z i 0)) (color (z (i+1) 0)) ↔ _
      rw [color_up _ _ (vstep i 0)]
      simp only [z, k, pref_zero, Nat.cast_zero, zero_add, add_zero, sub_zero, Nat.cast_add,
        Nat.cast_one]
      omega
    unfold pref
    calc
      _ = (Finset.range t).card := by
        apply congrArg Finset.card
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        rw [e]
        omega
      _ = _ := Finset.card_range _

def step (u v : Fin 3) : Int := if (u.val + 1) % 3 = v.val then 1 else -1

theorem steps_eq (A : Word) (h : Nat) :
    (∑ j ∈ Finset.range h, step (A j) (A (j+1))) = 2*(pref A h : Int) - h := by
  induction h with
  | zero => simp [pref_zero]
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, pref_succ]
    by_cases h' : ((A h).val + 1) % 3 = (A (h+1)).val <;> simp [step, h'] <;> omega

theorem local_iff {A B : Word} {H t : Nat} (ha : Valid 1 A) (hb : Valid 1 B) :
    Occurs 1 H A B t ↔ t ≤ H ∧
      (((A 0).val : Int) + 2*(t : Int) - H) % 3 = (B 0).val ∧
      0 ≤ (t : Int) + pref B 1 - pref A 1 ∧ (t : Int) + pref B 1 - pref A 1 ≤ H := by
  classical
  constructor
  · intro h
    have h' := necessary ha hb h
    simp only [options, Finset.mem_filter, Finset.mem_range] at h'
    exact ⟨by omega, h'.2.1, h'.2.2 1 le_rfl⟩
  · rintro ⟨hl, hmod, hb0, hb1⟩
    apply sufficient ha hb
    simp only [options, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hmod, ?_⟩
    intro j hj
    interval_cases j
    · simp only [pref_zero, Nat.cast_zero, add_zero, sub_zero]
      omega
    · exact ⟨hb0,hb1⟩

end Ladder

abbrev Row := Nat → Fin 3
abbrev Marks := Fin 4 → Nat → Fin 3
abbrev Frame := Nat → Row

def bot (H : Nat → Nat) (i : Nat) := 1 + ∑ j ∈ Finset.range i, (H j + 1)
def markX (i : Fin 4) := if i.val < 2 then i.val else i.val+1
def markY (n : Nat) (H : Nat → Nat) (j : Nat) :=
  if j = 0 then 0 else if j = 2*n+1 then bot H n else
    bot H ((j-1)/2) + (if j % 2=0 then H ((j-1)/2) else 0)
def liveAt (n : Nat) (H : Nat → Nat) (x y : Nat) :=
  ∀ i < n, ¬ (x = 2 ∧ bot H i < y ∧ y < bot H i+H i)

def leftRail (r : Row) : Ladder.Word := fun j => r (1-j)
def rightRail (r : Row) : Ladder.Word := fun j => r (3+j)
def crossRow (r : Row) : Int :=
  ∑ j ∈ Finset.range 2, Ladder.step (r (1+j)) (r (2+j))

def frameOK (n : Nat) (C : Marks) (R : Frame) : Prop :=
  (∀ j ≤ 2*n+1, ∀ x < 4, R j x ≠ R j (x+1)) ∧
  (∀ i ≤ n, ∀ x ≤ 4, R (2*i) x ≠ R (2*i+1) x) ∧
  (∀ i : Fin 4, ∀ j ≤ 2*n+1, R j (markX i) = C i j)

def holeWind (H : Nat) (a b : Row) (w : Int) : Prop :=
  ∃ l r : Nat, Ladder.Occurs 1 H (leftRail a) (leftRail b) l ∧
    Ladder.Occurs 1 H (rightRail a) (rightRail b) r ∧
    crossRow a - crossRow b + 2*((r : Int)-l) = 6*w

def modelFits (n : Nat) (M H : Nat → Nat) (C : Marks) (z : Nat → Int) : Prop :=
  ∃ R : Frame, frameOK n C R ∧ ∃ shift : Int, ∀ i < n, ∃ w : Int,
    (w-z i) % (M i : Int) = shift % (M i : Int) ∧
    holeWind (H i) (R (2*i+1)) (R (2*i+2)) w

def physicalFits (n : Nat) (M H : Nat → Nat) (C : Marks) (z : Nat → Int) : Prop :=
  ∃ f : Nat → Nat → Fin 3,
    (∀ x ≤ 4, ∀ y ≤ bot H n, liveAt n H x y →
      (x < 4 → liveAt n H (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < bot H n → liveAt n H x (y+1) → f x y ≠ f x (y+1))) ∧
    (∀ i : Fin 4, ∀ j ≤ 2*n+1, f (markX i) (markY n H j) = C i j) ∧
    ∃ shift : Int, ∀ i < n, ∃ w : Int,
      (w-z i) % (M i : Int) = shift % (M i : Int) ∧
      (∑ j ∈ Finset.range 2, (Ladder.step (f (1+j) (bot H i)) (f (2+j) (bot H i)) -
        Ladder.step (f (1+j) (bot H i+H i)) (f (2+j) (bot H i+H i)))) +
      (∑ j ∈ Finset.range (H i), (Ladder.step (f 3 (bot H i+j)) (f 3 (bot H i+j+1)) -
        Ladder.step (f 1 (bot H i+j)) (f 1 (bot H i+j+1)))) = 6*w

theorem railValid {a : Row} (ha : ∀ x < 4, a x ≠ a (x+1)) :
    Ladder.Valid 1 (leftRail a) ∧ Ladder.Valid 1 (rightRail a) := by
  constructor <;> intro j hj <;> have h0 : j = 0 := by omega
  · subst j
    exact (ha 0 (by decide)).symm
  · subst j
    exact ha 3 (by decide)

theorem cross_eq (a : Row) :
    crossRow a = Ladder.step (a 1) (a 2) + Ladder.step (a 2) (a 3) := by
  simp [crossRow, Finset.sum_range_succ]

namespace Geometry

theorem bot_zero (H : Nat → Nat) : bot H 0 = 1 := by simp [bot]

theorem bot_next (H : Nat → Nat) (i : Nat) :
    bot H (i+1) = bot H i + H i + 1 := by
  simp only [bot, Finset.sum_range_succ]
  omega

theorem bot_mono (H : Nat → Nat) : StrictMono (bot H) :=
  strictMono_nat_of_lt_succ fun i => by rw [bot_next]; omega

theorem bot_pos (H : Nat → Nat) (i : Nat) : 0 < bot H i := by
  have h := (bot_mono H).monotone (Nat.zero_le i)
  rw [bot_zero] at h
  omega

theorem between {H : Nat → Nat} {i j : Nat} (h : i < j) :
    bot H i + H i < bot H j := by
  have b := (bot_mono H).monotone (Nat.succ_le_iff.mpr h)
  rw [bot_next] at b
  omega

def owns (H : Nat → Nat) (n y i : Nat) :=
  i < n ∧ bot H i ≤ y ∧ y ≤ bot H i + H i

theorem own_unique {H : Nat → Nat} {n y i j : Nat} (a : owns H n y i)
    (b : owns H n y j) : i = j := by
  rcases a with ⟨_,al,ar⟩
  rcases b with ⟨_,bl,br⟩
  rcases lt_trichotomy i j with h | h | h
  · have := between (H := H) h
    omega
  · exact h
  · have := between (H := H) h
    omega

theorem own_exists {H : Nat → Nat} {n y : Nat} (lo : 0 < y) (hi : y < bot H n) :
    ∃ i, owns H n y i := by
  induction n with
  | zero => rw [bot_zero] at hi; omega
  | succ n ih =>
    by_cases hy : y < bot H n
    · obtain ⟨i,il,a,b⟩ := ih hy
      exact ⟨i,by omega,a,b⟩
    · rw [bot_next] at hi
      exact ⟨n,by omega,by omega,by omega⟩

noncomputable def assemble (H : Nat → Nat) (n : Nat) (lower upper : Nat → Fin 3)
    (slab : Nat → Nat → Nat → Fin 3) (x y : Nat) : Fin 3 := by
  classical
  exact if h : ∃ i, owns H n y i then slab h.choose x (y - bot H h.choose)
    else if y = 0 then lower x else upper x

theorem assemble_on {H : Nat → Nat} {n i k : Nat} (hi : i < n) (hk : k ≤ H i)
    (lower upper : Nat → Fin 3) (slab : Nat → Nat → Nat → Fin 3) (x : Nat) :
    assemble H n lower upper slab x (bot H i+k) = slab i x k := by
  classical
  have ow : owns H n (bot H i+k) i := ⟨hi,by omega,by omega⟩
  have ex : ∃ j, owns H n (bot H i+k) j := ⟨i,ow⟩
  have eq := own_unique ex.choose_spec ow
  simp [assemble,ex,eq]

theorem assemble_zero (H : Nat → Nat) (n : Nat) (lower upper : Nat → Fin 3)
    (slab : Nat → Nat → Nat → Fin 3) (x : Nat) : assemble H n lower upper slab x 0 = lower x := by
  classical
  have no : ¬ ∃ i, owns H n 0 i := by
    rintro ⟨i,_,le,_⟩
    have := bot_pos H i
    omega
  simp [assemble,no]

theorem assemble_end (H : Nat → Nat) (n : Nat) (lower upper : Nat → Fin 3)
    (slab : Nat → Nat → Nat → Fin 3) (x : Nat) :
    assemble H n lower upper slab x (bot H n) = upper x := by
  classical
  have no : ¬ ∃ i, owns H n (bot H n) i := by
    rintro ⟨i,il,_,le⟩
    have := between (H := H) il
    omega
  simp [assemble,no,Nat.ne_of_gt (bot_pos H n)]


theorem mark_lo (n : Nat) (H : Nat → Nat) : markY n H 0 = 0 := by simp [markY]
theorem mark_hi (n : Nat) (H : Nat → Nat) : markY n H (2*n+1) = bot H n := by
  simp [markY]
theorem mark_bottom {n i : Nat} (H : Nat → Nat) (hi : i < n) :
    markY n H (2*i+1) = bot H i := by
  have h₀ : 2*i+1 ≠ 0 := by omega
  have h₁ : 2*i+1 ≠ 2*n+1 := by omega
  have h₂ : (2*i+1-1)/2 = i := by omega
  have h₃ : (2*i+1) % 2 ≠ 0 := by omega
  simp only [markY, ite_eq_right h₀, ite_eq_right h₁, h₂, ite_eq_right h₃, Nat.add_zero]
theorem mark_top {n i : Nat} (H : Nat → Nat) (_hi : i < n) :
    markY n H (2*i+2) = bot H i + H i := by
  have d : (2*i+2-1)/2 = i := by omega
  have h₀ : 2*i+2 ≠ 0 := by omega
  have h₁ : 2*i+2 ≠ 2*n+1 := by omega
  have h₂ : (2*i+2) % 2 = 0 := by omega
  simp only [markY,ite_eq_right h₀,ite_eq_right h₁,d,h₂,ite_true]
theorem mark_bridge {n i : Nat} (H : Nat → Nat) (hi : i ≤ n) :
    markY n H (2*i+1) = markY n H (2*i)+1 := by
  cases i with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, mark_lo]
    by_cases e : n=0
    · subst n; simp [markY,bot_zero]
    · exact (mark_bottom H (show 0 < n by omega)).trans (bot_zero H)
  | succ i =>
    have e : 2*(i+1) = 2*i+2 := by omega
    rw [e,mark_top H (by omega)]
    by_cases last : i+1=n
    · have hh : 2*i+2+1=2*n+1 := by omega
      rw [hh,mark_hi,← last,bot_next]
    · rw [← e,mark_bottom H (by omega),bot_next]

theorem uncut {n x y : Nat} {H : Nat → Nat} (hx : x≠2) : liveAt n H x y := by
  intro i _ h; exact hx h.1
theorem live_floor (n : Nat) (H : Nat → Nat) (x : Nat) : liveAt n H x 0 := by
  intro j _ h; omega
theorem live_end (n : Nat) (H : Nat → Nat) (x : Nat) : liveAt n H x (bot H n) := by
  intro j jn h
  have := between (H:=H) jn
  omega
theorem live_bottom {n i : Nat} (H : Nat → Nat) (x : Nat) : liveAt n H x (bot H i) := by
  intro j _ h
  by_cases e : j < i
  · have := between (H:=H) e
    omega
  · have b := (bot_mono H).monotone (show i ≤ j by omega)
    omega
theorem live_top {n i : Nat} (H : Nat → Nat) (x : Nat) : liveAt n H x (bot H i+H i) := by
  intro j _ h
  rcases lt_trichotomy j i with e|e|e
  · have := between (H:=H) e
    omega
  · subst j; omega
  · have := between (H:=H) e
    omega
theorem mark_cases {n j : Nat} (hj : j ≤ 2*n+1) :
    j=0 ∨ j=2*n+1 ∨ ∃ i < n, j=2*i+1 ∨ j=2*i+2 := by
  by_cases z : j=0
  · exact Or.inl z
  by_cases last : j=2*n+1
  · exact Or.inr (Or.inl last)
  exact Or.inr (Or.inr ⟨(j-1)/2,by omega,by omega⟩)
theorem mark_live {n j : Nat} (H : Nat → Nat) (x : Nat) (hj : j ≤ 2*n+1) :
    liveAt n H x (markY n H j) ∧ markY n H j ≤ bot H n := by
  rcases mark_cases hj with rfl|rfl|⟨i,il,rfl|rfl⟩
  · exact ⟨live_floor n H x,by simp [markY]⟩
  · rw [mark_hi]; exact ⟨live_end n H x,le_rfl⟩
  · rw [mark_bottom H il]
    exact ⟨live_bottom H x,(bot_mono H).monotone (by omega)⟩
  · rw [mark_top H il]
    exact ⟨live_top H x,Nat.le_of_lt (between il)⟩

def winding (f : Nat → Nat → Fin 3) (y h : Nat) : Int :=
    (∑ j ∈ Finset.range 2, (Ladder.step (f (1+j) y) (f (2+j) y) -
        Ladder.step (f (1+j) (y+h)) (f (2+j) (y+h)))) +
      (∑ j ∈ Finset.range h, (Ladder.step (f 3 (y+j)) (f 3 (y+j+1)) -
        Ladder.step (f 1 (y+j)) (f 1 (y+j+1))))

theorem winding_eq (f : Nat → Nat → Fin 3) (y h : Nat) :
    winding f y h = crossRow (fun x => f x y) - crossRow (fun x => f x (y+h)) +
    2*((Ladder.pref (fun j => f 3 (y+j)) h : Int) - Ladder.pref (fun j => f 1 (y+j)) h) := by
  simp only [winding, crossRow, Finset.sum_sub_distrib]
  have r := Ladder.steps_eq (fun j => f 3 (y+j)) h
  have l := Ladder.steps_eq (fun j => f 1 (y+j)) h
  simp only [← Nat.add_assoc] at r l
  omega

abbrev ProperGrid (n : Nat) (H : Nat → Nat) (f : Nat → Nat → Fin 3) :=
    ∀ x ≤ 4, ∀ y ≤ bot H n, liveAt n H x y →
      (x < 4 → liveAt n H (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < bot H n → liveAt n H x (y+1) → f x y ≠ f x (y+1))

theorem physical_to_model {n : Nat} {M H : Nat → Nat} {C : Marks} {z : Nat → Int}
    (fit : physicalFits n M H C z) : modelFits n M H C z := by
  rcases fit with ⟨f, grid, marks, sh, winds⟩
  let R : Frame := fun j x => f x (markY n H j)
  refine ⟨R, ⟨?_, ?_, marks⟩, sh, ?_⟩
  · intro j hj x hx
    have a := mark_live H x hj
    exact (grid x (by omega) _ a.2 a.1).1 hx (mark_live H (x+1) hj).1
  · intro i hi x hx
    have p := mark_live H x (show 2*i ≤ 2*n+1 by omega)
    have q := mark_live H x (show 2*i+1 ≤ 2*n+1 by omega)
    have e := mark_bridge H hi
    dsimp [R]
    rw [e] at q ⊢
    exact (grid x hx _ p.2 p.1).2 (by omega) q.1
  · intro i hi
    obtain ⟨w,modulo,wind⟩ := winds i hi
    let y := bot H i
    have bound : y + H i < bot H n := between hi
    let l := fun j => f 1 (y+j)
    let r := fun j => f 3 (y+j)
    refine ⟨w,modulo,Ladder.pref l (H i),Ladder.pref r (H i),?_,?_,?_⟩
    · refine ⟨fun k j => f (1-j) (y+k), ?_, ?_, ?_, rfl⟩
      · intro j _
        simp [R,leftRail,y,mark_top H hi,mark_bottom H hi]
      · intro k hk j hj
        have h : 1-j ≠ 2 := by omega
        exact (grid (1-j) (by omega) (y+k) (by omega) (uncut h)).2 (by omega) (uncut h)
      · intro k hk j hj
        have je : j=0 := by omega
        subst j
        exact ((grid 0 (by decide) (y+k) (by omega) (uncut (by decide))).1 (by decide)
          (uncut (by decide))).symm
    · refine ⟨fun k j => f (3+j) (y+k), ?_, ?_, ?_, rfl⟩
      · intro j _
        simp [R,rightRail,y,mark_top H hi,mark_bottom H hi]
      · intro k hk j hj
        have h : 3+j ≠ 2 := by omega
        exact (grid (3+j) (by omega) (y+k) (by omega) (uncut h)).2 (by omega) (uncut h)
      · intro k hk j hj
        have je : j=0 := by omega
        subst j
        exact (grid 3 (by decide) (y+k) (by omega) (uncut (by decide))).1 (by decide)
          (uncut (by decide))
    · change winding f (bot H i) (H i) = 6*w at wind
      rw [winding_eq] at wind
      simpa only [R,mark_top H hi,mark_bottom H hi,l,r,y] using wind
structure Slab (h : Nat) (a b : Row) (w : Int) where
  F : Nat → Nat → Fin 3
  bot : ∀ x ≤ 4, F x 0 = a x
  top : ∀ x ≤ 4, F x h = b x
  hor : ∀ k ≤ h, ∀ x < 4, (x ≠ 1 ∧ x ≠ 2 ∨ k = 0 ∨ k = h) →
    F x k ≠ F (x+1) k
  ver : ∀ k < h, ∀ x ≤ 4, x ≠ 2 → F x k ≠ F x (k+1)
  wind : crossRow a - crossRow b +
    2*((Ladder.pref (F 3) h : Int)-Ladder.pref (F 1) h) = 6*w

theorem slab_of_wind {h : Nat} {a b : Row} {w : Int} (hp : 0 < h)
    (aval : ∀ x < 4, a x ≠ a (x+1)) (bval : ∀ x < 4, b x ≠ b (x+1))
    (hw : holeWind h a b w) : Nonempty (Slab h a b w) := by
  rcases hw with ⟨l,r,⟨L,le,lv,lh,lc⟩,⟨Q,qe,qv,qh,qc⟩,wind⟩
  let F : Nat → Nat → Fin 3 := fun x k =>
    match x with
    | 0 => L k 1
    | 1 => L k 0
    | 2 => if k=0 then a 2 else b 2
    | 3 => Q k 0
    | _ => Q k 1
  have bot' (x : Nat) (hx : x ≤ 4) : F x 0 = a x := by
    interval_cases x
    · exact (le 1 le_rfl).1
    · exact (le 0 (by decide)).1
    · simp [F]
    · exact (qe 0 (by decide)).1
    · exact (qe 1 le_rfl).1
  have top' (x : Nat) (hx : x ≤ 4) : F x h = b x := by
    interval_cases x
    · exact (le 1 le_rfl).2
    · exact (le 0 (by decide)).2
    · simp [F, Nat.ne_of_gt hp]
    · exact (qe 0 (by decide)).2
    · exact (qe 1 le_rfl).2
  refine ⟨⟨F,bot',top',?_,?_,?_⟩⟩
  · intro k hk x hx loc
    rcases loc with outer | rfl | rfl
    · have p : x = 0 ∨ x = 3 := by omega
      rcases p with rfl | rfl
      · exact (lh k hk 0 (by decide)).symm
      · exact qh k hk 0 (by decide)
    · rw [bot' x (by omega), bot' (x+1) (by omega)]
      exact aval x hx
    · rw [top' x (by omega), top' (x+1) (by omega)]
      exact bval x hx
  · intro k hk x hx outer
    have p : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by omega
    rcases p with rfl | rfl | rfl | rfl
    · exact lv k hk 1 le_rfl
    · exact lv k hk 0 (by decide)
    · exact qv k hk 0 (by decide)
    · exact qv k hk 1 le_rfl
  · change crossRow a - crossRow b +
      2*((Ladder.pref (fun k => Q k 0) h : Int)-Ladder.pref (fun k => L k 0) h) = 6*w
    rw [qc,lc]
    exact wind
theorem cross_agree {a b : Row} (eq : ∀ x ≤ 4, a x = b x) : crossRow a = crossRow b := by
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [eq (1+j) (by omega), eq (2+j) (by omega)]

theorem paste {n : Nat} {H : Nat → Nat} {R : Frame} {C : Marks} {w : Fin n → Int}
    (hn : 0 < n) (large : ∀ i < n, 2 ≤ H i) (fr : frameOK n C R)
    (S : ∀ i : Fin n, Slab (H i) (R (2*i.val+1)) (R (2*i.val+2)) (w i)) :
    ∃ f : Nat → Nat → Fin 3, ProperGrid n H f ∧
      (∀ j ≤ 2*n+1, ∀ x ≤ 4, f x (markY n H j) = R j x) ∧
      ∀ i : Fin n, winding f (bot H i) (H i) = 6*w i := by
  classical
  let all := fun (i x k : Nat) => if h : i < n then (S ⟨i,h⟩).F x k else 0
  let f := assemble H n (R 0) (R (2*n+1)) all
  have on (i : Nat) (hi : i < n) (k : Nat) (hk : k ≤ H i) (x : Nat) :
      f x (bot H i+k) = (S ⟨i,hi⟩).F x k := by
    simpa only [f,all,dite_eq_left hi] using assemble_on hi hk (R 0) (R (2*n+1)) all x
  have bound (j : Nat) (hj : j ≤ 2*n+1) (x : Nat) (hx : x ≤ 4) :
      f x (markY n H j) = R j x := by
    rcases mark_cases hj with rfl|rfl|⟨i,hi,rfl|rfl⟩
    · rw [mark_lo]; apply assemble_zero
    · rw [mark_hi]; apply assemble_end
    · rw [mark_bottom H hi]
      simpa only [Nat.add_zero] using (on i hi 0 (by omega) x).trans ((S ⟨i,hi⟩).bot x hx)
    · rw [mark_top H hi]
      exact (on i hi _ le_rfl x).trans ((S ⟨i,hi⟩).top x hx)
  have frameH (j : Nat) (hj : j ≤ 2*n+1) (x : Nat) (hx : x < 4) :
      f x (markY n H j) ≠ f (x+1) (markY n H j) := by
    rw [bound j hj x (by omega),bound j hj (x+1) (by omega)]
    exact fr.1 j hj x hx
  have frameV (i : Nat) (hi : i ≤ n) (x : Nat) (hx : x ≤ 4) :
      f x (markY n H (2*i)) ≠ f x (markY n H (2*i)+1) := by
    rw [← mark_bridge H hi,bound (2*i) (by omega) x hx,bound (2*i+1) (by omega) x hx]
    exact fr.2.1 i hi x hx
  refine ⟨f, ?_, bound, ?_⟩
  · intro x hx y hy live
    by_cases floor : y = 0
    · subst y
      constructor
      · intro lt _; exact frameH 0 (by omega) x lt
      · intro _ _; simpa only [Nat.mul_zero,mark_lo] using frameV 0 (by omega) x hx
    by_cases ceiling : y = bot H n
    · subst y
      constructor
      · intro lt _; simpa only [mark_hi] using frameH (2*n+1) le_rfl x lt
      · intro lt _; omega
    obtain ⟨i, hi, start, finish⟩ := own_exists (H:=H) (n:=n) (by omega : 0 < y) (by omega)
    let k := y - bot H i
    have yp : y = bot H i+k := by dsimp [k]; omega
    have kh : k ≤ H i := by dsimp [k]; omega
    constructor
    · intro lt next
      have permitted : (x≠1 ∧ x≠2 ∨ k=0 ∨ k=H i) := by
        by_cases b : k = 0
        · tauto
        by_cases t : k = H i
        · tauto
        left
        constructor
        · intro e
          exact next i hi ⟨by omega,by omega,by omega⟩
        · intro e
          exact live i hi ⟨e,by omega,by omega⟩
      rw [yp,on i hi k kh x,on i hi k kh (x+1)]
      exact (S ⟨i,hi⟩).hor k kh x lt permitted
    · intro ylt next
      by_cases top : k = H i
      · have eq : y = markY n H (2*(i+1)) := by
          rw [show 2*(i+1) = 2*i+2 by omega,mark_top H hi,yp,top]
        rw [eq]
        exact frameV (i+1) (by omega) x hx
      · have notMid : x ≠ 2 := by
          intro e
          have sz := large i hi
          by_cases kz : k=0
          · exact next i hi ⟨e,by omega,by omega⟩
          · exact live i hi ⟨e,by omega,by omega⟩
        rw [yp, Nat.add_assoc, on i hi k kh x, on i hi (k+1) (by omega) x]
        exact (S ⟨i,hi⟩).ver k (show k < H i by omega) x hx notMid
  · intro i
    rw [winding_eq]
    have botEq : crossRow (fun x => f x (bot H i)) = crossRow (R (2*i.val+1)) :=
      cross_agree (fun x hx => by simpa only [mark_bottom H i.isLt] using bound (2*i.val+1) (by omega) x hx)
    have topEq : crossRow (fun x => f x (bot H i+H i)) = crossRow (R (2*i.val+2)) :=
      cross_agree (fun x hx => by simpa only [mark_top H i.isLt] using bound (2*i.val+2) (by omega) x hx)
    have pr (x : Nat) : Ladder.pref (fun j => f x (bot H i+j)) (H i) = Ladder.pref ((S i).F x) (H i) :=
      Ladder.pref_congr _ _ (H i) (fun j hj => on i.val i.isLt j hj x) (H i) le_rfl
    rw [botEq,topEq,pr 3,pr 1]
    exact (S i).wind
theorem model_to_physical {n : Nat} {M H : Nat → Nat} {C : Marks} {z : Nat → Int}
    (hn : 0 < n) (large : ∀ i < n, 2 ≤ H i) (fit : modelFits n M H C z) :
    physicalFits n M H C z := by
  classical
  rcases fit with ⟨R, fr, sh, spec⟩
  choose w congr wind using (fun i : Fin n => spec i.val i.isLt)
  let S (i : Fin n) := Classical.choice (slab_of_wind (by have := large i.val i.isLt; omega)
    (fr.1 (2*i.val+1) (by omega)) (fr.1 (2*i.val+2) (by omega)) (wind i))
  obtain ⟨f,grid,marks,windingAll⟩ := paste hn large fr S
  refine ⟨f,grid,?_,sh,?_⟩
  · intro i j hj
    exact (marks j hj _ (by fin_cases i <;> decide)).trans (fr.2.2 i j hj)
  · intro i hi
    exact ⟨w ⟨i,hi⟩,congr ⟨i,hi⟩,windingAll ⟨i,hi⟩⟩
end Geometry

theorem physical_iff_model {n : Nat} {M H : Nat → Nat} {C : Marks} {z : Nat → Int}
    (hn : 0 < n) (large : ∀ i < n, 2 ≤ H i) :
    physicalFits n M H C z ↔ modelFits n M H C z :=
  ⟨Geometry.physical_to_model,Geometry.model_to_physical hn large⟩
def fixedFrame (j x : Nat) : Fin 3 :=
  if j % 2 = 0 then (if x % 2 = 0 then 0 else 1)
  else (if x % 2 = 0 then 1 else 0)

def fixedMarks (u : Fin 4) (j : Nat) := fixedFrame j (markX u)

theorem fixedFrameOK (holes : Nat) : frameOK holes fixedMarks fixedFrame := by
  refine ⟨?_, ?_, fun _ _ _ => rfl⟩
  · intro j _ x _; by_cases a : j % 2 = 0 <;> by_cases b : x % 2 = 0 <;>
      simp [fixedFrame, a, b, show (x+1) % 2 = (if x % 2=0 then 1 else 0) by split <;> omega]
  · intro i _ x _; by_cases a : x % 2 = 0 <;> simp [fixedFrame,a]

theorem railsFixed {A B : Ladder.Word} (a : Ladder.Valid 1 A) (b : Ladder.Valid 1 B)
    (a0 : A 0 = 0) (a1 : A 1 = 1) (b0 : B 0 = 1) (b1 : B 1 = 0) (n t : Nat) :
    Ladder.Occurs 1 (3*n) A B t ↔ ∃ k < n, t=2+3*k := by
  have hr (X : Ladder.Word) : Ladder.pref X 1 =
      if ((X 0).val+1) % 3 = (X 1).val then 1 else 0 := by
    rw [show 1=0+1 by decide, Ladder.pref_succ, Ladder.pref_zero]
    split <;> rfl
  rw [Ladder.local_iff a b,hr,hr,a0,b0,a1,b1]
  norm_num
  constructor
  · rintro ⟨h1,h2,_⟩; exact ⟨t/3,by omega,by omega⟩
  · rintro ⟨k,hk,rfl⟩; push_cast; omega

theorem holeFixed {holes : Nat} {R : Frame} (ok : frameOK holes fixedMarks R)
    {i : Nat} (hi : i < holes) (n : Nat) (hn : 0 < n) (w : Int) :
    holeWind (3*n) (R (2*i+1)) (R (2*i+2)) w ↔ -((n:Int)-1) ≤ w ∧ w ≤ (n:Int)-1 := by
  have pin (x : Fin 4) (j : Nat) (hj : j ≤ 2*holes+1) := ok.2.2 x j hj
  have botv : R (2*i+1) 0 = 1 ∧ R (2*i+1) 1 = 0 ∧ R (2*i+1) 3 = 0 ∧ R (2*i+1) 4 = 1 := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals first
      | simpa [fixedMarks,fixedFrame,markX] using pin 0 (2*i+1) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 1 (2*i+1) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 2 (2*i+1) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 3 (2*i+1) (by omega)
  have topv : R (2*i+2) 0 = 0 ∧ R (2*i+2) 1 = 1 ∧ R (2*i+2) 3 = 1 ∧ R (2*i+2) 4 = 0 := by
    refine ⟨?_,?_,?_,?_⟩
    all_goals first
      | simpa [fixedMarks,fixedFrame,markX] using pin 0 (2*i+2) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 1 (2*i+2) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 2 (2*i+2) (by omega)
      | simpa [fixedMarks,fixedFrame,markX] using pin 3 (2*i+2) (by omega)
  rcases botv with ⟨a0,a1,a3,a4⟩
  rcases topv with ⟨b0,b1,b3,b4⟩
  have z (j : Nat) (hj : j ≤ 2*holes+1) (eq : R j 3 = R j 1) : crossRow (R j)=0 := by
    rw [cross_eq,eq]
    have he := ok.1 j hj 1 (by decide)
    exact (show ∀ a b : Fin 3, a≠b → Ladder.step a b + Ladder.step b a = 0 by decide) _ _ he
  have cross₁ := z _ (by omega) (a3.trans a1.symm)
  have cross₂ := z _ (by omega) (b3.trans b1.symm)
  have a := railValid (ok.1 (2*i+1) (by omega))
  have b := railValid (ok.1 (2*i+2) (by omega))
  have left := railsFixed a.1 b.1 a1 a0 b1 b0 n
  have right := railsFixed a.2 b.2 a3 a4 b3 b4 n
  constructor
  · rintro ⟨l,r,hl,hr,eq⟩
    obtain ⟨u,hu,rfl⟩ := (left _).mp hl
    obtain ⟨v,hv,rfl⟩ := (right _).mp hr
    rw [cross₁,cross₂] at eq
    push_cast at eq
    omega
  · rintro ⟨lo,hi'⟩
    let u := (-w).toNat
    let v := w.toNat
    have hu : u < n := by dsimp [u]; omega
    have hv : v < n := by dsimp [v]; omega
    refine ⟨2+3*u,2+3*v,(left _).mpr ⟨u,hu,rfl⟩,(right _).mpr ⟨v,hv,rfl⟩,?_⟩
    rw [cross₁,cross₂]
    dsimp [u,v]
    omega

theorem modelAvoid (n holes : Nat) (hn : 0 < n) (names : Nat → Nat)
    (bounds : ∀ i < holes, names i < 2*n) :
    modelFits holes (fun _ => 2*n) (fun _ => 3*n) fixedMarks (fun i => (n:Int)-names i) ↔
      ∃ t : Fin (2*n), ∀ i < holes, t.val ≠ names i := by
  have norm (v : Int) : (0 : Int) ≤ v % (2*(n:Int)) ∧ v % (2*(n:Int)) < 2*(n:Int) :=
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  constructor
  · rintro ⟨R,ok,s,ws⟩
    let u := s % (2*(n:Int))
    have hb := norm s
    let t : Fin (2*n) := ⟨u.toNat,by dsimp [u]; omega⟩
    have et : (t.val : Int) = u := by dsimp [t,u]; omega
    refine ⟨t,?_⟩
    intro i hi he
    obtain ⟨w,eq,fit⟩ := ws i hi
    obtain ⟨lo,up⟩ := (holeFixed ok hi n hn w).mp fit
    push_cast at eq
    have m : w - (n - (names i:Int)) ≡ (names i : Int) [ZMOD 2*(n:Int)] := by
      change _ % _ = _ % _
      rw [eq,←he,et]
      simp [u]
    have m' := m.sub (Int.ModEq.refl (names i : Int))
    have zero : (w-(n:Int)) % (2*(n:Int)) = 0 := by
      simpa only [sub_sub_cancel, sub_self, Int.ModEq, Int.zero_emod,
        show w - (n - (names i:Int)) - names i = w-n by omega] using m'
    have pos : 0 ≤ w+(n:Int) := by omega
    have lt : w+(n:Int) < 2*(n:Int) := by omega
    have hcon : (w+(n:Int)) % (2*(n:Int)) = 0 := by
      rw [show w+(n:Int)=w-n+2*n by omega,Int.add_emod_right,zero]
    rw [Int.emod_eq_of_lt pos lt] at hcon
    omega
  · rintro ⟨t,avoid⟩
    refine ⟨fixedFrame,fixedFrameOK holes,t.val,?_⟩
    intro i hi
    let d : Int := (t.val:Int)-names i
    have dl : -(2*(n:Int)) < d ∧ d < 2*(n:Int) := by
      have := t.isLt; have := bounds i hi; dsimp [d]; omega
    have d0 : d ≠ 0 := by dsimp [d]; have := avoid i hi; omega
    let w := if d < 0 then (n:Int)+d else d-n
    refine ⟨w,?_,(holeFixed (fixedFrameOK holes) hi n hn w).mpr ?_⟩
    · push_cast
      dsimp [w,d]
      split
      · congr 1; omega
      · rw [show (t.val:Int)-names i-n-(n-names i) = t.val-2*n by omega, Int.sub_emod_right]
    · dsimp [w]; split <;> omega

noncomputable def actualFits (k holes : Nat) (names : Nat → Nat) : Prop := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let n := k+1
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  exact
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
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
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val


def flat (h i : Nat) := 1+i*(h+1)

theorem flat_eq (h i : Nat) : bot (fun _ => h) i = flat h i := by
  simp [bot,flat]

def boundary (holes h : Nat) (f : Nat → Nat → Fin 3) : Prop :=
  ∀ x ≤ 4, x ≠ 2 →
    let b : Fin 3 := if x = 0 ∨ x = 4 then 1 else 0
    let u : Fin 3 := if x = 0 ∨ x = 4 then 0 else 1
    f x 0 = u ∧ f x (bot (fun _=>h) holes) = b ∧
    ∀ i < holes, f x (bot (fun _=>h) i) = b ∧ f x (bot (fun _=>h) i+h) = u

def PhysicalData (n holes : Nat) (names : Nat → Nat) (f : Nat → Nat → Fin 3)
    (t : Fin (2*n)) : Prop :=
  let h := fun _ : Nat => 3*n
  (∀ x ≤ 4, ∀ y ≤ bot h holes,
    (¬ liveAt holes h x y → f x y=0) ∧
    (liveAt holes h x y →
      (x < 4 → liveAt holes h (x+1) y → f x y ≠ f (x+1) y) ∧
      (y < bot h holes → liveAt holes h x (y+1) → f x y ≠ f x (y+1)))) ∧
  boundary holes (3*n) f ∧
  ∀ i < holes, Geometry.winding f (bot h i) (h i) % (6*((2*n:Nat):Int)) =
    (6*((n:Int)-names i+t.val)) % (6*((2*n:Nat):Int))

def dataAtY (n holes : Nat) (names : Nat → Nat) (Y : Nat) : Prop :=
  ∃ f : Fin 5 → Fin (Y+1) → Fin 3, ∃ t : Fin (2*n),
    PhysicalData n holes names (fun x y => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)) t

def finiteData (n holes : Nat) (names : Nat → Nat) : Prop :=
  dataAtY n holes names (bot (fun _=>3*n) holes)

theorem actual_eq (k holes : Nat) (names : Nat → Nat) :
    actualFits k holes names ↔ finiteData (k+1) holes names := by
  unfold finiteData
  rw [flat_eq]
  unfold dataAtY actualFits PhysicalData boundary Geometry.winding liveAt
  simp only [flat_eq,flat,Ladder.step]
  congr!

theorem boundaryMarks {holes h : Nat} {f : Nat → Nat → Fin 3} :
    boundary holes h f ↔ ∀ u : Fin 4, ∀ j ≤ 2*holes+1,
      f (markX u) (markY holes (fun _=>h) j) = fixedMarks u j := by
  let H := fun _ : Nat => h
  constructor
  · intro m u j hj
    have hx : markX u ≤ 4 := by fin_cases u <;> decide
    have hn : markX u ≠ 2 := by fin_cases u <;> decide
    obtain ⟨a,b,c⟩ := m _ hx hn
    rcases Geometry.mark_cases hj with rfl|rfl|⟨i,hi,rfl|rfl⟩
    · rw [Geometry.mark_lo]; fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using a
    · rw [Geometry.mark_hi]; fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using b
    · rw [Geometry.mark_bottom _ hi]
      have v := (c i hi).1
      fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using v
    · rw [Geometry.mark_top _ hi]
      have v := (c i hi).2
      fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using v
  · intro m x hx hne
    obtain ⟨u,hu⟩ : ∃ u : Fin 4, markX u=x := by
      interval_cases x
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · contradiction
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
    subst x
    have a := m u 0 (by omega)
    have b := m u (2*holes+1) le_rfl
    rw [Geometry.mark_lo] at a
    rw [Geometry.mark_hi] at b
    refine ⟨?_,?_,?_⟩
    · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using a
    · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using b
    · intro i hi
      have c := m u (2*i+1) (by omega)
      have d := m u (2*i+2) (by omega)
      rw [Geometry.mark_bottom _ hi] at c
      rw [Geometry.mark_top _ hi] at d
      constructor
      · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using c
      · fin_cases u <;> simpa [fixedMarks,fixedFrame,markX] using d

theorem winding_congr_live {holes h : Nat} {f g : Nat → Nat → Fin 3}
    (eq : ∀ x ≤ 4, ∀ y ≤ bot (fun _=>h) holes, liveAt holes (fun _=>h) x y → f x y=g x y)
    {i : Nat} (hi : i < holes) :
    Geometry.winding f (bot (fun _=>h) i) h = Geometry.winding g (bot (fun _=>h) i) h := by
  let H := fun _ : Nat => h
  have bound := Geometry.between (H:=H) hi
  change bot H i + h < bot H holes at bound
  let y := bot H i
  have atB (x : Nat) (hx : x ≤ 4) : f x y = g x y := eq x hx y (by change _ ≤ bot H holes; dsimp [y]; omega) (Geometry.live_bottom H x)
  have atT (x : Nat) (hx : x ≤ 4) : f x (y+h) = g x (y+h) := eq x hx _ (by change _ ≤ bot H holes; dsimp [y]; omega) (Geometry.live_top H x)
  have atR (x : Nat) (hx : x ≤ 4) (hn : x≠2) (j : Nat) (hj : j ≤ h) :
      f x (y+j) = g x (y+j) := eq x hx _ (by change _ ≤ bot H holes; dsimp [y]; omega) (Geometry.uncut hn)
  unfold Geometry.winding
  congr 1
  · apply Finset.sum_congr rfl; intro x hx
    have xx := Finset.mem_range.mp hx
    change Ladder.step (f (1+x) y) (f (2+x) y) - Ladder.step (f (1+x) (y+h)) (f (2+x) (y+h)) = _
    rw [atB _ (by omega),atB _ (by omega),atT _ (by omega),atT _ (by omega)]
  · apply Finset.sum_congr rfl; intro j hj
    have jj := Finset.mem_range.mp hj
    change Ladder.step (f 3 (y+j)) (f 3 (y+j+1)) - Ladder.step (f 1 (y+j)) (f 1 (y+j+1)) = _
    rw [show y+j+1=y+(j+1) by omega]
    rw [atR 3 (by decide) (by decide) j (by omega),atR 3 (by decide) (by decide) (j+1) (by omega),
      atR 1 (by decide) (by decide) j (by omega),atR 1 (by decide) (by decide) (j+1) (by omega)]

theorem sixCongr (v z t m : Int) :
    v % (6*m) = (6*(z+t)) % (6*m) ↔ ∃ w : Int, (w-z) % m = t % m ∧ v=6*w := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp (show v ≡ 6*(z+t) [ZMOD 6*m] from h)
    refine ⟨z+t-m*q,?_,by linarith [show 6*m*q=6*(m*q) by ring]⟩
    apply Int.modEq_iff_dvd.mpr
    exact ⟨q,by ring⟩
  · rintro ⟨w,hm,rfl⟩
    have ha := (show w-z ≡ t [ZMOD m] from hm).add (Int.ModEq.refl z)
    have hb : w ≡ z+t [ZMOD m] := by simpa [add_comm t z] using ha
    exact hb.mul_left'

theorem finitePhysical (n holes : Nat) (hn : 0 < n) (names : Nat → Nat) :
    finiteData n holes names ↔
    physicalFits holes (fun _=>2*n) (fun _=>3*n) fixedMarks (fun i=>(n:Int)-names i) := by
  classical
  let H := fun _ : Nat => 3*n
  let Y := bot H holes
  constructor
  · rintro ⟨f,t,grid,mark,winds⟩
    refine ⟨fun x y => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y),?_,boundaryMarks.mp mark,(t.val:Int),?_⟩
    · intro x hx y hy; exact (grid x hx y hy).2
    · intro i hi
      exact (sixCongr _ _ _ _).mp (winds i hi)
  · rintro ⟨f,grid,marks,s,winds⟩
    let c (x : Fin 5) (y : Fin (Y+1)) := if liveAt holes H x.val y.val then f x.val y.val else 0
    let d (x y : Nat) := c (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
    have eval (x : Nat) (hx : x ≤ 4) (y : Nat) (hy : y ≤ Y) :
        d x y = if liveAt holes H x y then f x y else 0 := by
      dsimp [d,c,Fin.ofNat]
      simp only [Nat.mod_eq_of_lt (show x < 5 by omega),Nat.mod_eq_of_lt (show y < Y+1 by omega)]
    have el (x : Nat) (hx : x ≤ 4) (y : Nat) (hy : y ≤ Y) (hl : liveAt holes H x y) :
        d x y = f x y := by rw [eval x hx y hy,ite_eq_left hl]
    let m : Int := ((2*n : Nat) : Int)
    have hm : 0 < m := by dsimp [m]; omega
    have lo := Int.emod_nonneg s (by omega : m ≠ 0)
    have hi := Int.emod_lt_of_pos s hm
    let t : Fin (2*n) := ⟨(s % m).toNat,by dsimp [m] at *; omega⟩
    have et : (t.val:Int) = s % m := by dsimp [t]; omega
    refine ⟨c,t,?_,boundaryMarks.mpr ?_,?_⟩
    · intro x hx y hy
      change (¬liveAt holes H x y → d x y = 0) ∧ _
      refine ⟨fun h => by rw [eval x hx y hy,ite_eq_right h],?_⟩
      intro l
      have tgrid := grid x hx y hy l
      change (x < 4 → liveAt holes H (x+1) y → d x y ≠ d (x+1) y) ∧
        (y < Y → liveAt holes H x (y+1) → d x y ≠ d x (y+1))
      constructor
      · intro b c'
        rw [el _ hx _ hy l, el _ (by omega) _ hy c']; exact tgrid.1 b c'
      · intro b c'
        rw [el _ hx _ hy l,el _ hx _ (by omega) c']; exact tgrid.2 b c'
    · intro u j hj
      have hv := Geometry.mark_live H (markX u) hj
      change d (markX u) (markY holes H j) = fixedMarks u j
      rw [el _ (by fin_cases u <;> decide) _ hv.2 hv.1]
      exact marks u j hj
    · intro i ih
      change Geometry.winding d (bot H i) (H i) % (6*m) = (6*((n:Int)-names i+t.val)) % (6*m)
      rw [winding_congr_live (h:=3*n) el ih]
      obtain ⟨w,mod,wind⟩ := winds i ih
      apply (sixCongr _ _ _ _).mpr
      refine ⟨w,?_,wind⟩
      rw [et,Int.emod_emod]
      exact mod

theorem actualFits_iff (k holes : Nat) (hn : 0 < holes) (names : Nat → Nat)
    (bounds : ∀ i < holes, names i < 2*(k+1)) :
    actualFits k holes names ↔ ∃ t : Fin (2*(k+1)), ∀ i < holes, t.val ≠ names i := by
  rw [actual_eq,finitePhysical _ _ (by omega),physical_iff_model hn (by intros; omega)]
  exact modelAvoid _ _ (by omega) names bounds

end PEqualNP.Outside.L_lib_3108_aux

namespace PEqualNP.Outside.L_lib_3108_aux
abbrev sz (k : Nat) := 2*(k+1)
def phys (k : Nat) (x : Fin (sz k) → Fin (sz k)) := actualFits k (sz k) (fun i => (x (Fin.ofNat (sz k) i)).val)
theorem physIff (k) (x : Fin (sz k) → Fin (sz k)) :
    phys k x ↔ ¬Function.Surjective x := by
  classical
  rw [phys,actualFits_iff _ _ (by unfold sz;omega) _ (by intro i _; exact (x _).isLt)]
  constructor
  · rintro ⟨t,ht⟩ sur
    obtain ⟨a,ha⟩ := sur t
    have h := ht a.val a.isLt
    simp [Fin.ofNat, Nat.mod_eq_of_lt a.isLt] at h
    exact h (by simpa [ha])
  · intro no
    unfold Function.Surjective at no
    push_neg at no
    obtain ⟨t,ht⟩ := no
    exact ⟨t, fun i _ eq => ht (Fin.ofNat (sz k) i) (Fin.ext eq.symm)⟩
end PEqualNP.Outside.L_lib_3108_aux

namespace PEqualNP.Outside.L_lib_3108_aux.Machine
open Finset
abbrev W (p : ℕ) := Fin p → Fin p
abbrev Inst (p q : ℕ) := Fin p × (Fin p → Fin q → Fin q)
abbrev Prog (p q : ℕ) := List (Inst p q)
variable {p q : ℕ}

def exec (P : Prog p q) (x : W p) (s : Fin q) : Fin q :=
  P.foldl (fun t u => u.2 (x u.1) t) s
@[simp] theorem append (A B : Prog p q) (x : W p) (s : Fin q) :
    exec (A++B) x s = exec B x (exec A x s) := List.foldl_append
def localTo (S : Finset (Fin p)) (P : Prog p q) := ∀ u ∈ P, u.1 ∈ S
@[simp] theorem local_append {S : Finset (Fin p)} {A B : Prog p q} :
    localTo S (A++B) ↔ localTo S A ∧ localTo S B := by simp [localTo,or_imp,forall_and]
abbrev agrees (L : List (Fin p)) (x w : W p) := ∀ i∈L, x i = w i

def cyc (a b c v : Fin q) := if v=a then b else if v=b then c else if v=c then a else v

theorem comm {a b c d e : Fin q} (ab : a≠b) (bc : b≠c) (ac : a≠c)
    (da : d≠a) (db : d≠b) (dc : d≠c) (ea : e≠a) (eb : e≠b) (ec : e≠c) (ed : e≠d)
    (v : Fin q) (A B : Prop) [Decidable A] [Decidable B] :
    (let v := if B then cyc a e c v else v
     let v := if A then cyc a d b v else v
     let v := if B then cyc c e a v else v
     if A then cyc b d a v else v) = if A ∧ B then cyc a b c v else v := by
  have splits : v=a ∨ v=b ∨ v=c ∨ v=d ∨ v=e ∨ (v≠a ∧ v≠b ∧ v≠c ∧ v≠d ∧ v≠e) := by tauto
  rcases splits with rfl|rfl|rfl|rfl|rfl|⟨va,vb,vc,vd,ve⟩ <;> by_cases ha : A <;> by_cases hb : B <;> simp [ha, hb, cyc, *, ab.symm, bc.symm, ac.symm, da.symm, db.symm, dc.symm, ea.symm, eb.symm, ec.symm, ed.symm]

theorem fresh (hq : 6 ≤ q) (a b c : Fin q) : ∃ d e : Fin q,
    d≠a ∧ d≠b ∧ d≠c ∧ e≠a ∧ e≠b ∧ e≠c ∧ e≠d := by
  classical
  let U : Finset (Fin q) := {a,b,c}
  have uc : U.card ≤ 3 := by
    have h1 := card_insert_le b ({c} : Finset (Fin q))
    have h2 := card_insert_le a ({b,c} : Finset (Fin q))
    simp only [card_singleton] at h1
    dsimp [U];omega
  have newElem (T : Finset (Fin q)) (h : T.card < q) : ∃ d : Fin q, d ∉ T := by
    by_contra! hh
    have : T = univ := eq_univ_of_forall hh
    simp [this] at h
  obtain ⟨d,hd⟩ := newElem U (by omega)
  obtain ⟨e,he⟩ := newElem (insert d U) (by have := card_insert_le d U;omega)
  simp [U] at hd he
  exact ⟨d,e,hd.1,hd.2.1,hd.2.2,he.2.1,he.2.2.1,he.2.2.2,he.1⟩

theorem controlled_aux (hq : 6 ≤ q) (S : Finset (Fin p)) (u : Fin p) (hu : u∈S) (w : W p)
    (h : ℕ) : ∀ (L : List (Fin p)), L.length ≤ 2^h → (∀ i∈L,i∈S) →
    ∀ a b c : Fin q, a≠b → b≠c → a≠c → ∃ P : Prog p q, localTo S P ∧ P.length ≤ 4^h ∧
      ∀ x s, exec P x s = if agrees L x w then cyc a b c s else s := by
  classical
  induction h with
  | zero =>
    intro L hl hs a b c hab hbc hac
    cases L with
    | nil => exact ⟨[(u,fun _ => cyc a b c)],by simpa [localTo],by simp,by simp [agrees,exec]⟩
    | cons i l =>
      have he : l = [] := by simpa using hl
      subst l
      exact ⟨[(i,fun v s => if v=w i then cyc a b c s else s)],by simpa [localTo] using hs i (by simp),
        by simp,by simp [agrees,exec]⟩
  | succ h ih =>
    intro L hl hs a b c ab bc ac
    obtain ⟨d,e,da,db,dc,ea,eb,ec,ed⟩ := fresh hq a b c
    let A := L.take (2^h)
    let B := L.drop (2^h)
    have hA : A.length ≤ 2^h := by simp [A]
    have hB : B.length ≤ 2^h := by simp [B];rw [pow_succ] at hl;omega
    have aS : ∀ i∈A,i∈S := fun i hi => hs i (List.mem_of_mem_take hi)
    have bS : ∀ i∈B,i∈S := fun i hi => hs i (List.mem_of_mem_drop hi)
    obtain ⟨P,hP,lP,pP⟩ := ih B hB bS a e c ea.symm ec ac
    obtain ⟨Q,hQ,lQ,pQ⟩ := ih A hA aS a d b da.symm db ab
    obtain ⟨R,hR,lR,pR⟩ := ih B hB bS c e a ec.symm ea ac.symm
    obtain ⟨T,hT,lT,pT⟩ := ih A hA aS b d a db.symm da ab.symm
    refine ⟨P++Q++R++T,by simp [hP,hQ,hR,hT],by simp only [List.length_append,pow_succ];omega,?_⟩
    intro x s
    have eq : agrees L x w ↔ agrees A x w ∧ agrees B x w := by
      have hh : agrees (A++B) x w ↔ agrees A x w ∧ agrees B x w := by simp [agrees,or_imp,forall_and]
      simpa [A,B] using hh
    simp only [append,pP,pQ,pR,pT,eq]
    exact comm ab bc ac da db dc ea eb ec ed s _ _

theorem controlled (hq : 6 ≤ q) {S : Finset (Fin p)} (su : S.Nonempty) (w : W p) {a b c : Fin q}
    (ab : a≠b) (bc : b≠c) (ac : a≠c) :
    ∃ P : Prog p q, localTo S P ∧ P.length ≤ 4*(p+1)^2 ∧
      ∀ x s, exec P x s = if (∀ i∈S,x i=w i) then cyc a b c s else s := by
  classical
  obtain ⟨u,hu⟩ := su
  let h := Nat.clog 2 p
  have h1 : S.toList.length ≤ 2^h := (by simpa using S.card_le_univ : S.toList.length ≤ p) |>.trans (Nat.le_pow_clog (by decide) p)
  obtain ⟨P,sp,lp,law⟩ := controlled_aux hq S u hu w h S.toList h1 (by simp) a b c ab bc ac
  have hh : 2^h ≤ 2*(p+1) := by
    cases eh : h with
    | zero => simp;omega
    | succ j =>
      have lt : j < Nat.clog 2 p := by change j < h;omega
      have hlt := Nat.pow_lt_of_lt_clog lt
      rw [pow_succ];omega
  have h2 : 4^h ≤ 4*(p+1)^2 := by
    calc
      4^h = (2^h)^2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ ≤ (2*(p+1))^2 := Nat.pow_le_pow_left hh _
      _ = _ := by ring
  exact ⟨P,sp,lp.trans h2,by simpa [agrees] using law⟩

end PEqualNP.Outside.L_lib_3108_aux.Machine

namespace PEqualNP.Outside.L_lib_3108_aux.Pairs
open Finset
variable {p q : ℕ}
abbrev W (p : ℕ) := Fin p → Fin p
def sep (S : Finset (Fin p)) (B : Finset (W p)) := ∀ x∈B, ∀ y∈B, x≠y →
  (∃ i∈S, x i ≠ y i) ∧ (∃ i∉S, x i ≠ y i)
def mixed (S : Finset (Fin p)) (x y : W p) : W p := fun v => if v∈S then x v else y v

theorem noCross {S : Finset (Fin p)} {B : Finset (W p)} (hs : sep S B)
    {x y : W p} (hx : x∈B) (hy : y∈B) (hm : mixed S x y ∈B) : x=y := by
  have ea : mixed S x y = x := by
    by_contra h
    obtain ⟨i,hi,ne⟩ := (hs _ hm _ hx h).1
    exact ne (by simp [mixed,hi])
  have eb : mixed S x y = y := by
    by_contra h
    obtain ⟨i,hi,ne⟩ := (hs _ hm _ hy h).2
    exact ne (by simp [mixed,hi])
  exact ea.symm.trans eb

theorem table_bound {T : Type} [Fintype T] (hq : 2 ≤ q)
    (row : T → Fin q) (mid : T → Fin q → Fin q)
    (single : ∀ x y, mid x (row y) = mid y (row y) → x=y) :
    Fintype.card T ≤ q*(q-1) := by
  classical
  let col (x : T) := mid x (row x)
  have inj {x y : T} (hr : row x=row y) (hc : col x=col y) : x=y := by
    apply single x y
    simpa [col,hr] using hc
  by_cases h : ∃ a, ∀ x, row x=a
  · obtain ⟨a,ha⟩ := h
    have hc : Function.Injective col := fun x y e => inj ((ha _).trans (ha _).symm) e
    have bound : Fintype.card T ≤ q := by simpa using Fintype.card_le_of_injective col hc
    exact bound.trans (Nat.le_mul_of_pos_right _ (by omega))
  · push_neg at h
    choose miss hm using h
    let unusedCol (a : Fin q) := mid (miss a) a
    let Dest := (a : Fin q) × {v : Fin q // v ≠ unusedCol a}
    have avoids (x : T) : col x ≠ unusedCol (row x) := by
      intro e
      have eq := single (miss (row x)) x e.symm
      exact hm (row x) (congrArg row eq)
    let code (x : T) : Dest := ⟨row x,col x,avoids x⟩
    have hc : Function.Injective code := by
      intro x y e
      have hr := congrArg Sigma.fst e
      have he := congrArg (fun z : Dest => z.2.val) e
      exact inj hr he
    have card (a : Fin q) : Fintype.card {v : Fin q // v≠unusedCol a} = q-1 := by simp
    have cc : Fintype.card Dest = q*(q-1) := by simp [Dest,Fintype.card_sigma,card]
    exact (Fintype.card_le_of_injective code hc).trans (le_of_eq cc)

theorem counter {B C : Finset (W p)} {S : Finset (Fin p)} (hsub : C ⊆ B) (hs : sep S B)
    (hq : 2 ≤ q) (row : W p → Fin q) (mid : W p → Fin q → Fin q)
    (acc : ∀ x∈C, ∀ y∈C, mid x (row y) = mid y (row y) → mixed S x y ∈B) :
    C.card ≤ q*(q-1) := by
  simpa using (table_bound (T:=↥C) hq (fun x => row x.val) (fun x => mid x.val)
    (fun x y h => Subtype.ext (noCross hs (hsub x.property) (hsub y.property) (acc _ x.property _ y.property h))))

end PEqualNP.Outside.L_lib_3108_aux.Pairs

namespace PEqualNP.Outside.L_lib_3108_aux.Machine
open Finset
variable {p q : ℕ}
abbrev same (S : Finset (Fin p)) (x w : W p) := ∀ i ∈ S, x i=w i
def identifying (S : Finset (Fin p)) (A : Finset (W p)) := ∀ x∈A, ∀ y∈A, same S x y → x=y

theorem uniqHit {S : Finset (Fin p)} {A : Finset (W p)} (hu : identifying S A) {x y z : W p}
    (hx : x∈A) (hy : y∈A) (h1 : same S z x) (h2 : same S z y) : x=y :=
  hu x hx y hy (fun i hi => (h1 i hi).symm.trans (h2 i hi))

theorem cyc_inj {a b c : Fin q} (ab : a≠b) (bc : b≠c) (ac : a≠c) : Function.Injective (cyc a b c) := by
  have inv v : cyc c b a (cyc a b c v) = v := by
    by_cases h1 : v=a
    · subst v; simp [cyc,ab,bc,ac,ab.symm,bc.symm,ac.symm]
    by_cases h2 : v=b
    · subst v; simp [cyc,ab,bc,ac,ab.symm,bc.symm,ac.symm]
    by_cases h3 : v=c
    · subst v; simp [cyc,ab,bc,ac,ab.symm,bc.symm,ac.symm]
    simp [cyc,h1,h2,h3]
  intro x y he
  exact (inv x).symm.trans ((congrArg (cyc c b a) he).trans (inv y))

theorem one (hq : 6 ≤ q) {S : Finset (Fin p)} (su : S.Nonempty) (w : W p) (a b f : Fin q) :
    ∃ (g : Fin q → Fin q) (P : Prog p q), Function.Injective g ∧ g a=b ∧ (a≠f → b≠f → g f=f) ∧
      localTo S P ∧ P.length ≤ 4*(p+1)^2 ∧ ∀ x s, exec P x s = if same S x w then g s else s := by
  classical
  by_cases ab : a=b
  · exact ⟨id,[],Function.injective_id,ab,by simp,by simp [localTo],by simp,by simp [exec]⟩
  obtain ⟨c,_,ca,cb,cf,_⟩ := fresh hq a b f
  obtain ⟨P,sp,lp,law⟩ := controlled hq su w ab cb.symm ca.symm
  refine ⟨cyc a b c,P,cyc_inj ab cb.symm ca.symm,by simp [cyc],?_,sp,lp,law⟩
  intro af bf
  simp [cyc,af.symm,bf.symm,cf.symm]

def acts (S : Finset (Fin p)) (A : Finset (W p)) (g : W p → Fin q → Fin q) (P : Prog p q) :=
  (∀ w∈A, ∀ x, same S x w → ∀ s, exec P x s = g w s) ∧
  ∀ x, (∀ w∈A, ¬same S x w) → ∀ s, exec P x s = s

theorem collect {S : Finset (Fin p)} (A : Finset (W p)) (g : W p → Fin q → Fin q) (prog : W p → Prog p q)
    (sp : ∀ w,localTo S (prog w)) (lp : ∀ w,(prog w).length ≤ 4*(p+1)^2)
    (law : ∀ w x s, exec (prog w) x s = if same S x w then g w s else s)
    (hu : identifying S A) : ∃ P : Prog p q, localTo S P ∧ P.length ≤ A.card*(4*(p+1)^2) ∧ acts S A g P := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨[],by simp [localTo],by simp,by simp [acts,exec]⟩
  | @insert w A hn ih =>
    have sub (z : W p) (hz : z ∈ A) : z∈insert w A := mem_insert_of_mem hz
    have hs : identifying S A := fun x hx y hy => hu x (sub _ hx) y (sub _ hy)
    obtain ⟨P,sP,lP,hit,miss⟩ := ih hs
    refine ⟨prog w ++ P,local_append.mpr ⟨sp w,sP⟩,?_,?_,?_⟩
    · rw [List.length_append,card_insert_of_notMem hn,Nat.add_mul,one_mul]
      have := lp w;omega
    · intro y hy x hx s
      rcases mem_insert.mp hy with rfl|hy
      · rw [append,law,if_pos hx]
        apply miss x
        intro z hz hh
        exact hn ((uniqHit hu (mem_insert_self _ _) (sub _ hz) hx hh).symm ▸ hz)
      · have no : ¬ same S x w := by
          intro hh
          exact hn ((uniqHit hu (mem_insert_self _ _) (sub _ hy) hh hx).symm ▸ hy)
        rw [append,law,if_neg no,hit y hy x hx]
    · intro x no s
      rw [append,law,if_neg (no _ (mem_insert_self _ _)),miss x (fun z hz => no z (sub z hz))]

theorem stage (hq : 6 ≤ q) {S : Finset (Fin p)} (su : S.Nonempty) {A : Finset (W p)}
    (hu : identifying S A) (a b : W p → Fin q) (f : Fin q) :
    ∃ (P : Prog p q) (g : W p → Fin q → Fin q), localTo S P ∧ P.length ≤ A.card*(4*(p+1)^2) ∧
      (∀ w, Function.Injective (g w) ∧ g w (a w) = b w ∧ (a w≠f → b w≠f → g w f=f)) ∧ acts S A g P := by
  classical
  choose g L gi gab gf loc len law using fun w => one hq su w (a w) (b w) f
  obtain ⟨P,sl,pl,al⟩ := collect A g L loc len law hu
  exact ⟨P,g,sl,pl,fun w => ⟨gi w,gab w,gf w⟩,al⟩

end PEqualNP.Outside.L_lib_3108_aux.Machine

namespace PEqualNP.Outside.L_lib_3108_aux.Machine
open Finset
variable {p q : ℕ}
def plain (u : Fin p) (g : Fin q → Fin q) : Prog p q := [(u,fun _ => g)]
@[simp] theorem exec_plain (u : Fin p) (g : Fin q → Fin q) (x : W p) (s : Fin q) :
    exec (plain u g) x s = g s := rfl
@[simp] theorem local_plain {u : Fin p} {S : Finset (Fin p)} (g : Fin q → Fin q) :
    localTo S (plain u g) ↔ u∈S := by simp [localTo,plain]

theorem lookup (hq : 6 ≤ q) {S : Finset (Fin p)} (su : S.Nonempty) {A : Finset (W p)}
    (hu : identifying S A) (src dst : W p → Fin q) (live dead seen : Fin q)
    (ld : live≠dead) (ls : live≠seen) (sd : seen≠dead) (dd : ∀ w, dst w ≠ dead) :
    ∃ P : Prog p q, localTo S P ∧ P.length ≤ 3*(A.card*(4*(p+1)^2))+2 ∧
      (∀ w∈A, ∀ x, same S x w → ∀ s, exec P x s = if s=src w then dst w else dead) ∧
      ∀ x, (∀ w∈A, ¬same S x w) → ∀ s, exec P x s = dead := by
  classical
  obtain ⟨u,usu⟩ := su
  obtain ⟨M,g,ml,mc,gp,mHit,mMiss⟩ := stage hq ⟨u,usu⟩ hu src (fun _ => live) dead
  obtain ⟨N,j,nl,nc,jp,nHit,nMiss⟩ := stage hq ⟨u,usu⟩ hu (fun _ => live) (fun _ => seen) dead
  obtain ⟨K,h,kl,kc,hp,kHit,kMiss⟩ := stage hq ⟨u,usu⟩ hu (fun _ => live) dst dead
  let cmp := plain u (fun s => if s=live then live else dead)
  let checkSeen := plain u (fun s => if s=seen then live else dead)
  refine ⟨M++cmp++N++checkSeen++K,by simp [cmp,checkSeen,ml,nl,kl,usu],?_,?_,?_⟩
  · simp only [List.length_append,cmp,checkSeen,plain,List.length_cons,List.length_nil]
    omega
  · intro w hw x hx s
    simp only [append,mHit w hw x hx,nHit w hw x hx,kHit w hw x hx,cmp,checkSeen,exec_plain]
    have e : g w s=live ↔ s=src w := (gp w).1.eq_iff' (gp w).2.1
    by_cases matchRow : s=src w
    · simp [e,matchRow,(gp w).2.1,(jp w).2.1,(hp w).2.1]
    · simp [e,matchRow,(jp w).2.2 ld sd,sd.symm,(hp w).2.2 ld (dd w)]
  · intro x hx s
    simp only [append,mMiss x hx,nMiss x hx,kMiss x hx,cmp,checkSeen,exec_plain]
    by_cases he : s=live <;> simp [he,ls,sd.symm]

end PEqualNP.Outside.L_lib_3108_aux.Machine

namespace PEqualNP.Outside.L_lib_3108_aux.Machine
open Finset
variable {p q : ℕ} [NeZero p]
def route (P : Prog p q) := P.map Prod.fst
def reads (q : ℕ) (L : List (Fin p)) (D : W p → Prop) :=
  ∃ (s : Fin q) (t : ℕ → Fin q → Fin p → Fin q) (R : Fin q → Prop),
    ∀ x, D x ↔ R ((List.range L.length).foldl (fun st j => t j st (x (L.getD j 0))) s)

def schedule (t : ℕ → Fin q → Fin p → Fin q) (a : ℕ) (L : List (Fin p)) : Prog p q :=
  (L.zipIdx a).map (fun u => (u.1,fun v s => t u.2 s v))

theorem schedule_append (t : ℕ → Fin q → Fin p → Fin q) (a : ℕ) (L K : List (Fin p)) :
    schedule t a (L++K) = schedule t a L ++ schedule t (a+L.length) K := by
  simp [schedule,List.zipIdx_append,Nat.add_comm]

theorem schedule_eq (t : ℕ → Fin q → Fin p → Fin q) (L : List (Fin p)) :
    schedule t 0 L = (List.range L.length).map (fun j => (L.getD j 0,fun v s => t j s v)) := by
  apply List.ext_getElem
  · simp [schedule]
  · intro i hi hj
    have h : i < L.length := by simpa using hj
    simp [schedule,h,List.getD_eq_getElem?_getD]

theorem eval_schedule (t : ℕ → Fin q → Fin p → Fin q) (L : List (Fin p)) (x : W p) (s : Fin q) :
    exec (schedule t 0 L) x s = (List.range L.length).foldl (fun st j => t j st (x (L.getD j 0))) s := by
  rw [schedule_eq];simp [exec,List.foldl_map]

theorem support_schedule {S : Finset (Fin p)} (t : ℕ → Fin q → Fin p → Fin q) {a : ℕ} {L : List (Fin p)}
    (hL : ∀ i∈L,i∈S) : localTo S (schedule t a L) := by
  intro u hu
  obtain ⟨⟨i,j⟩,hj,rfl⟩ := List.mem_map.mp hu
  have hm : i ∈ (L.zipIdx a).map Prod.fst := List.mem_map.mpr ⟨(i,j),hj,rfl⟩
  exact hL i (by simpa using hm)

theorem exec_congr {S : Finset (Fin p)} {P : Prog p q} (loc : localTo S P) {x y : W p} (eq : same S x y)
    (s : Fin q) : exec P x s = exec P y s := by
  induction P generalizing s with
  | nil => rfl
  | cons u P ih =>
    change exec P x (u.2 (x u.1) s) = exec P y (u.2 (y u.1) s)
    rw [eq _ (loc _ (by simp))]
    apply ih (fun u hu => loc u (List.mem_cons_of_mem _ hu))

theorem lower_reader {S : Finset (Fin p)} {B C : Finset (W p)} (hsub : C ⊆ B) (hs : Pairs.sep S B)
    (hq : 2 ≤ q) {D : W p → Prop} (yes : ∀ x∈C,D x) (sound : ∀ x, D x → x∈B)
    {pre mid post : List (Fin p)} (ho : ∀ v ∈ pre++post,v∉S) (hi : ∀ v∈mid,v∈S)
    (hr : reads q (pre++mid++post) D) : C.card ≤ q*(q-1) := by
  classical
  obtain ⟨s,t,R,law⟩ := hr
  let P := schedule t 0 pre
  let M := schedule t pre.length mid
  let K := schedule t (pre.length+mid.length) post
  have lP : localTo Sᶜ P := support_schedule t (fun i hi => mem_compl.mpr (ho i (List.mem_append_left _ hi)))
  have lK : localTo Sᶜ K := support_schedule t (fun i hi => mem_compl.mpr (ho i (List.mem_append_right _ hi)))
  have lM : localTo S M := support_schedule t hi
  have dec (x : W p) : D x ↔ R (exec K x (exec M x (exec P x s))) := by
    have h := law x
    rw [← eval_schedule] at h
    simpa [P,M,K,schedule_append] using h
  apply Pairs.counter hsub hs hq (fun x => exec P x s) (fun x => exec M x)
  intro x hx y hy e
  let z := Pairs.mixed S x y
  have left : same S z x := fun i hi => by simp [z,Pairs.mixed,hi]
  have right : same Sᶜ z y := fun i hi => by simp [z,Pairs.mixed,mem_compl.mp hi]
  apply sound z
  apply (dec z).2
  rw [exec_congr lP right,exec_congr lM left,e,exec_congr lK right]
  exact (dec y).1 (yes y hy)

theorem realizes (P : Prog p q) (s : Fin q) (R : Fin q → Prop) (D : W p → Prop)
    (hd : ∀ x, D x ↔ R (exec P x s)) : reads q (route P) D := by
  let dummy : Inst p q := (0,fun _ st => st)
  let t (j : ℕ) (st : Fin q) (v : Fin p) := (P.getD j dummy).2 v st
  have eq : schedule t 0 (route P) = P := by
    rw [schedule_eq]
    apply List.ext_getElem
    · simp [route]
    · intro i hi hj
      simp [route,t,List.getD_eq_getElem?_getD,hj]
  refine ⟨s,t,R,fun x => ?_⟩
  rw [← eval_schedule,eq]
  exact hd x

end PEqualNP.Outside.L_lib_3108_aux.Machine

namespace PEqualNP.Outside.L_lib_3108_aux.Halves
open Finset
abbrev V (n : ℕ) := Fin (2*n)
def left (n : ℕ) := univ.filter (fun v : V n => v.val < n)
def split (n : ℕ) : (Fin n ⊕ Fin n) ≃ V n := finSumFinEquiv.trans (finCongr (by omega))
@[simp] theorem spl (i : Fin n) : split n (.inl i) ∈ left n := by
  simp [left,split,finSumFinEquiv_apply_left,i.isLt]
@[simp] theorem spr (i : Fin n) : split n (.inr i) ∉ left n := by
  simp [left,split,finSumFinEquiv_apply_right]
def perfect (x : V n → V n) := ∀ v, x (x v)=v ∧ (v∈left n ↔ x v∉left n)
def swap (f : Equiv.Perm (Fin n)) (v : V n) : V n :=
  split n (((split n).symm v).elim (fun i => Sum.inr (f i)) (fun j => Sum.inl (f.symm j)))
@[simp] theorem swapL (f : Equiv.Perm (Fin n)) (i : Fin n) :
    swap f (split n (.inl i)) = split n (.inr (f i)) := by simp [swap]
@[simp] theorem swapR (f : Equiv.Perm (Fin n)) (i : Fin n) :
    swap f (split n (.inr i)) = split n (.inl (f.symm i)) := by simp [swap]
theorem swapPerf (f : Equiv.Perm (Fin n)) : perfect (swap f) := by
  intro v
  obtain ⟨i,rfl⟩ := (split n).surjective v
  cases i <;> simp
theorem swap_inj : Function.Injective (swap (n:=n)) := by
  intro f g e
  apply Equiv.ext
  intro i
  have eq := congrFun e (split n (.inl i))
  simpa using eq
theorem recover {x : V n → V n} (h : perfect x) : ∃ f : Equiv.Perm (Fin n), swap f=x := by
  have L (i : Fin n) : ∃ j : Fin n, x (split n (.inl i)) = split n (.inr j) := by
    obtain ⟨v,eq⟩ := (split n).surjective (x (split n (.inl i)))
    cases v with
    | inl j => exact ((h _).2.mp (spl i) (eq ▸ spl j)).elim
    | inr j => exact ⟨j,eq.symm⟩
  have R (i : Fin n) : ∃ j : Fin n, x (split n (.inr i)) = split n (.inl j) := by
    obtain ⟨v,eq⟩ := (split n).surjective (x (split n (.inr i)))
    cases v with
    | inr j => exact (spr i ((h _).2.mpr (eq ▸ spr j))).elim
    | inl j => exact ⟨j,eq.symm⟩
  choose f hf using L
  choose g hg using R
  have li i : g (f i)=i := by
    have eq := (h (split n (.inl i))).1
    rw [hf,hg] at eq
    simpa using eq
  have ri i : f (g i)=i := by
    have eq := (h (split n (.inr i))).1
    rw [hg,hf] at eq
    simpa using eq
  let e : Equiv.Perm (Fin n) := ⟨f,g,li,ri⟩
  refine ⟨e,?_⟩
  funext v
  obtain ⟨v,rfl⟩ := (split n).surjective v
  cases v with
  | inl i => exact (swapL e i).trans (hf i).symm
  | inr i => exact (swapR e i).trans (hg i).symm

noncomputable def bank (n : ℕ) := univ.image (swap (n:=n))
theorem in_bank {x : V n → V n} : x∈bank n ↔ perfect x := by
  constructor
  · rintro hx;obtain ⟨f,_,rfl⟩ := mem_image.mp hx;exact swapPerf f
  · intro hx;obtain ⟨f,rfl⟩ := recover hx;exact mem_image_of_mem _ (mem_univ f)
theorem card_bank (n : ℕ) : (bank n).card=n.factorial := by
  rw [bank,card_image_of_injective _ swap_inj,card_univ,Fintype.card_perm,Fintype.card_fin]

theorem sep_bank (n : ℕ) : Pairs.sep (left n) (bank n) := by
  intro x hx y hy hn
  obtain ⟨f,_,rfl⟩ := mem_image.mp hx
  obtain ⟨g,_,rfl⟩ := mem_image.mp hy
  constructor
  · by_contra! h
    apply hn
    apply congrArg swap
    apply Equiv.ext
    intro i
    simpa using h (split n (.inl i)) (spl i)
  · by_contra! h
    apply hn
    apply congrArg swap
    have he : f.symm=g.symm := by
      apply Equiv.ext
      intro i
      simpa using h (split n (.inr i)) (spr i)
    exact congrArg Equiv.symm he

end PEqualNP.Outside.L_lib_3108_aux.Halves

namespace PEqualNP.Outside.L_lib_3108_aux.Machine
open Finset
variable {p q : ℕ} [NeZero p]
def piece (q : ℕ) (S : Finset (Fin p)) (limited : Bool) (D : W p → Prop) :=
  ∃ pre mid post : List (Fin p), (∀ v∈pre++post,v∉S) ∧ (∀ v∈mid,v∈S) ∧
    (limited=true → (pre++mid++post).length ≤ 64*(q+1)^2*(p+1)^2) ∧ reads q (pre++mid++post) D

theorem pack {q : ℕ} (S : Finset (Fin p)) (limited : Bool) (D : W p → Prop)
    (P M K : Prog p q) (ls : localTo Sᶜ P) (lm : localTo S M) (lk : localTo Sᶜ K)
    (bound : P.length+M.length+K.length ≤ 64*(q+1)^2*(p+1)^2)
    (s : Fin q) (R : Fin q → Prop) (law : ∀ x, D x ↔ R (exec K x (exec M x (exec P x s)))) :
    piece q S limited D := by
  have loc {T : Finset (Fin p)} {A : Prog p q} (hh : localTo T A) : ∀ v∈route A,v∈T := by
    intro v hv;obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv;exact hh i hi
  refine ⟨route P,route M,route K,?_,loc lm,fun _ => by simpa [route,Nat.add_assoc] using bound,?_⟩
  · intro v hv; rcases List.mem_append.mp hv with hv|hv
    · exact mem_compl.mp (loc ls v hv)
    · exact mem_compl.mp (loc lk v hv)
  · have h := realizes (P++M++K) s R D (by simpa using law)
    simpa [route] using h

theorem labelPair (hq : 6 ≤ q) (A : Finset (W p)) (ha : A.card ≤ q*(q-1)) :
    ∃ row col : W p → Fin q, (∀ w, (col w).val ≠ 0) ∧
    ∀ x∈A, ∀ y∈A,row x=row y → col x=col y → x=y := by
  classical
  let coord (x : ↥A) : Fin q × Fin (q-1) := finProdFinEquiv.symm ((A.equivFin x).castLE ha)
  have inj : Function.Injective coord := by
    intro x y he
    apply A.equivFin.injective
    exact Fin.ext (congrArg (fun z : Fin (q*(q-1)) => z.val) (finProdFinEquiv.symm.injective he))
  let row (x : W p) := if hx : x∈A then (coord ⟨x,hx⟩).1 else (⟨0,by omega⟩ : Fin q)
  let col (x : W p) : Fin q := if hx : x∈A then ⟨(coord ⟨x,hx⟩).2.val+1,by have := (coord ⟨x,hx⟩).2.isLt;omega⟩ else ⟨1,by omega⟩
  refine ⟨row,col,fun w => by by_cases hw : w∈A <;> simp [col,hw],?_⟩
  intro x hx y hy hr hc
  apply congrArg Subtype.val (inj (a₁:=⟨x,hx⟩) (a₂:=⟨y,hy⟩) ?_)
  apply Prod.ext
  · simpa [row,hx,hy] using hr
  · apply Fin.ext
    simpa [col,hx,hy] using congrArg Fin.val hc

theorem bothBanks (hq : 6 ≤ q) {S : Finset (Fin p)} (hi : S.Nonempty) (ho : Sᶜ.Nonempty)
    (A : Finset (W p)) (inID : identifying S A) (outID : identifying Sᶜ A) (limited : Bool)
    (ha : A.card ≤ q*(q-1)) : piece q S limited (fun x => x∈A) := by
  classical
  obtain ⟨row,col,nd,idPair⟩ := labelPair hq A ha
  let live : Fin q := ⟨1,by omega⟩
  let dead : Fin q := ⟨0,by omega⟩
  let seen : Fin q := ⟨2,by omega⟩
  have ld : live≠dead := by intro h; have hv := congrArg Fin.val h;norm_num [live,dead,seen] at hv
  have ls : live≠seen := by intro h; have hv := congrArg Fin.val h;norm_num [live,dead,seen] at hv
  have sd : seen≠dead := by intro h; have hv := congrArg Fin.val h;norm_num [live,dead,seen] at hv
  have cd w : col w≠dead := fun e => nd w (congrArg Fin.val e)
  obtain ⟨P,g,pl,pc,gp,pHit,_⟩ := stage hq ho outID (fun _ => live) row dead
  obtain ⟨M,ml,mc,mHit,mMiss⟩ := lookup hq hi inID row col live dead seen ld ls sd cd
  obtain ⟨K,kl,kc,kHit,kMiss⟩ := lookup hq ho outID col (fun _ => live) live dead seen ld ls sd (fun _ => ld)
  apply pack S limited _ P M K pl ml kl _ live (·=live)
  · intro x
    constructor
    · intro hx
      have i : same S x x := fun _ _ => rfl
      have o : same Sᶜ x x := fun _ _ => rfl
      simp [pHit x hx x o,(gp x).2.1,mHit x hx x i,kHit x hx x o]
    · intro hs
      by_cases outSide : ∃ y∈A,same Sᶜ x y
      · obtain ⟨y,hy,oy⟩ := outSide
        rw [pHit y hy x oy,(gp y).2.1,kHit y hy x oy] at hs
        have hit : exec M x (row y) = col y := by
          by_contra ne; simpa [ne,ld.symm] using hs
        by_cases inside : ∃ z∈A,same S x z
        · obtain ⟨z,hz,iz⟩ := inside
          rw [mHit z hz x iz] at hit
          have eqr : row y=row z := by by_contra ne;simpa [ne,(cd y).symm] using hit
          have eqc : col z=col y := by simpa [eqr] using hit
          have eq := idPair y hy z hz eqr eqc.symm
          subst z
          have ex : x=y := by
            funext v;by_cases hv : v∈S
            · exact iz v hv
            · exact oy v (mem_compl.mpr hv)
          exact ex ▸ hy
        · push_neg at inside
          rw [mMiss x inside] at hit
          exact ((cd y) hit.symm).elim
      · push_neg at outSide
        rw [kMiss x outSide] at hs
        exact (ld hs.symm).elim
  · have lq : q*(q-1) ≤ (q+1)^2 := by
      calc
        _ ≤ q*q := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ _ := by nlinarith
    have hb := Nat.mul_le_mul_right (4*(p+1)^2) (ha.trans lq)
    have one : 1 ≤ (q+1)^2*(p+1)^2 := by change 0 < (q+1)^2*(p+1)^2; positivity
    nlinarith only [pc,mc,kc,hb,one]

end PEqualNP.Outside.L_lib_3108_aux.Machine

namespace PEqualNP.Outside.L_lib_3108_aux.Machine
open Finset
variable {p q : ℕ}

def markList (L : List (Fin p)) (v : Fin p) (live seen : Fin q) : Prog p q :=
  L.map (fun i => (i, fun a s => if a=v ∧ s=live then seen else s))

theorem markRun (L : List (Fin p)) (v : Fin p) (live seen : Fin q) (x : W p) (s : Fin q) :
    exec (markList L v live seen) x s = if (∃ i∈L, x i=v) ∧ s=live then seen else s := by
  induction L generalizing s with
  | nil => simp [markList,exec]
  | cons i L ih =>
    change exec (markList L v live seen) x (if x i=v ∧ s=live then seen else s) = _
    rw [ih]
    simp only [List.mem_cons]
    by_cases hi : x i=v <;> by_cases hs : s=live <;> by_cases ht : ∃ j∈L,x j=v <;>
      simp_all [or_and_right,exists_or]

theorem clause {S : Finset (Fin p)} (su : S.Nonempty) (v : Fin p) (live dead seen : Fin q)
    (ld : live≠dead) (ls : live≠seen) (ds : dead≠seen) :
    ∃ P : Prog p q, localTo S P ∧ P.length ≤ p+1 ∧
      ∀ x s, (s=live ∨ s=dead) → exec P x s = if (∃ i∈S,x i=v) ∧ s=live then live else dead := by
  classical
  obtain ⟨u,hu⟩ := su
  let tail : Prog p q := [(u,fun _ s => if s=seen then live else dead)]
  refine ⟨markList S.toList v live seen ++ tail,?_,?_,?_⟩
  · apply local_append.mpr
    refine ⟨?_,by simpa [tail,localTo]⟩
    intro I hI
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hI
    simpa using hi
  · have hc : S.card ≤ p := by simpa using S.card_le_univ
    simpa [markList,tail] using hc
  · intro x s hs
    rw [append,markRun]
    rcases hs with rfl|rfl <;> by_cases hx : ∃ i∈S,x i=v <;> simp [tail,exec,ls,ds,ld.symm,hx]

theorem allClauses {S : Finset (Fin p)} (su : S.Nonempty) (T : Finset (Fin p)) (live dead seen : Fin q)
    (ld : live≠dead) (ls : live≠seen) (ds : dead≠seen) :
    ∃ P : Prog p q, localTo S P ∧ P.length ≤ T.card*(p+1) ∧
      ∀ x s, (s=live ∨ s=dead) → exec P x s = if (∀v∈T,∃i∈S,x i=v) ∧ s=live then live else dead := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨[],by simp [localTo],by simp,?_⟩
    intro x s ss;rcases ss with rfl|rfl <;> simp [exec,ld.symm]
  | @insert v T hv ih =>
    obtain ⟨P,sl,lp,hp⟩ := ih
    obtain ⟨Q,ql,lq,hq⟩ := clause su v live dead seen ld ls ds
    refine ⟨P++Q,local_append.mpr ⟨sl,ql⟩,?_,?_⟩
    · rw [List.length_append,card_insert_of_notMem hv,Nat.add_mul,one_mul];omega
    · intro x s ss
      rw [append,hp x s ss]
      by_cases ht : ∀ v∈T,∃i∈S,x i=v <;> by_cases hu : ∃i∈S,x i=v <;>
        rcases ss with rfl|rfl <;> simp [ht,hu,ld,ld.symm,hq,Finset.forall_mem_insert]
      all_goals rw [if_pos ht]; simp [hq,hu,ht]

def eqList (L : List (Fin p)) (w : W p) (dead : Fin q) : Prog p q :=
  L.map (fun i => (i,fun a s => if a=w i then s else dead))

theorem eqExec (L : List (Fin p)) (x w : W p) (s dead : Fin q) :
    exec (eqList L w dead) x s = if agrees L x w then s else dead := by
  induction L generalizing s with
  | nil => simp [eqList,exec,agrees]
  | cons i L ih =>
    change exec (eqList L w dead) x (if x i=w i then s else dead) = _
    rw [ih]
    by_cases h : agrees L x w <;> by_cases e : x i=w i <;>
      simp_all [agrees,List.forall_mem_cons]

theorem eqLocal (S : Finset (Fin p)) (w : W p) (dead : Fin q) : localTo S (eqList S.toList w dead) := by
  intro u hu;obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu;simpa using hi

end PEqualNP.Outside.L_lib_3108_aux.Machine

namespace PEqualNP.Outside.L_lib_3108_aux.Machine
open Finset
variable {p q : ℕ} [NeZero p]

theorem empty_piece (hq : 6 ≤ q) (S : Finset (Fin p)) (limited : Bool) :
    piece q S limited (fun x : W p => x∈(∅ : Finset (W p))) := by
  apply pack S limited _ [] [] [] (by simp [localTo]) (by simp [localTo]) (by simp [localTo])
    (by simp) ⟨0,by omega⟩ (fun _ => False) (by simp)

theorem singleton_piece (hq : 6 ≤ q) (S : Finset (Fin p)) (w : W p) (limited : Bool) :
    piece q S limited (fun x : W p => x∈({w} : Finset (W p))) := by
  classical
  let d : Fin q := ⟨0,by omega⟩
  let l : Fin q := ⟨1,by omega⟩
  have dl : d≠l := by intro he; have := congrArg Fin.val he; norm_num [d,l] at this
  have c1 : S.card ≤ p := by simpa using S.card_le_univ
  have c2 : Sᶜ.card ≤ p := by simpa using Sᶜ.card_le_univ
  have lg : 2*p ≤ 64*(q+1)^2*(p+1)^2 := by nlinarith [Nat.zero_le (p*q)]
  apply pack S limited _ (eqList Sᶜ.toList w d) (eqList S.toList w d) []
    (eqLocal _ _ _) (eqLocal _ _ _) (by simp [localTo]) _ l (·=l)
  · intro x
    change _ ↔ exec (eqList S.toList w d) x (exec (eqList Sᶜ.toList w d) x l) = l
    rw [eqExec,eqExec]
    simp only [Finset.mem_singleton,agrees,Finset.mem_toList]
    by_cases hi : same S x w <;> by_cases ho : same Sᶜ x w
    · have e : x=w := by funext v; by_cases h : v∈S; exact hi _ h; exact ho _ (mem_compl.mpr h)
      simp [hi,ho,e]
    · constructor
      · rintro rfl;exact (ho (fun _ _ => rfl)).elim
      · change (if same S x w then (if same Sᶜ x w then l else d) else d)=l → x=w
        rw [if_pos hi,if_neg ho]; exact fun e => (dl e).elim
    · constructor
      · rintro rfl;exact (hi (fun _ _ => rfl)).elim
      · simp [hi,ho,dl]
    · constructor
      · rintro rfl;exact (hi (fun _ _ => rfl)).elim
      · simp [hi,ho,dl]
  · simp only [eqList,List.length_map,length_toList,List.length_nil,add_zero];omega

theorem single_id (hq : 6 ≤ q) (S : Finset (Fin p)) (T : Finset (Fin p)) {A : Finset (W p)}
    (hi : identifying T A) (empty : ¬T.Nonempty) (limited : Bool) :
    piece q S limited (fun x => x∈A) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl|⟨w,hw⟩
  · exact empty_piece hq S limited
  · have eq : A={w} := by
      ext y
      constructor
      · intro hy;exact mem_singleton.mpr (hi y hy w hw (fun i hi => (empty ⟨i,hi⟩).elim))
      · intro hy;simpa [mem_singleton.mp hy] using hw
    rw [eq];exact singleton_piece hq S w limited

theorem batch (hq : 6 ≤ q) (S : Finset (Fin p)) (A : Finset (W p)) (hs : Pairs.sep S A)
    (ha : A.card ≤ q*(q-1)) (limited : Bool) : piece q S limited (fun x => x∈A) := by
  have inID : identifying S A := by
    intro x hx y hy he
    by_contra hn
    obtain ⟨i,hi,hv⟩ := (hs x hx y hy hn).1
    exact hv (he _ hi)
  have outID : identifying Sᶜ A := by
    intro x hx y hy he
    by_contra hn
    obtain ⟨i,hi,hv⟩ := (hs x hx y hy hn).2
    exact hv (he _ (mem_compl.mpr hi))
  by_cases hi : S.Nonempty
  · by_cases ho : Sᶜ.Nonempty
    · exact bothBanks hq hi ho A inID outID limited ha
    · exact single_id hq S Sᶜ outID ho limited
  · exact single_id hq S S inID hi limited

end PEqualNP.Outside.L_lib_3108_aux.Machine

namespace PEqualNP.Outside.L_lib_3108_aux.Machine
open Finset
variable {p q R : ℕ} [NeZero p]

def menu (q R : ℕ) (S : Finset (Fin p)) (limited : Bool) (D : W p → Prop) :=
  ∃ T : Fin R → W p → Prop, (∀ x, D x ↔ ∃ j, T j x) ∧ ∀ j, piece q S limited (T j)

theorem divide {α : Type} [DecidableEq α] (B : Finset α) {R m : ℕ} (bound : B.card ≤ R*m) :
    ∃ A : Fin R → Finset α, (∀ x, x∈B ↔ ∃ j,x∈A j) ∧ (∀ j,(A j).card ≤ m) := by
  classical
  let code (x : ↥B) : Fin R × Fin m := finProdFinEquiv.symm ((B.equivFin x).castLE bound)
  have ci : Function.Injective code := by
    intro x y he
    apply B.equivFin.injective
    exact Fin.ext (congrArg (fun z : Fin (R*m) => z.val) (finProdFinEquiv.symm.injective he))
  let A (j : Fin R) := B.filter (fun x => ∃ h : x∈B, (code ⟨x,h⟩).1 = j)
  refine ⟨A,?_,?_⟩
  · intro x;constructor
    · intro hx;exact ⟨_,mem_filter.mpr ⟨hx,hx,rfl⟩⟩
    · rintro ⟨j,hj⟩;exact (mem_filter.mp hj).1
  · intro j
    have sub (x : ↥(A j)) : x.val∈B := (mem_filter.mp x.property).1
    let f (x : ↥(A j)) := (code ⟨x.val,sub x⟩).2
    have first (x : ↥(A j)) : (code ⟨x.val,sub x⟩).1=j := (mem_filter.mp x.property).2.choose_spec
    have fi : Function.Injective f := by
      intro x y e
      exact Subtype.ext (congrArg (fun z : ↥B => z.val) (ci (a₁:=⟨x.val,sub x⟩) (a₂:=⟨y.val,sub y⟩)
        (Prod.ext ((first x).trans (first y).symm) e)))
    simpa using Fintype.card_le_of_injective f fi

theorem criterion (hq : 6 ≤ q) (R : ℕ) (S : Finset (Fin p)) (B : Finset (W p)) (hs : Pairs.sep S B)
    (limited : Bool) : menu q R S limited (fun x => x∈B) ↔ B.card ≤ R*(q*(q-1)) := by
  classical
  constructor
  · rintro ⟨T,law,rd⟩
    let A (j : Fin R) := B.filter (T j)
    have bnd (j : Fin R) : (A j).card ≤ q*(q-1) := by
      obtain ⟨pre,mid,post,ho,hi,_,hr⟩ := rd j
      exact lower_reader (filter_subset _ _) hs (by omega) (fun _ h => (mem_filter.mp h).2)
        (fun x hx => (law x).2 ⟨j,hx⟩) ho hi hr
    have sub : B ⊆ univ.biUnion A := by
      intro x hx
      obtain ⟨j,hj⟩ := (law x).1 hx
      exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hx,hj⟩⟩
    calc
      B.card ≤ (univ.biUnion A).card := card_le_card sub
      _ ≤ ∑ j, (A j).card := card_biUnion_le
      _ ≤ ∑ _j : Fin R, q*(q-1) := sum_le_sum (fun j _ => bnd j)
      _ = _ := by simp
  · intro hb
    obtain ⟨A,law,ha⟩ := divide B hb
    refine ⟨fun j x => x∈A j,law,fun j => batch hq S (A j) ?_ (ha j) limited⟩
    intro x hx y hy
    exact hs x ((law _).2 ⟨j,hx⟩) y ((law _).2 ⟨j,hy⟩)

end PEqualNP.Outside.L_lib_3108_aux.Machine

namespace PEqualNP.Outside.L_lib_3108_aux.Machine
open Finset Halves

theorem cover {n q : ℕ} (hn : 0 < n) (hq : 6 ≤ q) [NeZero (2*n)] :
    ∃ D : W (2*n) → Prop, menu q 1 (left n) true D ∧ (∀ x, perfect x → D x) ∧
      ∀ x, D x → Function.Surjective x := by
  classical
  let S := left n
  have hi : S.Nonempty := ⟨split n (.inl ⟨0,hn⟩),spl _⟩
  have ho : Sᶜ.Nonempty := ⟨split n (.inr ⟨0,hn⟩),mem_compl.mpr (spr _)⟩
  let live : Fin q := ⟨1,by omega⟩
  let dead : Fin q := ⟨0,by omega⟩
  let seen : Fin q := ⟨2,by omega⟩
  have ld : live≠dead := by intro e;have e' := congrArg Fin.val e;norm_num [live,dead] at e'
  have ls : live≠seen := by intro e;have e' := congrArg Fin.val e;norm_num [live,seen] at e'
  have ds : dead≠seen := by intro e;have e' := congrArg Fin.val e;norm_num [dead,seen] at e'
  obtain ⟨P,sl,pl,pf⟩ := allClauses ho S live dead seen ld ls ds
  obtain ⟨M,ml,mc,mf⟩ := allClauses hi Sᶜ live dead seen ld ls ds
  let D (x : W (2*n)) := (∀v∈S,∃i∈Sᶜ,x i=v) ∧ ∀v∈Sᶜ,∃i∈S,x i=v
  have routeD : piece q S true D := by
    apply pack S true D P M [] sl ml (by simp [localTo]) _ live (·=live)
    · intro x
      change D x ↔ exec M x (exec P x live)=live
      rw [pf _ _ (Or.inl rfl)]
      constructor
      · rintro ⟨hh,hk⟩
        rw [if_pos ⟨hh,rfl⟩,mf x live (Or.inl rfl),if_pos ⟨hk,rfl⟩]
      · intro good
        by_cases hh : ∀v∈S,∃i∈Sᶜ,x i=v
        · rw [if_pos ⟨hh,rfl⟩,mf x live (Or.inl rfl)] at good
          refine ⟨hh,?_⟩
          by_contra nh
          rw [if_neg (fun hh => nh hh.1)] at good
          exact ld good.symm
        · rw [if_neg (fun h => hh h.1),mf x dead (Or.inr rfl),if_neg (fun h => ld h.2.symm)] at good
          exact (ld good.symm).elim
    · have a : S.card ≤2*n := by simpa using S.card_le_univ
      have b : Sᶜ.card ≤2*n := by simpa using Sᶜ.card_le_univ
      have aa := Nat.mul_le_mul_right (2*n+1) a
      have bb := Nat.mul_le_mul_right (2*n+1) b
      simp only [List.length_nil,add_zero]
      calc
        _ ≤ 2*n*(2*n+1)+2*n*(2*n+1) := Nat.add_le_add (pl.trans aa) (mc.trans bb)
        _ ≤ 2*(2*n+1)^2 := by nlinarith
        _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith : 2 ≤ 64*(q+1)^2)
  refine ⟨D,⟨fun _ => D,fun x => ⟨fun h => ⟨0,h⟩,fun ⟨_,hh⟩ => hh⟩,fun _ => routeD⟩,?_,?_⟩
  · intro x hx
    constructor
    · intro v hv;exact ⟨x v,mem_compl.mpr ((hx v).2.mp hv),(hx v).1⟩
    · intro v hv
      refine ⟨x v,?_,(hx v).1⟩
      by_contra no
      exact mem_compl.mp hv ((hx v).2.mpr no)
  · rintro x ⟨one,two⟩ v
    by_cases hv : v∈S
    · obtain ⟨i,_,eq⟩ := one v hv;exact ⟨i,eq⟩
    · obtain ⟨i,_,eq⟩ := two v (mem_compl.mpr hv);exact ⟨i,eq⟩

end PEqualNP.Outside.L_lib_3108_aux.Machine

open PEqualNP.Outside.L_lib_3108_aux

theorem PEqualNP.Outside.L_lib_3108 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let m := p
  let V := Fin m
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let fits := fun (holes : Nat) (names : Nat → Nat) =>
    let Y := bottom holes
    let live := fun (x y : Nat) => ∀ i < holes, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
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
        c x 0 = u ∧ c x Y = b ∧ ∀ i < holes, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < holes,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    ∃ (f : Fin 5 → Fin (Y+1) → Fin 3) (t : Fin p), ok f names t.val
  let F := fun (x : V → Fin p) => fits m (fun i => (x (Fin.ofNat m i)).val)
  let Word := V → Fin p
  let reads := fun (q : Nat) (route : List V) (D : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, D x ↔ reject ((List.range route.length).foldl
        (fun a j => stepAt j a (x (route.getD j 0))) start)
  let menu := fun (q R : Nat) (S : Finset V) (limited : Bool) (D : Word → Prop) =>
    ∃ P : Fin R → Word → Prop,
      (∀ x, D x ↔ ∃ j, P j x) ∧
      ∀ j, ∃ pre mid post : List V,
        (∀ v ∈ pre ++ post, v ∉ S) ∧ (∀ v ∈ mid, v ∈ S) ∧
        (limited = true → (pre ++ mid ++ post).length ≤ 64*(q+1)^2*(p+1)^2) ∧
        reads q (pre ++ mid ++ post) (P j)
  ∀ (q R : Nat) (S : Finset V), 6 ≤ q →
    let separated := fun (B : Finset Word) => ∀ x ∈ B, ∀ y ∈ B,
      x ≠ y → (∃ v ∈ S, x v ≠ y v) ∧ (∃ v ∉ S, x v ≠ y v)
    let cap := R*(q*(q-1))
    let leftHalf := (Finset.univ : Finset V).filter (fun v => v.val < n)
    let perfect := fun (x : Word) => ∀ v, x (x v) = v ∧ (v ∈ leftHalf ↔ x v ∉ leftHalf)
    (∀ B : Finset Word, (∀ x ∈ B, Function.Bijective x) → separated B →
      ∀ limited : Bool, menu q R S limited (fun x => x ∈ B) ↔ B.card ≤ cap) ∧
    ((menu q R leftHalf true perfect ↔ n.factorial ≤ cap) ∧
      ∃ D : Word → Prop, menu q 1 leftHalf true D ∧ (∀ x, perfect x → D x) ∧
        (∀ x, D x → ¬ F x))) := by
  intro k n p m V h bottom fits F Word reads menu q R S hq separated cap leftHalf perfect
  classical
  have hn : 0<n := by dsimp [n];omega
  letI : NeZero p := ⟨by dsimp [p];omega⟩
  have eqMenu (q R : ℕ) (T : Finset V) (l : Bool) (D : Word → Prop) :
      menu q R T l D ↔ Machine.menu q R T l D := Iff.rfl
  have geo (x : Word) : F x ↔ ¬ Function.Surjective x := physIff k x
  have half : leftHalf=Halves.left n := by
    ext i
    simp [leftHalf,Halves.left]
  have perf (x : Word) : perfect x ↔ Halves.perfect x := by
    unfold perfect Halves.perfect
    rw [half]
  constructor
  · intro B _ hs l
    exact (eqMenu _ _ _ _ _).trans (Machine.criterion hq R S B hs l)
  · constructor
    · have bank : (fun x : Word => perfect x) = (fun x => x∈Halves.bank n) := by
        funext x
        exact propext ((perf x).trans Halves.in_bank.symm)
      change menu q R leftHalf (true : Bool) (fun x => perfect x) ↔ _
      rw [bank,eqMenu,half,Machine.criterion hq R _ _ (Halves.sep_bank n) true,Halves.card_bank]
    · obtain ⟨D,menuD,yes,sound⟩ := Machine.cover hn hq
      refine ⟨D,(eqMenu _ _ _ _ _).2 (half ▸ menuD),fun x hx => yes x ((perf x).1 hx),?_⟩
      intro x hx hf
      exact (geo x).1 hf (sound x hx)

