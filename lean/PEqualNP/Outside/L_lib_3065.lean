import Mathlib
import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_3065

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
theorem mark_bottom {n i : Nat} (H : Nat → Nat) (hi : i<n) :
    markY n H (2*i+1) = bot H i := by
  have h₀ : 2*i+1 ≠ 0 := by omega
  have h₁ : 2*i+1 ≠ 2*n+1 := by omega
  have h₂ : (2*i+1-1)/2 = i := by omega
  have h₃ : (2*i+1)%2 ≠ 0 := by omega
  simp only [markY, ite_eq_right h₀, ite_eq_right h₁, h₂, ite_eq_right h₃, Nat.add_zero]
theorem mark_top {n i : Nat} (H : Nat → Nat) (_hi : i<n) :
    markY n H (2*i+2) = bot H i + H i := by
  have d : (2*i+2-1)/2 = i := by omega
  have h₀ : 2*i+2 ≠ 0 := by omega
  have h₁ : 2*i+2 ≠ 2*n+1 := by omega
  have h₂ : (2*i+2)%2 = 0 := by omega
  simp only [markY,ite_eq_right h₀,ite_eq_right h₁,d,h₂,ite_true]
theorem mark_bridge {n i : Nat} (H : Nat → Nat) (hi : i≤n) :
    markY n H (2*i+1) = markY n H (2*i)+1 := by
  cases i with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, mark_lo]
    by_cases e : n=0
    · subst n; simp [markY,bot_zero]
    · exact (mark_bottom H (show 0<n by omega)).trans (bot_zero H)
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
  · have b := (bot_mono H).monotone (show i≤j by omega)
    omega
theorem live_top {n i : Nat} (H : Nat → Nat) (x : Nat) : liveAt n H x (bot H i+H i) := by
  intro j _ h
  rcases lt_trichotomy j i with e|e|e
  · have := between (H:=H) e
    omega
  · subst j; omega
  · have := between (H:=H) e
    omega
theorem mark_cases {n j : Nat} (hj : j≤2*n+1) :
    j=0 ∨ j=2*n+1 ∨ ∃ i<n, j=2*i+1 ∨ j=2*i+2 := by
  by_cases z : j=0
  · exact Or.inl z
  by_cases last : j=2*n+1
  · exact Or.inr (Or.inl last)
  exact Or.inr (Or.inr ⟨(j-1)/2,by omega,by omega⟩)
theorem mark_live {n j : Nat} (H : Nat → Nat) (x : Nat) (hj : j≤2*n+1) :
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
    (hn : 0 < n) (large : ∀ i<n, 2 ≤ H i) (fr : frameOK n C R)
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
    obtain ⟨i, hi, start, finish⟩ := own_exists (H:=H) (n:=n) (by omega : 0<y) (by omega)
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
    (hn : 0 < n) (large : ∀ i<n, 2 ≤ H i) (fit : modelFits n M H C z) :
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
    (hn : 0 < n) (large : ∀ i<n, 2 ≤ H i) :
    physicalFits n M H C z ↔ modelFits n M H C z :=
  ⟨Geometry.physical_to_model,Geometry.model_to_physical hn large⟩
def fixedFrame (j x : Nat) : Fin 3 :=
  if j % 2 = 0 then (if x % 2 = 0 then 0 else 1)
  else (if x % 2 = 0 then 1 else 0)

def fixedMarks (u : Fin 4) (j : Nat) := fixedFrame j (markX u)

theorem fixedFrameOK (holes : Nat) : frameOK holes fixedMarks fixedFrame := by
  refine ⟨?_, ?_, fun _ _ _ => rfl⟩
  · intro j _ x _; by_cases a : j % 2 = 0 <;> by_cases b : x % 2 = 0 <;>
      simp [fixedFrame, a, b, show (x+1)%2 = (if x % 2=0 then 1 else 0) by split <;> omega]
  · intro i _ x _; by_cases a : x % 2 = 0 <;> simp [fixedFrame,a]

theorem railsFixed {A B : Ladder.Word} (a : Ladder.Valid 1 A) (b : Ladder.Valid 1 B)
    (a0 : A 0 = 0) (a1 : A 1 = 1) (b0 : B 0 = 1) (b1 : B 1 = 0) (n t : Nat) :
    Ladder.Occurs 1 (3*n) A B t ↔ ∃ k<n, t=2+3*k := by
  have hr (X : Ladder.Word) : Ladder.pref X 1 =
      if ((X 0).val+1)%3 = (X 1).val then 1 else 0 := by
    rw [show 1=0+1 by decide, Ladder.pref_succ, Ladder.pref_zero]
    split <;> rfl
  rw [Ladder.local_iff a b,hr,hr,a0,b0,a1,b1]
  norm_num
  constructor
  · rintro ⟨h1,h2,_⟩; exact ⟨t/3,by omega,by omega⟩
  · rintro ⟨k,hk,rfl⟩; push_cast; omega

theorem holeFixed {holes : Nat} {R : Frame} (ok : frameOK holes fixedMarks R)
    {i : Nat} (hi : i<holes) (n : Nat) (hn : 0<n) (w : Int) :
    holeWind (3*n) (R (2*i+1)) (R (2*i+2)) w ↔ -((n:Int)-1) ≤ w ∧ w ≤ (n:Int)-1 := by
  have pin (x : Fin 4) (j : Nat) (hj : j≤2*holes+1) := ok.2.2 x j hj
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
  have z (j : Nat) (hj : j≤2*holes+1) (eq : R j 3 = R j 1) : crossRow (R j)=0 := by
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
    have hu : u<n := by dsimp [u]; omega
    have hv : v<n := by dsimp [v]; omega
    refine ⟨2+3*u,2+3*v,(left _).mpr ⟨u,hu,rfl⟩,(right _).mpr ⟨v,hv,rfl⟩,?_⟩
    rw [cross₁,cross₂]
    dsimp [u,v]
    omega

theorem modelAvoid (n holes : Nat) (hn : 0<n) (names : Nat → Nat)
    (bounds : ∀ i<holes, names i < 2*n) :
    modelFits holes (fun _ => 2*n) (fun _ => 3*n) fixedMarks (fun i => (n:Int)-names i) ↔
      ∃ t : Fin (2*n), ∀ i<holes, t.val ≠ names i := by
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
  (∀ x≤4, ∀ y≤bot h holes,
    (¬ liveAt holes h x y → f x y=0) ∧
    (liveAt holes h x y →
      (x<4 → liveAt holes h (x+1) y → f x y ≠ f (x+1) y) ∧
      (y<bot h holes → liveAt holes h x (y+1) → f x y ≠ f x (y+1)))) ∧
  boundary holes (3*n) f ∧
  ∀ i<holes, Geometry.winding f (bot h i) (h i) % (6*((2*n:Nat):Int)) =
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
    boundary holes h f ↔ ∀ u : Fin 4, ∀ j≤2*holes+1,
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
    (eq : ∀ x≤4, ∀ y≤bot (fun _=>h) holes, liveAt holes (fun _=>h) x y → f x y=g x y)
    {i : Nat} (hi : i<holes) :
    Geometry.winding f (bot (fun _=>h) i) h = Geometry.winding g (bot (fun _=>h) i) h := by
  let H := fun _ : Nat => h
  have bound := Geometry.between (H:=H) hi
  change bot H i + h < bot H holes at bound
  let y := bot H i
  have atB (x : Nat) (hx : x≤4) : f x y = g x y := eq x hx y (by change _ ≤ bot H holes; dsimp [y]; omega) (Geometry.live_bottom H x)
  have atT (x : Nat) (hx : x≤4) : f x (y+h) = g x (y+h) := eq x hx _ (by change _ ≤ bot H holes; dsimp [y]; omega) (Geometry.live_top H x)
  have atR (x : Nat) (hx : x≤4) (hn : x≠2) (j : Nat) (hj : j≤h) :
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

theorem finitePhysical (n holes : Nat) (hn : 0<n) (names : Nat → Nat) :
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
    have eval (x : Nat) (hx : x≤4) (y : Nat) (hy : y≤Y) :
        d x y = if liveAt holes H x y then f x y else 0 := by
      dsimp [d,c,Fin.ofNat]
      simp only [Nat.mod_eq_of_lt (show x<5 by omega),Nat.mod_eq_of_lt (show y<Y+1 by omega)]
    have el (x : Nat) (hx : x≤4) (y : Nat) (hy : y≤Y) (hl : liveAt holes H x y) :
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
      change (x<4 → liveAt holes H (x+1) y → d x y ≠ d (x+1) y) ∧
        (y<Y → liveAt holes H x (y+1) → d x y ≠ d x (y+1))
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

theorem actualFits_iff (k holes : Nat) (hn : 0<holes) (names : Nat → Nat)
    (bounds : ∀ i<holes, names i < 2*(k+1)) :
    actualFits k holes names ↔ ∃ t : Fin (2*(k+1)), ∀ i<holes, t.val ≠ names i := by
  rw [actual_eq,finitePhysical _ _ (by omega),physical_iff_model hn (by intros; omega)]
  exact modelAvoid _ _ (by omega) names bounds

end PEqualNP.Outside.L_lib_3065

namespace PEqualNP.Outside.L_lib_3065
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
end PEqualNP.Outside.L_lib_3065

namespace PEqualNP.Outside.L_lib_3065

def Tgt {p : Nat} (E : Fin p → Fin p → Prop) (x : Fin p → Fin p) : Prop :=
  ∀ i : Fin p, x (x i) = i ∧ (x i = i ∨ E i (x i))

theorem range_split (n j : Nat) (h : j < n) :
    List.range n = List.range j ++ j :: List.range' (j+1) (n - (j+1)) := by
  rw [List.range_eq_range', List.range_eq_range']
  rw [show n = j + (1 + (n - (j+1))) by omega, ← List.range'_append]
  rw [show 1 + (n - (j + 1)) = (n - (j + 1)) + 1 by omega, List.range'_succ]
  simp only [Nat.zero_add, Nat.one_mul]
  rw [show j + (n - (j + 1) + 1) - (j + 1) = n - (j+1) by omega]

theorem fold_congr {p q : Nat} (f : Nat → Fin q → Fin p → Fin q) (pos : Nat → Fin p)
    (x y : Fin p → Fin p) (L : List Nat) (hxy : ∀ j ∈ L, x (pos j) = y (pos j)) (s : Fin q) :
    L.foldl (fun a j => f j a (x (pos j))) s = L.foldl (fun a j => f j a (y (pos j))) s := by
  induction L generalizing s with
  | nil => rfl
  | cons j L ih =>
    simp only [List.foldl_cons]
    rw [hxy j (by simp)]
    exact ih (fun i hi => hxy i (by simp [hi])) _

theorem singles {p q : Nat} (g : Fin p → Fin q) (hqp : q < p) :
    (Finset.univ.filter (fun σ => ∀ τ, τ ≠ σ → g τ ≠ g σ)).card ≤ q - 1 := by
  classical
  set A := Finset.univ.filter (fun σ => ∀ τ, τ ≠ σ → g τ ≠ g σ) with hA
  have memA : ∀ σ, σ ∈ A ↔ ∀ τ, τ ≠ σ → g τ ≠ g σ := by
    intro σ; rw [hA, Finset.mem_filter]; simp
  have inj : Set.InjOn g A := by
    intro a ha b _ hab
    by_contra hne
    exact (memA a).1 ha b (Ne.symm hne) hab.symm
  have hcard : (A.image g).card = A.card := Finset.card_image_of_injOn inj
  have hle : (A.image g).card ≤ q := by
    have := Finset.card_le_univ (A.image g); simpa using this
  by_contra hbig
  have hAq : A.card = q := by omega
  have huniv : A.image g = Finset.univ := by
    apply Finset.eq_univ_of_card; simp [hcard, hAq]
  have hlt : A.card < (Finset.univ : Finset (Fin p)).card := by simp [hAq, hqp]
  obtain ⟨τ, _, hτ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have : g τ ∈ A.image g := by rw [huniv]; exact Finset.mem_univ _
  obtain ⟨σ, hσ, hgs⟩ := Finset.mem_image.1 this
  have hne : τ ≠ σ := by intro e; exact hτ (e ▸ hσ)
  exact (memA σ).1 hσ τ hne hgs.symm

theorem swap_tgt {p : Nat} (E : Fin p → Fin p → Prop) (hsym : ∀ i j, E i j ↔ E j i)
    (v u : Fin p) (hu : u = v ∨ E v u) : Tgt E (Equiv.swap v u) := by
  intro i
  refine ⟨Equiv.swap_apply_self _ _ _, ?_⟩
  by_cases hiv : i = v
  · subst hiv
    rw [Equiv.swap_apply_left]
    rcases hu with h | h
    · exact Or.inl h
    · exact Or.inr h
  · by_cases hiu : i = u
    · subst hiu
      rw [Equiv.swap_apply_right]
      exact Or.inr ((hsym _ _).1 (hu.resolve_left hiv))
    · left; exact Equiv.swap_apply_of_ne_of_ne hiv hiu

theorem lower {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (E : Fin p → Fin p → Prop)
    (hirr : ∀ i, ¬ E i i) (hsym : ∀ i j, E i j ↔ E j i) (v : Fin p)
    (N : Finset (Fin p)) (hN : ∀ w, w ∈ N ↔ E v w)
    (len : Nat) (pos : Nat → Fin p)
    (hvis : ∀ j1 < len, ∀ j2 < len, pos j1 = v → pos j2 = v → j1 = j2)
    (D : (Fin p → Fin p) → Prop) (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q)
    (reject : Fin q → Prop)
    (hD : ∀ x, D x ↔ reject ((List.range len).foldl (fun a j => stepAt j a (x (pos j))) start))
    (htD : ∀ x, Tgt E x → D x) (hDs : ∀ x, D x → Function.Surjective x) :
    N.card + 1 ≤ q * (q - 1) := by
  classical

  obtain ⟨w, hw⟩ : ∃ w : Fin p, w ≠ v := by
    by_cases h0 : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
  have tid : Tgt E id := fun i => ⟨rfl, Or.inl rfl⟩
  by_cases hv : ∃ j0 < len, pos j0 = v
  swap
  · exfalso
    push_neg at hv
    let y : Fin p → Fin p := Function.update id v w
    have same : (List.range len).foldl (fun a j => stepAt j a ((id : Fin p → Fin p) (pos j))) start
        = (List.range len).foldl (fun a j => stepAt j a (y (pos j))) start := by
      apply fold_congr
      intro j hj
      have := hv j (List.mem_range.1 hj)
      simp only [y, Function.update_of_ne this]
    have hy : D y := (hD y).2 (same ▸ (hD id).1 (htD _ tid))
    obtain ⟨z, hz⟩ := hDs y hy v
    by_cases hzv : z = v
    · subst hzv; simp [y] at hz; exact hw hz
    · simp [y, Function.update_of_ne hzv] at hz; exact hzv hz
  obtain ⟨j0, hj0, hpj0⟩ := hv
  have hother : ∀ j < len, j ≠ j0 → pos j ≠ v := fun j hj hne e => hne (hvis j hj j0 hj0 e hpj0)
  let L1 := List.range j0
  let L2 := List.range' (j0+1) (len - (j0+1))
  have hsplit := range_split len j0 hj0
  let pre := fun (x : Fin p → Fin p) => L1.foldl (fun a j => stepAt j a (x (pos j))) start
  let post := fun (x : Fin p → Fin p) (s : Fin q) => L2.foldl (fun a j => stepAt j a (x (pos j))) s
  have hrun : ∀ x : Fin p → Fin p, (List.range len).foldl (fun a j => stepAt j a (x (pos j))) start
      = post x (stepAt j0 (pre x) (x v)) := by
    intro x
    rw [hsplit, List.foldl_append, List.foldl_cons, hpj0]
  have pre_eq : ∀ x y : Fin p → Fin p, (∀ z, z ≠ v → x z = y z) → pre x = pre y := by
    intro x y hxy
    apply fold_congr
    intro j hj
    have := List.mem_range.1 hj
    exact hxy _ (hother j (by omega) (by omega))
  have post_eq : ∀ x y : Fin p → Fin p, (∀ z, z ≠ v → x z = y z) → ∀ s, post x s = post y s := by
    intro x y hxy s
    apply fold_congr
    intro j hj
    have := List.mem_range'_1.1 hj
    exact hxy _ (hother j (by omega) (by omega))
  let S := insert v N
  have hvN : v ∉ N := fun h => hirr v ((hN v).1 h)
  have hSc : S.card = N.card + 1 := Finset.card_insert_of_notMem hvN
  by_cases hpq : p ≤ q * (q - 1)
  · have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    omega
  have hqp : q < p := by
    have : q ≤ q * (q - 1) := Nat.le_mul_of_pos_right q (by omega)
    omega
  let sig := fun (u : Fin p) => pre (Equiv.swap v u)
  have key : ∀ u ∈ S, ∀ σ, σ ≠ u → stepAt j0 (sig u) σ ≠ stepAt j0 (sig u) u := by
    intro u hu σ hσ heq
    have hu' : u = v ∨ E v u := by
      rcases Finset.mem_insert.1 hu with h | h
      · exact Or.inl h
      · exact Or.inr ((hN u).1 h)
    let xu : Fin p → Fin p := Equiv.swap v u
    have hxv : xu v = u := Equiv.swap_apply_left _ _
    let y := Function.update xu v σ
    have hoff : ∀ z, z ≠ v → y z = xu z := fun z hz => Function.update_of_ne hz _ _
    have hDx : D xu := htD _ (swap_tgt E hsym v u hu')
    have r1 := (hD xu).1 hDx
    have : D y := by
      apply (hD y).2
      rw [hrun y, pre_eq y xu hoff, post_eq y xu hoff]
      simp only [y, Function.update_self]
      rw [hrun xu, hxv] at r1
      exact heq ▸ r1
    obtain ⟨z, hz⟩ := hDs y this u
    by_cases hzv : z = v
    · subst hzv; simp [y] at hz; exact hσ hz
    · rw [hoff z hzv] at hz
      have : z = v := (Equiv.swap v u).injective (hz.trans hxv.symm)
      exact hzv this
  have hfib := Finset.card_eq_sum_card_fiberwise (f := sig) (s := S) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have hbound : ∀ s : Fin q, (S.filter (fun u => sig u = s)).card ≤ q - 1 := by
    intro s
    refine le_trans (Finset.card_le_card ?_) (singles (fun σ => stepAt j0 s σ) hqp)
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have := key u hu.1
    rw [hu.2] at this
    exact this
  have hsum : ∑ s : Fin q, (S.filter (fun u => sig u = s)).card ≤ ∑ _s : Fin q, (q - 1) :=
    Finset.sum_le_sum (fun s _ => hbound s)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

end PEqualNP.Outside.L_lib_3065

namespace PEqualNP.Outside.L_lib_3065

theorem run_list {p : Nat} {β : Type} (L : List (Fin p × (β → Fin p → β)))
    (d : Fin p × (β → Fin p → β)) (x : Fin p → Fin p) (s : β) :
    (List.range L.length).foldl (fun a j => (L.getD j d).2 a (x (L.getD j d).1)) s
      = L.foldl (fun a i => i.2 a (x i.1)) s := by
  induction L generalizing s with
  | nil => rfl
  | cons i L ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, List.foldl_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact ih _

theorem idx_unique {p : Nat} {β : Type} (A B : List (Fin p × β)) (i d : Fin p × β) (v : Fin p)
    (hi : i.1 = v) (hA : ∀ a ∈ A, a.1 ≠ v) (hB : ∀ b ∈ B, b.1 ≠ v) :
    ∀ j, (j < (A ++ i :: B).length ∧ ((A ++ i :: B).getD j d).1 = v) ↔ j = A.length := by
  intro j
  constructor
  · rintro ⟨hj, hv⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [List.getD_append _ _ _ _ hlt, List.getD_eq_getElem _ _ hlt] at hv
      exact hA _ (List.getElem_mem hlt) hv
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hv
      obtain ⟨k, hk⟩ : ∃ k, j - A.length = k + 1 := ⟨j - A.length - 1, by omega⟩
      rw [hk, List.getD_cons_succ] at hv
      have hkB : k < B.length := by
        simp only [List.length_append, List.length_cons] at hj; omega
      rw [List.getD_eq_getElem _ _ hkB] at hv
      exact hB _ (List.getElem_mem hkB) hv
  · rintro rfl
    refine ⟨by simp, ?_⟩
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    exact hi

theorem claim_fold {p : Nat} {β : Type} (x : Fin p → Fin p) (v c : Fin p) (g : Fin p → β → β)
    (l : List (Fin p)) (hl : l.Nodup) (hc : ∀ w ∈ l, x w = v → w = c) (s : β) :
    l.foldl (fun s w => if x w = v then g w s else s) s
      = if c ∈ l ∧ x c = v then g c s else s := by
  induction l generalizing s with
  | nil => simp
  | cons w l ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldl_cons, ih hl.2 (fun u hu => hc u (List.mem_cons_of_mem _ hu))]
    by_cases hw : x w = v
    · have hwc : w = c := hc w List.mem_cons_self hw
      subst hwc
      simp [hw, hl.1]
    · rw [if_neg hw]
      by_cases hcw : c = w
      · subst hcw; simp [hw]
      · simp [hcw]

theorem monitor {p : Nat} {β γ : Type} (x : Fin p → Fin p) (bad : β)
    (f : γ → List (Fin p × (β → Fin p → β))) (P : γ → Prop)
    (hf : ∀ e s, (f e).foldl (fun a i => i.2 a (x i.1)) s ≠ bad ↔ s ≠ bad ∧ P e)
    (l : List γ) (s : β) :
    (l.flatMap f).foldl (fun a i => i.2 a (x i.1)) s ≠ bad ↔ s ≠ bad ∧ ∀ e ∈ l, P e := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
    rw [List.flatMap_cons, List.foldl_append, ih, hf]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem len_flat {p : Nat} {β γ : Type} (f : γ → List (Fin p × β)) (hf : ∀ e, (f e).length = 2)
    (l : List γ) : (l.flatMap f).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons e l ih => rw [List.flatMap_cons, List.length_append, ih, hf, List.length_cons]; ring

noncomputable def chk {β : Type} (P : Prop) (a b : β) : β := @ite β P (Classical.propDecidable P) a b

theorem chk_pos {β : Type} {P : Prop} (h : P) (a b : β) : chk P a b = a := by
  unfold chk; exact @if_pos _ (Classical.propDecidable P) h _ _ _

theorem chk_neg {β : Type} {P : Prop} (h : ¬ P) (a b : β) : chk P a b = b := by
  unfold chk; exact @if_neg _ (Classical.propDecidable P) h _ _ _

def cap {q : Nat} (hq : 3 ≤ q) (n : Nat) : Fin q := ⟨min 2 n, by omega⟩

theorem cap_val {q : Nat} (hq : 3 ≤ q) (n : Nat) : (cap hq n).val = min 2 n := rfl

theorem d1_fold {p q : Nat} (hq : 3 ≤ q) (leg : Fin p → Fin p → Prop) (v : Fin p)
    (x : Fin p → Fin p) (W : List (Fin p)) (s : Fin q) (hs : s.val ≤ 2) :
    (W.map (fun w => (w, fun (s : Fin q) (σ : Fin p) =>
        chk (leg w σ) (cap hq (s.val + if σ = v then 1 else 0)) (cap hq 2)))).foldl
        (fun a i => i.2 a (x i.1)) s
      = chk (∀ w ∈ W, leg w (x w))
          (cap hq (s.val + (W.map (fun w => if x w = v then 1 else 0)).sum)) (cap hq 2) := by
  induction W generalizing s with
  | nil =>
    rw [chk_pos (by simp)]
    apply Fin.ext; simp [cap_val]; omega
  | cons w W ih =>
    rw [List.map_cons, List.foldl_cons]
    simp only []
    have hcons : (∀ u ∈ w :: W, leg u (x u)) ↔ leg w (x w) ∧ ∀ u ∈ W, leg u (x u) := by
      simp only [List.mem_cons, forall_eq_or_imp]
    by_cases hw : leg w (x w)
    · rw [chk_pos hw, ih _ (by rw [cap_val]; omega)]
      by_cases hall : ∀ u ∈ W, leg u (x u)
      · rw [chk_pos hall, chk_pos (hcons.2 ⟨hw, hall⟩)]
        apply Fin.ext; simp only [cap_val, List.map_cons, List.sum_cons]; omega
      · have hn : ¬ (∀ u ∈ w :: W, leg u (x u)) := fun h => hall (hcons.1 h).2
        rw [chk_neg hall, chk_neg hn]
    · have hn : ¬ (∀ u ∈ w :: W, leg u (x u)) := fun h => hw (hcons.1 h).1
      rw [chk_neg hw, ih _ (by rw [cap_val]; omega), chk_neg hn]
      by_cases hall : ∀ u ∈ W, leg u (x u)
      · rw [chk_pos hall]; apply Fin.ext; simp only [cap_val]; omega
      · rw [chk_neg hall]

theorem codes {p q : Nat} (hq : 2 ≤ q) (S : Finset (Fin p)) (hS : S.card ≤ q * (q - 1)) :
    ∃ (R Lb : Fin p → Fin q), (∀ a, (Lb a).val < q - 1) ∧
      ∀ a ∈ S, ∀ b ∈ S, R a = R b → Lb a = Lb b → a = b := by
  classical
  obtain ⟨e⟩ : Nonempty (S ↪ Fin (q * (q - 1))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hS)
  let code := fun a : Fin p => if h : a ∈ S then (e ⟨a, h⟩).val else 0
  have hpos : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hcode : ∀ a, code a < (q - 1) * q := by
    intro a
    rw [Nat.mul_comm]
    simp only [code]
    split_ifs
    · exact (e _).isLt
    · exact hpos
  refine ⟨fun a => ⟨code a / (q - 1), Nat.div_lt_of_lt_mul (hcode a)⟩,
    fun a => ⟨code a % (q - 1), by have := Nat.mod_lt (code a) (by omega : q - 1 > 0); omega⟩,
    fun a => Nat.mod_lt _ (by omega), ?_⟩
  intro a ha b hb hR hL
  have h1 : code a / (q - 1) = code b / (q - 1) := congrArg Fin.val hR
  have h2 : code a % (q - 1) = code b % (q - 1) := congrArg Fin.val hL
  have h3 : code a = code b := by
    rw [← Nat.div_add_mod (code a) (q - 1), ← Nat.div_add_mod (code b) (q - 1), h1, h2]
  simp only [code, dif_pos ha, dif_pos hb] at h3
  have := e.injective (Fin.ext h3)
  exact congrArg Subtype.val this

end PEqualNP.Outside.L_lib_3065

namespace PEqualNP.Outside.L_lib_3065

def Scr {p : Nat} (E : Fin p → Fin p → Prop) (v : Fin p) (x : Fin p → Fin p) : Prop :=
  (∀ w, w ≠ v → x w = w ∨ E w (x w)) ∧
  (∀ a b, a ≠ v → b ≠ v → x a = v → x b = v → a = b) ∧
  (∀ a b, a ≠ v → b ≠ v → a < b → E a b → (x a = b ↔ x b = a))

theorem tgt_scr {p : Nat} (E : Fin p → Fin p → Prop) (v : Fin p) (x : Fin p → Fin p)
    (h : Tgt E x) : Scr E v x := by
  refine ⟨fun w _ => (h w).2, fun a b _ _ ha hb => ?_, fun a b _ _ _ _ => ?_⟩
  · rw [← (h a).1, ← (h b).1, ha, hb]
  · constructor
    · intro e; rw [← e]; exact (h a).1
    · intro e; rw [← e]; exact (h b).1

theorem tgt_build {p : Nat} (E : Fin p → Fin p → Prop) (hirr : ∀ i, ¬ E i i)
    (hsym : ∀ i j, E i j ↔ E j i) (v c : Fin p) (x : Fin p → Fin p) (hs : Scr E v x)
    (hc : (c = v ∧ ∀ w, w ≠ v → x w ≠ v) ∨ (c ≠ v ∧ E v c ∧ x c = v))
    (hxv : x v = c) : Tgt E x := by
  obtain ⟨hleg, huniq, hrec⟩ := hs
  intro i
  by_cases hiv : i = v
  · subst hiv
    rcases hc with ⟨h1, _⟩ | ⟨_, h2, h3⟩
    · have e : x i = i := hxv.trans h1
      rw [e, e]; exact ⟨rfl, Or.inl rfl⟩
    · rw [hxv]; exact ⟨h3, Or.inr h2⟩
  · rcases hleg i hiv with h | h
    · rw [h, h]; exact ⟨rfl, Or.inl rfl⟩
    · refine ⟨?_, Or.inr h⟩
      by_cases hu : x i = v
      · rcases hc with ⟨_, h2⟩ | ⟨h1, _, h3⟩
        · exact absurd hu (h2 i hiv)
        · have := huniq i c hiv h1 hu h3
          rw [hu, hxv, this]
      · have hne : i ≠ x i := fun e => hirr i (by rw [← e] at h; exact h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hrec i (x i) hiv hu hlt h).1 rfl
        · exact ((hrec (x i) i hu hiv hgt ((hsym i (x i)).1 h)).2 rfl)

theorem claimant {p : Nat} (E : Fin p → Fin p → Prop) (hirr : ∀ i, ¬ E i i)
    (hsym : ∀ i j, E i j ↔ E j i) (v : Fin p) (x : Fin p → Fin p) (hs : Scr E v x) :
    ∃ c, (c = v ∨ (c ≠ v ∧ E v c ∧ x c = v)) ∧ (∀ w, E v w → x w = v → w = c) ∧
      (Tgt E x ↔ x v = c) := by
  by_cases hex : ∃ c, c ≠ v ∧ x c = v
  · obtain ⟨c, hcv, hxc⟩ := hex
    have hEc : E v c := by
      rcases hs.1 c hcv with h | h
      · exact absurd (h.symm.trans hxc) hcv
      · rw [hxc] at h; exact (hsym _ _).1 h
    refine ⟨c, Or.inr ⟨hcv, hEc, hxc⟩, fun w hw hxw => ?_, ?_, ?_⟩
    · exact hs.2.1 w c (fun e => hirr v (e ▸ hw)) hcv hxw hxc
    · intro ht; rw [← hxc]; exact (ht c).1
    · exact tgt_build E hirr hsym v c x hs (Or.inr ⟨hcv, hEc, hxc⟩)
  · push_neg at hex
    have hno : ∀ w, w ≠ v → x w ≠ v := hex
    refine ⟨v, Or.inl rfl, fun w hw hxw => absurd hxw (hno w (fun e => hirr v (e ▸ hw))), ?_, ?_⟩
    · intro ht
      by_contra hne
      exact hno (x v) hne (ht v).1
    · exact tgt_build E hirr hsym v v x hs (Or.inl ⟨rfl, hno⟩)

end PEqualNP.Outside.L_lib_3065

namespace PEqualNP.Outside.L_lib_3065

def blk {p q : Nat} (hq : 3 ≤ q) (e : Fin p × Fin p) : List (Fin p × (Fin q → Fin p → Fin q)) :=
  [(e.1, fun s σ => if s = cap hq 2 then cap hq 2 else (if σ = e.2 then cap hq 1 else cap hq 0)),
   (e.2, fun s σ => if s = cap hq 2 then cap hq 2 else
      (if ((σ = e.1) ↔ (s = cap hq 1)) then cap hq 0 else cap hq 2))]

theorem cap_ne {q : Nat} (hq : 3 ≤ q) : cap hq 0 ≠ cap hq 2 ∧ cap hq 1 ≠ cap hq 2 ∧ cap hq 0 ≠ cap hq 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> have := congrArg Fin.val h <;>
    simp [cap_val] at this

theorem blk_fold {p q : Nat} (hq : 3 ≤ q) (x : Fin p → Fin p) (e : Fin p × Fin p) (s : Fin q) :
    (blk hq e).foldl (fun a i => i.2 a (x i.1)) s ≠ cap hq 2 ↔
      s ≠ cap hq 2 ∧ (x e.1 = e.2 ↔ x e.2 = e.1) := by
  obtain ⟨h02, h12, h01⟩ := cap_ne hq
  simp only [blk, List.foldl_cons, List.foldl_nil]
  by_cases hs : s = cap hq 2
  · simp [hs]
  · rw [if_neg hs]
    by_cases ha : x e.1 = e.2
    · rw [if_pos ha, if_neg h12]
      simp only [iff_true, hs, ha, true_iff, not_false_eq_true, true_and]
      split_ifs with hb <;> simp_all
    · rw [if_neg ha, if_neg h02]
      simp only [hs, ha, false_iff, not_false_eq_true, true_and]
      split_ifs with hb <;> simp_all

theorem upper {p q : Nat} (hp : 2 ≤ p) (hq : 3 ≤ q) (E : Fin p → Fin p → Prop)
    (hirr : ∀ i, ¬ E i i) (hsym : ∀ i j, E i j ↔ E j i) (v : Fin p)
    (N : Finset (Fin p)) (hN : ∀ w, w ∈ N ↔ E v w)
    (Ed : Finset (Fin p × Fin p)) (hEd : ∀ e, e ∈ Ed ↔ e.1 < e.2 ∧ E e.1 e.2)
    (hdeg : N.card + 1 ≤ q * (q - 1)) :
    ∃ (len : Nat) (pos : Nat → Fin p), len ≤ 3*p + 2*Ed.card ∧
      (∃ j0, ∀ j, (j < len ∧ pos j = v) ↔ j = j0) ∧
      ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
        ∀ x, Tgt E x ↔
          reject ((List.range len).foldl (fun a j => stepAt j a (x (pos j))) start) := by
  classical
  obtain ⟨w0, hw0⟩ : ∃ w : Fin p, w ≠ v := by
    by_cases h0 : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
  have hvN : v ∉ N := fun h => hirr v ((hN v).1 h)
  have hNv : ∀ w ∈ N, w ≠ v := fun w hw e => hvN (e ▸ hw)
  obtain ⟨S, hSdef⟩ : ∃ S, S = insert v N := ⟨_, rfl⟩
  have hSc : S.card = N.card + 1 := hSdef ▸ Finset.card_insert_of_notMem hvN
  obtain ⟨R, Lb, hLb, hinj⟩ := codes (q := q) (by omega) S (by omega)
  obtain ⟨h02, h12, h01⟩ := cap_ne hq
  let G0 : Fin q := cap hq 0
  let G2 : Fin q := cap hq 2
  let FAIL : Fin q := ⟨q - 1, by omega⟩
  let NL := N.toList
  let Wset := Finset.univ.filter (fun w : Fin p => w ≠ v)
  let Wl := Wset.toList
  let ELs := Ed.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v)
  let EL := ELs.toList
  let leg := fun (w σ : Fin p) => σ = w ∨ E w σ
  let LA : List (Fin p × (Fin q → Fin p → Fin q)) :=
    NL.map (fun w => (w, fun s σ => if σ = v then R w else s))
  let iB : Fin p × (Fin q → Fin p → Fin q) :=
    (v, fun s σ => if σ ∈ S ∧ R σ = s then Lb σ else FAIL)
  let LC : List (Fin p × (Fin q → Fin p → Fin q)) :=
    NL.map (fun w => (w, fun s σ => if σ = v then Equiv.swap (Lb w) (Lb v) s else s))
  let iC : Fin p × (Fin q → Fin p → Fin q) := (w0, fun s _ => if s = Lb v then G0 else G2)
  let LD1 : List (Fin p × (Fin q → Fin p → Fin q)) := Wl.map (fun w => (w, fun (s : Fin q) (σ : Fin p) =>
        chk (leg w σ) (cap hq (s.val + if σ = v then 1 else 0)) (cap hq 2)))
  let LD2 := EL.flatMap (blk hq)
  let Prog := LA ++ iB :: (LC ++ iC :: (LD1 ++ LD2))
  let dflt : Fin p × (Fin q → Fin p → Fin q) := (v, fun s _ => s)
  refine ⟨Prog.length, fun j => (Prog.getD j dflt).1, ?_,
    ⟨LA.length, idx_unique LA _ iB dflt v rfl ?_ ?_⟩,
    R v, fun j => (Prog.getD j dflt).2, fun s => s ≠ G2, ?_⟩
  · have h1 : NL.length = N.card := Finset.length_toList N
    have h2 : Wl.length = p - 1 := by
      simp only [Wl, Wset, Finset.length_toList, Finset.filter_ne', Finset.mem_univ,
        Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
    have h3 : EL.length ≤ Ed.card := by
      simp only [EL, ELs, Finset.length_toList]; exact Finset.card_filter_le _ _
    have h4 : LD2.length = 2 * EL.length := len_flat _ (fun e => rfl) EL
    have h5 : N.card ≤ p - 1 := by
      have : N ⊆ Finset.univ.erase v := fun w hw => Finset.mem_erase.2 ⟨hNv w hw, Finset.mem_univ _⟩
      have := Finset.card_le_card this
      simpa [Finset.card_erase_of_mem] using this
    simp only [Prog, List.length_append, List.length_cons, LA, LC, LD1, List.length_map]
    omega
  · intro a ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
    exact hNv w (Finset.mem_toList.1 hw)
  · intro b hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hb | hb | hb | hb
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb
      exact hNv w (Finset.mem_toList.1 hw)
    · rw [hb]; exact hw0
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hb
      have := Finset.mem_toList.1 hw
      simp only [Wset, Finset.mem_filter] at this
      exact this.2
    · obtain ⟨e, he, hbe⟩ := List.mem_flatMap.1 hb
      have he' := Finset.mem_filter.1 (Finset.mem_toList.1 he)
      simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at hbe
      rcases hbe with rfl | rfl
      · exact he'.2.1
      · exact he'.2.2
  intro x
  show Tgt E x ↔ (List.range Prog.length).foldl
    (fun a j => (Prog.getD j dflt).2 a (x (Prog.getD j dflt).1)) (R v) ≠ G2
  rw [run_list]
  obtain ⟨sC, hsC⟩ : ∃ sC, sC = LC.foldl (fun a i => i.2 a (x i.1))
      (iB.2 (LA.foldl (fun a i => i.2 a (x i.1)) (R v)) (x v)) := ⟨_, rfl⟩
  have hsplit : Prog.foldl (fun a i => i.2 a (x i.1)) (R v) =
      LD2.foldl (fun a i => i.2 a (x i.1)) (LD1.foldl (fun a i => i.2 a (x i.1))
        (if sC = Lb v then G0 else G2)) := by
    rw [hsC]
    simp only [Prog, List.foldl_append, List.foldl_cons]
    rfl
  have tLeg : (∀ w ∈ Wl, leg w (x w)) ↔ ∀ w, w ≠ v → x w = w ∨ E w (x w) := by
    simp [Wl, Wset, leg]
  have tCnt : (Wl.map (fun w => if x w = v then 1 else 0)).sum = (Wset.filter (fun w => x w = v)).card := by
    rw [Finset.sum_map_toList, Finset.card_filter]
  have tUniq : (Wset.filter (fun w => x w = v)).card ≤ 1 ↔
      ∀ a b, a ≠ v → b ≠ v → x a = v → x b = v → a = b := by
    rw [Finset.card_le_one]
    simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h a b ha hb hxa hxb; exact h a ⟨ha, hxa⟩ b ⟨hb, hxb⟩
    · intro h a ha b hb; exact h a b ha.1 hb.1 ha.2 hb.2
  have tRec : (∀ e ∈ EL, (x e.1 = e.2 ↔ x e.2 = e.1)) ↔
      ∀ a b, a ≠ v → b ≠ v → a < b → E a b → (x a = b ↔ x b = a) := by
    constructor
    · intro h a b ha hb hab hE
      exact h (a, b) (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨(hEd _).2 ⟨hab, hE⟩, ha, hb⟩))
    · intro h e he
      have he' := Finset.mem_filter.1 (Finset.mem_toList.1 he)
      have he'' := (hEd e).1 he'.1
      exact h e.1 e.2 he'.2.1 he'.2.2 he''.1 he''.2
  have star : LD2.foldl (fun a i => i.2 a (x i.1)) (LD1.foldl (fun a i => i.2 a (x i.1))
        (if sC = Lb v then G0 else G2)) ≠ G2 ↔ sC = Lb v ∧ Scr E v x := by
    rw [monitor x G2 (blk hq) _ (fun e s => blk_fold hq x e s) EL]
    have hval : (if sC = Lb v then G0 else G2).val ≤ 2 := by
      split_ifs <;> simp [G0, G2, cap_val]
    rw [d1_fold hq leg v x Wl _ hval, tRec, tCnt]
    unfold Scr
    by_cases hC : sC = Lb v
    · rw [if_pos hC]
      by_cases hl : ∀ w ∈ Wl, leg w (x w)
      · rw [chk_pos hl]
        have : cap hq ((G0).val + (Wset.filter (fun w => x w = v)).card) ≠ G2 ↔
            (Wset.filter (fun w => x w = v)).card ≤ 1 := by
          simp only [G0, G2, ne_eq, Fin.ext_iff, cap_val]; omega
        rw [this, tUniq]
        have := tLeg.1 hl
        tauto
      · rw [chk_neg hl]
        have := mt tLeg.2 hl
        tauto
    · rw [if_neg hC]
      have : chk (∀ w ∈ Wl, leg w (x w)) (cap hq ((G2).val + (Wset.filter (fun w => x w = v)).card)) (cap hq 2) = G2 := by
        unfold chk; split_ifs <;> apply Fin.ext <;> simp [G2, cap_val]
      rw [this]
      tauto
  have hNL : NL.Nodup := Finset.nodup_toList N
  have sC_iff : Scr E v x → ∀ c, (c = v ∨ (c ≠ v ∧ E v c ∧ x c = v)) →
      (∀ w, E v w → x w = v → w = c) → (sC = Lb v ↔ x v = c) := by
    intro _ c hc hcl
    have hcS : c ∈ S := by
      rw [hSdef]
      rcases hc with rfl | ⟨_, hEc, _⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((hN c).2 hEc)
    have hcl' : ∀ w ∈ NL, x w = v → w = c :=
      fun w hw hx => hcl w ((hN w).1 (Finset.mem_toList.1 hw)) hx
    have hA : LA.foldl (fun a i => i.2 a (x i.1)) (R v) = R c := by
      simp only [LA, List.foldl_map]
      refine (claim_fold x v c (fun w _ => R w) NL hNL hcl' (R v)).trans ?_
      rcases hc with rfl | ⟨hcv, hEc, hxc⟩
      · split_ifs <;> rfl
      · rw [if_pos ⟨Finset.mem_toList.2 ((hN c).2 hEc), hxc⟩]
    have hCC : ∀ s, LC.foldl (fun a i => i.2 a (x i.1)) s = Equiv.swap (Lb c) (Lb v) s := by
      intro s
      simp only [LC, List.foldl_map]
      refine (claim_fold x v c (fun w s => Equiv.swap (Lb w) (Lb v) s) NL hNL hcl' s).trans ?_
      rcases hc with rfl | ⟨hcv, hEc, hxc⟩
      · split_ifs <;> simp [Equiv.swap_self]
      · rw [if_pos ⟨Finset.mem_toList.2 ((hN c).2 hEc), hxc⟩]
    rw [hsC, hCC, hA, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    show (if x v ∈ S ∧ R (x v) = R c then Lb (x v) else FAIL) = Lb c ↔ x v = c
    split_ifs with hcond
    · constructor
      · intro h; exact hinj _ hcond.1 _ hcS hcond.2 h
      · intro h; rw [h]
    · constructor
      · intro h
        exfalso
        have h1 := congrArg Fin.val h
        have h2 := hLb c
        simp only [FAIL] at h1
        omega
      · intro h; exfalso; apply hcond; rw [h]; exact ⟨hcS, rfl⟩
  rw [hsplit, star]
  constructor
  · intro ht
    have hs := tgt_scr E v x ht
    obtain ⟨c, hc, hcl, htc⟩ := claimant E hirr hsym v x hs
    exact ⟨(sC_iff hs c hc hcl).2 (htc.1 ht), hs⟩
  · rintro ⟨hC, hs⟩
    obtain ⟨c, hc, hcl, htc⟩ := claimant E hirr hsym v x hs
    exact htc.2 ((sC_iff hs c hc hcl).1 hC)

end PEqualNP.Outside.L_lib_3065

namespace PEqualNP.Outside.L_lib_3065

theorem mem_filter_g {α : Type} {P : α → Prop} {d : DecidablePred P} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α P d s ↔ a ∈ s ∧ P a := Finset.mem_filter

end PEqualNP.Outside.L_lib_3065

theorem PEqualNP.Outside.L_lib_3065 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
  let visits := fun (len : Nat) (pos : Nat → V) (v : V) =>
    ((Finset.range len).filter (fun j => pos j = v)).card
  let reads := fun (q len : Nat) (pos : Nat → V) (D : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, D x ↔ reject ((List.range len).foldl
        (fun a j => stepAt j a (x (pos j))) start)
  ∀ E : V → V → Prop, (∀ i, ¬ E i i) → (∀ i j, E i j ↔ E j i) →
    let degree := fun v => ((Finset.univ : Finset V).filter (E v)).card
    let target := fun (x : Word) => ∀ i : V, x (x i) = i ∧ (x i = i ∨ E i (x i))
    let works := fun (exact : Bool) (q len : Nat) (pos : Nat → V) =>
      if exact then reads q len pos target
      else ∃ D : Word → Prop, reads q len pos D ∧
        ∀ x : Word, (target x → D x) ∧ (D x → ¬ F x)
    let edges := ((Finset.univ : Finset (V × V)).filter (fun e => e.1 < e.2 ∧ E e.1 e.2)).card
    ∀ (v : V) (q : Nat), 3 ≤ q → ∀ exact : Bool,
      ((∃ (len : Nat) (pos : Nat → V), visits len pos v ≤ 1 ∧ works exact q len pos) →
        degree v + 1 ≤ q*(q-1)) ∧
      (degree v + 1 ≤ q*(q-1) → ∃ (len : Nat) (pos : Nat → V),
        len ≤ 3*p+2*edges ∧ visits len pos v = 1 ∧ works exact q len pos)) := by
  intro k n p m V h bottom fits F Word visits reads E hirr hsym degree target works edges v q hq exact
  have hp : 2 ≤ p := show 2 ≤ 2 * (k + 1) by omega
  have hF : ∀ x : V → Fin p, F x ↔ ¬ Function.Surjective x :=
    fun x => PEqualNP.Outside.L_lib_3065.physIff k x
  have hN : ∀ w, w ∈ (@Finset.filter V (E v) (fun _ => Classical.propDecidable _) Finset.univ) ↔ E v w :=
    fun w => by rw [PEqualNP.Outside.L_lib_3065.mem_filter_g]; simp
  have hEd : ∀ e, e ∈ (@Finset.filter (V × V) (fun e => e.1 < e.2 ∧ E e.1 e.2)
      (fun _ => Classical.propDecidable _) Finset.univ) ↔ e.1 < e.2 ∧ E e.1 e.2 :=
    fun e => by rw [PEqualNP.Outside.L_lib_3065.mem_filter_g]; simp
  constructor
  · rintro ⟨len, pos, hv, hw⟩
    have hvis : ∀ j1 < len, ∀ j2 < len, pos j1 = v → pos j2 = v → j1 = j2 := by
      intro j1 h1 j2 h2 e1 e2
      exact Finset.card_le_one.1 hv j1
        (PEqualNP.Outside.L_lib_3065.mem_filter_g.2 ⟨Finset.mem_range.2 h1, e1⟩) j2
        (PEqualNP.Outside.L_lib_3065.mem_filter_g.2 ⟨Finset.mem_range.2 h2, e2⟩)
    obtain ⟨D, hread, htD, hDs⟩ : ∃ D : Word → Prop, reads q len pos D ∧
        (∀ x, PEqualNP.Outside.L_lib_3065.Tgt E x → D x) ∧
        (∀ x, D x → Function.Surjective x) := by
      cases exact
      · have e : works false q len pos = (∃ D : Word → Prop, reads q len pos D ∧
            ∀ x : Word, (target x → D x) ∧ (D x → ¬ F x)) := if_neg (by simp)
        rw [e] at hw
        obtain ⟨D, hr, hD⟩ := hw
        refine ⟨D, hr, fun x hx => (hD x).1 hx, fun x hx => ?_⟩
        have := (hD x).2 hx
        rw [hF] at this
        exact not_not.1 this
      · have e : works true q len pos = reads q len pos target := if_pos rfl
        rw [e] at hw
        exact ⟨target, hw, fun x hx => hx, fun x hx => fun i => ⟨x i, (hx i).1⟩⟩
    obtain ⟨start, stepAt, reject, hD⟩ := hread
    exact PEqualNP.Outside.L_lib_3065.lower hp (by omega) E hirr hsym v _ hN len pos hvis D
      start stepAt reject hD htD hDs
  · intro hdeg
    obtain ⟨len, pos, hlen, ⟨j0, hj0⟩, start, stepAt, reject, hT⟩ :=
      PEqualNP.Outside.L_lib_3065.upper hp hq E hirr hsym v _ hN _ hEd hdeg
    refine ⟨len, pos, hlen, ?_, ?_⟩
    · apply Finset.card_eq_one.2
      refine ⟨j0, ?_⟩
      ext j
      rw [PEqualNP.Outside.L_lib_3065.mem_filter_g, Finset.mem_range, Finset.mem_singleton]
      exact hj0 j
    · cases exact
      · have e : works false q len pos = (∃ D : Word → Prop, reads q len pos D ∧
            ∀ x : Word, (target x → D x) ∧ (D x → ¬ F x)) := if_neg (by simp)
        rw [e]
        refine ⟨target, ⟨start, stepAt, reject, hT⟩, fun x => ⟨id, fun hx => ?_⟩⟩
        rw [hF]
        exact not_not.2 (fun i => ⟨x i, (hx i).1⟩)
      · have e : works true q len pos = reads q len pos target := if_pos rfl
        rw [e]
        exact ⟨start, stepAt, reject, hT⟩
