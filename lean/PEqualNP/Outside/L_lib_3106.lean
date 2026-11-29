import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3106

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

end PEqualNP.Outside.L_lib_3106

namespace PEqualNP.Outside.L_lib_3106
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
end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

theorem reads_of_sigma {p q : ℕ} [NeZero p] (route : List (Fin p))
    (D : (Fin p → Fin p) → Prop) (σ : ℕ → (Fin p → Fin p) → Fin q)
    (h0 : ∀ x y, σ 0 x = σ 0 y)
    (hs : ∀ t < route.length, ∀ x y, σ t x = σ t y →
      x (route.getD t 0) = y (route.getD t 0) → σ (t+1) x = σ (t+1) y)
    (hD : ∀ x y, σ route.length x = σ route.length y → (D x ↔ D y)) :
    ∃ (start : Fin q) (stepAt : ℕ → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x, D x ↔ reject ((List.range route.length).foldl
        (fun a j => stepAt j a (x (route.getD j 0))) start) := by
  classical
  let x0 : Fin p → Fin p := fun _ => 0
  let stepAt : ℕ → Fin q → Fin p → Fin q := fun t s a =>
    if h : ∃ y, σ t y = s ∧ y (route.getD t 0) = a then σ (t+1) h.choose else s
  refine ⟨σ 0 x0, stepAt, fun s => ∃ y, σ route.length y = s ∧ D y, ?_⟩
  have key : ∀ t ≤ route.length, ∀ x : Fin p → Fin p, (List.range t).foldl
      (fun a j => stepAt j a (x (route.getD j 0))) (σ 0 x0) = σ t x := by
    intro t
    induction t with
    | zero => intro _ x; simp only [List.range_zero, List.foldl_nil]; exact h0 x0 x
    | succ t ih =>
      intro ht x
      rw [List.range_succ, List.foldl_append, ih (by omega) x]
      simp only [List.foldl_cons, List.foldl_nil]
      have hex : ∃ y, σ t y = σ t x ∧ y (route.getD t 0) = x (route.getD t 0) := ⟨x, rfl, rfl⟩
      show (if h : ∃ y, σ t y = σ t x ∧ y (route.getD t 0) = x (route.getD t 0)
        then σ (t+1) h.choose else σ t x) = σ (t+1) x
      rw [dif_pos hex]
      exact hs t (by omega) _ _ hex.choose_spec.1 hex.choose_spec.2
  intro x
  rw [key _ le_rfl x]
  constructor
  · intro hx; exact ⟨x, rfl, hx⟩
  · rintro ⟨y, hy, hDy⟩; exact (hD y x hy).1 hDy

abbrev Mem := ℕ → ZMod 2

structure Ent (p : ℕ) where
  v : Fin p
  f : Mem → Fin p → Option Mem
  S : Finset ℕ

noncomputable def chkS (S : Finset ℕ) (m : Mem) : Option Mem :=
  @ite _ (∀ i ∉ S, m i = 0) (Classical.propDecidable _) (some m) none

noncomputable def estep {p : ℕ} (e : Ent p) (s : Option Mem) (a : Fin p) : Option Mem :=
  s.bind (fun m => (e.f m a).bind (chkS e.S))

noncomputable def run {p : ℕ} (L : List (Ent p)) (x : Fin p → Fin p) (s : Option Mem) : Option Mem :=
  L.foldl (fun s e => estep e s (x e.v)) s

theorem run_nil {p : ℕ} (x : Fin p → Fin p) (s : Option Mem) : run [] x s = s := rfl

theorem run_cons {p : ℕ} (e : Ent p) (L : List (Ent p)) (x : Fin p → Fin p) (s : Option Mem) :
    run (e :: L) x s = run L x (estep e s (x e.v)) := rfl

theorem run_append {p : ℕ} (L M : List (Ent p)) (x : Fin p → Fin p) (s : Option Mem) :
    run (L ++ M) x s = run M x (run L x s) := by
  unfold run; rw [List.foldl_append]

theorem run_none {p : ℕ} (L : List (Ent p)) (x : Fin p → Fin p) : run L x none = none := by
  induction L with
  | nil => rfl
  | cons e L ih => rw [run_cons]; exact ih

def supp (S : Finset ℕ) (s : Option Mem) : Prop :=
  ∀ m, s = some m → ∀ i ∉ S, m i = 0

theorem estep_supp {p : ℕ} (e : Ent p) (s : Option Mem) (a : Fin p) : supp e.S (estep e s a) := by
  intro m hm i hi
  unfold estep at hm
  cases s with
  | none => simp at hm
  | some m0 =>
    simp only [Option.bind_some] at hm
    cases hf : e.f m0 a with
    | none => rw [hf] at hm; simp at hm
    | some m1 =>
      rw [hf] at hm
      simp only [Option.bind_some, chkS] at hm
      by_cases hc : ∀ i ∉ e.S, m1 i = 0
      · rw [if_pos hc] at hm; cases hm; exact hc i hi
      · rw [if_neg hc] at hm; cases hm

noncomputable def idx (S : Finset ℕ) (m : Mem) : ℕ :=
  (S.powerset.equivFin ⟨S.filter (fun i => m i ≠ 0), Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩).val

theorem idx_lt (S : Finset ℕ) (m : Mem) : idx S m < 2 ^ S.card := by
  unfold idx
  have := (S.powerset.equivFin ⟨S.filter (fun i => m i ≠ 0),
    Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩).isLt
  exact lt_of_lt_of_le this (le_of_eq (Finset.card_powerset S))

theorem idx_inj (S : Finset ℕ) (m m' : Mem) (hm : ∀ i ∉ S, m i = 0)
    (hm' : ∀ i ∉ S, m' i = 0) (h : idx S m = idx S m') : m = m' := by
  unfold idx at h
  have h2 := (S.powerset.equivFin).injective (Fin.ext h)
  have h3 := congrArg Subtype.val h2
  simp only at h3
  funext i
  by_cases hi : i ∈ S
  · have e := congrArg (fun T : Finset ℕ => i ∈ T) h3
    simp only [Finset.mem_filter, hi, true_and, eq_iff_iff] at e
    have key : ∀ a c : ZMod 2, (a ≠ 0 ↔ c ≠ 0) → a = c := by decide
    exact key _ _ e
  · rw [hm i hi, hm' i hi]

noncomputable def enc (b : ℕ) (S : Finset ℕ) (s : Option Mem) : Fin (2^b+1) :=
  Fin.ofNat _ (match s with | none => 0 | some m => 1 + idx S m)

theorem enc_inj (b : ℕ) (S : Finset ℕ) (hS : S.card ≤ b) (s s' : Option Mem)
    (hs : supp S s) (hs' : supp S s') (h : enc b S s = enc b S s') : s = s' := by
  have hp : 2 ^ S.card ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hS
  unfold enc at h
  have h1 := congrArg Fin.val h
  simp only [Fin.val_ofNat] at h1
  cases s with
  | none =>
    cases s' with
    | none => rfl
    | some m' =>
      have := idx_lt S m'
      simp only at h1
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h1; omega
  | some m =>
    cases s' with
    | none =>
      have := idx_lt S m
      simp only at h1
      rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h1; omega
    | some m' =>
      have := idx_lt S m
      have := idx_lt S m'
      simp only at h1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      rw [idx_inj S m m' (hs m rfl) (hs' m' rfl) (by omega)]

noncomputable def Sp {p : ℕ} (L : List (Ent p)) : ℕ → Finset ℕ
  | 0 => ∅
  | t+1 => (L[t]?.map Ent.S).getD ∅

theorem run_take_succ {p : ℕ} (L : List (Ent p)) (t : ℕ) (ht : t < L.length)
    (x : Fin p → Fin p) (s : Option Mem) :
    run (L.take (t+1)) x s = estep L[t] (run (L.take t) x s) (x L[t].v) := by
  rw [List.take_succ, List.getElem?_eq_getElem ht, run_append]
  rfl

theorem run_take_supp {p : ℕ} (L : List (Ent p)) (t : ℕ) (ht : t ≤ L.length)
    (x : Fin p → Fin p) : supp (Sp L t) (run (L.take t) x (some (fun _ => 0))) := by
  cases t with
  | zero => intro m hm i _; simp only [List.take_zero, run_nil, Option.some.injEq] at hm; rw [← hm]
  | succ t =>
    rw [run_take_succ L t (by omega)]
    have : Sp L (t+1) = L[t].S := by
      simp only [Sp, List.getElem?_eq_getElem (show t < L.length by omega), Option.map_some,
        Option.getD_some]
    rw [this]; exact estep_supp _ _ _

theorem reads_run {p : ℕ} [NeZero p] (b : ℕ) (L : List (Ent p))
    (hL : ∀ e ∈ L, e.S.card ≤ b) (acc : Option Mem → Prop) :
    ∃ (start : Fin (2^b+1)) (stepAt : ℕ → Fin (2^b+1) → Fin p → Fin (2^b+1))
      (reject : Fin (2^b+1) → Prop),
      ∀ x, acc (run L x (some (fun _ => 0))) ↔ reject ((List.range (L.map Ent.v).length).foldl
        (fun a j => stepAt j a (x ((L.map Ent.v).getD j 0))) start) := by
  have hSp : ∀ t, (Sp L t).card ≤ b := by
    intro t
    cases t with
    | zero => simp [Sp]
    | succ t =>
      show ((L[t]?.map Ent.S).getD ∅).card ≤ b
      cases h : L[t]? with
      | none => simp
      | some e =>
        simp only [Option.map_some, Option.getD_some]
        exact hL e (List.mem_of_getElem? h)
  refine reads_of_sigma (L.map Ent.v) _
    (fun t x => enc b (Sp L t) (run (L.take t) x (some (fun _ => 0)))) ?_ ?_ ?_
  · intro x y; rfl
  · intro t ht x y hxy hv
    rw [List.length_map] at ht
    have e1 := enc_inj b _ (hSp t) _ _ (run_take_supp L t (by omega) x)
      (run_take_supp L t (by omega) y) hxy
    show enc b (Sp L (t+1)) _ = enc b (Sp L (t+1)) _
    rw [run_take_succ L t ht, run_take_succ L t ht, e1]
    have : (L.map Ent.v).getD t 0 = L[t].v := by
      rw [List.getD_eq_getElem _ _ (by simpa using ht)]; simp
    rw [this] at hv; rw [hv]
  · intro x y hxy
    rw [List.length_map] at hxy
    have e1 := enc_inj b _ (hSp _) _ _ (run_take_supp L _ le_rfl x)
      (run_take_supp L _ le_rfl y) hxy
    rw [List.take_length] at e1
    rw [e1]

end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

structure XEnt (p : ℕ) where
  v : Fin p
  c : Fin p → Option Mem
  S : Finset ℕ

def XEnt.toEnt {p : ℕ} (e : XEnt p) : Ent p := ⟨e.v, fun m a => (e.c a).map (fun d => m + d), e.S⟩

noncomputable def xsum {p : ℕ} (L : List (XEnt p)) (x : Fin p → Fin p) : Mem :=
  (L.map (fun e => (e.c (x e.v)).getD 0)).sum

theorem xsum_nil {p : ℕ} (x : Fin p → Fin p) : xsum ([] : List (XEnt p)) x = 0 := rfl

theorem xsum_cons {p : ℕ} (e : XEnt p) (L : List (XEnt p)) (x : Fin p → Fin p) :
    xsum (e :: L) x = (e.c (x e.v)).getD 0 + xsum L x := by
  simp [xsum]

theorem xsum_append {p : ℕ} (L M : List (XEnt p)) (x : Fin p → Fin p) :
    xsum (L ++ M) x = xsum L x + xsum M x := by
  simp [xsum]

theorem xrun_sound {p : ℕ} (L : List (XEnt p)) (x : Fin p → Fin p) (m m' : Mem)
    (h : run (L.map XEnt.toEnt) x (some m) = some m') :
    (∀ e ∈ L, (e.c (x e.v)).isSome) ∧ m' = m + xsum L x := by
  induction L generalizing m with
  | nil => simp only [List.map_nil, run_nil, Option.some.injEq] at h; subst h; simp [xsum]
  | cons e L ih =>
    rw [List.map_cons, run_cons] at h
    cases hc : e.c (x e.v) with
    | none =>
      have : estep e.toEnt (some m) (x e.toEnt.v) = none := by
        simp [estep, XEnt.toEnt, hc]
      rw [this, run_none] at h; cases h
    | some d =>
      by_cases hk : ∀ i ∉ e.S, (m + d) i = 0
      · have : estep e.toEnt (some m) (x e.toEnt.v) = some (m + d) := by
          simp only [estep, XEnt.toEnt, hc, Option.bind_some, Option.map_some, chkS]
          rw [if_pos hk]
        rw [this] at h
        obtain ⟨h1, h2⟩ := ih _ h
        refine ⟨?_, ?_⟩
        · intro e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · rw [hc]; rfl
          · exact h1 e' he'
        · rw [h2, xsum_cons, hc]; simp only [Option.getD_some]; abel
      · have : estep e.toEnt (some m) (x e.toEnt.v) = none := by
          simp only [estep, XEnt.toEnt, hc, Option.bind_some, Option.map_some, chkS]
          rw [if_neg hk]
        rw [this, run_none] at h; cases h

theorem xstep {p : ℕ} (e : XEnt p) (m d : Mem) (a : Fin p) (hc : e.c a = some d)
    (hk : ∀ i ∉ e.S, (m + d) i = 0) : estep e.toEnt (some m) a = some (m + d) := by
  simp only [estep, XEnt.toEnt, hc, Option.bind_some, Option.map_some, chkS]
  rw [if_pos hk]

theorem xrun_inv {p : ℕ} (T : Finset ℕ) (L : List (XEnt p)) (x : Fin p → Fin p)
    (hL : ∀ e ∈ L, T ⊆ e.S ∧ ∃ d, e.c (x e.v) = some d ∧ ∀ i ∉ T, d i = 0)
    (m : Mem) (hm : ∀ i ∉ T, m i = 0) :
    run (L.map XEnt.toEnt) x (some m) = some (m + xsum L x) := by
  induction L generalizing m with
  | nil => simp [xsum, run_nil]
  | cons e L ih =>
    obtain ⟨hT, d, hd, hdT⟩ := hL e (by simp)
    rw [List.map_cons, run_cons]
    have : estep e.toEnt (some m) (x e.toEnt.v) = some (m + d) := by
      apply xstep e m d _ hd
      intro i hi
      have : i ∉ T := fun h => hi (hT h)
      simp [hm i this, hdT i this]
    rw [this, ih (fun e' he' => hL e' (by simp [he'])) (m + d) (by
      intro i hi; simp [hm i hi, hdT i hi])]
    rw [xsum_cons, hd]; simp only [Option.getD_some]; rw [add_assoc]

section code
variable {p : ℕ} (leaves : Fin p → Finset (Fin p)) (w : Fin p → ℕ)

noncomputable def code (v y : Fin p) : ℕ :=
  if h : y ∈ leaves v then ((leaves v).equivFin ⟨y, h⟩).val + 1 else 0

theorem code_lt (v y : Fin p) (hw : (leaves v).card + 1 = 2 ^ (w v)) :
    code leaves v y < 2 ^ (w v) := by
  unfold code
  split_ifs with h
  · have := ((leaves v).equivFin ⟨y, h⟩).isLt; omega
  · exact Nat.two_pow_pos _

theorem code_self (v : Fin p) (hv : v ∉ leaves v) : code leaves v v = 0 := by
  unfold code; rw [dif_neg hv]

theorem code_inj (v y y' : Fin p) (hv : v ∉ leaves v) (hy : y = v ∨ y ∈ leaves v)
    (hy' : y' = v ∨ y' ∈ leaves v) (h : code leaves v y = code leaves v y') : y = y' := by
  unfold code at h
  rcases hy with rfl | hy <;> rcases hy' with rfl | hy'
  · rfl
  · rw [dif_neg hv, dif_pos hy'] at h; omega
  · rw [dif_neg hv, dif_pos hy] at h; omega
  · rw [dif_pos hy, dif_pos hy'] at h
    have e : (leaves v).equivFin ⟨y, hy⟩ = (leaves v).equivFin ⟨y', hy'⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val ((leaves v).equivFin.injective e)

def spr (o len d : ℕ) : Mem := fun s =>
  if o ≤ s ∧ s < o + len ∧ d.testBit (s - o) = true then 1 else 0

theorem spr_zero (o len : ℕ) : spr o len 0 = 0 := by
  funext s; simp [spr]

theorem spr_out (o len d s : ℕ) (h : ¬ (o ≤ s ∧ s < o + len)) : spr o len d s = 0 := by
  unfold spr; rw [if_neg]; tauto

def hiM (K : ℕ) (f : Mem) : Mem := fun s => if s < K then f s else 0
def loM (K : ℕ) (f : Mem) : Mem := fun s => if s < K then 0 else f s

noncomputable def sprAll (g : Fin p → Fin p) : ℕ → List (Fin p) → Mem
  | _, [] => 0
  | o, v :: r => spr o (w v) (code leaves v (g v)) + sprAll g (o + w v) r

theorem sprAll_out (g : Fin p → Fin p) (B : List (Fin p)) (o s : ℕ)
    (h : ¬ (o ≤ s ∧ s < o + (B.map w).sum)) : sprAll leaves w g o B s = 0 := by
  induction B generalizing o with
  | nil => rfl
  | cons v r ih =>
    simp only [sprAll, Pi.add_apply]
    simp only [List.map_cons, List.sum_cons] at h
    rw [spr_out _ _ _ _ (by omega), ih (o + w v) (by omega)]; simp

end code

end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

theorem z2a : ∀ a b c : ZMod 2, a + b + c + a = b + c := by decide
theorem z2b : ∀ a c : ZMod 2, 0 + c + a = 0 + (a + c) := by decide
theorem z2c : ∀ a : ZMod 2, a + a = 0 := by decide
theorem z2d : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

section blk
variable {p : ℕ} (leaves : Fin p → Finset (Fin p)) (w : Fin p → ℕ)

noncomputable def preE (R K o : ℕ) (v l : Fin p) : XEnt p :=
  ⟨l, fun a => some (if a = v then hiM K (spr o (w v) (code leaves v l)) else 0), Finset.Ico R K⟩

noncomputable def preB (R K : ℕ) : ℕ → List (Fin p) → List (XEnt p)
  | _, [] => []
  | o, v :: r => (leaves v).toList.map (preE leaves w R K o v) ++ preB R K (o + w v) r

noncomputable def scanE (K o : ℕ) (v : Fin p) : XEnt p :=
  ⟨v, fun a => if a = v ∨ a ∈ leaves v then some (spr o (w v) (code leaves v a)) else none,
    Finset.Ico (min (o + w v) K) (max (o + w v) K)⟩

noncomputable def scanB (K : ℕ) : ℕ → List (Fin p) → List (XEnt p)
  | _, [] => []
  | o, v :: r => scanE leaves w K o v :: scanB K (o + w v) r

noncomputable def postE (K Wt o : ℕ) (v l : Fin p) : XEnt p :=
  ⟨l, fun a => some (if a = v then loM K (spr o (w v) (code leaves v l)) else 0), Finset.Ico K Wt⟩

noncomputable def postB (K Wt : ℕ) : ℕ → List (Fin p) → List (XEnt p)
  | _, [] => []
  | o, v :: r => (leaves v).toList.map (postE leaves w K Wt o v) ++ postB K Wt (o + w v) r

noncomputable def claimSum (x : Fin p → Fin p) (o : ℕ) (v : Fin p) : Mem :=
  ∑ l ∈ leaves v, (if x l = v then spr o (w v) (code leaves v l) else 0)

noncomputable def claimAll (x : Fin p → Fin p) : ℕ → List (Fin p) → Mem
  | _, [] => 0
  | o, v :: r => claimSum leaves w x o v + claimAll x (o + w v) r

noncomputable def ex (x : Fin p → Fin p) (v : Fin p) : Fin p :=
  if h : ∃ l ∈ leaves v, x l = v then h.choose else v

theorem ex_mem (x : Fin p → Fin p) (v : Fin p) : ex leaves x v = v ∨ ex leaves x v ∈ leaves v := by
  unfold ex
  split_ifs with h
  · exact Or.inr h.choose_spec.1
  · exact Or.inl rfl

def Scr (x : Fin p → Fin p) (v : Fin p) : Prop :=
  (∀ l ∈ leaves v, x l = l ∨ x l = v) ∧ (∀ l ∈ leaves v, ∀ l' ∈ leaves v, x l = v → x l' = v → l = l')

theorem claimSum_eq (x : Fin p → Fin p) (o : ℕ) (v : Fin p) (hv : v ∉ leaves v)
    (hs : Scr leaves x v) : claimSum leaves w x o v = spr o (w v) (code leaves v (ex leaves x v)) := by
  unfold claimSum ex
  split_ifs with h
  · rw [Finset.sum_eq_single h.choose]
    · rw [if_pos h.choose_spec.2]
    · intro l hl hne
      rw [if_neg]
      intro hlv
      exact hne (hs.2 l hl _ h.choose_spec.1 hlv h.choose_spec.2)
    · intro hn; exact absurd h.choose_spec.1 hn
  · rw [code_self leaves v hv, spr_zero]
    apply Finset.sum_eq_zero
    intro l hl
    rw [if_neg]
    intro hlv; exact h ⟨l, hl, hlv⟩

theorem claimAll_eq (x : Fin p → Fin p) (B : List (Fin p)) (o : ℕ)
    (hv : ∀ v ∈ B, v ∉ leaves v) (hs : ∀ v ∈ B, Scr leaves x v) :
    claimAll leaves w x o B = sprAll leaves w (ex leaves x) o B := by
  induction B generalizing o with
  | nil => rfl
  | cons v r ih =>
    simp only [claimAll, sprAll]
    rw [claimSum_eq leaves w x o v (hv v (by simp)) (hs v (by simp)),
      ih _ (fun u hu => hv u (by simp [hu])) (fun u hu => hs u (by simp [hu]))]

theorem sprAll_congr (g g' : Fin p → Fin p) (B : List (Fin p)) (o : ℕ)
    (h : ∀ v ∈ B, g v = g' v) : sprAll leaves w g o B = sprAll leaves w g' o B := by
  induction B generalizing o with
  | nil => rfl
  | cons v r ih =>
    simp only [sprAll]
    rw [h v (by simp), ih _ (fun u hu => h u (by simp [hu]))]

theorem xsum_map_leaves (x : Fin p → Fin p) (v : Fin p) (f : Fin p → XEnt p)
    (hf : ∀ l, (f l).v = l) :
    xsum ((leaves v).toList.map f) x = ∑ l ∈ leaves v, ((f l).c (x l)).getD 0 := by
  unfold xsum
  rw [List.map_map, show ((fun e : XEnt p => (e.c (x e.v)).getD 0) ∘ f) =
    (fun l => ((f l).c (x l)).getD 0) from funext (fun l => by simp [hf l]), Finset.sum_map_toList]

theorem hiM_sum (K : ℕ) (x : Fin p → Fin p) (v : Fin p) (S : Finset (Fin p)) (f : Fin p → Mem) :
    ∑ l ∈ S, (if x l = v then hiM K (f l) else 0) = hiM K (∑ l ∈ S, if x l = v then f l else 0) := by
  funext s
  rw [Finset.sum_apply]
  show _ = (if s < K then (∑ l ∈ S, if x l = v then f l else 0) s else 0)
  rw [Finset.sum_apply]
  by_cases hs : s < K
  · rw [if_pos hs]; apply Finset.sum_congr rfl; intro l _; split_ifs <;> simp [hiM, hs]
  · rw [if_neg hs]; apply Finset.sum_eq_zero; intro l _; split_ifs <;> simp [hiM, hs]

theorem loM_sum (K : ℕ) (x : Fin p → Fin p) (v : Fin p) (S : Finset (Fin p)) (f : Fin p → Mem) :
    ∑ l ∈ S, (if x l = v then loM K (f l) else 0) = loM K (∑ l ∈ S, if x l = v then f l else 0) := by
  funext s
  rw [Finset.sum_apply]
  show _ = (if s < K then 0 else (∑ l ∈ S, if x l = v then f l else 0) s)
  rw [Finset.sum_apply]
  by_cases hs : s < K
  · rw [if_pos hs]; apply Finset.sum_eq_zero; intro l _; split_ifs <;> simp [loM, hs]
  · rw [if_neg hs]; apply Finset.sum_congr rfl; intro l _; split_ifs <;> simp [loM, hs]

theorem hiM_add (K : ℕ) (f g : Mem) : hiM K (f + g) = hiM K f + hiM K g := by
  funext s; simp only [hiM, Pi.add_apply]; split_ifs <;> simp
theorem loM_add (K : ℕ) (f g : Mem) : loM K (f + g) = loM K f + loM K g := by
  funext s; simp only [loM, Pi.add_apply]; split_ifs <;> simp

theorem xsum_preB (x : Fin p → Fin p) (R K : ℕ) (B : List (Fin p)) (o : ℕ) :
    xsum (preB leaves w R K o B) x = hiM K (claimAll leaves w x o B) := by
  induction B generalizing o with
  | nil => funext s; simp [preB, claimAll, xsum, hiM]
  | cons v r ih =>
    simp only [preB, claimAll]
    rw [xsum_append, ih, xsum_map_leaves leaves x v _ (fun l => rfl), hiM_add]
    congr 1
    simp only [preE, Option.getD_some]
    rw [hiM_sum]; rfl

theorem xsum_postB (x : Fin p → Fin p) (K Wt : ℕ) (B : List (Fin p)) (o : ℕ) :
    xsum (postB leaves w K Wt o B) x = loM K (claimAll leaves w x o B) := by
  induction B generalizing o with
  | nil => funext s; simp [postB, claimAll, xsum, loM]
  | cons v r ih =>
    simp only [postB, claimAll]
    rw [xsum_append, ih, xsum_map_leaves leaves x v _ (fun l => rfl), loM_add]
    congr 1
    simp only [postE, Option.getD_some]
    rw [loM_sum]; rfl

theorem xsum_scanB (x : Fin p → Fin p) (K : ℕ) (B : List (Fin p)) (o : ℕ)
    (hB : ∀ v ∈ B, x v = v ∨ x v ∈ leaves v) :
    xsum (scanB leaves w K o B) x = sprAll leaves w x o B := by
  induction B generalizing o with
  | nil => rfl
  | cons v r ih =>
    simp only [scanB, sprAll]
    rw [xsum_cons, ih _ (fun u hu => hB u (by simp [hu]))]
    simp only [scanE]
    rw [if_pos (hB v (by simp))]; rfl

theorem mem_preB (R K : ℕ) (B : List (Fin p)) (o : ℕ) (e : XEnt p) (he : e ∈ preB leaves w R K o B) :
    ∃ o' v l, o ≤ o' ∧ e = preE leaves w R K o' v l := by
  induction B generalizing o with
  | nil => simp [preB] at he
  | cons v r ih =>
    simp only [preB, List.mem_append, List.mem_map] at he
    rcases he with ⟨l, _, rfl⟩ | he
    · exact ⟨o, v, l, le_rfl, rfl⟩
    · obtain ⟨o', v', l, h1, h2⟩ := ih _ he
      exact ⟨o', v', l, by omega, h2⟩

theorem mem_postB (K Wt : ℕ) (B : List (Fin p)) (o : ℕ) (e : XEnt p) (he : e ∈ postB leaves w K Wt o B) :
    ∃ o' v l, o' + w v ≤ o + (B.map w).sum ∧ e = postE leaves w K Wt o' v l := by
  induction B generalizing o with
  | nil => simp [postB] at he
  | cons v r ih =>
    simp only [postB, List.mem_append, List.mem_map] at he
    simp only [List.map_cons, List.sum_cons]
    rcases he with ⟨l, _, rfl⟩ | he
    · exact ⟨o, v, l, by omega, rfl⟩
    · obtain ⟨o', v', l, h1, h2⟩ := ih _ he
      exact ⟨o', v', l, by omega, h2⟩

theorem pre_run (x : Fin p → Fin p) (R K : ℕ) (B : List (Fin p)) (o : ℕ) (ho : R ≤ o) :
    run ((preB leaves w R K o B).map XEnt.toEnt) x (some 0) =
      some (hiM K (claimAll leaves w x o B)) := by
  rw [xrun_inv (Finset.Ico R K), xsum_preB, zero_add]
  · intro e he
    obtain ⟨o', v, l, ho', rfl⟩ := mem_preB leaves w R K B o e he
    refine ⟨subset_rfl, _, rfl, ?_⟩
    intro i hi
    rw [Finset.mem_Ico] at hi
    split_ifs
    · simp only [hiM]
      split_ifs with h2
      · exact spr_out _ _ _ _ (by omega)
      · rfl
    · rfl
  · intro i _; rfl

theorem post_run (x : Fin p → Fin p) (K Wt : ℕ) (B : List (Fin p)) (o : ℕ)
    (ho : o + (B.map w).sum ≤ Wt) (m : Mem) (hm : ∀ i ∉ Finset.Ico K Wt, m i = 0) :
    run ((postB leaves w K Wt o B).map XEnt.toEnt) x (some m) =
      some (m + loM K (claimAll leaves w x o B)) := by
  rw [xrun_inv (Finset.Ico K Wt) _ _ _ m hm, xsum_postB]
  intro e he
  obtain ⟨o', v, l, ho', rfl⟩ := mem_postB leaves w K Wt B o e he
  refine ⟨subset_rfl, _, rfl, ?_⟩
  intro i hi
  rw [Finset.mem_Ico] at hi
  split_ifs
  · simp only [loM]
    split_ifs with h2
    · rfl
    · exact spr_out _ _ _ _ (by omega)
  · rfl

theorem scan_run (x : Fin p → Fin p) (K : ℕ) (B : List (Fin p)) (o : ℕ) (Lp : Mem)
    (hB : ∀ v ∈ B, x v = v ∨ x v ∈ leaves v) (hL : ∀ i, ¬ (K ≤ i ∧ i < o) → Lp i = 0) :
    run ((scanB leaves w K o B).map XEnt.toEnt) x (some (hiM K (sprAll leaves w x o B) + Lp)) =
      some (loM K (sprAll leaves w x o B) + Lp) := by
  induction B generalizing o Lp with
  | nil =>
    have hz : hiM K (0:Mem) = loM K 0 := by funext s; simp [hiM, loM]
    simp only [scanB, sprAll, List.map_nil, run_nil, hz]
  | cons v r ih =>
    simp only [scanB, List.map_cons, run_cons]
    set sv := spr o (w v) (code leaves v (x v)) with hsv
    set rest := sprAll leaves w x (o + w v) r with hrest
    have hs : sprAll leaves w x o (v :: r) = sv + rest := rfl
    rw [hs]
    have hc : (scanE leaves w K o v).c (x v) = some sv := by
      simp only [scanE]; rw [if_pos (hB v (by simp))]
    have heq : hiM K (sv + rest) + Lp + sv = hiM K rest + (loM K sv + Lp) := by
      funext s; simp only [hiM, loM, Pi.add_apply]
      split_ifs
      · exact (by decide : ∀ a b c : ZMod 2, a + b + c + a = b + (0 + c)) _ _ _
      · exact (by decide : ∀ a c : ZMod 2, 0 + c + a = 0 + (a + c)) _ _
    have hrest0 : ∀ i, i < o + w v → rest i = 0 := fun i hi =>
      sprAll_out leaves w x r (o + w v) i (by omega)
    have hsv0 : ∀ i, ¬ (o ≤ i ∧ i < o + w v) → sv i = 0 := fun i hi => spr_out _ _ _ _ hi
    rw [show (scanE leaves w K o v).toEnt.v = v from rfl, xstep _ _ _ _ hc, heq]
    · rw [ih (o + w v) (loM K sv + Lp) (fun u hu => hB u (by simp [hu]))]
      · congr 1
        funext s; simp only [loM, Pi.add_apply]
        split_ifs <;> abel
      · intro i hi
        simp only [Pi.add_apply, loM]
        split_ifs with h1
        · rw [hL i (by omega)]; simp
        · rw [hsv0 i (by omega), hL i (by omega)]; simp
    · intro i hi
      rw [heq]
      simp only [scanE, Finset.mem_Ico] at hi
      simp only [Pi.add_apply, hiM, loM]
      split_ifs with h1
      · rw [hrest0 i (by omega), hL i (by omega)]; simp
      · rw [hsv0 i (by omega), hL i (by omega)]; simp

end blk

end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

section blk2
variable {p : ℕ} (leaves : Fin p → Finset (Fin p)) (w : Fin p → ℕ) (b : ℕ)

noncomputable def seg (R : ℕ) (B : List (Fin p)) : List (XEnt p) :=
  preB leaves w R (R + min (B.map w).sum b) R B ++ scanB leaves w (R + min (B.map w).sum b) R B ++
    postB leaves w (R + min (B.map w).sum b) (R + (B.map w).sum) R B

theorem block_ok (x : Fin p → Fin p) (R : ℕ) (B : List (Fin p))
    (hv : ∀ v ∈ B, v ∉ leaves v) (hs : ∀ v ∈ B, Scr leaves x v) (he : ∀ v ∈ B, x v = ex leaves x v) :
    run ((seg leaves w b R B).map XEnt.toEnt) x (some 0) = some 0 := by
  unfold seg
  set K := R + min (B.map w).sum b
  rw [List.map_append, List.map_append, run_append, run_append, pre_run leaves w x R K B R le_rfl,
    claimAll_eq leaves w x B R hv hs,
    sprAll_congr leaves w _ x B R (fun v hv => (he v hv).symm), ← add_zero (hiM K _),
    scan_run leaves w x K B R 0 (fun v hv' => by rw [he v hv']; exact ex_mem leaves x v)
      (fun _ _ => rfl)]
  have hcl : claimAll leaves w x R B = sprAll leaves w x R B :=
    (claimAll_eq leaves w x B R hv hs).trans (sprAll_congr leaves w _ x B R (fun v hv => (he v hv).symm))
  rw [post_run leaves w x K _ B R le_rfl, hcl]
  · congr 1
    funext s
    simp only [Pi.add_apply, loM, Pi.zero_apply]
    split_ifs
    · simp
    · exact (by decide : ∀ a : ZMod 2, a + 0 + a = 0) _
  · intro i hi
    rw [Finset.mem_Ico] at hi
    simp only [Pi.add_apply, loM, Pi.zero_apply]
    split_ifs with h1
    · simp
    · rw [sprAll_out leaves w x B R i (by omega)]; simp

theorem seg_xsum (x : Fin p → Fin p) (R : ℕ) (B : List (Fin p))
    (hB : ∀ v ∈ B, x v = v ∨ x v ∈ leaves v) :
    xsum (seg leaves w b R B) x = claimAll leaves w x R B + sprAll leaves w x R B := by
  unfold seg
  rw [xsum_append, xsum_append, xsum_preB, xsum_scanB leaves w x _ B R hB, xsum_postB]
  funext s
  simp only [Pi.add_apply, hiM, loM]
  split_ifs
  · simp
  · simp only [zero_add]; abel

theorem mem_scanB (K : ℕ) (B : List (Fin p)) (o : ℕ) (v : Fin p) (hv : v ∈ B) :
    ∃ o', scanE leaves w K o' v ∈ scanB leaves w K o B := by
  induction B generalizing o with
  | nil => simp at hv
  | cons u r ih =>
    simp only [scanB, List.mem_cons]
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨o, Or.inl rfl⟩
    · obtain ⟨o', h⟩ := ih (o + w u) hv
      exact ⟨o', Or.inr h⟩

theorem seg_valid (x : Fin p → Fin p) (R : ℕ) (B : List (Fin p))
    (h : ∀ e ∈ seg leaves w b R B, (e.c (x e.v)).isSome) : ∀ v ∈ B, x v = v ∨ x v ∈ leaves v := by
  intro v hv
  obtain ⟨o', ho⟩ := mem_scanB leaves w _ B R v hv
  have := h _ (by unfold seg; exact List.mem_append_left _ (List.mem_append_right _ ho))
  simp only [scanE] at this
  by_contra hn
  rw [if_neg hn] at this
  simp at this

theorem sprAll_inj (g g' : Fin p → Fin p) (B : List (Fin p)) (o : ℕ)
    (hc : ∀ v ∈ B, code leaves v (g v) < 2 ^ (w v) ∧ code leaves v (g' v) < 2 ^ (w v))
    (h : sprAll leaves w g o B = sprAll leaves w g' o B) :
    ∀ v ∈ B, code leaves v (g v) = code leaves v (g' v) := by
  induction B generalizing o with
  | nil => simp
  | cons v r ih =>
    simp only [sprAll] at h
    have hr : ∀ s, s < o + w v → sprAll leaves w g (o + w v) r s = 0 ∧
        sprAll leaves w g' (o + w v) r s = 0 := fun s hs =>
      ⟨sprAll_out leaves w g r _ s (by omega), sprAll_out leaves w g' r _ s (by omega)⟩
    have hbits : ∀ k, (code leaves v (g v)).testBit k = (code leaves v (g' v)).testBit k := by
      intro k
      by_cases hk : k < w v
      · have e := congrFun h (o + k)
        simp only [Pi.add_apply, (hr (o + k) (by omega)).1, (hr (o + k) (by omega)).2, add_zero,
          spr] at e
        simp only [show o ≤ o + k from by omega, show o + k < o + w v from by omega, true_and,
          show o + k - o = k from by omega] at e
        cases h1 : (code leaves v (g v)).testBit k <;> cases h2 : (code leaves v (g' v)).testBit k <;>
          simp_all
      · have h1 := (hc v (by simp)).1
        have h2 := (hc v (by simp)).2
        rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    have hv' := Nat.eq_of_testBit_eq hbits
    rw [hv'] at h
    have h3 := add_left_cancel h
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hv'
    · exact ih (o + w v) (fun u hu => hc u (by simp [hu])) h3 u hu

end blk2

section scr
variable {p : ℕ} (leaves : Fin p → Finset (Fin p))

def d0 : Mem := fun s => if s = 0 then 1 else 0

noncomputable def scrMid (v l : Fin p) : Ent p :=
  ⟨l, fun m a => if a = l then some m else if a = v ∧ m 0 = 0 then some d0 else none, {0}⟩

noncomputable def scrLast (v l : Fin p) : Ent p :=
  ⟨l, fun m a => if a = l ∨ (a = v ∧ m 0 = 0) then some 0 else none, ∅⟩

noncomputable def scrL (v : Fin p) : List (Fin p) → List (Ent p)
  | [] => []
  | [l] => [scrLast v l]
  | l :: l' :: r => scrMid v l :: scrL v (l' :: r)

def mf (f : Bool) : Mem := if f then d0 else 0

def Good (x : Fin p → Fin p) (v : Fin p) (f : Bool) (L : List (Fin p)) : Prop :=
  (∀ l ∈ L, x l = l ∨ x l = v) ∧ (f = true → ∀ l ∈ L, x l ≠ v) ∧
    (∀ l ∈ L, ∀ l' ∈ L, x l = v → x l' = v → l = l')

theorem mf0 (f : Bool) : (mf f 0 = 0) ↔ f = false := by
  cases f <;> simp [mf, d0]

theorem mf_supp (f : Bool) : ∀ i ∉ ({0} : Finset ℕ), mf f i = 0 := by
  intro i hi
  have : i ≠ 0 := by simpa using hi
  cases f <;> simp [mf, d0, this]

theorem good_cons (x : Fin p → Fin p) (v l : Fin p) (r : List (Fin p)) (f : Bool) (hl : l ≠ v)
    (hr : l ∉ r) :
    Good x v f (l :: r) ↔ (x l = l ∧ Good x v f r) ∨ (x l ≠ l ∧ x l = v ∧ f = false ∧ Good x v true r) := by
  unfold Good
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hx : x l = l
    · left
      exact ⟨hx, fun l' hl' => h1 l' (by simp [hl']), fun hf l' hl' => h2 hf l' (by simp [hl']),
        fun a ha c hc => h3 a (by simp [ha]) c (by simp [hc])⟩
    · right
      have hxv : x l = v := by rcases h1 l (by simp) with h | h; exact absurd h hx; exact h
      refine ⟨hx, hxv, ?_, fun l' hl' => h1 l' (by simp [hl']), ?_,
        fun a ha c hc => h3 a (by simp [ha]) c (by simp [hc])⟩
      · cases f
        · rfl
        · exact absurd hxv (h2 rfl l (by simp))
      · intro _ l' hl' hl'v
        have := h3 l (by simp) l' (by simp [hl']) hxv hl'v
        exact hr (this ▸ hl')
  · rintro (⟨hx, h1, h2, h3⟩ | ⟨hx, hxv, hf, h1, h2, h3⟩)
    · refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact Or.inl hx
        · exact h1 a ha
      · intro hf a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · rw [hx]; exact hl
        · exact h2 hf a ha
      · intro a ha c hc hav hcv
        rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hc with hc | hc
        · exact ha.trans hc.symm
        · rw [ha, hx] at hav; exact absurd hav hl
        · rw [hc, hx] at hcv; exact absurd hcv hl
        · exact h3 a ha c hc hav hcv
    · refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact Or.inr hxv
        · exact h1 a ha
      · intro hf'; rw [hf] at hf'; cases hf'
      · intro a ha c hc hav hcv
        rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hc with hc | hc
        · exact ha.trans hc.symm
        · exact absurd hcv (h2 rfl c hc)
        · exact absurd hav (h2 rfl a ha)
        · exact h3 a ha c hc hav hcv

theorem scr_run (x : Fin p → Fin p) (v : Fin p) (L : List (Fin p)) (hL : L ≠ [])
    (hv : ∀ l ∈ L, l ≠ v) (hn : L.Nodup) (f : Bool) :
    (Good x v f L → run (scrL v L) x (some (mf f)) = some 0) ∧
    (¬ Good x v f L → run (scrL v L) x (some (mf f)) = none) := by
  induction L generalizing f with
  | nil => exact absurd rfl hL
  | cons l r ih =>
    have hlv : l ≠ v := hv l (by simp)
    cases r with
    | nil =>
      have hg : Good x v f [l] ↔ x l = l ∨ (x l = v ∧ mf f 0 = 0) := by
        rw [mf0]
        unfold Good
        constructor
        · rintro ⟨h1, h2, _⟩
          rcases h1 l (by simp) with h | h
          · exact Or.inl h
          · right; refine ⟨h, ?_⟩
            cases f
            · rfl
            · exact absurd h (h2 rfl l (by simp))
        · rintro (h | ⟨h, hf⟩)
          · refine ⟨by simp [h], fun _ a ha => ?_, by simp⟩
            simp at ha; rw [ha, h]; exact hlv
          · refine ⟨by simp [h], (fun hf' => by rw [hf] at hf'; cases hf'), by simp⟩
      simp only [scrL, run_cons, run_nil, estep, scrLast, Option.bind_some]
      constructor
      · intro hgood
        rw [if_pos (hg.1 hgood)]
        simp only [Option.bind_some, chkS]
        rw [if_pos (show ∀ i ∉ (∅ : Finset ℕ), (0 : Mem) i = 0 from fun i _ => rfl)]
      · intro hgood
        rw [if_neg (fun h => hgood (hg.2 h))]
        rfl
    | cons l' r' =>
      have hl : l ∉ l' :: r' := (List.nodup_cons.1 hn).1
      have hn' := (List.nodup_cons.1 hn).2
      have ih' := fun f => ih (by simp) (fun a ha => hv a (by simp [ha])) hn' f
      rw [good_cons x v l (l' :: r') f hlv hl]
      simp only [scrL, run_cons]
      by_cases hx : x l = l
      · have : estep (scrMid v l) (some (mf f)) (x (scrMid v l).v) = some (mf f) := by
          simp only [estep, scrMid, Option.bind_some]
          rw [if_pos hx]
          simp only [Option.bind_some, chkS]
          rw [if_pos (mf_supp f)]
        rw [this]
        constructor
        · rintro (⟨_, hg⟩ | ⟨hn2, _⟩)
          · exact (ih' f).1 hg
          · exact absurd hx hn2
        · intro hng
          exact (ih' f).2 (fun hg => hng (Or.inl ⟨hx, hg⟩))
      · by_cases hc : x l = v ∧ f = false
        · have : estep (scrMid v l) (some (mf f)) (x (scrMid v l).v) = some (mf true) := by
            simp only [estep, scrMid, Option.bind_some]
            rw [if_neg hx, if_pos ⟨hc.1, (mf0 f).2 hc.2⟩]
            simp only [Option.bind_some, chkS]
            rw [if_pos (show ∀ i ∉ ({0} : Finset ℕ), d0 i = 0 from mf_supp true)]; rfl
          rw [this]
          constructor
          · rintro (⟨hx2, _⟩ | ⟨_, _, _, hg⟩)
            · exact absurd hx2 hx
            · exact (ih' true).1 hg
          · intro hng
            exact (ih' true).2 (fun hg => hng (Or.inr ⟨hx, hc.1, hc.2, hg⟩))
        · have : estep (scrMid v l) (some (mf f)) (x (scrMid v l).v) = none := by
            simp only [estep, scrMid, Option.bind_some]
            rw [if_neg hx, if_neg (fun h => hc ⟨h.1, (mf0 f).1 h.2⟩)]
            rfl
          rw [this, run_none]
          constructor
          · rintro (⟨hx2, _⟩ | ⟨_, h1, h2, _⟩)
            · exact absurd hx2 hx
            · exact absurd ⟨h1, h2⟩ hc
          · intro _; rfl

end scr

end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

section asm
variable {p : ℕ} (leaves : Fin p → Finset (Fin p)) (w : Fin p → ℕ) (b : ℕ)

def isoE (i : Fin p) : XEnt p := ⟨i, fun a => if a = i then some 0 else none, ∅⟩

noncomputable def scrAll (Cs : List (Fin p)) : List (Ent p) := Cs.flatMap (fun v => scrL v (leaves v).toList)

def Rg (j : ℕ) : ℕ := 1 + j * (2 * b)

noncomputable def XB (blocks : List (List (Fin p))) : List (XEnt p) :=
  (List.range blocks.length).flatMap (fun j => seg leaves w b (Rg b j) (blocks.getD j []))

theorem iso_run (x : Fin p → Fin p) (iso : List (Fin p)) :
    ((∀ i ∈ iso, x i = i) → run ((iso.map isoE).map XEnt.toEnt) x (some 0) = some 0) ∧
    (¬ (∀ i ∈ iso, x i = i) → run ((iso.map isoE).map XEnt.toEnt) x (some 0) = none) := by
  induction iso with
  | nil => exact ⟨fun _ => rfl, fun h => absurd (fun i hi => by simp at hi) h⟩
  | cons i r ih =>
    simp only [List.map_cons, run_cons]
    by_cases hx : x i = i
    · have : estep (isoE i).toEnt (some 0) (x (isoE i).toEnt.v) = some 0 := by
        rw [show (isoE i).toEnt.v = i from rfl, xstep (isoE i) 0 0 (x i) (by simp [isoE, hx])
          (fun _ _ => by simp)]
        simp
      rw [this]
      exact ⟨fun h => ih.1 (fun j hj => h j (by simp [hj])),
        fun h => ih.2 (fun h' => h (fun j hj => by
          rcases List.mem_cons.1 hj with rfl | hj
          · exact hx
          · exact h' j hj))⟩
    · have : estep (isoE i).toEnt (some 0) (x (isoE i).toEnt.v) = none := by
        simp [estep, XEnt.toEnt, isoE, hx]
      rw [this, run_none]
      exact ⟨fun h => absurd (h i (by simp)) hx, fun _ => rfl⟩

theorem good_iff (x : Fin p → Fin p) (v : Fin p) :
    Good x v false (leaves v).toList ↔ Scr leaves x v := by
  unfold Good Scr
  simp only [Finset.mem_toList]
  constructor
  · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, (fun h => by cases h), h3⟩

theorem scrAll_run (x : Fin p → Fin p) (Cs : List (Fin p)) (hv : ∀ v ∈ Cs, v ∉ leaves v) :
    ((∀ v ∈ Cs, Scr leaves x v) → run (scrAll leaves Cs) x (some 0) = some 0) ∧
    (¬ (∀ v ∈ Cs, Scr leaves x v) → run (scrAll leaves Cs) x (some 0) = none) := by
  induction Cs with
  | nil => exact ⟨fun _ => rfl, fun h => absurd (fun i hi => by simp at hi) h⟩
  | cons v r ih =>
    have ih' := ih (fun u hu => hv u (by simp [hu]))
    simp only [scrAll, List.flatMap_cons, run_append]
    have key : (Scr leaves x v → run (scrL v (leaves v).toList) x (some 0) = some 0) ∧
        (¬ Scr leaves x v → run (scrL v (leaves v).toList) x (some 0) = none) := by
      by_cases hL : (leaves v).toList = []
      · have hS : Scr leaves x v := by
          have : leaves v = ∅ := by simpa using hL
          unfold Scr; rw [this]; simp
        rw [hL]; exact ⟨fun _ => rfl, fun h => absurd hS h⟩
      · have := scr_run x v (leaves v).toList hL
          (fun l hl h => hv v (by simp) (by rw [← h]; exact Finset.mem_toList.1 (h ▸ hl))) (Finset.nodup_toList _) false
        rw [good_iff] at this
        exact this
    by_cases hs : Scr leaves x v
    · rw [key.1 hs]
      refine ⟨fun h => ih'.1 (fun u hu => h u (by simp [hu])), fun h => ih'.2 (fun h' => h ?_)⟩
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hs
      · exact h' u hu
    · rw [key.2 hs, run_none]
      exact ⟨fun h => absurd (h v (by simp)) hs, fun _ => rfl⟩

theorem run_flatMap_ok (x : Fin p → Fin p) (F : ℕ → List (XEnt p)) (J : List ℕ)
    (h : ∀ j ∈ J, run ((F j).map XEnt.toEnt) x (some 0) = some 0) :
    run ((J.flatMap F).map XEnt.toEnt) x (some 0) = some 0 := by
  induction J with
  | nil => rfl
  | cons j r ih =>
    simp only [List.flatMap_cons, List.map_append, run_append]
    rw [h j (by simp), ih (fun i hi => h i (by simp [hi]))]

theorem xsum_flatMap (x : Fin p → Fin p) (F : ℕ → List (XEnt p)) (J : List ℕ) :
    xsum (J.flatMap F) x = (J.map (fun j => xsum (F j) x)).sum := by
  induction J with
  | nil => rfl
  | cons j r ih => simp only [List.flatMap_cons, xsum_append, ih, List.map_cons, List.sum_cons]

theorem list_range_sum (g : ℕ → Mem) (L : ℕ) :
    ((List.range L).map g).sum = ∑ j ∈ Finset.range L, g j := by
  induction L with
  | zero => rfl
  | succ L ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem blk_ok (x : Fin p → Fin p) (blocks : List (List (Fin p)))
    (h : ∀ j < blocks.length, ∀ v ∈ blocks.getD j [], v ∉ leaves v ∧ Scr leaves x v ∧ x v = ex leaves x v) :
    run ((XB leaves w b blocks).map XEnt.toEnt) x (some 0) = some 0 := by
  unfold XB
  apply run_flatMap_ok
  intro j hj
  rw [List.mem_range] at hj
  exact block_ok leaves w b x _ _ (fun v hv => (h j hj v hv).1) (fun v hv => (h j hj v hv).2.1)
    (fun v hv => (h j hj v hv).2.2)

theorem blk_sound (x : Fin p → Fin p) (blocks : List (List (Fin p)))
    (hbud : ∀ B ∈ blocks, (B.map w).sum ≤ 2 * b)
    (hw : ∀ j < blocks.length, ∀ v ∈ blocks.getD j [], v ∉ leaves v ∧ (leaves v).card + 1 = 2 ^ (w v))
    (hs : ∀ j < blocks.length, ∀ v ∈ blocks.getD j [], Scr leaves x v)
    (hrun : run ((XB leaves w b blocks).map XEnt.toEnt) x (some 0) = some 0) :
    ∀ j < blocks.length, ∀ v ∈ blocks.getD j [], x v = ex leaves x v := by
  obtain ⟨hval, hsum⟩ := xrun_sound _ x 0 0 hrun
  rw [zero_add] at hsum
  unfold XB at hsum hval
  rw [xsum_flatMap, list_range_sum] at hsum
  have hvalid : ∀ j < blocks.length, ∀ v ∈ blocks.getD j [], x v = v ∨ x v ∈ leaves v := by
    intro j hj
    apply seg_valid leaves w b x
    intro e he
    exact hval e (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, he⟩)
  let F : ℕ → Mem := fun j => sprAll leaves w (ex leaves x) (Rg b j) (blocks.getD j []) +
    sprAll leaves w x (Rg b j) (blocks.getD j [])
  have hF : ∀ j ∈ Finset.range blocks.length, xsum (seg leaves w b (Rg b j) (blocks.getD j [])) x = F j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [seg_xsum leaves w b x _ _ (hvalid j hj),
      claimAll_eq leaves w x _ _ (fun v hv => (hw j hj v hv).1) (hs j hj)]
  rw [Finset.sum_congr rfl hF] at hsum
  have hbl : ∀ j < blocks.length, ((blocks.getD j []).map w).sum ≤ 2 * b := by
    intro j hj
    apply hbud
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hsupp : ∀ j < blocks.length, ∀ s, ¬ (Rg b j ≤ s ∧ s < Rg b j + 2 * b) → F j s = 0 := by
    intro j hj s hs'
    simp only [F, Pi.add_apply]
    have := hbl j hj
    rw [sprAll_out leaves w _ _ _ _ (by omega), sprAll_out leaves w _ _ _ _ (by omega)]; simp
  have hF0 : ∀ j < blocks.length, F j = 0 := by
    intro j hj
    funext s
    by_cases hs' : Rg b j ≤ s ∧ s < Rg b j + 2 * b
    · have e := congrFun hsum s
      rw [Finset.sum_apply, Finset.sum_eq_single j] at e
      · exact e.symm
      · intro j' hj' hne
        apply hsupp j' (Finset.mem_range.1 hj')
        intro ⟨h1, h2⟩
        simp only [Rg] at hs' h1 h2
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have : (j' + 1) * (2 * b) ≤ j * (2 * b) := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this; omega
        · have : (j + 1) * (2 * b) ≤ j' * (2 * b) := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, one_mul] at this; omega
      · intro hn; exact absurd (Finset.mem_range.2 hj) hn
    · exact hsupp j hj s hs'
  intro j hj v hv
  have e : sprAll leaves w (ex leaves x) (Rg b j) (blocks.getD j []) =
      sprAll leaves w x (Rg b j) (blocks.getD j []) := by
    funext s; exact z2d _ _ (congrFun (hF0 j hj) s)
  have hc := sprAll_inj leaves w _ _ _ _ (fun u hu => ⟨code_lt leaves w u _ (hw j hj u hu).2,
    code_lt leaves w u _ (hw j hj u hu).2⟩) e v hv
  exact (code_inj leaves v _ _ (hw j hj v hv).1 (ex_mem leaves x v) (hvalid j hj v hv) hc).symm

end asm

end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

section fin
variable {p : ℕ} (C : Finset (Fin p)) (leaves : Fin p → Finset (Fin p)) (w : Fin p → ℕ) (b : ℕ)

def Tg (x : Fin p → Fin p) : Prop :=
  ∀ i, x (x i) = i ∧ (x i = i ∨ ((i ∈ C ∧ x i ∈ leaves i) ∨ (x i ∈ C ∧ i ∈ leaves (x i))))

theorem decomp (x : Fin p → Fin p) (iso : List (Fin p))
    (hC : ∀ v ∈ C, Disjoint C (leaves v))
    (hD : ∀ v ∈ C, ∀ u ∈ C, v ≠ u → Disjoint (leaves v) (leaves u))
    (hiso : ∀ i, i ∈ iso ↔ (i ∉ C ∧ ∀ v ∈ C, i ∉ leaves v)) :
    Tg C leaves x ↔ (∀ i ∈ iso, x i = i) ∧ (∀ v ∈ C, Scr leaves x v) ∧
      (∀ v ∈ C, x v = ex leaves x v) := by
  have nl : ∀ v ∈ C, ∀ u ∈ C, u ∉ leaves v := fun v hv u hu hl =>
    Finset.disjoint_left.1 (hC v hv) hu hl
  have uniq : ∀ v ∈ C, ∀ u ∈ C, ∀ l, l ∈ leaves v → l ∈ leaves u → v = u := by
    intro v hv u hu l h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hD v hv u hu hne) h1 h2
  constructor
  · intro hT
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [hiso] at hi
      rcases (hT i).2 with h | (⟨h1, _⟩ | ⟨h1, h2⟩)
      · exact h
      · exact absurd h1 hi.1
      · exact absurd h2 (hi.2 _ h1)
    · intro v hv
      refine ⟨?_, ?_⟩
      · intro l hl
        rcases (hT l).2 with h | (⟨h1, _⟩ | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact absurd h1 (fun h => nl v hv l h hl)
        · exact Or.inr (uniq _ h1 v hv l h2 hl)
      · intro l _ l' _ h1 h2
        have e1 := (hT l).1
        have e2 := (hT l').1
        rw [h1] at e1; rw [h2] at e2
        exact e1.symm.trans e2
    · intro v hv
      unfold ex
      split_ifs with h
      · have e := (hT h.choose).1
        rw [h.choose_spec.2] at e
        exact e
      · rcases (hT v).2 with h' | (⟨_, h2⟩ | ⟨h1, h2⟩)
        · exact h'
        · exfalso; apply h
          refine ⟨x v, h2, ?_⟩
          exact (hT v).1
        · exact absurd h2 (nl _ h1 v hv)
  · rintro ⟨h1, h2, h3⟩ i
    by_cases hi : i ∈ C
    · have e := h3 i hi
      unfold ex at e
      split_ifs at e with h
      · refine ⟨?_, Or.inr (Or.inl ⟨hi, ?_⟩)⟩
        · rw [e]; exact h.choose_spec.2
        · rw [e]; exact h.choose_spec.1
      · exact ⟨by rw [e, e], Or.inl e⟩
    · by_cases hl : ∃ v ∈ C, i ∈ leaves v
      · obtain ⟨v, hv, hiv⟩ := hl
        rcases (h2 v hv).1 i hiv with e | e
        · exact ⟨by rw [e, e], Or.inl e⟩
        · have ev := h3 v hv
          unfold ex at ev
          have hex : ∃ l ∈ leaves v, x l = v := ⟨i, hiv, e⟩
          rw [dif_pos hex] at ev
          have : hex.choose = i := (h2 v hv).2 _ hex.choose_spec.1 i hiv hex.choose_spec.2 e
          refine ⟨by rw [e, ev, this], Or.inr (Or.inr ⟨by rw [e]; exact hv, by rw [e]; exact hiv⟩)⟩
      · have : i ∈ iso := (hiso i).2 ⟨hi, fun v hv h => hl ⟨v, hv, h⟩⟩
        have e := h1 i this
        exact ⟨by rw [e, e], Or.inl e⟩

theorem mem_flat (blocks : List (List (Fin p))) (v : Fin p) :
    v ∈ blocks.flatten ↔ ∃ j < blocks.length, v ∈ blocks.getD j [] := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨B, hB, hv⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
    exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]; exact hv⟩
  · rintro ⟨j, hj, hv⟩
    rw [List.getD_eq_getElem _ _ hj] at hv
    exact ⟨_, List.getElem_mem hj, hv⟩

noncomputable def prog (iso : List (Fin p)) (blocks : List (List (Fin p))) : List (Ent p) :=
  (iso.map isoE).map XEnt.toEnt ++ scrAll leaves blocks.flatten ++ (XB leaves w b blocks).map XEnt.toEnt

theorem prog_iff (x : Fin p → Fin p) (iso : List (Fin p)) (blocks : List (List (Fin p)))
    (hC : ∀ v ∈ C, Disjoint C (leaves v) ∧ (leaves v).card + 1 = 2 ^ (w v))
    (hD : ∀ v ∈ C, ∀ u ∈ C, v ≠ u → Disjoint (leaves v) (leaves u))
    (hiso : ∀ i, i ∈ iso ↔ (i ∉ C ∧ ∀ v ∈ C, i ∉ leaves v))
    (htf : blocks.flatten.toFinset = C)
    (hbud : ∀ B ∈ blocks, (B.map w).sum ≤ 2 * b) :
    run (prog leaves w b iso blocks) x (some 0) = some 0 ↔ Tg C leaves x := by
  have hmemC : ∀ v, v ∈ blocks.flatten ↔ v ∈ C := fun v => by rw [← htf, List.mem_toFinset]
  have hvC : ∀ v ∈ C, v ∉ leaves v := fun v hv h => Finset.disjoint_left.1 (hC v hv).1 hv h
  have hjC : ∀ j < blocks.length, ∀ v ∈ blocks.getD j [], v ∈ C := fun j hj v hv =>
    (hmemC v).1 ((mem_flat blocks v).2 ⟨j, hj, hv⟩)
  rw [decomp C leaves x iso (fun v hv => (hC v hv).1) hD hiso]
  have hsc := scrAll_run leaves x blocks.flatten (fun v hv => hvC v ((hmemC v).1 hv))
  have his := iso_run x iso
  unfold prog
  rw [run_append, run_append]
  constructor
  · intro h
    by_cases h1 : ∀ i ∈ iso, x i = i
    · rw [his.1 h1] at h
      by_cases h2 : ∀ v ∈ blocks.flatten, Scr leaves x v
      · rw [hsc.1 h2] at h
        have h2' : ∀ v ∈ C, Scr leaves x v := fun v hv => h2 v ((hmemC v).2 hv)
        have h3 := blk_sound leaves w b x blocks hbud
          (fun j hj v hv => ⟨hvC v (hjC j hj v hv), (hC v (hjC j hj v hv)).2⟩)
          (fun j hj v hv => h2' v (hjC j hj v hv)) h
        refine ⟨h1, h2', fun v hv => ?_⟩
        obtain ⟨j, hj, hvj⟩ := (mem_flat blocks v).1 ((hmemC v).2 hv)
        exact h3 j hj v hvj
      · rw [hsc.2 h2, run_none] at h; cases h
    · rw [his.2 h1, run_none, run_none] at h; cases h
  · rintro ⟨h1, h2, h3⟩
    rw [his.1 h1, hsc.1 (fun v hv => h2 v ((hmemC v).1 hv))]
    exact blk_ok leaves w b x blocks (fun j hj v hv =>
      ⟨hvC v (hjC j hj v hv), h2 v (hjC j hj v hv), h3 v (hjC j hj v hv)⟩)

theorem mem_scrL (v : Fin p) (L : List (Fin p)) (e : Ent p) (he : e ∈ scrL v L) :
    e.S = {0} ∨ e.S = ∅ := by
  induction L with
  | nil => simp [scrL] at he
  | cons l r ih =>
    cases r with
    | nil => simp only [scrL, List.mem_singleton] at he; rw [he]; right; rfl
    | cons l' r' =>
      simp only [scrL, List.mem_cons] at he
      rcases he with rfl | he
      · left; rfl
      · exact ih (by simpa [scrL] using he)

theorem mem_scanB2 (K : ℕ) (B : List (Fin p)) (o : ℕ) (e : XEnt p) (he : e ∈ scanB leaves w K o B) :
    ∃ o' v, e = scanE leaves w K o' v ∧ o ≤ o' + w v ∧ o' + w v ≤ o + (B.map w).sum := by
  induction B generalizing o with
  | nil => simp [scanB] at he
  | cons v r ih =>
    simp only [scanB, List.mem_cons] at he
    simp only [List.map_cons, List.sum_cons]
    rcases he with rfl | he
    · exact ⟨o, v, rfl, by omega, by omega⟩
    · obtain ⟨o', v', h1, h2, h3⟩ := ih _ he
      exact ⟨o', v', h1, by omega, by omega⟩

theorem prog_card (iso : List (Fin p)) (blocks : List (List (Fin p))) (hb : 1 ≤ b)
    (hbud : ∀ B ∈ blocks, (B.map w).sum ≤ 2 * b) :
    ∀ e ∈ prog leaves w b iso blocks, e.S.card ≤ b := by
  intro e he
  unfold prog at he
  rw [List.mem_append, List.mem_append] at he
  rcases he with (he | he) | he
  · simp only [List.map_map, List.mem_map] at he
    obtain ⟨i, _, rfl⟩ := he
    simp [XEnt.toEnt, isoE]
  · unfold scrAll at he
    rw [List.mem_flatMap] at he
    obtain ⟨v, _, he⟩ := he
    rcases mem_scrL v _ e he with h | h <;> rw [h] <;> simp [hb]
  · rw [List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    unfold XB at he'
    rw [List.mem_flatMap] at he'
    obtain ⟨j, hj, he'⟩ := he'
    rw [List.mem_range] at hj
    have hW : ((blocks.getD j []).map w).sum ≤ 2 * b := by
      apply hbud; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    unfold seg at he'
    rw [List.mem_append, List.mem_append] at he'
    show e'.S.card ≤ b
    rcases he' with (he' | he') | he'
    · obtain ⟨o', v, l, _, rfl⟩ := mem_preB leaves w _ _ _ _ e' he'
      simp only [preE, Nat.card_Ico]; omega
    · obtain ⟨o', v, rfl, h1, h2⟩ := mem_scanB2 leaves w _ _ _ e' he'
      simp only [scanE, Nat.card_Ico]; omega
    · obtain ⟨o', v, l, _, rfl⟩ := mem_postB leaves w _ _ _ _ e' he'
      simp only [postE, Nat.card_Ico]; omega

end fin

end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

theorem telescope {α : Type} (A : List α) (P Q Bk : ℕ → List α) (n : ℕ) :
    (List.range n).flatMap (fun j => ((if j = 0 then A else Q (j-1)) ++ (if j < n then P j else []))
      ++ Bk j) ++ ((if n = 0 then A else Q (n-1)) ++ (if n < n then P n else [])) =
    A ++ (List.range n).flatMap (fun j => P j ++ Bk j ++ Q j) := by
  have key : ∀ i ≤ n, (List.range i).flatMap (fun j => ((if j = 0 then A else Q (j-1)) ++
      (if j < n then P j else [])) ++ Bk j) ++ (if i = 0 then A else Q (i-1)) =
      A ++ (List.range i).flatMap (fun j => P j ++ Bk j ++ Q j) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
        List.flatMap_singleton, if_pos (show i < n by omega), if_neg (show i + 1 ≠ 0 by omega),
        show i + 1 - 1 = i from rfl]
      have := ih (by omega)
      calc _ = ((List.range i).flatMap (fun j => ((if j = 0 then A else Q (j-1)) ++
            (if j < n then P j else [])) ++ Bk j) ++ (if i = 0 then A else Q (i-1))) ++
            (P i ++ Bk i ++ Q i) := by simp only [List.append_assoc]
        _ = _ := by rw [this]; simp only [List.append_assoc]
  rw [if_neg (lt_irrefl n), List.append_nil]
  exact key n le_rfl

section rt
variable {p : ℕ} (C : Finset (Fin p)) (leaves : Fin p → Finset (Fin p)) (w : Fin p → ℕ) (b : ℕ)

theorem scrL_route (v : Fin p) (L : List (Fin p)) : (scrL v L).map Ent.v = L := by
  induction L with
  | nil => rfl
  | cons l r ih =>
    cases r with
    | nil => rfl
    | cons l' r' => simp only [scrL, List.map_cons] at ih ⊢; rw [ih]; rfl

theorem scanB_route (K o : ℕ) (B : List (Fin p)) : (scanB leaves w K o B).map XEnt.v = B := by
  induction B generalizing o with
  | nil => rfl
  | cons v r ih => simp only [scanB, List.map_cons]; rw [ih]; rfl

noncomputable def preR (blocks : List (List (Fin p))) (j : ℕ) : List (Fin p) :=
  (preB leaves w (Rg b j) (Rg b j + min ((blocks.getD j []).map w).sum b) (Rg b j)
    (blocks.getD j [])).map XEnt.v

noncomputable def postR (blocks : List (List (Fin p))) (j : ℕ) : List (Fin p) :=
  (postB leaves w (Rg b j + min ((blocks.getD j []).map w).sum b)
    (Rg b j + ((blocks.getD j []).map w).sum) (Rg b j) (blocks.getD j [])).map XEnt.v

theorem prog_route (iso : List (Fin p)) (blocks : List (List (Fin p))) :
    (prog leaves w b iso blocks).map Ent.v = (iso ++ blocks.flatten.flatMap (fun v => (leaves v).toList)) ++
      (List.range blocks.length).flatMap (fun j => preR leaves w b blocks j ++ blocks.getD j [] ++
        postR leaves w b blocks j) := by
  unfold prog
  rw [List.map_append, List.map_append]
  congr 1
  · congr 1
    · clear blocks
      induction iso with
      | nil => rfl
      | cons a r ih => simp only [List.map_cons] at ih ⊢; rw [ih]; rfl
    · unfold scrAll
      rw [List.map_flatMap]
      congr 1; funext v; exact scrL_route v _
  · unfold XB
    rw [List.map_map, List.map_flatMap]
    congr 1; funext j
    unfold seg preR postR
    rw [show (Ent.v ∘ XEnt.toEnt : XEnt p → Fin p) = XEnt.v from rfl,
      List.map_append, List.map_append, scanB_route]

theorem mem_preB_route (R K o : ℕ) (B : List (Fin p)) (u : Fin p)
    (hu : u ∈ (preB leaves w R K o B).map XEnt.v) : ∃ v ∈ B, u ∈ leaves v := by
  rw [List.mem_map] at hu
  obtain ⟨e, he, rfl⟩ := hu
  induction B generalizing o with
  | nil => simp [preB] at he
  | cons v r ih =>
    simp only [preB, List.mem_append, List.mem_map] at he
    rcases he with ⟨l, hl, rfl⟩ | he
    · exact ⟨v, by simp, Finset.mem_toList.1 hl⟩
    · obtain ⟨v', hv', h⟩ := ih _ he
      exact ⟨v', by simp [hv'], h⟩

theorem mem_postB_route (K Wt o : ℕ) (B : List (Fin p)) (u : Fin p)
    (hu : u ∈ (postB leaves w K Wt o B).map XEnt.v) : ∃ v ∈ B, u ∈ leaves v := by
  rw [List.mem_map] at hu
  obtain ⟨e, he, rfl⟩ := hu
  induction B generalizing o with
  | nil => simp [postB] at he
  | cons v r ih =>
    simp only [postB, List.mem_append, List.mem_map] at he
    rcases he with ⟨l, hl, rfl⟩ | he
    · exact ⟨v, by simp, Finset.mem_toList.1 hl⟩
    · obtain ⟨v', hv', h⟩ := ih _ he
      exact ⟨v', by simp [hv'], h⟩

theorem len_preB (R K o : ℕ) (B : List (Fin p)) :
    (preB leaves w R K o B).length = (B.map (fun v => (leaves v).card)).sum := by
  induction B generalizing o with
  | nil => rfl
  | cons v r ih => simp [preB, ih]

theorem len_postB (K Wt o : ℕ) (B : List (Fin p)) :
    (postB leaves w K Wt o B).length = (B.map (fun v => (leaves v).card)).sum := by
  induction B generalizing o with
  | nil => rfl
  | cons v r ih => simp [postB, ih]

theorem flat_sum (g : Fin p → ℕ) (blocks : List (List (Fin p))) :
    (blocks.flatten.map g).sum = ((List.range blocks.length).map (fun j => ((blocks.getD j []).map g).sum)).sum := by
  induction blocks with
  | nil => rfl
  | cons B bs ih =>
    rw [List.flatten_cons, List.map_append, List.sum_append, ih, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    rfl

theorem route_len (iso : List (Fin p)) (blocks : List (List (Fin p))) :
    ((iso ++ blocks.flatten.flatMap (fun v => (leaves v).toList)) ++
      (List.range blocks.length).flatMap (fun j => preR leaves w b blocks j ++ blocks.getD j [] ++
        postR leaves w b blocks j)).length =
    iso.length + (blocks.flatten.map (fun v => 3 * (leaves v).card + 1)).sum := by
  rw [List.length_append, List.length_append, List.length_flatMap, List.length_flatMap,
    flat_sum (fun v => 3 * (leaves v).card + 1)]
  have h1 : ∀ v : Fin p, (leaves v).toList.length = (leaves v).card := fun v => Finset.length_toList _
  simp only [h1]
  rw [flat_sum (fun v => (leaves v).card)]
  have h2 : ∀ j, (preR leaves w b blocks j ++ blocks.getD j [] ++ postR leaves w b blocks j).length =
      ((blocks.getD j []).map (fun v => (leaves v).card)).sum * 2 + (blocks.getD j []).length := by
    intro j
    simp only [preR, postR, List.length_append, List.length_map, len_preB, len_postB]
    ring
  simp only [h2]
  have h3 : ∀ B : List (Fin p), (B.map (fun v => 3 * (leaves v).card + 1)).sum =
      (B.map (fun v => (leaves v).card)).sum + ((B.map (fun v => (leaves v).card)).sum * 2 + B.length) := by
    intro B
    induction B with
    | nil => rfl
    | cons v r ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  simp only [h3, List.sum_map_add, List.sum_map_mul_right]
  ring

end rt

end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

theorem mem_getD_flat {p : ℕ} (blocks : List (List (Fin p))) (j : ℕ) (v : Fin p)
    (h : v ∈ blocks.getD j []) : v ∈ blocks.flatten := by
  by_cases hj : j < blocks.length
  · exact (mem_flat blocks v).2 ⟨j, hj, h⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h; simp at h

theorem partition {p : ℕ} (C : Finset (Fin p)) (leaves : Fin p → Finset (Fin p)) (iso : List (Fin p))
    (hC : ∀ v ∈ C, Disjoint C (leaves v))
    (hD : ∀ v ∈ C, ∀ u ∈ C, v ≠ u → Disjoint (leaves v) (leaves u))
    (hn : iso.Nodup) (hiso : ∀ i, i ∈ iso ↔ (i ∉ C ∧ ∀ v ∈ C, i ∉ leaves v)) :
    iso.length + C.card + ∑ v ∈ C, (leaves v).card = p := by
  classical
  rw [← List.toFinset_card_of_nodup hn, ← Finset.card_biUnion hD]
  have hd1 : Disjoint iso.toFinset C := by
    rw [Finset.disjoint_left]; intro i hi; rw [List.mem_toFinset, hiso] at hi; exact hi.1
  have hd2 : Disjoint (iso.toFinset ∪ C) (C.biUnion leaves) := by
    rw [Finset.disjoint_left]; intro i hi hu
    rw [Finset.mem_biUnion] at hu
    obtain ⟨v, hv, hiv⟩ := hu
    rcases Finset.mem_union.1 hi with hi | hi
    · rw [List.mem_toFinset, hiso] at hi; exact hi.2 v hv hiv
    · exact Finset.disjoint_left.1 (hC v hv) hi hiv
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
  have : iso.toFinset ∪ C ∪ C.biUnion leaves = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_cases h1 : i ∈ C
    · simp [h1]
    · by_cases h2 : ∃ v ∈ C, i ∈ leaves v
      · obtain ⟨v, hv, h⟩ := h2
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hv, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.2
          ((hiso i).2 ⟨h1, fun v hv h => h2 ⟨v, hv, h⟩⟩)))
  rw [this, Finset.card_univ, Fintype.card_fin]

theorem suff {p : ℕ} [NeZero p] (C : Finset (Fin p)) (leaves : Fin p → Finset (Fin p)) (w : Fin p → ℕ)
    (hC : ∀ v ∈ C, Disjoint C (leaves v) ∧ (leaves v).card + 1 = 2 ^ (w v))
    (hD : ∀ v ∈ C, ∀ u ∈ C, v ≠ u → Disjoint (leaves v) (leaves u))
    (blocks : List (List (Fin p))) (hnd : blocks.flatten.Nodup) (htf : blocks.flatten.toFinset = C)
    (b : ℕ) (hb : 1 ≤ b) (hbud : ∀ B ∈ blocks, (B.map w).sum ≤ 2 * b) :
    ∃ gaps : ℕ → List (Fin p), (∀ j ≤ blocks.length, ∀ v ∈ gaps j, v ∉ C) ∧
      ((List.range blocks.length).flatMap (fun j => gaps j ++ blocks.getD j []) ++
        gaps blocks.length).length ≤ p + 2 * ∑ v ∈ C, (leaves v).card ∧
      ∃ (start : Fin (2^b+1)) (stepAt : ℕ → Fin (2^b+1) → Fin p → Fin (2^b+1))
        (reject : Fin (2^b+1) → Prop), ∀ x : Fin p → Fin p, Tg C leaves x ↔
          reject ((List.range ((List.range blocks.length).flatMap (fun j => gaps j ++ blocks.getD j []) ++
            gaps blocks.length).length).foldl (fun a j => stepAt j a (x (((List.range blocks.length).flatMap
              (fun j => gaps j ++ blocks.getD j []) ++ gaps blocks.length).getD j 0))) start) := by
  classical
  obtain ⟨iso, hn, hiso⟩ : ∃ iso : List (Fin p), iso.Nodup ∧
      ∀ i, i ∈ iso ↔ (i ∉ C ∧ ∀ v ∈ C, i ∉ leaves v) :=
    ⟨(Finset.univ.filter (fun i => i ∉ C ∧ ∀ v ∈ C, i ∉ leaves v)).toList, Finset.nodup_toList _,
      fun i => by simp⟩
  have hmemC : ∀ v, v ∈ blocks.flatten ↔ v ∈ C := fun v => by rw [← htf, List.mem_toFinset]
  let A := iso ++ blocks.flatten.flatMap (fun v => (leaves v).toList)
  let P := preR leaves w b blocks
  let Q := postR leaves w b blocks
  let n := blocks.length
  let gaps : ℕ → List (Fin p) := fun j => (if j = 0 then A else Q (j-1)) ++ (if j < n then P j else [])
  have hroute : (List.range n).flatMap (fun j => gaps j ++ blocks.getD j []) ++ gaps n =
      (prog leaves w b iso blocks).map Ent.v := by
    rw [prog_route]
    exact telescope A P Q (fun j => blocks.getD j []) n
  refine ⟨gaps, ?_, ?_, ?_⟩
  · intro j _ v hv
    have hleaf : ∀ u ∈ C, v ∈ leaves u → v ∉ C := fun u hu h hvC =>
      Finset.disjoint_left.1 (hC u hu).1 hvC h
    simp only [gaps, List.mem_append] at hv
    rcases hv with hv | hv
    · split_ifs at hv
      · rcases List.mem_append.1 hv with hv | hv
        · exact ((hiso v).1 hv).1
        · rw [List.mem_flatMap] at hv
          obtain ⟨u, hu, hvu⟩ := hv
          exact hleaf u ((hmemC u).1 hu) (Finset.mem_toList.1 hvu)
      · obtain ⟨u, hu, hvu⟩ := mem_postB_route leaves w _ _ _ _ v hv
        exact hleaf u ((hmemC u).1 (mem_getD_flat blocks _ u hu)) hvu
    · split_ifs at hv
      · obtain ⟨u, hu, hvu⟩ := mem_preB_route leaves w _ _ _ _ v hv
        exact hleaf u ((hmemC u).1 (mem_getD_flat blocks _ u hu)) hvu
      · simp at hv
  · rw [hroute, prog_route, route_len]
    have h1 := partition C leaves iso (fun v hv => (hC v hv).1) hD hn hiso
    have h2 : (blocks.flatten.map (fun v => 3 * (leaves v).card + 1)).sum =
        ∑ v ∈ C, (3 * (leaves v).card + 1) := by
      rw [← htf, List.sum_toFinset _ hnd]
    rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  · obtain ⟨start, stepAt, reject, h⟩ := reads_run b (prog leaves w b iso blocks)
      (prog_card leaves w b iso blocks hb hbud) (fun s => s = some 0)
    refine ⟨start, stepAt, reject, fun x => ?_⟩
    rw [hroute, ← h x]
    exact (prog_iff C leaves w b x iso blocks hC hD hiso htf hbud).symm

end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

theorem sq_id (q : ℕ) (hq : 1 ≤ q) : (q - 1) ^ 2 + 2 * q = q * q + 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

theorem mul_id (q : ℕ) : q * (q - 1) = q * q - q := Nat.mul_sub_one q q

theorem le_sq (q : ℕ) (hq : 3 ≤ q) : q ≤ (q - 1) ^ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
  rw [show r + 3 - 1 = r + 2 by omega]; nlinarith

theorem le_sq' (q c : ℕ) (hc : c ≤ q - 1) : c ≤ (q - 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos (q - 1) with h | h
  · rw [h] at hc ⊢; omega
  · calc c ≤ q - 1 := hc
      _ = (q - 1) * 1 := (mul_one _).symm
      _ ≤ (q - 1) * (q - 1) := Nat.mul_le_mul_left _ h
      _ = (q - 1) ^ 2 := (sq _).symm

section
variable {α : Type} [DecidableEq α] {q : ℕ} (C : Finset α) (r : α → Fin q) (M : Fin q → α → Fin q)

def Wp : Finset (Fin q × Fin q) := C.image (fun A => (r A, M (r A) A))

theorem mem_Wp {ab : Fin q × Fin q} : ab ∈ Wp C r M ↔ ∃ A ∈ C, (r A, M (r A) A) = ab := by
  unfold Wp; exact Finset.mem_image

theorem card_Wp (sing : ∀ A ∈ C, ∀ A' ∈ C, M (r A) A' = M (r A) A → A' = A) :
    (Wp C r M).card = C.card := by
  unfold Wp
  apply Finset.card_image_of_injOn
  intro A hA B hB e
  have e1 : r A = r B := congrArg Prod.fst e
  have e2 : M (r A) A = M (r B) B := congrArg Prod.snd e
  have : M (r A) B = M (r A) A := by rw [e2, e1]
  exact (sing A hA B hB this).symm

theorem coll_notin (sing : ∀ A ∈ C, ∀ A' ∈ C, M (r A) A' = M (r A) A → A' = A)
    (a : Fin q) (A1 A2 : α) (h1 : A1 ∈ C) (h2 : A2 ∈ C) (hne : A1 ≠ A2) (he : M a A1 = M a A2) :
    (a, M a A1) ∉ Wp C r M := by
  intro hW
  obtain ⟨A, hA, e⟩ := (mem_Wp C r M).1 hW
  have e1 : r A = a := congrArg Prod.fst e
  have e2 : M (r A) A = M a A1 := congrArg Prod.snd e
  subst e1
  have k1 := sing A hA A1 h1 e2.symm
  have k2 := sing A hA A2 h2 (he.symm.trans e2.symm)
  exact hne (k1.trans k2.symm)

theorem coll_bound (sing : ∀ A ∈ C, ∀ A' ∈ C, M (r A) A' = M (r A) A → A' = A)
    (x1 x2 : Fin q → α) (h1 : ∀ a, x1 a ∈ C) (h2 : ∀ a, x2 a ∈ C) (hne : ∀ a, x1 a ≠ x2 a)
    (he : ∀ a, M a (x1 a) = M a (x2 a)) (E : Finset (Fin q × Fin q))
    (hE1 : Disjoint (Wp C r M) E) (hE2 : ∀ a, (a, M a (x1 a)) ∉ E) :
    C.card + q + E.card ≤ q * q := by
  have c2 : (Finset.univ.image (fun a => (a, M a (x1 a)))).card = q := by
    rw [Finset.card_image_of_injective (f := fun a => (a, M a (x1 a))) _
      (fun u v h => congrArg Prod.fst h), Finset.card_univ, Fintype.card_fin]
  have d2 : Disjoint (Wp C r M) (Finset.univ.image (fun a => (a, M a (x1 a)))) := by
    rw [Finset.disjoint_left]
    intro av hW hX
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hX
    exact coll_notin C r M sing a (x1 a) (x2 a) (h1 a) (h2 a) (hne a) (he a) hW
  have d3 : Disjoint E (Finset.univ.image (fun a => (a, M a (x1 a)))) := by
    rw [Finset.disjoint_left]
    intro av hX hY
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hY
    exact hE2 a hX
  have hle := Finset.card_le_univ (Wp C r M ∪ E ∪ Finset.univ.image (fun a => (a, M a (x1 a))))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d2, d3⟩),
    Finset.card_union_of_disjoint hE1, c2, card_Wp C r M sing] at hle
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  omega

theorem all_coll (hbig : q < C.card) (a : Fin q) :
    ∃ A1 ∈ C, ∃ A2 ∈ C, A1 ≠ A2 ∧ M a A1 = M a A2 := by
  have hc : (Finset.univ : Finset (Fin q)).card < C.card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hbig
  exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (fun A _ => Finset.mem_univ (M a A))

theorem part1 (hq : 2 ≤ q) (sing : ∀ A ∈ C, ∀ A' ∈ C, M (r A) A' = M (r A) A → A' = A) :
    C.card ≤ q * (q - 1) := by
  rw [mul_id]
  by_cases hN : C.card ≤ q
  · have : q * 2 ≤ q * q := Nat.mul_le_mul_left _ hq
    omega
  · push Not at hN
    have hc := all_coll C M hN
    choose x1 h1 x2 h2 hne he using hc
    have := coll_bound C r M sing x1 x2 h1 h2 hne he ∅ (Finset.disjoint_empty_right _)
      (fun a h => Finset.notMem_empty _ h)
    rw [Finset.card_empty] at this
    omega

end

end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

theorem fold_congr {p q : Nat} (f : Nat → Fin q → Fin p → Fin q) (pos : Nat → Fin p)
    (x y : Fin p → Fin p) (L : List Nat) (hxy : ∀ j ∈ L, x (pos j) = y (pos j)) (s : Fin q) :
    L.foldl (fun a j => f j a (x (pos j))) s = L.foldl (fun a j => f j a (y (pos j))) s := by
  induction L generalizing s with
  | nil => rfl
  | cons j L ih =>
    simp only [List.foldl_cons]
    rw [hxy j (by simp)]
    exact ih (fun i hi => hxy i (by simp [hi])) _

theorem range_split3 (a b c : ℕ) :
    List.range (a + b + c) = List.range a ++ List.range' a b ++ List.range' (a + b) c := by
  have h1 : List.range' 0 a ++ List.range' a b = List.range' 0 (a + b) := by
    simpa using (List.range'_append : List.range' 0 a 1 ++ List.range' (0 + 1 * a) b 1 = _)
  have h2 : List.range' 0 (a + b) ++ List.range' (a + b) c = List.range' 0 (a + b + c) := by
    simpa using (List.range'_append : List.range' 0 (a + b) 1 ++ List.range' (0 + 1 * (a + b)) c 1 = _)
  rw [List.range_eq_range', List.range_eq_range', h1, h2]

theorem nec_core {p q : ℕ} [NeZero p] (Pre Mid Suf : List (Fin p)) (S : Finset (Fin p))
    (hPre : ∀ v ∈ Pre, v ∉ S) (hMid : ∀ v ∈ Mid, v ∈ S) (hSuf : ∀ v ∈ Suf, v ∉ S)
    (D : (Fin p → Fin p) → Prop)
    (hread : ∃ (start : Fin q) (stepAt : ℕ → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x, D x ↔ reject ((List.range (Pre ++ Mid ++ Suf).length).foldl
        (fun a j => stepAt j a (x ((Pre ++ Mid ++ Suf).getD j 0))) start))
    {α : Type} [DecidableEq α] (A : Finset α) (X : α → Fin p → Fin p) (Y : α → α → Fin p → Fin p)
    (hX : ∀ σ ∈ A, D (X σ)) (hY : ∀ σ ∈ A, ∀ τ ∈ A, σ ≠ τ → ¬ D (Y σ τ))
    (hYo : ∀ σ τ v, v ∉ S → Y σ τ v = X σ v) (hYi : ∀ σ τ v, v ∈ S → Y σ τ v = X τ v)
    (hq : 2 ≤ q) : A.card ≤ q * (q - 1) := by
  obtain ⟨start, stepAt, reject, hD⟩ := hread
  let R := Pre ++ Mid ++ Suf
  have hlen : R.length = Pre.length + Mid.length + Suf.length := by simp [R]; omega
  have g1 : ∀ t ∈ List.range Pre.length, R.getD t 0 ∈ Pre := by
    intro t ht; rw [List.mem_range] at ht
    show (Pre ++ Mid ++ Suf).getD t 0 ∈ Pre
    rw [List.append_assoc, List.getD_append _ _ _ _ ht, List.getD_eq_getElem _ _ ht]
    exact List.getElem_mem ht
  have g2 : ∀ t ∈ List.range' Pre.length Mid.length, R.getD t 0 ∈ Mid := by
    intro t ht; rw [List.mem_range'_1] at ht
    show (Pre ++ Mid ++ Suf).getD t 0 ∈ Mid
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have g3 : ∀ t ∈ List.range' (Pre.length + Mid.length) Suf.length, R.getD t 0 ∈ Suf := by
    intro t ht; rw [List.mem_range'_1] at ht
    show (Pre ++ Mid ++ Suf).getD t 0 ∈ Suf
    rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    exact List.getElem_mem _
  let f := fun (x : Fin p → Fin p) (a : Fin q) (j : ℕ) => stepAt j a (x (R.getD j 0))
  let r : α → Fin q := fun σ => (List.range Pre.length).foldl (f (X σ)) start
  let M : Fin q → α → Fin q := fun s τ => (List.range' Pre.length Mid.length).foldl (f (X τ)) s
  apply part1 A r M hq
  intro σ hσ τ hτ hM
  by_contra hne
  apply hY σ hσ τ hτ (Ne.symm hne)
  rw [hD, hlen, range_split3, List.foldl_append, List.foldl_append]
  have hX' := hX σ hσ
  rw [hD, hlen, range_split3, List.foldl_append, List.foldl_append] at hX'
  have e1 : (List.range Pre.length).foldl (f (Y σ τ)) start = r σ :=
    fold_congr (fun j a v => stepAt j a v) (fun j => R.getD j 0) _ _ _
      (fun j hj => hYo σ τ _ (hPre _ (g1 j hj))) start
  have e2 : ∀ s, (List.range' Pre.length Mid.length).foldl (f (Y σ τ)) s = M s τ := fun s =>
    fold_congr (fun j a v => stepAt j a v) (fun j => R.getD j 0) _ _ _
      (fun j hj => hYi σ τ _ (hMid _ (g2 j hj))) s
  have e3 : ∀ s, (List.range' (Pre.length + Mid.length) Suf.length).foldl (f (Y σ τ)) s =
      (List.range' (Pre.length + Mid.length) Suf.length).foldl (f (X σ)) s := fun s =>
    fold_congr (fun j a v => stepAt j a v) (fun j => R.getD j 0) _ _ _
      (fun j hj => hYo σ τ _ (hSuf _ (g3 j hj))) s
  show reject ((List.range' (Pre.length + Mid.length) Suf.length).foldl (f (Y σ τ))
    ((List.range' Pre.length Mid.length).foldl (f (Y σ τ)) ((List.range Pre.length).foldl (f (Y σ τ)) start)))
  rw [e1, e2, e3, hM]
  exact hX'

end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

section necs
variable {p : ℕ} (C : Finset (Fin p)) (leaves : Fin p → Finset (Fin p))

noncomputable def XW (S : Finset (Fin p)) (σ : Fin p → Fin p) : Fin p → Fin p := fun i =>
  @ite _ (i ∈ S) (Classical.propDecidable _) (σ i)
    (@dite _ (∃ v ∈ S, σ v = i) (Classical.propDecidable _) (fun h => h.choose) (fun _ => i))

noncomputable def YW (S : Finset (Fin p)) (σ τ : Fin p → Fin p) : Fin p → Fin p := fun i =>
  @ite _ (i ∈ S) (Classical.propDecidable _) (τ i) (XW S σ i)

def AdmF (S : Finset (Fin p)) (σ : Fin p → Fin p) : Prop :=
  (∀ v ∈ S, σ v = v ∨ σ v ∈ leaves v) ∧ ∀ v ∉ S, σ v = v

theorem XW_in (S : Finset (Fin p)) (σ : Fin p → Fin p) (i : Fin p) (hi : i ∈ S) : XW S σ i = σ i := by
  unfold XW; rw [if_pos hi]

theorem XW_claim (S : Finset (Fin p)) (hS : S ⊆ C) (hC : ∀ v ∈ C, Disjoint C (leaves v))
    (hD : ∀ v ∈ C, ∀ u ∈ C, v ≠ u → Disjoint (leaves v) (leaves u))
    (σ : Fin p → Fin p) (hσ : AdmF leaves S σ) (v : Fin p) (hv : v ∈ S) (l : Fin p)
    (hl : l ∈ leaves v) (hσv : σ v = l) : XW S σ l = v := by
  have hlS : l ∉ S := fun h => Finset.disjoint_left.1 (hC v (hS hv)) (hS h) hl
  unfold XW
  rw [if_neg hlS]
  have hex : ∃ c ∈ S, σ c = l := ⟨v, hv, hσv⟩
  rw [dif_pos hex]
  obtain ⟨hc, hcl⟩ := hex.choose_spec
  rcases hσ.1 _ hc with h | h
  · exfalso; apply hlS; rw [← hcl, h]; exact hc
  · rw [hcl] at h
    by_contra hne
    exact Finset.disjoint_left.1 (hD _ (hS hc) v (hS hv) hne) h hl

theorem XW_tg (S : Finset (Fin p)) (hS : S ⊆ C) (hC : ∀ v ∈ C, Disjoint C (leaves v))
    (hD : ∀ v ∈ C, ∀ u ∈ C, v ≠ u → Disjoint (leaves v) (leaves u))
    (σ : Fin p → Fin p) (hσ : AdmF leaves S σ) : Tg C leaves (XW S σ) := by
  intro i
  by_cases hi : i ∈ S
  · rw [XW_in S σ i hi]
    rcases hσ.1 i hi with h | h
    · rw [h, XW_in S σ i hi, h]; exact ⟨rfl, Or.inl rfl⟩
    · rw [XW_claim C leaves S hS hC hD σ hσ i hi _ h rfl]
      exact ⟨rfl, Or.inr (Or.inl ⟨hS hi, h⟩)⟩
  · by_cases hex : ∃ v ∈ S, σ v = i
    · have e : XW S σ i = hex.choose := by
        unfold XW; rw [if_neg hi, dif_pos hex]
      obtain ⟨hc, hci⟩ := hex.choose_spec
      rw [e, XW_in S σ _ hc, hci]
      refine ⟨rfl, Or.inr (Or.inr ⟨hS hc, ?_⟩)⟩
      rcases hσ.1 _ hc with h | h
      · rw [hci] at h; exact absurd (h ▸ hc) hi
      · rw [hci] at h; exact h
    · have e : XW S σ i = i := by
        unfold XW; rw [if_neg hi, dif_neg hex]
      rw [e, e]; exact ⟨rfl, Or.inl rfl⟩

theorem YW_ns (S : Finset (Fin p)) (hS : S ⊆ C) (hC : ∀ v ∈ C, Disjoint C (leaves v))
    (hD : ∀ v ∈ C, ∀ u ∈ C, v ≠ u → Disjoint (leaves v) (leaves u))
    (σ τ : Fin p → Fin p) (hσ : AdmF leaves S σ) (hτ : AdmF leaves S τ) (hne : σ ≠ τ) :
    ¬ Function.Surjective (YW S σ τ) := by
  intro hsur
  have hinj := Finite.injective_iff_surjective.2 hsur
  obtain ⟨v, hv⟩ : ∃ v, σ v ≠ τ v := by
    by_contra h; push Not at h; exact hne (funext h)
  have hvS : v ∈ S := by
    by_contra h; rw [hσ.2 v h, hτ.2 v h] at hv; exact hv rfl
  have Yv : YW S σ τ v = τ v := by unfold YW; rw [if_pos hvS]
  rcases hτ.1 v hvS with h | h
  · rcases hσ.1 v hvS with h' | h'
    · exact hv (h'.trans h.symm)
    · have hlS : σ v ∉ S := fun hh => Finset.disjoint_left.1 (hC v (hS hvS)) (hS hh) h'
      have Yl : YW S σ τ (σ v) = v := by
        unfold YW; rw [if_neg hlS]; exact XW_claim C leaves S hS hC hD σ hσ v hvS _ h' rfl
      have := hinj (Yl.trans (Yv.trans h).symm)
      exact hlS (by rw [this]; exact hvS)
  · have hlS : τ v ∉ S := fun hh => Finset.disjoint_left.1 (hC v (hS hvS)) (hS hh) h
    have Yl : YW S σ τ (τ v) = τ v := by
      unfold YW; rw [if_neg hlS]
      unfold XW; rw [if_neg hlS, dif_neg]
      rintro ⟨c, hc, hcl⟩
      rcases hσ.1 c hc with h2 | h2
      · rw [h2] at hcl; exact hlS (hcl ▸ hc)
      · rw [hcl] at h2
        by_cases hcv : c = v
        · rw [hcv] at hcl; exact hv hcl
        · exact Finset.disjoint_left.1 (hD c (hS hc) v (hS hvS) hcv) h2 h
    have := hinj (Yl.trans Yv.symm)
    exact hlS (by rw [this]; exact hvS)

end necs

theorem blocks_disj {p : ℕ} (blocks : List (List (Fin p))) (hnd : blocks.flatten.Nodup)
    (j j' : ℕ) (hj : j < blocks.length) (hj' : j' < blocks.length) (hne : j ≠ j') (v : Fin p)
    (h1 : v ∈ blocks.getD j []) (h2 : v ∈ blocks.getD j' []) : False := by
  rw [List.getD_eq_getElem _ _ hj] at h1
  rw [List.getD_eq_getElem _ _ hj'] at h2
  have hp := (List.nodup_flatten.1 hnd).2
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hp j j' hj hj' h h1 h2
  · exact hp j' j hj' hj h h2 h1

end PEqualNP.Outside.L_lib_3106


namespace PEqualNP.Outside.L_lib_3106

theorem pow_final (b W : ℕ) (hb : 1 ≤ b) (h : 2 ^ W ≤ (2 ^ b + 1) * (2 ^ b + 1 - 1)) : W ≤ 2 * b := by
  by_contra hW
  have h1 : 2 ^ (2 * b + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (2 * b + 1) = 2 * (2 ^ b * 2 ^ b) := by
    rw [pow_succ, ← pow_add, show b + b = 2 * b by ring]; ring
  have h3 : 2 ≤ 2 ^ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  rw [Nat.add_sub_cancel] at h
  generalize 2 ^ b = X at *
  nlinarith

theorem necessity {p : ℕ} [NeZero p] (C : Finset (Fin p)) (leaves : Fin p → Finset (Fin p)) (w : Fin p → ℕ)
    (hC : ∀ v ∈ C, Disjoint C (leaves v) ∧ (leaves v).card + 1 = 2 ^ (w v))
    (hD : ∀ v ∈ C, ∀ u ∈ C, v ≠ u → Disjoint (leaves v) (leaves u))
    (blocks : List (List (Fin p))) (hnd : blocks.flatten.Nodup) (htf : blocks.flatten.toFinset = C)
    (gaps inside : ℕ → List (Fin p))
    (hg : ∀ j ≤ blocks.length, ∀ v ∈ gaps j, v ∉ C)
    (hin : ∀ j < blocks.length, (inside j).toFinset = (blocks.getD j []).toFinset)
    (b : ℕ) (hb : 1 ≤ b) (D : (Fin p → Fin p) → Prop)
    (hread : ∃ (start : Fin (2^b+1)) (stepAt : ℕ → Fin (2^b+1) → Fin p → Fin (2^b+1))
      (reject : Fin (2^b+1) → Prop), ∀ x : Fin p → Fin p, D x ↔
        reject ((List.range ((List.range blocks.length).flatMap (fun j => gaps j ++ inside j) ++
          gaps blocks.length).length).foldl (fun a j => stepAt j a (x (((List.range blocks.length).flatMap
            (fun j => gaps j ++ inside j) ++ gaps blocks.length).getD j 0))) start))
    (hTD : ∀ x, Tg C leaves x → D x) (hDS : ∀ x, D x → Function.Surjective x) :
    ∀ B ∈ blocks, (B.map w).sum ≤ 2 * b := by
  intro B hB
  obtain ⟨j0, hj0, rfl⟩ := List.getElem_of_mem hB
  set L := blocks.length with hL
  have hmemC : ∀ v, v ∈ blocks.flatten ↔ v ∈ C := fun v => by rw [← htf, List.mem_toFinset]
  have hget : blocks.getD j0 [] = blocks[j0] := List.getD_eq_getElem _ _ hj0
  set S := (blocks[j0]).toFinset with hSdef
  have hS : S ⊆ C := by
    intro v hv
    rw [hSdef, List.mem_toFinset] at hv
    exact (hmemC v).1 ((mem_flat blocks v).2 ⟨j0, hj0, by rw [hget]; exact hv⟩)
  have hinS : ∀ j < L, ∀ v ∈ inside j, v ∈ blocks.getD j [] := by
    intro j hj v hv
    have := hin j hj
    rw [← List.mem_toFinset, ← this, List.mem_toFinset]; exact hv
  have hnotS : ∀ j < L, j ≠ j0 → ∀ v ∈ gaps j ++ inside j, v ∉ S := by
    intro j hj hne v hv hvS
    rcases List.mem_append.1 hv with hv | hv
    · exact hg j (by omega) v hv (hS hvS)
    · apply blocks_disj blocks hnd j j0 hj hj0 hne v (hinS j hj v hv)
      rw [hget]; rw [hSdef, List.mem_toFinset] at hvS; exact hvS
  have hrange : List.range L = List.range j0 ++ [j0] ++ List.range' (j0 + 1) (L - (j0 + 1)) := by
    have := range_split3 j0 1 (L - (j0 + 1))
    rw [show j0 + 1 + (L - (j0 + 1)) = L by omega] at this
    rw [this]; rfl
  have hsplit : (List.range L).flatMap (fun j => gaps j ++ inside j) ++ gaps L =
      ((List.range j0).flatMap (fun j => gaps j ++ inside j) ++ gaps j0) ++ inside j0 ++
        ((List.range' (j0 + 1) (L - (j0 + 1))).flatMap (fun j => gaps j ++ inside j) ++ gaps L) := by
    rw [hrange, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    simp only [List.append_assoc]
  rw [hsplit] at hread
  have hadm : ∀ σ ∈ Fintype.piFinset (fun v => if v ∈ S then insert v (leaves v) else {v}),
      AdmF leaves S σ := by
    intro σ hσ
    rw [Fintype.mem_piFinset] at hσ
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have := hσ v; rw [if_pos hv, Finset.mem_insert] at this; exact this
    · have := hσ v; rw [if_neg hv, Finset.mem_singleton] at this; exact this
  have key := nec_core _ _ _ S
    (by
      intro v hv hvS
      rcases List.mem_append.1 hv with hv | hv
      · rw [List.mem_flatMap] at hv
        obtain ⟨j, hj, hv⟩ := hv
        rw [List.mem_range] at hj
        exact hnotS j (by omega) (by omega) v hv hvS
      · exact hg j0 (by omega) v hv (hS hvS))
    (by
      intro v hv
      rw [hSdef, List.mem_toFinset, ← hget]
      exact hinS j0 hj0 v hv)
    (by
      intro v hv hvS
      rcases List.mem_append.1 hv with hv | hv
      · rw [List.mem_flatMap] at hv
        obtain ⟨j, hj, hv⟩ := hv
        rw [List.mem_range'_1] at hj
        exact hnotS j (by omega) (by omega) v hv hvS
      · exact hg L le_rfl v hv (hS hvS))
    D hread (Fintype.piFinset (fun v => if v ∈ S then insert v (leaves v) else {v}))
    (XW S) (YW S)
    (fun σ hσ => hTD _ (XW_tg C leaves S hS (fun v hv => (hC v hv).1) hD σ (hadm σ hσ)))
    (fun σ hσ τ hτ hne hd => YW_ns C leaves S hS (fun v hv => (hC v hv).1) hD σ τ (hadm σ hσ)
      (hadm τ hτ) hne (hDS _ hd))
    (fun σ τ v hv => by unfold YW; rw [if_neg hv])
    (fun σ τ v hv => by unfold YW; rw [if_pos hv, XW_in S τ v hv])
    (by have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; omega)
  rw [Fintype.card_piFinset] at key
  have hnodup : (blocks[j0]).Nodup := (List.nodup_flatten.1 hnd).1 _ (List.getElem_mem hj0)
  have hcard : ∀ v, ((if v ∈ S then insert v (leaves v) else {v}) : Finset (Fin p)).card =
      if v ∈ S then 2 ^ (w v) else 1 := by
    intro v
    split_ifs with hv
    · rw [Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.1 (hC v (hS hv)).1 (hS hv) h)]
      exact (hC v (hS hv)).2
    · rfl
  rw [Finset.prod_congr rfl (fun v _ => hcard v), Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_pow_eq_pow_sum, hSdef, List.sum_toFinset _ hnodup] at key
  exact pow_final b _ hb key

end PEqualNP.Outside.L_lib_3106


theorem PEqualNP.Outside.L_lib_3106 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
  ∀ (C : Finset V) (leaves : V → Finset V) (w : V → Nat),
    (∀ v ∈ C, Disjoint C (leaves v) ∧ (leaves v).card + 1 = 2^(w v)) →
    (∀ v ∈ C, ∀ u ∈ C, v ≠ u → Disjoint (leaves v) (leaves u)) →
    let E := fun i j : V => (i ∈ C ∧ j ∈ leaves i) ∨ (j ∈ C ∧ i ∈ leaves j)
    let target := fun (x : Word) => ∀ i : V, x (x i) = i ∧ (x i = i ∨ E i (x i))
    let works := fun (q : Nat) (seq : List V) (exact : Bool) =>
      if exact then reads q seq target
      else ∃ D : Word → Prop, reads q seq D ∧ (∀ x, target x → D x) ∧ (∀ x, D x → ¬ F x)
    ∀ (blocks : List (List V)), blocks.flatten.Nodup → blocks.flatten.toFinset = C →
      (∀ B ∈ blocks, B ≠ []) →
      let block := fun j => blocks.getD j []
      let gapsOK := fun (gaps : Nat → List V) =>
        ∀ j ≤ blocks.length, ∀ v ∈ gaps j, v ∉ C
      let schedule := fun (gaps inside : Nat → List V) =>
        ((List.range blocks.length).flatMap (fun j => gaps j ++ inside j)) ++ gaps blocks.length
      ∀ b : Nat, 1 ≤ b → ∀ exact : Bool,
        let q := 2^b + 1
        let budget := ∀ B ∈ blocks, (B.map w).sum ≤ 2*b
        ((∃ gaps inside : Nat → List V, gapsOK gaps ∧
            (∀ j < blocks.length, (inside j).toFinset = (block j).toFinset) ∧
            works q (schedule gaps inside) exact) ↔ budget) ∧
        (budget → ∃ gaps : Nat → List V, gapsOK gaps ∧
          (schedule gaps block).length ≤ p + 2*(∑ v ∈ C, (leaves v).card) ∧
          works q (schedule gaps block) exact)) := by
  intro k n p m V h bottom fits F Word reads C leaves w hC hD E target works blocks hnd htf hne
    block gapsOK schedule b hb exact q budget
  haveI : NeZero (2 * (k + 1)) := ⟨by omega⟩
  have htf' : @List.toFinset V (instDecidableEqFin m) blocks.flatten = C := by
    rw [← htf]; ext v; simp only [List.mem_toFinset]
  have hF : ∀ x : V → Fin p, F x ↔ ¬ Function.Surjective x :=
    fun x => PEqualNP.Outside.L_lib_3106.physIff k x
  have hTS : ∀ x : Word, target x → Function.Surjective x := fun x hx y => ⟨x y, (hx y).1⟩
  have wt : ∀ s, works q s true = reads q s target := fun s => if_pos rfl
  have wf : ∀ s, works q s false = (∃ D : Word → Prop, reads q s D ∧ (∀ x, target x → D x) ∧
      (∀ x, D x → ¬ F x)) := fun s => if_neg Bool.false_ne_true
  have hsuff := fun hbud : budget =>
    PEqualNP.Outside.L_lib_3106.suff C leaves w hC hD blocks hnd htf' b hb hbud
  have hlast : budget → ∃ gaps : Nat → List V, gapsOK gaps ∧
      (schedule gaps block).length ≤ p + 2*(∑ v ∈ C, (leaves v).card) ∧
      works q (schedule gaps block) exact := by
    intro hbud
    obtain ⟨gaps, hg, hlen, hr⟩ := hsuff hbud
    refine ⟨gaps, hg, hlen, ?_⟩
    cases exact
    · rw [wf]
      exact ⟨target, hr, fun x hx => hx, fun x hx hf => (hF x).1 hf (hTS x hx)⟩
    · rw [wt]; exact hr
  refine ⟨⟨?_, ?_⟩, hlast⟩
  · rintro ⟨gaps, inside, hg, hin0, hw⟩
    have hin : ∀ j < blocks.length, @List.toFinset V (instDecidableEqFin m) (inside j) =
        @List.toFinset V (instDecidableEqFin m) (blocks.getD j []) := by
      intro j hj; ext v
      have := congrArg (v ∈ ·) (hin0 j hj)
      simp only [List.mem_toFinset, eq_iff_iff] at this ⊢
      exact this
    cases exact
    · rw [wf] at hw
      obtain ⟨D, hr, h1, h2⟩ := hw
      exact PEqualNP.Outside.L_lib_3106.necessity C leaves w hC hD blocks hnd htf' gaps inside hg hin
        b hb D hr h1 (fun x hd => not_not.1 (fun hs => h2 x hd ((hF x).2 hs)))
    · rw [wt] at hw
      exact PEqualNP.Outside.L_lib_3106.necessity C leaves w hC hD blocks hnd htf' gaps inside hg hin
        b hb target hw (fun x hx => hx) hTS
  · intro hbud
    obtain ⟨gaps, hg, _, hr⟩ := hlast hbud
    exact ⟨gaps, block, hg, fun j _ => rfl, hr⟩
