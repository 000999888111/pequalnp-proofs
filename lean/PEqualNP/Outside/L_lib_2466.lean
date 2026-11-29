import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2466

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

abbrev HBank (n : Nat) := {s : Finset (Fin (2*n)) // s.card = n}

def hcompl {n : Nat} (X : HBank n) : HBank n :=
  ⟨X.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, X.property]; omega⟩

@[simp] theorem hcompl_val {n : Nat} (X : HBank n) : (hcompl X).val = X.valᶜ := rfl

@[simp] theorem hcompl_hcompl {n : Nat} (X : HBank n) : hcompl (hcompl X) = X := by
  apply Subtype.ext
  simp

theorem chooseLtBelow {n r : Nat} (hr : r < n) : (2*n).choose r < (2*n).choose n := by
  have cp : 0 < (2*n).choose r := Nat.choose_pos (by omega)
  have h : (2*n).choose r * (r+1) < (2*n).choose (r+1) * (r+1) := by
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) cp
  have hstep : (2*n).choose r < (2*n).choose (r+1) := by
    exact Nat.lt_of_mul_lt_mul_right h
  have mid := Nat.choose_le_middle (r+1) (2*n)
  rw [show 2*n/2 = n by omega] at mid
  exact hstep.trans_le mid

theorem chooseLtOff {n r : Nat} (hr : r ≤ 2*n) (h : r ≠ n) : (2*n).choose r < (2*n).choose n := by
  by_cases lt : r < n
  · exact chooseLtBelow lt
  · rw [← Nat.choose_symm hr]
    exact chooseLtBelow (by omega)

theorem middleLayer {n : Nat} (family : Finset (Finset (Fin (2*n))))
    (anti : IsAntichain (· ⊆ ·) (family : Set (Finset (Fin (2*n)))))
    (size : family.card = (2*n).choose n) (s : Finset (Fin (2*n))) (hs : s ∈ family) : s.card = n := by
  classical
  by_contra off
  have midPos : (0 : ℚ) < (2*n).choose n := by exact_mod_cast Nat.choose_pos (show n ≤ 2*n by omega)
  have sizeBound (a : Finset (Fin (2*n))) : a.card ≤ 2*n := by simpa using a.card_le_univ
  have pos (a : Finset (Fin (2*n))) : (0 : ℚ) < (2*n).choose a.card := by
    exact_mod_cast Nat.choose_pos (sizeBound a)
  have comparison (a : Finset (Fin (2*n))) : (2*n).choose a.card ≤ (2*n).choose n := by
    simpa [show 2*n/2=n by omega] using Nat.choose_le_middle a.card (2*n)
  have lt : (∑ _a ∈ family, (((2*n).choose n : Nat) : ℚ)⁻¹) <
      ∑ a ∈ family, (((2*n).choose a.card : Nat) : ℚ)⁻¹ := by
    apply Finset.sum_lt_sum
    · intro a _
      apply (inv_le_inv₀ midPos (pos a)).2
      exact_mod_cast comparison a
    · refine ⟨s,hs,(inv_lt_inv₀ midPos (pos s)).2 ?_⟩
      exact_mod_cast chooseLtOff (sizeBound s) off
  have lym : (∑ a ∈ family, (((2*n).choose a.card : Nat) : ℚ)⁻¹) ≤ 1 := by
    simpa using (Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) anti)
  have eq : (∑ _a ∈ family, (((2*n).choose n : Nat) : ℚ)⁻¹) = 1 := by
    simp [size, nsmul_eq_mul, ne_of_gt midPos]
  linarith

theorem reflectBankOrder {n : Nat} (A B : HBank n → Finset (Fin (2*n)))
    (pair : ∀ X Y : HBank n, (∃ j, j ∈ X.val ∧ j ∈ Y.val) ↔ ∃ j, j ∈ A X ∧ j ∈ B Y)
    {X Z : HBank n} (inc : A X ⊆ A Z) : X=Z := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le _ (le_of_eq (Z.property.trans X.property.symm))
  intro j hj
  by_contra bad
  obtain ⟨u,hu,hb⟩ := (pair X (hcompl Z)).mp ⟨j,hj,Finset.mem_compl.mpr bad⟩
  obtain ⟨v,hv,hc⟩ := (pair Z (hcompl Z)).mpr ⟨u,inc hu,hb⟩
  exact (Finset.mem_compl.mp hc) hv

theorem bankImageCard {n : Nat} (A B : HBank n → Finset (Fin (2*n)))
    (pair : ∀ X Y : HBank n, (∃ j, j ∈ X.val ∧ j ∈ Y.val) ↔ ∃ j, j ∈ A X ∧ j ∈ B Y) :
    Function.Injective A ∧ ∀ X, (A X).card=n := by
  classical
  have inj : Function.Injective A := fun _ _ eq => reflectBankOrder A B pair (le_of_eq eq)
  let family := Finset.univ.image A
  have size : family.card=(2*n).choose n := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    exact (Fintype.card_finset_len n).trans (by rw [Fintype.card_fin])
  have anti : IsAntichain (· ⊆ ·) (family : Set (Finset (Fin (2*n)))) :=  by
    intro s hs t ht ne inc
    obtain ⟨X,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨Z,_,rfl⟩ := Finset.mem_image.mp ht
    exact ne (congrArg A (reflectBankOrder A B pair inc))
  exact ⟨inj,fun X => middleLayer family anti size (A X) (Finset.mem_image_of_mem A (Finset.mem_univ X))⟩

theorem basePerm {n : Nat} (A B : HBank n → Finset (Fin (2*n)))
    (pair : ∀ X Y : HBank n, (∃ j, j ∈ X.val ∧ j ∈ Y.val) ↔ ∃ j, j ∈ A X ∧ j ∈ B Y) :
    ∃ f : HBank n ≃ HBank n, (∀ X, A X = (f X).val) ∧ ∀ Y, B Y = (f (hcompl Y)).valᶜ := by
  classical
  obtain ⟨inj,sz⟩ := bankImageCard A B pair
  have sym (X Y : HBank n) : (∃ j, j ∈ X.val ∧ j ∈ Y.val) ↔ ∃ j, j ∈ B X ∧ j ∈ A Y := by
    simpa only [and_comm] using pair Y X
  have szB := (bankImageCard B A sym).2
  let lift (X : HBank n) : HBank n := ⟨A X,sz X⟩
  have liftInj : Function.Injective lift := fun _ _ eq => inj (congrArg Subtype.val eq)
  let f := Equiv.ofBijective lift (Finite.injective_iff_bijective.mp liftInj)
  refine ⟨f, fun _ => rfl, ?_⟩
  intro Y
  apply Finset.eq_of_subset_of_card_le
  · intro j hb
    apply Finset.mem_compl.mpr
    intro ha
    obtain ⟨v,vc,vy⟩ := (pair (hcompl Y) Y).mpr ⟨j,ha,hb⟩
    exact (Finset.mem_compl.mp vc) vy
  · rw [Finset.card_compl, Fintype.card_fin, (f (hcompl Y)).property, szB]
    omega

theorem bankAvoid {n : Nat} (x : Fin (2*n)) : ∃ X : HBank n, x ∉ X.val := by
  have bound : n ≤ (Finset.univ.erase x).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, sub, card⟩ := Finset.exists_subset_card_eq bound
  exact ⟨⟨s,card⟩, fun hx => Finset.notMem_erase x _ (sub hx)⟩

theorem bankSeparate {n : Nat} (hn : 0 < n) {x y : Fin (2*n)} (ne : x ≠ y) :
    ∃ X : HBank n, x ∈ X.val ∧ y ∉ X.val := by
  have low : ({x} : Finset _).card ≤ n := by simp; omega
  have high : n ≤ (Finset.univ.erase y).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, sub₁, sub₂, card⟩ := Finset.exists_subsuperset_card_eq
    (show ({x} : Finset _) ⊆ Finset.univ.erase y by simpa using ne) low high
  exact ⟨⟨s,card⟩,sub₁ (Finset.mem_singleton_self x),fun hy => Finset.notMem_erase y _ (sub₂ hy)⟩

theorem bankOneTrace {n : Nat} (hn : 0 < n) {V : Finset (Fin (2*n))} (X : HBank n)
    (disj : ∀ a ∈ X.val, a ∉ V) {j : Fin (2*n)} (hj : j ∈ V) :
    ∃ T : HBank n, T.val ∩ V = {j} := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < X.val.card by rw [X.property]; exact hn)
  have nj : j ∉ X.val := fun mem => disj j mem hj
  have ne : j ∉ X.val.erase a := fun h => nj (Finset.mem_of_mem_erase h)
  let t := insert j (X.val.erase a)
  have sz : t.card = n := by
    dsimp only [t]
    rw [Finset.card_insert_of_notMem ne, Finset.card_erase_of_mem ha, X.property]
    omega
  refine ⟨⟨t,sz⟩,?_⟩
  ext z
  simp only [Finset.mem_inter, Finset.mem_singleton, t, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨h,zv⟩
    exact h.elim id (fun ⟨_,zX⟩ => (disj z zX zv).elim)
  · rintro rfl
    exact ⟨Or.inl rfl,hj⟩

theorem bankEmptyTrace {n : Nat} (f : HBank n ≃ HBank n) (U : HBank n)
    (D : Finset (Fin (2*n)))
    (law : ∀ X Y : HBank n, X.val ∩ U.val ⊆ Y.val ↔ (f X).val ∩ D ⊆ (f Y).val) :
    ∀ z ∈ (f (hcompl U)).val, z ∉ D := by
  intro z hz zd
  obtain ⟨T,miss⟩ := bankAvoid z
  have source : (hcompl U).val ∩ U.val ⊆ (f.symm T).val := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp ha
    exact (Finset.mem_compl.mp h₁ h₂).elim
  have target := (law _ _).mp source (Finset.mem_inter.mpr ⟨hz,zd⟩)
  exact miss (by simpa using target)

theorem bankVisibleAtom {n : Nat} (hn : 0 < n) (f : HBank n ≃ HBank n)
    (U : HBank n) (D : Finset (Fin (2*n)))
    (law : ∀ X Y : HBank n, X.val ∩ U.val ⊆ Y.val ↔ (f X).val ∩ D ⊆ (f Y).val)
    {j : Fin (2*n)} (hj : j ∈ U.val) :
    ∃ y ∈ D, ∀ X : HBank n, y ∈ (f X).val ↔ j ∈ X.val := by
  have srcEmpty : ∀ a ∈ (hcompl U).val, a ∉ U.val := fun _ ha => Finset.mem_compl.mp ha
  have dstEmpty := bankEmptyTrace f U D law
  obtain ⟨T,trace⟩ := bankOneTrace hn (hcompl U) srcEmpty hj
  have tj : j ∈ T.val ∩ U.val := trace.symm ▸ Finset.mem_singleton_self j
  have fails : ¬ T.val ∩ U.val ⊆ (hcompl U).val :=
    fun h => srcEmpty j (h tj) hj
  obtain ⟨y, yt, minus⟩ := Finset.not_subset.mp (fun h => fails ((law T (hcompl U)).mpr h))
  obtain ⟨yt,yd⟩ := Finset.mem_inter.mp yt
  obtain ⟨P,one⟩ := bankOneTrace hn (f (hcompl U)) dstEmpty yd
  let S := f.symm P
  have fs : f S = P := f.apply_symm_apply P
  have sj : j ∈ S.val ∩ U.val := by
    have bad : ¬ S.val ∩ U.val ⊆ (hcompl U).val := by
      intro h
      have sub := (law S (hcompl U)).mp h
      rw [fs,one] at sub
      exact minus (sub (Finset.mem_singleton_self y))
    obtain ⟨a,ha,_⟩ := Finset.not_subset.mp bad
    have sub : S.val ∩ U.val ⊆ T.val := (law S T).mpr (by simpa [fs,one] using yt)
    have aa : a ∈ T.val ∩ U.val := Finset.mem_inter.mpr ⟨sub ha,(Finset.mem_inter.mp ha).2⟩
    have aj : a=j := Finset.mem_singleton.mp (trace ▸ aa)
    exact aj ▸ ha
  refine ⟨y,yd,fun X => ⟨?_,?_⟩⟩
  · intro yx
    exact ((law S X).mpr (by simpa [fs,one] using yx)) sj
  · intro jx
    exact ((law T X).mp (by simpa [trace] using jx)) (Finset.mem_inter.mpr ⟨yt,yd⟩)

theorem equalBanksOffOne {α : Type} [DecidableEq α] {s t e : Finset α}
    (sz : s.card = t.card) (small : e.card ≤ 1) (agree : ∀ x ∉ e, x ∈ s ↔ x ∈ t) : s = t := by
  by_contra ne
  have no₁ : ¬s ⊆ t := fun sub => ne (Finset.eq_of_subset_of_card_le sub sz.ge)
  have no₂ : ¬t ⊆ s := fun sub => ne (Finset.eq_of_subset_of_card_le sub sz.le).symm
  obtain ⟨a,as',at'⟩ := Finset.not_subset.mp no₁
  obtain ⟨b,bt,bs⟩ := Finset.not_subset.mp no₂
  have ae : a ∈ e := by by_contra h; exact at' ((agree a h).mp as')
  have be : b ∈ e := by by_contra h; exact bs ((agree b h).mpr bt)
  exact bs ((Finset.card_le_one.mp small a ae b be) ▸ as')

open scoped Classical in
theorem orbitRigidity {n : Nat} (hn : 0 < n) {κ : Type} (f : HBank n ≃ HBank n)
    (U : κ → HBank n) (D : κ → Finset (Fin (2*n)))
    (law : ∀ r (X Y : HBank n), X.val ∩ (U r).val ⊆ Y.val ↔ (f X).val ∩ D r ⊆ (f Y).val)
    (small : (Finset.univ.filter fun j : Fin (2*n) => ∀ r, j ∉ (U r).val).card ≤ 1) :
    ∃ π : Equiv.Perm (Fin (2*n)),
      (∀ (X : HBank n) j, π j ∈ (f X).val ↔ j ∈ X.val) ∧
      (∀ r j, π j ∈ D r ↔ j ∈ (U r).val) := by
  classical
  let vis (x : Fin (2*n)) := ∃ r, x ∈ (U r).val
  have visible (x : {z // vis z}) : ∃ y : Fin (2*n),
      ∀ X : HBank n, y ∈ (f X).val ↔ x.val ∈ X.val := by
    obtain ⟨r,hr⟩ := x.property
    obtain ⟨y,_,prop⟩ := bankVisibleAtom hn f (U r) (D r) (law r) hr
    exact ⟨y,prop⟩
  choose g hg using visible
  have inj : Function.Injective g := by
    intro a b same
    apply Subtype.ext
    by_contra ne
    obtain ⟨X,ha,hb⟩ := bankSeparate hn ne
    exact hb ((hg b X).mp (same ▸ (hg a X).mpr ha))
  obtain ⟨π,ext⟩ := Equiv.Perm.exists_extending_pair (fun x : {z // vis z} => x.val) g
    Subtype.val_injective inj
  have coord (X : HBank n) (j : Fin (2*n)) : π j ∈ (f X).val ↔ j ∈ X.val := by
    let E := Finset.univ.filter fun x : Fin (2*n) => ∀ r, x ∉ (U r).val
    let T := (f X).val.map π.symm.toEmbedding
    have size : X.val.card = T.card := by simp [T,X.property,(f X).property]
    have agree (z : Fin (2*n)) (hz : z ∉ E) : z ∈ X.val ↔ z ∈ T := by
      have vz : vis z := by simpa [E,vis] using hz
      have eq := ext ⟨z,vz⟩
      change π z = g ⟨z,vz⟩ at eq
      simpa only [T, Finset.mem_map_equiv, Equiv.symm_symm, eq] using (hg ⟨z,vz⟩ X).symm
    have same := equalBanksOffOne size (show E.card ≤ 1 from small) agree
    have mem : j ∈ T ↔ j ∈ X.val := by rw [same]
    simpa only [T, Finset.mem_map_equiv, Equiv.symm_symm] using mem
  refine ⟨π,coord,?_⟩
  intro r j
  constructor
  · intro yes
    by_contra no
    have cj : j ∈ (hcompl (U r)).val := Finset.mem_compl.mpr no
    exact bankEmptyTrace f (U r) (D r) (law r) _ ((coord _ _).mpr cj) yes
  · intro yes
    obtain ⟨y,yd,prop⟩ := bankVisibleAtom hn f (U r) (D r) (law r) yes
    have eq : y = π j := by
      by_contra neq
      obtain ⟨Y,hy,hnπ⟩ := bankSeparate hn neq
      let X := f.symm Y
      have rel := (prop X).trans (coord X j).symm
      rw [show f X = Y from f.apply_symm_apply Y] at rel
      exact hnπ (rel.mp hy)
    exact eq ▸ yd

theorem nrigDifference {n : Nat} (X Y : HBank n) :
    (∃ j, j ∈ X.val ∧ j ∉ Y.val) ↔ X ≠ Y := by
  classical
  constructor
  · rintro ⟨j,hj,hn⟩ rfl
    exact hn hj
  · intro h
    by_contra empty
    apply h
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      by_contra hn
      exact empty ⟨j,hj,hn⟩
    · exact Y.property.trans_le (le_of_eq X.property.symm)

def nrigReplace {n : Nat} (X : HBank n) (u c : Fin (2*n))
    (hu : u ∉ X.val) (hc : c ∈ X.val) : HBank n :=
  ⟨insert u (X.val.erase c), by
    have h : u ∉ X.val.erase c := fun mem => hu (Finset.mem_of_mem_erase mem)
    rw [Finset.card_insert_of_notMem h, Finset.card_erase_of_mem hc]
    have hpos := Finset.card_pos.mpr ⟨c,hc⟩
    have hcard := X.property
    omega⟩

theorem nrigTwoHidden {n : Nat} {Q : Type*} (U : Q → HBank n) (q₀ : Q)
    (a b : Fin (2*n)) (distinct : a ≠ b)
    (ha : ∀ q, a ∉ (U q).val) (hb : ∀ q, b ∉ (U q).val) :
    ∃ (A B : HBank n → Finset (Fin (2*n))) (C : Q → Finset (Fin (2*n))),
      (∀ X Y, (∃ j, j ∈ X.val ∧ j ∈ Y.val) ↔ ∃ j, j ∈ A X ∧ j ∈ B Y) ∧
      (∀ X Y q, (∃ j, j ∈ X.val ∧ j ∈ Y.val ∧ j ∈ (U q).val) ↔
        ∃ j, j ∈ A X ∧ j ∈ B Y ∧ j ∈ C q) ∧
      ¬ ∃ π : Equiv.Perm (Fin (2*n)), ∀ X j, π j ∈ A X ↔ j ∈ X.val := by
  classical
  have pa : a ∈ (hcompl (U q₀)).val := by simpa [hcompl] using ha q₀
  have pb : b ∈ (hcompl (U q₀)).val := by simpa [hcompl] using hb q₀
  have hlarge := Finset.one_lt_card_iff.mpr ⟨a,b,pa,pb,distinct⟩
  rw [(hcompl (U q₀)).property, ← (U q₀).property] at hlarge
  obtain ⟨c,d,hc,hd,cd⟩ := Finset.one_lt_card_iff.mp hlarge
  let S := nrigReplace (U q₀) a c (ha q₀) hc
  let T := nrigReplace (U q₀) b c (hb q₀) hc
  let D := nrigReplace (U q₀) a d (ha q₀) hd
  have asmem : a ∈ S.val := Finset.mem_insert_self _ _
  have ad : a ∈ D.val := Finset.mem_insert_self _ _
  have atn : a ∉ T.val := by simp [T,nrigReplace,distinct,ha q₀]
  have bd : b ∉ D.val := by simp [D,nrigReplace,distinct.symm,hb q₀]
  have ac : c ≠ a := fun eq => ha q₀ (eq ▸ hc)
  have cs : c ∉ S.val := by simp [S,nrigReplace,ac]
  have cdm : c ∈ D.val := by simp [D,nrigReplace,cd,hc]
  have ds : D ≠ S := fun eq => cs (eq ▸ cdm)
  have dt : D ≠ T := fun eq => atn (eq ▸ ad)
  let f : Equiv.Perm (HBank n) := Equiv.swap S T
  have fs : f S = T := Equiv.swap_apply_left _ _
  have ft : f T = S := Equiv.swap_apply_right _ _
  have fd : f D = D := Equiv.swap_apply_of_ne_of_ne ds dt
  let A (X : HBank n) := (f X).val
  let B (Y : HBank n) := (f (hcompl Y)).valᶜ
  refine ⟨A,B,fun q => (U q).val, ?_,?_,?_⟩
  · intro X Y
    have l := nrigDifference X (hcompl Y)
    have r := nrigDifference (f X) (f (hcompl Y))
    simpa [A,B,hcompl] using l.trans (f.injective.ne_iff.symm.trans r.symm)
  · have trace (q : Q) (j : Fin (2*n)) (visible : j ∈ (U q).val) (X : HBank n) :
        j ∈ (f X).val ↔ j ∈ X.val := by
      have ja : j ≠ a := fun e => ha q (e ▸ visible)
      have jb : j ≠ b := fun e => hb q (e ▸ visible)
      by_cases e : X = S
      · subst X
        rw [fs]
        simp [S,T,nrigReplace,ja,jb]
      by_cases e' : X = T
      · subst X
        rw [ft]
        simp [S,T,nrigReplace,ja,jb]
      · rw [show f X = X from Equiv.swap_apply_of_ne_of_ne e e']
    intro X Y q
    constructor
    · rintro ⟨j,hx,hy,hq⟩
      refine ⟨j,(trace q j hq X).mpr hx,Finset.mem_compl.mpr ?_,hq⟩
      intro bad
      have h := (trace q j hq (hcompl Y)).mp bad
      exact (Finset.mem_compl.mp h) hy
    · rintro ⟨j,hx,hy,hq⟩
      refine ⟨j,(trace q j hq X).mp hx,?_,hq⟩
      by_contra bad
      exact (Finset.mem_compl.mp hy) ((trace q j hq (hcompl Y)).mpr (Finset.mem_compl.mpr bad))
  · rintro ⟨π,good⟩
    have onS := (good S a).mpr asmem
    have offT : π a ∉ A T := fun h => atn ((good T a).mp h)
    change π a ∈ (f S).val at onS
    change π a ∉ (f T).val at offT
    rw [fs] at onS
    rw [ft] at offT
    have dest : π a = b := (Finset.mem_insert.mp onS).resolve_right
      (fun mem => offT (Finset.mem_insert_of_mem mem))
    have onD := (good D a).mpr ad
    change π a ∈ (f D).val at onD
    rw [fd,dest] at onD
    exact bd onD

theorem bankSubsetAbsence {α : Type*} [DecidableEq α] (X Y V : Finset α) :
    X ∩ V ⊆ Y ↔ ¬∃ j, j ∈ X ∧ j ∉ Y ∧ j ∈ V := by
  constructor
  · rintro h ⟨j,hx,hy,hv⟩
    exact hy (h (Finset.mem_inter.mpr ⟨hx,hv⟩))
  · intro h j hj
    by_contra miss
    exact h ⟨j,(Finset.mem_inter.mp hj).1,miss,(Finset.mem_inter.mp hj).2⟩

open scoped Classical in
theorem representationIff {n : Nat} (hn : 0 < n) {Q : Type} (U : Q → HBank n) (q₀ : Q) :
    (∀ (A B : HBank n → Finset (Fin (2*n))) (C : Q → Finset (Fin (2*n))),
      ((∀ X Y, (∃ j, j ∈ X.val ∧ j ∈ Y.val) ↔ ∃ j, j ∈ A X ∧ j ∈ B Y) ∧
       (∀ X Y q, (∃ j, j ∈ X.val ∧ j ∈ Y.val ∧ j ∈ (U q).val) ↔
         ∃ j, j ∈ A X ∧ j ∈ B Y ∧ j ∈ C q)) →
      ∃ π : Equiv.Perm (Fin (2*n)),
        (∀ X j, π j ∈ A X ↔ j ∈ X.val) ∧
        (∀ Y j, π j ∈ B Y ↔ j ∈ Y.val) ∧
        (∀ q j, π j ∈ C q ↔ j ∈ (U q).val)) ↔
      (Finset.univ.filter fun j : Fin (2*n) => ∀ q, j ∉ (U q).val).card ≤ 1 := by
  classical
  constructor
  · intro rigid
    by_contra tooMany
    have many : 1 < (Finset.univ.filter fun j : Fin (2*n) => ∀ q, j ∉ (U q).val).card :=
      Nat.lt_of_not_ge tooMany
    obtain ⟨a,b,ha,hb,distinct⟩ := Finset.one_lt_card_iff.mp many
    obtain ⟨A,B,C,pair,triple,obstruction⟩ := nrigTwoHidden U q₀ a b distinct
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    obtain ⟨π,inc,_,_⟩ := rigid A B C ⟨pair,triple⟩
    exact obstruction ⟨π,inc⟩
  · rintro small A B C ⟨pair,triple⟩
    obtain ⟨f,ae,be⟩ := basePerm A B pair
    have law (q : Q) (X Y : HBank n) :
        X.val ∩ (U q).val ⊆ Y.val ↔ (f X).val ∩ C q ⊆ (f Y).val := by
      rw [bankSubsetAbsence, bankSubsetAbsence]
      apply not_congr
      simpa only [ae, be, hcompl_hcompl, hcompl_val, Finset.mem_compl] using triple X (hcompl Y) q
    obtain ⟨π,coord,ctx⟩ := orbitRigidity hn f U C law small
    refine ⟨π, fun X j => ?_, fun Y j => ?_, ctx⟩
    · rw [ae]
      exact coord X j
    · rw [be, Finset.mem_compl]
      simpa only [hcompl_val,Finset.mem_compl,not_not] using not_congr (coord (hcompl Y) j)

abbrev BankCtx {n : Nat} (F : Finset (HBank n)) := {R : HBank n // R ∈ F}

noncomputable def bankName (k : Nat) (S : HBank (k+1)) (i : Nat) : Nat :=
  (S.val.orderEmbOfFin S.property (Fin.ofNat (k+1) i)).val

theorem nameBound (k : Nat) (S : HBank (k+1)) (i : Nat) : bankName k S i < 2*(k+1) :=
  (S.val.orderEmbOfFin S.property (Fin.ofNat (k+1) i)).isLt

theorem avoidBank (k : Nat) (S : HBank (k+1)) (x : Fin (2*(k+1))) :
    (∀ i < k+1, x.val ≠ bankName k S i) ↔ x ∉ S.val := by
  constructor
  · intro avoid mem
    obtain ⟨i,hi⟩ : ∃ i, S.val.orderEmbOfFin S.property i = x :=
      (S.val.range_orderEmbOfFin S.property).ge mem
    have e : Fin.ofNat (k+1) i.val = i := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.isLt
    apply avoid i.val i.isLt
    simp only [bankName,e,hi]
  · intro out i _ same
    have eq : x = S.val.orderEmbOfFin S.property (Fin.ofNat (k+1) i) := Fin.ext same
    exact out (eq ▸ S.val.orderEmbOfFin_mem S.property _)

noncomputable def twoNames (k : Nat) (S T : HBank (k+1)) (i : Nat) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  if i < k+1 then bankName k S i else bankName k T (i-(k+1))

noncomputable def threeNames (k : Nat) (S T R : HBank (k+1)) (i : Nat) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  if i < k+1 then bankName k S i else if i < 2*(k+1) then bankName k T (i-(k+1))
  else bankName k R (i-2*(k+1))

theorem twoNamesFit (k : Nat) (S T : HBank (k+1)) :
    actualFits k (2*(k+1)) (twoNames k S T) ↔
      ∃ x : Fin (2*(k+1)), x ∉ S.val ∧ x ∉ T.val := by
  rw [actualFits_iff k _ (by omega) _ (by intro i _; unfold twoNames; split <;> apply nameBound)]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,(avoidBank k S x).mp ?_,(avoidBank k T x).mp ?_⟩
    · intro i hi
      simpa [twoNames,hi] using h i (by omega)
    · intro i hi
      have fall : ¬ k+1+i < k+1 := by omega
      simpa [twoNames,fall] using h (k+1+i) (by omega)
  · rintro ⟨x,hS,hT⟩
    refine ⟨x,?_⟩
    intro i hi
    by_cases h : i < k+1
    · simpa [twoNames,h] using (avoidBank k S x).mpr hS i h
    · simpa [twoNames,h] using (avoidBank k T x).mpr hT (i-(k+1)) (by omega)

theorem threeNamesFit (k : Nat) (S T R : HBank (k+1)) :
    actualFits k (3*(k+1)) (threeNames k S T R) ↔
      ∃ x : Fin (2*(k+1)), x ∉ S.val ∧ x ∉ T.val ∧ x ∉ R.val := by
  rw [actualFits_iff k _ (by omega) _ (by
    intro i _
    unfold threeNames
    split
    · apply nameBound
    · split <;> apply nameBound)]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,(avoidBank k S x).mp ?_,(avoidBank k T x).mp ?_,(avoidBank k R x).mp ?_⟩
    · intro i hi
      simpa [threeNames,hi] using h i (by omega)
    · intro i hi
      have fall : ¬ k+1+i < k+1 := by omega
      have keep : k+1+i < 2*(k+1) := by omega
      simpa [threeNames,fall,keep] using h (k+1+i) (by omega)
    · intro i hi
      have fall : ¬ 2*(k+1)+i < k+1 := by omega
      have fall' : ¬ 2*(k+1)+i < 2*(k+1) := by omega
      simpa [threeNames,fall,fall'] using h (2*(k+1)+i) (by omega)
  · rintro ⟨x,hS,hT,hR⟩
    refine ⟨x,?_⟩
    intro i hi
    by_cases h : i < k+1
    · simpa [threeNames,h] using (avoidBank k S x).mpr hS i h
    by_cases h' : i < 2*(k+1)
    · simpa [threeNames,h,h'] using (avoidBank k T x).mpr hT (i-(k+1)) (by omega)
    · simpa [threeNames,h,h'] using (avoidBank k R x).mpr hR (i-2*(k+1)) (by omega)

def recordedSets (k : Nat) (F : Finset (HBank (k+1))) : Prop :=
  ∀ (A B : HBank (k+1) → Finset (Fin (2*(k+1)))) (C : BankCtx F → Finset (Fin (2*(k+1)))),
    ((∀ S T, actualFits k (2*(k+1)) (twoNames k S T) ↔ ∃ j, j ∈ A S ∧ j ∈ B T) ∧
     (∀ S T (R : BankCtx F), actualFits k (3*(k+1)) (threeNames k S T R.val) ↔
       ∃ j, j ∈ A S ∧ j ∈ B T ∧ j ∈ C R)) →
    ∃ π : Equiv.Perm (Fin (2*(k+1))), (∀ S j, π j ∈ A S ↔ j ∉ S.val) ∧
      (∀ T j, π j ∈ B T ↔ j ∉ T.val) ∧ (∀ R j, π j ∈ C R ↔ j ∉ R.val.val)

theorem recordedIff (k : Nat) (F : Finset (HBank (k+1))) (hF : F.Nonempty) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable;
     recordedSets k F ↔ (Finset.univ.filter (fun j : Fin (2*(k+1)) => ∀ R ∈ F, j ∈ R.val)).card ≤ 1) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  obtain ⟨s,hs⟩ := hF
  let U (q : BankCtx F) := hcompl q.val
  have rep := representationIff (n := k+1) (Nat.succ_pos k) U ⟨s,hs⟩
  have shared : Finset.univ.filter (fun j : Fin (2*(k+1)) => ∀ q : BankCtx F, j ∉ (U q).val) =
      Finset.univ.filter (fun j : Fin (2*(k+1)) => ∀ R ∈ F, j ∈ R.val) := by
    ext j
    simp [U,BankCtx]
  rw [← shared]
  refine Iff.trans ?_ rep
  constructor
  · intro h A B C checks
    obtain ⟨π,pa,pb,pc⟩ := h (fun S => A (hcompl S)) (fun T => B (hcompl T)) C (by
      constructor
      · intro S T
        simpa only [twoNamesFit,hcompl_val,Finset.mem_compl] using checks.1 (hcompl S) (hcompl T)
      · intro S T R
        simpa only [threeNamesFit,U,hcompl_val,Finset.mem_compl] using checks.2 (hcompl S) (hcompl T) R)
    refine ⟨π,?_,?_,?_⟩
    · intro X j
      simpa using pa (hcompl X) j
    · intro Y j
      simpa using pb (hcompl Y) j
    · intro q j
      simpa [U] using pc q j
  · intro h A B C checks
    obtain ⟨π,pa,pb,pc⟩ := h (fun X => A (hcompl X)) (fun Y => B (hcompl Y)) C (by
      constructor
      · intro X Y
        simpa only [twoNamesFit,hcompl_val,Finset.mem_compl,not_not] using checks.1 (hcompl X) (hcompl Y)
      · intro X Y q
        simpa only [threeNamesFit,U,hcompl_val,Finset.mem_compl,not_not] using checks.2 (hcompl X) (hcompl Y) q)
    refine ⟨π,?_,?_,?_⟩
    · intro S j
      simpa using pa (hcompl S) j
    · intro T j
      simpa using pb (hcompl T) j
    · intro R j
      simpa [U] using pc R j

end PEqualNP.Outside.L_lib_2466

theorem PEqualNP.Outside.L_lib_2466 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let Bank := {s : Finset (Fin p) // s.card = n}
  let name := fun (s : Bank) (i : Nat) => (s.val.orderEmbOfFin s.property (Fin.ofNat n i)).val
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
  ∀ F : Finset Bank, F.Nonempty →
    let Context := {s : Bank // s ∈ F}
    let exact := fun (A B : Bank → Finset (Fin p)) (C : Context → Finset (Fin p)) =>
      (∀ S T, fits p (fun i => if i < n then name S i else name T (i-n)) ↔
        ∃ j, j ∈ A S ∧ j ∈ B T) ∧
      (∀ S T (R : Context), fits (3*n) (fun i => if i < n then name S i else
        if i < p then name T (i-n) else name R.val (i-p)) ↔
        ∃ j, j ∈ A S ∧ j ∈ B T ∧ j ∈ C R)
    (∀ A B C, exact A B C →
      ∃ π : Equiv.Perm (Fin p),
        (∀ S j, π j ∈ A S ↔ j ∉ S.val) ∧
        (∀ T j, π j ∈ B T ↔ j ∉ T.val) ∧
        (∀ (R : Context) j, π j ∈ C R ↔ j ∉ R.val.val)) ↔
      (Finset.univ.filter (fun j : Fin p => ∀ R ∈ F, j ∈ R.val)).card ≤ 1) := by
  classical
  dsimp only
  intro k F hF
  exact PEqualNP.Outside.L_lib_2466.recordedIff k F hF
