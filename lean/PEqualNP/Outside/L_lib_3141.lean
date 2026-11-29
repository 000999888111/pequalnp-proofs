import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3141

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

end PEqualNP.Outside.L_lib_3141

namespace PEqualNP.Outside.L_lib_3141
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
    exact h (by simp [ha])
  · intro no
    unfold Function.Surjective at no
    push Not at no
    obtain ⟨t,ht⟩ := no
    exact ⟨t, fun i _ eq => ht (Fin.ofNat (sz k) i) (Fin.ext eq.symm)⟩


namespace Strip

def allowed (n : ℕ) (x : Fin (2 * n) → Fin (2 * n)) : Prop :=
  ∀ i, (x i).val / 2 = i.val / 2

lemma allowed_surjective_iff {n : ℕ} {x : Fin (2 * n) → Fin (2 * n)} (hx : allowed n x) :
    Function.Surjective x ↔ ∀ r : Fin n, x ⟨2 * r.val, by omega⟩ ≠ x ⟨2 * r.val + 1, by omega⟩ := by
  constructor
  · intro hsurj r heq
    obtain ⟨i0, hi0⟩ := hsurj ⟨2 * r.val, by omega⟩
    obtain ⟨i1, hi1⟩ := hsurj ⟨2 * r.val + 1, by omega⟩
    have h0 : i0.val / 2 = r.val := by
      have := hx i0
      rw [hi0] at this
      dsimp at this
      omega
    have h1 : i1.val / 2 = r.val := by
      have := hx i1
      rw [hi1] at this
      dsimp at this
      omega
    have hi0' : i0.val = 2 * r.val ∨ i0.val = 2 * r.val + 1 := by omega
    have hi1' : i1.val = 2 * r.val ∨ i1.val = 2 * r.val + 1 := by omega
    have hi0'' : i0 = ⟨2 * r.val, by omega⟩ ∨ i0 = ⟨2 * r.val + 1, by omega⟩ := by
      rcases hi0' with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hi1'' : i1 = ⟨2 * r.val, by omega⟩ ∨ i1 = ⟨2 * r.val + 1, by omega⟩ := by
      rcases hi1' with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hi0'' with hi0eq | hi0eq <;> rcases hi1'' with hi1eq | hi1eq
    · rw [hi0eq] at hi0; rw [hi1eq] at hi1
      have := congrArg Fin.val (hi0.symm.trans hi1); dsimp at this; omega
    · rw [hi0eq] at hi0; rw [hi1eq] at hi1
      have := congrArg Fin.val (hi0.symm.trans (heq.trans hi1)); dsimp at this; omega
    · rw [hi0eq] at hi0; rw [hi1eq] at hi1
      have := congrArg Fin.val (hi0.symm.trans (heq.symm.trans hi1)); dsimp at this; omega
    · rw [hi0eq] at hi0; rw [hi1eq] at hi1
      have := congrArg Fin.val (hi0.symm.trans hi1); dsimp at this; omega
  · intro hne y
    let r : Fin n := ⟨y.val / 2, by omega⟩
    have ha : (x ⟨2 * r.val, by omega⟩).val / 2 = r.val := by
      have := hx ⟨2 * r.val, by omega⟩; dsimp at this; omega
    have hb : (x ⟨2 * r.val + 1, by omega⟩).val / 2 = r.val := by
      have := hx ⟨2 * r.val + 1, by omega⟩; dsimp at this; omega
    have hne' : (x ⟨2 * r.val, by omega⟩).val ≠ (x ⟨2 * r.val + 1, by omega⟩).val :=
      fun h => hne r (Fin.ext h)
    have hr : y.val / 2 = r.val := rfl
    have hor : (x ⟨2 * r.val, by omega⟩).val = y.val ∨ (x ⟨2 * r.val + 1, by omega⟩).val = y.val := by
      omega
    rcases hor with h | h
    · exact ⟨⟨2 * r.val, by omega⟩, Fin.ext h⟩
    · exact ⟨⟨2 * r.val + 1, by omega⟩, Fin.ext h⟩

lemma take_finRange_succ {m i : ℕ} (hi : i < m) :
    (List.finRange m).take (i + 1) = (List.finRange m).take i ++ [⟨i, hi⟩] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_finRange]; omega
  · intro j hj1 hj2
    simp only [List.length_take, List.length_finRange] at hj1
    by_cases hj : j < i
    · rw [List.getElem_take, List.getElem_finRange,
        List.getElem_append_left (by simp [List.length_take, List.length_finRange]; omega),
        List.getElem_take, List.getElem_finRange]
    · have hji : j = i := by omega
      subst hji
      simp [List.getElem_append_right, List.length_take, List.length_finRange,
        Nat.min_eq_left (Nat.le_of_lt hi)]

def nonrevNext (n : ℕ) (j : Fin (2 * n)) (z : Fin (2 * n)) (s : Fin 3) : Fin 3 :=
  if s = 2 then 2
  else if j.val % 2 = 0 then (if z.val % 2 = 0 then 0 else 1)
  else if s.val = z.val % 2 then 2 else 0

lemma nonrev_prefix (n : ℕ) (x : Fin (2 * n) → Fin (2 * n)) (hx : allowed n x)
    (r : ℕ) (hr : r ≤ n) :
    ((List.finRange (2 * n)).take (2 * r)).foldl (fun s j => nonrevNext n j (x j) s) 0 =
      if ∃ i : ℕ, ∃ hi : i < r, x ⟨2 * i, by omega⟩ = x ⟨2 * i + 1, by omega⟩
      then 2 else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr0 : r ≤ n := by omega
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
      take_finRange_succ (by omega : 2 * r + 1 < 2 * n),
      take_finRange_succ (by omega : 2 * r < 2 * n),
      List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil, ih hr0]
    by_cases hprev : ∃ i : ℕ, ∃ hi : i < r, x ⟨2 * i, by omega⟩ = x ⟨2 * i + 1, by omega⟩
    · have hnext : ∃ i : ℕ, ∃ hi : i < r + 1, x ⟨2 * i, by omega⟩ = x ⟨2 * i + 1, by omega⟩ := by
        obtain ⟨i, hi, heq⟩ := hprev
        exact ⟨i, by omega, heq⟩
      simp only [hprev, hnext, ↓reduceIte, nonrevNext]
    · have ha : (x ⟨2 * r, by omega⟩).val / 2 = r := by
        have := hx ⟨2 * r, by omega⟩; dsimp at this; omega
      have hb : (x ⟨2 * r + 1, by omega⟩).val / 2 = r := by
        have := hx ⟨2 * r + 1, by omega⟩; dsimp at this; omega
      have heq_iff : (x ⟨2 * r, by omega⟩).val % 2 = (x ⟨2 * r + 1, by omega⟩).val % 2 ↔
          x ⟨2 * r, by omega⟩ = x ⟨2 * r + 1, by omega⟩ := by
        constructor
        · intro h; apply Fin.ext; omega
        · intro h; simp [h]
      have hcur : (∃ i : ℕ, ∃ hi : i < r + 1, x ⟨2 * i, by omega⟩ = x ⟨2 * i + 1, by omega⟩) ↔
          x ⟨2 * r, by omega⟩ = x ⟨2 * r + 1, by omega⟩ := by
        constructor
        · rintro ⟨i, hi, heq⟩
          by_cases hir : i < r
          · exact False.elim (hprev ⟨i, hir, heq⟩)
          · have : i = r := by omega
            subst this; exact heq
        · intro heq; exact ⟨r, by omega, heq⟩
      have hprev_ite : (if ∃ i : ℕ, ∃ hi : i < r, x ⟨2 * i, by omega⟩ = x ⟨2 * i + 1, by omega⟩ then (2 : Fin 3) else 0) = 0 := by
        split_ifs <;> first | rfl | contradiction
      rw [hprev_ite]
      have hmod1 : ¬ (⟨2 * r + 1, by omega⟩ : Fin (2 * n)).val % 2 = 0 := by dsimp; omega
      by_cases hu : (x ⟨2 * r, by omega⟩).val % 2 = 0
      · have hs1 : nonrevNext n ⟨2 * r, by omega⟩ (x ⟨2 * r, by omega⟩) 0 = 0 := by
          simp [nonrevNext, hu]
        rw [hs1]
        by_cases hv : (x ⟨2 * r + 1, by omega⟩).val % 2 = 0
        · have hs2 : nonrevNext n ⟨2 * r + 1, by omega⟩ (x ⟨2 * r + 1, by omega⟩) 0 = 2 := by
            simp [nonrevNext, hv]
          have heq : x ⟨2 * r, by omega⟩ = x ⟨2 * r + 1, by omega⟩ := heq_iff.1 (by omega)
          have hcur' := hcur.2 heq
          rw [hs2]
          split_ifs <;> rfl
        · have hv0 : ¬ (0 : ℕ) = (x ⟨2 * r + 1, by omega⟩).val % 2 := by omega
          have hs2 : nonrevNext n ⟨2 * r + 1, by omega⟩ (x ⟨2 * r + 1, by omega⟩) 0 = 0 := by
            simp [nonrevNext, hv0]
          have hne : x ⟨2 * r, by omega⟩ ≠ x ⟨2 * r + 1, by omega⟩ :=
            fun h => hv (by rw [← heq_iff.2 h]; exact hu)
          have hcur' : ¬ ∃ i : ℕ, ∃ hi : i < r + 1, x ⟨2 * i, by omega⟩ = x ⟨2 * i + 1, by omega⟩ :=
            fun h => hne (hcur.1 h)
          rw [hs2]
          split_ifs <;> [contradiction; rfl]
      · have hu1 : (x ⟨2 * r, by omega⟩).val % 2 = 1 := by omega
        have hs1 : nonrevNext n ⟨2 * r, by omega⟩ (x ⟨2 * r, by omega⟩) 0 = 1 := by
          simp [nonrevNext, hu]
        rw [hs1]
        by_cases hv : (x ⟨2 * r + 1, by omega⟩).val % 2 = 1
        · have hs2 : nonrevNext n ⟨2 * r + 1, by omega⟩ (x ⟨2 * r + 1, by omega⟩) 1 = 2 := by
            simp [nonrevNext, hv]
          have heq : x ⟨2 * r, by omega⟩ = x ⟨2 * r + 1, by omega⟩ := heq_iff.1 (by omega)
          have hcur' := hcur.2 heq
          rw [hs2]
          split_ifs <;> rfl
        · have hv1 : ¬ (1 : ℕ) = (x ⟨2 * r + 1, by omega⟩).val % 2 := by omega
          have hs2 : nonrevNext n ⟨2 * r + 1, by omega⟩ (x ⟨2 * r + 1, by omega⟩) 1 = 0 := by
            simp [nonrevNext, hv1]
          have hne : x ⟨2 * r, by omega⟩ ≠ x ⟨2 * r + 1, by omega⟩ :=
            fun h => hv (by rw [← heq_iff.2 h]; exact hu1)
          have hcur' : ¬ ∃ i : ℕ, ∃ hi : i < r + 1, x ⟨2 * i, by omega⟩ = x ⟨2 * i + 1, by omega⟩ :=
            fun h => hne (hcur.1 h)
          rw [hs2]
          split_ifs <;> [contradiction; rfl]

lemma nonrev_decides (n : ℕ) :
    ∃ (pos : Fin (2 * n) → Fin (2 * n)) (start : Fin 3)
      (next : Fin (2 * n) → Fin (2 * n) → Fin 3 → Fin 3) (accept : Fin 3 → Prop),
      (false = true → ∀ j z, Function.Bijective (next j z)) ∧
      ∀ x, allowed n x → (¬ Function.Surjective x ↔ accept ((List.finRange (2 * n)).foldl
        (fun s j => next j (x (pos j)) s) start)) := by
  refine ⟨fun j => j, 0, nonrevNext n, fun s => s = 2, fun h => Bool.noConfusion h, ?_⟩
  intro x hx
  have hpref := nonrev_prefix n x hx n le_rfl
  rw [List.take_of_length_le (by simp)] at hpref
  rw [hpref, allowed_surjective_iff hx]
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨r, hr⟩ := hnot
    have h1 : ∃ i : ℕ, ∃ hi : i < n, x ⟨2 * i, by omega⟩ = x ⟨2 * i + 1, by omega⟩ :=
      ⟨r.val, r.isLt, hr⟩
    simp [h1]
  · intro haccept hall
    by_cases h1 : ∃ i : ℕ, ∃ hi : i < n, x ⟨2 * i, by omega⟩ = x ⟨2 * i + 1, by omega⟩
    · obtain ⟨i, hi, heq⟩ := h1
      exact hall ⟨i, hi⟩ heq
    · simp [h1] at haccept

def toZ (s : Fin 3) : ZMod 3 := (s.val : ZMod 3)
def ofZ (z : ZMod 3) : Fin 3 := ⟨z.val, ZMod.val_lt z⟩

lemma ofZ_toZ (s : Fin 3) : ofZ (toZ s) = s := by fin_cases s <;> rfl
lemma toZ_ofZ (z : ZMod 3) : toZ (ofZ z) = z := by fin_cases z <;> rfl
lemma toZ_inj {a b : Fin 3} (h : toZ a = toZ b) : a = b := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim (by revert h; decide)

lemma map_finRange_get {α : Type*} (L : List α) :
    (List.finRange L.length).map L.get = L := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

def aff (flip : Bool) (c : ZMod 3) (s : ZMod 3) : ZMod 3 :=
  if flip then -(s + c) else s + c

lemma aff_bijective (flip : Bool) (c : ZMod 3) : Function.Bijective (aff flip c) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun t => (if flip then -t else t) - c, ?_, ?_⟩
  · intro s; cases flip <;> simp [aff]
  · intro t; cases flip <;> simp [aff]

def pairSteps (n r : ℕ) (hr : r < n) (c : ZMod 3) :
    List (Fin (2 * n) × (Fin (2 * n) → ZMod 3 → ZMod 3)) :=
  [ (⟨2 * r, by omega⟩, fun z => aff (decide (z.val % 2 = 1)) c),
    (⟨2 * r + 1, by omega⟩, fun z => aff (decide (z.val % 2 = 0)) 0) ]

lemma pairSteps_len (n r : ℕ) (hr : r < n) (c : ZMod 3) :
    (pairSteps n r hr c).length = 2 := rfl

lemma pairSteps_bij (n r : ℕ) (hr : r < n) (c : ZMod 3) :
    ∀ p ∈ pairSteps n r hr c, ∀ z, Function.Bijective (p.2 z) := by
  intro p hp z
  simp only [pairSteps, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact aff_bijective _ _

def eps (n : ℕ) (x : Fin (2 * n) → Fin (2 * n)) (r : ℕ) : ZMod 3 :=
  if h : r < n then (if x ⟨2 * r, by omega⟩ ≠ x ⟨2 * r + 1, by omega⟩ then 1 else -1) else 1

lemma eps_sq (n : ℕ) (x : Fin (2 * n) → Fin (2 * n)) (r : ℕ) :
    eps n x r * eps n x r = 1 := by
  unfold eps
  split_ifs <;> ring

lemma eps_one_add (n : ℕ) (x : Fin (2 * n) → Fin (2 * n)) (r : ℕ) :
    eps n x r * (1 + eps n x r) = 1 + eps n x r := by
  unfold eps
  split_ifs <;> ring

lemma pairSteps_eval (n r : ℕ) (hr : r < n) (c : ZMod 3)
    (x : Fin (2 * n) → Fin (2 * n)) (hx : allowed n x) (s0 : ZMod 3) :
    (pairSteps n r hr c).foldl (fun s step => step.2 (x step.1) s) s0 =
      eps n x r * (s0 + c) := by
  have ha : (x ⟨2 * r, by omega⟩).val / 2 = r := by
    have := hx ⟨2 * r, by omega⟩; dsimp at this; omega
  have hb : (x ⟨2 * r + 1, by omega⟩).val / 2 = r := by
    have := hx ⟨2 * r + 1, by omega⟩; dsimp at this; omega
  simp only [pairSteps, List.foldl_cons, List.foldl_nil, aff, eps, hr, ↓reduceDIte]
  by_cases hu : (x ⟨2 * r, by omega⟩).val % 2 = 1 <;>
    by_cases hv : (x ⟨2 * r + 1, by omega⟩).val % 2 = 0
  · have hne : x ⟨2 * r, by omega⟩ ≠ x ⟨2 * r + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; omega
    simp [hu, hv, hne]
  · have heq : x ⟨2 * r, by omega⟩ = x ⟨2 * r + 1, by omega⟩ := by
      apply Fin.ext; omega
    simp [hv, heq]
  · have heq : x ⟨2 * r, by omega⟩ = x ⟨2 * r + 1, by omega⟩ := by
      apply Fin.ext; omega
    simp [hv, heq]
  · have hne : x ⟨2 * r, by omega⟩ ≠ x ⟨2 * r + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; omega
    simp [hu, hv, hne]

def openProg (n offset : ℕ) : ∀ m : ℕ, offset + m ≤ n → ZMod 3 →
    List (Fin (2 * n) × (Fin (2 * n) → ZMod 3 → ZMod 3))
  | 0, _, _ => []
  | m + 1, hm, c =>
    openProg n offset m (by omega) c ++
    pairSteps n (offset + m) (by omega) c ++
    openProg n offset m (by omega) c

lemma openProg_len (n offset m : ℕ) (hm : offset + m ≤ n) (c : ZMod 3) :
    (openProg n offset m hm c).length + 2 = 2 * 2 ^ m := by
  induction m with
  | zero => simp [openProg]
  | succ m ih =>
    simp only [openProg, List.length_append, pairSteps_len]
    have := ih (by omega)
    rw [pow_succ]
    omega

lemma openProg_bij (n offset m : ℕ) (hm : offset + m ≤ n) (c : ZMod 3) :
    ∀ p ∈ openProg n offset m hm c, ∀ z, Function.Bijective (p.2 z) := by
  induction m with
  | zero => simp [openProg]
  | succ m ih =>
    intro p hp z
    simp only [openProg, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · exact ih (by omega) p hp z
    · exact pairSteps_bij n (offset + m) (by omega) c p hp z
    · exact ih (by omega) p hp z

def prodEps (n : ℕ) (x : Fin (2 * n) → Fin (2 * n)) (offset m : ℕ) : ZMod 3 :=
  ∏ r ∈ Finset.range m, (1 + eps n x (offset + r))

lemma openProg_eval (n offset m : ℕ) (hm : offset + m ≤ n) (c : ZMod 3)
    (x : Fin (2 * n) → Fin (2 * n)) (hx : allowed n x) (s0 : ZMod 3) :
    (openProg n offset m hm c).foldl (fun s step => step.2 (x step.1) s) s0 =
      (if m = 0 then 1 else eps n x (offset + (m - 1))) * s0 + c * (prodEps n x offset m - 1) := by
  induction m generalizing s0 with
  | zero => simp [openProg, prodEps]
  | succ m ih =>
    simp only [openProg, List.foldl_append, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel]
    cases m with
    | zero =>
      simp only [openProg, List.foldl_nil]
      rw [pairSteps_eval n (offset + 0) (by omega) c x hx s0]
      simp [prodEps]
      ring
    | succ m' =>
      have ih1 := ih (by omega) s0
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at ih1
      rw [ih1, pairSteps_eval n (offset + (m' + 1)) (by omega) c x hx]
      have ih2 := ih (by omega) (eps n x (offset + (m' + 1)) *
        (eps n x (offset + m') * s0 + c * (prodEps n x offset (m' + 1) - 1) + c))
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at ih2
      rw [ih2]
      have hsq : eps n x (offset + m') * eps n x (offset + m') = 1 := eps_sq n x (offset + m')
      have hprod : prodEps n x offset (m' + 1) =
          prodEps n x offset m' * (1 + eps n x (offset + m')) := by
        simp [prodEps, Finset.prod_range_succ]
      have hAP : eps n x (offset + m') * prodEps n x offset (m' + 1) =
          prodEps n x offset (m' + 1) := by
        rw [hprod]
        calc eps n x (offset + m') * (prodEps n x offset m' * (1 + eps n x (offset + m')))
            = prodEps n x offset m' * (eps n x (offset + m') * (1 + eps n x (offset + m'))) := by ring
          _ = prodEps n x offset m' * (1 + eps n x (offset + m')) := by rw [eps_one_add]
      have hP2 : prodEps n x offset (m' + 2) =
          prodEps n x offset (m' + 1) * (1 + eps n x (offset + (m' + 1))) := by
        simp [prodEps, Finset.prod_range_succ]
      rw [hP2]
      calc eps n x (offset + m') * (eps n x (offset + (m' + 1)) *
              (eps n x (offset + m') * s0 + c * (prodEps n x offset (m' + 1) - 1) + c)) +
              c * (prodEps n x offset (m' + 1) - 1)
          = (eps n x (offset + m') * eps n x (offset + m')) * eps n x (offset + (m' + 1)) * s0 +
              c * eps n x (offset + (m' + 1)) * (eps n x (offset + m') * prodEps n x offset (m' + 1)) +
              c * (prodEps n x offset (m' + 1) - 1) := by ring
        _ = eps n x (offset + (m' + 1)) * s0 +
              c * (prodEps n x offset (m' + 1) * (1 + eps n x (offset + (m' + 1))) - 1) := by
            rw [hsq, hAP]; ring

def cycleProg (n offset m : ℕ) (hm0 : 0 < m) (hm : offset + m ≤ n) (c : ZMod 3) :
    List (Fin (2 * n) × (Fin (2 * n) → ZMod 3 → ZMod 3)) :=
  openProg n offset m hm c ++ pairSteps n (offset + (m - 1)) (by omega) c

lemma cycleProg_len (n offset m : ℕ) (hm0 : 0 < m) (hm : offset + m ≤ n) (c : ZMod 3) :
    (cycleProg n offset m hm0 hm c).length = 2 * 2 ^ m := by
  simp only [cycleProg, List.length_append, pairSteps_len]
  exact openProg_len n offset m hm c

lemma cycleProg_bij (n offset m : ℕ) (hm0 : 0 < m) (hm : offset + m ≤ n) (c : ZMod 3) :
    ∀ p ∈ cycleProg n offset m hm0 hm c, ∀ z, Function.Bijective (p.2 z) := by
  intro p hp z
  simp only [cycleProg, List.mem_append] at hp
  rcases hp with hp | hp
  · exact openProg_bij n offset m hm c p hp z
  · exact pairSteps_bij n (offset + (m - 1)) (by omega) c p hp z

lemma cycleProg_eval (n offset m : ℕ) (hm0 : 0 < m) (hm : offset + m ≤ n) (c : ZMod 3)
    (x : Fin (2 * n) → Fin (2 * n)) (hx : allowed n x) (s0 : ZMod 3) :
    (cycleProg n offset m hm0 hm c).foldl (fun s step => step.2 (x step.1) s) s0 =
      s0 + c * prodEps n x offset m := by
  simp only [cycleProg, List.foldl_append]
  rw [openProg_eval n offset m hm c x hx s0, pairSteps_eval n (offset + (m - 1)) (by omega) c x hx]
  have hmne : m ≠ 0 := by omega
  simp only [hmne, ↓reduceIte]
  have hsq := eps_sq n x (offset + (m - 1))
  have hprod : prodEps n x offset m =
      prodEps n x offset (m - 1) * (1 + eps n x (offset + (m - 1))) := by
    have h1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h1]
    simp [prodEps, Finset.prod_range_succ]
  have hAP : eps n x (offset + (m - 1)) * prodEps n x offset m = prodEps n x offset m := by
    rw [hprod]
    calc eps n x (offset + (m - 1)) * (prodEps n x offset (m - 1) * (1 + eps n x (offset + (m - 1))))
        = prodEps n x offset (m - 1) * (eps n x (offset + (m - 1)) * (1 + eps n x (offset + (m - 1)))) := by ring
      _ = prodEps n x offset (m - 1) * (1 + eps n x (offset + (m - 1))) := by rw [eps_one_add]
  calc eps n x (offset + (m - 1)) * (eps n x (offset + (m - 1)) * s0 + c * (prodEps n x offset m - 1) + c)
      = (eps n x (offset + (m - 1)) * eps n x (offset + (m - 1))) * s0 +
          c * (eps n x (offset + (m - 1)) * prodEps n x offset m) := by ring
    _ = s0 + c * prodEps n x offset m := by rw [hsq, hAP]; ring

lemma prodEps_eq (n : ℕ) (x : Fin (2 * n) → Fin (2 * n)) (offset m : ℕ) (hm : offset + m ≤ n) :
    prodEps n x offset m =
      if ∀ r : Fin m, x ⟨2 * (offset + r.val), by omega⟩ ≠ x ⟨2 * (offset + r.val) + 1, by omega⟩
      then (2 : ZMod 3) ^ m else 0 := by
  split_ifs with hall
  · unfold prodEps
    have hterm : ∀ r ∈ Finset.range m, 1 + eps n x (offset + r) = 2 := by
      intro r hr
      rw [Finset.mem_range] at hr
      have h1 : offset + r < n := by omega
      have hne := hall ⟨r, hr⟩
      simp [eps, h1, hne]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  · unfold prodEps
    push Not at hall
    obtain ⟨r, heq⟩ := hall
    apply Finset.prod_eq_zero (Finset.mem_range.mpr r.isLt)
    have h1 : offset + r.val < n := by omega
    simp [eps, h1, heq]

lemma two_pow_ne_zero (m : ℕ) : (2 : ZMod 3) ^ m = 1 ∨ (2 : ZMod 3) ^ m = 2 := by
  induction m with
  | zero => left; rfl
  | succ m ih =>
    rw [pow_succ]
    rcases ih with h | h <;> rw [h]
    · right; decide
    · left; decide

lemma rev_upper (k : ℕ) :
    let n := k + 1
    ∃ len : ℕ, len ≤ 2 * (2 ^ (n / 2) + 2 ^ ((n + 1) / 2)) ∧
      ∃ (pos : Fin len → Fin (2 * n)) (start : Fin 3)
        (next : Fin len → Fin (2 * n) → Fin 3 → Fin 3) (accept : Fin 3 → Prop),
        (true = true → ∀ j z, Function.Bijective (next j z)) ∧
        ∀ x, allowed n x → (¬ Function.Surjective x ↔ accept ((List.finRange len).foldl
          (fun s j => next j (x (pos j)) s) start)) := by
  intro n
  by_cases hn1 : n = 1
  · refine ⟨(cycleProg n 0 1 (by omega) (by omega) 1).length, ?_, ?_⟩
    · rw [cycleProg_len, hn1]
      decide
    let prog := cycleProg n 0 1 (by omega) (by omega) 1
    refine ⟨fun j => (prog.get j).1, ofZ 0, fun j z s => ofZ ((prog.get j).2 z (toZ s)),
      fun s => s ≠ ofZ 2, fun _ j z => ?_, fun x hx => ?_⟩
    · refine ⟨fun a b h => ?_, fun b => ?_⟩
      · apply toZ_inj
        exact (cycleProg_bij n 0 1 (by omega) (by omega) 1 (prog.get j) (List.get_mem _ _) z).1
          (by dsimp only at h; have := congrArg toZ h; simpa [toZ_ofZ] using this)
      · obtain ⟨a, ha⟩ :=
          (cycleProg_bij n 0 1 (by omega) (by omega) 1 (prog.get j) (List.get_mem _ _) z).2 (toZ b)
        dsimp only
        exact ⟨ofZ a, by rw [toZ_ofZ, ha, ofZ_toZ]⟩
    · have hfold : (List.finRange prog.length).foldl (fun s j => ofZ ((prog.get j).2 (x (prog.get j).1) (toZ s))) (ofZ 0) =
          ofZ (prog.foldl (fun z step => step.2 (x step.1) z) 0) := by
        have step_comm : ∀ (L : List (Fin (2 * n) × (Fin (2 * n) → ZMod 3 → ZMod 3))) (z : ZMod 3),
            L.foldl (fun s step => ofZ (step.2 (x step.1) (toZ s))) (ofZ z) =
              ofZ (L.foldl (fun s step => step.2 (x step.1) s) z) := by
          intro L
          induction L with
          | nil => intro z; rfl
          | cons hd tl ih => intro z; simp only [List.foldl_cons, toZ_ofZ]; exact ih _
        have hmap := congrArg (List.foldl (fun s step => ofZ (step.2 (x step.1) (toZ s))) (ofZ 0)) (map_finRange_get prog)
        rw [List.foldl_map] at hmap
        rw [hmap, step_comm]
      dsimp only
      rw [hfold]
      have heval := cycleProg_eval n 0 1 (by omega) (by omega) 1 x hx 0
      rw [heval, zero_add, one_mul, prodEps_eq n x 0 1 (by omega), allowed_surjective_iff hx]
      split_ifs with hsur1
      · have hsur : ∀ r : Fin n, x ⟨2 * r.val, by omega⟩ ≠ x ⟨2 * r.val + 1, by omega⟩ := by
          intro r; simpa using hsur1 ⟨r.val, by omega⟩
        simp [hsur]
      · have hnsur : ¬ ∀ r : Fin n, x ⟨2 * r.val, by omega⟩ ≠ x ⟨2 * r.val + 1, by omega⟩ := by
          intro h; apply hsur1; intro r; simpa using h ⟨r.val, by omega⟩
        simp only [hnsur, not_false_eq_true, true_iff]
        intro h
        have := congrArg toZ h
        rw [toZ_ofZ, toZ_ofZ] at this
        exact absurd this (by decide)
  · have hn2 : 2 ≤ n := by omega
    let n1 := n / 2
    let n2 := (n + 1) / 2
    have hn1_pos : 0 < n1 := by omega
    have hn2_pos : 0 < n2 := by omega
    have hsum : n1 + n2 = n := by omega
    let c2 : ZMod 3 := if n1 = n2 then 1 else -1
    let prog := cycleProg n 0 n1 hn1_pos (by omega) 1 ++ cycleProg n n1 n2 hn2_pos (by omega) c2
    refine ⟨prog.length, ?_, ?_⟩
    · simp only [prog, List.length_append, cycleProg_len]
      dsimp [n1, n2]
      omega
    let g : ZMod 3 := (2 : ZMod 3) ^ n1
    refine ⟨fun j => (prog.get j).1, ofZ 0, fun j z s => ofZ ((prog.get j).2 z (toZ s)),
      fun s => s ≠ ofZ (2 * g), fun _ j z => ?_, fun x hx => ?_⟩
    · have hbij : Function.Bijective ((prog.get j).2 z) := by
        have hm := List.get_mem prog j
        simp only [prog, List.mem_append] at hm
        rcases hm with hm | hm
        · exact cycleProg_bij n 0 n1 hn1_pos (by omega) 1 (prog.get j) hm z
        · exact cycleProg_bij n n1 n2 hn2_pos (by omega) c2 (prog.get j) hm z
      refine ⟨fun a b h => ?_, fun b => ?_⟩
      · apply toZ_inj
        exact hbij.1 (by dsimp only at h; have := congrArg toZ h; simpa [toZ_ofZ] using this)
      · obtain ⟨a, ha⟩ := hbij.2 (toZ b)
        dsimp only
        exact ⟨ofZ a, by rw [toZ_ofZ, ha, ofZ_toZ]⟩
    · have hfold : (List.finRange prog.length).foldl (fun s j => ofZ ((prog.get j).2 (x (prog.get j).1) (toZ s))) (ofZ 0) =
          ofZ (prog.foldl (fun z step => step.2 (x step.1) z) 0) := by
        have step_comm : ∀ (L : List (Fin (2 * n) × (Fin (2 * n) → ZMod 3 → ZMod 3))) (z : ZMod 3),
            L.foldl (fun s step => ofZ (step.2 (x step.1) (toZ s))) (ofZ z) =
              ofZ (L.foldl (fun s step => step.2 (x step.1) s) z) := by
          intro L
          induction L with
          | nil => intro z; rfl
          | cons hd tl ih => intro z; simp only [List.foldl_cons, toZ_ofZ]; exact ih _
        have hmap := congrArg (List.foldl (fun s step => ofZ (step.2 (x step.1) (toZ s))) (ofZ 0)) (map_finRange_get prog)
        rw [List.foldl_map] at hmap
        rw [hmap, step_comm]
      dsimp only
      rw [hfold]
      have heval : prog.foldl (fun z step => step.2 (x step.1) z) 0 =
          prodEps n x 0 n1 + c2 * prodEps n x n1 n2 := by
        simp only [prog, List.foldl_append]
        rw [cycleProg_eval n 0 n1 hn1_pos (by omega) 1 x hx 0,
          cycleProg_eval n n1 n2 hn2_pos (by omega) c2 x hx]
        ring
      rw [heval, prodEps_eq n x 0 n1 (by omega), prodEps_eq n x n1 n2 (by omega),
        allowed_surjective_iff hx]
      have hc2 : c2 * (2 : ZMod 3) ^ n2 = g := by
        dsimp [c2, g]
        split_ifs with heqn
        · rw [heqn, one_mul]
        · have hn2_eq : n2 = n1 + 1 := by omega
          rw [hn2_eq, pow_succ]
          calc (-1 : ZMod 3) * ((2 : ZMod 3) ^ n1 * 2) = (-2 : ZMod 3) * (2 : ZMod 3) ^ n1 := by ring
            _ = 1 * (2 : ZMod 3) ^ n1 := by rw [show (-2 : ZMod 3) = 1 by decide]
            _ = (2 : ZMod 3) ^ n1 := one_mul _
      have hg : g = 1 ∨ g = 2 := two_pow_ne_zero n1
      have hsplit : (∀ r : Fin n, x ⟨2 * r.val, by omega⟩ ≠ x ⟨2 * r.val + 1, by omega⟩) ↔
          (∀ r : Fin n1, x ⟨2 * (0 + r.val), by omega⟩ ≠ x ⟨2 * (0 + r.val) + 1, by omega⟩) ∧
          (∀ r : Fin n2, x ⟨2 * (n1 + r.val), by omega⟩ ≠ x ⟨2 * (n1 + r.val) + 1, by omega⟩) := by
        constructor
        · intro h
          refine ⟨fun r => ?_, fun r => ?_⟩
          · simpa using h ⟨r.val, by omega⟩
          · simpa using h ⟨n1 + r.val, by omega⟩
        · rintro ⟨h1, h2⟩ r
          by_cases hr : r.val < n1
          · simpa using h1 ⟨r.val, hr⟩
          · have hr2 : r.val - n1 < n2 := by omega
            have := h2 ⟨r.val - n1, hr2⟩
            have heq1 : 2 * (n1 + (r.val - n1)) = 2 * r.val := by omega
            have heq2 : 2 * (n1 + (r.val - n1)) + 1 = 2 * r.val + 1 := by omega
            simpa [heq1, heq2] using this
      rw [hsplit]
      by_cases h1 : ∀ r : Fin n1, x ⟨2 * (0 + r.val), by omega⟩ ≠ x ⟨2 * (0 + r.val) + 1, by omega⟩ <;>
        by_cases h2 : ∀ r : Fin n2, x ⟨2 * (n1 + r.val), by omega⟩ ≠ x ⟨2 * (n1 + r.val) + 1, by omega⟩
      · have hf1 : (if ∀ r : Fin n1, x ⟨2 * (0 + r.val), by omega⟩ ≠ x ⟨2 * (0 + r.val) + 1, by omega⟩ then (2 : ZMod 3) ^ n1 else 0) = (2 : ZMod 3) ^ n1 := by split_ifs; rfl
        have hf2 : (if ∀ r : Fin n2, x ⟨2 * (n1 + r.val), by omega⟩ ≠ x ⟨2 * (n1 + r.val) + 1, by omega⟩ then (2 : ZMod 3) ^ n2 else 0) = (2 : ZMod 3) ^ n2 := by split_ifs; rfl
        rw [hf1, hf2, eq_true h1, eq_true h2, and_self, not_true, false_iff, not_not]
        congr 1
        calc (2 : ZMod 3) ^ n1 + c2 * (2 : ZMod 3) ^ n2 = g + g := by rw [hc2]
          _ = 2 * g := by ring
      · have hf1 : (if ∀ r : Fin n1, x ⟨2 * (0 + r.val), by omega⟩ ≠ x ⟨2 * (0 + r.val) + 1, by omega⟩ then (2 : ZMod 3) ^ n1 else 0) = (2 : ZMod 3) ^ n1 := by split_ifs; rfl
        have hf2 : (if ∀ r : Fin n2, x ⟨2 * (n1 + r.val), by omega⟩ ≠ x ⟨2 * (n1 + r.val) + 1, by omega⟩ then (2 : ZMod 3) ^ n2 else 0) = 0 := by split_ifs; rfl
        rw [hf1, hf2, eq_true h1, eq_false h2, and_false, not_false_eq_true, true_iff, mul_zero, add_zero]
        intro h
        have := congrArg toZ h
        rw [toZ_ofZ, toZ_ofZ] at this
        rcases hg with hgv | hgv
        · rw [show (2 : ZMod 3) ^ n1 = g from rfl, hgv] at this; revert this; decide
        · rw [show (2 : ZMod 3) ^ n1 = g from rfl, hgv] at this; revert this; decide
      · have hf1 : (if ∀ r : Fin n1, x ⟨2 * (0 + r.val), by omega⟩ ≠ x ⟨2 * (0 + r.val) + 1, by omega⟩ then (2 : ZMod 3) ^ n1 else 0) = 0 := by split_ifs; rfl
        have hf2 : (if ∀ r : Fin n2, x ⟨2 * (n1 + r.val), by omega⟩ ≠ x ⟨2 * (n1 + r.val) + 1, by omega⟩ then (2 : ZMod 3) ^ n2 else 0) = (2 : ZMod 3) ^ n2 := by split_ifs; rfl
        rw [hf1, hf2, eq_false h1, eq_true h2, false_and, not_false_eq_true, true_iff, zero_add, hc2]
        intro h
        have := congrArg toZ h
        rw [toZ_ofZ, toZ_ofZ] at this
        rcases hg with hgv | hgv
        · rw [hgv] at this; revert this; decide
        · rw [hgv] at this; revert this; decide
      · have hf1 : (if ∀ r : Fin n1, x ⟨2 * (0 + r.val), by omega⟩ ≠ x ⟨2 * (0 + r.val) + 1, by omega⟩ then (2 : ZMod 3) ^ n1 else 0) = 0 := by split_ifs; rfl
        have hf2 : (if ∀ r : Fin n2, x ⟨2 * (n1 + r.val), by omega⟩ ≠ x ⟨2 * (n1 + r.val) + 1, by omega⟩ then (2 : ZMod 3) ^ n2 else 0) = 0 := by split_ifs; rfl
        rw [hf1, hf2, eq_false h1, eq_false h2, and_self, not_false_eq_true, true_iff, mul_zero, add_zero]
        intro h
        have := congrArg toZ h
        rw [toZ_ofZ, toZ_ofZ] at this
        rcases hg with hgv | hgv
        · rw [hgv] at this; revert this; decide
        · rw [hgv] at this; revert this; decide

lemma zmod3_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma bij_affine (f : ZMod 3 → ZMod 3) (hf : Function.Bijective f) :
    ∃ a c : ZMod 3, a * a = 1 ∧ ∀ s : ZMod 3, f s = a * s + c := by
  refine ⟨f 1 - f 0, f 0, ?_, ?_⟩
  · have h01 : f 0 ≠ f 1 := hf.1.ne (by decide)
    rcases zmod3_cases (f 0) with h0 | h0 | h0 <;>
      rcases zmod3_cases (f 1) with h1 | h1 | h1 <;>
      simp_all <;> decide
  · intro s
    have h01 : f 0 ≠ f 1 := hf.1.ne (by decide)
    have h02 : f 0 ≠ f 2 := hf.1.ne (by decide)
    have h12 : f 1 ≠ f 2 := hf.1.ne (by decide)
    rcases zmod3_cases s with rfl | rfl | rfl <;>
      rcases zmod3_cases (f 0) with h0 | h0 | h0 <;>
      rcases zmod3_cases (f 1) with h1 | h1 | h1 <;>
      rcases zmod3_cases (f 2) with h2 | h2 | h2 <;>
      simp_all <;> decide

lemma zmod3_sq_eq_one {x : ZMod 3} (hx : x ≠ 0) : x ^ 2 = 1 := by
  rcases zmod3_cases x with rfl | rfl | rfl
  · exact absurd rfl hx
  · rfl
  · decide

lemma fin3_accept_cases (accept : Fin 3 → Prop)
    (htrue : ∃ s, accept s) (hfalse : ∃ s, ¬ accept s) :
    (∃ sStar : Fin 3, ∀ s, accept s ↔ s = sStar) ∨
    (∃ sStar : Fin 3, ∀ s, ¬ accept s ↔ s = sStar) := by
  classical
  by_cases h0 : accept 0 <;> by_cases h1 : accept 1 <;> by_cases h2 : accept 2
  · exfalso; obtain ⟨s, hs⟩ := hfalse; fin_cases s <;> contradiction
  · right; exact ⟨2, fun s => by fin_cases s <;> simp [h0, h1, h2]⟩
  · right; exact ⟨1, fun s => by fin_cases s <;> simp [h0, h1, h2]⟩
  · left; exact ⟨0, fun s => by fin_cases s <;> simp [h0, h1, h2]⟩
  · right; exact ⟨0, fun s => by fin_cases s <;> simp [h0, h1, h2]⟩
  · left; exact ⟨1, fun s => by fin_cases s <;> simp [h0, h1, h2]⟩
  · left; exact ⟨2, fun s => by fin_cases s <;> simp [h0, h1, h2]⟩
  · exfalso; obtain ⟨s, hs⟩ := htrue; fin_cases s <;> contradiction

lemma sum_sq_eq {α R : Type*} [DecidableEq α] [CommRing R] (s : Finset α) (t : α → R) :
    (∑ i ∈ s, t i) ^ 2 =
      (∑ i ∈ s, t i ^ 2) + 2 * ∑ S ∈ s.powersetCard 2, ∏ i ∈ S, t i := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (∅ : Finset α).powersetCard 2 = ∅ := by
      refine Finset.ext fun S => ?_
      simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp
    simp [h0]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_sq, ih, Finset.sum_insert ha,
      Finset.powersetCard_succ_insert ha 1]
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powersetCard] at hS1
      rw [Finset.mem_image] at hS2
      obtain ⟨T, _, rfl⟩ := hS2
      exact ha (hS1.1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert a) (s.powersetCard 1 : Set (Finset α)) := by
      intro T1 hT1 T2 hT2 heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hT1 hT2
      have ha1 : a ∉ T1 := fun h => ha (hT1.1 h)
      have ha2 : a ∉ T2 := fun h => ha (hT2.1 h)
      exact Finset.erase_insert ha1 ▸ Finset.erase_insert ha2 ▸ congrArg (fun X => X.erase a) heq
    rw [Finset.sum_image hinj]
    have himg : ∑ x ∈ s.powersetCard 1, ∏ i ∈ insert a x, t i =
        t a * ∑ i ∈ s, t i := by
      have h1 : ∀ x ∈ s.powersetCard 1, ∏ i ∈ insert a x, t i = t a * ∏ i ∈ x, t i := by
        intro x hx
        rw [Finset.mem_powersetCard] at hx
        exact Finset.prod_insert (fun h => ha (hx.1 h))
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.powersetCard_one, Finset.sum_map]
      simp
    rw [himg]
    ring

lemma zmod3_card_le_of_span {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι]
    (G : ι → (U → ZMod 3))
    (hspan : ∀ u : U, ∃ c : ι → ZMod 3, ∀ v : U,
      (∑ k : ι, c k * G k v) = if u = v then 1 else 0) :
    Fintype.card U ≤ Fintype.card ι := by
  let Φ : (ι → ZMod 3) → (U → ZMod 3) := fun c v => ∑ k : ι, c k * G k v
  have hsurj : Function.Surjective Φ := by
    intro h
    choose coeff hcoeff using hspan
    refine ⟨fun k => ∑ u : U, h u * coeff u k, ?_⟩
    funext v
    dsimp [Φ]
    calc ∑ k : ι, (∑ u : U, h u * coeff u k) * G k v
        = ∑ k : ι, ∑ u : U, h u * (coeff u k * G k v) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ u : U, ∑ k : ι, h u * (coeff u k * G k v) := Finset.sum_comm
      _ = ∑ u : U, h u * ∑ k : ι, coeff u k * G k v := by
          refine Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum]
      _ = ∑ u : U, h u * (if u = v then 1 else 0) := by
          refine Finset.sum_congr rfl fun u _ => by rw [hcoeff u v]
      _ = h v := by simp
  have hcard := Fintype.card_le_of_surjective Φ hsurj
  simp only [Fintype.card_fun] at hcard
  rw [show Fintype.card (ZMod 3) = 3 from by decide] at hcard
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 3)).mp hcard

lemma rev_lower (k : ℕ) (len : ℕ) :
    let n := k + 1
    (∃ (pos : Fin len → Fin (2 * n)) (start : Fin 3)
      (next : Fin len → Fin (2 * n) → Fin 3 → Fin 3) (accept : Fin 3 → Prop),
      (true = true → ∀ j z, Function.Bijective (next j z)) ∧
      ∀ x, allowed n x → (¬ Function.Surjective x ↔ accept ((List.finRange len).foldl
        (fun s j => next j (x (pos j)) s) start))) →
    2 ^ n ≤ 1 + Nat.choose (len + 1) 2 := by
  intro n ⟨pos, start, next, accept, hbij', hcorr⟩
  have hbij : ∀ j z, Function.Bijective (next j z) := hbij' rfl
  let xGood : Fin (2 * n) → Fin (2 * n) := fun i => i
  let xBad : Fin (2 * n) → Fin (2 * n) := fun i => ⟨2 * (i.val / 2), by omega⟩
  have hallowGood : allowed n xGood := fun i => rfl
  have hallowBad : allowed n xBad := fun i => by dsimp [xBad]; omega
  have hsurjGood : Function.Surjective xGood := fun i => ⟨i, rfl⟩
  have hnsurjBad : ¬ Function.Surjective xBad := by
    intro h
    obtain ⟨i, hi⟩ := h ⟨1, by omega⟩
    have := congrArg Fin.val hi
    simp [xBad] at this
  have hnoGood : ¬ accept ((List.finRange len).foldl (fun s j => next j (xGood (pos j)) s) start) :=
    fun h => ((hcorr xGood hallowGood).2 h) hsurjGood
  have hyesBad : accept ((List.finRange len).foldl (fun s j => next j (xBad (pos j)) s) start) :=
    (hcorr xBad hallowBad).1 hnsurjBad
  cases len with
  | zero =>
    simp only [List.finRange_zero, List.foldl_nil] at hnoGood hyesBad
    exact False.elim (hnoGood hyesBad)
  | succ L =>
    let U := Fin n → Bool
    let xOf (u v : U) : Fin (2 * n) → Fin (2 * n) := fun i =>
      ⟨2 * (i.val / 2) +
        if i.val % 2 = 0 then (if u ⟨i.val / 2, by omega⟩ then 1 else 0)
        else (if v ⟨i.val / 2, by omega⟩ then 0 else 1), by split_ifs <;> omega⟩
    have hxOf_allow : ∀ u v : U, allowed n (xOf u v) := fun u v i => by
      dsimp [xOf]
      split_ifs <;> omega
    have hxOf_surj : ∀ u v : U, Function.Surjective (xOf u v) ↔ u = v := by
      intro u v
      rw [allowed_surjective_iff (hxOf_allow u v)]
      constructor
      · intro h
        funext r
        have hne := h r
        have he1 : (2 * r.val) / 2 = r.val := by omega
        have he2 : (2 * r.val + 1) / 2 = r.val := by omega
        have hm1 : (2 * r.val) % 2 = 0 := by omega
        have hm2 : (2 * r.val + 1) % 2 = 1 := by omega
        have hval : (xOf u v ⟨2 * r.val, by omega⟩).val ≠ (xOf u v ⟨2 * r.val + 1, by omega⟩).val :=
          fun hc => hne (Fin.ext hc)
        dsimp [xOf] at hval
        simp only [he1, he2, hm1, hm2, ↓reduceIte] at hval
        cases hur : u r <;> cases hvr : v r <;> simp_all
      · rintro rfl r heq
        have hval := congrArg Fin.val heq
        dsimp [xOf] at hval
        have he1 : (2 * r.val) / 2 = r.val := by omega
        have he2 : (2 * r.val + 1) / 2 = r.val := by omega
        have hm1 : (2 * r.val) % 2 = 0 := by omega
        have hm2 : (2 * r.val + 1) % 2 = 1 := by omega
        simp only [he1, he2, hm1, hm2, ↓reduceIte] at hval
        cases hur : u r <;> simp [hur] at hval
    let run (u v : U) : Fin 3 :=
      (List.finRange (L + 1)).foldl (fun s j => next j (xOf u v (pos j)) s) start
    have hrun_acc : ∀ u v : U, accept (run u v) ↔ u ≠ v := by
      intro u v
      have := hcorr (xOf u v) (hxOf_allow u v)
      rw [hxOf_surj u v] at this
      exact this.symm
    let P := (Finset.univ : Finset (Fin (L + 1))).powersetCard 2
    have hP_card : P.card = Nat.choose (L + 1) 2 := by
      simp [P, Finset.card_powersetCard]
    have haff_ex : ∀ j : Fin (L + 1), ∀ z : Fin (2 * n),
        ∃ a c : ZMod 3, a * a = 1 ∧ ∀ s : ZMod 3, toZ (next j z (ofZ s)) = a * s + c := by
      intro j z
      refine bij_affine (fun s => toZ (next j z (ofZ s))) ?_
      refine ⟨fun s1 s2 h => ?_, fun s => ?_⟩
      · have := toZ_inj h
        have h1 := (hbij j z).1 this
        exact toZ_ofZ s1 ▸ toZ_ofZ s2 ▸ congrArg toZ h1
      · obtain ⟨a, ha⟩ := (hbij j z).2 (ofZ s)
        exact ⟨toZ a, by dsimp only; rw [ofZ_toZ, ha, toZ_ofZ]⟩
    let a : Fin (L + 1) → Fin (2 * n) → ZMod 3 := fun j z => Classical.choose (haff_ex j z)
    let c : Fin (L + 1) → Fin (2 * n) → ZMod 3 := fun j z => Classical.choose (Classical.choose_spec (haff_ex j z))
    have ha_sq : ∀ j z, a j z * a j z = 1 := fun j z =>
      (Classical.choose_spec (Classical.choose_spec (haff_ex j z))).1
    have hnext_eq : ∀ j z (s : Fin 3),
        toZ (next j z s) = a j z * toZ s + c j z := by
      intro j z s
      have h := (Classical.choose_spec (Classical.choose_spec (haff_ex j z))).2 (toZ s)
      dsimp only [a, c]
      simpa [ofZ_toZ] using h
    have hsq_decomp : ∀ sStar : Fin 3,
        ∃ (DU DV : U → ZMod 3) (F_c G_v : P → U → ZMod 3),
          ∀ u v : U, (toZ (run u v) - toZ sStar) ^ 2 =
            DU u + DV v + 2 * ∑ S : P, F_c S u * G_v S v := by
      intro sStar
      let c' : Fin (L + 1) → Fin (2 * n) → ZMod 3 := fun j z =>
        c j z + (a j z - 1) * toZ sStar
      have hnext_shift : ∀ j z (s : Fin 3),
          toZ (next j z s) - toZ sStar = a j z * (toZ s - toZ sStar) + c' j z := by
        intro j z s
        rw [hnext_eq j z s]
        dsimp [c']
        ring
      let y1 : U → U → ZMod 3 := fun u v =>
        a 0 (xOf u v (pos 0)) * (toZ start - toZ sStar) + c' 0 (xOf u v (pos 0))
      let isU : Fin (L + 1) → Bool := fun j => decide ((pos j).val % 2 = 0)
      have hxOf_split : ∀ (j : Fin (L + 1)) (u v : U),
          xOf u v (pos j) = if isU j then xOf u u (pos j) else xOf v v (pos j) := by
        intro j u v
        dsimp [isU, xOf]
        by_cases hp : (pos j).val % 2 = 0 <;> simp [hp]
      let aU : ℕ → U → ZMod 3 := fun m u =>
        if hm : m < L + 1 then (if isU ⟨m, hm⟩ then a ⟨m, hm⟩ (xOf u u (pos ⟨m, hm⟩)) else 1) else 1
      let aV : ℕ → U → ZMod 3 := fun m v =>
        if hm : m < L + 1 then (if isU ⟨m, hm⟩ then 1 else a ⟨m, hm⟩ (xOf v v (pos ⟨m, hm⟩))) else 1
      let aStep : ℕ → U → U → ZMod 3 := fun m u v => aU m u * aV m v
      have ha_eq : ∀ (j : Fin (L + 1)) u v, a j (xOf u v (pos j)) = aStep j.val u v := by
        intro j u v
        simp only [aStep, aU, aV, j.isLt, ↓reduceDIte, hxOf_split j u v]
        cases isU j <;> simp
      have haU_sq : ∀ m u, aU m u * aU m u = 1 := by
        intro m u
        by_cases hm : m < L + 1
        · simp only [aU, hm, ↓reduceDIte]
          cases isU ⟨m, hm⟩
          · simp
          · exact ha_sq ⟨m, hm⟩ (xOf u u (pos ⟨m, hm⟩))
        · simp only [aU, hm, ↓reduceDIte]; ring
      have haV_sq : ∀ m v, aV m v * aV m v = 1 := by
        intro m v
        by_cases hm : m < L + 1
        · simp only [aV, hm, ↓reduceDIte]
          cases isU ⟨m, hm⟩
          · exact ha_sq ⟨m, hm⟩ (xOf v v (pos ⟨m, hm⟩))
          · simp
        · simp only [aV, hm, ↓reduceDIte]; ring
      let cStep : ℕ → U → U → ZMod 3 := fun m u v =>
        if hm : m < L + 1 then c' ⟨m, hm⟩ (xOf u v (pos ⟨m, hm⟩)) else 0
      have hpref : ∀ u v : U, ∀ m : ℕ, m ≤ L →
          toZ (((List.finRange (L + 1)).take (m + 1)).foldl
            (fun s j => next j (xOf u v (pos j)) s) start) - toZ sStar =
          (∏ k ∈ Finset.range m, aStep (k + 1) u v) * y1 u v +
          ∑ i ∈ Finset.range m,
            (∏ k ∈ Finset.Ico (i + 1) m, aStep (k + 1) u v) * cStep (i + 1) u v := by
        intro u v m hm
        induction m with
        | zero =>
          rw [take_finRange_succ (by omega : 0 < L + 1)]
          simp only [List.take_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
            Finset.range_zero, Finset.prod_empty, one_mul, Finset.sum_empty, add_zero]
          exact hnext_shift 0 (xOf u v (pos 0)) start
        | succ m ih =>
          rw [take_finRange_succ (by omega : m + 1 < L + 1), List.foldl_append,
            List.foldl_cons, List.foldl_nil, hnext_shift, ih (by omega)]
          have ha_m : a ⟨m + 1, by omega⟩ (xOf u v (pos ⟨m + 1, by omega⟩)) = aStep (m + 1) u v :=
            ha_eq ⟨m + 1, by omega⟩ u v
          have hc_m : c' ⟨m + 1, by omega⟩ (xOf u v (pos ⟨m + 1, by omega⟩)) = cStep (m + 1) u v := by
            dsimp [cStep]; split_ifs <;> [rfl; omega]
          rw [ha_m, hc_m, Finset.prod_range_succ, Finset.sum_range_succ]
          have hIco : ∀ i ∈ Finset.range m,
              (∏ k ∈ Finset.Ico (i + 1) (m + 1), aStep (k + 1) u v) * cStep (i + 1) u v =
              aStep (m + 1) u v * ((∏ k ∈ Finset.Ico (i + 1) m, aStep (k + 1) u v) * cStep (i + 1) u v) := by
            intro i hi
            rw [Finset.mem_range] at hi
            rw [Finset.prod_Ico_succ_top (by omega)]
            ring
          rw [Finset.sum_congr rfl hIco, ← Finset.mul_sum]
          simp only [Finset.Ico_self, Finset.prod_empty, one_mul]
          ring
      have hrun_eq : ∀ u v : U,
          toZ (run u v) - toZ sStar =
            ∑ j : Fin (L + 1),
              (∏ k ∈ Finset.Ico j.val L, aStep (k + 1) u v) *
              (if j.val = 0 then y1 u v else c' j (xOf u v (pos j))) := by
        intro u v
        have hL := hpref u v L le_rfl
        have htake : (List.finRange (L + 1)).take (L + 1) = List.finRange (L + 1) :=
          List.take_of_length_le (by simp)
        rw [htake] at hL
        change toZ (run u v) - toZ sStar = _ at hL
        rw [hL, Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, Nat.Ico_zero_eq_range, Fin.val_succ,
          Nat.add_eq_zero_iff, one_ne_zero]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc : cStep (i.val + 1) u v = c' i.succ (xOf u v (pos i.succ)) := by
          dsimp [cStep]; split_ifs with hlt; rfl; exact False.elim (hlt i.succ.isLt)
        rw [hc]
        simp
      let dU : Fin (L + 1) → U → ZMod 3 := fun j u =>
        if j.val = 0 then y1 u u else c' j (xOf u u (pos j))
      let dV : Fin (L + 1) → U → ZMod 3 := fun j v =>
        if j.val = 0 then y1 v v else c' j (xOf v v (pos j))
      have hd_split : ∀ j u v,
          (if j.val = 0 then y1 u v else c' j (xOf u v (pos j))) =
            if isU j then dU j u else dV j v := by
        intro j u v
        by_cases hj0 : j.val = 0
        · have hj' : j = 0 := Fin.ext hj0
          subst hj'
          have h0 : xOf u v (pos 0) = if isU 0 then xOf u u (pos 0) else xOf v v (pos 0) :=
            hxOf_split 0 u v
          simp [dU, dV, y1, h0]
          cases isU 0 <;> simp
        · dsimp [dU, dV]
          simp only [hj0, ↓reduceIte]
          rw [hxOf_split j u v]
          cases isU j <;> simp
      let f : Fin (L + 1) → U → ZMod 3 := fun j u =>
        (∏ k ∈ Finset.Ico j.val L, aU (k + 1) u) * (if isU j then dU j u else 1)
      let g : Fin (L + 1) → U → ZMod 3 := fun j v =>
        (∏ k ∈ Finset.Ico j.val L, aV (k + 1) v) * (if isU j then 1 else dV j v)
      have hy_fg : ∀ u v : U, toZ (run u v) - toZ sStar = ∑ j : Fin (L + 1), f j u * g j v := by
        intro u v
        rw [hrun_eq u v]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hprod : ∏ k ∈ Finset.Ico j.val L, aStep (k + 1) u v =
            (∏ k ∈ Finset.Ico j.val L, aU (k + 1) u) *
            (∏ k ∈ Finset.Ico j.val L, aV (k + 1) v) := by
          rw [← Finset.prod_mul_distrib]
        rw [hprod, hd_split j u v]
        dsimp [f, g]
        cases isU j <;> simp <;> ring
      let DU : U → ZMod 3 := fun u => ∑ j : Fin (L + 1), if isU j then (dU j u) ^ 2 else 0
      let DV : U → ZMod 3 := fun v => ∑ j : Fin (L + 1), if isU j then 0 else (dV j v) ^ 2
      refine ⟨DU, DV, fun S u => ∏ i ∈ S.1, f i u, fun S v => ∏ i ∈ S.1, g i v, fun u v => ?_⟩
      rw [hy_fg u v, sum_sq_eq]
      have hsq_sum : (∑ j : Fin (L + 1), (f j u * g j v) ^ 2) = DU u + DV v := by
        dsimp [DU, DV]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpu : (∏ k ∈ Finset.Ico j.val L, aU (k + 1) u) ^ 2 = 1 := by
          rw [← Finset.prod_pow]
          refine Finset.prod_eq_one fun k _ => ?_
          rw [sq]; exact haU_sq _ u
        have hpv : (∏ k ∈ Finset.Ico j.val L, aV (k + 1) v) ^ 2 = 1 := by
          rw [← Finset.prod_pow]
          refine Finset.prod_eq_one fun k _ => ?_
          rw [sq]; exact haV_sq _ v
        dsimp [f, g]
        rw [mul_pow, mul_pow, mul_pow, hpu, hpv]
        cases isU j <;> simp
      rw [hsq_sum]
      congr 1
      congr 1
      rw [← Finset.sum_coe_sort P]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib]
    have hU_card : Fintype.card U = 2 ^ n := by simp [U]
    have hchoose : Nat.choose (L + 1 + 1) 2 = Nat.choose (L + 1) 2 + (L + 1) := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
    obtain ⟨sStar, hsStar⟩ | ⟨sStar, hsStar⟩ :=
      fin3_accept_cases accept ⟨_, hyesBad⟩ ⟨_, hnoGood⟩
    · obtain ⟨DU, DV, Fc, Gv, hdecomp⟩ := hsq_decomp sStar
      let G : Bool ⊕ P → (U → ZMod 3) := Sum.elim (fun b => if b then DV else fun _ => 1) Gv
      have hU_le : Fintype.card U ≤ Fintype.card (Bool ⊕ P) := by
        apply zmod3_card_le_of_span G
        intro u
        let coeff : Bool ⊕ P → ZMod 3 := Sum.elim (fun b => if b then 1 else DU u) (fun S => 2 * Fc S u)
        refine ⟨coeff, fun v => ?_⟩
        have hind : (if u = v then (1 : ZMod 3) else 0) = (toZ (run u v) - toZ sStar) ^ 2 := by
          split_ifs with huv
          · rw [huv]
            have hna : ¬ accept (run v v) := by
              rw [hrun_acc v v]; exact not_not.mpr rfl
            have hns : run v v ≠ sStar := fun h => hna ((hsStar (run v v)).2 h)
            have hnz : toZ (run v v) - toZ sStar ≠ 0 := by
              intro h; apply hns; apply toZ_inj; exact sub_eq_zero.mp h
            exact (zmod3_sq_eq_one hnz).symm
          · have ha : accept (run u v) := (hrun_acc u v).2 huv
            have hs : run u v = sStar := (hsStar (run u v)).1 ha
            simp [hs]
        rw [hind, hdecomp u v, Fintype.sum_sum_type, Fintype.sum_bool]
        simp [coeff, G, ← Finset.mul_sum, mul_assoc]
        ring
      simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_coe, hP_card, hU_card] at hU_le
      omega
    · obtain ⟨DU, DV, Fc, Gv, hdecomp⟩ := hsq_decomp sStar
      let G : Bool ⊕ P → (U → ZMod 3) := Sum.elim (fun b => if b then DV else fun _ => 1) Gv
      have hU_le : Fintype.card U ≤ Fintype.card (Bool ⊕ P) := by
        apply zmod3_card_le_of_span G
        intro u
        let coeff : Bool ⊕ P → ZMod 3 := Sum.elim (fun b => if b then -1 else 1 - DU u) (fun S => -2 * Fc S u)
        refine ⟨coeff, fun v => ?_⟩
        have hind : (if u = v then (1 : ZMod 3) else 0) = 1 - (toZ (run u v) - toZ sStar) ^ 2 := by
          split_ifs with huv
          · rw [huv]
            have hna : ¬ accept (run v v) := by
              rw [hrun_acc v v]; exact not_not.mpr rfl
            have hs : run v v = sStar := (hsStar (run v v)).1 hna
            simp [hs]
          · have ha : accept (run u v) := (hrun_acc u v).2 huv
            have hns : run u v ≠ sStar := by
              intro h
              have hna : ¬ accept (run u v) := (hsStar (run u v)).2 h
              exact hna ha
            have hnz : toZ (run u v) - toZ sStar ≠ 0 := by
              intro h; apply hns; apply toZ_inj; exact sub_eq_zero.mp h
            rw [zmod3_sq_eq_one hnz]
            ring
        rw [hind, hdecomp u v, Fintype.sum_sum_type, Fintype.sum_bool]
        simp [coeff, G, ← Finset.mul_sum, mul_assoc]
        ring
      simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_coe, hP_card, hU_card] at hU_le
      omega

end Strip

end PEqualNP.Outside.L_lib_3141

theorem PEqualNP.Outside.L_lib_3141 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
  let allowed := fun (x : V → Fin p) => ∀ i, (x i).val / 2 = i.val / 2
  let decides := fun (len : Nat) (rev : Bool) =>
    ∃ (pos : Fin len → V) (start : Fin 3)
      (next : Fin len → Fin p → Fin 3 → Fin 3) (accept : Fin 3 → Prop),
      (rev = true → ∀ j z, Function.Bijective (next j z)) ∧
      ∀ x, allowed x → (F x ↔ accept ((List.finRange len).foldl
        (fun s j => next j (x (pos j)) s) start))
  (∀ len : Nat, decides len true → 2^n ≤ 1 + Nat.choose (len+1) 2) ∧
  (∃ len : Nat, len ≤ 2*(2^(n/2)+2^((n+1)/2)) ∧ decides len true) ∧
  decides (2*n) false) := by
  classical
  intro k n p m V h bottom fits F allowed decides
  have hF : ∀ x : V → Fin p, F x ↔ ¬ Function.Surjective x :=
    fun x => PEqualNP.Outside.L_lib_3141.physIff k x
  have hdec : ∀ len rev, decides len rev ↔
      ∃ (pos : Fin len → Fin (2 * n)) (start : Fin 3)
        (next : Fin len → Fin (2 * n) → Fin 3 → Fin 3) (accept : Fin 3 → Prop),
        (rev = true → ∀ j z, Function.Bijective (next j z)) ∧
        ∀ x, PEqualNP.Outside.L_lib_3141.Strip.allowed n x →
          (¬ Function.Surjective x ↔ accept ((List.finRange len).foldl
            (fun s j => next j (x (pos j)) s) start)) := by
    intro len rev
    constructor
    · rintro ⟨pos, start, next, accept, hbij, hcorr⟩
      refine ⟨pos, start, next, accept, hbij, fun x hx => ?_⟩
      exact (hF x).symm.trans (hcorr x hx)
    · rintro ⟨pos, start, next, accept, hbij, hcorr⟩
      refine ⟨pos, start, next, accept, hbij, fun x hx => ?_⟩
      exact (hF x).trans (hcorr x hx)
  refine ⟨?_, ?_, ?_⟩
  · intro len hlen
    rw [hdec len true] at hlen
    exact PEqualNP.Outside.L_lib_3141.Strip.rev_lower k len hlen
  · obtain ⟨len, hle, hwit⟩ := PEqualNP.Outside.L_lib_3141.Strip.rev_upper k
    refine ⟨len, hle, ?_⟩
    rw [hdec len true]
    exact hwit
  · rw [hdec (2 * n) false]
    exact PEqualNP.Outside.L_lib_3141.Strip.nonrev_decides n
