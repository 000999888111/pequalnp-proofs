import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3102_aux.Foundation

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

end PEqualNP.Outside.L_lib_3102_aux.Foundation

namespace PEqualNP.Outside.L_lib_3102_aux.Foundation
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
end PEqualNP.Outside.L_lib_3102_aux.Foundation

namespace PEqualNP.Outside.L_lib_3102_aux.Foundation
namespace Rd

open Finset

abbrev W (p : Nat) := Fin p → Fin p

def Reader (p q : Nat) [NeZero p] (pos : Fin p → Fin p) (out : W p → Prop) : Prop :=
  ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : W p, out x ↔ reject ((List.range p).foldl
        (fun state i => stepAt i state (x (pos (Fin.ofNat p i)))) start)

def run {p q : Nat} [NeZero p] (pos : Fin p → Fin p) (start : Fin q)
    (stepAt : Nat → Fin q → Fin p → Fin q) (x : W p) (a : Nat) : Fin q :=
  (List.range a).foldl (fun state i => stepAt i state (x (pos (Fin.ofNat p i)))) start

theorem run_zero {p q : Nat} [NeZero p] (pos : Fin p → Fin p) (start : Fin q)
    (stepAt : Nat → Fin q → Fin p → Fin q) (x : W p) : run pos start stepAt x 0 = start := by
  simp [run]

theorem run_succ {p q : Nat} [NeZero p] (pos : Fin p → Fin p) (start : Fin q)
    (stepAt : Nat → Fin q → Fin p → Fin q) (x : W p) (a : Nat) :
    run pos start stepAt x (a+1) = stepAt a (run pos start stepAt x a) (x (pos (Fin.ofNat p a))) := by
  simp [run, List.range_succ, List.foldl_append]

theorem ofNat_val {p : Nat} [NeZero p] (i : Nat) (h : i < p) : (Fin.ofNat p i).val = i := by
  simp [Fin.ofNat, Nat.mod_eq_of_lt h]

def hyb {p : Nat} (pos : Equiv.Perm (Fin p)) (a : Nat) (x y : W p) : W p :=
  fun v => if (pos.symm v).val < a then x v else y v

theorem run_congr {p q : Nat} [NeZero p] (pos : Fin p → Fin p) (start : Fin q)
    (stepAt : Nat → Fin q → Fin p → Fin q) (x z : W p) (a : Nat)
    (h0 : run pos start stepAt x a = run pos start stepAt z a) :
    ∀ b, a ≤ b → (∀ i, a ≤ i → i < b → x (pos (Fin.ofNat p i)) = z (pos (Fin.ofNat p i))) →
      run pos start stepAt x b = run pos start stepAt z b := by
  intro b
  induction b with
  | zero => intro hb _; obtain rfl : a = 0 := by omega
            exact h0
  | succ b ih =>
    intro hb hag
    rcases Nat.lt_or_ge b a with hlt | hge
    · obtain rfl : a = b+1 := by omega
      exact h0
    · rw [run_succ, run_succ, ih hge (fun i h1 h2 => hag i h1 (by omega)), hag b hge (by omega)]

theorem lower {p q : Nat} [NeZero p] (pos : Equiv.Perm (Fin p)) (D : W p → Prop)
    (hR : Reader p q pos D) (a : Nat) (ha : a ≤ p)
    {ι : Type} [Fintype ι] (w : ι → W p)
    (hd : ∀ c c', c ≠ c' → ∃ y, ¬ (D (hyb pos a (w c) y) ↔ D (hyb pos a (w c') y))) :
    Fintype.card ι ≤ q := by
  obtain ⟨start, stepAt, reject, hD⟩ := hR
  have hpre : ∀ x y, run pos start stepAt (hyb pos a x y) a = run pos start stepAt x a := by
    intro x y
    refine run_congr pos start stepAt _ _ 0 (by rw [run_zero, run_zero]) a (Nat.zero_le _) ?_
    intro i _ hi
    simp only [hyb, Equiv.symm_apply_apply, ofNat_val (p := p) i (by omega), if_pos hi]
  have inj : Function.Injective (fun c => run pos start stepAt (w c) a) := by
    intro c c' e
    by_contra hne
    obtain ⟨y, hy⟩ := hd c c' hne
    apply hy
    have e2 : run pos start stepAt (hyb pos a (w c) y) p = run pos start stepAt (hyb pos a (w c') y) p := by
      refine run_congr pos start stepAt _ _ a ?_ p ha ?_
      · rw [hpre, hpre]; exact e
      · intro i h1 h2
        simp only [hyb, Equiv.symm_apply_apply, ofNat_val i h2, if_neg (by omega : ¬ i < a)]
    rw [hD, hD]
    exact Iff.of_eq (congrArg reject e2)
  simpa using Fintype.card_le_of_injective _ inj

theorem card_factor {α β γ : Type} [Nonempty α] [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ x ∈ s, ∀ y ∈ s, g x = g y → f x = f y) :
    (s.image f).card ≤ (s.image g).card := by
  classical
  let pick : β → α := fun b => if hb : ∃ x ∈ s, f x = b then hb.choose else Classical.arbitrary α
  have hp : ∀ b ∈ s.image f, pick b ∈ s ∧ f (pick b) = b := by
    intro b hb
    have hb' : ∃ x ∈ s, f x = b := by simpa using hb
    simp only [pick, dif_pos hb']
    exact hb'.choose_spec
  refine Finset.card_le_card_of_injOn (fun b => g (pick b)) ?_ ?_
  · intro b hb
    exact Finset.mem_image_of_mem g (hp b hb).1
  · intro b1 hb1 b2 hb2 e
    have := h _ (hp b1 hb1).1 _ (hp b2 hb2).1 e
    rw [(hp b1 hb1).2, (hp b2 hb2).2] at this
    exact this

def res {p : Nat} (pos : Equiv.Perm (Fin p)) (D : W p → Prop) (a : Nat) (x : W p) : W p → Prop :=
  fun y => D (hyb pos a x y)

theorem res_step {p : Nat} [NeZero p] (pos : Equiv.Perm (Fin p)) (D : W p → Prop) (a : Nat) (ha : a < p)
    (x : W p) (v : Fin p) :
    res pos D (a+1) (Function.update x (pos (Fin.ofNat p a)) v) =
      fun y => res pos D a x (Function.update y (pos (Fin.ofNat p a)) v) := by
  funext y
  simp only [res]
  congr 1
  funext u
  simp only [hyb]
  by_cases hu : u = pos (Fin.ofNat p a)
  · subst hu
    simp only [Equiv.symm_apply_apply, ofNat_val a ha, Function.update_self]
    simp
  · have hne : (pos.symm u).val ≠ a := by
      intro e
      apply hu
      rw [← e]
      have : Fin.ofNat p (pos.symm u).val = pos.symm u := by
        apply Fin.ext; rw [ofNat_val _ (pos.symm u).isLt]
      rw [this, Equiv.apply_symm_apply]
    rw [Function.update_of_ne hu, Function.update_of_ne hu]
    by_cases h1 : (pos.symm u).val < a
    · rw [if_pos (by omega), if_pos h1]
    · rw [if_neg (by omega), if_neg h1]

theorem upper {p q : Nat} [NeZero p] [DecidableEq (W p → Prop)] (pos : Equiv.Perm (Fin p)) (D : W p → Prop)
    (hq : ∀ a ≤ p, ((Finset.univ : Finset (W p)).image (res pos D a)).card ≤ q) :
    Reader p q pos D := by
  classical
  let R : Nat → Finset (W p → Prop) := fun a => (Finset.univ : Finset (W p)).image (res pos D a)
  have hq1 : 0 < q := by
    have h0 := hq 0 (Nat.zero_le _)
    have : 0 < ((Finset.univ : Finset (W p)).image (res pos D 0)).card :=
      Finset.card_pos.mpr (Finset.univ_nonempty.image _)
    omega
  have he : ∀ a : Nat, ∃ e : (W p → Prop) → Fin q, a ≤ p →
      ∀ r ∈ R a, ∀ r' ∈ R a, e r = e r' → r = r' := by
    intro a
    by_cases ha : a ≤ p
    · obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := ↥(R a)) (β := Fin q)
        (by rw [Fintype.card_coe, Fintype.card_fin]; exact hq a ha)
      refine ⟨fun r => if h : r ∈ R a then emb ⟨r, h⟩ else ⟨0, hq1⟩, fun _ r hr r' hr' e => ?_⟩
      simp only [dif_pos hr, dif_pos hr'] at e
      exact congrArg Subtype.val (emb.injective e)
    · exact ⟨fun _ => ⟨0, hq1⟩, fun h => absurd h ha⟩
  choose e he using he
  let x00 : W p := fun _ => 0
  let stepAt : Nat → Fin q → Fin p → Fin q := fun a s v =>
    if h : ∃ x : W p, e a (res pos D a x) = s then
      e (a+1) (res pos D (a+1) (Function.update h.choose (pos (Fin.ofNat p a)) v))
    else ⟨0, hq1⟩
  let start : Fin q := e 0 (res pos D 0 x00)
  have inv : ∀ x : W p, ∀ a ≤ p, run pos start stepAt x a = e a (res pos D a x) := by
    intro x a
    induction a with
    | zero =>
      intro _
      rw [run_zero]
      congr 1
    | succ a ih =>
      intro ha
      rw [run_succ, ih (by omega)]
      have h : ∃ x' : W p, e a (res pos D a x') = e a (res pos D a x) := ⟨x, rfl⟩
      simp only [stepAt, dif_pos h]
      have hc := h.choose_spec
      have eq : res pos D a h.choose = res pos D a x :=
        he a (by omega) _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hc
      congr 1
      rw [res_step pos D a (by omega), eq]
      have h2 := res_step pos D a (by omega) x (x (pos (Fin.ofNat p a)))
      rw [Function.update_eq_self] at h2
      exact h2.symm
  refine ⟨start, stepAt, fun s => ∃ x, e p (res pos D p x) = s ∧ D x, ?_⟩
  intro x
  have hr := inv x p le_rfl
  have hall : ∀ z y : W p, hyb pos p z y = z := by
    intro z y; funext v; simp [hyb, (pos.symm v).isLt]
  change D x ↔ ∃ x', e p (res pos D p x') = run pos start stepAt x p ∧ D x'
  rw [hr]
  constructor
  · intro hx; exact ⟨x, rfl, hx⟩
  · rintro ⟨x', hx', hD⟩
    have eq := he p le_rfl _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hx'
    have := congrFun eq x
    simp only [res, hall] at this
    exact this ▸ hD

end Rd
end PEqualNP.Outside.L_lib_3102_aux.Foundation

namespace PEqualNP.Outside.L_lib_3102_aux.Foundation
namespace Mt

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def Tgt (E : V → V → Prop) (x : V → V) : Prop := ∀ i, x (x i) = i ∧ (x i = i ∨ E i (x i))

def IsM (E : V → V → Prop) (S : Finset V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S ∧ E e.1 e.2) ∧ ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f

def hybS (S : Finset V) (x y : V → V) : V → V := fun v => if v ∈ S then x v else y v

def cross (S : Finset V) (x : V → V) : Finset (V × V) :=
  (S.filter (fun l => x l ∉ S)).image (fun l => (l, x l))

def ends (M : Finset (V × V)) : Finset V × Finset V := (M.image Prod.fst, M.image Prod.snd)

theorem hyb_in {S : Finset V} {x y : V → V} {v : V} (h : v ∈ S) : hybS S x y v = x v := by
  simp [hybS, h]

theorem hyb_out {S : Finset V} {x y : V → V} {v : V} (h : v ∉ S) : hybS S x y v = y v := by
  simp [hybS, h]

theorem hyb_self (S : Finset V) (x : V → V) : hybS S x x = x := by
  funext v; simp [hybS]

theorem tgt_inj {E : V → V → Prop} {x : V → V} (h : Tgt E x) : Function.Injective x := by
  intro a b e
  have ha := (h a).1
  have hb := (h b).1
  rw [e] at ha
  rw [← ha, hb]

theorem mem_cross {S : Finset V} {x : V → V} {e : V × V} :
    e ∈ cross S x ↔ e.1 ∈ S ∧ x e.1 ∉ S ∧ e.2 = x e.1 := by
  simp only [cross, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨e.1, ⟨h1, h2⟩, Prod.ext rfl h3.symm⟩

theorem cross_isM {E : V → V → Prop} {S : Finset V} {x z : V → V}
    (h : Tgt E (hybS S x z)) : IsM E S (cross S x) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rw [mem_cross] at he
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨h1, by rw [h3]; exact h2, ?_⟩
    have t := (h e.1).2
    rw [hyb_in h1] at t
    rcases t with t | t
    · exact absurd (by rw [t]; exact h1) h2
    · rw [h3]; exact t
  · intro e he f hf hef
    rw [mem_cross] at he hf
    have key : e.1 = f.1 := by
      rcases hef with hef | hef
      · exact hef
      · apply tgt_inj h
        rw [hyb_in he.1, hyb_in hf.1, ← he.2.2, ← hf.2.2, hef]
    have k2 : e.2 = f.2 := by rw [he.2.2, hf.2.2, key]
    exact Prod.ext key k2

theorem cross_agree {S : Finset V} {x x' : V → V} (hc : cross S x = cross S x') {l : V}
    (hl : l ∈ S) (hx : x l ∉ S) : x' l = x l := by
  have : (l, x l) ∈ cross S x' := by rw [← hc, mem_cross]; exact ⟨hl, hx, rfl⟩
  rw [mem_cross] at this
  exact this.2.2.symm

theorem res_det {E : V → V → Prop} {S : Finset V} {x x' z' y : V → V}
    (h0 : Tgt E (hybS S x' z')) (hc : cross S x = cross S x')
    (hy : Tgt E (hybS S x y)) : Tgt E (hybS S x' y) := by
  intro i
  by_cases hi : i ∈ S
  · rw [hyb_in hi]
    have t0 := h0 i
    rw [hyb_in hi] at t0
    refine ⟨?_, t0.2⟩
    by_cases hj : x' i ∈ S
    · rw [hyb_in hj]
      have := t0.1
      rw [hyb_in hj] at this
      exact this
    · rw [hyb_out hj]
      have e1 : x i = x' i := cross_agree hc.symm hi hj
      have t := (hy i).1
      rw [hyb_in hi, e1, hyb_out hj] at t
      exact t
  · rw [hyb_out hi]
    have t := hy i
    rw [hyb_out hi] at t
    refine ⟨?_, t.2⟩
    by_cases hj : y i ∈ S
    · rw [hyb_in hj]
      have t1 := t.1
      rw [hyb_in hj] at t1
      have e1 : x' (y i) = x (y i) := cross_agree hc hj (by rw [t1]; exact hi)
      rw [e1, t1]
    · rw [hyb_out hj]
      have t1 := t.1
      rw [hyb_out hj] at t1
      exact t1

noncomputable def wM (M : Finset (V × V)) (v : V) : V :=
  if h : ∃ e ∈ M, e.1 = v then h.choose.2 else
  if h' : ∃ e ∈ M, e.2 = v then h'.choose.1 else v

theorem wM_fst {E : V → V → Prop} {S : Finset V} {M : Finset (V × V)} (hM : IsM E S M)
    {e : V × V} (he : e ∈ M) : wM M e.1 = e.2 := by
  have h : ∃ f ∈ M, f.1 = e.1 := ⟨e, he, rfl⟩
  simp only [wM, dif_pos h]
  have := hM.2 _ h.choose_spec.1 _ he (Or.inl h.choose_spec.2)
  rw [this]

theorem wM_snd {E : V → V → Prop} {S : Finset V} {M : Finset (V × V)} (hM : IsM E S M)
    {e : V × V} (he : e ∈ M) : wM M e.2 = e.1 := by
  have hn : ¬ ∃ f ∈ M, f.1 = e.2 := by
    rintro ⟨f, hf, h⟩
    exact (hM.1 e he).2.1 (h ▸ (hM.1 f hf).1)
  have h : ∃ f ∈ M, f.2 = e.2 := ⟨e, he, rfl⟩
  simp only [wM, dif_neg hn, dif_pos h]
  have := hM.2 _ h.choose_spec.1 _ he (Or.inr h.choose_spec.2)
  rw [this]

theorem wM_none {M : Finset (V × V)} {v : V}
    (h1 : ¬ ∃ e ∈ M, e.1 = v) (h2 : ¬ ∃ e ∈ M, e.2 = v) : wM M v = v := by
  simp only [wM, dif_neg h1, dif_neg h2]

theorem wM_tgt {E : V → V → Prop} (hEs : ∀ i j, E i j ↔ E j i) {S : Finset V} {M : Finset (V × V)}
    (hM : IsM E S M) : Tgt E (wM M) := by
  intro i
  by_cases h1 : ∃ e ∈ M, e.1 = i
  · obtain ⟨e, he, rfl⟩ := h1
    rw [wM_fst hM he, wM_snd hM he]
    exact ⟨rfl, Or.inr (hM.1 e he).2.2⟩
  · by_cases h2 : ∃ e ∈ M, e.2 = i
    · obtain ⟨e, he, rfl⟩ := h2
      rw [wM_snd hM he, wM_fst hM he]
      exact ⟨rfl, Or.inr ((hEs _ _).1 (hM.1 e he).2.2)⟩
    · rw [wM_none h1 h2, wM_none h1 h2]
      exact ⟨rfl, Or.inl rfl⟩

theorem cross_wM {E : V → V → Prop} {S : Finset V} {M : Finset (V × V)}
    (hM : IsM E S M) : cross S (wM M) = M := by
  ext e
  rw [mem_cross]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hf : ∃ f ∈ M, f.1 = e.1
    · obtain ⟨f, hfM, hfe⟩ := hf
      have := wM_fst hM hfM
      rw [hfe] at this
      have : e = f := Prod.ext hfe.symm (by rw [h3, this])
      exact this ▸ hfM
    · by_cases hg : ∃ f ∈ M, f.2 = e.1
      · obtain ⟨f, hfM, hfe⟩ := hg
        exact absurd (hfe ▸ h1) (hM.1 f hfM).2.1
      · rw [wM_none hf hg] at h2
        exact absurd h1 h2
  · intro he
    rw [wM_fst hM he]
    exact ⟨(hM.1 e he).1, (hM.1 e he).2.1, rfl⟩

theorem not_tgt_mix {E : V → V → Prop} {S : Finset V} {M M' : Finset (V × V)}
    (hM : IsM E S M) (hM' : IsM E S M') {e : V × V} (he : e ∈ M) (he' : e ∉ M') :
    ¬ Tgt E (hybS S (wM M') (wM M)) := by
  intro ht
  have hr : hybS S (wM M') (wM M) e.2 = e.1 := by
    rw [hyb_out (hM.1 e he).2.1, wM_snd hM he]
  have t := (ht e.2).1
  rw [hr, hyb_in (hM.1 e he).1] at t
  apply he'
  rw [← cross_wM hM', mem_cross]
  refine ⟨(hM.1 e he).1, by rw [t]; exact (hM.1 e he).2.1, t.symm⟩

theorem distinguish {E : V → V → Prop} {S : Finset V} {M M' : Finset (V × V)}
    (hEs : ∀ i j, E i j ↔ E j i) (hM : IsM E S M) (hM' : IsM E S M') (hne : M ≠ M') :
    ∃ y, ¬ (Tgt E (hybS S (wM M) y) ↔ Tgt E (hybS S (wM M') y)) := by
  by_cases h : ∃ e ∈ M, e ∉ M'
  · obtain ⟨e, he, he'⟩ := h
    refine ⟨wM M, fun hiff => not_tgt_mix hM hM' he he' (hiff.1 ?_)⟩
    rw [hyb_self]; exact wM_tgt hEs hM
  · have h2 : ∃ e ∈ M', e ∉ M := by
      by_contra h2
      apply hne
      ext e
      constructor
      · intro he; by_contra he'; exact h ⟨e, he, he'⟩
      · intro he; by_contra he'; exact h2 ⟨e, he, he'⟩
    obtain ⟨e, he, he'⟩ := h2
    refine ⟨wM M', fun hiff => not_tgt_mix hM' hM he he' (hiff.2 ?_)⟩
    rw [hyb_self]; exact wM_tgt hEs hM'

theorem dead_two {S : Finset V} {s1 s2 : V} (h1 : s1 ∈ S) (h2 : s2 ∈ S) (hne : s1 ≠ s2)
    (c : V) (y : V → V) : ¬ Function.Injective (hybS S (fun _ => c) y) := by
  intro hi
  apply hne
  apply hi
  rw [hyb_in h1, hyb_in h2]

theorem dead_one_tgt {E : V → V → Prop} {S : Finset V} {s v : V} (hs : s ∈ S) (hv : v ≠ s)
    (hE : ¬ E s v) (y : V → V) : ¬ Tgt E (hybS S (fun _ => v) y) := by
  intro ht
  have := (ht s).2
  rw [hyb_in hs] at this
  rcases this with h | h
  · exact hv h
  · exact hE h

theorem ends_cross (S : Finset V) (x : V → V) :
    ends (cross S x) = (S.filter (fun l => x l ∉ S), (S.filter (fun l => x l ∉ S)).image x) := by
  simp only [ends, cross, Finset.image_image]
  congr 1
  · ext v; simp

theorem ends_eq_of_surj {E : V → V → Prop} {S : Finset V} {x z : V → V}
    (hx : Tgt E x) (hz : Tgt E z) (hs : Function.Surjective (hybS S x z)) :
    ends (cross S x) = ends (cross S z) := by
  rw [ends_cross, ends_cross]
  set L := S.filter (fun l => x l ∉ S) with hL
  set L' := S.filter (fun l => z l ∉ S) with hL'
  have sub1 : L ⊆ L' := by
    intro l hl
    rw [hL, Finset.mem_filter] at hl
    rw [hL', Finset.mem_filter]
    obtain ⟨v, hv⟩ := hs l
    by_cases hvS : v ∈ S
    · rw [hyb_in hvS] at hv
      have := (hx v).1
      rw [hv] at this
      exact absurd (this ▸ hvS) hl.2
    · rw [hyb_out hvS] at hv
      have := (hz v).1
      rw [hv] at this
      exact ⟨hl.1, by rw [this]; exact hvS⟩
  have sub2 : L'.image z ⊆ L.image x := by
    intro r hr
    rw [Finset.mem_image] at hr ⊢
    obtain ⟨l', hl', rfl⟩ := hr
    rw [hL', Finset.mem_filter] at hl'
    obtain ⟨v, hv⟩ := hs (z l')
    by_cases hvS : v ∈ S
    · rw [hyb_in hvS] at hv
      refine ⟨v, ?_, hv⟩
      rw [hL, Finset.mem_filter]
      exact ⟨hvS, by rw [hv]; exact hl'.2⟩
    · rw [hyb_out hvS] at hv
      have := tgt_inj hz hv
      exact absurd (this ▸ hl'.1) hvS
  have c1 : (L.image x).card = L.card := Finset.card_image_of_injective _ (tgt_inj hx)
  have c2 : (L'.image z).card = L'.card := Finset.card_image_of_injective _ (tgt_inj hz)
  have k1 := Finset.card_le_card sub1
  have k2 := Finset.card_le_card sub2
  have e1 : L = L' := Finset.eq_of_subset_of_card_le sub1 (by omega)
  have e2 : L'.image z = L.image x := Finset.eq_of_subset_of_card_le sub2 (by omega)
  rw [e1, e2, ← e1]

theorem dead_one_surj {E : V → V → Prop} {S : Finset V} {s v : V} (hS : ∀ u, u ∈ S ↔ u = s)
    (hv : v ≠ s) (hE : ¬ E s v) {w : V → V} (hw : Tgt E w) :
    ¬ Function.Surjective (hybS S (fun _ => v) w) := by
  intro hs
  have hi := Finite.injective_iff_surjective.mpr hs
  have hsS : s ∈ S := (hS s).2 rfl
  have hvS : v ∉ S := fun h => hv ((hS v).1 h)
  have e0 : hybS S (fun _ => v) w s = v := hyb_in hsS
  have e1 : hybS S (fun _ => v) w v = w v := hyb_out hvS
  by_cases h1 : w v = v
  · exact hv (hi (by rw [e0, e1, h1]))
  · by_cases h2 : w v ∈ S
    · have h3 : w v = s := (hS _).1 h2
      have h4 : w s = v := by rw [← h3]; exact (hw v).1
      have := (hw s).2
      rw [h4] at this
      rcases this with h | h
      · exact hv h
      · exact hE h
    · have e2 : hybS S (fun _ => v) w (w v) = v := by rw [hyb_out h2]; exact (hw v).1
      have := hi (e2.trans e0.symm)
      exact h2 (this ▸ hsS)

theorem image_tgt {E : V → V → Prop} {S : Finset V} {x : V → V} (hx : Tgt E x) :
    S.image x = (S \ (ends (cross S x)).1) ∪ (ends (cross S x)).2 := by
  rw [ends_cross]
  ext v
  simp only [Finset.mem_image, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro ⟨l, hl, rfl⟩
    by_cases h : x l ∈ S
    · left
      refine ⟨h, fun hh => hh.2 ?_⟩
      rw [(hx l).1]; exact hl
    · right
      exact ⟨l, ⟨hl, h⟩, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨l, ⟨hl, _⟩, rfl⟩)
    · have : x v ∈ S := by
        by_contra hh; exact h2 ⟨h1, hh⟩
      exact ⟨x v, this, (hx v).1⟩
    · exact ⟨l, hl, rfl⟩

end Mt
end PEqualNP.Outside.L_lib_3102_aux.Foundation

namespace PEqualNP.Outside.L_lib_3102_aux.Foundation
namespace Mn

open Finset Rd Mt

theorem hyb_self' {p : Nat} (pos : Equiv.Perm (Fin p)) (a : Nat) (x : W p) : hyb pos a x x = x := by
  funext v; simp [hyb]

theorem lower_opt {p q : Nat} [NeZero p] (pos : Equiv.Perm (Fin p)) (D : W p → Prop)
    (hR : Reader p q pos D) (a : Nat) (ha : a ≤ p) {κ : Type} [Fintype κ] (w : κ → W p) (d : W p)
    (hw : ∀ k, D (w k)) (hdead : ∀ k, ¬ D (hyb pos a d (w k)))
    (hd : ∀ k k', k ≠ k' → ∃ y, ¬ (D (hyb pos a (w k) y) ↔ D (hyb pos a (w k') y))) :
    Fintype.card κ + 1 ≤ q := by
  have := lower pos D hR a ha (ι := Option κ) (fun o => o.elim d w) ?_
  · simpa using this
  · intro c c' hne
    rcases c with _ | k <;> rcases c' with _ | k'
    · exact absurd rfl hne
    · refine ⟨w k', fun h => hdead k' (h.2 ?_)⟩
      simp only [Option.elim]; rw [hyb_self']; exact hw k'
    · refine ⟨w k, fun h => hdead k (h.1 ?_)⟩
      simp only [Option.elim]; rw [hyb_self']; exact hw k
    · exact hd k k' (fun e => hne (by rw [e]))

def FitsQ (p q : Nat) (g : Nat → Nat) : Prop :=
  min p (g 1 + 1) ≤ q ∧ ∀ a : Nat, 2 ≤ a → a ≤ p → g a + 1 ≤ q

theorem fitsQ_upper {p q : Nat} [NeZero p] [DecidableEq (W p → Prop)] (hp : 2 ≤ p) (pos : Equiv.Perm (Fin p)) (D : W p → Prop)
    (g : Nat → Nat) (hg : ∀ a ≤ p, ((Finset.univ : Finset (W p)).image (res pos D a)).card ≤ g a + 1)
    (hf : FitsQ p q g) : Reader p q pos D := by
  have hq1 : 1 ≤ q := by have := hf.2 p hp le_rfl; omega
  apply upper
  intro a ha
  rcases Nat.lt_or_ge a 2 with h2 | h2
  · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · have := card_factor (Finset.univ : Finset (W p)) (res pos D 0) (fun _ => ()) (by
        intro x _ y _ _
        have h0 : ∀ x z : W p, hyb pos 0 x z = z := fun x z => by funext v; simp [hyb]
        funext z
        simp only [res, h0])
      have h1 : ((Finset.univ : Finset (W p)).image (fun _ => ())).card ≤ 1 := by
        simpa using Finset.card_le_univ ((Finset.univ : Finset (W p)).image (fun _ => ()))
      omega
    · have hp0 : 0 < p := by omega
      have := card_factor (Finset.univ : Finset (W p)) (res pos D 1) (fun x => x (pos ⟨0, hp0⟩)) (by
        intro x _ y _ e
        funext z
        simp only [res]
        congr 1
        funext v
        simp only [hyb]
        by_cases hv : (pos.symm v).val < 1
        · have : v = pos ⟨0, hp0⟩ := by
            rw [← Equiv.apply_symm_apply pos v]; congr 1; apply Fin.ext; simp only; omega
          rw [if_pos hv, if_pos hv, this, e]
        · rw [if_neg hv, if_neg hv])
      have h1 : ((Finset.univ : Finset (W p)).image (fun x => x (pos ⟨0, hp0⟩))).card ≤ p := by
        simpa using Finset.card_le_univ ((Finset.univ : Finset (W p)).image (fun x => x (pos ⟨0, hp0⟩)))
      have h3 := hg 1 ha
      have h4 := hf.1
      have : min p (g 1 + 1) = p ∨ min p (g 1 + 1) = g 1 + 1 := by omega
      omega
  · exact (hg a ha).trans (hf.2 a h2 ha)

section
variable {p : Nat} [NeZero p] (pos : Equiv.Perm (Fin p)) (S : Nat → Finset (Fin p))
  (hS : ∀ b v, v ∈ S b ↔ (pos.symm v).val < b)

include hS

theorem hyb_eq (a : Nat) (x y : W p) : hyb pos a x y = hybS (S a) x y := by
  funext v; simp only [hyb, hybS, hS]

theorem S_one (hp : 0 < p) : ∀ u, u ∈ S 1 ↔ u = pos ⟨0, hp⟩ := by
  intro u
  rw [hS]
  constructor
  · intro h; rw [← Equiv.apply_symm_apply pos u]; congr 1; apply Fin.ext; simp only; omega
  · rintro rfl; simp

theorem S_two (hp : 2 ≤ p) (a : Nat) (ha : 2 ≤ a) :
    pos ⟨0, by omega⟩ ∈ S a ∧ pos ⟨1, by omega⟩ ∈ S a ∧ pos ⟨0, by omega⟩ ≠ pos ⟨1, by omega⟩ := by
  refine ⟨by rw [hS]; simp; omega, by rw [hS]; simp; omega, ?_⟩
  intro e
  have := congrArg Fin.val (pos.injective e)
  simp at this

theorem S_mono {a b : Nat} (h : b ≤ a) : S b ⊆ S a := by
  intro v hv; rw [hS] at hv ⊢; omega

theorem S_all : ∀ v, v ∈ S p := by
  intro v; rw [hS]; exact (pos.symm v).isLt

end

theorem tgt_res_bound {p : Nat} [NeZero p] [DecidableEq (W p → Prop)] (pos : Equiv.Perm (Fin p)) (S : Nat → Finset (Fin p))
    (hS : ∀ b v, v ∈ S b ↔ (pos.symm v).val < b) (E : Fin p → Fin p → Prop)
    (MS : Nat → Finset (Finset (Fin p × Fin p))) (hMS : ∀ b M, M ∈ MS b ↔ IsM E (S b) M)
    (a : Nat) :
    ((Finset.univ : Finset (W p)).image (res pos (Tgt E) a)).card ≤ (MS a).card + 1 := by
  classical
  let φ : W p → Option (Finset (Fin p × Fin p)) := fun x =>
    if ∃ z, Tgt E (hybS (S a) x z) then some (cross (S a) x) else none
  have h1 := card_factor (Finset.univ : Finset (W p)) (res pos (Tgt E) a) φ (by
    intro x _ x' _ e
    funext y
    simp only [res]
    rw [hyb_eq pos S hS, hyb_eq pos S hS]
    apply propext
    by_cases hx : ∃ z, Tgt E (hybS (S a) x z)
    · by_cases hx' : ∃ z, Tgt E (hybS (S a) x' z)
      · simp only [φ, if_pos hx, if_pos hx', Option.some.injEq] at e
        obtain ⟨z, hz⟩ := hx
        obtain ⟨z', hz'⟩ := hx'
        exact ⟨fun h => res_det hz' e h, fun h => res_det hz e.symm h⟩
      · simp only [φ, if_pos hx, if_neg hx'] at e
        exact absurd e (by simp)
    · by_cases hx' : ∃ z, Tgt E (hybS (S a) x' z)
      · simp only [φ, if_neg hx, if_pos hx'] at e
        exact absurd e (by simp)
      · exact ⟨fun h => absurd ⟨y, h⟩ hx, fun h => absurd ⟨y, h⟩ hx'⟩)
  have h2 : (Finset.univ : Finset (W p)).image φ ⊆ insert none ((MS a).image some) := by
    intro o ho
    rw [Finset.mem_image] at ho
    obtain ⟨x, _, rfl⟩ := ho
    by_cases hx : ∃ z, Tgt E (hybS (S a) x z)
    · simp only [φ, if_pos hx]
      apply Finset.mem_insert_of_mem
      obtain ⟨z, hz⟩ := hx
      exact Finset.mem_image_of_mem _ ((hMS a _).2 (cross_isM hz))
    · simp only [φ, if_neg hx]
      exact Finset.mem_insert_self _ _
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_insert_le none ((MS a).image some)
  have h5 := Finset.card_image_le (s := MS a) (f := some)
  omega

end Mn
end PEqualNP.Outside.L_lib_3102_aux.Foundation

namespace PEqualNP.Outside.L_lib_3102_aux.Foundation
namespace Mn

open Finset Rd Mt

theorem cov_dist {p : Nat} {E : Fin p → Fin p → Prop} (hEs : ∀ i j, E i j ↔ E j i)
    {S : Finset (Fin p)} {D : W p → Prop} (hT : ∀ x, Tgt E x → D x)
    (hD : ∀ x, D x → Function.Surjective x) {M M' : Finset (Fin p × Fin p)}
    (hM : IsM E S M) (hM' : IsM E S M') (hne : ends M ≠ ends M') :
    ∃ y, ¬ (D (hybS S (wM M) y) ↔ D (hybS S (wM M') y)) := by
  refine ⟨wM M', fun h => hne ?_⟩
  have hs := hD _ (h.2 (by rw [hyb_self]; exact hT _ (wM_tgt hEs hM')))
  have := ends_eq_of_surj (wM_tgt hEs hM) (wM_tgt hEs hM') hs
  rwa [cross_wM hM, cross_wM hM'] at this

section
variable {p : Nat} [NeZero p] (hp : 2 ≤ p) (pos : Equiv.Perm (Fin p)) (S : Nat → Finset (Fin p))
  (hS : ∀ b v, v ∈ S b ↔ (pos.symm v).val < b) (E : Fin p → Fin p → Prop)
  (hEs : ∀ i j, E i j ↔ E j i)

noncomputable def Mv (s v : Fin p) : Finset (Fin p × Fin p) := if v = s then ∅ else {(s, v)}

include hS in
theorem Mv_isM (hp0 : 0 < p) (hdead : ¬ ∃ v, v ≠ pos ⟨0, hp0⟩ ∧ ¬ E (pos ⟨0, hp0⟩) v) (v : Fin p) :
    IsM E (S 1) (Mv (pos ⟨0, hp0⟩) v) := by
  have hS1 := S_one pos S hS hp0
  by_cases hv : v = pos ⟨0, hp0⟩
  · simp only [Mv, if_pos hv]; exact ⟨by simp, by simp⟩
  · simp only [Mv, if_neg hv]
    refine ⟨?_, ?_⟩
    · intro e he; rw [Finset.mem_singleton] at he; subst he
      exact ⟨(hS1 _).2 rfl, fun h => hv ((hS1 v).1 h), by by_contra hE; exact hdead ⟨v, hv, hE⟩⟩
    · intro e he f hf _; rw [Finset.mem_singleton] at he hf; rw [he, hf]

theorem Mv_ends (s : Fin p) (v v' : Fin p) (h : ends (Mv s v) = ends (Mv s v')) : v = v' := by
  by_cases hv : v = s <;> by_cases hv' : v' = s
  · rw [hv, hv']
  · simp [Mv, ends, hv, hv'] at h
  · simp [Mv, ends, hv, hv'] at h
  · simpa [Mv, ends, hv, hv'] using h

include hp hS hEs in
theorem tgt_lower (hR : Reader p q pos (Tgt E))
    (MS : Nat → Finset (Finset (Fin p × Fin p))) (hMS : ∀ b M, M ∈ MS b ↔ IsM E (S b) M) :
    FitsQ p q (fun b => (MS b).card) := by
  have hp0 : 0 < p := by omega
  have hS1 := S_one pos S hS hp0
  constructor
  · by_cases hdead : ∃ v, v ≠ pos ⟨0, hp0⟩ ∧ ¬ E (pos ⟨0, hp0⟩) v
    · obtain ⟨v, hv, hE⟩ := hdead
      have := lower_opt pos (Tgt E) hR 1 (by omega) (κ := {M // M ∈ MS 1}) (fun k => wM k.1)
        (fun _ => v)
        (fun k => wM_tgt hEs ((hMS 1 k.1).1 k.2))
        (fun k => by rw [hyb_eq pos S hS]; exact dead_one_tgt ((hS1 _).2 rfl) hv hE _)
        (fun k k' hne => by
          obtain ⟨y, hy⟩ := distinguish hEs ((hMS 1 _).1 k.2) ((hMS 1 _).1 k'.2)
            (fun e => hne (Subtype.ext e))
          exact ⟨y, by rw [hyb_eq pos S hS, hyb_eq pos S hS]; exact hy⟩)
      rw [Fintype.card_coe] at this
      exact le_trans (min_le_right _ _) this
    · have := lower pos (Tgt E) hR 1 (by omega) (ι := Fin p) (fun v => wM (Mv (pos ⟨0, hp0⟩) v))
        (fun v v' hne => by
          obtain ⟨y, hy⟩ := distinguish hEs (Mv_isM pos S hS E hp0 hdead v)
            (Mv_isM pos S hS E hp0 hdead v')
            (fun e => hne (Mv_ends _ v v' (by rw [e])))
          exact ⟨y, by rw [hyb_eq pos S hS, hyb_eq pos S hS]; exact hy⟩)
      rw [Fintype.card_fin] at this
      exact le_trans (min_le_left _ _) this
  · intro a h2 ha
    obtain ⟨m0, m1, mne⟩ := S_two pos S hS hp a h2
    have := lower_opt pos (Tgt E) hR a ha (κ := {M // M ∈ MS a}) (fun k => wM k.1)
      (fun _ => pos ⟨0, by omega⟩)
      (fun k => wM_tgt hEs ((hMS a k.1).1 k.2))
      (fun k => by
        rw [hyb_eq pos S hS]
        intro ht
        exact dead_two m0 m1 mne _ _ (tgt_inj ht))
      (fun k k' hne => by
        obtain ⟨y, hy⟩ := distinguish hEs ((hMS a _).1 k.2) ((hMS a _).1 k'.2)
          (fun e => hne (Subtype.ext e))
        exact ⟨y, by rw [hyb_eq pos S hS, hyb_eq pos S hS]; exact hy⟩)
    rw [Fintype.card_coe] at this
    exact this

include hp hS hEs in
theorem cov_lower (D : W p → Prop) (hR : Reader p q pos D) (hT : ∀ x, Tgt E x → D x)
    (hD : ∀ x, D x → Function.Surjective x)
    (MS : Nat → Finset (Finset (Fin p × Fin p))) (hMS : ∀ b M, M ∈ MS b ↔ IsM E (S b) M)
    (ES : Nat → Finset (Finset (Fin p) × Finset (Fin p)))
    (hES : ∀ b LR, LR ∈ ES b ↔ ∃ M ∈ MS b, ends M = LR) :
    FitsQ p q (fun b => (ES b).card) := by
  have hp0 : 0 < p := by omega
  have hS1 := S_one pos S hS hp0
  have pick : ∀ b, ∀ k : {LR // LR ∈ ES b}, ∃ M, M ∈ MS b ∧ ends M = k.1 := by
    intro b k
    obtain ⟨M, hM, he⟩ := (hES b k.1).1 k.2
    exact ⟨M, hM, he⟩
  choose Mof hMof using pick
  have hne_of : ∀ b (k k' : {LR // LR ∈ ES b}), k ≠ k' → ends (Mof b k) ≠ ends (Mof b k') := by
    intro b k k' hne e
    apply hne
    apply Subtype.ext
    rw [← (hMof b k).2, ← (hMof b k').2, e]
  constructor
  · by_cases hdead : ∃ v, v ≠ pos ⟨0, hp0⟩ ∧ ¬ E (pos ⟨0, hp0⟩) v
    · obtain ⟨v, hv, hE⟩ := hdead
      have := lower_opt pos D hR 1 (by omega) (κ := {LR // LR ∈ ES 1}) (fun k => wM (Mof 1 k))
        (fun _ => v)
        (fun k => hT _ (wM_tgt hEs ((hMS 1 _).1 (hMof 1 k).1)))
        (fun k hk => by
          rw [hyb_eq pos S hS] at hk
          exact dead_one_surj hS1 hv hE (wM_tgt hEs ((hMS 1 _).1 (hMof 1 k).1)) (hD _ hk))
        (fun k k' hne => by
          obtain ⟨y, hy⟩ := cov_dist hEs hT hD ((hMS 1 _).1 (hMof 1 k).1)
            ((hMS 1 _).1 (hMof 1 k').1) (hne_of 1 k k' hne)
          exact ⟨y, by rw [hyb_eq pos S hS, hyb_eq pos S hS]; exact hy⟩)
      rw [Fintype.card_coe] at this
      exact le_trans (min_le_right _ _) this
    · have := lower pos D hR 1 (by omega) (ι := Fin p) (fun v => wM (Mv (pos ⟨0, hp0⟩) v))
        (fun v v' hne => by
          obtain ⟨y, hy⟩ := cov_dist hEs hT hD (Mv_isM pos S hS E hp0 hdead v)
            (Mv_isM pos S hS E hp0 hdead v')
            (fun e => hne (Mv_ends _ v v' e))
          exact ⟨y, by rw [hyb_eq pos S hS, hyb_eq pos S hS]; exact hy⟩)
      rw [Fintype.card_fin] at this
      exact le_trans (min_le_left _ _) this
  · intro a h2 ha
    obtain ⟨m0, m1, mne⟩ := S_two pos S hS hp a h2
    have := lower_opt pos D hR a ha (κ := {LR // LR ∈ ES a}) (fun k => wM (Mof a k))
      (fun _ => pos ⟨0, by omega⟩)
      (fun k => hT _ (wM_tgt hEs ((hMS a _).1 (hMof a k).1)))
      (fun k hk => by
        rw [hyb_eq pos S hS] at hk
        exact dead_two m0 m1 mne _ _ (Finite.injective_iff_surjective.mpr (hD _ hk)))
      (fun k k' hne => by
        obtain ⟨y, hy⟩ := cov_dist hEs hT hD ((hMS a _).1 (hMof a k).1)
          ((hMS a _).1 (hMof a k').1) (hne_of a k k' hne)
        exact ⟨y, by rw [hyb_eq pos S hS, hyb_eq pos S hS]; exact hy⟩)
    rw [Fintype.card_coe] at this
    exact this

include hS in
theorem img_low {a b : Nat} (h : b ≤ a) (x y : W p) :
    (S b).image (hybS (S a) x y) = (S b).image x := by
  apply Finset.image_congr
  intro v hv
  exact hyb_in (S_mono pos S hS h hv)

theorem img_high {T U : Finset (Fin p)} (h : T ⊆ U) (x y : W p) :
    U.image (hybS T x y) = T.image x ∪ (U \ T).image y := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset h]
  rw [Finset.image_union]
  congr 1
  · apply Finset.image_congr; intro v hv; exact hyb_in hv
  · apply Finset.image_congr; intro v hv; exact hyb_out (Finset.mem_sdiff.1 hv).2

include hS in
theorem cov_res_bound [DecidableEq (W p → Prop)] (Z : Nat → Finset (Finset (Fin p))) (a : Nat) (ha : a ≤ p) :
    ((Finset.univ : Finset (W p)).image
      (res pos (fun x => ∀ b ≤ p, (S b).image x ∈ Z b) a)).card ≤ (Z a).card + 1 := by
  classical
  let φ : W p → Option (Finset (Fin p)) := fun x =>
    if ∀ b ≤ a, (S b).image x ∈ Z b then some ((S a).image x) else none
  have h1 := card_factor (Finset.univ : Finset (W p))
      (res pos (fun x => ∀ b ≤ p, (S b).image x ∈ Z b) a) φ (by
    intro x _ x' _ e
    funext y
    simp only [res]
    rw [hyb_eq pos S hS, hyb_eq pos S hS]
    apply propext
    by_cases hx : ∀ b ≤ a, (S b).image x ∈ Z b
    · by_cases hx' : ∀ b ≤ a, (S b).image x' ∈ Z b
      · simp only [φ, if_pos hx, if_pos hx', Option.some.injEq] at e
        refine forall_congr' fun b => imp_congr_right fun _ => ?_
        by_cases hba : b ≤ a
        · rw [img_low pos S hS hba, img_low pos S hS hba]
          exact iff_of_true (hx b hba) (hx' b hba)
        · rw [img_high (S_mono pos S hS (by omega)), img_high (S_mono pos S hS (by omega)), e]
      · simp only [φ, if_pos hx, if_neg hx'] at e
        exact absurd e (by simp)
    · by_cases hx' : ∀ b ≤ a, (S b).image x' ∈ Z b
      · simp only [φ, if_neg hx, if_pos hx'] at e
        exact absurd e (by simp)
      · refine iff_of_false (fun h => hx fun b hb => ?_) (fun h => hx' fun b hb => ?_)
        · have := h b (by omega); rwa [img_low pos S hS hb] at this
        · have := h b (by omega); rwa [img_low pos S hS hb] at this)
  have h2 : (Finset.univ : Finset (W p)).image φ ⊆ insert none ((Z a).image some) := by
    intro o ho
    rw [Finset.mem_image] at ho
    obtain ⟨x, _, rfl⟩ := ho
    by_cases hx : ∀ b ≤ a, (S b).image x ∈ Z b
    · simp only [φ, if_pos hx]
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image_of_mem _ (hx a le_rfl)
    · simp only [φ, if_neg hx]
      exact Finset.mem_insert_self _ _
  have h3 := Finset.card_le_card h2
  have h4 := Finset.card_insert_le none ((Z a).image some)
  have h5 := Finset.card_image_le (s := Z a) (f := some)
  omega

include hp hS hEs in
theorem cov_upper
    (MS : Nat → Finset (Finset (Fin p × Fin p))) (hMS : ∀ b M, M ∈ MS b ↔ IsM E (S b) M)
    (ES : Nat → Finset (Finset (Fin p) × Finset (Fin p)))
    (hES : ∀ b LR, LR ∈ ES b ↔ ∃ M ∈ MS b, ends M = LR)
    (hf : FitsQ p q (fun b => (ES b).card)) :
    ∃ D : W p → Prop, Reader p q pos D ∧ ∀ x, (Tgt E x → D x) ∧ (D x → Function.Surjective x) := by
  classical
  let Z : Nat → Finset (Finset (Fin p)) := fun b => (ES b).image (fun LR => S b \ LR.1 ∪ LR.2)
  refine ⟨fun x => ∀ b ≤ p, (S b).image x ∈ Z b, ?_, fun x => ⟨?_, ?_⟩⟩
  · refine fitsQ_upper hp pos _ (fun b => (ES b).card) (fun a ha => ?_) hf
    have := cov_res_bound pos S hS Z a ha
    have h5 : (Z a).card ≤ (ES a).card := Finset.card_image_le
    omega
  · intro hx b _
    rw [image_tgt hx]
    exact Finset.mem_image.2 ⟨_, (hES b _).2 ⟨cross (S b) x,
      (hMS b _).2 (cross_isM (z := x) (by rw [hyb_self]; exact hx)), rfl⟩, rfl⟩
  · intro h
    have := h p le_rfl
    rw [Finset.mem_image] at this
    obtain ⟨LR, hLR, heq⟩ := this
    obtain ⟨M, hM, rfl⟩ := (hES p LR).1 hLR
    have hM0 : M = ∅ := Finset.eq_empty_of_forall_notMem
      (fun e he => (((hMS p M).1 hM).1 e he).2.1 (S_all pos S hS _))
    subst hM0
    simp only [ends, Finset.image_empty, Finset.sdiff_empty, Finset.union_empty] at heq
    intro v
    have hv : v ∈ (S p).image x := heq ▸ S_all pos S hS v
    obtain ⟨l, _, hl⟩ := Finset.mem_image.1 hv
    exact ⟨l, hl⟩

end

end Mn
end PEqualNP.Outside.L_lib_3102_aux.Foundation

namespace PEqualNP.Outside.L_lib_3102_aux.Foundation
namespace Cy

open Finset Mt

variable {V : Type} [Fintype V] [DecidableEq V]

def Cycle (E : V → V → Prop) (S : Finset V) : Prop := ∃ t : Nat, ∃ l r : Fin (t+2) → V,
  Function.Injective l ∧ Function.Injective r ∧ ∀ i,
  l i ∈ S ∧ r i ∉ S ∧ E (l i) (r i) ∧ E (l (Fin.ofNat (t+2) (i.val+1))) (r i)

theorem sc_val (t : Nat) (i : Fin (t+2)) :
    (Fin.ofNat (t+2) (i.val+1)).val = if i.val + 1 = t+2 then 0 else i.val+1 := by
  simp only [Fin.ofNat]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem sc_inj (t : Nat) : Function.Injective (fun i : Fin (t+2) => Fin.ofNat (t+2) (i.val+1)) := by
  intro i j e
  have := congrArg Fin.val e
  simp only at this
  rw [sc_val, sc_val] at this
  apply Fin.ext
  split_ifs at this <;> omega

theorem cycle_not_inj {E : V → V → Prop} {S : Finset V} (hc : Cycle E S) :
    ∃ M1 M2, IsM E S M1 ∧ IsM E S M2 ∧ ends M1 = ends M2 ∧ M1 ≠ M2 := by
  obtain ⟨t, l, r, hl, hr, h⟩ := hc
  let sc : Fin (t+2) → Fin (t+2) := fun i => Fin.ofNat (t+2) (i.val+1)
  have hsc : Function.Injective sc := sc_inj t
  have hss : Function.Surjective sc := Finite.injective_iff_surjective.1 hsc
  refine ⟨Finset.univ.image (fun i => (l i, r i)), Finset.univ.image (fun i => (l (sc i), r i)),
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    exact ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩
  · intro e he f hf hef
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hf
    have : i = j := by
      rcases hef with e1 | e1
      · exact hl e1
      · exact hr e1
    rw [this]
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    exact ⟨(h (sc i)).1, (h i).2.1, (h i).2.2.2⟩
  · intro e he f hf hef
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hf
    have : i = j := by
      rcases hef with e1 | e1
      · exact hsc (hl e1)
      · exact hr e1
    rw [this]
  · simp only [ends, Finset.image_image]
    congr 1
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hss i
      exact ⟨j, by rw [hj]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨sc i, rfl⟩
  · intro e
    have : (l 0, r 0) ∈ Finset.univ.image (fun i => (l (sc i), r i)) := by
      rw [← e]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 this
    have h1 : i = 0 := hr (congrArg Prod.snd hi)
    have h2 : sc i = 0 := hl (congrArg Prod.fst hi)
    rw [h1] at h2
    have := congrArg Fin.val h2
    simp only [sc] at this
    rw [sc_val] at this
    simp at this

theorem core_cycle {E : V → V → Prop} {S : Finset V} {M1 M2 : Finset (V × V)}
    (hM1 : IsM E S M1) (hM2 : IsM E S M2) (hends : ends M1 = ends M2)
    {e0 : V × V} (h1 : e0 ∈ M1) (h2 : e0 ∉ M2) : Cycle E S := by
  have hfst : M1.image Prod.fst = M2.image Prod.fst := congrArg Prod.fst hends
  have hsnd : M1.image Prod.snd = M2.image Prod.snd := congrArg Prod.snd hends
  let L := M1.image Prod.fst
  let φ : V → V := fun v => if v ∈ L then wM M2 (wM M1 v) else v
  have edge1 : ∀ v ∈ L, (v, wM M1 v) ∈ M1 := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
    rw [wM_fst hM1 he]; exact he
  have edge2 : ∀ v ∈ L, (φ v, wM M1 v) ∈ M2 := by
    intro v hv
    have hr : wM M1 v ∈ M2.image Prod.snd := by
      rw [← hsnd]; exact Finset.mem_image_of_mem _ (edge1 v hv)
    obtain ⟨e, he, hee⟩ := Finset.mem_image.1 hr
    simp only [φ, if_pos hv]
    rw [← hee, wM_snd hM2 he]
    exact he
  have mapsL : ∀ v ∈ L, φ v ∈ L := by
    intro v hv
    show φ v ∈ M1.image Prod.fst
    rw [hfst]; exact Finset.mem_image_of_mem _ (edge2 v hv)
  have inj : Function.Injective φ := by
    intro v w e
    by_cases hv : v ∈ L <;> by_cases hw : w ∈ L
    · have k := hM2.2 _ (edge2 v hv) _ (edge2 w hw) (Or.inl e)
      have k2 : wM M1 v = wM M1 w := congrArg Prod.snd k
      have k3 := hM1.2 _ (edge1 v hv) _ (edge1 w hw) (Or.inr k2)
      exact congrArg Prod.fst k3
    · have a1 := mapsL v hv
      have a2 : φ w = w := by simp only [φ, if_neg hw]
      rw [e, a2] at a1
      exact absurd a1 hw
    · have a1 := mapsL w hw
      have a2 : φ v = v := by simp only [φ, if_neg hv]
      rw [← e, a2] at a1
      exact absurd a1 hv
    · have a1 : φ v = v := by simp only [φ, if_neg hv]
      have a2 : φ w = w := by simp only [φ, if_neg hw]
      rw [← a1, ← a2]; exact e
  let σ : Equiv.Perm V := Equiv.ofBijective φ ⟨inj, Finite.injective_iff_surjective.1 inj⟩
  have hσ : ∀ n v, (σ ^ n) v = φ^[n] v := by
    intro n v
    rw [Equiv.Perm.coe_pow]
    rfl
  set l0 := e0.1 with hl0
  have hl0L : l0 ∈ L := Finset.mem_image_of_mem _ h1
  have hper : l0 ∈ Function.periodicPts φ := by
    refine Function.mk_mem_periodicPts (orderOf_pos σ) ?_
    show φ^[orderOf σ] l0 = l0
    rw [← hσ, pow_orderOf_eq_one]; rfl
  set T := Function.minimalPeriod φ l0 with hTdef
  have hTpos : 0 < T := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hTfix : φ^[T] l0 = l0 := Function.iterate_minimalPeriod
  have iterL : ∀ k, φ^[k] l0 ∈ L := by
    intro k
    induction k with
    | zero => exact hl0L
    | succ k ih => rw [Function.iterate_succ_apply']; exact mapsL _ ih
  have hT1 : T ≠ 1 := by
    intro hT
    rw [hT] at hTfix
    have : φ l0 = l0 := hTfix
    have e2 := edge2 l0 hl0L
    rw [this] at e2
    have : e0 = (l0, wM M1 l0) := by
      rw [hl0, wM_fst hM1 h1]
    exact h2 (this ▸ e2)
  obtain ⟨t, ht⟩ : ∃ t, T = t + 2 := ⟨T - 2, by omega⟩
  let l : Fin (t+2) → V := fun i => φ^[i.val] l0
  have hli : Function.Injective l := by
    intro i j e
    apply Fin.ext
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by omega) (by omega)).1 e
  refine ⟨t, l, fun i => wM M1 (l i), hli, ?_, fun i => ?_⟩
  · intro i j e
    apply hli
    have k := hM1.2 _ (edge1 _ (iterL i.val)) _ (edge1 _ (iterL j.val)) (Or.inr e)
    exact congrArg Prod.fst k
  · have ed := hM1.1 _ (edge1 _ (iterL i.val))
    have hnext : l (Fin.ofNat (t+2) (i.val+1)) = φ (l i) := by
      simp only [l]
      rw [sc_val]
      split_ifs with hh
      · rw [← Function.iterate_succ_apply' φ i.val l0, Nat.succ_eq_add_one, hh, ← ht, hTfix]
        rfl
      · rw [Function.iterate_succ_apply']
    refine ⟨ed.1, ed.2.1, ed.2.2, ?_⟩
    rw [hnext]
    exact (hM2.1 _ (edge2 _ (iterL i.val))).2.2

theorem inj_iff_no_cycle {E : V → V → Prop} {S : Finset V} (MS : Finset (Finset (V × V)))
    (hMS : ∀ M, M ∈ MS ↔ IsM E S M) :
    (MS.card = (MS.image ends).card ↔ ¬ Cycle E S) := by
  rw [eq_comm, Finset.card_image_iff]
  constructor
  · intro hinj hc
    obtain ⟨M1, M2, h1, h2, he, hne⟩ := cycle_not_inj hc
    exact hne (hinj ((hMS M1).2 h1) ((hMS M2).2 h2) he)
  · intro hnc M1 hM1 M2 hM2 he
    by_contra hne
    have i1 := (hMS M1).1 hM1
    have i2 := (hMS M2).1 hM2
    by_cases h : ∃ e ∈ M1, e ∉ M2
    · obtain ⟨e, he1, he2⟩ := h
      exact hnc (core_cycle i1 i2 he he1 he2)
    · have h3 : ∃ e ∈ M2, e ∉ M1 := by
        by_contra h3
        apply hne
        ext e
        constructor
        · intro he1; by_contra he2; exact h ⟨e, he1, he2⟩
        · intro he2; by_contra he1; exact h3 ⟨e, he2, he1⟩
      obtain ⟨e, he2, he1⟩ := h3
      exact hnc (core_cycle i2 i1 he.symm he2 he1)

end Cy
end PEqualNP.Outside.L_lib_3102_aux.Foundation

namespace PEqualNP.Outside.L_lib_3102_aux.Foundation
namespace Fn

open Finset Rd Mt Mn

theorem mem_filter_univ_g {α : Type} {f : Fintype α} {P : α → Prop} {d : DecidablePred P} {x : α} :
    x ∈ @Finset.filter α P d (@Finset.univ α f) ↔ P x := by simp

theorem mem_image_g {α β : Type} {d : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ s.image f ↔ ∃ a ∈ s, f a = b := Finset.mem_image

theorem image_c {α β : Type} {d d' : DecidableEq β} (f : α → β) (s : Finset α) :
    @Finset.image α β d f s = @Finset.image α β d' f s := by
  ext b; rw [mem_image_g, mem_image_g]

theorem main {p : Nat} [NeZero p] (hp : 2 ≤ p) (E : Fin p → Fin p → Prop)
    (hEs : ∀ i j, E i j ↔ E j i) (pos : Equiv.Perm (Fin p)) (q : Nat)
    (S : Nat → Finset (Fin p)) (hS : ∀ b v, v ∈ S b ↔ (pos.symm v).val < b)
    (MS : Nat → Finset (Finset (Fin p × Fin p))) (hMS : ∀ b M, M ∈ MS b ↔ IsM E (S b) M)
    (ES : Nat → Finset (Finset (Fin p) × Finset (Fin p)))
    (hES : ∀ b LR, LR ∈ ES b ↔ ∃ M ∈ MS b, Mt.ends M = LR) :
    (Reader p q (fun i => pos i) (Tgt E) ↔ FitsQ p q (fun b => (MS b).card)) ∧
    ((∃ D : W p → Prop, Reader p q (fun i => pos i) D ∧
        ∀ x, (Tgt E x → D x) ∧ (D x → Function.Surjective x)) ↔
      FitsQ p q (fun b => (ES b).card)) := by
  classical
  refine ⟨⟨fun hR => tgt_lower (hp := hp) (pos := pos) (S := S) (hS := hS) (E := E) (hEs := hEs)
      hR MS hMS, fun hf => fitsQ_upper hp pos (Tgt E) (fun b => (MS b).card)
      (fun a _ => tgt_res_bound pos S hS E MS hMS a) hf⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨D, hR, hD⟩
    exact cov_lower (hp := hp) (pos := pos) (S := S) (hS := hS) (E := E) (hEs := hEs)
      D hR (fun x => (hD x).1) (fun x => (hD x).2) MS hMS ES hES
  · intro hf
    exact cov_upper (hp := hp) (pos := pos) (S := S) (hS := hS) (E := E) (hEs := hEs)
      MS hMS ES hES hf

end Fn
end PEqualNP.Outside.L_lib_3102_aux.Foundation

namespace PEqualNP.Outside.L_lib_3102_aux

def grid {p : Nat} (r : Nat) (u v : Fin p) : Prop :=
  Nat.dist (u.val/r) (v.val/r) + Nat.dist (u.val % r) (v.val % r) = 1

def prefixSet {p : Nat} (pos : Fin p → Fin p) (a : Nat) : Finset (Fin p) :=
  ((Finset.univ : Finset (Fin p)).filter (fun i => i.val < a)).image pos

noncomputable def gridMatchings {p : Nat} (r : Nat) (S : Finset (Fin p)) : Finset (Finset (Fin p × Fin p)) := by
  classical
  exact Finset.univ.filter (fun M =>
    (∀ e ∈ M, e.1 ∈ S ∧ e.2 ∉ S ∧ grid r e.1 e.2) ∧
    ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f)

def endpair {p : Nat} (M : Finset (Fin p × Fin p)) : Finset (Fin p) × Finset (Fin p) :=
  (M.image Prod.fst, M.image Prod.snd)

noncomputable def nEnds {p : Nat} (r : Nat) (S : Finset (Fin p)) : Nat := ((gridMatchings r S).image endpair).card

end PEqualNP.Outside.L_lib_3102_aux

namespace PEqualNP.Outside.L_lib_3102_aux

theorem nEnds_of_matching {p r : Nat} {S : Finset (Fin p)} {M : Finset (Fin p × Fin p)}
    (hm : M ∈ gridMatchings r S) : 2 ^ M.card ≤ nEnds r S := by
  classical
  have matchM := (Finset.mem_filter.mp hm).2
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn endpair
  · intro m h
    have sub := Finset.mem_powerset.mp h
    apply Finset.mem_image.mpr
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => matchM.1 e (sub he),
      fun e he f hf => matchM.2 e (sub he) f (sub hf)⟩, rfl⟩
  · intro A hA B hB hh
    have heq := congrArg Prod.fst hh
    change A.image Prod.fst = B.image Prod.fst at heq
    have transfer {A B : Finset (Fin p × Fin p)} (ha : A ⊆ M) (hb : B ⊆ M)
        (h : A.image Prod.fst = B.image Prod.fst) : A ⊆ B := by
      intro e he
      have hin : e.1 ∈ B.image Prod.fst := h ▸ Finset.mem_image_of_mem Prod.fst he
      obtain ⟨f,hf,hef⟩ := Finset.mem_image.mp hin
      exact (matchM.2 f (hb hf) e (ha he) (Or.inl hef)) ▸ hf
    apply Finset.Subset.antisymm
    · exact transfer (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) heq
    · exact transfer (Finset.mem_powerset.mp hB) (Finset.mem_powerset.mp hA) heq.symm

def rowPerm (r c p : Nat) (h : r*c=p) : Equiv.Perm (Fin p) :=
  (finCongr h.symm).trans (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
    (finProdFinEquiv.trans (finCongr ((Nat.mul_comm c r).trans h)))))

theorem rowPerm_val {r c p : Nat} (h : r*c=p) (i : Fin p) :
    (rowPerm r c p h i).val = i.val/c + r*(i.val % c) := rfl

theorem rowPerm_fn {r c p : Nat} [NeZero p] (h : r*c=p) :
    (fun i => rowPerm r c p h i) = fun i : Fin p => Fin.ofNat p ((i.val % c)*r+i.val/c) := by
  funext i
  apply Fin.ext
  simp only [Fin.val_ofNat, rowPerm_val, Nat.mul_comm (i.val % c) r, Nat.add_comm (r * _)]
  exact (Nat.mod_eq_of_lt (rowPerm r c p h i).isLt).symm

theorem rowCut {r c p : Nat} (hr : 2 ≤ r) (hc : r < c) (h : r*c=p) :
    2^c ≤ nEnds r (prefixSet (rowPerm r c p h) c) := by
  classical
  let pt (j : Fin c) (t : Fin r) : Fin p :=
    finCongr ((Nat.mul_comm c r).trans h) (finProdFinEquiv (j,t))
  have hv (j : Fin c) (t : Fin r) : (pt j t).val = t.val+r*j.val := rfl
  let e (j : Fin c) := (pt j ⟨0, by omega⟩, pt j ⟨1, by omega⟩)
  have hi₁ {i j : Fin c} (he : (e i).1 = (e j).1) : i = j := by
    have he' := congrArg Fin.val he
    change 0+r*i.val = 0+r*j.val at he'
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0<r) (Nat.add_left_cancel he'))
  have hi₂ {i j : Fin c} (he : (e i).2 = (e j).2) : i = j := by
    have he' := congrArg Fin.val he
    change 1+r*i.val = 1+r*j.val at he'
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0<r) (Nat.add_left_cancel he'))
  let m := Finset.univ.image e
  have hm : m ∈ gridMatchings r (prefixSet (rowPerm r c p h) c) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro v hv'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv'
      have hcp : c≤p := by rw [← h]; nlinarith
      have left' : (e j).1 ∈ prefixSet (rowPerm r c p h) c := by
        refine Finset.mem_image.mpr ⟨⟨j.val,lt_of_lt_of_le j.isLt hcp⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩
        · apply Fin.ext
          rw [rowPerm_val]
          change j.val / c + r*(j.val % c) = 0+r*j.val
          rw [Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
      have right' : (e j).2 ∉ prefixSet (rowPerm r c p h) c := by
        intro hv'
        obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hv'
        have hic : i.val < c := (Finset.mem_filter.mp hi).2
        have z := congrArg Fin.val he
        rw [rowPerm_val, Nat.div_eq_of_lt hic, Nat.mod_eq_of_lt hic, zero_add] at z
        change r*i.val = 1+r*j.val at z
        have := congrArg (· % r) z
        simp [Nat.mod_eq_of_lt (by omega : 1<r)] at this
      refine ⟨left', right', ?_⟩
      change Nat.dist ((0+r*j.val)/r) ((1+r*j.val)/r) +
        Nat.dist ((0+r*j.val)%r) ((1+r*j.val)%r) = 1
      simp [Nat.add_mul_div_left, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (by omega : 1<r),
        Nat.mod_eq_of_lt (by omega : 1<r), show 0<r by omega, Nat.dist]
    · intro v hv' w hw' hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw'
      exact congrArg e (hw.elim hi₁ hi₂)
  have card : m.card = c := by
    rw [show m = Finset.univ.image e from rfl, Finset.card_image_of_injective _ (fun i j he => hi₁ (congrArg Prod.fst he))]
    simp
  simpa only [card] using nEnds_of_matching hm

end PEqualNP.Outside.L_lib_3102_aux

namespace PEqualNP.Outside.L_lib_3102_aux

theorem gridPrices {p : Nat} [NeZero p] (hp : 2≤p) (r : Nat) (pos : Equiv.Perm (Fin p)) (q : Nat) :
    (Foundation.Rd.Reader p q (fun i => pos i) (Foundation.Mt.Tgt (grid r)) ↔
      Foundation.Mn.FitsQ p q (fun b => (gridMatchings r (prefixSet pos b)).card)) ∧
    ((∃ D : (Fin p → Fin p) → Prop, Foundation.Rd.Reader p q (fun i => pos i) D ∧
        ∀ x, (Foundation.Mt.Tgt (grid r) x → D x) ∧ (D x → Function.Surjective x)) ↔
      Foundation.Mn.FitsQ p q (fun b => nEnds r (prefixSet pos b))) := by
  classical
  have symmGrid (i j : Fin p) : grid r i j ↔ grid r j i := by
    unfold grid
    rw [Nat.dist_comm (i.val/r) (j.val/r), Nat.dist_comm (i.val % r) (j.val % r)]
  refine Foundation.Fn.main hp (grid r) symmGrid pos q (prefixSet pos) ?_
    (fun b => gridMatchings r (prefixSet pos b)) ?_ (fun b => (gridMatchings r (prefixSet pos b)).image endpair) ?_
  · intro b v
    simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      simpa using hi
    · intro hv
      exact ⟨pos.symm v,hv,pos.apply_symm_apply _⟩
  · intro b M
    simp only [gridMatchings, Finset.mem_filter, Finset.mem_univ, true_and, Foundation.Mt.IsM]
  · intro b LR
    exact Finset.mem_image

theorem cap_from_upper {p q : Nat} {g : Nat → Nat} {u : Nat}
    (h : ∀ a, g a ≤ u) (hq : u+1 ≤ q) : Foundation.Mn.FitsQ p q g := by
  constructor
  · exact le_trans (min_le_right _ _) (by have := h 1; omega)
  · intro a _ _
    have := h a
    omega

theorem nEnds_le_card {p r : Nat} (S : Finset (Fin p)) : nEnds r S ≤ (gridMatchings r S).card :=
  Finset.card_image_le

end PEqualNP.Outside.L_lib_3102_aux
namespace PEqualNP.Outside.L_lib_3102_aux

private theorem anyLineSplit {l : Nat} (P : Fin l → Prop)
    (u v : Fin l) (hu : P u) (hv : ¬ P v) :
    ∃ a b : Fin l, a.val + 1 = b.val ∧
      ((P a ∧ ¬ P b) ∨ (¬ P a ∧ P b)) := by
  classical
  by_contra h
  have hl : 0 < l := u.isLt.pos
  let _ : NeZero l := ⟨Nat.ne_of_gt hl⟩
  have agree (a b : Fin l) (hab : a.val + 1 = b.val) : P a ↔ P b := by
    constructor
    · intro ha
      by_contra hb
      exact h ⟨a, b, hab, Or.inl ⟨ha, hb⟩⟩
    · intro hb
      by_contra ha
      exact h ⟨a, b, hab, Or.inr ⟨ha, hb⟩⟩
  have all (j : Nat) (hj : j < l) : P (Fin.ofNat l j) ↔ P (Fin.ofNat l 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < l := by omega
      have hab : (Fin.ofNat l j).val + 1 = (Fin.ofNat l (j+1)).val := by
        simp [Fin.ofNat, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hj]
      exact (agree _ _ hab).symm.trans (ih hj')
  have eq (a : Fin l) : Fin.ofNat l a.val = a := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt a.isLt
  exact hv ((eq v ▸ all v.val v.isLt).mpr ((eq u ▸ all u.val u.isLt).mp hu))

private theorem anyParallelLines {p n l : Nat} {r : Nat} {S : Finset (Fin p)}
    (cell : Fin n → Fin l → Fin p)
    (indices : ∀ i j a b, cell i a = cell j b → i = j)
    (adj : ∀ i a b, a.val + 1 = b.val →
      grid r (cell i a) (cell i b) ∧ grid r (cell i b) (cell i a))
    (split : ∀ i, (∃ a, cell i a ∈ S) ∧ ∃ b, cell i b ∉ S) :
    ∃ M ∈ gridMatchings r S, M.card = n := by
  classical
  have edge (i : Fin n) :
      ∃ a b : Fin l, cell i a ∈ S ∧ cell i b ∉ S ∧ grid r (cell i a) (cell i b) := by
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := split i
    obtain ⟨a, b, hab, h | h⟩ := anyLineSplit (fun j => cell i j ∈ S) u v hu hv
    · exact ⟨a, b, h.1, h.2, (adj i a b hab).1⟩
    · exact ⟨b, a, h.2, h.1, (adj i a b hab).2⟩
  choose left right hedges using edge
  let e (i : Fin n) := (cell i (left i), cell i (right i))
  have inj : Function.Injective e := fun i j h => indices i j _ _ (congrArg Prod.fst h)
  refine ⟨Finset.univ.image e, ?_, by rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hedges i
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    apply congrArg e
    rcases hab with h | h
    · exact indices i j _ _ h
    · exact indices i j _ _ h

private def anyCell {r c p : Nat} (h : r*c = p) (i : Fin r) (j : Fin c) : Fin p :=
  ⟨j.val*r + i.val, by
    have hb : j.val*r + i.val < (j.val + 1)*r := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hm : (j.val + 1)*r ≤ c*r := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm] at h
    omega⟩

private theorem anyCellCoords {r c p : Nat} (h : r*c = p) (i : Fin r) (j : Fin c) :
    (anyCell h i j).val / r = j.val ∧ (anyCell h i j).val % r = i.val := by
  have hr : 0 < r := i.isLt.pos
  change (j.val*r + i.val) / r = j.val ∧ (j.val*r + i.val) % r = i.val
  rw [Nat.add_comm, Nat.mul_comm j.val r, Nat.add_mul_div_left _ _ hr, Nat.add_mul_mod_self_left]
  simp [Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]

private theorem anyCellRowInj {r c p : Nat} (h : r*c = p)
    {i i' : Fin r} {j j' : Fin c} (eq : anyCell h i j = anyCell h i' j') : i = i' :=
  Fin.ext ((anyCellCoords h i j).2.symm.trans ((congrArg (fun v : Fin p => v.val % r) eq).trans
    (anyCellCoords h i' j').2))

private theorem anyCellColInj {r c p : Nat} (h : r*c = p)
    {i i' : Fin r} {j j' : Fin c} (eq : anyCell h i j = anyCell h i' j') : j = j' :=
  Fin.ext ((anyCellCoords h i j).1.symm.trans ((congrArg (fun v : Fin p => v.val / r) eq).trans
    (anyCellCoords h i' j').1))

private theorem anyCellHorizontal {r c p : Nat} (h : r*c = p) (i : Fin r) (j j' : Fin c)
    (step : j.val + 1 = j'.val) :
    grid r (anyCell h i j) (anyCell h i j') ∧ grid r (anyCell h i j') (anyCell h i j) := by
  obtain ⟨a, b⟩ := anyCellCoords h i j
  obtain ⟨a', b'⟩ := anyCellCoords h i j'
  simp [grid, a, b, a', b', ← step, Nat.dist]

private theorem anyCellVertical {r c p : Nat} (h : r*c = p) (j : Fin c) (i i' : Fin r)
    (step : i.val + 1 = i'.val) :
    grid r (anyCell h i j) (anyCell h i' j) ∧ grid r (anyCell h i' j) (anyCell h i j) := by
  obtain ⟨a, b⟩ := anyCellCoords h i j
  obtain ⟨a', b'⟩ := anyCellCoords h i' j
  simp [grid, a, b, a', b', ← step, Nat.dist]

private theorem anyPrefixIff {p : Nat} (pos : Equiv.Perm (Fin p)) (a : Nat) (v : Fin p) :
    v ∈ prefixSet (fun i => pos i) a ↔ (pos.symm v).val < a := by
  classical
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using hi
  · intro hv
    exact ⟨pos.symm v, hv, pos.apply_symm_apply v⟩

theorem arbitraryLayoutMatching {r c p : Nat} (hr : 2 ≤ r) (hrc : r < c)
    (h : r*c = p) (pos : Equiv.Perm (Fin p)) :
    ∃ a, 2 ≤ a ∧ a ≤ p ∧ ∃ M ∈ gridMatchings r (prefixSet (fun i => pos i) a), r ≤ M.card := by
  classical
  let inPrefix (a : Nat) (v : Fin p) := (pos.symm v).val < a
  let full (a : Nat) := ∃ i : Fin r, ∀ j : Fin c, inPrefix a (anyCell h i j)
  have existsFull : ∃ a, full a := ⟨p, ⟨0, by omega⟩, fun j => (pos.symm (anyCell h _ j)).isLt⟩

  let a := Nat.find existsFull
  have ha : a ≤ p := Nat.find_min' existsFull ⟨⟨0, by omega⟩, fun j => (pos.symm (anyCell h _ j)).isLt⟩
  obtain ⟨i₀, hi₀⟩ := Nat.find_spec existsFull
  have hc : c ≤ a := by
    let embed (j : Fin c) : Fin a := ⟨(pos.symm (anyCell h i₀ j)).val, hi₀ j⟩
    have embInj : Function.Injective embed := by
      intro i j he
      have eq := congrArg (fun z : Fin a => z.val) he
      exact anyCellColInj h (pos.symm.injective (Fin.ext eq))
    simpa using Fintype.card_le_of_injective embed embInj
  have notFull : ¬ full (a-1) := Nat.find_min existsFull (by omega)
  by_cases emptyRow : ∃ i : Fin r, ∀ j : Fin c, ¬ inPrefix a (anyCell h i j)
  · obtain ⟨i₁, hi₁⟩ := emptyRow
    obtain ⟨M, hm, hcard⟩ :=
      anyParallelLines (S := prefixSet (fun i => pos i) a) (fun j i => anyCell h i j)
        (fun _ _ _ _ eq => anyCellColInj h eq) (anyCellVertical h) (fun j =>
          ⟨⟨i₀, (anyPrefixIff _ _ _).mpr (hi₀ j)⟩, ⟨i₁, fun hin =>
            hi₁ j ((anyPrefixIff _ _ _).mp hin)⟩⟩)
    exact ⟨a, by omega, ha, M, hm, by omega⟩
  · have everyRow (i : Fin r) : ∃ j : Fin c, inPrefix a (anyCell h i j) := by
      by_contra! hx
      exact emptyRow ⟨i, hx⟩
    have someMissing (i : Fin r) : ∃ j : Fin c, ¬ inPrefix (a-1) (anyCell h i j) := by
      by_contra! hx
      exact notFull ⟨i, hx⟩
    obtain ⟨j₀, hj₀⟩ := someMissing i₀
    have uniqueNew {v : Fin p} (hv : inPrefix a v) (hv' : ¬ inPrefix (a-1) v) :
        v = anyCell h i₀ j₀ := by
      apply pos.symm.injective
      apply Fin.ext
      have hh := hi₀ j₀
      change (pos.symm v).val < a at hv
      change ¬ (pos.symm v).val < a-1 at hv'
      change ¬ (pos.symm (anyCell h i₀ j₀)).val < a-1 at hj₀
      change (pos.symm (anyCell h i₀ j₀)).val < a at hh
      omega
    have somePresent (i : Fin r) : ∃ j : Fin c, inPrefix (a-1) (anyCell h i j) := by
      by_cases eq : i = i₀
      · subst i
        let j : Fin c := if j₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hj : j ≠ j₀ := by
          intro he
          have he' := congrArg Fin.val he
          by_cases hz : j₀.val = 0
          · simp [j, hz] at he'
          · simp [j, hz] at he'
            omega
        refine ⟨j, ?_⟩
        by_contra hno
        exact hj (anyCellColInj h (uniqueNew (hi₀ j) hno))
      · obtain ⟨j, hj⟩ := everyRow i
        refine ⟨j, ?_⟩
        by_contra hno
        exact eq (anyCellRowInj h (uniqueNew hj hno))
    obtain ⟨M, hm, hcard⟩ :=
      anyParallelLines (S := prefixSet (fun i => pos i) (a-1)) (anyCell h)
        (fun _ _ _ _ eq => anyCellRowInj h eq) (anyCellHorizontal h) (fun i => by
          obtain ⟨j, hj⟩ := somePresent i
          obtain ⟨j', hj'⟩ := someMissing i
          exact ⟨⟨j, (anyPrefixIff _ _ _).mpr hj⟩,
            ⟨j', fun hin => hj' ((anyPrefixIff _ _ _).mp hin)⟩⟩)
    exact ⟨a-1, by omega, by omega, M, hm, by omega⟩

end PEqualNP.Outside.L_lib_3102_aux
namespace PEqualNP.Outside.L_lib_3102_aux

private def lowerSpecial {p r : Nat} (hp : 2*r < p) (hr : 2 ≤ r) (j : Fin 5) :
    Finset (Fin p × Fin p) :=
  let e : Fin p × Fin p := (⟨r, by omega⟩, ⟨r+1, by omega⟩)
  let f : Fin p × Fin p := (⟨1, by omega⟩, ⟨r+1, by omega⟩)
  let g : Fin p × Fin p := (⟨r, by omega⟩, ⟨2*r, hp⟩)
  match j.val with
  | 0 => ∅
  | 1 => {e}
  | 2 => {f}
  | 3 => {g}
  | _ => {f,g}

private def lowerExtra {p r : Nat} (hp : 2*r < p) (k : Fin (r-2)) :
    Fin p × Fin p :=
  (⟨k.val + 2, by omega⟩, ⟨r + (k.val + 2), by omega⟩)

private def lowerMatch {p r : Nat} (hp : 2*r < p) (hr : 2 ≤ r)
    (x : Fin 5 × Finset (Fin (r-2))) : Finset (Fin p × Fin p) :=
  lowerSpecial hp hr x.1 ∪ x.2.image (lowerExtra hp)

private theorem lowerSpecial_cases {p r : Nat} (hp : 2*r < p) (hr : 2 ≤ r)
    (j : Fin 5) (e : Fin p × Fin p) (he : e ∈ lowerSpecial hp hr j) :
    (e.1.val = r ∧ e.2.val = r+1) ∨
    (e.1.val = 1 ∧ e.2.val = r+1) ∨
    (e.1.val = r ∧ e.2.val = 2*r) := by
  fin_cases j <;> simp [lowerSpecial] at he
  all_goals
    first
    | subst e; simp
    | rcases he with he | he <;> subst e <;> simp

private theorem lowerSpecial_disjoint {p r : Nat} (hp : 2*r < p) (hr : 2 ≤ r)
    (j : Fin 5) (e f : Fin p × Fin p) (he : e ∈ lowerSpecial hp hr j)
    (hf : f ∈ lowerSpecial hp hr j) (h : e.1 = f.1 ∨ e.2 = f.2) :
    e = f := by
  fin_cases j <;> simp [lowerSpecial] at he hf
  all_goals
    first
    | subst e; subst f; rfl
    | rcases he with he | he <;> rcases hf with hf | hf <;> subst e <;> subst f <;>
        first | rfl | (rcases h with h | h <;> have hv := congrArg Fin.val h <;> simp at hv <;> omega)

private theorem lower_grid_vertical {p r : Nat} (hr : 2 ≤ r) (u v : Fin p)
    (hu : u.val < r) (hv : v.val = r + u.val) : grid r u v := by
  have hd : u.val / r = 0 := Nat.div_eq_of_lt hu
  have hm : u.val % r = u.val := Nat.mod_eq_of_lt hu
  have hd' : v.val / r = 1 := by
    rw [hv, Nat.add_comm, Nat.add_div (by omega)]
    simp only [hd, hm, Nat.div_self (by omega : 0 < r), Nat.mod_self, add_zero]
    simp [hu]
  have hm' : v.val % r = u.val := by
    rw [hv, Nat.add_mod_left, hm]
  simp [grid, hd, hm, hd', hm', Nat.dist]

private theorem lowerMatch_mem {p r : Nat} (hp : 2*r < p) (hr : 2 ≤ r)
    (x : Fin 5 × Finset (Fin (r-2))) :
    lowerMatch hp hr x ∈ gridMatchings r (prefixSet (fun i : Fin p => i) (r+1)) := by
  classical
  have pre (u : Fin p) : u ∈ prefixSet (fun i : Fin p => i) (r+1) ↔ u.val < r+1 := by
    simp [prefixSet]
  have sides (e : Fin p × Fin p) (he : e ∈ lowerSpecial hp hr x.1) :
      (e.1.val = 1 ∨ e.1.val = r) ∧ (e.2.val = r+1 ∨ e.2.val = 2*r) := by
    rcases lowerSpecial_cases hp hr _ _ he with h|h|h <;> omega
  simp only [gridMatchings, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro e he
    simp only [lowerMatch, Finset.mem_union, Finset.mem_image] at he
    rw [pre, pre]
    rcases he with h | ⟨k, _, rfl⟩
    · rcases lowerSpecial_cases hp hr _ _ h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · refine ⟨by omega, by omega, ?_⟩
        simp [grid, h₁, h₂, Nat.add_div (by omega : 0 < r),
          Nat.div_self (by omega : 0 < r), Nat.div_eq_of_lt (by omega : 1 < r), Nat.mod_eq_of_lt (by omega : 1 < r), Nat.dist]
        omega
      · exact ⟨by omega, by omega, lower_grid_vertical hr _ _ (by omega) (by omega)⟩
      · refine ⟨by omega, by omega, ?_⟩
        rw [grid, h₁, h₂, Nat.mul_comm 2 r]
        simp [Nat.div_self (by omega : 0 < r), Nat.mul_div_cancel_left _ (by omega : 0 < r), Nat.dist]
    · dsimp [lowerExtra]
      exact ⟨by omega, by omega, lower_grid_vertical hr _ _ (by dsimp [lowerExtra]; omega) rfl⟩
  · intro e he f hf h
    simp only [lowerMatch, Finset.mem_union, Finset.mem_image] at he hf
    rcases he with he | ⟨j, _, rfl⟩ <;> rcases hf with hf | ⟨k, _, rfl⟩
    · exact lowerSpecial_disjoint hp hr _ _ _ he hf h
    · have H := sides e he
      rcases h with h|h <;> have hv := congrArg Fin.val h <;> dsimp [lowerExtra] at hv <;> omega
    · have H := sides f hf
      rcases h with h|h <;> have hv := congrArg Fin.val h <;> dsimp [lowerExtra] at hv <;> omega
    · suffices j = k by subst k; rfl
      apply Fin.ext
      rcases h with h|h <;> have hv := congrArg Fin.val h <;> dsimp [lowerExtra] at hv <;> omega

private theorem lowerEnds_injective {p r : Nat} (hp : 2*r < p) (hr : 2 ≤ r) :
    Function.Injective (fun x : Fin 5 × Finset (Fin (r-2)) =>
      endpair (lowerMatch hp hr x)) := by
  classical
  intro x y h
  have hl := congrArg Prod.fst h
  have hright := congrArg Prod.snd h
  let a : Fin p := ⟨r, by omega⟩
  let b : Fin p := ⟨1, by omega⟩
  let d : Fin p := ⟨2*r, hp⟩
  have testL (z : Fin 5 × Finset (Fin (r-2))) (v : Fin p)
      (hv : v.val = r ∨ v.val = 1) :
      v ∈ (endpair (lowerMatch hp hr z)).1 ↔ v ∈ (lowerSpecial hp hr z.1).image Prod.fst := by
    simp only [endpair, lowerMatch, Finset.image_union, Finset.mem_union]
    rw [or_iff_left]
    simp only [Finset.mem_image]
    rintro ⟨e, ⟨k, _, rfl⟩, hk⟩
    have H := congrArg Fin.val hk
    dsimp [lowerExtra] at H
    omega
  have testR (z : Fin 5 × Finset (Fin (r-2))) :
      d ∈ (endpair (lowerMatch hp hr z)).2 ↔ d ∈ (lowerSpecial hp hr z.1).image Prod.snd := by
    simp only [endpair, lowerMatch, Finset.image_union, Finset.mem_union]
    rw [or_iff_left]
    simp only [Finset.mem_image]
    rintro ⟨e, ⟨k, _, rfl⟩, hk⟩
    have H := congrArg Fin.val hk
    dsimp [lowerExtra, d] at H
    omega
  have ha : a ∈ (lowerSpecial hp hr x.1).image Prod.fst ↔
      a ∈ (lowerSpecial hp hr y.1).image Prod.fst := by
    rw [← testL x a (Or.inl rfl), ← testL y a (Or.inl rfl), hl]
  have hb : b ∈ (lowerSpecial hp hr x.1).image Prod.fst ↔
      b ∈ (lowerSpecial hp hr y.1).image Prod.fst := by
    rw [← testL x b (Or.inr rfl), ← testL y b (Or.inr rfl), hl]
  have hd : d ∈ (lowerSpecial hp hr x.1).image Prod.snd ↔
      d ∈ (lowerSpecial hp hr y.1).image Prod.snd := by
    rw [← testR x, ← testR y, hright]
  have h₁ : r ≠ 1 := by omega
  have h₂ : 1 ≠ r := by omega
  have h₃ : 2*r ≠ r+1 := by omega
  have testA (j : Fin 5) : a ∈ (lowerSpecial hp hr j).image Prod.fst ↔
      j.val = 1 ∨ j.val = 3 ∨ j.val = 4 := by
    fin_cases j <;> simp [lowerSpecial, a, h₁]
  have testB (j : Fin 5) : b ∈ (lowerSpecial hp hr j).image Prod.fst ↔
      j.val = 2 ∨ j.val = 4 := by
    fin_cases j <;> simp [lowerSpecial, b, h₂]
  have testD (j : Fin 5) : d ∈ (lowerSpecial hp hr j).image Prod.snd ↔
      j.val = 3 ∨ j.val = 4 := by
    fin_cases j <;> simp [lowerSpecial, d, h₃]
  simp only [testA] at ha
  simp only [testB] at hb
  simp only [testD] at hd
  have hchoice : x.1 = y.1 := by
    apply Fin.ext
    have hx := x.1.isLt
    have hy := y.1.isLt
    omega
  have testExtra (z : Fin 5 × Finset (Fin (r-2))) (k : Fin (r-2)) :
      (lowerExtra hp k).1 ∈ (endpair (lowerMatch hp hr z)).1 ↔ k ∈ z.2 := by
    simp only [endpair, lowerMatch, Finset.image_union, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨e, he, hval⟩ | ⟨_, ⟨j, hj, rfl⟩, hv⟩)
      · have HV := congrArg Fin.val hval
        dsimp [lowerExtra] at HV
        rcases lowerSpecial_cases hp hr _ _ he with H|H|H <;> omega
      · have HV := congrArg Fin.val hv
        dsimp [lowerExtra] at HV
        have heq : j = k := Fin.ext (by omega)
        simpa [heq] using hj
    · intro hk
      exact Or.inr ⟨lowerExtra hp k, ⟨k, hk, rfl⟩, rfl⟩
  refine Prod.ext hchoice ?_
  ext k
  rw [← testExtra x k, ← testExtra y k, hl]

theorem lower_exact {p r c : Nat} (hr : 2 ≤ r) (hc : r < c) (h : r*c = p) :
    ∃ a, 2 ≤ a ∧ a ≤ p ∧ 5*2^(r-2) ≤ nEnds r (prefixSet (fun i : Fin p => i) a) := by
  classical
  have hp : 2*r < p := by
    rw [← h, Nat.mul_comm 2 r]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  refine ⟨r+1, by omega, by omega, ?_⟩
  have hcard := Finset.card_le_card (s := (Finset.univ : Finset (Fin 5 × Finset (Fin (r-2)))).image
      (fun x => endpair (lowerMatch hp hr x)))
    (t := (gridMatchings r (prefixSet (fun i : Fin p => i) (r+1))).image endpair)
    (by
      intro v hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨_, lowerMatch_mem hp hr x, rfl⟩)
  rw [Finset.card_image_of_injective _ (lowerEnds_injective hp hr)] at hcard
  simpa [nEnds, Fintype.card_prod, Fintype.card_finset] using hcard

end PEqualNP.Outside.L_lib_3102_aux
namespace PEqualNP.Outside.L_lib_3102_aux

private def upperV {p : ℕ} (r : ℕ) (e : Fin p × Fin p) : Prop :=
  e.1.val / r = e.2.val / r

private theorem upper_mem_prefix {p a : ℕ} {u : Fin p} :
    u ∈ prefixSet (fun i : Fin p => i) a ↔ u.val < a := by
  simp [prefixSet]

private theorem upper_match_info {p r a : ℕ} {M : Finset (Fin p × Fin p)}
    (hM : M ∈ gridMatchings r (prefixSet (fun i : Fin p => i) a)) :
    (∀ e ∈ M, e.1.val < a ∧ a ≤ e.2.val ∧ grid r e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f) := by
  classical
  have hh := (Finset.mem_filter.mp hM).2
  simpa only [upper_mem_prefix, not_lt] using hh

private theorem upperV_info {p r a : ℕ} {e : Fin p × Fin p}
    (hl : e.1.val < a) (hh : a ≤ e.2.val) (he : grid r e.1 e.2) (hv : upperV r e) :
    e.1.val + 1 = a ∧ e.2.val = a ∧ e.1.val % r ≠ e.2.val % r := by
  change e.1.val / r = e.2.val / r at hv
  have h1 := Nat.div_add_mod e.1.val r
  have h2 := Nat.div_add_mod e.2.val r
  rw [hv] at h1
  have hm : e.1.val % r ≤ e.2.val % r := by omega
  unfold grid at he
  rw [hv, Nat.dist_eq_zero rfl, Nat.zero_add, Nat.dist_eq_sub_of_le hm] at he
  omega

private theorem upperH_info {p r a : ℕ} {e : Fin p × Fin p}
    (hl : e.1.val < a) (hh : a ≤ e.2.val) (he : grid r e.1 e.2) (hv : ¬ upperV r e) :
    e.2.val = e.1.val + r ∧ e.1.val % r = e.2.val % r := by
  change e.1.val / r ≠ e.2.val / r at hv
  have hq : e.1.val / r ≤ e.2.val / r := Nat.div_le_div_right (by omega)
  unfold grid at he
  rw [Nat.dist_eq_sub_of_le hq] at he
  have hq' : e.2.val / r = e.1.val / r + 1 := by omega
  have hd : Nat.dist (e.1.val % r) (e.2.val % r) = 0 := by omega
  have hm := Nat.eq_of_dist_eq_zero hd
  have h1 := Nat.div_add_mod e.1.val r
  have h2 := Nat.div_add_mod e.2.val r
  rw [hq', Nat.mul_add, Nat.mul_one, ← hm] at h2
  exact ⟨by omega, hm⟩

private theorem upper_eq_mod_interval {r x y : ℕ} (hxy : x ≤ y) (hy : y < x + r)
    (hm : x % r = y % r) : x = y := by
  have hx := Nat.div_add_mod x r
  have hz := Nat.div_add_mod y r
  rw [← hm] at hz
  have hq : x / r ≤ y / r := Nat.div_le_div_right hxy
  by_contra hne
  have hq' : x / r + 1 ≤ y / r := by
    by_contra hn
    have he : x / r = y / r := by omega
    rw [← he] at hz
    omega
  have hmul := Nat.mul_le_mul_left r hq'
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

private theorem upperH_unique {p r a : ℕ} {e f : Fin p × Fin p}
    (he : e.1.val < a ∧ a ≤ e.2.val ∧ grid r e.1 e.2)
    (hf : f.1.val < a ∧ a ≤ f.2.val ∧ grid r f.1 f.2)
    (hev : ¬ upperV r e) (hfv : ¬ upperV r f)
    (hrow : e.1.val % r = f.1.val % r) : e = f := by
  have hE := upperH_info he.1 he.2.1 he.2.2 hev
  have hF := upperH_info hf.1 hf.2.1 hf.2.2 hfv
  have hEq : e.1.val = f.1.val := by
    rcases Nat.le_total e.1.val f.1.val with hl | hl
    · exact upper_eq_mod_interval hl (by omega) hrow
    · exact (upper_eq_mod_interval hl (by omega) hrow.symm).symm
  exact Prod.ext (Fin.ext hEq) (Fin.ext (by omega))

private theorem upperV_unique {p r a : ℕ} {e f : Fin p × Fin p}
    (he : e.1.val < a ∧ a ≤ e.2.val ∧ grid r e.1 e.2)
    (hf : f.1.val < a ∧ a ≤ f.2.val ∧ grid r f.1 f.2)
    (hev : upperV r e) (hfv : upperV r f) : e = f := by
  have hE := upperV_info he.1 he.2.1 he.2.2 hev
  have hF := upperV_info hf.1 hf.2.1 hf.2.2 hfv
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private noncomputable def upperRows {p : ℕ} (r : ℕ) (M : Finset (Fin p × Fin p)) :
    Finset ℕ := by
  classical
  exact (M.filter fun e => ¬ upperV r e).image (fun e => e.1.val % r)

private def upperHasV {p : ℕ} (r : ℕ) (M : Finset (Fin p × Fin p)) : Prop :=
  ∃ e ∈ M, upperV r e

private theorem upperRows_subset {p r : ℕ} (hr : 0 < r)
    {M : Finset (Fin p × Fin p)} :
    upperRows r M ⊆ Finset.range r := by
  classical
  intro i hi
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_range.mpr (Nat.mod_lt _ hr)

private theorem upperRows_inj {p r a : ℕ} {M N : Finset (Fin p × Fin p)}
    (hM : M ∈ gridMatchings r (prefixSet (fun i : Fin p => i) a))
    (hN : N ∈ gridMatchings r (prefixSet (fun i : Fin p => i) a))
    (hV : upperHasV r M ↔ upperHasV r N)
    (hrows : upperRows r M = upperRows r N) : M = N := by
  classical
  have sub : ∀ {X Y : Finset (Fin p × Fin p)},
      X ∈ gridMatchings r (prefixSet (fun i : Fin p => i) a) →
      Y ∈ gridMatchings r (prefixSet (fun i : Fin p => i) a) →
      (upperHasV r X → upperHasV r Y) →
      upperRows r X = upperRows r Y → X ⊆ Y := by
    intro X Y hX hY hXY hR e he
    by_cases hv : upperV r e
    · obtain ⟨f, hf, hfv⟩ := hXY ⟨e, he, hv⟩
      have heq := upperV_unique ((upper_match_info hX).1 e he)
        ((upper_match_info hY).1 f hf) hv hfv
      exact heq ▸ hf
    · have hm : e.1.val % r ∈ upperRows r X :=
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩, rfl⟩
      rw [hR] at hm
      obtain ⟨f, hf, hrow⟩ := Finset.mem_image.mp hm
      obtain ⟨hf, hfv⟩ := Finset.mem_filter.mp hf
      have heq := upperH_unique ((upper_match_info hX).1 e he)
        ((upper_match_info hY).1 f hf) hv hfv hrow.symm
      exact heq ▸ hf
  exact Finset.Subset.antisymm (sub hM hN hV.mp hrows) (sub hN hM hV.mpr hrows.symm)

private theorem upperRows_excludes {p r a : ℕ} {M : Finset (Fin p × Fin p)}
    (hM : M ∈ gridMatchings r (prefixSet (fun i : Fin p => i) a)) (hV : upperHasV r M) :
    (a - 1) % r ∉ upperRows r M ∧ a % r ∉ upperRows r M ∧ (a - 1) % r ≠ a % r := by
  classical
  obtain ⟨e, he, hev⟩ := hV
  have hI := (upper_match_info hM).1 e he
  obtain ⟨hl, hh, hm⟩ := upperV_info hI.1 hI.2.1 hI.2.2 hev
  have hl' : e.1.val = a - 1 := by omega
  refine ⟨?_, ?_, by simpa only [hl', hh] using hm⟩
  · intro hrow
    obtain ⟨f, hf, hmod⟩ := Finset.mem_image.mp hrow
    obtain ⟨hf, hfv⟩ := Finset.mem_filter.mp hf
    have hJ := (upper_match_info hM).1 f hf
    obtain ⟨hstep, _⟩ := upperH_info hJ.1 hJ.2.1 hJ.2.2 hfv
    have hSame : f.1 = e.1 := Fin.ext (upper_eq_mod_interval
      (by omega) (by omega) (hmod.trans (congrArg (fun x : ℕ => x % r) hl').symm))
    exact hfv (by rw [(upper_match_info hM).2 f hf e he (Or.inl hSame)]; exact hev)
  · intro hrow
    obtain ⟨f, hf, hmod⟩ := Finset.mem_image.mp hrow
    obtain ⟨hf, hfv⟩ := Finset.mem_filter.mp hf
    have hJ := (upper_match_info hM).1 f hf
    obtain ⟨hstep, hmod'⟩ := upperH_info hJ.1 hJ.2.1 hJ.2.2 hfv
    have hSame : e.2 = f.2 := Fin.ext (upper_eq_mod_interval
      (by omega) (by omega) ((congrArg (fun x : ℕ => x % r) hh).trans (hmod.symm.trans hmod')))
    exact hfv (by rw [(upper_match_info hM).2 f hf e he (Or.inr hSame.symm)]; exact hev)

theorem upper_matches {p r c : ℕ} (hr : 2 ≤ r) (_hc : r < c) (_h : r * c = p) (a : ℕ) :
    (gridMatchings r (prefixSet (fun i : Fin p => i) a)).card ≤ 5 * 2 ^ (r - 2) := by
  classical
  let allM := gridMatchings r (prefixSet (fun i : Fin p => i) a)
  let withV := allM.filter (upperHasV r)
  let withoutV := allM.filter (fun M => ¬ upperHasV r M)
  have hr0 : 0 < r := by omega
  have hWithout : withoutV.card ≤ 2^r := by
    rw [← Finset.card_range r, ← Finset.card_powerset]
    apply Finset.card_le_card_of_injOn (upperRows r) (t := (Finset.range r).powerset)
    · intro M hM
      exact Finset.mem_powerset.mpr (upperRows_subset hr0)
    · intro M hM N hN heq
      obtain ⟨hM, hMV⟩ := Finset.mem_filter.mp hM
      obtain ⟨hN, hNV⟩ := Finset.mem_filter.mp hN
      exact upperRows_inj hM hN (iff_of_false hMV hNV) heq
  have hWith : withV.card ≤ 2^(r-2) := by
    by_cases hn : withV.Nonempty
    · obtain ⟨M, hM⟩ := hn
      obtain ⟨hM, hMV⟩ := Finset.mem_filter.mp hM
      have hne := (upperRows_excludes hM hMV).2.2
      let T := ((Finset.range r).erase ((a - 1) % r)).erase (a % r)
      have hTc : T.card = r - 2 := by
        dsimp only [T]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
          ⟨hne.symm, Finset.mem_range.mpr (Nat.mod_lt _ hr0)⟩),
          Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.mod_lt _ hr0)), Finset.card_range]
        omega
      rw [← hTc, ← Finset.card_powerset]
      apply Finset.card_le_card_of_injOn (upperRows r) (t := T.powerset)
      · intro N hN
        obtain ⟨hN, hNV⟩ := Finset.mem_filter.mp hN
        obtain ⟨h1, h2, _⟩ := upperRows_excludes hN hNV
        apply Finset.mem_powerset.mpr
        intro i hi
        exact Finset.mem_erase.mpr ⟨fun he => h2 (he ▸ hi), Finset.mem_erase.mpr
          ⟨fun he => h1 (he ▸ hi), upperRows_subset hr0 hi⟩⟩
      · intro N hN K hK heq
        obtain ⟨hN, hNV⟩ := Finset.mem_filter.mp hN
        obtain ⟨hK, hKV⟩ := Finset.mem_filter.mp hK
        exact upperRows_inj hN hK (iff_of_true hNV hKV) heq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
      exact Nat.zero_le _
  have hSplit : withV.card + withoutV.card = allM.card :=
    Finset.card_filter_add_card_filter_not (s := allM) (upperHasV r)
  have hp : 2^r = 4 * 2^(r-2) := by
    conv_lhs => rw [show r = 2 + (r-2) by omega]
    rw [Nat.pow_add]
  change allM.card ≤ _
  omega

end PEqualNP.Outside.L_lib_3102_aux
open PEqualNP.Outside.L_lib_3102_aux
theorem PEqualNP.Outside.L_lib_3102 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
  let reader := fun (q : Nat) (pos : V → V) (out : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, out x ↔ reject ((List.range p).foldl
        (fun state i => stepAt i state (x (pos (Fin.ofNat p i)))) start)
  let target := fun (E : V → V → Prop) (x : Word) =>
    ∀ i : V, x (x i) = i ∧ (x i = i ∨ E i (x i))
  let covers := fun (q : Nat) (pos : V → V) (E : V → V → Prop) =>
    ∃ D : Word → Prop, reader q pos D ∧
      ∀ x : Word, (target E x → D x) ∧ (D x → ¬ F x)
  ∀ r c : Nat, 2 ≤ r → r < c → r*c = p →
    let E := fun (u v : V) =>
      Nat.dist (u.val/r) (v.val/r) + Nat.dist (u.val % r) (v.val % r) = 1
    let rowOrder := fun (i : V) => Fin.ofNat p ((i.val % c)*r + i.val/c)
    ∀ q : Nat,
      (∀ pos : Equiv.Perm V, covers q (fun i => pos i) E → 2^r + 1 ≤ q) ∧
      (covers q (fun i => i) E ↔ 5*2^(r-2) + 1 ≤ q) ∧
      (reader q (fun i => i) (target E) ↔ 5*2^(r-2) + 1 ≤ q) ∧
      (covers q rowOrder E → 2^c + 1 ≤ q)) := by
  intro k n p m V h bottom fits F Word reader target covers r c hr hc hrc E rowOrder q
  have hp : 2 ≤ p := by dsimp only [p,n]; omega
  haveI : NeZero p := ⟨by omega⟩
  have hF (x : V → Fin p) : ¬F x ↔ Function.Surjective x :=
    (not_congr (Foundation.physIff k x)).trans not_not
  have main (pos : Equiv.Perm V) :
      (reader q (fun i => pos i) (target E) ↔ Foundation.Mn.FitsQ p q
        (fun b => (gridMatchings r (prefixSet pos b)).card)) ∧
      (covers q (fun i => pos i) E ↔ Foundation.Mn.FitsQ p q
        (fun b => nEnds r (prefixSet pos b))) := by
    obtain ⟨hR,hD⟩ := gridPrices hp r pos q
    refine ⟨hR, ⟨?_, ?_⟩⟩
    · rintro ⟨D,readerD,h⟩
      exact hD.1 ⟨D,readerD, fun x => ⟨(h x).1, fun hx => (hF x).1 ((h x).2 hx)⟩⟩
    · intro h
      obtain ⟨D,readerD,hs⟩ := hD.2 h
      exact ⟨D,readerD, fun x => ⟨(hs x).1, fun hx => (hF x).2 ((hs x).2 hx)⟩⟩
  obtain ⟨b,hb,hbp,hN⟩ := lower_exact hr hc hrc
  have hU := upper_matches hr hc hrc
  have idR := (main (Equiv.refl V)).1
  have idD := (main (Equiv.refl V)).2
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro pos hD
    obtain ⟨a,ha,hap,M,hm,hcard⟩ := arbitraryLayoutMatching hr hc hrc pos
    have h1 := (main pos).2.1 hD |>.2 a ha hap
    exact (Nat.add_le_add_right ((Nat.pow_le_pow_right (by decide : 0 < 2) hcard).trans (nEnds_of_matching hm)) 1).trans h1
  · intro hD
    exact (Nat.add_le_add_right hN 1).trans ((idD.1 hD).2 b hb hbp)
  · intro hq
    exact idD.2 (cap_from_upper (fun a => (nEnds_le_card _).trans (hU a)) hq)
  · intro hR
    exact (Nat.add_le_add_right (hN.trans (nEnds_le_card _)) 1).trans ((idR.1 hR).2 b hb hbp)
  · intro hq
    exact idR.2 (cap_from_upper hU hq)
  · intro hD
    have hRow : (fun i => rowPerm r c p hrc i) = rowOrder := rowPerm_fn hrc
    have hD' : covers q (fun i => rowPerm r c p hrc i) E := hRow ▸ hD
    have hcp : c ≤ p := by rw [←hrc]; nlinarith
    exact (Nat.add_le_add_right (rowCut hr hc hrc) 1).trans
      (((main (rowPerm r c p hrc)).2.1 hD').2 c (by omega) hcp)
