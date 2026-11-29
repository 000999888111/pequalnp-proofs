import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3079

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

abbrev Vert (k : Nat) := Fin (2*(k+1))

def geomF (k : Nat) (x : Vert k → Vert k) : Prop :=
  actualFits k (2*(k+1)) (fun i => (x (Fin.ofNat (2*(k+1)) i)).val)

theorem geomF_iff (k : Nat) (x : Vert k → Vert k) : geomF k x ↔ ¬ Function.Surjective x := by
  classical
  rw [geomF, actualFits_iff k _ (by omega) _ (fun i _ => (x _).isLt)]
  constructor
  · rintro ⟨t,ht⟩ onto
    obtain ⟨i,hi⟩ := onto t
    have hn := ht i.val i.isLt
    have he : Fin.ofNat (2*(k+1)) i.val = i := by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt
    exact hn (by rw [he,hi])
  · intro h
    by_contra! hm
    apply h
    intro t
    obtain ⟨i,hi,ht⟩ := hm t
    exact ⟨Fin.ofNat (2*(k+1)) i, Fin.ext ht.symm⟩

end PEqualNP.Outside.L_lib_3079

namespace PEqualNP.Outside.L_lib_3079
namespace Scan

variable {V : Type*}

def target (E : V → V → Prop) (x : V → V) : Prop :=
  ∀ i, x (x i) = i ∧ (x i = i ∨ E i (x i))

def run {S : Type*} (init : S) (step : Nat → S → V → S) (pos : Nat → V)
    (x : V → V) : Nat → S
  | 0 => init
  | n+1 => step n (run init step pos x n) (x (pos n))

theorem run_fold {S : Type*} (init : S) (step : Nat → S → V → S) (pos : Nat → V)
    (x : V → V) (n : Nat) :
    run init step pos x n = (List.range n).foldl (fun s j => step j s (x (pos j))) init := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run,List.range_succ,List.foldl_append,ih]

theorem run_from {S : Type*} (init : S) (step : Nat → S → V → S) (pos : Nat → V)
    {x y : V → V} {a b : Nat} (ab : a ≤ b)
    (start : run init step pos x a = run init step pos y a)
    (same : ∀ i, a ≤ i → i < b → x (pos i) = y (pos i)) :
    run init step pos x b = run init step pos y b := by
  induction b, ab using Nat.le_induction with
  | base => exact start
  | succ b hab ih =>
    rw [run, run, ih (fun i hi hj => same i hi (by omega)), same b hab (by omega)]

def soundReader (E : V → V → Prop) (len : Nat) (pos : Nat → V)
    (init : Fin 3) (step : Nat → Fin 3 → V → Fin 3) (accept : Fin 3 → Prop) : Prop :=
  (∀ x, target E x → accept (run init step pos x len)) ∧
  (∀ x, accept (run init step pos x len) → Function.Surjective x)

variable [DecidableEq V]

theorem target_swap {E : V → V → Prop} (sym : ∀ i j, E i j ↔ E j i) (v w : V)
    (allow : w=v ∨ E v w) : target E (Equiv.swap v w) := by
  intro i
  refine ⟨by simp,?_⟩
  by_cases i1 : i=v
  · subst i; simpa using allow
  by_cases i2 : i=w
  · subst i
    rw [Equiv.swap_apply_right]
    rcases allow with e | adj
    · exact Or.inl e.symm
    · exact Or.inr ((sym _ _).mp adj)
  · exact Or.inl (Equiv.swap_apply_of_ne_of_ne i1 i2)

theorem update_not_onto (x : V ≃ V) (v z : V) (bad : z ≠ x v) :
    ¬ Function.Surjective (Function.update (x : V → V) v z) := by
  intro onto
  obtain ⟨u,hu⟩ := onto (x v)
  by_cases uv : u=v
  · subst u; exact bad (by simpa using hu)
  · exact uv (x.injective (by simpa [Function.update_of_ne uv] using hu))

theorem must_read {E : V → V → Prop} {len : Nat} {pos : Nat → V}
    {init : Fin 3} {step : Nat → Fin 3 → V → Fin 3} {accept : Fin 3 → Prop}
    (ok : soundReader E len pos init step accept) (v z : V) (vz : z ≠ v) :
    ∃ i < len, pos i = v := by
  by_contra! off
  let w := Function.update (id : V → V) v z
  have st : run init step pos id len = run init step pos w len := by
    apply run_from init step pos (x:=id) (y:=w) (a:=0) (b:=len) (by omega) rfl
    intro i _ hi
    simp [w,Function.update_of_ne (off i hi)]
  have good := ok.1 id (fun i => ⟨rfl,Or.inl rfl⟩)
  rw [st] at good
  exact update_not_onto (Equiv.refl V) v z vz (ok.2 w good)

variable [Fintype V]

theorem singles_bound {f : V → Fin 3} {T : Finset V} (large : 3 < Fintype.card V)
    (uniq : ∀ w ∈ T, ∀ z, f z = f w → z=w) : T.card ≤ 2 := by
  classical
  have size : (T.image f).card = T.card :=
    Finset.card_image_of_injOn (fun a _ b hb eq => uniq b hb a eq)
  have bound := Finset.card_le_univ (T.image f)
  simp only [Fintype.card_fin] at bound
  by_contra! many
  have eq : T.image f = Finset.univ := (T.image f).card_eq_iff_eq_univ.mp (by simp; omega)
  have all : T = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro z
    have h : f z ∈ T.image f := eq ▸ Finset.mem_univ _
    obtain ⟨w,hw,hwz⟩ := Finset.mem_image.mp h
    exact (uniq w hw z hwz.symm) ▸ hw
  have count : T.card = Fintype.card V := by rw [all,Finset.card_univ]
  omega

theorem unique_time {len : Nat} {pos : Nat → V} {v : V}
    (one : ((Finset.range len).filter (fun j => pos j=v)).card ≤ 1)
    {j i : Nat} (hj : j<len) (pj : pos j=v) (hi : i<len) (pi : pos i=v) : i=j :=
  (Finset.card_le_one_iff.mp one)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,pi⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,pj⟩)

theorem singleton_transition {E : V → V → Prop} {len : Nat} {pos : Nat → V}
    {init : Fin 3} {step : Nat → Fin 3 → V → Fin 3} {accept : Fin 3 → Prop}
    (ok : soundReader E len pos init step accept) (sym : ∀ i j, E i j ↔ E j i)
    (v w : V) (allow : w=v ∨ E v w)
    (one : ((Finset.range len).filter (fun j => pos j=v)).card ≤ 1)
    {j : Nat} (hj : j<len) (pj : pos j=v) (z : V) :
    let x := Equiv.swap v w
    let s := run init step pos x j
    step j s z = step j s w → z=w := by
  dsimp only
  intro row
  by_contra bad
  let x := Equiv.swap v w
  let y := Function.update (x : V → V) v z
  have off (i : Nat) (hi : i<len) (ne : i≠j) : pos i ≠ v :=
    fun pi => ne (unique_time one hj pj hi pi)
  have before : run init step pos y j = run init step pos x j := by
    apply run_from init step pos (x:=y) (y:=x) (a:=0) (b:=j) (by omega) rfl
    intro i _ hi
    simp [y,Function.update_of_ne (off i (by omega) (by omega))]
  have after : run init step pos y (j+1) = run init step pos x (j+1) := by
    simpa [run,before,pj,y,x] using row
  have done : run init step pos y len = run init step pos x len := by
    apply run_from _ _ _ (by omega) after
    intro i il ir
    simp [y,Function.update_of_ne (off i ir (by omega))]
  have acc := ok.1 x (target_swap sym v w allow)
  rw [← done] at acc
  exact update_not_onto x v z (by simpa [x] using bad) (ok.2 y acc)

theorem degree_bound {E : V → V → Prop} [DecidableRel E] {len : Nat} {pos : Nat → V}
    {init : Fin 3} {step : Nat → Fin 3 → V → Fin 3} {accept : Fin 3 → Prop}
    (ok : soundReader E len pos init step accept) (sym : ∀ i j, E i j ↔ E j i)
    (irr : ∀ i, ¬ E i i) (v : V)
    (one : ((Finset.range len).filter (fun j => pos j=v)).card ≤ 1) :
    (Finset.univ.filter (E v)).card ≤ 5 := by
  classical
  let N := Finset.univ.filter (E v)
  have nc : v ∉ N := by simp [N,irr]
  let P := insert v N
  have cp : P.card = N.card + 1 := Finset.card_insert_of_notMem nc
  by_cases small : Fintype.card V ≤ 3
  · have h := Finset.card_le_univ N
    change N.card ≤ 5; omega
  have zv : ∃ z : V, z ≠ v := by
    by_contra! h
    have h' : (Finset.univ : Finset V) = {v} := by ext x; simp [h x]
    have c := congrArg Finset.card h'
    simp at c
    omega
  obtain ⟨z,hz⟩ := zv
  obtain ⟨j,hj,pj⟩ := must_read ok v z hz
  let row := fun w => run init step pos (Equiv.swap v w) j
  have each (s : Fin 3) : (P.filter (fun w => row w = s)).card ≤ 2 := by
    apply singles_bound (f:=step j s) (by omega)
    intro w hw u eq
    obtain ⟨wp,rs⟩ := Finset.mem_filter.mp hw
    have allow : w=v ∨ E v w := by simpa [P,N] using wp
    rw [← rs] at eq
    exact singleton_transition ok sym v w allow one hj pj u eq
  have total := Finset.card_eq_sum_card_fiberwise
    (s:=P) (t:=(Finset.univ : Finset (Fin 3))) (f:=row) (fun _ _ => Finset.mem_univ _)
  have limit := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun s _ => each s)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at limit
  change N.card ≤ 5
  omega

end Scan
end PEqualNP.Outside.L_lib_3079

namespace PEqualNP.Outside.L_lib_3079.Scan

variable {V : Type*} [Fintype V] [DecidableEq V]

def mix (A : Finset V) (x y : V → V) (u : V) : V := if u ∈ A then x u else y u

def orderCut (W A : Finset V) (pos : Nat → V) (t len : Nat) : Prop :=
  A ⊆ W ∧ t ≤ len ∧ (∀ j < t, pos j ∈ W → pos j ∈ A) ∧
    (∀ j, t ≤ j → j < len → pos j ∉ A)

theorem splice {W A : Finset V} {pos : Nat → V} {t len : Nat}
    (cut : orderCut W A pos t len) (init : Fin 3) (step : Nat → Fin 3 → V → Fin 3)
    (x y : V → V) (off : ∀ u ∉ W, x u = y u)
    (same : run init step pos x t = run init step pos y t) :
    run init step pos (mix A x y) len = run init step pos y len := by
  have first : run init step pos (mix A x y) t = run init step pos x t := by
    apply run_from _ _ _ (x:=mix A x y) (y:=x) (a:=0) (b:=t) (by omega) rfl
    intro j _ hj
    by_cases hw : pos j ∈ W
    · simp [mix,cut.2.2.1 j hj hw]
    · simp [mix,off _ hw]
  apply run_from _ _ _ cut.2.1 (first.trans same)
  intro j h hr
  simp [mix,cut.2.2.2 j h hr]

def exchange : Option (V × V) → V ≃ V
  | none => Equiv.refl V
  | some (a,b) => Equiv.swap a b

def crossOK (E : V → V → Prop) (A W : Finset V) : Option (V × V) → Prop
  | none => True
  | some (a,b) => a ∈ A ∧ b ∈ W ∧ b ∉ A ∧ E a b

theorem exchange_off {E : V → V → Prop} {A W : Finset V} (sub : A ⊆ W)
    {o : Option (V×V)} (good : crossOK E A W o) (u : V) (hu : u ∉ W) : exchange o u = u := by
  rcases o with _|⟨a,b⟩
  · rfl
  · exact Equiv.swap_apply_of_ne_of_ne (fun eq => hu (eq ▸ sub good.1))
      (fun eq => hu (eq ▸ good.2.1))

theorem exchange_target {E : V → V → Prop} (sym : ∀ a b, E a b ↔ E b a)
    {A W : Finset V} {o : Option (V × V)} (good : crossOK E A W o) :
    target E (exchange o) := by
  rcases o with _|⟨a,b⟩
  · exact fun _ => ⟨rfl,Or.inl rfl⟩
  · exact target_swap sym _ _ (Or.inr good.2.2.2)

theorem exchange_inventory {E : V → V → Prop} {A W : Finset V} {a b : V}
    (good : crossOK E A W (some (a,b))) :
    A.image (exchange (some (a,b))) = insert b (A.erase a) := by
  apply Finset.coe_injective
  simp only [Finset.coe_image, Finset.coe_insert, Finset.coe_erase, exchange]
  rw [Equiv.image_swap_of_mem_of_notMem (s:=(A : Set V)) good.1 good.2.2.1]
  have ne : a≠b := fun h => good.2.2.1 (h ▸ good.1)
  ext u
  simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
  grind

theorem exchange_distinct {E : V → V → Prop} {A W : Finset V}
    {i j : Option (V × V)} (oi : crossOK E A W i) (oj : crossOK E A W j)
    (h : A.image (exchange i) = A.image (exchange j)) : i=j := by
  rcases i with _|⟨a,b⟩ <;> rcases j with _|⟨c,d⟩
  · rfl
  · rw [exchange_inventory oj] at h
    have mem : d ∈ A.image (exchange none) := h ▸ Finset.mem_insert_self _ _
    exact False.elim (oj.2.2.1 (by simpa [exchange] using mem))
  · rw [exchange_inventory oi] at h
    have mem : b ∈ A.image (exchange none) := h ▸ Finset.mem_insert_self _ _
    exact False.elim (oi.2.2.1 (by simpa [exchange] using mem))
  · rw [exchange_inventory oi,exchange_inventory oj] at h
    have mb : b ∈ insert d (A.erase c) := h ▸ Finset.mem_insert_self _ _
    have bd : b=d := (Finset.mem_insert.mp mb).resolve_right (fun e => oi.2.2.1 (Finset.mem_erase.mp e).2)
    subst d
    have ac : a=c := by
      by_contra ne
      have ma : a ∈ insert b (A.erase c) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,oi.1⟩)
      rw [← h] at ma
      rcases Finset.mem_insert.mp ma with ab | impossible
      · exact oi.2.2.1 (ab ▸ oi.1)
      · exact (Finset.mem_erase.mp impossible).1 rfl
    subst c; rfl

theorem inventory_subset {A : Finset V} (x : V → V) (y : V ≃ V)
    (onto : Function.Surjective (mix A x y)) : A.image y ⊆ A.image x := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨v,hv⟩ := onto (y u)
  by_cases av : v∈A
  · exact Finset.mem_image.mpr ⟨v,av,by simpa [mix,av] using hv⟩
  · exact False.elim (av ((y.injective (by simpa [mix,av] using hv)) ▸ hu))

theorem cross_bounds {E : V → V → Prop} {W A : Finset V} {pos : Nat → V} {t len : Nat}
    {init : Fin 3} {step : Nat → Fin 3 → V → Fin 3} {accept : Fin 3 → Prop}
    (ok : soundReader E len pos init step accept) (sym : ∀ i j, E i j ↔ E j i)
    (cut : orderCut W A pos t len) (C : Finset (V×V))
    (valid : ∀ e ∈ C, crossOK E A W (some e)) :
    C.card ≤ 2 ∧ (1 < A.card → C.card ≤ 1) := by
  classical
  let S := insert (none : Option (V×V)) (C.image some)
  have good {o} (ho : o∈S) : crossOK E A W o := by
    rcases Finset.mem_insert.mp ho with e | m
    · subst o; trivial
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m; exact valid j hj
  let state := fun o => run init step pos (exchange o) t
  have imageSub {i j} (hi : i∈S) (hj : j∈S) (h : state i=state j) :
      A.image (exchange j) ⊆ A.image (exchange i) := by
    apply inventory_subset
    apply ok.2
    rw [splice cut init step _ _ _ h]
    · exact ok.1 _ (exchange_target sym (good hj))
    · intro u hu
      rw [exchange_off cut.1 (good hi) u hu,exchange_off cut.1 (good hj) u hu]
  have inj : Set.InjOn state S :=
    fun _ hi _ hj h => exchange_distinct (good hi) (good hj)
      (Finset.Subset.antisymm (imageSub hj hi h.symm) (imageSub hi hj h))
  have count : (S.image state).card = C.card + 1 := by
    rw [Finset.card_image_of_injOn inj]
    simp [S,Finset.card_image_of_injective _ (Option.some_injective _)]
  have bound := Finset.card_le_univ (S.image state)
  simp only [Fintype.card_fin] at bound
  refine ⟨by omega,?_⟩
  intro large
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp large
  let d := Function.update (id : V → V) a b
  have dead : run init step pos d t ∉ S.image state := by
    intro mem
    obtain ⟨o,ho,eq⟩ := Finset.mem_image.mp mem
    have finish := splice cut init step d (exchange o) (fun u hu => by
      rw [exchange_off cut.1 (good ho) u hu]
      have ne : u ≠ a := fun e => hu (e ▸ cut.1 ha)
      simp [d, Function.update_of_ne ne]) eq.symm
    have on := ok.1 _ (exchange_target sym (good ho))
    rw [← finish] at on
    have inject := Finite.injective_iff_surjective.mpr (ok.2 _ on)
    exact ab (inject (by simp [mix,ha,hb,d,Function.update_of_ne ab.symm]))
  have neq : S.image state ≠ Finset.univ := fun e => dead (e ▸ Finset.mem_univ _)
  have less := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr neq)
  simp only [Finset.card_univ,Fintype.card_fin] at less
  omega

end PEqualNP.Outside.L_lib_3079.Scan

namespace PEqualNP.Outside.L_lib_3079.Scan

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

theorem lower_graph {E : V → V → Prop} [DecidableRel E] {len : Nat} {pos : Nat → V}
    {init : Fin 3} {step : Nat → Fin 3 → V → Fin 3} {accept : Fin 3 → Prop}
    (ok : soundReader E len pos init step accept) (sym : ∀ i j, E i j ↔ E j i)
    (irr : ∀ v, ¬ E v v) (outside : Finset V)
    (once : ∀ v ∈ outside, ((Finset.range len).filter (fun j => pos j=v)).card ≤ 1) :
    (∀ W : Finset V, W ⊆ outside → W.Nonempty → ∃ v ∈ W, (W.filter (E v)).card ≤ 1) ∧
    (∀ v ∈ outside, (Finset.univ.filter (E v)).card ≤ 5 ∧ (outside.filter (E v)).card ≤ 2) := by
  classical
  have has (v : V) : ∃ i < len, pos i = v := by
    obtain ⟨z,hz⟩ := exists_ne v
    exact must_read ok v z hz
  choose time ht hp using has
  have inj : Function.Injective time := fun a b eq => (hp a).symm.trans ((congrArg pos eq).trans (hp b))
  let part := fun (W : Finset V) (t : Nat) => W.filter (fun a => time a < t)
  have cut (W : Finset V) (sub : W ⊆ outside) (t : Nat) (tl : t ≤ len) :
      orderCut W (part W t) pos t len := by
    refine ⟨Finset.filter_subset _ _,tl,?_,?_⟩
    · intro j hj hw
      have eq := unique_time (once _ (sub hw)) (ht (pos j)) (hp (pos j)) (by omega : j<len) rfl
      exact Finset.mem_filter.mpr ⟨hw,by omega⟩
    · intro j low hi mem
      obtain ⟨hw,earlier⟩ := Finset.mem_filter.mp mem
      have eq := unique_time (once _ (sub hw)) (ht (pos j)) (hp (pos j)) hi rfl
      omega
  have incoming (W : Finset V) (sub : W ⊆ outside) (v : V) (hv : v ∈ W) :
      ((W.filter (E v)).filter (fun u => time u < time v)).card ≤ 1 := by
    let L := (W.filter (E v)).filter (fun u => time u < time v)
    let A := part W (time v)
    let C := L.image (fun u => (u,v))
    have good (e : V × V) (he : e∈C) : crossOK E A W (some e) := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hu
      obtain ⟨uw,vu⟩ := Finset.mem_filter.mp mem
      exact ⟨Finset.mem_filter.mpr ⟨uw,lt⟩,hv,fun bad => (lt_irrefl _ (Finset.mem_filter.mp bad).2),(sym _ _).mp vu⟩
    have bound := (cross_bounds ok sym (cut W sub _ (ht v).le) C good).2
    have cc : C.card = L.card := Finset.card_image_of_injective _ (fun u w h => congrArg Prod.fst h)
    have subA : L ⊆ A := fun u hu => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1,(Finset.mem_filter.mp hu).2⟩
    by_contra! bad
    change 1 < L.card at bad
    have r := bound (lt_of_lt_of_le bad (Finset.card_le_card subA))
    omega
  refine ⟨?_,?_⟩
  · intro W sub nonempty
    obtain ⟨v,hv,largest⟩ := W.exists_max_image time nonempty
    refine ⟨v,hv,?_⟩
    have eq : (W.filter (E v)).filter (fun u => time u < time v) = W.filter (E v) := by
      apply Finset.filter_true_of_mem
      intro u hu
      obtain ⟨uw,vu⟩ := Finset.mem_filter.mp hu
      exact lt_of_le_of_ne (largest u uw) (fun e => irr v (inj e ▸ vu))
    simpa [eq] using incoming W sub v hv
  · intro v hv
    refine ⟨degree_bound ok sym irr v (once v hv),?_⟩
    let N := outside.filter (E v)
    let L := N.filter (fun u => time u < time v)
    let R := N.filter (fun u => ¬ time u < time v)
    let A := part outside (time v+1)
    let C := R.image (fun u => (v,u))
    have good (e : V × V) (he : e∈C) : crossOK E A outside (some e) := by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨mem,gt⟩ := Finset.mem_filter.mp hu
      obtain ⟨uw,vu⟩ := Finset.mem_filter.mp mem
      have neq : time u ≠ time v := fun eq => irr v (inj eq ▸ vu)
      refine ⟨Finset.mem_filter.mpr ⟨hv,by omega⟩,uw,?_,vu⟩
      intro bad
      have := (Finset.mem_filter.mp bad).2
      omega
    have bound := cross_bounds ok sym (cut outside (fun _ h => h) _ (ht v)) C good
    have cc : C.card = R.card := Finset.card_image_of_injective _ (fun u w h => congrArg Prod.snd h)
    have ll : L.card ≤ 1 := incoming outside (fun _ h => h) v hv
    have sum : L.card + R.card = N.card := Finset.card_filter_add_card_filter_not _
    change N.card ≤ 2
    by_cases empty : L.card = 0
    · omega
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
    obtain ⟨un,earlier⟩ := Finset.mem_filter.mp hu
    obtain ⟨uo,vu⟩ := Finset.mem_filter.mp un
    have large : 1 < A.card := Finset.one_lt_card.mpr
      ⟨v, Finset.mem_filter.mpr ⟨hv,by omega⟩,u,Finset.mem_filter.mpr ⟨uo,by omega⟩,
       fun eq => irr v (eq ▸ vu)⟩
    have r := bound.2 large
    omega

end PEqualNP.Outside.L_lib_3079.Scan

namespace PEqualNP.Outside.L_lib_3079.Trails
open SimpleGraph
open scoped Sym2

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

abbrev Piece (G : SimpleGraph V) := (a : V) × (b : V) × G.Walk a b

def edges (p : Piece G) : Multiset (Sym2 V) := p.2.2.edges
def vertices (p : Piece G) : Multiset V := p.2.2.support
def ends (p : Piece G) : Multiset V := p.1 ::ₘ {p.2.1}

def master (F : Multiset (Piece G)) := F.bind edges
def visited (F : Multiset (Piece G)) := F.bind vertices
def endpoints (F : Multiset (Piece G)) := F.bind ends

theorem incidence_count {a b : V} (p : G.Walk a b) (v : V) :
    2 * p.support.count v = (p.edges.countP (fun e => v ∈ e)) +
      (if a=v then 1 else 0) + (if b=v then 1 else 0) := by
  induction p with
  | @nil u => by_cases h : u=v <;> simp [h,List.count_cons,eq_comm]
  | @cons a b c adj p ih =>
    have ab : a≠b := adj.ne
    simp only [Walk.support_cons,Walk.edges_cons,List.count_cons,List.countP_cons,Sym2.mem_iff]
    simp only [beq_iff_eq,decide_eq_true_eq]
    split_ifs at * <;> grind

theorem count_piece (p : Piece G) (v : V) :
    2*(vertices p).count v = ((edges p).filter (fun e => v∈e)).card + (ends p).count v := by
  rcases p with ⟨a,b,p⟩
  simpa [vertices,edges,ends,Multiset.countP_eq_card_filter, ← Multiset.coe_countP, add_assoc,
    Multiset.count_cons,Multiset.count_singleton,eq_comm,add_comm,add_left_comm] using incidence_count p v

theorem count_family (F : Multiset (Piece G)) (v : V) :
    2*(visited F).count v = ((master F).filter (fun e => v∈e)).card + (endpoints F).count v := by
  induction F using Multiset.induction_on with
  | empty => simp [visited,master,endpoints]
  | cons p F ih =>
    simp only [visited,master,endpoints,Multiset.cons_bind,Multiset.count_add,
      Multiset.filter_add,Multiset.card_add] at *
    have one := count_piece p v
    omega

theorem singleton_edge {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ p : Piece G, edges p = {e} := by
  induction e using Sym2.ind with
  | h a b => exact ⟨⟨a,b, (G.mem_edgeSet.mp he).toWalk⟩,rfl⟩

theorem family_exists (T : Finset (Sym2 V)) (valid : ∀ e∈T, e∈G.edgeSet) :
    ∃ F : Multiset (Piece G), master F = T.val := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,rfl⟩
  | insert e T he ih =>
    obtain ⟨F,hF⟩ := ih (fun e h => valid _ (Finset.mem_insert_of_mem h))
    obtain ⟨p,hp⟩ := singleton_edge (valid e (Finset.mem_insert_self _ _))
    refine ⟨p ::ₘ F,?_⟩
    rw [master,Multiset.cons_bind]
    change edges p + master F = _
    rw [hp,hF, ← Finset.cons_eq_insert e T he]
    rfl

theorem merge {p q : Piece G} {v : V} (hp : v ∈ ends p) (hq : v ∈ ends q) :
    ∃ r : Piece G, edges r = edges p + edges q := by
  rcases p with ⟨a,b,p⟩
  rcases q with ⟨c,d,q⟩
  simp only [ends,Multiset.mem_cons,Multiset.mem_singleton] at hp hq
  rcases hp with h|h <;> rcases hq with k|k
  · subst a; subst c
    exact ⟨⟨b,d,p.reverse.append q⟩,by simp only [edges,Walk.edges_append,Walk.edges_reverse, ← Multiset.coe_add,Multiset.coe_reverse]⟩
  · subst a; subst d
    exact ⟨⟨b,c,p.reverse.append q.reverse⟩,by simp only [edges,Walk.edges_append,Walk.edges_reverse, ← Multiset.coe_add,Multiset.coe_reverse]⟩
  · subst b; subst c
    exact ⟨⟨a,d,p.append q⟩,by simp [edges,Walk.edges_append]⟩
  · subst b; subst d
    exact ⟨⟨a,c,p.append q.reverse⟩,by simp only [edges,Walk.edges_append,Walk.edges_reverse, ← Multiset.coe_add,Multiset.coe_reverse]⟩

theorem minimizer {α : Type*} (P : α → Prop) (f : α → Nat) (someP : ∃ x,P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  have h : ∃ k, ∃ x, P x ∧ f x=k := by
    obtain ⟨x,hx⟩ := someP
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,eq⟩ := Nat.find_spec h
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [eq]
  exact Nat.find_min' h ⟨y,hy,rfl⟩

def bad (U : Finset V) (p : Piece G) : Prop := p.1∈U ∧ p.1=p.2.1

theorem optimal [Fintype V] [DecidableRel G.Adj] (U : Finset V) :
    ∃ F : Multiset (Piece G), master F = G.edgeFinset.val ∧
      (∀ Q : Multiset (Piece G), master Q = G.edgeFinset.val → F.card ≤ Q.card) ∧
      (∀ Q : Multiset (Piece G), master Q = G.edgeFinset.val → Q.card=F.card →
        F.countP (fun p : Piece G => p.1 ∈ U ∧ p.1=p.2.1) ≤ Q.countP (fun p : Piece G => p.1∈U ∧ p.1=p.2.1)) := by
  classical
  let ok := fun F : Multiset (Piece G) => master F = G.edgeFinset.val
  obtain ⟨F,hF,small⟩ := minimizer ok Multiset.card
    (family_exists G.edgeFinset (fun _ h => G.mem_edgeFinset.mp h))
  let keep := fun Q : Multiset (Piece G) => ok Q ∧ Q.card=F.card
  obtain ⟨Q,hQ,best⟩ := minimizer keep (fun S => S.countP (fun p : Piece G => p.1∈U ∧ p.1=p.2.1)) ⟨F,hF,rfl⟩
  exact ⟨Q,hQ.1, fun T ht => hQ.2 ▸ small T ht,
    fun T ht size => best T ⟨ht,size.trans hQ.2⟩⟩

end PEqualNP.Outside.L_lib_3079.Trails

namespace PEqualNP.Outside.L_lib_3079.Trails
open SimpleGraph
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem circuit_leaves {a : V} (p : G.Walk a a) (hc : p.IsCircuit) (U : Finset V)
    (forest : ∀ W : Finset V, W ⊆ U → W.Nonempty → ∃ v ∈ W, (W.filter (G.Adj v)).card ≤ 1) :
    ∃ w ∈ p.support, w ∉ U := by
  classical
  by_contra! all
  let c := p.cycleBypass
  have cy : c.IsCycle := hc.isCycle_cycleBypass
  let W := c.support.toFinset
  have sub : W ⊆ U := fun u hu => all _ (p.support_cycleBypass_sublist_support.subset (List.mem_toFinset.mp hu))
  have non : W.Nonempty := ⟨a,List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨v,hv,low⟩ := forest W sub non
  have vm : v ∈ c.support := List.mem_toFinset.mp hv
  let r := c.rotate v vm
  have cr : r.IsCycle := (Walk.isCycle_rotate vm).mpr cy
  have back {z : V} (hz : z∈r.support) : z ∈ W :=
    List.mem_toFinset.mpr ((c.mem_support_rotate_iff v vm).mp hz)
  have fst : r.snd ∈ W.filter (G.Adj v) := Finset.mem_filter.mpr
    ⟨back (r.getVert_mem_support 1),Walk.adj_snd cr.not_nil⟩
  have lst : r.penultimate ∈ W.filter (G.Adj v) := Finset.mem_filter.mpr
    ⟨back (r.getVert_mem_support _),(Walk.adj_penultimate cr.not_nil).symm⟩
  exact cr.snd_ne_penultimate (Finset.card_le_one_iff.mp low fst lst)

theorem endpoint_bounds (F : Multiset (Piece G)) (U : Finset V)
    (cover : master F = G.edgeFinset.val)
    (small : ∀ Q : Multiset (Piece G), master Q = G.edgeFinset.val → F.card ≤ Q.card)
    (best : ∀ Q : Multiset (Piece G), master Q = G.edgeFinset.val → Q.card=F.card →
      F.countP (fun p : Piece G => p.1∈U ∧ p.1=p.2.1) ≤ Q.countP (fun p : Piece G => p.1∈U ∧ p.1=p.2.1))
    (forest : ∀ W : Finset V, W ⊆ U → W.Nonempty → ∃ v ∈ W, (W.filter (G.Adj v)).card ≤ 1)
    (v : V) :
    (endpoints F).count v ≤ 2 ∧ (v∈U → (endpoints F).count v ≤ 1) := by
  classical
  have noPair {p q : Piece G} {R : Multiset (Piece G)} (hf : F=p::ₘq::ₘR)
      (hp : v∈ends p) (hq : v∈ends q) : False := by
    obtain ⟨r,hr⟩ := merge hp hq
    have cov : master (r::ₘR) = G.edgeFinset.val := by
      rw [← cover,hf]; simp [master,hr,add_assoc]
    have less := small _ cov
    rw [hf] at less
    simp at less
  have noClosed {a : V} {p : G.Walk a a} {R : Multiset (Piece G)}
      (hf : F = (⟨a,a,p⟩ : Piece G)::ₘR) (mem : a∈U) : False := by
    have nodup : (edges (⟨a,a,p⟩ : Piece G) + master R).Nodup := by
      have h := G.edgeFinset.nodup
      rw [← cover,hf] at h
      simpa only [master,Multiset.cons_bind] using h
    have trail : p.IsTrail := ⟨Multiset.coe_nodup.mp (Multiset.nodup_add.mp nodup).1⟩
    have non : ¬ p.Nil := by
      intro nil
      have cov : master R = G.edgeFinset.val := by
        rw [← cover,hf]
        simp [master,edges,Walk.edges_eq_nil.mpr nil]
      have short := small R cov
      rw [hf] at short; simp at short
    obtain ⟨w,hw,wu⟩ := circuit_leaves p ⟨trail,fun h => non (h ▸ Walk.Nil.nil)⟩ U forest
    let q : Piece G := ⟨w,w,p.rotate w hw⟩
    have same : edges q = edges (⟨a,a,p⟩ : Piece G) :=
      Multiset.coe_eq_coe.mpr (p.rotate_edges w hw).perm
    have cov : master (q::ₘR) = G.edgeFinset.val := by
      rw [← cover,hf]; simp [master,same]
    have worse := best (q::ₘR) cov (by simp [hf])
    rw [hf] at worse
    simp [q,Multiset.countP_cons,mem,wu] at worse
  by_cases present : v ∈ endpoints F
  · obtain ⟨p,hp,vp⟩ := Multiset.mem_bind.mp present
    obtain ⟨R,hR⟩ := Multiset.exists_cons_of_mem hp
    have absent : v ∉ endpoints R := by
      intro h
      obtain ⟨q,hq,vq⟩ := Multiset.mem_bind.mp h
      obtain ⟨T,hT⟩ := Multiset.exists_cons_of_mem hq
      exact noPair (hR.trans (congrArg (Multiset.cons p) hT)) vp vq
    have count : (endpoints F).count v = (ends p).count v := by
      rw [hR]
      simp only [endpoints, Multiset.cons_bind, Multiset.count_add]
      change _ + (endpoints R).count v = _
      rw [Multiset.count_eq_zero.mpr absent,Nat.add_zero]
    rw [count]
    rcases p with ⟨a,b,p⟩
    have ab (ha : v=a) (hb : v=b) (u : v∈U) : False := by
      subst a; subst b; exact noClosed hR u
    simp only [ends,Multiset.count_cons,Multiset.count_singleton]
    split_ifs <;> grind
  · simp [Multiset.count_eq_zero.mpr present]

theorem visit_bounds (F : Multiset (Piece G)) (U : Finset V)
    (cover : master F = G.edgeFinset.val)
    (endBound : ∀ v, (endpoints F).count v ≤ 2 ∧ (v∈U → (endpoints F).count v ≤ 1))
    (degrees : ∀ v∈U, G.degree v ≤ 2) (v : V) :
    (visited F).count v ≤ G.degree v / 2 + 1 ∧
      (v∈U → (visited F).count v ≤ 1) ∧
      (0<G.degree v → 0 < (visited F).count v) ∧
      (G.degree v=0 → (visited F).count v=0 ∨ (visited F).count v=1) := by
  have identity := count_family F v
  rw [cover] at identity
  have inc : (Multiset.filter (fun e => v ∈ e) G.edgeFinset.val).card = G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree v, G.incidenceFinset_eq_filter]
    rfl
  rw [inc] at identity
  obtain ⟨all,off⟩ := endBound v
  exact ⟨by omega,fun h => by have := off h; have := degrees v h; omega,by omega,by omega⟩

end PEqualNP.Outside.L_lib_3079.Trails

namespace PEqualNP.Outside.L_lib_3079.Trails
open SimpleGraph
open scoped Sym2

variable {V : Type*} {G : SimpleGraph V}

theorem edge_pair_in_support {u v a b : V} (p : G.Walk u v) (h : s(a,b) ∈ p.edges) :
    [a,b] <:+: p.support ∨ [b,a] <:+: p.support := by
  induction p with
  | nil => simp at h
  | @cons u w z adj p ih =>
    rcases List.mem_cons.mp h with heq | hin
    · have first : [u,w] <:+: (Walk.cons adj p).support := by
        refine ⟨[], p.support.tail, ?_⟩
        simp
      rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl first
      · exact Or.inr first
    · have emb : p.support <:+: (Walk.cons adj p).support := ⟨[u], [], by simp⟩
      exact (ih hin).imp (·.trans emb) (·.trans emb)

theorem fragment_flatMap {P : Type*} {F : List P} (f : P → List V) {p : P} (hp : p ∈ F) :
    f p <:+: F.flatMap f := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hp
  exact ⟨a.flatMap f,b.flatMap f,by simp [List.flatMap_append,List.append_assoc]⟩

theorem family_edge_pair {F : Multiset ((u : V) × (v : V) × G.Walk u v)} {a b : V}
    (h : s(a,b) ∈ F.bind (fun p => (p.2.2.edges : Multiset (Sym2 V)))) :
    let L := F.toList.flatMap (fun p => p.2.2.support)
    [a,b] <:+: L ∨ [b,a] <:+: L := by
  obtain ⟨p,hp,he⟩ := Multiset.mem_bind.mp h
  have emb := fragment_flatMap (F := F.toList) (fun p => p.2.2.support)
    (p := p) (by simpa using hp)
  exact (edge_pair_in_support p.2.2 he).imp (·.trans emb) (·.trans emb)

end PEqualNP.Outside.L_lib_3079.Trails

namespace PEqualNP.Outside.L_lib_3079.Trails
open SimpleGraph
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem schedule_graph (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (forest : ∀ W : Finset V, W ⊆ U → W.Nonempty → ∃ v ∈ W, (W.filter (G.Adj v)).card ≤ 1)
    (degrees : ∀ v∈U, G.degree v ≤ 2) :
    ∃ L : List V, (∀ v, v∈L) ∧ (∀ v∈U, L.count v = 1) ∧
      (∀ v, L.count v ≤ G.degree v / 2 + 1) ∧
      (∀ a b, G.Adj a b → [a,b] <:+: L ∨ [b,a] <:+: L) := by
  classical
  obtain ⟨F,cover,small,best⟩ := optimal (G:=G) U
  have endBound := endpoint_bounds F U cover small best forest
  have visits := visit_bounds F U cover endBound degrees
  let core := F.toList.flatMap fun p => p.2.2.support
  have cnt (v : V) : core.count v = (visited F).count v := by
    have eq : (core : Multiset V) = visited F := by
      calc
        _ = (F.toList : Multiset (Piece G)).bind vertices :=
          (Multiset.coe_bind F.toList (fun p => p.2.2.support)).symm
        _ = _ := by rw [Multiset.coe_toList]; rfl
    simpa using congrArg (Multiset.count v) eq
  let missing := Finset.univ.filter (fun v => v∉core)
  let L := core ++ missing.toList
  have mc (v : V) : missing.toList.count v = if v∈core then 0 else 1 := by
    by_cases h : v∈core
    · rw [if_pos h]
      apply List.count_eq_zero.mpr
      simp [missing,h]
    · rw [if_neg h]
      apply List.count_eq_one_of_mem missing.nodup_toList
      simp [missing,h]
  have count (v : V) : L.count v = if v∈core then (visited F).count v else 1 := by
    by_cases h : v∈core
    · simp [L,List.count_append,mc,h,cnt]
    · simp [L,List.count_append,mc,h,List.count_eq_zero.mpr h]
  refine ⟨L,?_,?_,?_,?_⟩
  · intro v
    by_cases h : v∈core <;> simp [L,missing,h]
  · intro v hu
    rw [count]
    split
    · rename_i h
      have pos := List.count_pos_iff.mpr h
      rw [cnt] at pos
      have bound := (visits v).2.1 hu
      omega
    · rfl
  · intro v
    rw [count]
    split
    · exact (visits v).1
    · omega
  · intro a b adj
    have e : s(a,b) ∈ master F := by rw [cover]; exact G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr adj)
    have delivered := family_edge_pair (G:=G) (F:=F) e
    have extend : core <:+: L := ⟨[],missing.toList,rfl⟩
    exact delivered.imp (·.trans extend) (·.trans extend)

theorem graph_of_relation (E : V → V → Prop) [DecidableRel E]
    (irr : ∀ i, ¬ E i i) (sym : ∀ i j, E i j ↔ E j i) (U : Finset V)
    (forest : ∀ W : Finset V, W ⊆ U → W.Nonempty → ∃ v ∈ W, (W.filter (E v)).card ≤ 1)
    (degrees : ∀ v∈U, (Finset.univ.filter (E v)).card ≤ 2) :
    ∃ L : List V, (∀ v, v∈L) ∧ (∀ v∈U, L.count v=1) ∧
      (∀ v, L.count v ≤ (Finset.univ.filter (E v)).card/2+1) ∧
      (∀ a b, E a b → [a,b] <:+: L ∨ [b,a] <:+: L) := by
  let G : SimpleGraph V := ⟨E,⟨fun _ _ e => (sym _ _).mp e⟩,⟨irr⟩⟩
  letI : DecidableRel G.Adj := inferInstanceAs (DecidableRel E)
  have eq (v : V) : G.degree v = (Finset.univ.filter (E v)).card := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext u
    simp [G]
  obtain ⟨L,all,once,bounds,edges⟩ := schedule_graph G U forest (fun v hv => (eq v) ▸ degrees v hv)
  exact ⟨L,all,once,fun v => (eq v) ▸ bounds v,edges⟩

end PEqualNP.Outside.L_lib_3079.Trails

namespace PEqualNP.Outside.L_lib_3079.Scan.TrailReader

variable {V : Type*}

def allowed (E : V → V → Prop) (u v : V) : Prop := v = u ∨ E u v

def busy (pos : Nat → V) (link : Nat → Prop) (x : V → V) : Nat → Prop
  | 0 => False
  | j + 1 => link j ∧ x (pos j) = pos (j+1)

noncomputable def encode (p : Prop) : Fin 3 := by
  classical
  exact if p then 1 else 0

theorem encode_one (p : Prop) : encode p = 1 ↔ p := by
  classical
  by_cases h : p <;> simp [encode, h]

theorem encode_live (p : Prop) : encode p ≠ 2 := by
  classical
  by_cases h : p <;> simp [encode, h]

def incoming (pos : Nat → V) (link : Nat → Prop) (a : Fin 3) (v : V) : Nat → Prop
  | 0 => True
  | j+1 => link j → (a = 1 ↔ v = pos j)

def edgeOK (pos : Nat → V) (link : Nat → Prop) (x : V → V) : Nat → Prop
  | 0 => True
  | j+1 => link j → (x (pos j) = pos (j+1) ↔ x (pos (j+1)) = pos j)

theorem incoming_iff (pos : Nat → V) (link : Nat → Prop) (x : V → V) (j : Nat) :
    incoming pos link (encode (busy pos link x j)) (x (pos j)) j ↔ edgeOK pos link x j := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [incoming, edgeOK, encode_one, busy]
    constructor
    · intro h hl
      simpa [hl] using h hl
    · intro h hl
      simpa [hl] using h hl

def prefixOK (E : V → V → Prop) (pos : Nat → V) (link : Nat → Prop) (x : V → V)
    (t : Nat) : Prop :=
  ∀ j < t, allowed E (pos j) (x (pos j)) ∧ edgeOK pos link x j

theorem prefix_succ (E : V → V → Prop) (pos : Nat → V) (link : Nat → Prop)
    (x : V → V) (t : Nat) :
    prefixOK E pos link x (t+1) ↔
    prefixOK E pos link x t ∧ allowed E (pos t) (x (pos t)) ∧ edgeOK pos link x t := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h t (by omega)⟩
  · rintro ⟨h, hv⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h j hj
    · exact hv

noncomputable def readerStep (E : V → V → Prop) (pos : Nat → V) (link : Nat → Prop)
    (j : Nat) (a : Fin 3) (v : V) : Fin 3 := by
  classical
  exact if a ≠ 2 ∧ allowed E (pos j) v ∧ incoming pos link a v j then
    encode (link j ∧ v = pos (j+1)) else 2

theorem run_eq (E : V → V → Prop) (pos : Nat → V) (link : Nat → Prop)
    (x : V → V) (t : Nat) :
    run 0 (readerStep E pos link) pos x t =
    (by classical exact if prefixOK E pos link x t then encode (busy pos link x t) else 2) := by
  classical
  induction t with
  | zero => simp [run, prefixOK, busy, encode]
  | succ t ih =>
    rw [run, ih]
    by_cases h : prefixOK E pos link x t
    · simp only [h, ite_true]
      simp only [readerStep, true_and, incoming_iff, prefix_succ, h]
      by_cases hv : allowed E (pos t) (x (pos t)) ∧ edgeOK pos link x t
      · rw [if_pos (And.intro (encode_live (busy pos link x t)) hv), if_pos hv]
        rfl
      · have off : ¬ (encode (busy pos link x t) ≠ 2 ∧
            allowed E (pos t) (x (pos t)) ∧ edgeOK pos link x t) := fun h' => hv h'.2
        rw [if_neg off, if_neg hv]
    · simp [h, prefix_succ, readerStep]

theorem exact_reader (E : V → V → Prop) (pos : Nat → V) (link : Nat → Prop) (len : Nat)
    (visits : ∀ v, ∃ j < len, pos j = v)
    (edges : ∀ u v, E u v → ∃ j, j+1 < len ∧ link j ∧
      ((pos j = u ∧ pos (j+1) = v) ∨ (pos j = v ∧ pos (j+1) = u))) :
    ∃ (init : Fin 3) (stepAt : Nat → Fin 3 → V → Fin 3) (accept : Fin 3 → Prop),
      ∀ x : V → V, target E x ↔ accept ((List.range len).foldl
        (fun a j => stepAt j a (x (pos j))) init) := by
  classical
  refine ⟨0, readerStep E pos link, (· ≠ 2), ?_⟩
  intro x
  rw [← run_fold, run_eq]
  change target E x ↔ (if prefixOK E pos link x len then encode (busy pos link x len) else 2) ≠ 2
  have alive : ((if prefixOK E pos link x len then encode (busy pos link x len) else 2) ≠ 2) ↔
      prefixOK E pos link x len := by
    by_cases h : prefixOK E pos link x len <;> simp [h, encode_live]
  rw [alive]
  constructor
  · intro h j hj
    refine ⟨(h _).2, ?_⟩
    cases j with
    | zero => trivial
    | succ j =>
      intro _
      constructor <;> intro e
      · simpa only [e] using (h (pos j)).1
      · simpa only [e] using (h (pos (j+1))).1
  · intro h u
    obtain ⟨i, ilt, hi⟩ := visits u
    have hu : x u = u ∨ E u (x u) := by simpa only [hi, allowed] using (h i ilt).1
    refine ⟨?_, hu⟩
    rcases hu with fix | adj
    · rw [fix, fix]
    obtain ⟨j, hj, mark, uv | vu⟩ := edges u (x u) adj
    · have agree := (h _ hj).2 mark
      simpa only [uv.1, uv.2, true_iff] using agree
    · have agree := (h _ hj).2 mark
      simpa only [vu.1, vu.2, iff_true] using agree

end PEqualNP.Outside.L_lib_3079.Scan.TrailReader

namespace PEqualNP.Outside.L_lib_3079.Scan.TrailReader

variable {V : Type*}

theorem pair_index {L : List V} {u v : V} (d : V) (h : [u,v] <:+: L) :
    ∃ j, j+1 < L.length ∧ L.getD j d = u ∧ L.getD (j+1) d = v := by
  obtain ⟨s,t,rfl⟩ := h
  refine ⟨s.length, by simp, ?_, ?_⟩ <;>
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega)] <;>
    simp

theorem visit_count [DecidableEq V] (L : List V) (d v : V) :
    ((Finset.range L.length).filter (fun j => L.getD j d = v)).card = L.count v := by
  have hr : (List.range L.length).toFinset = Finset.range L.length := by ext j; simp
  have hm : (List.range L.length).map (fun j => L.getD j d) = L := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [hj]
  calc
    _ = ((List.range L.length).toFinset.filter (fun j => L.getD j d = v)).card := by rw [hr]
    _ = (List.range L.length).countP (fun j => decide (L.getD j d = v)) :=
      List.Nodup.card_eq_countP (List.nodup_range)
    _ = ((List.range L.length).map (fun j => L.getD j d)).count v := by
      simp only [List.count_eq_countP, List.countP_map]
      congr 1
    _ = L.count v := by rw [hm]

theorem list_reader (E : V → V → Prop) (L : List V) (d : V)
    (visits : ∀ v, v ∈ L)
    (edges : ∀ u v, E u v → [u,v] <:+: L ∨ [v,u] <:+: L) :
    ∃ (init : Fin 3) (stepAt : Nat → Fin 3 → V → Fin 3) (accept : Fin 3 → Prop),
      ∀ x : V → V, target E x ↔ accept ((List.range L.length).foldl
        (fun a j => stepAt j a (x (L.getD j d))) init) := by
  apply exact_reader E (fun j => L.getD j d) (fun _ => True)
  · intro v
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (visits v)
    exact ⟨i, hi, (List.getD_eq_getElem L d hi).trans e⟩
  · intro u v huv
    rcases edges u v huv with h | h
    · obtain ⟨i, hi, a, b⟩ := pair_index d h
      exact ⟨i, hi, trivial, Or.inl ⟨a,b⟩⟩
    · obtain ⟨i, hi, a, b⟩ := pair_index d h
      exact ⟨i, hi, trivial, Or.inr ⟨a,b⟩⟩

end PEqualNP.Outside.L_lib_3079.Scan.TrailReader

namespace PEqualNP.Outside.L_lib_3079.Scan

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

def reads (len : Nat) (pos : Nat → V) (D : (V→V) → Prop) :=
  ∃ (init : Fin 3) (step : Nat → Fin 3 → V → Fin 3) (accept : Fin 3 → Prop),
    ∀ x : V→V, D x ↔ accept ((List.range len).foldl (fun a j => step j a (x (pos j))) init)

def works (F : (V→V)→Prop) (E : V→V→Prop) (exactly : Bool) (len : Nat) (pos : Nat→V) : Prop :=
  if exactly then reads len pos (target E)
  else ∃ D, reads len pos D ∧ ∀ x, (target E x → D x) ∧ (D x → ¬F x)

def visits (len : Nat) (pos : Nat→V) (v : V) := ((Finset.range len).filter (fun j => pos j=v)).card

def usable (F : (V→V)→Prop) (E : V→V→Prop) (U : Finset V) (exactly : Bool) : Prop :=
  ∃ len pos, (∀ v∈U, visits len pos v ≤ 1) ∧ works F E exactly len pos

theorem target_onto {E : V→V→Prop} {x : V→V} (h : target E x) : Function.Surjective x :=
  fun v => ⟨x v,(h v).1⟩

theorem works_sound {F : (V→V)→Prop} (geom : ∀ x, F x ↔ ¬ Function.Surjective x)
    {E : V→V→Prop} {exactly : Bool} {len : Nat} {pos : Nat→V}
    (h : works F E exactly len pos) :
    ∃ init step accept, soundReader E len pos init step accept := by
  classical
  cases exactly with
  | false =>
    obtain ⟨D,⟨s,tr,out,readsD⟩,sound⟩ := h
    refine ⟨s,tr,out,?_,?_⟩
    · intro x hx
      rw [run_fold]; exact (readsD x).mp ((sound x).1 hx)
    · intro x hx
      rw [run_fold] at hx
      exact Classical.byContradiction (fun bad => (sound x).2 ((readsD x).mpr hx) ((geom x).mpr bad))
  | true =>
    obtain ⟨s,tr,out,cert⟩ := h
    refine ⟨s,tr,out,?_,?_⟩
    · intro x hx; rw [run_fold]; exact (cert x).mp hx
    · intro x hx; rw [run_fold] at hx; exact target_onto ((cert x).mpr hx)

theorem works_of_reads {F : (V→V)→Prop} (geom : ∀ x,F x ↔ ¬ Function.Surjective x)
    {E : V→V→Prop} {len : Nat} {pos : Nat→V} (h : reads len pos (target E)) (exactly : Bool) :
    works F E exactly len pos := by
  cases exactly with
  | true => exact h
  | false =>
    exact ⟨target E,h,fun x => ⟨id,fun h f => (geom x).mp f (target_onto h)⟩⟩

theorem model (F : (V→V)→Prop) (geom : ∀ x,F x ↔ ¬ Function.Surjective x)
    (E : V→V→Prop) [DecidableRel E] (irr : ∀ i,¬E i i) (sym : ∀ i j,E i j ↔ E j i)
    (U : Finset V) (d : V) (exactly : Bool) :
    let deg := fun v => (Finset.univ.filter (E v)).card
    let forest := ∀ W : Finset V, W ⊆ U → W.Nonempty → ∃ v∈W,(W.filter (E v)).card ≤ 1
    (usable F E U exactly → forest ∧ ∀ v∈U, deg v ≤ 5 ∧ (U.filter (E v)).card ≤ 2) ∧
    ((∀ v∈U, deg v ≤ 2 ∨ 6 ≤ deg v) →
      (usable F E U exactly ↔ forest ∧ ∀ v∈U, deg v≤2)) ∧
    (forest → (∀ v∈U, deg v≤2) → ∃ len pos, (∀ v∈U, visits len pos v=1) ∧
      (∀ v, visits len pos v≤deg v/2+1) ∧ works F E exactly len pos) := by
  dsimp only
  have low (use : usable F E U exactly) :
      (∀ W : Finset V, W ⊆ U → W.Nonempty → ∃ v∈W,(W.filter (E v)).card ≤ 1) ∧
      ∀ v∈U, (Finset.univ.filter (E v)).card ≤ 5 ∧ (U.filter (E v)).card ≤ 2 := by
    obtain ⟨len,pos,one,hw⟩ := use
    obtain ⟨s,tr,out,ok⟩ := works_sound geom hw
    exact lower_graph ok sym irr U one
  have high (forest : ∀ W : Finset V, W ⊆ U → W.Nonempty → ∃ v∈W,(W.filter (E v)).card ≤ 1)
      (degrees : ∀ v∈U, (Finset.univ.filter (E v)).card ≤ 2) :
      ∃ len pos, (∀ v∈U, visits len pos v=1) ∧
        (∀ v, visits len pos v≤(Finset.univ.filter (E v)).card/2+1) ∧ works F E exactly len pos := by
    obtain ⟨L,all,one,bound,ed⟩ := Trails.graph_of_relation E irr sym U forest degrees
    refine ⟨L.length,(fun j => L.getD j d),?_,?_,?_⟩
    · intro v hv; rw [visits,TrailReader.visit_count]; exact one v hv
    · intro v; rw [visits,TrailReader.visit_count]; exact bound v
    · exact works_of_reads geom (TrailReader.list_reader E L d all ed) exactly
  refine ⟨low,?_,high⟩
  intro gap
  constructor
  · intro h
    obtain ⟨acy,deg⟩ := low h
    refine ⟨acy,fun v hv => ?_⟩
    rcases gap v hv with small | big
    · exact small
    · have := (deg v hv).1; omega
  · rintro ⟨acy,small⟩
    obtain ⟨len,pos,one,_,ok⟩ := high acy small
    exact ⟨len,pos,fun v hv => (one v hv).le,ok⟩

end PEqualNP.Outside.L_lib_3079.Scan

set_option maxHeartbeats 1600000 in
theorem PEqualNP.Outside.L_lib_3079 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
    ∀ B : Finset V,
      let outsideB := (Finset.univ : Finset V) \ B
      let acyclic := ∀ W : Finset V, W ⊆ outsideB → W.Nonempty →
        ∃ v ∈ W, (W.filter (E v)).card ≤ 1
      let usable := fun (exact : Bool) =>
        ∃ (len : Nat) (pos : Nat → V), (∀ v ∈ outsideB, visits len pos v ≤ 1) ∧
          works exact 3 len pos
      ∀ exact : Bool,
        (usable exact → acyclic ∧ ∀ v ∈ outsideB, degree v ≤ 5 ∧
          (outsideB.filter (E v)).card ≤ 2) ∧
        ((∀ v ∈ outsideB, degree v ≤ 2 ∨ 6 ≤ degree v) →
          (usable exact ↔ acyclic ∧ ∀ v ∈ outsideB, degree v ≤ 2)) ∧
        (acyclic → (∀ v ∈ outsideB, degree v ≤ 2) →
          ∃ (len : Nat) (pos : Nat → V), (∀ v ∈ outsideB, visits len pos v = 1) ∧
            (∀ v : V, visits len pos v ≤ degree v / 2 + 1) ∧ works exact 3 len pos)) := by
  classical
  dsimp only
  intro k E irr sym B exactly
  let : Fact (1 < 2*(k+1)) := ⟨by omega⟩
  have h := PEqualNP.Outside.L_lib_3079.Scan.model
    (PEqualNP.Outside.L_lib_3079.geomF k) (PEqualNP.Outside.L_lib_3079.geomF_iff k) E irr sym
    (Finset.univ \ B) (0 : Fin (2*(k+1))) exactly

  dsimp only [PEqualNP.Outside.L_lib_3079.Scan.usable, PEqualNP.Outside.L_lib_3079.Scan.visits,
    PEqualNP.Outside.L_lib_3079.Scan.works, PEqualNP.Outside.L_lib_3079.Scan.reads,
    PEqualNP.Outside.L_lib_3079.Scan.target, PEqualNP.Outside.L_lib_3079.geomF,
    PEqualNP.Outside.L_lib_3079.actualFits] at h
  convert! h using 1 <;> congr!
