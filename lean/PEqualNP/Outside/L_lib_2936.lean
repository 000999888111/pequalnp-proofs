import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2936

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

end PEqualNP.Outside.L_lib_2936

namespace PEqualNP.Outside.L_lib_2936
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


end PEqualNP.Outside.L_lib_2936

namespace PEqualNP.Outside.L_lib_2936

open Finset

def runR {p q : ℕ} (len : ℕ) (pos : ℕ → Fin p) (start : Fin q)
    (stepAt : ℕ → Fin q → Fin p → Fin q) (x : Fin p → Fin p) : Fin q :=
  (List.range len).foldl (fun state j => stepAt j state (x (pos j))) start

theorem runR_zero {p q : ℕ} (pos : ℕ → Fin p) (start : Fin q)
    (stepAt : ℕ → Fin q → Fin p → Fin q) (x : Fin p → Fin p) :
    runR 0 pos start stepAt x = start := rfl

theorem runR_succ {p q : ℕ} (i : ℕ) (pos : ℕ → Fin p) (start : Fin q)
    (stepAt : ℕ → Fin q → Fin p → Fin q) (x : Fin p → Fin p) :
    runR (i+1) pos start stepAt x = stepAt i (runR i pos start stepAt x) (x (pos i)) := by
  unfold runR
  rw [List.range_succ, List.foldl_append]
  rfl

theorem splice {p q : ℕ} (len : ℕ) (pos : ℕ → Fin p) (start : Fin q)
    (stepAt : ℕ → Fin q → Fin p → Fin q) (S : Finset (Fin p)) (x x' : Fin p → Fin p)
    (hc : ∀ j, j + 1 < len → ¬ (pos j ∈ S ↔ pos (j+1) ∈ S) →
      runR (j+1) pos start stepAt x = runR (j+1) pos start stepAt x') :
    runR len pos start stepAt (fun u => if u ∈ S then x u else x' u) = runR len pos start stepAt x ∨
    runR len pos start stepAt (fun u => if u ∈ S then x u else x' u) = runR len pos start stepAt x' := by
  set y : Fin p → Fin p := fun u => if u ∈ S then x u else x' u with hy
  have inv : ∀ i ≤ len,
      ((i = 0 ∨ pos (i-1) ∈ S) → runR i pos start stepAt y = runR i pos start stepAt x) ∧
      ((i = 0 ∨ pos (i-1) ∉ S) → runR i pos start stepAt y = runR i pos start stepAt x') := by
    intro i
    induction i with
    | zero => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have e1 : i + 1 - 1 = i := by omega
      rw [e1]
      by_cases hs : pos i ∈ S
      · have hyv : y (pos i) = x (pos i) := by simp [hy, hs]
        have prev : runR i pos start stepAt y = runR i pos start stepAt x := by
          rcases Nat.eq_zero_or_pos i with h0 | h0
          · exact ih.1 (Or.inl h0)
          · by_cases hs' : pos (i-1) ∈ S
            · exact ih.1 (Or.inr hs')
            · have cr := hc (i-1) (by omega) (by
                rw [show i - 1 + 1 = i by omega]; tauto)
              rw [show i - 1 + 1 = i by omega] at cr
              rw [ih.2 (Or.inr hs'), cr]
        refine ⟨fun _ => ?_, fun h => ?_⟩
        · rw [runR_succ, runR_succ, hyv, prev]
        · rcases h with h | h
          · omega
          · exact absurd hs h
      · have hyv : y (pos i) = x' (pos i) := by simp [hy, hs]
        have prev : runR i pos start stepAt y = runR i pos start stepAt x' := by
          rcases Nat.eq_zero_or_pos i with h0 | h0
          · exact ih.2 (Or.inl h0)
          · by_cases hs' : pos (i-1) ∈ S
            · have cr := hc (i-1) (by omega) (by
                rw [show i - 1 + 1 = i by omega]; tauto)
              rw [show i - 1 + 1 = i by omega] at cr
              rw [ih.1 (Or.inr hs'), cr]
            · exact ih.2 (Or.inr hs')
        refine ⟨fun h => ?_, fun _ => ?_⟩
        · rcases h with h | h
          · omega
          · exact absurd h hs
        · rw [runR_succ, runR_succ, hyv, prev]
  rcases Nat.eq_zero_or_pos len with h0 | h0
  · exact Or.inl ((inv len le_rfl).1 (Or.inl h0))
  · by_cases hs : pos (len-1) ∈ S
    · exact Or.inl ((inv len le_rfl).1 (Or.inr hs))
    · exact Or.inr ((inv len le_rfl).2 (Or.inr hs))

theorem perm_with {p : ℕ} (S A : Finset (Fin p)) (hc : A.card = S.card) :
    ∃ x : Fin p → Fin p, Function.Surjective x ∧ ∀ u, (x u ∈ A ↔ u ∈ S) := by
  classical
  have hcard : Fintype.card {u // u ∈ S} = Fintype.card {u // u ∈ A} := by
    simp [hc]
  let e : {u // u ∈ S} ≃ {u // u ∈ A} := Fintype.equivOfCardEq hcard
  refine ⟨Equiv.extendSubtype e, (Equiv.extendSubtype e).surjective, fun u => ?_⟩
  by_cases hu : u ∈ S
  · exact ⟨fun _ => hu, fun _ => Equiv.extendSubtype_mem e u hu⟩
  · exact ⟨fun h => absurd h (Equiv.extendSubtype_not_mem e u hu), fun h => absurd h hu⟩

theorem cut_bound {p q : ℕ} (len : ℕ) (pos : ℕ → Fin p) (start : Fin q)
    (stepAt : ℕ → Fin q → Fin p → Fin q) (accept : Fin q → Prop)
    (hdec : ∀ x : Fin p → Fin p, ¬ Function.Surjective x ↔ accept (runR len pos start stepAt x))
    (S : Finset (Fin p)) (C : Finset ℕ)
    (hC : ∀ j, j ∈ C ↔ j < len - 1 ∧ ¬ (pos j ∈ S ↔ pos (j+1) ∈ S)) :
    Nat.choose p S.card ≤ q ^ C.card := by
  classical
  have hx : ∀ A : Finset (Fin p), ∃ x : Fin p → Fin p,
      A.card = S.card → Function.Surjective x ∧ ∀ u, (x u ∈ A ↔ u ∈ S) := by
    intro A
    by_cases h : A.card = S.card
    · obtain ⟨x, h1, h2⟩ := perm_with S A h
      exact ⟨x, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨id, fun h' => absurd h' h⟩
  choose X hX using hx
  let T := (Finset.univ : Finset (Fin p)).powersetCard S.card
  let Φ : Finset (Fin p) → ({j // j ∈ C} → Fin q) := fun A j => runR (j.1+1) pos start stepAt (X A)
  have hT : T.card = Nat.choose p S.card := by
    simp [T, Finset.card_powersetCard]
  rw [← hT]
  have inj : Set.InjOn Φ T := by
    intro A hA A' hA' heq
    have hA : A.card = S.card := (Finset.mem_powersetCard.mp hA).2
    have hA' : A'.card = S.card := (Finset.mem_powersetCard.mp hA').2
    by_contra hne
    obtain ⟨s1, s2⟩ := hX A hA
    obtain ⟨t1, t2⟩ := hX A' hA'
    have hc : ∀ j, j + 1 < len → ¬ (pos j ∈ S ↔ pos (j+1) ∈ S) →
        runR (j+1) pos start stepAt (X A) = runR (j+1) pos start stepAt (X A') := by
      intro j hj hcr
      have hjC : j ∈ C := (hC j).2 ⟨by omega, hcr⟩
      exact congrFun heq ⟨j, hjC⟩
    have sp := splice len pos start stepAt S (X A) (X A') hc
    obtain ⟨v, hv1, hv2⟩ : ∃ v, v ∈ A' ∧ v ∉ A := by
      by_contra hno
      push_neg at hno
      exact hne (Finset.eq_of_subset_of_card_le (fun v hv => hno v hv) (by omega)).symm
    have nsur : ¬ Function.Surjective (fun u => if u ∈ S then X A u else X A' u) := by
      intro hs
      obtain ⟨u, hu⟩ := hs v
      by_cases huS : u ∈ S
      · simp only [huS, if_true] at hu
        exact hv2 (hu ▸ (s2 u).2 huS)
      · simp only [huS, if_false] at hu
        exact huS ((t2 u).1 (hu ▸ hv1))
    have acc := (hdec _).1 nsur
    rcases sp with e | e
    · rw [e] at acc
      exact ((hdec _).2 acc) s1
    · rw [e] at acc
      exact ((hdec _).2 acc) t1
  have := Finset.card_le_card_of_injOn Φ (t := (Finset.univ : Finset ({j // j ∈ C} → Fin q)))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) inj
  simpa [Finset.card_univ, Fintype.card_fun] using this

end PEqualNP.Outside.L_lib_2936

namespace PEqualNP.Outside.L_lib_2936

open Finset

theorem jump_count (p u v : ℕ) (hu : u < p) (hv : v < p) :
    ((Finset.range p).filter (fun a => ¬ (u < a ↔ v < a))).card ≤ Nat.dist u v := by
  have sub : (Finset.range p).filter (fun a => ¬ (u < a ↔ v < a)) ⊆ Finset.Ioc (min u v) (max u v) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_Ioc]
    rcases Classical.em (u < a) with h1 | h1 <;> rcases Classical.em (v < a) with h2 | h2
    · exact absurd ⟨fun _ => h2, fun _ => h1⟩ ha.2
    · omega
    · omega
    · exact absurd ⟨fun h => absurd h h1, fun h => absurd h h2⟩ ha.2
  have := Finset.card_le_card sub
  rw [Nat.card_Ioc] at this
  unfold Nat.dist
  omega

theorem prefix_bound {p q : ℕ} (len : ℕ) (pos : ℕ → Fin p) (start : Fin q)
    (stepAt : ℕ → Fin q → Fin p → Fin q) (accept : Fin q → Prop)
    (hdec : ∀ x : Fin p → Fin p, ¬ Function.Surjective x ↔ accept (runR len pos start stepAt x)) :
    (∏ a ∈ Finset.range p, Nat.choose p a) ≤
      q ^ (∑ j ∈ Finset.range (len-1), Nat.dist (pos j).val (pos (j+1)).val) := by
  classical
  have hq : 1 ≤ q := Fin.pos start
  let c : ℕ → ℕ := fun a => ((Finset.range (len-1)).filter
    (fun j => ¬ ((pos j).val < a ↔ (pos (j+1)).val < a))).card
  have each : ∀ a ∈ Finset.range p, Nat.choose p a ≤ q ^ c a := by
    intro a ha
    rw [Finset.mem_range] at ha
    have := cut_bound len pos start stepAt accept hdec (Finset.Iio (⟨a, ha⟩ : Fin p))
      ((Finset.range (len-1)).filter
        (fun j => ¬ ((pos j).val < a ↔ (pos (j+1)).val < a))) (by
          intro j
          rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Iio, Finset.mem_Iio,
            Fin.lt_def, Fin.lt_def])
    rwa [Fin.card_Iio] at this
  calc (∏ a ∈ Finset.range p, Nat.choose p a) ≤ ∏ a ∈ Finset.range p, q ^ c a :=
        Finset.prod_le_prod each
    _ = q ^ (∑ a ∈ Finset.range p, c a) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ q ^ (∑ j ∈ Finset.range (len-1), Nat.dist (pos j).val (pos (j+1)).val) := by
        apply Nat.pow_le_pow_right hq
        have e : ∀ a, c a = ∑ j ∈ Finset.range (len-1),
            (if ¬ ((pos j).val < a ↔ (pos (j+1)).val < a) then 1 else 0) := by
          intro a
          simp only [c, Finset.card_filter]
        simp only [e]
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro j _
        have := jump_count p (pos j).val (pos (j+1)).val (pos j).isLt (pos (j+1)).isLt
        rw [Finset.card_filter] at this
        exact this

theorem divmod_eq (p k i : ℕ) (hi : i < p) : (p*k+i)/p = k ∧ (p*k+i) % p = i := by
  have hp : 0 < p := by omega
  constructor
  · rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hi]; rfl
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem sweep_crosses (p n r : ℕ) (hp : p = 2*n) (hn : 0 < n) (pos : ℕ → Fin p)
    (hsw0 : ∀ k i, i < p → k % 2 = 0 → (pos (p*k+i)).val = i)
    (hsw1 : ∀ k i, i < p → k % 2 = 1 → (pos (p*k+i)).val = p-1-i)
    (C : Finset ℕ) (hC : ∀ j, j ∈ C ↔ j < r*p - 1 ∧ ¬ ((pos j).val < n ↔ (pos (j+1)).val < n)) :
    C.card ≤ r := by
  have hp0 : 0 < p := by omega
  have key : ∀ j ∈ C, j % p = n - 1 ∧ j / p < r := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := (hC j).1 hj
    have hdm := Nat.div_add_mod j p
    have hmod := Nat.mod_lt j hp0
    refine ⟨?_, (Nat.div_lt_iff_lt_mul hp0).2 (by omega)⟩
    generalize j / p = k at hdm
    generalize j % p = i at hdm hmod ⊢
    subst hdm
    rcases Nat.lt_or_ge (i+1) p with hi | hi
    · rw [show p*k+i+1 = p*k+(i+1) by ring] at hj2
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · rw [hsw0 k i (by omega) hk, hsw0 k (i+1) hi hk] at hj2
        by_contra hne
        exact hj2 ⟨fun _ => by omega, fun _ => by omega⟩
      · rw [hsw1 k i (by omega) hk, hsw1 k (i+1) hi hk] at hj2
        by_contra hne
        exact hj2 ⟨fun _ => by omega, fun _ => by omega⟩
    · have hi' : i = p - 1 := by omega
      subst hi'
      rw [show p*k+(p-1)+1 = p*(k+1)+0 by
        rw [Nat.mul_succ]; omega] at hj2
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · rw [hsw0 k (p-1) (by omega) hk, hsw1 (k+1) 0 (by omega) (by omega)] at hj2
        exact absurd ⟨fun h => by omega, fun h => by omega⟩ hj2
      · rw [hsw1 k (p-1) (by omega) hk, hsw0 (k+1) 0 (by omega) (by omega)] at hj2
        exact absurd ⟨fun h => by omega, fun h => by omega⟩ hj2
  have := Finset.card_le_card_of_injOn (fun j => j / p) (t := Finset.range r)
    (fun j hj => Finset.mem_coe.2 (Finset.mem_range.2 (key j hj).2)) (by
      intro j hj j' hj' he
      have a := key j hj
      have b := key j' hj'
      have h1 := Nat.div_add_mod j p
      have h2 := Nat.div_add_mod j' p
      simp only at he
      rw [← h1, ← h2, he, a.1, b.1])
  simpa using this

theorem sweep_bound {p q : ℕ} (n r : ℕ) (hp : p = 2*n) (hn : 0 < n) (pos : ℕ → Fin p)
    (hsw0 : ∀ k i, i < p → k % 2 = 0 → (pos (p*k+i)).val = i)
    (hsw1 : ∀ k i, i < p → k % 2 = 1 → (pos (p*k+i)).val = p-1-i)
    (start : Fin q) (stepAt : ℕ → Fin q → Fin p → Fin q) (accept : Fin q → Prop)
    (hdec : ∀ x : Fin p → Fin p, ¬ Function.Surjective x ↔ accept (runR (r*p) pos start stepAt x)) :
    Nat.choose p n ≤ q ^ r := by
  classical
  have hq : 1 ≤ q := Fin.pos start
  have hnp : n < p := by omega
  let C := (Finset.range (r*p-1)).filter (fun j => ¬ ((pos j).val < n ↔ (pos (j+1)).val < n))
  have hC : ∀ j, j ∈ C ↔ j < r*p - 1 ∧ ¬ ((pos j).val < n ↔ (pos (j+1)).val < n) := by
    intro j; simp only [C, Finset.mem_filter, Finset.mem_range]
  have h1 := cut_bound (r*p) pos start stepAt accept hdec (Finset.Iio (⟨n, hnp⟩ : Fin p)) C (by
    intro j
    rw [hC, Finset.mem_Iio, Finset.mem_Iio, Fin.lt_def, Fin.lt_def])
  rw [Fin.card_Iio] at h1
  exact h1.trans (Nat.pow_le_pow_right hq (sweep_crosses p n r hp hn pos hsw0 hsw1 C hC))

end PEqualNP.Outside.L_lib_2936

namespace PEqualNP.Outside.L_lib_2936

open Finset

def cntN {p : ℕ} (x : Fin p → Fin p) (v : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin p => (x u).val = v)).card

theorem surj_iff_odd (p : ℕ) (hp : p % 2 = 0) (hp1 : 1 ≤ p) (x : Fin p → Fin p) :
    Function.Surjective x ↔ ∀ v < p - 1, cntN x v % 2 = 1 := by
  constructor
  · intro hs v hv
    have bij : Function.Bijective x := ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    let e := Equiv.ofBijective x bij
    have : cntN x v = 1 := by
      unfold cntN
      rw [Finset.card_eq_one]
      refine ⟨e.symm ⟨v, by omega⟩, ?_⟩
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        apply e.injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext h
      · intro h
        rw [h]
        show (e (e.symm ⟨v, _⟩)).val = v
        rw [Equiv.apply_symm_apply]
    rw [this]
  · intro hodd w
    have hsum : ∑ v ∈ Finset.range p, cntN x v = p := by
      have := Finset.card_eq_sum_card_fiberwise (f := fun u : Fin p => (x u).val)
        (s := Finset.univ) (t := Finset.range p)
        (fun u _ => Finset.mem_coe.2 (Finset.mem_range.2 (x u).isLt))
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    have nz : cntN x w.val ≠ 0 := by
      rcases Nat.lt_or_ge w.val (p-1) with hw | hw
      · have := hodd w.val hw
        omega
      · have hw' : w.val = p - 1 := by have := w.isLt; omega
        rw [hw']
        intro h0
        obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p-1, by omega⟩
        have hsum' : ∑ v ∈ Finset.range (m+1), cntN x v = p := by rw [← hm]; exact hsum
        rw [Finset.sum_range_succ, show m = p - 1 by omega, h0, add_zero] at hsum'
        have hm := Finset.sum_nat_mod (Finset.range (p-1)) 2 (cntN x)
        rw [hsum', Finset.sum_congr rfl (fun v hv => hodd v (Finset.mem_range.1 hv)),
          Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hm
        omega
    obtain ⟨u, hu⟩ := Finset.card_ne_zero.1 nz
    rw [Finset.mem_filter] at hu
    exact ⟨u, Fin.ext hu.2⟩

def tog {p : ℕ} (b k : ℕ) (g : Fin b → Bool) (a : Fin p) : Fin b → Bool :=
  fun c => xor (g c) (decide (a.val = k*b + c.val))

def goodB (p b k : ℕ) (g : Fin b → Bool) : Bool :=
  decide (∀ c : Fin b, k*b + c.val < p-1 → g c = true)

def st (p b : ℕ) (j : ℕ) (s : Option (Fin b → Bool)) (a : Fin p) : Option (Fin b → Bool) :=
  match s with
  | none => none
  | some g => if j % p = p - 1 then
      (if goodB p b (j/p) (tog b (j/p) g a) = true then some (fun _ => false) else none)
      else some (tog b (j/p) g a)

theorem none_stays (p b : ℕ) (f : ℕ → Fin p) (L : List ℕ) :
    L.foldl (fun s j => st p b j s (f j)) none = none := by
  induction L with
  | nil => rfl
  | cons j L ih => exact ih

theorem in_pass (p b k : ℕ) (hp : 1 ≤ p) (f : ℕ → Fin p) (t : ℕ) (ht : t ≤ p - 1) :
    (List.range t).foldl (fun s i => st p b (p*k+i) s (f (p*k+i))) (some (fun _ => false)) =
      some (fun c => decide (((Finset.range t).filter
        (fun i => (f (p*k+i)).val = k*b + c.val)).card % 2 = 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    have hdm := divmod_eq p k t (by omega)
    simp only [List.foldl_cons, List.foldl_nil, st, hdm.1, hdm.2]
    rw [if_neg (by omega)]
    congr 1
    funext c
    unfold tog
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hm : (f (p*k+t)).val = k*b + c.val
    · rw [if_pos hm, Finset.card_insert_of_notMem (by simp)]
      simp only [hm, decide_true, Bool.xor_true]
      rcases Nat.mod_two_eq_zero_or_one ((Finset.range t).filter
        (fun i => (f (p*k+i)).val = k*b + c.val)).card with h | h
      · rw [h, Nat.succ_mod_two_eq_one_iff.2 h]; simp
      · rw [h, Nat.succ_mod_two_eq_zero_iff.2 h]; simp
    · rw [if_neg hm]
      simp [hm]

theorem whole_pass (p b k : ℕ) (hp : 1 ≤ p) (f : ℕ → Fin p) :
    (List.range p).foldl (fun s i => st p b (p*k+i) s (f (p*k+i))) (some (fun _ => false)) =
      if goodB p b k (fun c => decide (((Finset.range p).filter
        (fun i => (f (p*k+i)).val = k*b + c.val)).card % 2 = 1)) = true
      then some (fun _ => false) else none := by
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p-1, by omega⟩
  have e : List.range p = List.range (p-1) ++ [p-1] := by
    rw [hm, List.range_succ]; simp
  rw [e, List.foldl_append, in_pass p b k hp f (p-1) le_rfl]
  have hdm := divmod_eq p k (p-1) (by omega)
  simp only [List.foldl_cons, List.foldl_nil, st, hdm.1, hdm.2]
  rw [if_pos trivial]
  have eg : tog b k (fun c => decide (((Finset.range (p-1)).filter
        (fun i => (f (p*k+i)).val = k*b + c.val)).card % 2 = 1)) (f (p*k+(p-1))) =
      (fun c => decide (((Finset.range p).filter
        (fun i => (f (p*k+i)).val = k*b + c.val)).card % 2 = 1)) := by
    funext c
    unfold tog
    have e2 : Finset.range p = insert (p-1) (Finset.range (p-1)) := by
      rw [hm, Finset.range_add_one]; simp
    rw [e2, Finset.filter_insert]
    by_cases hm : (f (p*k+(p-1))).val = k*b + c.val
    · rw [if_pos hm, Finset.card_insert_of_notMem (by simp)]
      simp only [hm, decide_true, Bool.xor_true]
      rcases Nat.mod_two_eq_zero_or_one ((Finset.range (p-1)).filter
        (fun i => (f (p*k+i)).val = k*b + c.val)).card with h | h
      · rw [h, Nat.succ_mod_two_eq_one_iff.2 h]; simp
      · rw [h, Nat.succ_mod_two_eq_zero_iff.2 h]; simp
    · rw [if_neg hm]
      simp [hm]
  rw [eg]

end PEqualNP.Outside.L_lib_2936

namespace PEqualNP.Outside.L_lib_2936

open Finset

theorem pass_count (p k : ℕ) (pos : ℕ → Fin p)
    (hsw0 : ∀ k i, i < p → k % 2 = 0 → (pos (p*k+i)).val = i)
    (hsw1 : ∀ k i, i < p → k % 2 = 1 → (pos (p*k+i)).val = p-1-i)
    (φ : Fin p → Prop) [DecidablePred φ] :
    ((Finset.range p).filter (fun i => φ (pos (p*k+i)))).card = (Finset.univ.filter φ).card := by
  apply Finset.card_nbij' (fun i => pos (p*k+i)) (fun u => if k % 2 = 0 then u.val else p-1-u.val)
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact hi.2
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    have hu' := u.isLt
    have eq : pos (p*k + (if k % 2 = 0 then u.val else p-1-u.val)) = u := by
      apply Fin.ext
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · rw [if_pos hk, hsw0 k _ hu' hk]
      · rw [if_neg (by omega), hsw1 k _ (by omega) hk]; omega
    refine ⟨?_, by rw [eq]; exact hu⟩
    split_ifs <;> omega
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · simp only [if_pos hk, hsw0 k i hi.1 hk]
    · simp only [if_neg (show ¬ k % 2 = 0 by omega), hsw1 k i hi.1 hk]; omega
  · intro u hu
    have hu' := u.isLt
    apply Fin.ext
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · simp only [if_pos hk, hsw0 k _ hu' hk]
    · beta_reduce
      rw [if_neg (show ¬ k % 2 = 0 by omega), hsw1 k (p-1-u.val) (by omega) hk]; omega

def runS (p b len : ℕ) (pos : ℕ → Fin p) (x : Fin p → Fin p) : Option (Fin b → Bool) :=
  (List.range len).foldl (fun s j => st p b j s (x (pos j))) (some (fun _ => false))

def condR (p b r : ℕ) (x : Fin p → Fin p) : Prop :=
  ∀ k < r, goodB p b k (fun c => decide (cntN x (k*b+c.val) % 2 = 1)) = true

theorem full_run (p b : ℕ) (hp : 1 ≤ p) (pos : ℕ → Fin p)
    (hsw0 : ∀ k i, i < p → k % 2 = 0 → (pos (p*k+i)).val = i)
    (hsw1 : ∀ k i, i < p → k % 2 = 1 → (pos (p*k+i)).val = p-1-i)
    (x : Fin p → Fin p) (r : ℕ) :
    (condR p b r x → runS p b (p*r) pos x = some (fun _ => false)) ∧
    (¬ condR p b r x → runS p b (p*r) pos x = none) := by
  induction r with
  | zero =>
    refine ⟨fun _ => rfl, fun h => absurd (fun k hk => absurd hk (Nat.not_lt_zero k)) h⟩
  | succ r ih =>
    have split : runS p b (p*(r+1)) pos x =
        ((List.range p).map (p*r + ·)).foldl (fun s j => st p b j s (x (pos j)))
          (runS p b (p*r) pos x) := by
      unfold runS
      rw [show p*(r+1) = p*r + p by ring, List.range_add, List.foldl_append]
    have hcnt : ∀ c : Fin b, ((Finset.range p).filter
        (fun i => (x (pos (p*r+i))).val = r*b + c.val)).card = cntN x (r*b+c.val) := by
      intro c
      exact pass_count p r pos hsw0 hsw1 (fun u => (x u).val = r*b + c.val)
    have iff : condR p b (r+1) x ↔ condR p b r x ∧
        goodB p b r (fun c => decide (cntN x (r*b+c.val) % 2 = 1)) = true := by
      constructor
      · intro h
        exact ⟨fun k hk => h k (by omega), h r (by omega)⟩
      · rintro ⟨h1, h2⟩ k hk
        rcases Nat.lt_or_ge k r with h | h
        · exact h1 k h
        · have : k = r := by omega
          subst this
          exact h2
    by_cases hc : condR p b r x
    · rw [split, ih.1 hc, List.foldl_map, whole_pass p b r hp (fun j => x (pos j))]
      simp only [hcnt]
      constructor
      · intro h
        rw [if_pos ((iff.1 h).2)]
      · intro h
        rw [if_neg (fun h2 => h (iff.2 ⟨hc, h2⟩))]
    · rw [split, ih.2 hc, none_stays]
      exact ⟨fun h => absurd (iff.1 h).1 hc, fun _ => rfl⟩

theorem cover (p b r : ℕ) (hb : 0 < b) (hr : p - 1 ≤ r*b) (x : Fin p → Fin p) :
    condR p b r x ↔ ∀ v < p - 1, cntN x v % 2 = 1 := by
  unfold condR goodB
  simp only [decide_eq_true_eq]
  constructor
  · intro h v hv
    have hk : v / b < r := (Nat.div_lt_iff_lt_mul hb).2 (by omega)
    have hdm := Nat.div_add_mod' v b
    have hc : v % b < b := Nat.mod_lt v hb
    have := h (v/b) hk ⟨v % b, hc⟩ (by simp only []; omega)
    simp only [hdm] at this
    exact this
  · intro h k _ c hc
    exact h _ hc

theorem transport {σ : Type} [Fintype σ] {p q : ℕ} (hq : Fintype.card σ = q) (len : ℕ)
    (pos : ℕ → Fin p) (s0 : σ) (stS : ℕ → σ → Fin p → σ) :
    ∃ (start : Fin q) (stepAt : ℕ → Fin q → Fin p → Fin q) (e : σ ≃ Fin q),
      ∀ x, runR len pos start stepAt x =
        e ((List.range len).foldl (fun s j => stS j s (x (pos j))) s0) := by
  let e : σ ≃ Fin q := Fintype.equivFinOfCardEq hq
  refine ⟨e s0, fun j s a => e (stS j (e.symm s) a), e, fun x => ?_⟩
  unfold runR
  generalize List.range len = L
  induction L generalizing s0 with
  | nil => rfl
  | cons j L ih =>
    simp only [List.foldl_cons, Equiv.symm_apply_apply]
    exact ih _

theorem construct (p n b r : ℕ) (hp : p = 2*n) (hn : 0 < n) (hr : p - 1 ≤ r*b) (pos : ℕ → Fin p)
    (hsw0 : ∀ k i, i < p → k % 2 = 0 → (pos (p*k+i)).val = i)
    (hsw1 : ∀ k i, i < p → k % 2 = 1 → (pos (p*k+i)).val = p-1-i) :
    ∃ (start : Fin (2^b+1)) (stepAt : ℕ → Fin (2^b+1) → Fin p → Fin (2^b+1))
      (accept : Fin (2^b+1) → Prop),
      ∀ x : Fin p → Fin p, ¬ Function.Surjective x ↔ accept (runR (r*p) pos start stepAt x) := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; omega
    · exact h
  have hcard : Fintype.card (Option (Fin b → Bool)) = 2^b+1 := by
    simp [Fintype.card_option, Fintype.card_fun, Fintype.card_bool]
  obtain ⟨start, stepAt, e, he⟩ := transport hcard (r*p) pos (some (fun _ => false)) (st p b)
  refine ⟨start, stepAt, fun s => e.symm s = none, fun x => ?_⟩
  rw [he x]
  show _ ↔ e.symm (e _) = none
  rw [Equiv.symm_apply_apply]
  have fr := full_run p b (by omega) pos hsw0 hsw1 x r
  rw [surj_iff_odd p (by omega) (by omega) x, ← cover p b r hb hr x]
  unfold runS at fr
  rw [Nat.mul_comm r p]
  constructor
  · intro h
    exact fr.2 h
  · intro h hc
    rw [fr.1 hc] at h
    cases h

end PEqualNP.Outside.L_lib_2936

namespace PEqualNP.Outside.L_lib_2936

theorem mem_filter_g {α : Type} {P : α → Prop} {d : DecidablePred P} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α P d s ↔ a ∈ s ∧ P a := Finset.mem_filter

theorem sweep_val0 (p : ℕ) [NeZero p] (d : ∀ P : Prop, Decidable P) (k i : ℕ) (hi : i < p)
    (hk : k % 2 = 0) :
    (Fin.ofNat p (@ite _ ((p*k+i)/p % 2 = 0) (d _) ((p*k+i) % p) (p-1-(p*k+i) % p))).val = i := by
  have hdm := divmod_eq p k i hi
  rw [Fin.val_ofNat, hdm.1, hdm.2, if_pos hk, Nat.mod_eq_of_lt hi]

theorem sweep_val1 (p : ℕ) [NeZero p] (d : ∀ P : Prop, Decidable P) (k i : ℕ) (hi : i < p)
    (hk : k % 2 = 1) :
    (Fin.ofNat p (@ite _ ((p*k+i)/p % 2 = 0) (d _) ((p*k+i) % p) (p-1-(p*k+i) % p))).val
      = p-1-i := by
  have h1 : ¬ k % 2 = 0 := by clear d; omega
  have h2 : p - 1 - i < p := by clear d; omega
  have hdm := divmod_eq p k i hi
  rw [Fin.val_ofNat, hdm.1, hdm.2, if_neg h1, Nat.mod_eq_of_lt h2]

end PEqualNP.Outside.L_lib_2936

open PEqualNP.Outside.L_lib_2936 in
theorem PEqualNP.Outside.L_lib_2936 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
  let run := fun (q len : Nat) (pos : Nat → V) (start : Fin q)
      (stepAt : Nat → Fin q → Fin p → Fin q) (x : V → Fin p) =>
    (List.range len).foldl (fun state j => stepAt j state (x (pos j))) start
  let decides := fun (q len : Nat) (pos : Nat → V) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (accept : Fin q → Prop),
      ∀ x : V → Fin p, F x ↔ accept (run q len pos start stepAt x)
  let sweep := fun (j : Nat) => Fin.ofNat m
    (if (j / p) % 2 = 0 then j % p else p-1-(j % p))
  (∀ (q len : Nat) (pos : Nat → V), decides q len pos →
    (∀ S : Finset V,
      let crosses := ((Finset.range (len-1)).filter (fun j =>
        ¬ (pos j ∈ S ↔ pos (j+1) ∈ S))).card
      Nat.choose p S.card ≤ q^crosses) ∧
    (∏ a ∈ Finset.range p, Nat.choose p a) ≤
      q^(∑ j ∈ Finset.range (len-1), Nat.dist (pos j).val (pos (j+1)).val)) ∧
  (∀ r q : Nat, decides q (r*p) sweep → Nat.choose p n ≤ q^r) ∧
  ∀ r b : Nat, p-1 ≤ r*b → decides (2^b+1) (r*p) sweep) := by
  intro k n p m V h bottom fits F run decides sweep
  have geometry (x : V → Fin p) : F x ↔ ¬Function.Surjective x := physIff k x
  have hsw0 : ∀ k' i, i < p → k' % 2 = 0 → (sweep (p*k'+i)).val = i :=
    fun k' i hi hk => sweep_val0 p _ k' i hi hk
  have hsw1 : ∀ k' i, i < p → k' % 2 = 1 → (sweep (p*k'+i)).val = p-1-i :=
    fun k' i hi hk => sweep_val1 p _ k' i hi hk
  refine ⟨fun q len pos hd => ?_, fun r q hd => ?_, fun r b hrb => ?_⟩
  · obtain ⟨start, stepAt, accept, hx⟩ := hd
    have hdec : ∀ x : Fin p → Fin p, ¬ Function.Surjective x ↔
        accept (runR len pos start stepAt x) := fun x => (geometry x).symm.trans (hx x)
    refine ⟨fun S => ?_, prefix_bound len pos start stepAt accept hdec⟩
    intro crosses
    exact cut_bound len pos start stepAt accept hdec S _ (fun j => by
      rw [mem_filter_g, Finset.mem_range])
  · obtain ⟨start, stepAt, accept, hx⟩ := hd
    have hdec : ∀ x : Fin p → Fin p, ¬ Function.Surjective x ↔
        accept (runR (r*p) sweep start stepAt x) := fun x => (geometry x).symm.trans (hx x)
    exact sweep_bound n r rfl (by omega) sweep hsw0 hsw1 start stepAt accept hdec
  · obtain ⟨start, stepAt, accept, hx⟩ := construct p n b r rfl (by omega) hrb sweep hsw0 hsw1
    exact ⟨start, stepAt, accept, fun x => (geometry x).trans (hx x)⟩

