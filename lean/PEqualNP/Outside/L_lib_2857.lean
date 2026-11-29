import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2857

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

end PEqualNP.Outside.L_lib_2857

namespace PEqualNP.Outside.L_lib_2857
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
def hist {p : Nat} (x : Fin p → Fin p) (a : Fin p) := (Finset.univ.filter (fun i => x i=a)).card
theorem histSum {p} (x : Fin p → Fin p) : ∑ a, hist x a=p := by
  simpa [hist] using (Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ) (f:=x) (by simp)).symm
theorem histReal {p} (N : Fin p → Nat) (sum : ∑ i,N i=p) : ∃ x : Fin p → Fin p,∀ i,hist x i=N i := by
  classical
  let e : (Σ i, Fin (N i)) ≃ Fin p := Fintype.equivOfCardEq (by simpa using sum)
  refine ⟨fun v => (e.symm v).1,?_⟩
  intro i
  have eta (w : Σ j, Fin (N j)) (hh : w.1=i) : (⟨i,Fin.cast (congrArg N hh) w.2⟩ : Σ j, Fin (N j))=w := by
    obtain ⟨j,x⟩ := w
    dsimp at hh; subst j; rfl
  let d : {v : Fin p // (e.symm v).1=i} ≃ Fin (N i) :=
    { toFun := fun v => Fin.cast (congrArg N v.2) (e.symm v.val).2
      invFun := fun j => ⟨e ⟨i,j⟩,by simp⟩
      left_inv := by
        rintro ⟨v,hv⟩
        apply Subtype.ext
        apply e.symm.injective
        simp
        exact eta _ hv
      right_inv := by
        intro j
        apply Fin.ext
        exact congrArg (fun w : Σ t, Fin (N t) => w.2.val) (e.symm_apply_apply ⟨i,j⟩) }
  simpa [hist,Fintype.card_subtype] using Fintype.card_congr d
def balanced {p q : Nat} (y : Fin p → Fin q) := (∑ i, (y i).val)%q=0 ∧ ∃ i,(y i).val≠0
def mass {p q : Nat} (c : Fin q) (y : Fin p → Fin q) (i : Fin p) := (1+c.val*(y i).val)%q
def cheap {p q : Nat} (y : Fin p → Fin q) := ∃ c : Fin q,c.val≠0 ∧ (∑ i,mass c y i) ≤ p
def seen {q} (k : Nat) (y : Fin (sz k) → Fin q) := ∃ x,phys k x ∧ ∃ c : Fin q,c.val≠0 ∧
  ∀ i,hist x i%q=mass c y i
end PEqualNP.Outside.L_lib_2857

namespace PEqualNP.Outside.L_lib_2857
theorem residueSum {p q} (y : Fin p → Fin q) (hy : balanced y) (c : Fin q) :
    (∑ i,mass c y i)%q=p%q := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  have bal : ((∑ i,(y i).val : Nat) : ZMod q)=0 := by
    simpa only [Nat.cast_zero] using (ZMod.natCast_eq_natCast_iff' _ 0 q).mpr (by simpa using hy.1)
  push_cast at bal
  simp only [Nat.cast_sum,mass,ZMod.natCast_mod,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Finset.sum_add_distrib,←Finset.mul_sum,bal,mul_zero,add_zero]
  simp
theorem finNZ {q} (a : Fin q) (nz : a.val≠0) : (a.val : ZMod q)≠0 := by
  intro h
  have eq := (ZMod.natCast_eq_natCast_iff' a.val 0 q).mp (by simpa using h)
  rw [Nat.mod_eq_of_lt a.isLt,Nat.zero_mod] at eq
  exact nz eq
theorem uniform {p} {x : Fin p → Fin p} (sur : Function.Surjective x) (i : Fin p) : hist x i=1 := by
  obtain ⟨v,rfl⟩ := sur i
  have inj := (Finite.injective_iff_surjective.mpr sur)
  have one : Finset.univ.filter (fun j => x j=x v) = {v} := by ext j; simp [inj.eq_iff]
  simp [hist,one]
theorem characterize {q} (k : Nat) (hq : Nat.Prime q) (y : Fin (sz k) → Fin q) (hy : balanced y) :
    seen k y ↔ cheap y := by
  classical
  letI : Fact q.Prime := ⟨hq⟩
  constructor
  · rintro ⟨x,fx,c,ne,count⟩
    refine ⟨c,ne,?_⟩
    apply le_trans _ (histSum x).le
    apply Finset.sum_le_sum
    intro i _
    rw [←count i]
    exact Nat.mod_le _ _
  · rintro ⟨c,ne,budget⟩
    let p := sz k
    let r := mass c y
    let a : Fin p := ⟨0,by dsimp [p,sz];omega⟩
    let N (i : Fin p) := r i+(if i=a then p-∑ j,r j else 0)
    have total : ∑ i,N i=p := by simp [N,Finset.sum_add_distrib]; change (∑ i,mass c y i)+ (sz k-∑ i,mass c y i)=_; omega
    have rem := residueSum y hy c
    have div : q ∣ p-∑ j,r j := Nat.ModEq.dvd' (by exact rem)
    have cN (i : Fin p) : N i%q=r i := by
      have rr : r i < q := Nat.mod_lt _ hq.pos
      by_cases h : i=a
      · subst i; simp [N,Nat.add_mod,Nat.mod_eq_zero_of_dvd div,Nat.mod_eq_of_lt rr]
      · simp [N,h,Nat.mod_eq_of_lt rr]
    obtain ⟨x,counts⟩ := histReal N total
    refine ⟨x,(physIff k x).mpr ?_,c,ne,fun i => (counts i) ▸ cN i⟩
    intro sur
    obtain ⟨i,nz⟩ := hy.2
    have h := cN i
    rw [←counts,uniform sur] at h
    have he : (1:ZMod q)=1+(c.val:ZMod q)*(y i).val := by
      have H := (ZMod.natCast_eq_natCast_iff' 1 (1+c.val*(y i).val) q).mpr h
      push_cast at H
      exact H
    exact (mul_ne_zero (finNZ c ne) (finNZ _ nz)) (by linear_combination -he)
end PEqualNP.Outside.L_lib_2857

namespace PEqualNP.Outside.L_lib_2857
theorem smallCheap {p q} (hq : Nat.Prime q) (little : q ≤ 3) (y : Fin p → Fin q) : cheap y := by
  have lo := hq.two_le
  have qs : q=2 ∨ q=3 := by omega
  rcases qs with rfl|rfl
  · refine ⟨1,by decide,?_⟩
    calc
      ∑ i,mass 1 y i ≤ ∑ _ : Fin p, 1 := Finset.sum_le_sum (fun i _ => by unfold mass;omega)
      _ = p := by simp
  · have pair : ∀ a : Fin 3, (1+1*a.val)%3+(1+2*a.val)%3=2 := by decide
    have eq : (∑ i,mass (1:Fin 3) y i)+(∑ i,mass (2:Fin 3) y i)=2*p := by
      rw [←Finset.sum_add_distrib]
      calc
        ∑ i, (mass (1:Fin 3) y i+mass (2:Fin 3) y i) = ∑ _ : Fin p,2 :=
          Finset.sum_congr rfl (fun i _ => pair (y i))
        _ = 2*p := by simp [Nat.mul_comm]
    by_cases h : (∑ i,mass (1:Fin 3) y i) ≤ p
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,by omega⟩
end PEqualNP.Outside.L_lib_2857

namespace PEqualNP.Outside.L_lib_2857
def nzset {p q} (y : Fin p → Fin q) := Finset.univ.filter (fun i => (y i).val≠0)
theorem massParts {p q} (hq : 1<q) (y : Fin p → Fin q) (c : Fin q) :
    (∑ i,mass c y i)+(nzset y).card=p+∑ i ∈ nzset y,mass c y i := by
  have add := Finset.sum_add_sum_compl (nzset y) (mass c y)
  have e : (∑ i ∈ (nzset y)ᶜ,mass c y i)=(nzset y)ᶜ.card := by
    calc
      _ = ∑ _i ∈ (nzset y)ᶜ, 1 := Finset.sum_congr rfl (by
        intro i hi
        have h : (y i).val=0 := by simpa [nzset] using hi
        simp [mass,h,Nat.mod_eq_of_lt hq])
      _ = _ := by simp
  rw [e,Finset.card_compl,Fintype.card_fin] at add
  have le : (nzset y).card≤p := by simpa using (nzset y).card_le_univ
  omega
theorem gapBudget {p q} (y : Fin p → Fin q) (hy : balanced y) (c : Fin q) (excess : p < ∑ i,mass c y i) :
    p+q ≤ ∑ i,mass c y i := by
  have rem := (residueSum y hy c).symm
  have div : q ∣ (∑ i,mass c y i)-p := Nat.ModEq.dvd' rem
  have bd := Nat.le_of_dvd (by omega : 0 < (∑ i,mass c y i)-p) div
  omega
theorem chooseCancel {q} (hq : Nat.Prime q) (a : Fin q) (ha : a.val≠0) :
    ∃ c : Fin q,c.val≠0 ∧ (1+c.val*a.val)%q=0 := by
  letI : Fact q.Prime := ⟨hq⟩
  let u : ZMod q := -(a.val : ZMod q)⁻¹
  refine ⟨⟨u.val,u.val_lt⟩,?_,?_⟩
  · exact (ZMod.val_eq_zero u).not.mpr (neg_ne_zero.mpr (inv_ne_zero (finNZ a ha)))
  · change (1+u.val*a.val)%q=0
    apply (ZMod.natCast_eq_natCast_iff' _ 0 q).mp
    simp [u,ZMod.natCast_val,finNZ a ha]
theorem twoCheap {p q} (hq : Nat.Prime q) (y : Fin p → Fin q) (hy : balanced y)
    (few : (nzset y).card≤2) : cheap y := by
  obtain ⟨a,ha⟩ := hy.2
  obtain ⟨c,hc,zero⟩ := chooseCancel hq (y a) ha
  refine ⟨c,hc,?_⟩
  by_contra! excess
  have lo := gapBudget y hy c excess
  have pts := massParts hq.one_lt y c
  have mem : a ∈ nzset y := by simpa [nzset] using ha
  have left := Finset.sum_erase_add (nzset y) (mass c y) mem
  change mass c y a=0 at zero
  rw [zero,add_zero] at left
  have n := Finset.card_erase_of_mem mem
  have bound : (∑ i ∈ (nzset y).erase a, mass c y i) ≤ ((nzset y).erase a).card*(q-1) := by
    calc
      _ ≤ ∑ _i ∈ (nzset y).erase a,(q-1) := Finset.sum_le_sum (fun i _ => by
        have hh := Nat.mod_lt (1+c.val*(y i).val) hq.pos; exact Nat.le_sub_one_of_lt hh)
      _ = _ := by simp
  have count : ((nzset y).erase a).card ≤ 1 := by omega
  have factor := Nat.mul_le_mul_right (q-1) count
  simp only [one_mul] at factor
  omega
theorem threeCheapFive {p} (y : Fin p → Fin 5) (hy : balanced y) (few : (nzset y).card≤3) : cheap y := by
  by_contra no
  have gap (c : Fin 5) (hc : c.val≠0) : p+5 ≤ ∑ i,mass c y i := by
    apply gapBudget y hy c
    by_contra! h
    exact no ⟨c,hc,h⟩
  have a := gap 1 (by decide)
  have b := gap 2 (by decide)
  have c := gap 3 (by decide)
  have d := gap 4 (by decide)
  have point : ∀ t : Fin 5,(1+1*t.val)%5+(1+2*t.val)%5+(1+3*t.val)%5+(1+4*t.val)%5 =
      4+(if t.val≠0 then 5 else 0) := by decide
  have eq : (∑ i,mass 1 y i)+(∑ i,mass 2 y i)+(∑ i,mass 3 y i)+(∑ i,mass 4 y i)
      =4*p+(nzset y).card*5 := by
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    have H := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => point (y i))
    change _ = _ at H
    change (∑ i,((1+1*(y i).val)%5+(1+2*(y i).val)%5+(1+3*(y i).val)%5+(1+4*(y i).val)%5))=_
    rw [H,Finset.sum_add_distrib]
    rw [←Finset.sum_filter]
    simp [nzset,Nat.mul_comm]
  omega
end PEqualNP.Outside.L_lib_2857

namespace PEqualNP.Outside.L_lib_2857
def datum {q} (c a : Fin q) := (1+c.val*a.val)%q
theorem datumInj {q} (hq : Nat.Prime q) (c : Fin q) (hc : c.val≠0) : Function.Injective (datum c) := by
  letI : Fact q.Prime := ⟨hq⟩
  intro a b eq
  have e := (ZMod.natCast_eq_natCast_iff' _ _ q).mpr eq
  push_cast at e
  have ab : (a.val : ZMod q)=b.val := (mul_left_cancel₀ (finNZ c hc)) (add_left_cancel e)
  exact Fin.ext (by simpa only [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using (ZMod.natCast_eq_natCast_iff' _ _ q).mp ab)
theorem datumNotOne {q} (hq : Nat.Prime q) (c a : Fin q) (hc : c.val≠0) (ha : a.val≠0) : datum c a≠1 := by
  let zero : Fin q := ⟨0,hq.pos⟩
  have ez : datum c zero=1 := by simp [datum,zero,Nat.mod_eq_of_lt hq.one_lt]
  intro eq
  exact ha (congrArg Fin.val (datumInj hq c hc (eq.trans ez.symm)))
theorem tripleSeed {q} (hq : Nat.Prime q) (big : 5<q) : ∃ y : Fin 3 → Fin q, balanced y ∧ ¬cheap y := by
  let a : Fin q := ⟨1,by omega⟩
  let b : Fin q := ⟨2,by omega⟩
  let d : Fin q := ⟨q-3,by omega⟩
  let y : Fin 3 → Fin q := ![a,b,d]
  refine ⟨y,⟨?_,⟨0,by change (1:Nat)≠0; omega⟩⟩,?_⟩
  · simp [y,a,b,d,Fin.sum_univ_succ,show 1+(2+(q-3))=q by omega]
  · rintro ⟨c,hc,budget⟩
    have inj := datumInj hq c hc
    have A := datumNotOne hq c a hc (by simp [a])
    have B := datumNotOne hq c b hc (by simp [b])
    have D := datumNotOne hq c d hc (by dsimp [d];omega)
    have ab : datum c a≠datum c b := fun eq => (show a.val≠b.val by change (1:Nat)≠2; omega) (congrArg Fin.val (inj eq))
    have bd : datum c b≠datum c d := fun eq => (show b.val≠d.val by dsimp [b,d];omega) (congrArg Fin.val (inj eq))
    have ad : datum c a≠datum c d := fun eq => (show a.val≠d.val by dsimp [a,d];omega) (congrArg Fin.val (inj eq))
    have cost : datum c a+(datum c b+datum c d) ≤ 3 := by simpa [y,Fin.sum_univ_succ,mass,datum] using budget
    omega
theorem fiveSeed : ∃ y : Fin 4 → Fin 5, balanced y ∧ ¬cheap y := by
  refine ⟨![1,2,3,4],?_⟩
  unfold balanced cheap mass
  decide +kernel
theorem padSeed {p q b} [NeZero q] (hq : Nat.Prime q) (le : b ≤ p) (v : Fin b → Fin q)
    (hb : balanced v) (no : ¬cheap v) :
    ∃ y : Fin p → Fin q, balanced y ∧ ¬cheap y ∧ (nzset y).card ≤ b := by
  classical
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  let y := Fin.append v (fun _ : Fin d => (0:Fin q))
  have left (i : Fin b) : y (Fin.castAdd d i)=v i := Fin.append_left _ _ _
  have right (i : Fin d) : y (Fin.natAdd b i)=0 := Fin.append_right _ _ _
  refine ⟨y,⟨?_,?_⟩,?_,?_⟩
  · simpa [Fin.sum_univ_add,left,right] using hb.1
  · obtain ⟨i,hi⟩ := hb.2
    exact ⟨Fin.castAdd d i,by rwa [left]⟩
  · rintro ⟨c,hc,hm⟩
    apply no
    refine ⟨c,hc,?_⟩
    simpa [Fin.sum_univ_add,mass,left,right,Nat.mod_eq_of_lt hq.one_lt] using hm
  · have sub : nzset y ⊆ Finset.univ.image (Fin.castAdd d : Fin b → Fin (b+d)) := by
      intro i hi
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i hi
      · intro _; exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      · simp [nzset,right]
    exact (Finset.card_le_card sub).trans (by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=(Fin.castAdd d : Fin b → Fin (b+d)))))
theorem threshold {q} (k u : Nat) (hq : Nat.Prime q) (big : 5 ≤ q) :
    (∃ y : Fin (sz k) → Fin q, balanced y ∧ ¬seen k y ∧ (nzset y).card ≤ u) ↔
      (if q=5 then 4 else 3) ≤ sz k ∧ (if q=5 then 4 else 3) ≤ u := by
  letI : NeZero q := ⟨hq.ne_zero⟩
  constructor
  · rintro ⟨y,hy,no,small⟩
    have nc := (characterize k hq y hy).not.mp no
    have bound : (nzset y).card ≤ sz k := by simpa using (nzset y).card_le_univ
    split <;> rename_i e
    · subst q
      have lo : ¬(nzset y).card ≤ 3 := fun h => nc (threeCheapFive y hy h)
      omega
    · have lo : ¬(nzset y).card ≤ 2 := fun h => nc (twoCheap hq y hy h)
      omega
  · rintro ⟨space,allow⟩
    by_cases eq : q=5
    · subst q
      simp only [if_true] at space allow
      obtain ⟨v,hv,no⟩ := fiveSeed
      obtain ⟨y,hy,ny,s⟩ := padSeed hq space v hv no
      exact ⟨y,hy,(characterize k hq y hy).not.mpr ny,s.trans allow⟩
    · simp only [if_neg eq] at space allow
      obtain ⟨v,hv,no⟩ := tripleSeed hq (by omega)
      obtain ⟨y,hy,ny,s⟩ := padSeed hq space v hv no
      exact ⟨y,hy,(characterize k hq y hy).not.mpr ny,s.trans allow⟩
end PEqualNP.Outside.L_lib_2857

namespace PEqualNP.Outside.L_lib_2857
abbrev Index (t b d : Nat) := (Fin t × Fin b) ⊕ Fin d
def deltaCount {q : Nat} {I : Type*} (N : I → Nat) (i : I) : ZMod q := N i - 1
def pattern {q t b d : Nat} (v : Fin b → Fin q) (a : Fin t → ZMod q) (i : Index t b d) : ZMod q :=
  Sum.elim (fun jk => a jk.1*(v jk.2).val) (fun _ => 0) i
theorem sliceBudget {q b} (hq : Nat.Prime q) (v : Fin b → Fin q) (miss : ¬cheap v)
    (s : ZMod q) (N : Fin b → Nat) (eq : ∀ i,deltaCount (q:=q) N i=s*((v i).val : ZMod q)) :
    b+(if s=0 then 0 else 1) ≤ ∑ i,N i := by
  letI : Fact q.Prime := ⟨hq⟩
  have repr (i) : (1+s.val*(v i).val)%q=N i%q := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,ZMod.natCast_val,ZMod.cast_id',id_eq]
    have h := eq i
    unfold deltaCount at h
    linear_combination -h
  by_cases z : s=0
  · simp only [z,if_pos,add_zero]
    calc
      b = ∑ _ : Fin b,1 := by simp
      _ ≤ ∑ i,N i := Finset.sum_le_sum (fun i _ => by
        have r := repr i
        simp [z,Nat.mod_eq_of_lt hq.one_lt] at r
        exact r.trans_le (Nat.mod_le _ _))
  · let c : Fin q := ⟨s.val,s.val_lt⟩
    have cn : c.val≠0 := (ZMod.val_eq_zero s).not.mpr z
    have h : b < ∑ i,mass c v i := by by_contra! sm; exact miss ⟨c,cn,sm⟩
    have le : (∑ i,mass c v i) ≤ ∑ i,N i := Finset.sum_le_sum (fun i _ => (repr i).le.trans (Nat.mod_le _ _))
    simpa [z] using (show b+1 ≤ ∑ i,N i by omega)
theorem forbidPattern {q b t d} (hq : Nat.Prime q) (v : Fin b → Fin q) (miss : ¬cheap v)
    (N : Index t b d → Nat) (total : ∑ i,N i=t*b+d) (a : Fin t → ZMod q)
    (eq : ∀ i,deltaCount N i=pattern v a i) : ∀ j,a j=0 := by
  classical
  have row (j : Fin t) : b+(if a j=0 then 0 else 1) ≤ ∑ i,N (Sum.inl (j,i)) := sliceBudget hq v miss (a j) (fun i => N (Sum.inl (j,i))) (fun i => eq (Sum.inl (j,i)))
  have rest (i : Fin d) : 1 ≤ N (Sum.inr i) := by
    have r := eq (Sum.inr i)
    change (N (Sum.inr i) : ZMod q)-1=0 at r
    by_contra! no
    have z : N (Sum.inr i)=0 := by omega
    have hp := hq.one_lt
    letI : Fact q.Prime := ⟨hq⟩
    simp [z] at r
  have tail : d ≤ ∑ i : Fin d,N (Sum.inr i) := by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => rest i)
  have grid := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => row j)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at total
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at grid
  intro j
  by_contra bad
  have low := Finset.single_le_sum (s:=Finset.univ) (f:=fun k => if a k=0 then 0 else (1:Nat))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [if_neg bad] at low
  omega
end PEqualNP.Outside.L_lib_2857

namespace PEqualNP.Outside.L_lib_2857
def totalForm (K I : Type*) [CommRing K] [Fintype I] : (I → K) →ₗ[K] K where
  toFun z := ∑ i,z i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c z := by simp [Finset.mul_sum]
def blocks {q b t d} (v : Fin b → Fin q) :
    (Fin t → ZMod q) →ₗ[ZMod q] (Index t b d → ZMod q) where
  toFun := pattern v
  map_add' a b := by ext x; cases x with | inl j => simp [pattern,add_mul] | inr j => simp [pattern]
  map_smul' c a := by ext x; cases x with | inl j => simp [pattern,mul_assoc] | inr j => simp [pattern]
theorem blocksInj {q b t d} (hq : Nat.Prime q) (v : Fin b → Fin q) (hv : balanced v) :
    Function.Injective (blocks (t:=t) (d:=d) v) := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨i,nz⟩ := hv.2
  intro a a' eq
  funext j
  have h := congrFun eq (Sum.inl (j,i))
  exact mul_right_cancel₀ (finNZ (v i) nz) h
theorem blocksZero {q b t d} (hq : Nat.Prime q) (v : Fin b → Fin q) (hv : balanced v) :
    LinearMap.range (blocks (t:=t) (d:=d) v) ≤ LinearMap.ker (totalForm (ZMod q) (Index t b d)) := by
  letI : Fact q.Prime := ⟨hq⟩
  rintro _ ⟨a,rfl⟩
  have h : (∑ i,((v i).val:ZMod q))=0 := by
    rw [←Nat.cast_sum]
    simpa only [Nat.cast_zero] using (ZMod.natCast_eq_natCast_iff' _ 0 q).mpr (by simpa using hv.1)
  change (∑ x : Index t b d,pattern v a x)=0
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [pattern,←Finset.mul_sum,h]
end PEqualNP.Outside.L_lib_2857

namespace PEqualNP.Outside.L_lib_2857
theorem compress {q b t d : Nat} [Fact q.Prime] (hq : Nat.Prime q) (v : Fin b → Fin q)
    (bal : balanced v) (idx : Index t b d) :
    ∃ C : (Index t b d → ZMod q) →ₗ[ZMod q] (Fin (t*b+d-1-t) → ZMod q),
      ∀ z, (∑ i,z i)=0 → (C z=0 ↔ ∃ a, z=pattern v a) := by
  classical
  let K := ZMod q
  let I := Index t b d
  let S := totalForm K I
  let W := LinearMap.ker S
  let B := blocks (t:=t) (d:=d) v
  let A := B.codRestrict W (fun a => blocksZero hq v bal ⟨a,rfl⟩)
  let U := LinearMap.range A
  have sn : S≠0 := by
    intro h
    have eq := LinearMap.congr_fun h (Pi.single idx 1)
    change (∑ j : I,Pi.single idx (1:K) j)=0 at eq
    simpa [Pi.single_apply] using eq
  have wdim := Module.Dual.finrank_ker_add_one_of_ne_zero sn
  have full : Module.finrank K (I → K)=t*b+d := by simp [I,Index]
  rw [full] at wdim
  have ai : Function.Injective A := by
    intro a b eq
    exact blocksInj hq v bal (congrArg Subtype.val eq)
  have udim : Module.finrank K U=t := (LinearMap.finrank_range_of_inj ai).trans (by simp)
  have qdim := U.finrank_quotient_add_finrank
  change Module.finrank K (W ⧸ U)+Module.finrank K U=Module.finrank K W at qdim
  change Module.finrank K W+1=t*b+d at wdim
  rw [udim] at qdim
  let iso : (W ⧸ U) ≃ₗ[K] (Fin (t*b+d-1-t) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by simp;omega)
  obtain ⟨C,hC⟩ := (iso.toLinearMap.comp U.mkQ).exists_extend
  refine ⟨C,?_⟩
  intro z hz
  let w : W := ⟨z,hz⟩
  have cw : C z=iso (U.mkQ w) := LinearMap.congr_fun hC w
  rw [cw,map_eq_zero_iff iso iso.injective]
  change w ∈ LinearMap.ker U.mkQ ↔ _
  rw [Submodule.ker_mkQ]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,(congrArg Subtype.val ha).symm⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,Subtype.ext ha.symm⟩
end PEqualNP.Outside.L_lib_2857

namespace PEqualNP.Outside.L_lib_2857
noncomputable def signal {p r q : Nat} (g : Fin p → Fin r → ZMod q) (x : Fin p → Fin p) :=
  (∑ i,g (x i))-(∑ i,g i)
theorem signalExists {q b t d p : Nat} [Fact q.Prime] (hq : Nat.Prime q) (v : Fin b → Fin q)
    (bal : balanced v) (miss : ¬cheap v) (size : t*b+d=p) (hp : 0<p) :
    ∃ g : Fin p → Fin (p-1-t) → ZMod q, ∀ x, signal g x=0 ↔ Function.Surjective x := by
  classical
  subst p
  let I := Index t b d
  let p := t*b+d
  let e : Fin p ≃ I := Fintype.equivOfCardEq (by simp [I,Index,p])
  let point (i : Fin p) : I → ZMod q := Pi.single (e i) 1
  obtain ⟨C,hC⟩ := compress hq v bal (e ⟨0,hp⟩)
  refine ⟨fun i => C (point i),?_⟩
  intro x
  let N (j : I) := hist x (e.symm j)
  let z : I → ZMod q := deltaCount N
  have total : ∑ i,N i=t*b+d := (e.symm.sum_comp (hist x)).trans (histSum x)
  have hz : ∑ i,z i=0 := by
    simp only [z,deltaCount,Finset.sum_sub_distrib,←Nat.cast_sum,total,Finset.sum_const,Finset.card_univ]
    simp [I,Index]
  have col (i : Fin p) (j : I) : point i j = if i=e.symm j then (1:ZMod q) else 0 := by
    by_cases hi : i=e.symm j <;> simp_all [point,Pi.single_apply,Equiv.eq_symm_apply]
  have agg : (∑ i,point (x i))-(∑ i,point i)=z := by
    ext j
    simp only [Pi.sub_apply,Finset.sum_apply,col,z,deltaCount,N,hist]
    rw [←Finset.sum_filter]
    simp
  have sc : signal (fun i => C (point i)) x=C z := by
    rw [←agg,map_sub,map_sum,map_sum];rfl
  rw [sc,hC z hz]
  constructor
  · rintro ⟨a,ha⟩
    have az := forbidPattern hq v miss N total a (congrFun ha)
    have zero : ∀ j, z j=0 := by
      intro j
      rw [ha]
      cases j <;> simp [pattern,az]
    intro i
    by_contra! absent
    have h : N (e i)=0 := by simp [N,hist,absent]
    have he := zero (e i)
    change (N (e i) : ZMod q)-1=0 at he
    simp [h] at he
  · intro sur
    refine ⟨0,?_⟩
    ext j
    simp only [z,deltaCount,N,uniform sur, Nat.cast_one,sub_self]
    cases j <;> simp [pattern]
end PEqualNP.Outside.L_lib_2857

namespace PEqualNP.Outside.L_lib_2857
open scoped LinearAlgebra.Projectivization
noncomputable def linesKer {q r} [Fact q.Prime] (L : (Fin r → ZMod q) →ₗ[ZMod q] ZMod q) :
    (ℙ (ZMod q) (LinearMap.ker L)) ≃ {u : ℙ (ZMod q) (Fin r → ZMod q) // L u.rep=0} := by
  classical
  let W := LinearMap.ker L
  let f := Projectivization.map W.subtype W.subtype_injective
  have image (z : ℙ (ZMod q) W) : L (f z).rep=0 := by
    induction z using Projectivization.ind with
    | h w nw =>
      change L (Projectivization.mk (ZMod q) (w : Fin r → ZMod q) _).rep=0
      obtain ⟨a,eq⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod q) (w : Fin r → ZMod q) (show (w:Fin r → ZMod q)≠0 by exact fun e => nw (Subtype.ext e))
      rw [←eq,Units.smul_def,L.map_smul]
      simp [show L w.val=0 from w.2]
  refine Equiv.ofBijective (fun z => ⟨f z,image z⟩) ⟨?_,?_⟩
  · intro a b h
    exact Projectivization.map_injective W.subtype W.subtype_injective (congrArg Subtype.val h)
  · rintro ⟨u,hu⟩
    let w : W := ⟨u.rep,hu⟩
    have nz : w≠0 := fun e => u.rep_ne_zero (congrArg Subtype.val e)
    exact ⟨Projectivization.mk (ZMod q) w nz,Subtype.ext (Projectivization.mk_rep u)⟩
theorem lineHits {q r} [Fact q.Prime] (L : (Fin r → ZMod q) →ₗ[ZMod q] ZMod q) (nz : L≠0) :
    Nat.card {u : ℙ (ZMod q) (Fin r → ZMod q) // L u.rep≠0} = q^(r-1) := by
  classical
  let V := Fin r → ZMod q
  let W := LinearMap.ker L
  letI : Fintype (ℙ (ZMod q) V) := Fintype.ofFinite _
  have rk : Module.finrank (ZMod q) V=r := by simp [V]
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [rk] at dim
  have dk : Module.finrank (ZMod q) W=r-1 := by dsimp [W];omega
  have hc := Projectivization.card_of_finrank (ZMod q) V rk
  have hk := Projectivization.card_of_finrank (ZMod q) W dk
  have h0 := Nat.card_congr (linesKer L)
  have total := Fintype.card_subtype_compl (fun u : ℙ (ZMod q) V => L u.rep=0)
  simp only [Fintype.card_eq_nat_card] at total
  have cq : Nat.card (ZMod q)=q := by simp
  rw [cq] at hc hk
  have e : (∑ i ∈ Finset.range r,q^i) = (∑ i ∈ Finset.range (r-1),q^i)+q^(r-1) := by
    conv_lhs => rw [show r=(r-1)+1 by omega]
    rw [Finset.sum_range_succ]
  rw [e] at hc
  change Nat.card (ℙ (ZMod q) W)=Nat.card {u : ℙ (ZMod q) V // L u.rep=0} at h0
  change Nat.card {u : ℙ (ZMod q) V // L u.rep≠0} = q^(r-1)
  rw [←h0] at total
  rw [hc,hk] at total
  exact total.trans (Nat.add_sub_cancel_left _ _)
end PEqualNP.Outside.L_lib_2857

namespace PEqualNP.Outside.L_lib_2857
open scoped LinearAlgebra.Projectivization
def pack {q} [NeZero q] (u : ZMod q) : Fin q := ⟨u.val,u.val_lt⟩
def hitSet {p q R : Nat} (tag : Fin R → Fin p → Fin q) (x : Fin p → Fin p) :=
  Finset.univ.filter (fun j => (∑ i,(tag j (x i)).val)%q ≠ (∑ i,(tag j i).val)%q)
def dot {r q} (u : Fin r → ZMod q) : (Fin r → ZMod q) →ₗ[ZMod q] ZMod q where
  toFun z := ∑ j,u j*z j
  map_add' a b := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum,mul_left_comm]
theorem dotComm {r q} (u v : Fin r → ZMod q) : dot u v=dot v u := by
  simp [dot,mul_comm]
theorem dotNZ {r q} {s : Fin r → ZMod q} (nz : s≠0) : dot s≠0 := by
  classical
  intro dz
  apply nz
  ext i
  have h := LinearMap.congr_fun dz (Pi.single i 1)
  simpa [dot,Pi.single_apply,Finset.mul_sum] using h
theorem readForm {r q R p} [NeZero q] (g : Fin p → Fin r → ZMod q)
    (forms : Fin R → (Fin r → ZMod q) →ₗ[ZMod q] ZMod q) (x : Fin p → Fin p) (j : Fin R) :
    j ∈ hitSet (fun j i => pack (forms j (g i))) x ↔ forms j (signal g x)≠0 := by
  classical
  simp only [hitSet,Finset.mem_filter,Finset.mem_univ,true_and,signal,map_sub,map_sum,sub_ne_zero]
  apply not_congr
  rw [←ZMod.natCast_eq_natCast_iff' _ _ q]
  simp [pack,ZMod.natCast_val]
theorem buildTags {q r p : Nat} [Fact q.Prime] (g : Fin p → Fin r → ZMod q) :
    (∃ tag : Fin r → Fin p → Fin q, ∀ x,signal g x≠0 ↔ 0<(hitSet tag x).card) ∧
    (∃ tag : Fin ((q^r-1)/(q-1)) → Fin p → Fin q, ∀ x,(hitSet tag x).card =
      (if signal g x≠0 then q^(r-1) else 0)) := by
  classical
  let K := ZMod q
  let V := Fin r → K
  constructor
  · let forms (j : Fin r) := LinearMap.proj (R:=K) (φ:=fun _ : Fin r => K) j
    refine ⟨fun j i => pack (forms j (g i)),?_⟩
    intro x
    rw [Finset.card_pos]
    constructor
    · intro nz
      by_contra none
      apply nz
      ext j
      by_contra h
      exact none ⟨j,(readForm g forms x j).mpr h⟩
    · rintro ⟨j,hj⟩ eq
      have h := (readForm g forms x j).mp hj
      exact h (by rw [eq,map_zero])
  · let P := ℙ K V
    letI : Fintype P := Fintype.ofFinite _
    have cardP : Fintype.card P=(q^r-1)/(q-1) := by
      rw [Fintype.card_eq_nat_card]
      exact (Projectivization.card'' K V).trans (by simp [V,K,Nat.card_fun])
    let e : Fin ((q^r-1)/(q-1)) ≃ P := Fintype.equivOfCardEq (by simpa using cardP.symm)
    let forms (j : Fin ((q^r-1)/(q-1))) := dot (e j).rep
    let tag := fun j i => pack (forms j (g i))
    refine ⟨tag,?_⟩
    intro x
    let s := signal g x
    have mem (j) : j ∈ hitSet tag x ↔ dot s (e j).rep≠0 := (readForm g forms x j).trans (by rw [←dotComm])
    by_cases nz : s≠0
    · rw [if_pos nz]
      let iso : {j // j ∈ hitSet tag x} ≃ {u : P // dot s u.rep≠0} := e.subtypeEquiv (fun j => mem j)
      have h := Nat.card_congr iso
      rw [lineHits (dot s) (dotNZ nz)] at h
      simpa using h
    · have z := not_ne_iff.mp nz
      rw [if_neg nz,Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact (mem j).mp hj (by rw [z];simp [dot])
end PEqualNP.Outside.L_lib_2857

open PEqualNP.Outside.L_lib_2857 in
theorem PEqualNP.Outside.L_lib_2857 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
  let hits := fun (q R : Nat) (tag : Fin R → Fin p → Fin q) (x : V → Fin p) =>
    (Finset.univ : Finset (Fin R)).filter (fun j =>
      (∑ i : V, (tag j (x i)).val) % q ≠ (∑ nameIndex : Fin p, (tag j nameIndex).val) % q)
  ∀ q : Nat, Nat.Prime q →
  let balanced := fun (y : Fin p → Fin q) =>
    (∑ i : Fin p, (y i).val) % q = 0 ∧ ∃ i, (y i).val ≠ 0
  let support := fun (y : Fin p → Fin q) =>
    ((Finset.univ : Finset (Fin p)).filter (fun i => (y i).val ≠ 0)).card
  let seen := fun (y : Fin p → Fin q) =>
    ∃ x : V → Fin p, F x ∧ ∃ c : Fin q, c.val ≠ 0 ∧ ∀ i : Fin p,
      ((Finset.univ : Finset V).filter (fun v => x v = i)).card % q = (1+c.val*(y i).val) % q
  (∀ y, balanced y → (seen y ↔ ∃ c : Fin q, c.val ≠ 0 ∧
    (∑ i : Fin p, (1+c.val*(y i).val) % q) ≤ p)) ∧
  (q ≤ 3 → ∀ y, balanced y → seen y) ∧
  (5 ≤ q →
    let b := if q=5 then 4 else 3
    let r := p-1-p/b
    let R := (q^r-1)/(q-1)
    (∀ u : Nat, (∃ y, balanced y ∧ ¬ seen y ∧ support y ≤ u) ↔ b ≤ p ∧ b ≤ u) ∧
    (∃ basisTag : Fin r → Fin p → Fin q, ∀ x, F x ↔ 0 < (hits q r basisTag x).card) ∧
    (∃ menu : Fin R → Fin p → Fin q, ∀ x,
      (hits q R menu x).card = (if F x then q^(r-1) else 0)))) := by
  classical
  intro k n p m V h bottom fits F hits q hq bal sup seen'
  have align (y : Fin p → Fin q) : seen' y ↔ seen k y := by
    dsimp only [seen',seen]
    apply exists_congr
    intro x
    apply and_congr Iff.rfl
    apply exists_congr
    intro c
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    unfold hist mass
    apply Iff.of_eq
    congr 4
  constructor
  · intro y hy
    rw [align]
    exact characterize k hq y hy
  constructor
  · intro little y hy
    apply (align y).mpr
    exact (characterize k hq y hy).mpr (smallCheap hq little y)
  · intro big b r R
    constructor
    · intro u
      have hsup (y : Fin p → Fin q) : sup y=(nzset y).card := by
        dsimp only [sup,nzset]
        apply congrArg Finset.card
        ext i
        simp
      have hb : b=(if q=5 then 4 else 3) := by dsimp only [b]; split_ifs <;> rfl
      simpa only [align,hsup,hb,bal,balanced,p,n,sz] using (threshold k u hq big)
    ·
      letI : Fact q.Prime := ⟨hq⟩
      have choose : ∃ v : Fin b → Fin q, balanced v ∧ ¬cheap v := by
        by_cases eq : q=5
        · have hb : b=4 := by dsimp only [b]; simp [eq]
          rw [hb,eq]; exact fiveSeed
        · have hb : b=3 := by dsimp only [b]; simp [eq]
          rw [hb]; exact tripleSeed hq (by omega)
      obtain ⟨v,balv,miss⟩ := choose
      have size : p/b*b+p%b=p := by rw [Nat.mul_comm];exact Nat.div_add_mod p b
      obtain ⟨g,hg⟩ := signalExists (t:=p/b) (d:=p%b) hq v balv miss size (by dsimp [p,n];omega)
      have same (x : V → Fin p) : F x ↔ signal g x≠0 := (physIff k x).trans (hg x).not.symm
      have cards (rr : Nat) (tag : Fin rr → Fin p → Fin q) (x : V → Fin p) :
          (hits q rr tag x).card=(hitSet tag x).card := by
        apply congrArg Finset.card
        ext j
        simp only [hits,hitSet,Finset.mem_filter,Finset.mem_univ,true_and]
        apply Iff.of_eq
        congr 4
      obtain ⟨⟨tag,ht⟩,⟨menu,hm⟩⟩ := buildTags g
      refine ⟨⟨tag,?_⟩,⟨menu,?_⟩⟩
      · intro x
        rw [cards]
        exact (same x).trans (ht x)
      · intro x
        rw [cards,hm]
        by_cases h : F x
        · rw [if_pos h,if_pos ((same x).mp h)]
        · rw [if_neg h,if_neg (fun e => h ((same x).mpr e))]

