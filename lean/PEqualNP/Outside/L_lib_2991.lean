import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2991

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

end PEqualNP.Outside.L_lib_2991

namespace PEqualNP.Outside.L_lib_2991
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

namespace ThreeState

open Finset

abbrev NearPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, Nat.dist (σ i).val i.val ≤ 1

lemma dist_succ_succ (a b : ℕ) : Nat.dist (a + 1) (b + 1) = Nat.dist a b := by
  unfold Nat.dist; omega

lemma dist_add_two (a b : ℕ) : Nat.dist (a + 2) (b + 2) = Nat.dist a b := by
  unfold Nat.dist; omega

def lift0Fun {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) (i : Fin (n + 2)) : Fin (n + 2) :=
  if hi : i.val = 0 then 0 else ⟨(f ⟨i.val - 1, by omega⟩).val + 1, by omega⟩

lemma lift0Fun_comp {n : ℕ} (f g : Fin (n + 1) → Fin (n + 1)) (hfg : ∀ x, f (g x) = x)
    (i : Fin (n + 2)) : lift0Fun f (lift0Fun g i) = i := by
  by_cases hi : i.val = 0
  · have hg : lift0Fun g i = 0 := by unfold lift0Fun; simp [hi]
    rw [hg]; unfold lift0Fun; simp only [Fin.val_zero, ↓reduceDIte]; exact Fin.ext hi.symm
  · have hg : lift0Fun g i = ⟨(g ⟨i.val - 1, by omega⟩).val + 1, by omega⟩ := by
      unfold lift0Fun; simp [hi]
    rw [hg]; unfold lift0Fun
    have h1 : (⟨(g ⟨i.val - 1, by omega⟩).val + 1, by omega⟩ : Fin (n + 2)).val ≠ 0 := by simp
    simp only [h1, ↓reduceDIte]
    have hidx : (⟨(⟨(g ⟨i.val - 1, by omega⟩).val + 1, by omega⟩ : Fin (n + 2)).val - 1, by omega⟩ : Fin (n + 1)) =
        g ⟨i.val - 1, by omega⟩ := Fin.ext (by simp)
    have hf : (f ⟨(⟨(g ⟨i.val - 1, by omega⟩).val + 1, by omega⟩ : Fin (n + 2)).val - 1, by omega⟩).val =
        (f (g ⟨i.val - 1, by omega⟩)).val := congrArg (fun x => (f x).val) hidx
    rw [hfg] at hf
    ext; change (f _).val + 1 = i.val; rw [hf]; dsimp; omega

def lift0 {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 2)) where
  toFun := lift0Fun τ
  invFun := lift0Fun τ.symm
  left_inv := lift0Fun_comp τ.symm τ τ.symm_apply_apply
  right_inv := lift0Fun_comp τ τ.symm τ.apply_symm_apply

def lift1Fun {n : ℕ} (f : Fin n → Fin n) (i : Fin (n + 2)) : Fin (n + 2) :=
  if hi0 : i.val = 0 then ⟨1, by omega⟩
  else if hi1 : i.val = 1 then 0
  else ⟨(f ⟨i.val - 2, by omega⟩).val + 2, by omega⟩

lemma lift1Fun_comp {n : ℕ} (f g : Fin n → Fin n) (hfg : ∀ x, f (g x) = x)
    (i : Fin (n + 2)) : lift1Fun f (lift1Fun g i) = i := by
  by_cases hi0 : i.val = 0
  · have hg : lift1Fun g i = ⟨1, by omega⟩ := by unfold lift1Fun; simp [hi0]
    rw [hg]; unfold lift1Fun
    have h10 : (⟨1, by omega⟩ : Fin (n + 2)).val ≠ 0 := by simp
    simp only [h10, ↓reduceDIte]
    exact Fin.ext hi0.symm
  · by_cases hi1 : i.val = 1
    · have hg : lift1Fun g i = 0 := by unfold lift1Fun; simp [hi1]
      rw [hg]; unfold lift1Fun
      simp only [Fin.val_zero, ↓reduceDIte]
      exact Fin.ext hi1.symm
    · have hg : lift1Fun g i = ⟨(g ⟨i.val - 2, by omega⟩).val + 2, by omega⟩ := by
        unfold lift1Fun; simp [hi0, hi1]
      rw [hg]; unfold lift1Fun
      have h20 : (⟨(g ⟨i.val - 2, by omega⟩).val + 2, by omega⟩ : Fin (n + 2)).val ≠ 0 := by simp
      have h21 : (⟨(g ⟨i.val - 2, by omega⟩).val + 2, by omega⟩ : Fin (n + 2)).val ≠ 1 := by simp
      simp only [h20, h21, ↓reduceDIte]
      have hidx : (⟨(⟨(g ⟨i.val - 2, by omega⟩).val + 2, by omega⟩ : Fin (n + 2)).val - 2, by omega⟩ : Fin n) =
          g ⟨i.val - 2, by omega⟩ := Fin.ext (by simp)
      have hf : (f ⟨(⟨(g ⟨i.val - 2, by omega⟩).val + 2, by omega⟩ : Fin (n + 2)).val - 2, by omega⟩).val =
          (f (g ⟨i.val - 2, by omega⟩)).val := congrArg (fun x => (f x).val) hidx
      rw [hfg] at hf
      ext; change (f _).val + 2 = i.val; rw [hf]; dsimp; omega

def lift1 {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 2)) where
  toFun := lift1Fun τ
  invFun := lift1Fun τ.symm
  left_inv := lift1Fun_comp τ.symm τ τ.symm_apply_apply
  right_inv := lift1Fun_comp τ τ.symm τ.apply_symm_apply

lemma lift0_near {n : ℕ} {τ : Equiv.Perm (Fin (n + 1))} (hτ : NearPerm (n + 1) τ) :
    NearPerm (n + 2) (lift0 τ) := by
  intro i
  change Nat.dist (lift0Fun τ i).val i.val ≤ 1
  unfold lift0Fun
  by_cases hi : i.val = 0
  · simp [hi, Nat.dist]
  · simp only [hi, ↓reduceDIte]
    have h := hτ ⟨i.val - 1, by omega⟩
    dsimp at h ⊢
    have hd : Nat.dist ((τ ⟨i.val - 1, by omega⟩).val + 1) i.val =
        Nat.dist (τ ⟨i.val - 1, by omega⟩).val (i.val - 1) := by
      unfold Nat.dist; omega
    rw [hd]; exact h

lemma lift1_near {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : NearPerm n τ) :
    NearPerm (n + 2) (lift1 τ) := by
  intro i
  change Nat.dist (lift1Fun τ i).val i.val ≤ 1
  unfold lift1Fun
  by_cases hi0 : i.val = 0
  · simp [hi0, Nat.dist]
  · by_cases hi1 : i.val = 1
    · simp [hi1, Nat.dist]
    · simp only [hi0, hi1, ↓reduceDIte]
      have h := hτ ⟨i.val - 2, by omega⟩
      dsimp at h ⊢
      have hd : Nat.dist ((τ ⟨i.val - 2, by omega⟩).val + 2) i.val =
          Nat.dist (τ ⟨i.val - 2, by omega⟩).val (i.val - 2) := by
        unfold Nat.dist; omega
      rw [hd]; exact h

lemma nearPerm_two_step (n : ℕ) :
    (Finset.univ.filter (NearPerm (n + 2))).card =
      (Finset.univ.filter (NearPerm (n + 1))).card + (Finset.univ.filter (NearPerm n)).card := by
  classical
  let A := Finset.univ.filter (NearPerm (n + 2))
  let A0 := A.filter (fun σ => σ 0 = 0)
  let A1 := A.filter (fun σ => σ 0 = ⟨1, by omega⟩)
  have hpart : A = A0 ∪ A1 := by
    ext σ
    simp only [A, A0, A1, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have h0 := h 0
      simp only [Fin.val_zero, Nat.dist] at h0
      have hv : (σ 0).val = 0 ∨ (σ 0).val = 1 := by omega
      rcases hv with hv | hv
      · left; exact ⟨h, Fin.ext hv⟩
      · right; exact ⟨h, Fin.ext hv⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_filter]
    intro σ _ h0 h1
    have h01 : (0 : Fin (n + 2)) = ⟨1, by omega⟩ := h0.symm.trans h1
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega
  change A.card = _
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hc0 : A0.card = (Finset.univ.filter (NearPerm (n + 1))).card := by
    symm
    apply Finset.card_bij (fun τ _ => lift0 τ)
    · intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ
      simp only [A0, A, mem_filter, mem_univ, true_and]
      refine ⟨lift0_near hτ, ?_⟩
      change lift0Fun τ 0 = 0
      simp [lift0Fun]
    · intro τ₁ _ τ₂ _ h
      ext i
      have hv := congrArg (fun f : Equiv.Perm (Fin (n + 2)) => (f ⟨i.val + 1, by omega⟩).val) h
      change (lift0Fun τ₁ ⟨i.val + 1, by omega⟩).val = (lift0Fun τ₂ ⟨i.val + 1, by omega⟩).val at hv
      simp only [lift0Fun, show i.val + 1 ≠ 0 by omega, ↓reduceDIte] at hv
      have hi : (⟨i.val + 1 - 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp)
      change (τ₁ ⟨i.val + 1 - 1, by omega⟩).val + 1 = (τ₂ ⟨i.val + 1 - 1, by omega⟩).val + 1 at hv
      rw [hi] at hv; omega
    · intro σ hσ
      simp only [A0, A, mem_filter, mem_univ, true_and] at hσ
      rcases hσ with ⟨hnear, h0⟩
      let τFun : Fin (n + 1) → Fin (n + 1) := fun i =>
        ⟨(σ ⟨i.val + 1, by omega⟩).val - 1, by
          have := (σ ⟨i.val + 1, by omega⟩).isLt
          have hne : σ ⟨i.val + 1, by omega⟩ ≠ 0 := fun heq => by
            have hv : i.val + 1 = 0 := congrArg Fin.val (σ.injective (heq.trans h0.symm))
            omega
          have hpos : 0 < (σ ⟨i.val + 1, by omega⟩).val := Fin.pos_of_ne_zero hne
          omega⟩
      have hτInj : Function.Injective τFun := by
        intro i j hij
        have hne1 : 0 < (σ ⟨i.val + 1, by omega⟩).val := Fin.pos_of_ne_zero (fun heq => by
          have hv : i.val + 1 = 0 := congrArg Fin.val (σ.injective (heq.trans h0.symm)); omega)
        have hne2 : 0 < (σ ⟨j.val + 1, by omega⟩).val := Fin.pos_of_ne_zero (fun heq => by
          have hv : j.val + 1 = 0 := congrArg Fin.val (σ.injective (heq.trans h0.symm)); omega)
        have hv : (τFun i).val = (τFun j).val := congrArg Fin.val hij
        change (σ ⟨i.val + 1, by omega⟩).val - 1 = (σ ⟨j.val + 1, by omega⟩).val - 1 at hv
        have heq : σ ⟨i.val + 1, by omega⟩ = σ ⟨j.val + 1, by omega⟩ := Fin.ext (by omega)
        have hv2 : i.val + 1 = j.val + 1 := congrArg Fin.val (σ.injective heq)
        exact Fin.ext (by omega)
      let τ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective τFun ((Finite.injective_iff_bijective).1 hτInj)
      refine ⟨τ, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        intro i
        have h1 := hnear ⟨i.val + 1, by omega⟩
        change Nat.dist (τFun i).val i.val ≤ 1
        dsimp [τFun]; simp only at h1 ⊢
        have hd : Nat.dist ((σ ⟨i.val + 1, by omega⟩).val - 1) i.val =
            Nat.dist (σ ⟨i.val + 1, by omega⟩).val (i.val + 1) := by
          have hne : σ ⟨i.val + 1, by omega⟩ ≠ 0 := fun heq => by
            have hv : i.val + 1 = 0 := congrArg Fin.val (σ.injective (heq.trans h0.symm)); omega
          have hpos : 0 < (σ ⟨i.val + 1, by omega⟩).val := Fin.pos_of_ne_zero hne
          unfold Nat.dist; omega
        rw [hd]; exact h1
      · ext i
        change (lift0Fun τ i).val = (σ i).val
        unfold lift0Fun
        by_cases hi : i.val = 0
        · have hi0 : i = 0 := Fin.ext hi; subst hi0; simp [h0]
        · simp only [hi, ↓reduceDIte]
          change (τFun ⟨i.val - 1, by omega⟩).val + 1 = (σ i).val
          dsimp [τFun]
          have hne : σ i ≠ 0 := fun heq => by
            have hv : i.val = 0 := congrArg Fin.val (σ.injective (heq.trans h0.symm)); exact hi hv
          have hpos : 0 < (σ i).val := Fin.pos_of_ne_zero hne
          have hidx : (⟨(⟨i.val - 1, by omega⟩ : Fin (n + 1)).val + 1, by omega⟩ : Fin (n + 2)) = i :=
            Fin.ext (by simp; omega)
          have hσeq : (σ ⟨(⟨i.val - 1, by omega⟩ : Fin (n + 1)).val + 1, by omega⟩).val = (σ i).val :=
            congrArg (fun k => (σ k).val) hidx
          rw [hσeq]; omega
  have hc1 : A1.card = (Finset.univ.filter (NearPerm n)).card := by
    symm
    apply Finset.card_bij (fun τ _ => lift1 τ)
    · intro τ hτ
      simp only [mem_filter, mem_univ, true_and] at hτ
      simp only [A1, A, mem_filter, mem_univ, true_and]
      refine ⟨lift1_near hτ, ?_⟩
      change lift1Fun τ 0 = ⟨1, by omega⟩
      simp [lift1Fun]
    · intro τ₁ _ τ₂ _ h
      ext i
      have hv := congrArg (fun f : Equiv.Perm (Fin (n + 2)) => (f ⟨i.val + 2, by omega⟩).val) h
      change (lift1Fun τ₁ ⟨i.val + 2, by omega⟩).val = (lift1Fun τ₂ ⟨i.val + 2, by omega⟩).val at hv
      simp only [lift1Fun, show i.val + 2 ≠ 0 by omega, show i.val + 2 ≠ 1 by omega, ↓reduceDIte] at hv
      have hi : (⟨i.val + 2 - 2, by omega⟩ : Fin n) = i := Fin.ext (by simp)
      change (τ₁ ⟨i.val + 2 - 2, by omega⟩).val + 2 = (τ₂ ⟨i.val + 2 - 2, by omega⟩).val + 2 at hv
      rw [hi] at hv; omega
    · intro σ hσ
      simp only [A1, A, mem_filter, mem_univ, true_and] at hσ
      rcases hσ with ⟨hnear, h0⟩
      have h1 : σ ⟨1, by omega⟩ = 0 := by
        let j := σ.symm 0
        have hj : σ j = 0 := σ.apply_symm_apply 0
        have hd := hnear j
        rw [hj] at hd
        simp only [Fin.val_zero, Nat.dist] at hd
        have hjle : j.val ≤ 1 := by omega
        have hj0 : j ≠ 0 := by
          intro hjeq
          rw [hjeq, h0] at hj
          have hv : (1 : ℕ) = 0 := by simpa using congrArg Fin.val hj
          omega
        have hj1 : j = ⟨1, by omega⟩ := Fin.ext (by
          have : j.val ≠ 0 := fun hv => hj0 (Fin.ext hv)
          change j.val = 1; omega)
        rw [← hj1, hj]
      let τFun : Fin n → Fin n := fun i =>
        ⟨(σ ⟨i.val + 2, by omega⟩).val - 2, by
          have := (σ ⟨i.val + 2, by omega⟩).isLt
          have hne0 : σ ⟨i.val + 2, by omega⟩ ≠ 0 := fun heq => by
            have hv : i.val + 2 = 1 := congrArg Fin.val (σ.injective (heq.trans h1.symm)); omega
          have hne1 : σ ⟨i.val + 2, by omega⟩ ≠ ⟨1, by omega⟩ := fun heq => by
            have hv : i.val + 2 = 0 := congrArg Fin.val (σ.injective (heq.trans h0.symm)); omega
          have hv0 : (σ ⟨i.val + 2, by omega⟩).val ≠ 0 := fun hv => hne0 (Fin.ext hv)
          have hv1 : (σ ⟨i.val + 2, by omega⟩).val ≠ 1 := fun hv => hne1 (Fin.ext hv)
          omega⟩
      have hτInj : Function.Injective τFun := by
        intro i j hij
        have hge : ∀ k : Fin n, 2 ≤ (σ ⟨k.val + 2, by omega⟩).val := fun k => by
          have hne0 : σ ⟨k.val + 2, by omega⟩ ≠ 0 := fun heq => by
            have hv : k.val + 2 = 1 := congrArg Fin.val (σ.injective (heq.trans h1.symm)); omega
          have hne1 : σ ⟨k.val + 2, by omega⟩ ≠ ⟨1, by omega⟩ := fun heq => by
            have hv : k.val + 2 = 0 := congrArg Fin.val (σ.injective (heq.trans h0.symm)); omega
          have hv0 : (σ ⟨k.val + 2, by omega⟩).val ≠ 0 := fun hv => hne0 (Fin.ext hv)
          have hv1 : (σ ⟨k.val + 2, by omega⟩).val ≠ 1 := fun hv => hne1 (Fin.ext hv)
          omega
        have hv : (τFun i).val = (τFun j).val := congrArg Fin.val hij
        change (σ ⟨i.val + 2, by omega⟩).val - 2 = (σ ⟨j.val + 2, by omega⟩).val - 2 at hv
        have heq : σ ⟨i.val + 2, by omega⟩ = σ ⟨j.val + 2, by omega⟩ := Fin.ext (by
          have := hge i; have := hge j; omega)
        have hv2 : i.val + 2 = j.val + 2 := congrArg Fin.val (σ.injective heq)
        exact Fin.ext (by omega)
      let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun ((Finite.injective_iff_bijective).1 hτInj)
      refine ⟨τ, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        intro i
        have h2 := hnear ⟨i.val + 2, by omega⟩
        change Nat.dist (τFun i).val i.val ≤ 1
        dsimp [τFun]; simp only at h2 ⊢
        have hd : Nat.dist ((σ ⟨i.val + 2, by omega⟩).val - 2) i.val =
            Nat.dist (σ ⟨i.val + 2, by omega⟩).val (i.val + 2) := by
          have hne0 : σ ⟨i.val + 2, by omega⟩ ≠ 0 := fun heq => by
            have hv : i.val + 2 = 1 := congrArg Fin.val (σ.injective (heq.trans h1.symm)); omega
          have hne1 : σ ⟨i.val + 2, by omega⟩ ≠ ⟨1, by omega⟩ := fun heq => by
            have hv : i.val + 2 = 0 := congrArg Fin.val (σ.injective (heq.trans h0.symm)); omega
          have hv0 : (σ ⟨i.val + 2, by omega⟩).val ≠ 0 := fun hv => hne0 (Fin.ext hv)
          have hv1 : (σ ⟨i.val + 2, by omega⟩).val ≠ 1 := fun hv => hne1 (Fin.ext hv)
          unfold Nat.dist; omega
        rw [hd]; exact h2
      · ext i
        change (lift1Fun τ i).val = (σ i).val
        unfold lift1Fun
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0; subst this; simp [h0]
        · by_cases hi1 : i.val = 1
          · have hi1' : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi1', h1]; simp
          · simp only [hi0, hi1, ↓reduceDIte]
            change (τFun ⟨i.val - 2, by omega⟩).val + 2 = (σ i).val
            dsimp [τFun]
            have hne0 : σ i ≠ 0 := fun heq => by
              have hv : i.val = 1 := congrArg Fin.val (σ.injective (heq.trans h1.symm)); exact hi1 hv
            have hne1 : σ i ≠ ⟨1, by omega⟩ := fun heq => by
              have hv : i.val = 0 := congrArg Fin.val (σ.injective (heq.trans h0.symm)); exact hi0 hv
            have hv0 : (σ i).val ≠ 0 := fun hv => hne0 (Fin.ext hv)
            have hv1 : (σ i).val ≠ 1 := fun hv => hne1 (Fin.ext hv)
            have hidx : (⟨(⟨i.val - 2, by omega⟩ : Fin n).val + 2, by omega⟩ : Fin (n + 2)) = i :=
              Fin.ext (by simp; omega)
            have hσeq : (σ ⟨(⟨i.val - 2, by omega⟩ : Fin n).val + 2, by omega⟩).val = (σ i).val :=
              congrArg (fun k => (σ k).val) hidx
            rw [hσeq]; omega
  omega

theorem card_nearPerm (n : ℕ) :
    (Finset.univ.filter (NearPerm n)).card = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · rw [Nat.fib_one]
      have : Finset.univ.filter (NearPerm 0) = {1} := by
        ext σ; simp [NearPerm, Subsingleton.elim σ 1]
      rw [this, Finset.card_singleton]
    · rw [Nat.fib_two]
      have : Finset.univ.filter (NearPerm 1) = {1} := by
        ext σ; simp [NearPerm, Subsingleton.elim σ 1]
      rw [this, Finset.card_singleton]
    · rw [nearPerm_two_step, ih (n + 1) (by omega), ih n (by omega)]
      have hfib : Nat.fib (n + 2 + 1) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
        rw [show n + 2 + 1 = (n + 1) + 2 by rfl, Nat.fib_add_two]
      rw [hfib, show n + 1 + 1 = n + 2 by rfl]
      omega

def NearWord {p : ℕ} (x y : Fin p → Fin p) : Prop :=
  ∃ σ : Equiv.Perm (Fin p), NearPerm p σ ∧ ∀ i : Fin p, y i = x (σ i)

theorem card_nearWord {p : ℕ} (x : Fin p → Fin p) (hx : Function.Surjective x) :
    ∀ B : Finset (Fin p → Fin p), (∀ y, y ∈ B ↔ NearWord x y) → B.card = Nat.fib (p + 1) := by
  classical
  intro B hB
  have hbij : Function.Bijective x := (Finite.surjective_iff_bijective).1 hx
  rw [← card_nearPerm p]
  symm
  apply Finset.card_bij (fun σ _ i => x (σ i))
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    exact (hB _).2 ⟨σ, hσ, fun _ => rfl⟩
  · intro σ₁ _ σ₂ _ h
    ext i
    have hfun : x (σ₁ i) = x (σ₂ i) := congrFun h i
    exact congrArg Fin.val (hbij.1 hfun)
  · intro y hy
    obtain ⟨σ, hσ, hy⟩ := (hB y).1 hy
    refine ⟨σ, by simp only [mem_filter, mem_univ, true_and]; exact hσ, ?_⟩
    funext i; exact (hy i).symm

def stepNear {p : ℕ} (x : Fin p → Fin p) (i : ℕ) (s : Fin 3) (c : Fin p) : Fin 3 :=
  if s = 0 then
    if hi : i < p then
      if c = x ⟨i, hi⟩ then 0
      else if hi1 : i + 1 < p then
        if c = x ⟨i + 1, hi1⟩ then 1 else 2
      else 2
    else 2
  else if s = 1 then
    if hi : 0 < i ∧ i < p then
      if c = x ⟨i - 1, by omega⟩ then 0 else 2
    else 2
  else 2

def NearPrefix {p : ℕ} (f : Fin p → Fin p) (m : ℕ) : Prop :=
  (∀ j : Fin p, j.val < m → (f j).val < m ∧ Nat.dist (f j).val j.val ≤ 1) ∧
  (∀ j₁ j₂ : Fin p, j₁.val < m → j₂.val < m → f j₁ = f j₂ → j₁ = j₂)

lemma nearPrefix_zero {p : ℕ} (f : Fin p → Fin p) : NearPrefix f 0 :=
  ⟨fun _ hj => by omega, fun _ _ hj => by omega⟩

lemma nearPrefix_succ_of_eq {p : ℕ} {f : Fin p → Fin p} {m : ℕ} (hm : m < p)
    (h : NearPrefix f m) (hfm : f ⟨m, hm⟩ = ⟨m, hm⟩) : NearPrefix f (m + 1) := by
  refine ⟨fun j hj => ?_, fun j₁ j₂ h₁ h₂ heq => ?_⟩
  · by_cases hjm : j.val < m
    · exact ⟨(h.1 j hjm).1.trans (Nat.lt_succ_self m), (h.1 j hjm).2⟩
    · have hjeq : j = ⟨m, hm⟩ := Fin.ext (by change j.val = m; omega)
      rw [hjeq, hfm]
      change m < m + 1 ∧ Nat.dist m m ≤ 1
      simp only [Nat.dist]; omega
  · by_cases h1m : j₁.val < m <;> by_cases h2m : j₂.val < m
    · exact h.2 j₁ j₂ h1m h2m heq
    · have hj2 : j₂ = ⟨m, hm⟩ := Fin.ext (by change j₂.val = m; omega)
      rw [hj2, hfm] at heq
      have := (h.1 j₁ h1m).1
      have hval : (f j₁).val = m := congrArg Fin.val heq
      omega
    · have hj1 : j₁ = ⟨m, hm⟩ := Fin.ext (by change j₁.val = m; omega)
      rw [hj1, hfm] at heq
      have := (h.1 j₂ h2m).1
      have hval : m = (f j₂).val := congrArg Fin.val heq
      omega
    · exact Fin.ext (by omega)

lemma nearPrefix_succ_swap {p : ℕ} {f : Fin p → Fin p} {m : ℕ} (hm0 : 0 < m) (hm : m < p)
    (h : NearPrefix f (m - 1)) (hf1 : f ⟨m - 1, by omega⟩ = ⟨m, hm⟩)
    (hf2 : f ⟨m, hm⟩ = ⟨m - 1, by omega⟩) : NearPrefix f (m + 1) := by
  refine ⟨fun j hj => ?_, fun j₁ j₂ h₁ h₂ heq => ?_⟩
  · by_cases hj0 : j.val < m - 1
    · exact ⟨by have := (h.1 j hj0).1; omega, (h.1 j hj0).2⟩
    · by_cases hj1 : j.val = m - 1
      · have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by change j.val = m - 1; exact hj1)
        rw [hjeq, hf1]
        dsimp only; unfold Nat.dist; omega
      · have hjeq : j = ⟨m, hm⟩ := Fin.ext (by change j.val = m; omega)
        rw [hjeq, hf2]
        dsimp only; unfold Nat.dist; omega
  · have lt_cases : ∀ a : Fin p, a.val < m + 1 → a.val < m - 1 ∨ a = ⟨m - 1, by omega⟩ ∨ a = ⟨m, hm⟩ := by
      intro a ha
      by_cases ha1 : a.val < m - 1
      · exact Or.inl ha1
      · by_cases ha2 : a.val = m - 1
        · exact Or.inr (Or.inl (Fin.ext (by change a.val = m - 1; exact ha2)))
        · exact Or.inr (Or.inr (Fin.ext (by change a.val = m; omega)))
    rcases lt_cases j₁ h₁ with c1 | hj1 | hj1 <;> rcases lt_cases j₂ h₂ with c2 | hj2 | hj2
    · exact h.2 j₁ j₂ c1 c2 heq
    · rw [hj2, hf1] at heq; have := (h.1 j₁ c1).1; have hval : (f j₁).val = m := congrArg Fin.val heq
      omega
    · rw [hj2, hf2] at heq; have := (h.1 j₁ c1).1; have hval : (f j₁).val = m - 1 := congrArg Fin.val heq
      omega
    · rw [hj1, hf1] at heq; have := (h.1 j₂ c2).1; have hval : m = (f j₂).val := congrArg Fin.val heq
      omega
    · exact hj1.trans hj2.symm
    · rw [hj1, hj2, hf1, hf2] at heq; have hval : m = m - 1 := congrArg Fin.val heq
      omega
    · rw [hj1, hf2] at heq; have := (h.1 j₂ c2).1; have hval : m - 1 = (f j₂).val := congrArg Fin.val heq
      omega
    · rw [hj1, hj2, hf1, hf2] at heq; have hval : m - 1 = m := congrArg Fin.val heq
      omega
    · exact hj1.trans hj2.symm

lemma nearPrefix_succ_inv {p : ℕ} {f : Fin p → Fin p} {m : ℕ} (hm : m < p)
    (h : NearPrefix f (m + 1)) :
    (NearPrefix f m ∧ f ⟨m, hm⟩ = ⟨m, hm⟩) ∨
    (0 < m ∧ NearPrefix f (m - 1) ∧ f ⟨m - 1, by omega⟩ = ⟨m, hm⟩ ∧ f ⟨m, hm⟩ = ⟨m - 1, by omega⟩) := by
  have hm_lt : (f ⟨m, hm⟩).val < m + 1 := (h.1 ⟨m, hm⟩ (Nat.lt_succ_self m)).1
  have hm_dist : Nat.dist (f ⟨m, hm⟩).val m ≤ 1 := (h.1 ⟨m, hm⟩ (Nat.lt_succ_self m)).2
  by_cases hfm : (f ⟨m, hm⟩).val = m
  · left
    refine ⟨⟨fun j hj => ⟨?_, (h.1 j (hj.trans (Nat.lt_succ_self m))).2⟩,
      fun j₁ j₂ h₁ h₂ => h.2 j₁ j₂ (h₁.trans (Nat.lt_succ_self m)) (h₂.trans (Nat.lt_succ_self m))⟩,
      Fin.ext hfm⟩
    have hjlt := (h.1 j (hj.trans (Nat.lt_succ_self m))).1
    have hjne : f j ≠ f ⟨m, hm⟩ := fun heq => by
      have hval : j.val = m := congrArg Fin.val (h.2 j ⟨m, hm⟩ (hj.trans (Nat.lt_succ_self m)) (Nat.lt_succ_self m) heq)
      omega
    have : (f j).val ≠ m := fun hv => hjne (Fin.ext (hv.trans hfm.symm))
    omega
  · right
    have hm0 : 0 < m := by
      have : (f ⟨m, hm⟩).val < m := by omega
      omega
    have hfm1 : f ⟨m, hm⟩ = ⟨m - 1, by omega⟩ := by
      apply Fin.ext
      change (f ⟨m, hm⟩).val = m - 1
      unfold Nat.dist at hm_dist
      omega
    have hpre : NearPrefix f (m - 1) := by
      refine ⟨fun j hj => ⟨?_, (h.1 j (by omega)).2⟩, fun j₁ j₂ h₁ h₂ => h.2 j₁ j₂ (by omega) (by omega)⟩
      have hjd := (h.1 j (by omega)).2
      have hne : f j ≠ f ⟨m, hm⟩ := fun heq => by
        have hval : j.val = m := congrArg Fin.val (h.2 j ⟨m, hm⟩ (by omega) (Nat.lt_succ_self m) heq)
        omega
      rw [hfm1] at hne
      have hvne : (f j).val ≠ m - 1 := fun hv => hne (Fin.ext hv)
      unfold Nat.dist at hjd
      omega
    have hf_prev_lt : (f ⟨m - 1, by omega⟩).val < m + 1 := (h.1 ⟨m - 1, by omega⟩ (by omega)).1
    have hf_prev_ne1 : f ⟨m - 1, by omega⟩ ≠ f ⟨m, hm⟩ := fun heq => by
      have hval : m - 1 = m := congrArg Fin.val (h.2 ⟨m - 1, by omega⟩ ⟨m, hm⟩ (by omega) (Nat.lt_succ_self m) heq)
      omega
    have hf_prev_not_small : ¬ (f ⟨m - 1, by omega⟩).val < m - 1 := by
      intro hlt
      let S : Finset (Fin p) := Finset.univ.filter (fun j : Fin p => j.val < m)
      let T : Finset (Fin p) := Finset.univ.filter (fun k : Fin p => k.val < m - 1)
      have hcardS : S.card = m := by
        have : S = (Finset.range m).attach.map ⟨fun x => ⟨x.1, by have := x.2; simp only [mem_range] at this; omega⟩,
            fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext j; simp only [S, mem_filter, mem_univ, true_and, mem_map, mem_attach]
          constructor
          · intro hj; exact ⟨⟨j.val, mem_range.2 hj⟩, Fin.ext rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; exact mem_range.1 hv
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      have hcardT : T.card = m - 1 := by
        have : T = (Finset.range (m - 1)).attach.map ⟨fun x => ⟨x.1, by have := x.2; simp only [mem_range] at this; omega⟩,
            fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext j; simp only [T, mem_filter, mem_univ, true_and, mem_map, mem_attach]
          constructor
          · intro hj; exact ⟨⟨j.val, mem_range.2 hj⟩, Fin.ext rfl⟩
          · rintro ⟨⟨v, hv⟩, rfl⟩; exact mem_range.1 hv
        rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]
      have himg : S.image f ⊆ T := by
        intro k hk
        obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 hk
        simp only [S, mem_filter, mem_univ, true_and] at hjS
        simp only [T, mem_filter, mem_univ, true_and]
        by_cases hjm : j.val < m - 1
        · exact (hpre.1 j hjm).1
        · have hje : j = ⟨m - 1, by omega⟩ := Fin.ext (by change j.val = m - 1; omega)
          rw [hje]; exact hlt
      have hle : S.card ≤ T.card := by
        calc S.card = (S.image f).card := (Finset.card_image_of_injOn (fun a ha b hb =>
              h.2 a b (by simp [S] at ha; omega) (by simp [S] at hb; omega))).symm
          _ ≤ T.card := Finset.card_le_card himg
      omega
    have hf_prev_val : f ⟨m - 1, by omega⟩ = ⟨m, hm⟩ := by
      rw [hfm1] at hf_prev_ne1
      have : (f ⟨m - 1, by omega⟩).val ≠ m - 1 := fun hv => hf_prev_ne1 (Fin.ext hv)
      apply Fin.ext; change (f ⟨m - 1, by omega⟩).val = m; omega
    exact ⟨hm0, hpre, hf_prev_val, hfm1⟩

theorem reader_nearWord {p : ℕ} [NeZero p] (x : Fin p → Fin p) (hx : Function.Surjective x) :
    ∃ (start : Fin 3) (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (reject : Fin 3 → Prop),
      ∀ y : Fin p → Fin p, NearWord x y ↔ reject ((List.range p).foldl
        (fun state i => stepAt i state (y (Fin.ofNat p i))) start) := by
  have hbij : Function.Bijective x := (Finite.surjective_iff_bijective).1 hx
  let ex : Equiv.Perm (Fin p) := Equiv.ofBijective x hbij
  refine ⟨0, stepNear x, fun s => s = 0, fun y => ?_⟩
  let f : Fin p → Fin p := fun i => ex.symm (y i)
  have hyf : ∀ i : Fin p, y i = x (f i) := fun i => (ex.apply_symm_apply (y i)).symm
  let run (m : ℕ) : Fin 3 :=
    (List.range m).foldl (fun state i => stepNear x i state (y (Fin.ofNat p i))) 0
  have hrun_succ : ∀ m : ℕ, run (m + 1) = stepNear x m (run m) (y (Fin.ofNat p m)) := fun m => by
    simp [run, List.range_succ, List.foldl_append]
  have hinv : ∀ m ≤ p,
      (run m = 0 ↔ NearPrefix f m) ∧
      (run m = 1 ↔ ∃ hm0 : 0 < m, ∃ hm : m < p,
        NearPrefix f (m - 1) ∧ f ⟨m - 1, by omega⟩ = ⟨m, hm⟩) := by
    intro m hm
    induction m with
    | zero =>
      simp only [run, List.range_zero, List.foldl_nil]
      constructor
      · exact ⟨fun _ => nearPrefix_zero f, fun _ => trivial⟩
      · exact ⟨fun h => absurd h (by decide), fun ⟨hm0, _⟩ => absurd hm0 (Nat.lt_irrefl 0)⟩
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      have hm_lt : m < p := by omega
      have hfm_eq : y (Fin.ofNat p m) = x (f ⟨m, hm_lt⟩) := by
        have : Fin.ofNat p m = ⟨m, hm_lt⟩ := Fin.ext (by
          change m % p = m; exact Nat.mod_eq_of_lt hm_lt)
        rw [this, hyf]
      rw [hrun_succ m, hfm_eq]
      have hstep0 : stepNear x m 0 (x (f ⟨m, hm_lt⟩)) =
          if f ⟨m, hm_lt⟩ = ⟨m, hm_lt⟩ then 0
          else if hm1 : m + 1 < p then
            if f ⟨m, hm_lt⟩ = ⟨m + 1, hm1⟩ then 1 else 2
          else 2 := by
        unfold stepNear
        simp only [↓reduceIte, hm_lt, ↓reduceDIte, hbij.1.eq_iff]
      have hstep1 : stepNear x m 1 (x (f ⟨m, hm_lt⟩)) =
          if hm0 : 0 < m then
            if f ⟨m, hm_lt⟩ = ⟨m - 1, by omega⟩ then 0 else 2
          else 2 := by
        unfold stepNear
        have h10 : (1 : Fin 3) ≠ 0 := by decide
        simp only [h10, ↓reduceIte, hm_lt, and_true, hbij.1.eq_iff]
      have hstep2 : stepNear x m 2 (x (f ⟨m, hm_lt⟩)) = 2 := by
        unfold stepNear
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simp [h20, h21]
      have hfin3 : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := fun s => by
        rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      constructor
      · constructor
        · intro h
          rcases hfin3 (run m) with hst | hst | hst
          · rw [hst, hstep0] at h
            by_cases h1 : f ⟨m, hm_lt⟩ = ⟨m, hm_lt⟩
            · exact nearPrefix_succ_of_eq hm_lt (ih0.1 hst) h1
            · simp only [h1, ↓reduceIte] at h
              by_cases hm1 : m + 1 < p
              · simp only [hm1, ↓reduceDIte] at h
                by_cases h2 : f ⟨m, hm_lt⟩ = ⟨m + 1, hm1⟩ <;> simp [h2] at h
              · simp [hm1] at h
          · rw [hst, hstep1] at h
            by_cases hm0 : 0 < m
            · simp only [hm0, ↓reduceDIte] at h
              by_cases h2 : f ⟨m, hm_lt⟩ = ⟨m - 1, by omega⟩
              · obtain ⟨_, _, hpre, hfp⟩ := ih1.1 hst
                exact nearPrefix_succ_swap hm0 hm_lt hpre hfp h2
              · simp [h2] at h
            · simp [hm0] at h
          · rw [hst, hstep2] at h
            exact absurd h (by decide)
        · intro hnp
          rcases nearPrefix_succ_inv hm_lt hnp with ⟨hnpm, hfm⟩ | ⟨hm0, hpre, hfp, hfm⟩
          · have hs0 := ih0.2 hnpm
            rw [hs0, hstep0, ite_eq_left hfm]
          · have hs1 := ih1.2 ⟨hm0, hm_lt, hpre, hfp⟩
            rw [hs1, hstep1, dite_eq_left hm0, ite_eq_left hfm]
      · constructor
        · intro h
          rcases hfin3 (run m) with hst | hst | hst
          · rw [hst, hstep0] at h
            by_cases h1 : f ⟨m, hm_lt⟩ = ⟨m, hm_lt⟩
            · simp [h1] at h
            · simp only [h1, ↓reduceIte] at h
              by_cases hm1 : m + 1 < p
              · simp only [hm1, ↓reduceDIte] at h
                by_cases h2 : f ⟨m, hm_lt⟩ = ⟨m + 1, hm1⟩
                · exact ⟨by omega, hm1, by simpa using ih0.1 hst, by simpa using h2⟩
                · simp [h2] at h
              · simp [hm1] at h
          · rw [hst, hstep1] at h
            by_cases hm0 : 0 < m
            · simp only [hm0, ↓reduceDIte] at h
              by_cases h2 : f ⟨m, hm_lt⟩ = ⟨m - 1, by omega⟩ <;> simp [h2] at h
            · simp [hm0] at h
          · rw [hst, hstep2] at h
            exact absurd h (by decide)
        · rintro ⟨_, hm1, hnpm, hfm⟩
          have hs0 : run m = 0 := ih0.2 (by simpa using hnpm)
          have hfm' : f ⟨m, hm_lt⟩ = ⟨m + 1, hm1⟩ := by simpa using hfm
          have hne : f ⟨m, hm_lt⟩ ≠ ⟨m, hm_lt⟩ := by
            intro heq
            rw [heq] at hfm'
            have hval : m = m + 1 := congrArg Fin.val hfm'
            omega
          rw [hs0, hstep0, ite_eq_right hne, dite_eq_left hm1, ite_eq_left hfm']
  have hfinal := (hinv p le_rfl).1
  change NearWord x y ↔ run p = 0
  rw [hfinal]
  constructor
  · rintro ⟨σ, hnear, hy⟩
    have hfeq : f = σ := by
      ext i
      exact congrArg Fin.val (hbij.1 ((hyf i).symm.trans (hy i)))
    rw [hfeq]
    exact ⟨fun j _ => ⟨(σ j).isLt, hnear j⟩, fun j₁ j₂ _ _ h => σ.injective h⟩
  · intro hnp
    have hinj : Function.Injective f := fun j₁ j₂ h => hnp.2 j₁ j₂ j₁.isLt j₂.isLt h
    let σ : Equiv.Perm (Fin p) := Equiv.ofBijective f ((Finite.injective_iff_bijective).1 hinj)
    refine ⟨σ, fun i => (hnp.1 i i.isLt).2, fun i => hyf i⟩


def runFrom {p : ℕ} (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (a len : ℕ) (s : Fin 3)
    (w : ℕ → Fin p) : Fin 3 :=
  (List.range' a len).foldl (fun st i => stepAt i st (w i)) s

lemma runFrom_zero {p : ℕ} (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (a : ℕ) (s : Fin 3)
    (w : ℕ → Fin p) : runFrom stepAt a 0 s w = s := rfl

lemma runFrom_one {p : ℕ} (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (a : ℕ) (s : Fin 3)
    (w : ℕ → Fin p) : runFrom stepAt a 1 s w = stepAt a s (w a) := rfl

lemma runFrom_add {p : ℕ} (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (a b c : ℕ) (s : Fin 3)
    (w : ℕ → Fin p) :
    runFrom stepAt a (b + c) s w = runFrom stepAt (a + b) c (runFrom stepAt a b s w) w := by
  unfold runFrom
  have h : List.range' a (b + c) = List.range' a b ++ List.range' (a + b) c := by
    rw [← List.range'_append, one_mul]
  rw [h, List.foldl_append]

lemma runFrom_split {p : ℕ} (stepAt : ℕ → Fin 3 → Fin p → Fin 3) {a b c len : ℕ}
    (hlen : len = b + c) (s : Fin 3) (w : ℕ → Fin p) :
    runFrom stepAt a len s w = runFrom stepAt (a + b) c (runFrom stepAt a b s w) w := by
  subst hlen; exact runFrom_add stepAt a b c s w

lemma runFrom_congr {p : ℕ} (stepAt : ℕ → Fin 3 → Fin p → Fin 3) {a len : ℕ} {s : Fin 3}
    {w₁ w₂ : ℕ → Fin p} (h : ∀ j, a ≤ j → j < a + len → w₁ j = w₂ j) :
    runFrom stepAt a len s w₁ = runFrom stepAt a len s w₂ := by
  induction len generalizing a s with
  | zero => rfl
  | succ len ih =>
    rw [show len + 1 = 1 + len by omega, runFrom_add, runFrom_add, runFrom_one, runFrom_one]
    rw [h a le_rfl (by omega)]
    exact ih (fun j hj1 hj2 => h j (by omega) (by omega))

def extW {p : ℕ} [NeZero p] (x : Fin p → Fin p) (j : ℕ) : Fin p := x (Fin.ofNat p j)

lemma extW_lt {p : ℕ} [NeZero p] (x : Fin p → Fin p) {j : ℕ} (hj : j < p) :
    extW x j = x ⟨j, hj⟩ := by
  unfold extW
  congr 1
  exact Fin.ext (by change j % p = j; exact Nat.mod_eq_of_lt hj)

lemma runFrom_eq_foldl {p : ℕ} [NeZero p] (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (start : Fin 3)
    (x : Fin p → Fin p) :
    runFrom stepAt 0 p start (extW x) =
      (List.range p).foldl (fun state i => stepAt i state (x (Fin.ofNat p i))) start := by
  unfold runFrom extW
  rw [List.range_eq_range']

def runPref {p : ℕ} [NeZero p] (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (start : Fin 3)
    (i : ℕ) (u : Fin i → Fin p) : Fin 3 :=
  runFrom stepAt 0 i start (fun j => if hj : j < i then u ⟨j, hj⟩ else 0)

def glue {p : ℕ} (i : ℕ) (u : Fin i → Fin p) (w : Fin p → Fin p) : Fin p → Fin p :=
  fun j => if hj : j.val < i then u ⟨j.val, hj⟩ else w j

lemma run_glue {p : ℕ} [NeZero p] (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (start : Fin 3)
    {i : ℕ} (hi : i ≤ p) (u : Fin i → Fin p) (w : Fin p → Fin p) :
    runFrom stepAt 0 p start (extW (glue i u w)) =
      runFrom stepAt i (p - i) (runPref stepAt start i u) (extW w) := by
  rw [runFrom_split stepAt (b := i) (c := p - i) (by omega), zero_add]
  have h1 : runFrom stepAt 0 i start (extW (glue i u w)) = runPref stepAt start i u := by
    unfold runPref
    apply runFrom_congr
    intro j _ hj
    have hj' : j < i := by omega
    rw [extW_lt _ (by omega)]
    simp only [glue, hj', ↓reduceDIte]
  rw [h1]
  apply runFrom_congr
  intro j hj1 hj2
  have hjp : j < p := by omega
  rw [extW_lt _ hjp, extW_lt _ hjp]
  simp [glue, show ¬ j < i by omega]

noncomputable def GoodPref {p : ℕ} (B : Finset (Fin p → Fin p)) (i : ℕ) (hi : i ≤ p) :
    Finset (Fin i → Fin p) := by
  classical
  exact Finset.univ.filter (fun u => ∃ x ∈ B, ∀ j : Fin i, x ⟨j.val, by omega⟩ = u j)

def prefImg {p i : ℕ} (u : Fin i → Fin p) : Finset (Fin p) := Finset.univ.image u

def HasSuff {p : ℕ} [NeZero p] (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (reject : Fin 3 → Prop)
    (i : ℕ) (s : Fin 3) : Prop :=
  ∃ w : Fin p → Fin p, reject (runFrom stepAt i (p - i) s (extW w))

noncomputable def Active {p : ℕ} [NeZero p] (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (start : Fin 3)
    (reject : Fin 3 → Prop) (i : ℕ) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter (fun s : Fin 3 =>
    (∃ u : Fin i → Fin p, runPref stepAt start i u = s) ∧ HasSuff stepAt reject i s)

noncomputable def ISet {p : ℕ} (B : Finset (Fin p → Fin p)) (i : ℕ) (hi : i ≤ p) : Finset (Finset (Fin p)) := by
  classical
  exact (GoodPref B i hi).image prefImg

noncomputable def cnt {p : ℕ} (B : Finset (Fin p → Fin p)) (i : ℕ) (hi : i ≤ p) (S : Finset (Fin p)) : ℕ := by
  classical
  exact ((GoodPref B i hi).filter (fun u => prefImg u = S)).card

section ReaderAnalysis

lemma goodPref_inj {p : ℕ} {B : Finset (Fin p → Fin p)}
    (hsurj : ∀ x ∈ B, Function.Surjective x) {i : ℕ} {hi : i ≤ p}
    {u : Fin i → Fin p} (hu : u ∈ GoodPref B i hi) : Function.Injective u := by
  classical
  simp only [GoodPref, mem_filter, mem_univ, true_and] at hu
  obtain ⟨x, hxB, hxu⟩ := hu
  have hxinj : Function.Injective x := ((Finite.surjective_iff_bijective).1 (hsurj x hxB)).1
  intro a b hab
  have ha := hxu a
  have hb := hxu b
  have hxeq : x ⟨a.val, by omega⟩ = x ⟨b.val, by omega⟩ := ha.trans (hab.trans hb.symm)
  have hv : (⟨a.val, by omega⟩ : Fin p).val = (⟨b.val, by omega⟩ : Fin p).val := congrArg Fin.val (hxinj hxeq)
  dsimp at hv
  exact Fin.ext hv

lemma prefImg_card_of_good {p : ℕ} {B : Finset (Fin p → Fin p)}
    (hsurj : ∀ x ∈ B, Function.Surjective x) {i : ℕ} {hi : i ≤ p}
    {u : Fin i → Fin p} (hu : u ∈ GoodPref B i hi) : (prefImg u).card = i := by
  unfold prefImg
  rw [Finset.card_image_of_injective _ (goodPref_inj hsurj hu), Finset.card_fin]

lemma ISet_card_eq {p : ℕ} {B : Finset (Fin p → Fin p)}
    (hsurj : ∀ x ∈ B, Function.Surjective x) {i : ℕ} {hi : i ≤ p}
    {S : Finset (Fin p)} (hS : S ∈ ISet B i hi) : S.card = i := by
  classical
  simp only [ISet, mem_image] at hS
  obtain ⟨u, hu, rfl⟩ := hS
  exact prefImg_card_of_good hsurj hu

lemma goodPref_card_p {p : ℕ} (B : Finset (Fin p → Fin p)) :
    (GoodPref B p le_rfl).card = B.card := by
  classical
  symm
  apply Finset.card_bij (fun x _ => x)
  · intro x hx
    simp only [GoodPref, mem_filter, mem_univ, true_and]
    exact ⟨x, hx, fun _ => rfl⟩
  · intro _ _ _ _ h; exact h
  · intro u hu
    simp only [GoodPref, mem_filter, mem_univ, true_and] at hu
    obtain ⟨x, hx, hxu⟩ := hu
    refine ⟨x, hx, ?_⟩
    funext j; exact hxu j

lemma prefImg_eq_of_runPref {p : ℕ} [NeZero p] {B : Finset (Fin p → Fin p)}
    {start : Fin 3} {stepAt : ℕ → Fin 3 → Fin p → Fin 3} {reject : Fin 3 → Prop}
    (hB : ∀ x : Fin p → Fin p, x ∈ B ↔ reject (runFrom stepAt 0 p start (extW x)))
    (hsurj : ∀ x ∈ B, Function.Surjective x)
    {i : ℕ} (hi : i ≤ p) {u₁ u₂ : Fin i → Fin p} {s : Fin 3}
    (h₁ : runPref stepAt start i u₁ = s) (h₂ : runPref stepAt start i u₂ = s)
    (hs : HasSuff stepAt reject i s) :
    prefImg u₁ = prefImg u₂ := by
  obtain ⟨w, hw⟩ := hs
  have hx₁ : glue i u₁ w ∈ B := by
    rw [hB, run_glue stepAt start hi, h₁]
    exact hw
  have hx₂ : glue i u₂ w ∈ B := by
    rw [hB, run_glue stepAt start hi, h₂]
    exact hw
  have hb₁ := (Finite.surjective_iff_bijective).1 (hsurj _ hx₁)
  have hb₂ := (Finite.surjective_iff_bijective).1 (hsurj _ hx₂)
  have mem_iff : ∀ (u : Fin i → Fin p) (hb : Function.Bijective (glue i u w)) (c : Fin p),
      c ∈ prefImg u ↔ ¬ ∃ j : Fin p, i ≤ j.val ∧ w j = c := by
    intro u hb c
    unfold prefImg
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩ ⟨j, hj, hwj⟩
      have hge : glue i u w ⟨a.val, by omega⟩ = glue i u w j := by
        simp only [glue, a.isLt, ↓reduceDIte, show ¬ j.val < i by omega, hwj]
      have hv := congrArg Fin.val (hb.1 hge)
      dsimp at hv
      have := a.isLt
      omega
    · intro hno
      obtain ⟨j, hjc⟩ := hb.2 c
      by_cases hji : j.val < i
      · refine ⟨⟨j.val, hji⟩, ?_⟩
        simpa [glue, hji] using hjc
      · exfalso
        apply hno
        refine ⟨j, by omega, ?_⟩
        simpa [glue, hji] using hjc
  ext c
  rw [mem_iff u₁ hb₁ c, mem_iff u₂ hb₂ c]

lemma goodPref_active {p : ℕ} [NeZero p] {B : Finset (Fin p → Fin p)}
    {start : Fin 3} {stepAt : ℕ → Fin 3 → Fin p → Fin 3} {reject : Fin 3 → Prop}
    (hB : ∀ x : Fin p → Fin p, x ∈ B ↔ reject (runFrom stepAt 0 p start (extW x)))
    {i : ℕ} {hi : i ≤ p} {u : Fin i → Fin p} (hu : u ∈ GoodPref B i hi) :
    runPref stepAt start i u ∈ Active stepAt start reject i := by
  classical
  simp only [GoodPref, mem_filter, mem_univ, true_and] at hu
  obtain ⟨x, hxB, hxu⟩ := hu
  simp only [Active, mem_filter, mem_univ, true_and]
  refine ⟨⟨u, rfl⟩, x, ?_⟩
  have hxeq : glue i u x = x := by
    ext j
    by_cases hj : j.val < i
    · simp only [glue, hj, ↓reduceDIte]; exact congrArg Fin.val ((hxu ⟨j.val, hj⟩).symm.trans (congrArg x (Fin.ext rfl)))
    · simp only [glue, hj, ↓reduceDIte]
  rw [← run_glue stepAt start hi u x, hxeq]
  exact (hB x).1 hxB

lemma ISet_card_le_active {p : ℕ} [NeZero p] {B : Finset (Fin p → Fin p)}
    {start : Fin 3} {stepAt : ℕ → Fin 3 → Fin p → Fin 3} {reject : Fin 3 → Prop}
    (hB : ∀ x : Fin p → Fin p, x ∈ B ↔ reject (runFrom stepAt 0 p start (extW x)))
    (hsurj : ∀ x ∈ B, Function.Surjective x)
    {i : ℕ} (hi : i ≤ p) : (ISet B i hi).card ≤ (Active stepAt start reject i).card := by
  classical
  let mapS : Fin 3 → Finset (Fin p) := fun s =>
    if h : ∃ u ∈ GoodPref B i hi, runPref stepAt start i u = s then prefImg (Classical.choose h) else ∅
  have hsub : ISet B i hi ⊆ (Active stepAt start reject i).image mapS := by
    intro S hS
    simp only [ISet, mem_image] at hS
    obtain ⟨u, hu, rfl⟩ := hS
    have hact := goodPref_active hB hu
    refine mem_image.2 ⟨runPref stepAt start i u, hact, ?_⟩
    have hex : ∃ v ∈ GoodPref B i hi, runPref stepAt start i v = runPref stepAt start i u :=
      ⟨u, hu, rfl⟩
    dsimp [mapS]
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    simp only [Active, mem_filter, mem_univ, true_and] at hact
    exact prefImg_eq_of_runPref hB hsurj hi hspec.2 rfl hact.2
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma ISet_card_le_two {p : ℕ} [NeZero p] (hp : 2 ≤ p) (hp3 : p ≠ 3)
    {B : Finset (Fin p → Fin p)}
    {start : Fin 3} {stepAt : ℕ → Fin 3 → Fin p → Fin 3} {reject : Fin 3 → Prop}
    (hB : ∀ x : Fin p → Fin p, x ∈ B ↔ reject (runFrom stepAt 0 p start (extW x)))
    (hsurj : ∀ x ∈ B, Function.Surjective x)
    (hBne : B.Nonempty) {i : ℕ} (hi1 : 1 ≤ i) (hip : i < p) :
    (ISet B i (le_of_lt hip)).card ≤ 2 := by
  classical
  by_cases hi_eq : i = 1
  · subst hi_eq
    by_cases hp2 : p = 2
    · have hsub : ISet B 1 (le_of_lt hip) ⊆ Finset.univ.image (fun a : Fin p => ({a} : Finset (Fin p))) := by
        intro S hS
        have hScard := ISet_card_eq hsurj hS
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hScard
        rw [ha]
        exact mem_image.2 ⟨a, mem_univ a, rfl⟩
      calc (ISet B 1 (le_of_lt hip)).card
          ≤ (Finset.univ.image (fun a : Fin p => ({a} : Finset (Fin p)))).card := Finset.card_le_card hsub
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = p := Finset.card_fin p
        _ = 2 := hp2
    · have hp4 : 4 ≤ p := by omega
      have hact_le : (Active stepAt start reject 1).card ≤ 2 := by
        by_contra hnot
        have h3 : (Active stepAt start reject 1).card = 3 := by
          have : (Active stepAt start reject 1).card ≤ 3 :=
            (Finset.card_le_univ _).trans_eq (Finset.card_fin 3)
          omega
        have hall : Active stepAt start reject 1 = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [h3]; rfl)
        have hlt_card : Fintype.card (Fin 3) < Fintype.card (Fin p) := by
          rw [Fintype.card_fin, Fintype.card_fin]; omega
        obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun c : Fin p => stepAt 0 start c) hlt_card
        let s := stepAt 0 start a
        have hs : s ∈ Active stepAt start reject 1 := by rw [hall]; exact mem_univ s
        simp only [Active, mem_filter, mem_univ, true_and] at hs
        obtain ⟨w, hw⟩ := hs.2
        let ua : Fin 1 → Fin p := fun _ => a
        let ub : Fin 1 → Fin p := fun _ => b
        have hrun_a : runPref stepAt start 1 ua = s := by
          unfold runPref; rw [runFrom_one]; rfl
        have hrun_b : runPref stepAt start 1 ub = s := by
          unfold runPref; rw [runFrom_one]; exact heq.symm
        have hxa : glue 1 ua w ∈ B := by rw [hB, run_glue stepAt start (by omega), hrun_a]; exact hw
        have hxb : glue 1 ub w ∈ B := by rw [hB, run_glue stepAt start (by omega), hrun_b]; exact hw
        have hba := (Finite.surjective_iff_bijective).1 (hsurj _ hxa)
        have hbb := (Finite.surjective_iff_bijective).1 (hsurj _ hxb)
        have h0 : a = b := by
          obtain ⟨j, hj⟩ := hbb.2 a
          by_cases hj0 : j.val = 0
          · have : j = 0 := Fin.ext hj0
            subst this
            simp only [glue, Fin.val_zero, show (0 : ℕ) < 1 by omega, ↓reduceDIte] at hj
            exact hj.symm
          · exfalso
            have hcol : glue 1 ua w 0 = glue 1 ua w j := by
              have hwj : w j = a := by simpa [glue, show ¬ j.val < 1 by omega] using hj
              simp only [glue, Fin.val_zero, show (0 : ℕ) < 1 by omega, ↓reduceDIte,
                show ¬ j.val < 1 by omega]
              exact hwj.symm
            have := congrArg Fin.val (hba.1 hcol)
            simp only [Fin.val_zero] at this
            exact hj0 this.symm
        exact hab h0
      exact (ISet_card_le_active hB hsurj (le_of_lt hip)).trans hact_le
  · have hi2 : 2 ≤ i := by omega
    obtain ⟨x, hxB⟩ := hBne
    let u : Fin (i - 1) → Fin p := fun j => x ⟨j.val, by omega⟩
    have hu : u ∈ GoodPref B (i - 1) (by omega) := by
      simp only [GoodPref, mem_filter, mem_univ, true_and]
      exact ⟨x, hxB, fun _ => rfl⟩
    let a : Fin p := u ⟨0, by omega⟩
    let s : Fin 3 := stepAt (i - 1) (runPref stepAt start (i - 1) u) a
    have hnot : s ∉ Active stepAt start reject i := by
      intro hs
      simp only [Active, mem_filter, mem_univ, true_and] at hs
      obtain ⟨w, hw⟩ := hs.2
      let u' : Fin i → Fin p := fun j => if hj : j.val < i - 1 then u ⟨j.val, hj⟩ else a
      have hrun' : runPref stepAt start i u' = s := by
        unfold runPref
        rw [runFrom_split stepAt (b := i - 1) (c := 1) (by omega), zero_add, runFrom_one]
        have hpre : runFrom stepAt 0 (i - 1) start (fun j => if hj : j < i then u' ⟨j, hj⟩ else 0) =
            runPref stepAt start (i - 1) u := by
          unfold runPref
          apply runFrom_congr
          intro j _ hj
          have hj' : j < i - 1 := by omega
          have hji : j < i := by omega
          simp only [dite_eq_left hji, u', dite_eq_left hj']
        rw [hpre]
        simp only [dite_eq_left (show i - 1 < i by omega), u',
          dite_eq_right (Nat.lt_irrefl (i - 1)), s]
      have hx' : glue i u' w ∈ B := by rw [hB, run_glue stepAt start (le_of_lt hip), hrun']; exact hw
      have hinj := ((Finite.surjective_iff_bijective).1 (hsurj _ hx')).1
      have hcol : glue i u' w ⟨0, by omega⟩ = glue i u' w ⟨i - 1, by omega⟩ := by
        simp [glue, u', a, show (0 : ℕ) < i by omega, show (0 : ℕ) < i - 1 by omega,
          show i - 1 < i by omega]
      have := congrArg Fin.val (hinj hcol)
      change 0 = i - 1 at this
      omega
    have hsub : Active stepAt start reject i ⊆ Finset.univ.erase s := by
      intro t ht
      exact mem_erase.2 ⟨fun hts => hnot (hts ▸ ht), mem_univ t⟩
    calc (ISet B i (le_of_lt hip)).card
        ≤ (Active stepAt start reject i).card := ISet_card_le_active hB hsurj (le_of_lt hip)
      _ ≤ (Finset.univ.erase s).card := Finset.card_le_card hsub
      _ = 2 := by rw [Finset.card_erase_of_mem (mem_univ s), Finset.card_fin]

lemma cnt_le_sum {p : ℕ} {B : Finset (Fin p → Fin p)}
    (hsurj : ∀ x ∈ B, Function.Surjective x)
    {i : ℕ} (hi1 : i + 1 ≤ p) (T : Finset (Fin p)) :
    cnt B (i + 1) hi1 T ≤ ∑ S ∈ (ISet B i (by omega)).filter (fun S => S ⊆ T), cnt B i (by omega) S := by
  classical
  let G1 := (GoodPref B (i + 1) hi1).filter (fun u => prefImg u = T)
  let G0 := (GoodPref B i (by omega)).filter (fun v => prefImg v ⊆ T)
  let drop : (Fin (i + 1) → Fin p) → (Fin i → Fin p) := fun u j => u (Fin.castSucc j)
  have hinj : Set.InjOn drop G1 := by
    intro u₁ hu₁ u₂ hu₂ hdrop
    simp only [G1, mem_coe, mem_filter] at hu₁ hu₂
    have h_inj1 := goodPref_inj hsurj hu₁.1
    have h_inj2 := goodPref_inj hsurj hu₂.1
    have h_sub : ∀ u : Fin (i + 1) → Fin p,
        prefImg u = insert (u (Fin.last i)) (prefImg (drop u)) := by
      intro u
      ext c
      simp only [prefImg, drop, mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j.val < i
        · right; refine ⟨⟨j.val, hj⟩, congrArg u (Fin.ext rfl)⟩
        · left; refine congrArg u (Fin.ext (by have := j.isLt; simp; omega))
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨Fin.last i, rfl⟩
        · exact ⟨Fin.castSucc k, rfl⟩
    have hnot1 : u₁ (Fin.last i) ∉ prefImg (drop u₁) := by
      simp only [prefImg, drop, mem_image, mem_univ, true_and, not_exists]
      intro k hk
      have hv : (Fin.castSucc k).val = (Fin.last i).val := congrArg Fin.val (h_inj1 hk)
      simp only [Fin.val_castSucc, Fin.val_last] at hv
      have := k.isLt; omega
    have heq_ins : insert (u₁ (Fin.last i)) (prefImg (drop u₁)) =
        insert (u₂ (Fin.last i)) (prefImg (drop u₁)) := by
      rw [← h_sub u₁, hu₁.2, ← hu₂.2, h_sub u₂, ← hdrop]
    have hmem : u₁ (Fin.last i) ∈ insert (u₂ (Fin.last i)) (prefImg (drop u₁)) := by
      rw [← heq_ins]; exact mem_insert_self _ _
    rcases mem_insert.1 hmem with hlast | hbad
    · funext j
      by_cases hj : j.val < i
      · have hjeq : j = Fin.castSucc ⟨j.val, hj⟩ := Fin.ext rfl
        rw [hjeq]; exact congrFun hdrop ⟨j.val, hj⟩
      · have hjeq : j = Fin.last i := Fin.ext (by have := j.isLt; simp; omega)
        rw [hjeq]; exact hlast
    · exact absurd hbad hnot1
  have hmaps : Set.MapsTo drop G1 G0 := by
    intro u hu
    simp only [G1, mem_coe, mem_filter] at hu
    simp only [G0, mem_coe, mem_filter, GoodPref, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · simp only [GoodPref, mem_filter, mem_univ, true_and] at hu
      obtain ⟨x, hxB, hxu⟩ := hu.1
      exact ⟨x, hxB, fun j => hxu (Fin.castSucc j)⟩
    · rw [← hu.2]
      intro c hc
      simp only [prefImg, drop, mem_image, mem_univ, true_and] at hc ⊢
      obtain ⟨k, rfl⟩ := hc
      exact ⟨Fin.castSucc k, rfl⟩
  have hle : G1.card ≤ G0.card := Finset.card_le_card_of_injOn drop hmaps hinj
  have hfib : G0.card = ∑ S ∈ (ISet B i (by omega)).filter (fun S => S ⊆ T), cnt B i (by omega) S := by
    rw [Finset.card_eq_sum_card_fiberwise (f := prefImg) (s := G0)
      (t := (ISet B i (by omega)).filter (fun S => S ⊆ T))]
    · apply Finset.sum_congr rfl
      intro S hS
      simp only [cnt, G0, mem_filter] at hS ⊢
      congr 1
      ext v
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hv, _⟩, rfl⟩; exact ⟨hv, rfl⟩
      · rintro ⟨hv, rfl⟩; exact ⟨⟨hv, hS.2⟩, rfl⟩
    · intro v hv
      simp only [G0, mem_coe, mem_filter] at hv
      simp only [ISet, mem_coe, mem_filter, mem_image]
      exact ⟨⟨v, hv.1, rfl⟩, hv.2⟩
  exact hle.trans_eq hfib

lemma common_succ_ne {α : Type*} [DecidableEq α] {i : ℕ}
    {S₁ S₂ T₁ T₂ : Finset α} (hS₁ : S₁.card = i) (hS₂ : S₂.card = i) (hSne : S₁ ≠ S₂)
    (hT₁ : T₁.card = i + 1) (hT₂ : T₂.card = i + 1) (hTne : T₁ ≠ T₂) :
    ¬ (S₁ ⊆ T₁ ∧ S₂ ⊆ T₁ ∧ S₁ ⊆ T₂ ∧ S₂ ⊆ T₂) := by
  rintro ⟨h11, h21, h12, h22⟩
  have hlt : S₁ ⊂ S₁ ∪ S₂ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_union_left, fun heq => hSne ?_⟩
    have hsub : S₂ ⊆ S₁ := Finset.subset_union_right.trans heq.symm.subset
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hucard : i + 1 ≤ (S₁ ∪ S₂).card := by
    have := Finset.card_lt_card hlt; omega
  have hu1 : S₁ ∪ S₂ = T₁ := Finset.eq_of_subset_of_card_le (Finset.union_subset h11 h21) (by omega)
  have hu2 : S₁ ∪ S₂ = T₂ := Finset.eq_of_subset_of_card_le (Finset.union_subset h12 h22) (by omega)
  exact hTne (hu1.symm.trans hu2)

lemma cnt_le_sum_pair {p : ℕ} {B : Finset (Fin p → Fin p)}
    (hsurj : ∀ x ∈ B, Function.Surjective x)
    {i : ℕ} (hi1 : i + 1 ≤ p) {S₁ S₂ : Finset (Fin p)} (hSne : S₁ ≠ S₂)
    (hcov : ∀ S ∈ ISet B i (by omega), S = S₁ ∨ S = S₂) (T : Finset (Fin p)) :
    cnt B (i + 1) hi1 T ≤ cnt B i (by omega) S₁ + cnt B i (by omega) S₂ := by
  classical
  have h1 := cnt_le_sum hsurj hi1 T
  have hsub : (ISet B i (by omega)).filter (fun S => S ⊆ T) ⊆ {S₁, S₂} := by
    intro S hS
    simp only [mem_filter] at hS
    simp only [mem_insert, mem_singleton]
    exact hcov S hS.1
  calc cnt B (i + 1) hi1 T
      ≤ ∑ S ∈ (ISet B i (by omega)).filter (fun S => S ⊆ T), cnt B i (by omega) S := h1
    _ ≤ ∑ S ∈ ({S₁, S₂} : Finset (Finset (Fin p))), cnt B i (by omega) S :=
        Finset.sum_le_sum_of_subset hsub
    _ = cnt B i (by omega) S₁ + cnt B i (by omega) S₂ := Finset.sum_pair hSne

lemma cnt_le_max_of_miss {p : ℕ} {B : Finset (Fin p → Fin p)}
    (hsurj : ∀ x ∈ B, Function.Surjective x)
    {i : ℕ} (hi1 : i + 1 ≤ p) {S₁ S₂ : Finset (Fin p)}
    (hcov : ∀ S ∈ ISet B i (by omega), S = S₁ ∨ S = S₂) {T : Finset (Fin p)}
    (hmiss : ¬ (S₁ ∈ ISet B i (by omega) ∧ S₁ ⊆ T ∧ S₂ ∈ ISet B i (by omega) ∧ S₂ ⊆ T)) :
    cnt B (i + 1) hi1 T ≤ max (cnt B i (by omega) S₁) (cnt B i (by omega) S₂) := by
  classical
  have h1 := cnt_le_sum hsurj hi1 T
  let F := (ISet B i (by omega)).filter (fun S => S ⊆ T)
  have hF : F ⊆ {S₁} ∨ F ⊆ {S₂} := by
    by_cases hS1 : S₁ ∈ F
    · left
      intro S hS
      simp only [F, mem_filter] at hS1 hS
      rcases hcov S hS.1 with rfl | rfl
      · exact mem_singleton_self _
      · exact absurd ⟨hS1.1, hS1.2, hS.1, hS.2⟩ hmiss
    · right
      intro S hS
      simp only [F, mem_filter] at hS1 hS
      rcases hcov S hS.1 with rfl | rfl
      · exact absurd hS hS1
      · exact mem_singleton_self _
  rcases hF with hsub | hsub
  · calc cnt B (i + 1) hi1 T ≤ ∑ S ∈ F, cnt B i (by omega) S := h1
      _ ≤ ∑ S ∈ ({S₁} : Finset (Finset (Fin p))), cnt B i (by omega) S := Finset.sum_le_sum_of_subset hsub
      _ = cnt B i (by omega) S₁ := by rw [Finset.sum_singleton]
      _ ≤ max (cnt B i (by omega) S₁) (cnt B i (by omega) S₂) := le_max_left _ _
  · calc cnt B (i + 1) hi1 T ≤ ∑ S ∈ F, cnt B i (by omega) S := h1
      _ ≤ ∑ S ∈ ({S₂} : Finset (Finset (Fin p))), cnt B i (by omega) S := Finset.sum_le_sum_of_subset hsub
      _ = cnt B i (by omega) S₂ := by rw [Finset.sum_singleton]
      _ ≤ max (cnt B i (by omega) S₁) (cnt B i (by omega) S₂) := le_max_right _ _

lemma cnt_zero_of_not_mem {p : ℕ} {B : Finset (Fin p → Fin p)} {i : ℕ} {hi : i ≤ p}
    {S : Finset (Fin p)} (hS : S ∉ ISet B i hi) : cnt B i hi S = 0 := by
  classical
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu heq
  apply hS
  exact mem_image.2 ⟨u, hu, heq⟩

lemma fib_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Nat.fib n := by
  rcases n with _ | n
  · omega
  · exact Nat.fib_pos.2 (Nat.succ_pos n)

lemma fib_lt_fib_succ {i : ℕ} (hi : 2 ≤ i) : Nat.fib i < Nat.fib (i + 1) := by
  rcases i with _ | _ | k
  · omega
  · omega
  · change Nat.fib (k + 2) < Nat.fib ((k + 1) + 2)
    rw [Nat.fib_add_two (n := k + 1), show (k + 1) + 1 = k + 2 by rfl]
    have hp := fib_pos_of_pos (show 1 ≤ k + 1 by omega)
    omega

lemma fib_invariant {p : ℕ} [NeZero p] (hp : 2 ≤ p) (hp3 : p ≠ 3)
    {B : Finset (Fin p → Fin p)}
    {start : Fin 3} {stepAt : ℕ → Fin 3 → Fin p → Fin 3} {reject : Fin 3 → Prop}
    (hB : ∀ x : Fin p → Fin p, x ∈ B ↔ reject (runFrom stepAt 0 p start (extW x)))
    (hsurj : ∀ x ∈ B, Function.Surjective x)
    (hBne : B.Nonempty) :
    ∀ i : ℕ, ∀ hi : i ≤ p - 1,
      ∃ S₁ S₂ : Finset (Fin p), S₁ ≠ S₂ ∧
        (∀ S ∈ ISet B i (by omega), S = S₁ ∨ S = S₂) ∧
        cnt B i (by omega) S₁ ≤ Nat.fib (i + 1) ∧
        cnt B i (by omega) S₂ ≤ Nat.fib i := by
  classical
  intro i
  induction i with
  | zero =>
    intro hi
    refine ⟨∅, Finset.univ, fun heq => ?_, fun S hS => ?_, ?_, ?_⟩
    · have := congrArg Finset.card heq
      simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at this
      omega
    · left
      have hcard := ISet_card_eq hsurj hS
      exact Finset.card_eq_zero.1 hcard
    · rw [Nat.fib_one]; unfold cnt
      have hle : ((GoodPref B 0 (by omega)).filter (fun u => prefImg u = ∅)).card ≤
          (Finset.univ : Finset (Fin 0 → Fin p)).card :=
        Finset.card_le_univ _
      simpa using hle
    · rw [Nat.fib_zero]
      have hnot : (Finset.univ : Finset (Fin p)) ∉ ISet B 0 (by omega) := by
        intro hmem
        have := ISet_card_eq hsurj hmem
        simp only [Finset.card_univ, Fintype.card_fin] at this
        omega
      rw [cnt_zero_of_not_mem hnot]
  | succ i ih =>
    intro hi1
    obtain ⟨S₁, S₂, hSne, hcov, hcnt1, hcnt2⟩ := ih (by omega)
    have hcard_le : (ISet B (i + 1) (by omega)).card ≤ 2 :=
      ISet_card_le_two hp hp3 hB hsurj hBne (by omega) (by omega)
    have hsum_le : ∀ T : Finset (Fin p), cnt B (i + 1) (by omega) T ≤ Nat.fib (i + 2) := fun T => by
      have hle := cnt_le_sum_pair hsurj (by omega) hSne hcov T
      rw [show i + 2 = i + 1 + 1 by rfl, Nat.fib_add_two]
      omega
    rcases (by omega : (ISet B (i + 1) (by omega)).card = 0 ∨
        (ISet B (i + 1) (by omega)).card = 1 ∨ (ISet B (i + 1) (by omega)).card = 2) with hc0 | hc1 | hc2
    · have hempty : ISet B (i + 1) (by omega) = ∅ := Finset.card_eq_zero.1 hc0
      refine ⟨∅, Finset.univ, fun heq => ?_, fun S hS => ?_, ?_, ?_⟩
      · have := congrArg Finset.card heq
        simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at this
        omega
      · rw [hempty] at hS; exact absurd hS (Finset.notMem_empty _)
      · rw [cnt_zero_of_not_mem (by rw [hempty]; exact Finset.notMem_empty _)]; exact Nat.zero_le _
      · rw [cnt_zero_of_not_mem (by rw [hempty]; exact Finset.notMem_empty _)]; exact Nat.zero_le _
    · obtain ⟨T₁, hT₁⟩ := Finset.card_eq_one.1 hc1
      let T₂ : Finset (Fin p) := if T₁ = ∅ then Finset.univ else ∅
      have hTne : T₁ ≠ T₂ := by
        intro heq
        by_cases h0 : T₁ = ∅
        · simp only [T₂, h0, ↓reduceIte] at heq
          have := congrArg Finset.card heq
          simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at this
          omega
        · simp only [T₂, h0, ↓reduceIte] at heq
      have hT₂not : T₂ ∉ ISet B (i + 1) (by omega) := by
        rw [hT₁, mem_singleton]
        exact hTne.symm
      refine ⟨T₁, T₂, hTne, fun S hS => ?_, hsum_le T₁, ?_⟩
      · rw [hT₁, mem_singleton] at hS; exact Or.inl hS
      · rw [cnt_zero_of_not_mem hT₂not]; exact Nat.zero_le _
    · obtain ⟨T₁, T₂, hTne, hTset⟩ := Finset.card_eq_two.1 hc2
      have hcovT : ∀ S ∈ ISet B (i + 1) (by omega), S = T₁ ∨ S = T₂ := by
        intro S hS; rw [hTset, mem_insert, mem_singleton] at hS; exact hS
      have hT₁mem : T₁ ∈ ISet B (i + 1) (by omega) := by rw [hTset]; exact mem_insert_self _ _
      have hT₂mem : T₂ ∈ ISet B (i + 1) (by omega) := by rw [hTset]; simp
      have hcT₁ : T₁.card = i + 1 := ISet_card_eq hsurj hT₁mem
      have hcT₂ : T₂.card = i + 1 := ISet_card_eq hsurj hT₂mem
      have hle_max : ∀ T : Finset (Fin p),
          ¬ (S₁ ∈ ISet B i (by omega) ∧ S₁ ⊆ T ∧ S₂ ∈ ISet B i (by omega) ∧ S₂ ⊆ T) →
          cnt B (i + 1) (by omega) T ≤ Nat.fib (i + 1) := by
        intro T hmiss
        have hm := cnt_le_max_of_miss hsurj (by omega) hcov hmiss
        have hfib_le : Nat.fib i ≤ Nat.fib (i + 1) := Nat.fib_le_fib_succ
        omega
      by_cases hboth2 : S₁ ∈ ISet B i (by omega) ∧ S₁ ⊆ T₂ ∧ S₂ ∈ ISet B i (by omega) ∧ S₂ ⊆ T₂
      · have hnot1 : ¬ (S₁ ∈ ISet B i (by omega) ∧ S₁ ⊆ T₁ ∧ S₂ ∈ ISet B i (by omega) ∧ S₂ ⊆ T₁) := by
          intro hboth1
          have hS₁c := ISet_card_eq hsurj hboth1.1
          have hS₂c := ISet_card_eq hsurj hboth1.2.2.1
          exact common_succ_ne hS₁c hS₂c hSne hcT₁ hcT₂ hTne
            ⟨hboth1.2.1, hboth1.2.2.2, hboth2.2.1, hboth2.2.2.2⟩
        refine ⟨T₂, T₁, hTne.symm, fun S hS => (hcovT S hS).symm, hsum_le T₂, hle_max T₁ hnot1⟩
      · refine ⟨T₁, T₂, hTne, hcovT, hsum_le T₁, hle_max T₂ hboth2⟩

theorem soundFamily_card_le {p : ℕ} [NeZero p] (hp : 2 ≤ p) (hp3 : p ≠ 3)
    (B : Finset (Fin p → Fin p))
    (hread : ∃ (start : Fin 3) (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (reject : Fin 3 → Prop),
      ∀ x : Fin p → Fin p, x ∈ B ↔ reject ((List.range p).foldl
        (fun state i => stepAt i state (x (Fin.ofNat p i))) start))
    (hsurj : ∀ x ∈ B, Function.Surjective x) :
    B.card ≤ Nat.fib (p + 1) := by
  classical
  by_cases hBne : B.Nonempty
  · obtain ⟨start, stepAt, reject, hB0⟩ := hread
    have hB : ∀ x : Fin p → Fin p, x ∈ B ↔ reject (runFrom stepAt 0 p start (extW x)) := by
      intro x; rw [runFrom_eq_foldl]; exact hB0 x
    obtain ⟨S₁, S₂, hSne, hcov, h1, h2⟩ := fib_invariant hp hp3 hB hsurj hBne (p - 1) le_rfl
    have hBp : B.card = cnt B (p - 1 + 1) (by omega) Finset.univ := by
      unfold cnt
      apply Finset.card_bij (fun x _ i => x ⟨i.val, by omega⟩)
      · intro x hxB
        simp only [mem_filter, GoodPref, mem_univ, true_and]
        refine ⟨⟨x, hxB, fun _ => rfl⟩, ?_⟩
        ext c
        simp only [prefImg, mem_image, mem_univ, true_and, iff_true]
        obtain ⟨j, hjc⟩ := hsurj x hxB c
        exact ⟨⟨j.val, by omega⟩, (congrArg x (Fin.ext rfl)).trans hjc⟩
      · intro x₁ _ x₂ _ h
        ext i
        have := congrFun h ⟨i.val, by omega⟩
        exact congrArg Fin.val (this.trans (congrArg x₂ (Fin.ext rfl)))
      · intro u hu
        simp only [mem_filter, GoodPref, mem_univ, true_and] at hu
        obtain ⟨x, hxB, hxu⟩ := hu.1
        refine ⟨x, hxB, ?_⟩
        funext j; exact hxu j
    have hle := cnt_le_sum_pair hsurj (i := p - 1) (by omega) hSne hcov Finset.univ
    rw [← hBp] at hle
    have hp1 : p - 1 + 1 = p := by omega
    rw [hp1] at h1
    have hfib : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
      rw [show p + 1 = (p - 1) + 2 by omega, Nat.fib_add_two, hp1]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hBne, Finset.card_empty]
    exact Nat.zero_le _

lemma step_down {p : ℕ} {B : Finset (Fin p → Fin p)}
    (hsurj : ∀ x ∈ B, Function.Surjective x)
    {i : ℕ} (hi1 : 1 ≤ i) (hip : i + 1 ≤ p - 1)
    {T₁ T₂ : Finset (Fin p)} (hT₁ : T₁ ∈ ISet B (i + 1) (by omega))
    (hT₂ : T₂ ∈ ISet B (i + 1) (by omega)) (hTne : T₁ ≠ T₂)
    (hc1 : cnt B (i + 1) (by omega) T₁ = Nat.fib (i + 2))
    (hc2 : cnt B (i + 1) (by omega) T₂ = Nat.fib (i + 1))
    {S₁₀ S₂₀ : Finset (Fin p)} (hSne₀ : S₁₀ ≠ S₂₀)
    (hcov₀ : ∀ S ∈ ISet B i (by omega), S = S₁₀ ∨ S = S₂₀)
    (hbound1 : cnt B i (by omega) S₁₀ ≤ Nat.fib (i + 1))
    (hbound2 : cnt B i (by omega) S₂₀ ≤ Nat.fib i) :
    ∃ S₁ S₂ : Finset (Fin p), S₁ ≠ S₂ ∧
      (∀ S ∈ ISet B i (by omega), S = S₁ ∨ S = S₂) ∧
      S₁ ∈ ISet B i (by omega) ∧ S₂ ∈ ISet B i (by omega) ∧
      cnt B i (by omega) S₁ = Nat.fib (i + 1) ∧ cnt B i (by omega) S₂ = Nat.fib i ∧
      T₁ = S₁ ∪ S₂ ∧ S₁ ⊆ T₂ ∧ ¬ S₂ ⊆ T₂ := by
  classical
  have hsum := cnt_le_sum_pair hsurj (i := i) (by omega) hSne₀ hcov₀ T₁
  have hfib_eq : Nat.fib (i + 2) = Nat.fib i + Nat.fib (i + 1) := by
    rw [show i + 2 = i + 1 + 1 by rfl, Nat.fib_add_two]
  have hcS₁₀ : cnt B i (by omega) S₁₀ = Nat.fib (i + 1) := by omega
  have hcS₂₀ : cnt B i (by omega) S₂₀ = Nat.fib i := by omega
  have hpos1 : 0 < cnt B i (by omega) S₁₀ := by rw [hcS₁₀]; exact fib_pos_of_pos (by omega)
  have hpos2 : 0 < cnt B i (by omega) S₂₀ := by rw [hcS₂₀]; exact fib_pos_of_pos hi1
  have hS₁mem : S₁₀ ∈ ISet B i (by omega) := by
    by_contra hn; rw [cnt_zero_of_not_mem hn] at hpos1; omega
  have hS₂mem : S₂₀ ∈ ISet B i (by omega) := by
    by_contra hn; rw [cnt_zero_of_not_mem hn] at hpos2; omega
  have hS₁sub1 : S₁₀ ⊆ T₁ := by
    by_contra hn
    have hmiss : ¬ (S₁₀ ∈ ISet B i (by omega) ∧ S₁₀ ⊆ T₁ ∧ S₂₀ ∈ ISet B i (by omega) ∧ S₂₀ ⊆ T₁) :=
      fun h => hn h.2.1
    have hmax := cnt_le_max_of_miss hsurj (i := i) (by omega) hcov₀ hmiss
    rw [hc1, hcS₁₀, hcS₂₀] at hmax
    have hfl : Nat.fib i ≤ Nat.fib (i + 1) := Nat.fib_le_fib_succ
    omega
  have hS₂sub1 : S₂₀ ⊆ T₁ := by
    by_contra hn
    have hmiss : ¬ (S₁₀ ∈ ISet B i (by omega) ∧ S₁₀ ⊆ T₁ ∧ S₂₀ ∈ ISet B i (by omega) ∧ S₂₀ ⊆ T₁) :=
      fun h => hn h.2.2.2
    have hmax := cnt_le_max_of_miss hsurj (i := i) (by omega) hcov₀ hmiss
    rw [hc1, hcS₁₀, hcS₂₀] at hmax
    have hfl : Nat.fib i ≤ Nat.fib (i + 1) := Nat.fib_le_fib_succ
    omega
  have hT₁eq : T₁ = S₁₀ ∪ S₂₀ := by
    have hS₁c := ISet_card_eq hsurj hS₁mem
    have hS₂c := ISet_card_eq hsurj hS₂mem
    have hT₁c := ISet_card_eq hsurj hT₁
    have hlt : S₁₀ ⊂ S₁₀ ∪ S₂₀ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_left, fun heq => hSne₀ ?_⟩
      have hsub : S₂₀ ⊆ S₁₀ := Finset.subset_union_right.trans heq.symm.subset
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hucard : i + 1 ≤ (S₁₀ ∪ S₂₀).card := by have := Finset.card_lt_card hlt; omega
    exact (Finset.eq_of_subset_of_card_le (Finset.union_subset hS₁sub1 hS₂sub1) (by omega)).symm
  have hnotBoth2 : ¬ (S₁₀ ⊆ T₂ ∧ S₂₀ ⊆ T₂) := fun ⟨h1, h2⟩ =>
    common_succ_ne (ISet_card_eq hsurj hS₁mem) (ISet_card_eq hsurj hS₂mem) hSne₀
      (ISet_card_eq hsurj hT₁) (ISet_card_eq hsurj hT₂) hTne ⟨hS₁sub1, hS₂sub1, h1, h2⟩
  by_cases h1sub2 : S₁₀ ⊆ T₂
  · refine ⟨S₁₀, S₂₀, hSne₀, hcov₀, hS₁mem, hS₂mem, hcS₁₀, hcS₂₀, hT₁eq, h1sub2,
      fun h2 => hnotBoth2 ⟨h1sub2, h2⟩⟩
  · by_cases hi2 : 2 ≤ i
    · exfalso
      have hle := cnt_le_sum hsurj (i := i) (by omega) T₂
      have hsub : (ISet B i (by omega)).filter (fun S => S ⊆ T₂) ⊆ {S₂₀} := by
        intro S hS; simp only [mem_filter] at hS
        rcases hcov₀ S hS.1 with rfl | rfl
        · exact absurd hS.2 h1sub2
        · exact mem_singleton_self _
      have hle2 : cnt B (i + 1) (by omega) T₂ ≤ cnt B i (by omega) S₂₀ := by
        calc cnt B (i + 1) (by omega) T₂
            ≤ ∑ S ∈ (ISet B i (by omega)).filter (fun S => S ⊆ T₂), cnt B i (by omega) S := hle
          _ ≤ ∑ S ∈ ({S₂₀} : Finset (Finset (Fin p))), cnt B i (by omega) S := Finset.sum_le_sum_of_subset hsub
          _ = cnt B i (by omega) S₂₀ := by rw [Finset.sum_singleton]
      rw [hc2, hcS₂₀] at hle2
      have := fib_lt_fib_succ hi2
      omega
    · have hi_eq1 : i = 1 := by omega
      subst hi_eq1
      have hposT2 : 0 < cnt B 2 (by omega) T₂ := by rw [hc2, Nat.fib_two]; omega
      have hFne : ((ISet B 1 (by omega)).filter (fun S => S ⊆ T₂)).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        have hle := cnt_le_sum hsurj (i := 1) (by omega) T₂
        rw [hem, Finset.sum_empty] at hle
        omega
      obtain ⟨S, hS⟩ := hFne
      simp only [mem_filter] at hS
      rcases hcov₀ S hS.1 with heqS | heqS
      · rw [heqS] at hS; exact absurd hS.2 h1sub2
      · rw [heqS] at hS; have hfib12 : Nat.fib 1 = Nat.fib 2 := by rw [Nat.fib_one, Nat.fib_two]
        refine ⟨S₂₀, S₁₀, hSne₀.symm, fun Z hZ => (hcov₀ Z hZ).symm, hS₂mem, hS₁mem,
          hcS₂₀.trans hfib12, hcS₁₀.trans hfib12.symm, hT₁eq.trans (Finset.union_comm _ _),
          hS.2, h1sub2⟩

theorem soundFamily_eq_iff {p : ℕ} [NeZero p] (hp : 2 ≤ p) (hp3 : p ≠ 3)
    (B : Finset (Fin p → Fin p))
    (hread : ∃ (start : Fin 3) (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (reject : Fin 3 → Prop),
      ∀ x : Fin p → Fin p, x ∈ B ↔ reject ((List.range p).foldl
        (fun state i => stepAt i state (x (Fin.ofNat p i))) start))
    (hsurj : ∀ x ∈ B, Function.Surjective x)
    (hcard : B.card = Nat.fib (p + 1)) :
    ∃ x : Fin p → Fin p, Function.Surjective x ∧ ∀ y : Fin p → Fin p, y ∈ B ↔ NearWord x y := by
  classical
  by_cases hp2 : p = 2
  · subst hp2
    refine ⟨id, Function.surjective_id, fun y => ?_⟩
    have hsub : B ⊆ Finset.univ.filter (NearWord id) := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and]
      have hbij := (Finite.surjective_iff_bijective).1 (hsurj z hz)
      refine ⟨Equiv.ofBijective z hbij, fun i => ?_, fun i => rfl⟩
      unfold Nat.dist
      have := (z i).isLt; have := i.isLt
      omega
    have hcardN : (Finset.univ.filter (NearWord id)).card = Nat.fib (2 + 1) :=
      card_nearWord id Function.surjective_id _ (fun z => by simp)
    have heq : B = Finset.univ.filter (NearWord id) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq]; simp
  · have hp4 : 4 ≤ p := by omega
    have hfib_pos : 0 < Nat.fib (p + 1) := fib_pos_of_pos (by omega)
    have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨start, stepAt, reject, hB0⟩ := hread
    have hB : ∀ x : Fin p → Fin p, x ∈ B ↔ reject (runFrom stepAt 0 p start (extW x)) := by
      intro x; rw [runFrom_eq_foldl]; exact hB0 x
    have hBp : B.card = cnt B (p - 1 + 1) (by omega) Finset.univ := by
      unfold cnt
      apply Finset.card_bij (fun x _ i => x ⟨i.val, by omega⟩)
      · intro x hxB
        simp only [mem_filter, GoodPref, mem_univ, true_and]
        refine ⟨⟨x, hxB, fun _ => rfl⟩, ?_⟩
        ext c
        simp only [prefImg, mem_image, mem_univ, true_and, iff_true]
        obtain ⟨j, hjc⟩ := hsurj x hxB c
        exact ⟨⟨j.val, by omega⟩, (congrArg x (Fin.ext rfl)).trans hjc⟩
      · intro x₁ _ x₂ _ h
        ext i
        have := congrFun h ⟨i.val, by omega⟩
        exact congrArg Fin.val (this.trans (congrArg x₂ (Fin.ext rfl)))
      · intro u hu
        simp only [mem_filter, GoodPref, mem_univ, true_and] at hu
        obtain ⟨x, hxB, hxu⟩ := hu.1
        refine ⟨x, hxB, ?_⟩
        funext j; exact hxu j
    obtain ⟨S₁top, S₂top, hSnetop, hcovtop, hb1top, hb2top⟩ :=
      fib_invariant hp hp3 hB hsurj hBne (p - 1) le_rfl
    have hle_top := cnt_le_sum_pair hsurj (i := p - 1) (by omega) hSnetop hcovtop Finset.univ
    rw [← hBp, hcard] at hle_top
    have hp1 : p - 1 + 1 = p := by omega
    rw [hp1] at hb1top
    have hfib_top : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
      rw [show p + 1 = (p - 1) + 2 by omega, Nat.fib_add_two, hp1]
    have hc1top : cnt B (p - 1) (by omega) S₁top = Nat.fib p := by omega
    have hc2top : cnt B (p - 1) (by omega) S₂top = Nat.fib (p - 1) := by omega
    have hpos1 : 0 < cnt B (p - 1) (by omega) S₁top := by rw [hc1top]; exact fib_pos_of_pos (by omega)
    have hpos2 : 0 < cnt B (p - 1) (by omega) S₂top := by rw [hc2top]; exact fib_pos_of_pos (by omega)
    have hmem1top : S₁top ∈ ISet B (p - 1) (by omega) := by
      by_contra hn; rw [cnt_zero_of_not_mem hn] at hpos1; omega
    have hmem2top : S₂top ∈ ISet B (p - 1) (by omega) := by
      by_contra hn; rw [cnt_zero_of_not_mem hn] at hpos2; omega
    let TailChain (k : ℕ) (A Bseq : ℕ → Finset (Fin p)) : Prop :=
      (∀ i, ∀ _hi : k ≤ i, ∀ hip : i ≤ p - 1,
        A i ≠ Bseq i ∧ (∀ S ∈ ISet B i (by omega), S = A i ∨ S = Bseq i) ∧
        A i ∈ ISet B i (by omega) ∧ Bseq i ∈ ISet B i (by omega) ∧
        cnt B i (by omega) (A i) = Nat.fib (i + 1) ∧ cnt B i (by omega) (Bseq i) = Nat.fib i) ∧
      (∀ i, ∀ _hi : k ≤ i, ∀ hip : i + 1 ≤ p - 1,
        A (i + 1) = A i ∪ Bseq i ∧ A i ⊆ Bseq (i + 1) ∧ ¬ Bseq i ⊆ Bseq (i + 1))
    have hchain_d : ∀ d : ℕ, d ≤ p - 2 →
        ∃ A Bseq : ℕ → Finset (Fin p), TailChain (p - 1 - d) A Bseq := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨fun _ => S₁top, fun _ => S₂top, ?_, ?_⟩
        · intro i hi hip
          have hieq : i = p - 1 := by omega
          subst hieq
          refine ⟨hSnetop, hcovtop, hmem1top, hmem2top, ?_, hc2top⟩
          rw [show p - 1 + 1 = p by omega]; exact hc1top
        · intro i hi hip; omega
      | succ d ih =>
        intro hd
        obtain ⟨A, Bseq, hA1, hA2⟩ := ih (by omega)
        let k := p - 1 - (d + 1)
        have hk1 : 1 ≤ k := by dsimp [k]; omega
        have hkp : k + 1 ≤ p - 1 := by dsimp [k]; omega
        have hnext := hA1 (k + 1) (by dsimp [k]; omega) hkp
        obtain ⟨S₁₀, S₂₀, hSne₀, hcov₀, hb1₀, hb2₀⟩ :=
          fib_invariant hp hp3 hB hsurj hBne k (by omega)
        obtain ⟨S₁, S₂, hSne, hcov, hmem1, hmem2, hc1, hc2, hU, hsub1, hnsub2⟩ :=
          step_down hsurj hk1 hkp hnext.2.2.1 hnext.2.2.2.1 hnext.1
            hnext.2.2.2.2.1 hnext.2.2.2.2.2 hSne₀ hcov₀ hb1₀ hb2₀
        let A' : ℕ → Finset (Fin p) := fun i => if i = k then S₁ else A i
        let Bseq' : ℕ → Finset (Fin p) := fun i => if i = k then S₂ else Bseq i
        refine ⟨A', Bseq', ?_, ?_⟩
        · intro i hi hip
          by_cases hik : i = k
          · subst hik
            simp only [A', Bseq', ↓reduceIte]
            exact ⟨hSne, hcov, hmem1, hmem2, hc1, hc2⟩
          · have hik_gt : p - 1 - d ≤ i := by dsimp [k] at hi hik; omega
            have hi_ne : i ≠ k := hik
            simp only [A', Bseq', hi_ne, ↓reduceIte]
            exact hA1 i hik_gt hip
        · intro i hi hip
          by_cases hik : i = k
          · have hik1_ne : k + 1 ≠ k := by omega
            rw [hik]
            simp only [A', Bseq', ↓reduceIte, hik1_ne]
            exact ⟨hU, hsub1, hnsub2⟩
          · have hik_gt : p - 1 - d ≤ i := by dsimp [k] at hi hik; omega
            have hi_ne : i ≠ k := hik
            have hi1_ne : i + 1 ≠ k := by dsimp [k] at hik ⊢; omega
            simp only [A', Bseq', hi_ne, hi1_ne, ↓reduceIte]
            exact hA2 i hik_gt hip
    obtain ⟨A, Bseq, hA1, hA2⟩ := hchain_d (p - 2) le_rfl
    have h1_eq : p - 1 - (p - 2) = 1 := by omega
    rw [h1_eq] at hA1 hA2
    have hA1_c : (A 1).card = 1 := ISet_card_eq hsurj (hA1 1 le_rfl (by omega)).2.2.1
    have hB1_c : (Bseq 1).card = 1 := ISet_card_eq hsurj (hA1 1 le_rfl (by omega)).2.2.2.1
    have hdiff_c : ∀ i, 2 ≤ i → i ≤ p - 1 → (Bseq i \ A (i - 1)).card = 1 := by
      intro i hi2 hip
      have hsub : A (i - 1) ⊆ Bseq i := by
        have := (hA2 (i - 1) (by omega) (by omega)).2.1
        simpa [show i - 1 + 1 = i by omega] using this
      have hAc := ISet_card_eq hsurj (hA1 (i - 1) (by omega) (by omega)).2.2.1
      have hBc := ISet_card_eq hsurj (hA1 i (by omega) hip).2.2.2.1
      rw [Finset.card_sdiff_of_subset hsub, hBc, hAc]
      omega
    let xNat : ℕ → Fin p := fun i =>
      if i = 0 then Classical.choose (Finset.card_eq_one.1 hA1_c)
      else if i = 1 then Classical.choose (Finset.card_eq_one.1 hB1_c)
      else if hi : 2 ≤ i ∧ i ≤ p - 1 then
        Classical.choose (Finset.card_eq_one.1 (hdiff_c i hi.1 hi.2))
      else 0
    have hx0 : A 1 = {xNat 0} := by
      dsimp [xNat]; exact Classical.choose_spec (Finset.card_eq_one.1 hA1_c)
    have hx1 : Bseq 1 = {xNat 1} := by
      dsimp [xNat]; exact Classical.choose_spec (Finset.card_eq_one.1 hB1_c)
    have hxi : ∀ i, 2 ≤ i → i ≤ p - 1 → Bseq i \ A (i - 1) = {xNat i} := by
      intro i hi2 hip
      dsimp [xNat]
      simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, ↓reduceIte,
        dite_eq_left (⟨hi2, hip⟩ : 2 ≤ i ∧ i ≤ p - 1)]
      exact Classical.choose_spec (Finset.card_eq_one.1 (hdiff_c i hi2 hip))
    have hAB_form : ∀ i, 1 ≤ i → i ≤ p - 1 →
        A i = (Finset.range i).image xNat ∧
        Bseq i = insert (xNat i) ((Finset.range (i - 1)).image xNat) ∧
        (∀ j < i, xNat j ≠ xNat i) := by
      intro i
      induction i with
      | zero => intro h0; omega
      | succ i ih =>
        intro hi1 hip
        by_cases hi0 : i = 0
        · subst hi0
          refine ⟨?_, ?_, ?_⟩
          · simp [hx0]
          · simp [hx1]
          · intro j hj
            have hj0 : j = 0 := by omega
            subst hj0
            intro heq
            apply (hA1 1 le_rfl (by omega)).1
            rw [hx0, hx1, heq]
        · have hi_pos : 1 ≤ i := by omega
          obtain ⟨ihA, ihB, ihInj⟩ := ih hi_pos (by omega)
          have hlink := hA2 i hi_pos hip
          have hA_succ : A (i + 1) = (Finset.range (i + 1)).image xNat := by
            rw [hlink.1, ihA, ihB]
            ext c
            simp only [mem_union, mem_image, mem_range, mem_insert]
            constructor
            · rintro (⟨j, hj, rfl⟩ | rfl | ⟨j, hj, rfl⟩)
              · exact ⟨j, by omega, rfl⟩
              · exact ⟨i, by omega, rfl⟩
              · exact ⟨j, by omega, rfl⟩
            · rintro ⟨j, hj, rfl⟩
              by_cases hji : j < i
              · left; exact ⟨j, hji, rfl⟩
              · right; left; have hji_eq : j = i := by omega
                rw [hji_eq]
          have hdiff_succ := hxi (i + 1) (by omega) hip
          simp only [show i + 1 - 1 = i by omega] at hdiff_succ
          have hsub_succ : A i ⊆ Bseq (i + 1) := hlink.2.1
          have hB_succ : Bseq (i + 1) = insert (xNat (i + 1)) ((Finset.range i).image xNat) := by
            calc Bseq (i + 1) = Bseq (i + 1) ∪ A i := (Finset.union_eq_left.2 hsub_succ).symm
              _ = (Bseq (i + 1) \ A i) ∪ A i := Finset.sdiff_union_self_eq_union.symm
              _ = insert (xNat (i + 1)) ((Finset.range i).image xNat) := by rw [hdiff_succ, ihA, Finset.singleton_union]
          have hnot_mem : xNat (i + 1) ∉ A i := by
            have hmem : xNat (i + 1) ∈ Bseq (i + 1) \ A i := by
              rw [hdiff_succ]; exact mem_singleton_self _
            exact (mem_sdiff.1 hmem).2
          have hne_prev : xNat i ≠ xNat (i + 1) := by
            intro heq
            apply (hA1 (i + 1) (by omega) hip).1
            rw [hA_succ, hB_succ, ← heq]
            ext c
            simp only [mem_image, mem_range, mem_insert]
            constructor
            · rintro ⟨j, hj, rfl⟩
              by_cases hji : j < i
              · right; exact ⟨j, hji, rfl⟩
              · left; have hji_eq : j = i := by omega
                rw [hji_eq]
            · rintro (rfl | ⟨j, hj, rfl⟩)
              · exact ⟨i, by omega, rfl⟩
              · exact ⟨j, by omega, rfl⟩
          have hInj_succ : ∀ j < i + 1, xNat j ≠ xNat (i + 1) := by
            intro j hj
            by_cases hji : j < i
            · intro heq
              apply hnot_mem
              rw [ihA, ← heq]
              exact mem_image.2 ⟨j, mem_range.2 hji, rfl⟩
            · have : j = i := by omega
              rw [this]; exact hne_prev
          exact ⟨hA_succ, hB_succ, hInj_succ⟩
    let x : Fin p → Fin p := fun i => xNat i.val
    have hx_inj : Function.Injective x := by
      intro a b hab
      by_cases hlt : a.val < b.val
      · exfalso
        have hbp : b.val ≤ p - 1 := by omega
        have hb1 : 1 ≤ b.val := by omega
        exact (hAB_form b.val hb1 hbp).2.2 a.val hlt hab
      · by_cases hgt : b.val < a.val
        · exfalso
          have hap : a.val ≤ p - 1 := by omega
          have ha1 : 1 ≤ a.val := by omega
          exact (hAB_form a.val ha1 hap).2.2 b.val hgt hab.symm
        · exact Fin.ext (by omega)
    have hx_bij : Function.Bijective x := (Finite.injective_iff_bijective).1 hx_inj
    let ex : Equiv.Perm (Fin p) := Equiv.ofBijective x hx_bij
    refine ⟨x, hx_bij.2, fun y => ?_⟩
    have hsub : B ⊆ Finset.univ.filter (NearWord x) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and]
      have hybij : Function.Bijective y := (Finite.surjective_iff_bijective).1 (hsurj y hy)
      let σ : Equiv.Perm (Fin p) := (Equiv.ofBijective y hybij).trans ex.symm
      refine ⟨σ, ?_, fun i => ?_⟩
      · intro j
        have h_upper : (σ j).val ≤ j.val + 1 := by
          by_cases hj : j.val + 1 < p
          · let i := j.val + 1
            have hi1 : 1 ≤ i := by omega
            have hip : i ≤ p - 1 := by omega
            let u : Fin i → Fin p := fun r => y ⟨r.val, by omega⟩
            have hu : u ∈ GoodPref B i (by omega) := by
              simp only [GoodPref, mem_filter, mem_univ, true_and]
              exact ⟨y, hy, fun _ => rfl⟩
            have himg_mem : prefImg u ∈ ISet B i (by omega) := mem_image.2 ⟨u, hu, rfl⟩
            have hcov := (hA1 i hi1 hip).2.1 (prefImg u) himg_mem
            have hyj_mem : y j ∈ prefImg u := by
              simp only [prefImg, mem_image, mem_univ, true_and]
              exact ⟨⟨j.val, by dsimp [i]; omega⟩, congrArg y (Fin.ext rfl)⟩
            have hyj_x : y j = x (σ j) := (ex.apply_symm_apply (y j)).symm
            rw [hyj_x] at hyj_mem
            rcases hcov with heqA | heqB
            · rw [heqA, (hAB_form i hi1 hip).1] at hyj_mem
              simp only [mem_image, mem_range] at hyj_mem
              obtain ⟨r, hr, hrx⟩ := hyj_mem
              have hrx' : x ⟨r, by omega⟩ = x (σ j) := hrx
              have hr_eq : r = (σ j).val := congrArg Fin.val (hx_inj hrx')
              omega
            · rw [heqB, (hAB_form i hi1 hip).2.1] at hyj_mem
              simp only [mem_insert, mem_image, mem_range] at hyj_mem
              rcases hyj_mem with hlast | ⟨r, hr, hrx⟩
              · have hlast' : x ⟨i, by omega⟩ = x (σ j) := hlast.symm
                have h_eq : i = (σ j).val := congrArg Fin.val (hx_inj hlast')
                omega
              · have hrx' : x ⟨r, by omega⟩ = x (σ j) := hrx
                have hr_eq : r = (σ j).val := congrArg Fin.val (hx_inj hrx')
                omega
          · have := (σ j).isLt; omega
        have h_lower : j.val ≤ (σ j).val + 1 := by
          by_cases hj : j.val ≤ 1
          · omega
          · let i := j.val
            have hi1 : 1 ≤ i := by omega
            have hip : i ≤ p - 1 := by omega
            let u : Fin i → Fin p := fun r => y ⟨r.val, by omega⟩
            have hu : u ∈ GoodPref B i (by omega) := by
              simp only [GoodPref, mem_filter, mem_univ, true_and]
              exact ⟨y, hy, fun _ => rfl⟩
            have himg_mem : prefImg u ∈ ISet B i (by omega) := mem_image.2 ⟨u, hu, rfl⟩
            have hcov := (hA1 i hi1 hip).2.1 (prefImg u) himg_mem
            have hsub_rng : (Finset.range (i - 1)).image xNat ⊆ prefImg u := by
              rcases hcov with heqA | heqB
              · rw [heqA, (hAB_form i hi1 hip).1]
                intro c hc
                simp only [mem_image, mem_range] at hc ⊢
                obtain ⟨r, hr, rfl⟩ := hc
                exact ⟨r, by omega, rfl⟩
              · rw [heqB, (hAB_form i hi1 hip).2.1]
                exact Finset.subset_insert _ _
            by_contra hlt
            have hσ_lt : (σ j).val < i - 1 := by omega
            have hx_mem : x (σ j) ∈ (Finset.range (i - 1)).image xNat := by
              simp only [mem_image, mem_range]
              exact ⟨(σ j).val, hσ_lt, rfl⟩
            have hymem := hsub_rng hx_mem
            simp only [prefImg, mem_image, mem_univ, true_and] at hymem
            obtain ⟨r, hr⟩ := hymem
            have hyj_x : y j = x (σ j) := (ex.apply_symm_apply (y j)).symm
            have hyeq : y ⟨r.val, by omega⟩ = y j := hr.trans hyj_x.symm
            have hrj : r.val = j.val := congrArg Fin.val (hybij.1 hyeq)
            have := r.isLt
            omega
        unfold Nat.dist; omega
      · change y i = ex (ex.symm (y i))
        exact (ex.apply_symm_apply (y i)).symm
    have hcardN : (Finset.univ.filter (NearWord x)).card = Nat.fib (p + 1) :=
      card_nearWord x hx_bij.2 _ (fun z => by simp)
    have heq : B = Finset.univ.filter (NearWord x) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    constructor
    · intro hy; have hy' : y ∈ Finset.univ.filter (NearWord x) := heq ▸ hy
      simpa using hy'
    · intro hy; rw [heq]; simpa using hy

end ReaderAnalysis

end ThreeState

end PEqualNP.Outside.L_lib_2991

theorem PEqualNP.Outside.L_lib_2991 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
  let reader := fun (q : Nat) (out : Word → Prop) =>
    ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (reject : Fin q → Prop),
      ∀ x : Word, out x ↔ reject ((List.range p).foldl
        (fun state i => stepAt i state (x (Fin.ofNat p i))) start)
  let near := fun (x y : Word) => ∃ σ : Equiv.Perm V,
    (∀ i : V, Nat.dist (σ i).val i.val ≤ 1) ∧ ∀ i : V, y i = x (σ i)
  let soundFamily := fun (B : Finset Word) =>
    reader 3 (fun x => x ∈ B) ∧ ∀ x ∈ B, ¬ F x
  ∀ B : Finset Word,
    (soundFamily B → B.card ≤ Nat.fib (p+1)) ∧
    ((soundFamily B ∧ B.card = Nat.fib (p+1)) ↔
      ∃ x : Word, ¬ F x ∧ ∀ y : Word, y ∈ B ↔ near x y)) := by
  classical
  intro k n p m V h bottom fits F Word reader near soundFamily B
  have hp2 : 2 ≤ p := show 2 ≤ 2 * (k + 1) by omega
  have hp3 : p ≠ 3 := show 2 * (k + 1) ≠ 3 by omega
  let _instP : NeZero p := ⟨by omega⟩
  have hF0 : ∀ x : Word, F x ↔ ¬ Function.Surjective x :=
    fun x => PEqualNP.Outside.L_lib_2991.physIff k x
  have hF : ∀ x : Word, ¬ F x ↔ Function.Surjective x := fun x =>
    (not_congr (hF0 x)).trans not_not
  have hsound : ∀ B' : Finset Word, soundFamily B' ↔
      (∃ (start : Fin 3) (stepAt : ℕ → Fin 3 → Fin p → Fin 3) (reject : Fin 3 → Prop),
        ∀ x : Word, x ∈ B' ↔ reject ((List.range p).foldl
          (fun state i => stepAt i state (x (Fin.ofNat p i))) start)) ∧
      (∀ x ∈ B', Function.Surjective x) := fun B' => by
    constructor
    · rintro ⟨hr, hs⟩; exact ⟨hr, fun x hx => (hF x).1 (hs x hx)⟩
    · rintro ⟨hr, hs⟩; exact ⟨hr, fun x hx => (hF x).2 (hs x hx)⟩
  constructor
  · intro hs
    obtain ⟨hr, hsurj⟩ := (hsound B).1 hs
    exact PEqualNP.Outside.L_lib_2991.ThreeState.soundFamily_card_le hp2 hp3 B hr hsurj
  · constructor
    · rintro ⟨hs, hcard⟩
      obtain ⟨hr, hsurj⟩ := (hsound B).1 hs
      obtain ⟨x, hx, hnear⟩ := PEqualNP.Outside.L_lib_2991.ThreeState.soundFamily_eq_iff hp2 hp3 B hr hsurj hcard
      exact ⟨x, (hF x).2 hx, hnear⟩
    · rintro ⟨x, hFx, hnear⟩
      have hx : Function.Surjective x := (hF x).1 hFx
      have hcard : B.card = Nat.fib (p + 1) :=
        PEqualNP.Outside.L_lib_2991.ThreeState.card_nearWord x hx B hnear
      refine ⟨(hsound B).2 ⟨?_, fun y hy => ?_⟩, hcard⟩
      · obtain ⟨start, stepAt, reject, hrun⟩ :=
          PEqualNP.Outside.L_lib_2991.ThreeState.reader_nearWord x hx
        exact ⟨start, stepAt, reject, fun y => (hnear y).trans (hrun y)⟩
      · obtain ⟨σ, _, hyσ⟩ := (hnear y).1 hy
        intro c
        obtain ⟨i, rfl⟩ := hx c
        exact ⟨σ.symm i, by rw [hyσ, σ.apply_symm_apply]⟩
