import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3078.Physics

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

end PEqualNP.Outside.L_lib_3078.Physics

namespace PEqualNP.Outside.L_lib_3078.Physics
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

end PEqualNP.Outside.L_lib_3078.Physics

namespace PEqualNP.Outside.L_lib_3078.Scan

variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Word (V : Type*) := V → V

def cut (order : ℕ → V) (i : ℕ) : Finset V := (Finset.range i).image order

omit [Fintype V] in
theorem cut_succ (order : ℕ → V) (i : ℕ) : cut order (i+1)=insert (order i) (cut order i) := by
  simp [cut,Finset.range_add_one]

def splice (S : Finset V) (x y : Word V) : Word V := fun v => if v∈S then x v else y v

def row (S : Finset V) (T : Word V → Prop) (x : Word V) : Set (Word V) :=
  {z | T (splice S x z)}

open scoped Classical in
noncomputable def rows (S : Finset V) (T : Word V → Prop) : Finset (Set (Word V)) :=
  Finset.univ.image (row S T)

theorem mem_rows (S : Finset V) (T : Word V → Prop) (x : Word V) : row S T x∈rows S T :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

omit [Fintype V] in
theorem extendRow (T : Word V → Prop) {S : Finset V} {d : V} (fresh : d∉S) (v : V) {x x' : Word V}
    (eq : row S T x=row S T x') :
    row (insert d S) T (Function.update x d v) = row (insert d S) T (Function.update x' d v) := by
  classical
  have past (x y : Word V) : splice (insert d S) (Function.update x d v) y = splice S x (Function.update y d v) := by
    funext k
    by_cases ek : k=d
    · subst k; simp [splice,fresh]
    · simp [splice,ek]
  ext y
  change T (splice (insert d S) (Function.update x d v) y) ↔ T (splice (insert d S) (Function.update x' d v) y)
  rw [past,past]
  exact Set.ext_iff.mp eq (Function.update y d v)

def executable (len q : ℕ) (order : ℕ → V) (T : Word V → Prop) : Prop :=
  ∃ (start : Fin q) (stepAt : ℕ → Fin q → V → Fin q) (yes : Fin q → Prop),
    ∀ x : Word V, T x ↔ yes ((List.range len).foldl (fun p i => stepAt i p (x (order i))) start)

theorem build (len q : ℕ) (order : ℕ → V) (T : Word V → Prop)
    (fresh : ∀ i<len, order i∉cut order i) (doneCut : cut order len=Finset.univ)
    (width : ∀ i≤len, (rows (cut order i) T).card≤q) : executable len q order T := by
  classical
  let R (i : ℕ) := ↥(rows (cut order i) T)
  let elem (i : ℕ) (x : Word V) : R i := ⟨row (cut order i) T x,mem_rows _ _ _⟩
  let code (i : ℕ) (h : i≤len) : R i ↪ Fin q := (Fintype.equivFin (R i)).toEmbedding.trans (Fin.castLEEmb (by simpa [R] using width i h))
  let start : Fin q := code 0 (by omega) (elem 0 id)
  let step (i : ℕ) (z : Fin q) (v : V) : Fin q := if hi : i<len then
    if e : ∃ x : Word V, code i hi.le (elem i x)=z then
      code (i+1) hi (elem (i+1) (Function.update e.choose (order i) v))
    else start else start
  let yes (z : Fin q) := ∃ x : Word V, code len le_rfl (elem len x)=z ∧ T x
  refine ⟨start,step,yes,?_⟩
  intro x
  have run (i : ℕ) (hi : i≤len) : (List.range i).foldl (fun p j => step j p (x (order j))) start = code i hi (elem i x) := by
    induction i with
    | zero =>
      change code 0 hi (elem 0 id)=code 0 hi (elem 0 x)
      apply congrArg _; apply Subtype.ext
      have nilsplice (u v : Word V) : splice (cut order 0) u v=v := by funext j; simp [splice,cut]
      ext z
      change T (splice (cut order 0) id z) ↔ T (splice (cut order 0) x z)
      rw [nilsplice,nilsplice]
    | succ i ih =>
      have w : i<len := hi
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih w.le]
      let P (z : Word V) := code i w.le (elem i z)=code i w.le (elem i x)
      have witness : ∃ z, P z := ⟨x,rfl⟩
      change step i (code i w.le (elem i x)) (x (order i)) = _
      dsimp only [step]; rw [dite_eq_left w,dite_eq_left witness]
      apply congrArg _; apply Subtype.ext
      have a : row (cut order i) T witness.choose=row (cut order i) T x :=
        congrArg Subtype.val ((code i w.le).injective witness.choose_spec)
      change row (cut order (i+1)) T (Function.update witness.choose (order i) (x (order i)))=row (cut order (i+1)) T x
      rw [cut_succ]
      have e := extendRow T (fresh i w) (x (order i)) a
      simpa only [Function.update_eq_self] using e
  rw [run len le_rfl]
  constructor
  · intro h; exact ⟨x,rfl,h⟩
  · rintro ⟨z,eq,zT⟩
    have e : row (cut order len) T z=row (cut order len) T x := congrArg Subtype.val ((code len le_rfl).injective eq)
    rw [doneCut] at e
    have h := Set.ext_iff.mp e id
    change T (splice Finset.univ z id) ↔ T (splice Finset.univ x id) at h
    have whole (v : Word V) : splice Finset.univ v id=v := by funext i; simp [splice]
    simpa only [whole] using h.mp (by simpa only [whole] using zT)

end PEqualNP.Outside.L_lib_3078.Scan

namespace PEqualNP.Outside.L_lib_3078.Scan

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem split_image (S : Finset V) (x y : Word V) (hx : Function.Injective x) (hy : Function.Injective y)
    (h : Function.Surjective (splice S x y)) : S.image x = S.image y := by
  apply Eq.symm; apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨t,ht⟩ := h (y u)
    by_cases hh : t∈S
    · exact Finset.mem_image.mpr ⟨t,hh,by simpa [splice,hh] using ht⟩
    · have := hy (by simpa [splice,hh] using ht)
      exact (hh (this ▸ hu)).elim
  · simp [Finset.card_image_of_injective S hx,Finset.card_image_of_injective S hy]

omit [Fintype V] in
theorem cut_collision {len q t : ℕ} (order : ℕ → V) (D : Word V → Prop) (exec : executable len q order D)
    (ht : t≤len)
    (suffix : ∀ j, t≤j → j<len → order j∉cut order t) :
    ∃ state : Word V → Fin q, ∀ x y, state x=state y → (D (splice (cut order t) x y) ↔ D y) := by
  obtain ⟨start,step,yes,hD⟩ := exec
  let run (i : ℕ) (x : Word V) := (List.range i).foldl (fun p j => step j p (x (order j))) start
  have next (i : ℕ) (x : Word V) : run (i+1) x=step i (run i x) (x (order i)) := by
    simp [run,List.range_succ,List.foldl_append]
  refine ⟨run t,?_⟩
  intro x y e
  let z := splice (cut order t) x y
  have before (i : ℕ) (hi : i≤t) : run i z=run i x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hm : order i∈cut order t := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
      rw [next,next,ih (by omega)]
      simp [z,splice,hm]
  have after (i : ℕ) (lo : t ≤ i) (hi : i≤len) : run i z=run i y := by
    induction i,lo using Nat.le_induction with
    | base => exact (before t le_rfl).trans e
    | succ i lo ih =>
      rw [next,next,ih (by omega)]
      simp [z,splice,suffix i lo (by omega)]
  exact (hD z).trans (((congrArg yes (after len ht le_rfl)).to_iff).trans (hD y).symm)

theorem lower_image {len q t : ℕ} (order : ℕ → V) (D : Word V → Prop) (exec : executable len q order D)
    (ht : t≤len) (suffix : ∀ j, t≤j → j<len → order j∉cut order t)
    (surj : ∀ z, D z → Function.Surjective z) {I : Type*} [Fintype I]
    (w : I → Word V) (ok : ∀ i, D (w i))
    (different : Function.Injective (fun i => (cut order t).image (w i)))
    (two : ∃ u∈cut order t, ∃ v∈cut order t, u≠v) : Fintype.card I+1 ≤ q := by
  classical
  obtain ⟨state,collide⟩ := cut_collision order D exec ht suffix
  obtain ⟨u,hu,v,hv,ne⟩ := two
  let dead : Word V := fun _ => u
  let encode : Option I → Fin q := fun l => match l with
    | none => state dead
    | some i => state (w i)
  have nohit (i : I) : state dead≠state (w i) := by
    intro e
    have zon := surj _ ((collide _ _ e).mpr (ok i))
    have zi := (Finite.injective_iff_surjective.mpr zon)
    exact ne (zi (by simp [splice,hu,hv,dead]))
  have inj : Function.Injective encode := by
    intro i j e
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (nohit j e).elim
    | some i =>
      cases j with
      | none => exact (nohit i e.symm).elim
      | some j =>
        apply congrArg some; apply different
        exact split_image _ _ _ (Finite.injective_iff_surjective.mpr (surj _ (ok i)))
          (Finite.injective_iff_surjective.mpr (surj _ (ok j)))
          (surj _ ((collide _ _ e).mpr (ok j)))
  simpa using Fintype.card_le_of_injective encode inj

end PEqualNP.Outside.L_lib_3078.Scan

namespace PEqualNP.Outside.L_lib_3078.Scan

variable {V : Type*} [Fintype V] [DecidableEq V]

def legal (E : V → V → Prop) (x : Word V) := ∀ i, x (x i)=i ∧ (x i=i ∨ E i (x i))

omit [Fintype V] [DecidableEq V] in
theorem legal_bij {E : V → V → Prop} {x : Word V} (h : legal E x) : Function.Bijective x := by
  have inv : Function.Involutive x := fun i => (h i).1
  exact inv.bijective

omit [Fintype V] in
theorem row_eq_extension {E : V → V → Prop} {S : Finset V} {x z : Word V}
    (e : ∀ i∈S, x i=z i) : row S (legal E) x=row S (legal E) z := by
  ext y
  have hh : splice S x y=splice S z y := by
    funext v; by_cases hv : v∈S <;> simp [splice,hv,e v]
  change legal E (splice S x y) ↔ legal E (splice S z y)
  rw [hh]

omit [Fintype V] in
theorem row_eq_of_cross {E : V → V → Prop} {S : Finset V} {x z : Word V}
    (hx : legal E x) (hz : legal E z)
    (eq : ∀ i∈S, ∀ j, j∉S → (x i=j ↔ z i=j)) :
    row S (legal E) x=row S (legal E) z := by
  have one {x z : Word V} (hz : legal E z)
      (eq : ∀ i∈S, ∀ j, j∉S → (x i=j ↔ z i=j))
      (y : Word V) (h : legal E (splice S x y)) : legal E (splice S z y) := by
    intro v
    by_cases hv : v∈S
    · by_cases hvz : z v∈S
      · simpa [splice,hv,hvz] using hz v
      · have ev : x v=z v := (eq v hv (z v) hvz).mpr rfl
        simpa [splice,hv,ev,hvz] using h v
    · by_cases hvy : y v∈S
      · have he := h v
        simp only [splice,ite_eq_right hv,ite_eq_left hvy] at he ⊢
        exact ⟨(eq _ hvy _ hv).mp he.1,he.2⟩
      · simpa [splice,hv,hvy] using h v
  ext y
  exact ⟨one hz eq y,one hx (fun i hi j hj => (eq i hi j hj).symm) y⟩

def starMark (x : Word V) (c : V) (A : Finset V) : Option ↥A :=
  if h : x c∈A then some ⟨x c,h⟩ else none

theorem star_card {E : V → V → Prop} (S : Finset V) {I : Type*} [Fintype I] (c : I → V)
    (A : I → Finset V)
    (cover : ∀ u∈S, ∀ v, v∉S → E u v → ∃ i, (c i=u ∧ v∈A i) ∨ (c i=v ∧ u∈A i)) :
    (rows S (legal E)).card ≤ (∏ i, ((A i).card+1))+1 := by
  classical
  let Mark := (i:I) → Option ↥(A i)
  let mark (x : Word V) : Mark := fun i => starMark x (c i) (A i)
  have dir {x z : Word V} (hx : legal E x) (hz : legal E z) (eq : mark x=mark z)
      (u : V) (hu : u∈S) (v : V) (hv : v∉S) (he : x u=v) : z u=v := by
    have euv : E u v := by
      rcases (hx u).2 with e | e
      · exfalso; exact hv (by simpa [← he,e] using hu)
      · simpa [he] using e
    obtain ⟨i,hi⟩ := cover u hu v hv euv
    have hiEq := congrFun eq i
    change starMark x (c i) (A i) = starMark z (c i) (A i) at hiEq
    have obs : ∀ (o : V), x (c i)=o → o∈A i → z (c i)=o := by
      intro o ex ho
      by_cases h : z (c i)∈A i
      · simp [starMark,ex,ho,h] at hiEq
        exact hiEq.symm
      · simp [starMark,ex,ho,h] at hiEq
    rcases hi with ⟨hcu,hvA⟩ | ⟨hcv,huA⟩
    · simpa [hcu] using obs v (hcu ▸ he) hvA
    · have hxv : x v=u := by simpa [he] using (hx u).1
      have hzv : z v=u := by simpa [hcv] using obs u (hcv ▸ hxv) huA
      simpa [hzv] using (hz v).1
  let R := ↥(rows S (legal E))
  let live (r : R) := ∃ x, legal E x ∧ row S (legal E) x=r.val
  let code (r : R) : Option Mark := if h : live r then some (mark h.choose) else none
  have empty (r : R) (hr : ¬live r) : r.val=∅ := by
    obtain ⟨x,_,ex⟩ := Finset.mem_image.mp r.property
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    rw [← ex] at hy
    exact hr ⟨splice S x y,hy,(row_eq_extension (fun i hi => by simp [splice,hi])).trans ex⟩
  have inj : Function.Injective code := by
    intro r t h
    apply Subtype.ext
    by_cases hr : live r <;> by_cases ht : live t
    · have e : mark hr.choose=mark ht.choose := by simpa [code,hr,ht] using h
      rw [← hr.choose_spec.2,← ht.choose_spec.2]
      apply row_eq_of_cross hr.choose_spec.1 ht.choose_spec.1
      intro u hu v hv
      exact ⟨dir hr.choose_spec.1 ht.choose_spec.1 e u hu v hv,
        dir ht.choose_spec.1 hr.choose_spec.1 e.symm u hu v hv⟩
    · simp [code,hr,ht] at h
    · simp [code,hr,ht] at h
    · rw [empty r hr,empty t ht]
  simpa [R,Mark,Fintype.card_pi] using Fintype.card_le_of_injective code inj

end PEqualNP.Outside.L_lib_3078.Scan

namespace PEqualNP.Outside.L_lib_3078.Scan

variable {V : Type*} [Fintype V] [DecidableEq V]

def supports (E : V → V → Prop) (S P : Finset V) (w : Word V) := legal E w ∧
    (∀ v, v∈P ↔ w v≠v) ∧ (∀ v∈P, v∈S ↔ w v∉S)

def feasible (E : V → V → Prop) (S P : Finset V) := ∃ w, supports E S P w

open scoped Classical in
noncomputable def patterns (E : V → V → Prop) (S C : Finset V) := C.powerset.filter (feasible E S)

omit [Fintype V] [DecidableEq V] in
theorem mem_patterns {E : V → V → Prop} {S C P : Finset V} :
    P∈patterns E S C ↔ P⊆C ∧ feasible E S P := by classical simp [patterns]

omit [Fintype V] [DecidableEq V] in
theorem empty_feasible (E : V → V → Prop) (S : Finset V) : feasible E S ∅ :=
  ⟨id,(fun _ => ⟨rfl,Or.inl rfl⟩),by simp,by simp⟩

omit [Fintype V] in
theorem pair_feasible {E : V → V → Prop} {S : Finset V} {u v : V}
    (eu : E u v) (ev : E v u) (hu : u∈S) (hv : v∉S) : feasible E S {u,v} := by
  classical
  have ne : u≠v := fun e => hv (e ▸ hu)
  refine ⟨Equiv.swap u v,?_,?_,?_⟩
  · intro w
    refine ⟨Equiv.swap_apply_self ..,?_⟩
    by_cases hn : w=u
    · subst w; simp [eu]
    by_cases hm : w=v
    · subst w; simp [ev]
    · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hn hm)
  · simp [Equiv.swap_apply_ne_self_iff,ne]
  · intro w hw
    rcases (by simpa using hw : w=u ∨ w=v) with rfl|rfl <;> simp [hu,hv]

omit [Fintype V] in
theorem supports_image {E : V → V → Prop} {S P : Finset V} {w : Word V} (h : supports E S P w) (v : V) :
    v∈P ↔ (v∈S ∧ v∉S.image w) ∨ (v∉S ∧ v∈S.image w) := by
  have himage : v∈S.image w ↔ w v∈S := by
    constructor
    · intro hv; obtain ⟨t,ht,e⟩ := Finset.mem_image.mp hv
      simpa [← e,(h.1 t).1] using ht
    · intro hv; exact Finset.mem_image.mpr ⟨w v,hv,(h.1 v).1⟩
  rw [himage]
  by_cases hP : v∈P
  · have := h.2.2 v hP; tauto
  · have fixed : w v=v := by simpa using mt (h.2.1 v).mpr hP
    simp [hP,fixed]

theorem supports_image_inj {E : V → V → Prop} {S P Q : Finset V} {w z : Word V}
    (hp : supports E S P w) (hq : supports E S Q z) (e : S.image w=S.image z) : P=Q := by
  ext v
  rw [supports_image hp,supports_image hq,e]

omit [Fintype V] in
theorem join_feasible {E : V → V → Prop} {S P Q : Finset V} (hp : feasible E S P)
    (hq : feasible E S Q) (dis : Disjoint P Q) : feasible E S (P∪Q) := by
  classical
  obtain ⟨w,hl,hs,hc⟩ := hp
  obtain ⟨z,zl,zs,zc⟩ := hq
  let x (v : V) := if v∈P then w v else z v
  have win (v : V) (hv : v∈P) : w v∈P := (hs _).mpr fun e => (hs _).mp hv (e.symm.trans (hl v).1)
  have zin (v : V) (hv : v∈Q) : z v∈Q := (zs _).mpr fun e => (zs _).mp hv (e.symm.trans (zl v).1)
  have zno (v : V) (hv : v∉P) : z v∉P := by
    by_cases hh : v∈Q
    · exact fun h => Finset.disjoint_left.mp dis h (zin _ hh)
    · have fix : z v=v := by simpa using mt (zs _).mpr hh
      simpa [fix] using hv
  refine ⟨x,?_,?_,?_⟩
  · intro v
    by_cases hv : v∈P
    · simpa [x,hv,win v hv] using hl v
    · simpa [x,hv,zno v hv] using zl v
  · intro v; by_cases hv : v∈P
    · simp [x,hv,(hs v).mp hv]
    · simp [x,hv,zs v]
  · intro v hv; by_cases hh : v∈P
    · simpa [x,hh] using hc v hh
    · exact (by simpa [x,hh] using zc v (by simpa [hh] using hv))

theorem product_patterns (E : V → V → Prop) (S C B : Finset V) (dis : Disjoint C B) :
    (patterns E S C).card*(patterns E S B).card ≤ (patterns E S (C∪B)).card := by
  classical
  let A := patterns E S C
  let H := patterns E S B
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun r => r.1∪r.2)
  · rintro ⟨P,Q⟩ hr
    rcases Finset.mem_product.mp hr with ⟨p,q⟩
    rcases mem_patterns.mp p with ⟨pc,pw⟩
    rcases mem_patterns.mp q with ⟨qb,qw⟩
    exact mem_patterns.mpr ⟨Finset.union_subset_union pc qb,join_feasible pw qw (dis.mono pc qb)⟩
  · intro r hr t ht e
    obtain ⟨rp,rq⟩ := Finset.mem_product.mp hr
    obtain ⟨tp,tq⟩ := Finset.mem_product.mp ht
    have eqp (P Q : Finset V) (pc : P⊆C) (qb : Q⊆B) : (P∪Q)∩C = P := by
      ext v
      have dv : v∈C → v∉B := fun h => Finset.disjoint_left.mp dis h
      simp only [Finset.mem_inter,Finset.mem_union]; have hpv : v∈P → v∈C := fun h => pc h; have hqv : v∈Q → v∈B := fun h => qb h; tauto
    have eqq (P Q : Finset V) (pc : P⊆C) (qb : Q⊆B) : (P∪Q)∩B = Q := by
      ext v
      have dv : v∈C → v∉B := fun h => Finset.disjoint_left.mp dis h
      simp only [Finset.mem_inter,Finset.mem_union]; have hpv : v∈P → v∈C := fun h => pc h; have hqv : v∈Q → v∈B := fun h => qb h; tauto
    apply Prod.ext
    · simpa only [eqp _ _ (mem_patterns.mp rp).1 (mem_patterns.mp rq).1,
        eqp _ _ (mem_patterns.mp tp).1 (mem_patterns.mp tq).1] using congrArg (·∩C) e
    · simpa only [eqq _ _ (mem_patterns.mp rp).1 (mem_patterns.mp rq).1,
        eqq _ _ (mem_patterns.mp tp).1 (mem_patterns.mp tq).1] using congrArg (·∩B) e

theorem lower_patterns {len q t : ℕ} (order : ℕ → V) (D : Word V → Prop) (E : V → V → Prop)
    (exec : executable len q order D) (ht : t≤len) (suffix : ∀ j, t≤j → j<len → order j∉cut order t)
    (contains : ∀ w, legal E w → D w) (surj : ∀ z, D z → Function.Surjective z) (C : Finset V)
    (two : ∃ u∈cut order t, ∃ v∈cut order t, u≠v) : (patterns E (cut order t) C).card+1≤q := by
  classical
  let I := ↥(patterns E (cut order t) C)
  have fe (i : I) := (mem_patterns.mp i.property).2
  have h := lower_image order D exec ht suffix surj (fun i : I => (fe i).choose)
    (fun i => contains _ (fe i).choose_spec.1)
    (fun i j e => Subtype.ext (supports_image_inj (fe i).choose_spec (fe j).choose_spec e)) two
  simpa [I] using h

end PEqualNP.Outside.L_lib_3078.Scan

namespace PEqualNP.Outside.L_lib_3078.Scan

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Frame (E : V → V → Prop) (a : ℕ) (v : V) (C : Finset V) where
  node : Fin a → V
  arm : Fin a → Finset V
  joined : ∀ u, u∈C ↔ u=v ∨ ∃ i, u∈arm i
  root_out : ∀ i, v∉arm i
  disjoint : ∀ i j, i≠j → Disjoint (arm i) (arm j)
  node_mem : ∀ i, node i∈arm i
  edges : ∀ i, E v (node i) ∧ E (node i) v

inductive Rooted (E : V → V → Prop) (a : ℕ) : ℕ → V → Finset V → Prop where
  | leaf (v) : Rooted E a 0 v {v}
  | branch {h v C} (f : Frame E a v C) (children : ∀ i, Rooted E a h (f.node i) (f.arm i)) :
      Rooted E a (h+1) v C

def crossing (E : V → V → Prop) (S P : Finset V) := ∃ u∈S, ∃ v, v∉S ∧ E u v ∧ E v u ∧ P={u,v}

theorem crossing_feasible {E : V → V → Prop} {S P : Finset V} (hp : crossing E S P) : feasible E S P := by
  obtain ⟨u,hu,v,hv,e,e',rfl⟩ := hp
  exact pair_feasible e e' hu hv

omit [Fintype V] in
theorem crossing_pair {E : V → V → Prop} {S : Finset V} {u v : V}
    (edge : E u v ∧ E v u) (side : (u∈S)↔(v∉S)) : crossing E S {u,v} := by
  by_cases h : u∈S
  · exact ⟨u,h,v,side.mp h,edge.1,edge.2,rfl⟩
  · have hv : v∈S := by tauto
    exact ⟨v,hv,u,h,edge.2,edge.1,Finset.pair_comm ..⟩

def connected (E : V → V → Prop) (u : V) (A : Finset V) :=
  ∀ S : Finset V, ∀ v∈A, (u∈S ↔ v∉S) → ∃ P⊆A, crossing E S P

theorem arm_cross {E : V → V → Prop} {a : ℕ} {root : V} {C S : Finset V}
    (f : Frame E a root C) (i : Fin a) (hc : connected E (f.node i) (f.arm i))
    (z : V) (hz : z∈f.arm i) (side : root∈S ↔ z∉S) :
    ∃ P, P⊆insert root (f.arm i) ∧ (∃ w∈P, w∈f.arm i) ∧ crossing E S P := by
  classical
  by_cases same : root∈S ↔ f.node i∈S
  · obtain ⟨P,hP,he⟩ := hc S z hz (same.symm.trans side)
    obtain ⟨u,hu,v,hv,e,e',h⟩ := he
    have mem : u∈P := by simp [h]
    exact ⟨P,hP.trans (Finset.subset_insert ..),⟨u,mem,hP mem⟩,u,hu,v,hv,e,e',h⟩
  · refine ⟨{root,f.node i},?_,⟨f.node i,by simp,f.node_mem i⟩,crossing_pair (f.edges i) (by tauto)⟩
    simp [f.node_mem i]

theorem rooted_connected {E : V → V → Prop} {a h : ℕ} {root : V} {C : Finset V}
    (r : Rooted E a h root C) : connected E root C := by
  induction r with
  | leaf u =>
    intro S v hv e; have ev : v=u := by simpa using hv
    subst v; tauto
  | @branch h u C f ch ih =>
    intro S z hz side
    rcases (f.joined z).mp hz with rfl|⟨i,hi⟩
    · tauto
    · obtain ⟨P,hp,_,he⟩ := arm_cross f i (ih i) z hi side
      refine ⟨P,?_,he⟩
      intro t ht
      have := hp ht
      apply (f.joined t).mpr
      rcases Finset.mem_insert.mp this with e|e
      · exact Or.inl e
      · exact Or.inr ⟨i,e⟩

theorem many_pairs {E : V → V → Prop} {S C : Finset V} {n : ℕ} (P : Fin n → Finset V)
    (pin : ∀ i, P i⊆C) (he : ∀ i, crossing E S (P i)) (different : Function.Injective P) :
    n+1≤(patterns E S C).card := by
  classical
  let encode (i : Option (Fin n)) : ↥(patterns E S C) :=
    match i with
    | none => ⟨∅,mem_patterns.mpr ⟨by simp,empty_feasible E S⟩⟩
    | some j => ⟨P j,mem_patterns.mpr ⟨pin j,crossing_feasible (he j)⟩⟩
  have ne (j : Fin n) : P j≠∅ := by
    obtain ⟨_,_,_,_,_,_,e⟩ := he j; simp [e]
  have inj : Function.Injective encode := by
    intro i j h
    have e := congrArg Subtype.val h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some v => exact (ne v e.symm).elim
    | some u =>
      cases j with
      | none => exact (ne u e).elim
      | some v => exact congrArg some (different e)
  simpa using Fintype.card_le_of_injective encode inj

theorem patterns_mono (E : V → V → Prop) (S : Finset V) {A B : Finset V} (h : A⊆B) :
    patterns E S A⊆patterns E S B := by
  intro P hp
  have e := mem_patterns.mp hp
  exact mem_patterns.mpr ⟨e.1.trans h,e.2⟩

theorem arm_count {E : V → V → Prop} {a n : ℕ} {root : V} {C S : Finset V}
    (f : Frame E a root C) (B : Finset V) (js : Fin n ↪ Fin a)
    (cover : ∀ i, insert root (f.arm (js i))⊆B)
    (hc : ∀ i, connected E (f.node (js i)) (f.arm (js i)))
    (side : ∀ i, ∃ z∈f.arm (js i), root∈S ↔ z∉S) :
    n+1≤(patterns E S B).card := by
  classical
  have each (i : Fin n) : ∃ P, P⊆insert root (f.arm (js i)) ∧ (∃ w∈P, w∈f.arm (js i)) ∧ crossing E S P := by
    obtain ⟨z,hz,ze⟩ := side i
    exact arm_cross f (js i) (hc i) z hz ze
  choose P hp privatePoint he using each
  apply many_pairs P (fun i => (hp i).trans (cover i)) he
  intro i j eq
  by_contra ij
  obtain ⟨z,hz,zi⟩ := privatePoint i
  have zj := hp j (eq ▸ hz)
  rcases Finset.mem_insert.mp zj with rfl|zj
  · exact f.root_out _ zi
  · exact Finset.disjoint_left.mp (f.disjoint _ _ (fun e => ij (js.injective e))) zi zj

end PEqualNP.Outside.L_lib_3078.Scan

namespace PEqualNP.Outside.L_lib_3078.Scan

variable {V : Type*} [Fintype V] [DecidableEq V]

def below (r : V → ℕ) (t : ℕ) := Finset.univ.filter (fun i => r i < t)

omit [DecidableEq V] in
@[simp] theorem mem_below {r : V → ℕ} {t : ℕ} {v : V} : v∈below r t ↔ r v < t := by simp [below]

def bigcut (E : V → V → Prop) (C : Finset V) (r : V → ℕ) (p n : ℕ) := ∃ t ≤ p,
  n  ≤  (patterns E (below r t) C).card ∧
  (∃ u∈C, u∈below r t ∧ ∃ v∈C, v∈below r t ∧ u≠v) ∧
  (∃ w∈C, w∉below r t)

def band {a : ℕ} (e : Equiv.Perm (Fin a)) (b n : ℕ) (h : b+n ≤ a) : Fin n ↪ Fin a where
  toFun := fun i => e ⟨b+i.val,by omega⟩
  inj' := fun i j eq => Fin.ext (by have e' := congrArg Fin.val (e.injective eq); dsimp at e'; omega)

omit [Fintype V] [DecidableEq V] in
theorem node_injective {E : V → V → Prop} {a : ℕ} {root : V} {C : Finset V} (f : Frame E a root C) :
    Function.Injective f.node := by
  intro i j eq; by_contra h
  exact Finset.disjoint_left.mp (f.disjoint i j h) (f.node_mem i) (eq.symm ▸ f.node_mem j)

theorem median_base {E : V → V → Prop} {s p : ℕ} {root : V} {C : Finset V} (hs : 1 ≤ s)
    (f : Frame E (2*s+1) root C) (conn : ∀ i, connected E (f.node i) (f.arm i))
    (r : V → ℕ) (ri : Function.Injective r) (rp : ∀ v, r v < p) : bigcut E C r p (s+2) := by
  classical
  let rank (i : Fin (2*s+1)) := r (f.node i)
  let e := Tuple.sort rank
  let mid : Fin (2*s+1) := ⟨s,by omega⟩
  let pivot := f.node (e mid)
  have mr : Monotone (rank ∘ e) := Tuple.monotone_sort rank
  have sr : StrictMono (rank ∘ e) :=
    mr.strictMono_of_injective ((ri.comp (node_injective f)).comp e.injective)
  have inc (i) : f.arm i⊆C := fun v hv => (f.joined v).mpr (Or.inr ⟨i,hv⟩)
  have rc : root∈C := (f.joined _).mpr (Or.inl rfl)
  have cov (i) : insert root (f.arm i)⊆C := Finset.insert_subset rc (inc i)
  have rcne : root≠pivot := fun h => f.root_out (e mid) (by simpa only [h,pivot] using f.node_mem (e mid))
  have rne : r root≠r pivot := fun h => rcne (ri h)
  by_cases hr : r root < r pivot
  · let t := r pivot
    let J := band e s (s+1) (by omega)
    have side (i : Fin (s+1)) : ∃ z∈f.arm (J i), root∈below r t ↔ z∉below r t := by
      refine ⟨f.node (J i),f.node_mem _,?_⟩
      have m : r pivot ≤ r (f.node (J i)) := mr (show mid ≤ (⟨s+i.val,by omega⟩ : Fin _) from by apply Fin.le_iff_val_le_val.mpr; dsimp [mid]; omega)
      simp [t,hr,not_lt.mpr m]
    have lb := arm_count f C J (fun i => cov _) (fun i => conn _) side
    let idx : Fin (2*s+1) := ⟨0,by omega⟩
    have idx_lt : idx < mid := by apply Fin.lt_def.mpr; dsimp [idx,mid]; omega
    have first : r (f.node (e idx)) < r pivot := sr idx_lt
    have fd : root≠f.node (e idx) := fun h => f.root_out (e idx) (by simpa only [h] using f.node_mem (e idx))
    exact ⟨t,(rp pivot).le,lb,⟨root,rc,mem_below.mpr hr,f.node (e idx),inc _ (f.node_mem _),
      mem_below.mpr first,fd⟩,pivot,inc _ (f.node_mem _),by simp [t]⟩
  · let t := r pivot+1
    let J := band e 0 (s+1) (by omega)
    have root_late : ¬r root < t := by dsimp [t]; omega
    have side (i : Fin (s+1)) : ∃ z∈f.arm (J i), root∈below r t ↔ z∉below r t := by
      refine ⟨f.node (J i),f.node_mem _,?_⟩
      have m : r (f.node (J i)) ≤ r pivot := mr (show (⟨0+i.val,by omega⟩ : Fin _) ≤ mid from by apply Fin.le_iff_val_le_val.mpr; dsimp [mid]; omega)
      simp [root_late,t,show r (f.node (J i)) < r pivot+1 by omega]
    have lb := arm_count f C J (fun i => cov _) (fun i => conn _) side
    let i : Fin (s+1) := ⟨0,by omega⟩
    let j : Fin (s+1) := ⟨1,by omega⟩
    have early (z : Fin (s+1)) : f.node (J z)∈below r t := by
      apply mem_below.mpr
      have m : r (f.node (J z)) ≤ r pivot := mr (show (⟨0+z.val,by omega⟩ : Fin _) ≤ mid from by apply Fin.le_iff_val_le_val.mpr; dsimp [mid]; omega)
      dsimp [t]; omega
    have ne : f.node (J i)≠f.node (J j) := fun e => (by decide : (0:ℕ)≠1) (congrArg Fin.val (J.injective ((node_injective f) e)))
    exact ⟨t,rp pivot,lb,⟨_,inc _ (f.node_mem _),early i,_,inc _ (f.node_mem _),early j,ne⟩,
      root,rc,by simpa using root_late⟩

end PEqualNP.Outside.L_lib_3078.Scan

namespace PEqualNP.Outside.L_lib_3078.Scan

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem median_step {E : V → V → Prop} {s p m : ℕ} {root : V} {C : Finset V}
    (f : Frame E (2*s+1) root C) (conn : ∀ i, connected E (f.node i) (f.arm i))
    (r : V → ℕ) (ih : ∀ i, bigcut E (f.arm i) r p m) : bigcut E C r p (m*(s+1)) := by
  classical
  choose ts bounded lb passed pending using ih
  let e := Tuple.sort ts
  let md : Fin (2*s+1) := ⟨s,by omega⟩
  let j := e md
  let t := ts j
  let S := below r t
  let B := C \ f.arm j
  have mr : Monotone (ts ∘ e) := Tuple.monotone_sort ts
  have inc (i) : f.arm i⊆C := fun v hv => (f.joined v).mpr (Or.inr ⟨i,hv⟩)
  have rc : root∈C := (f.joined _).mpr (Or.inl rfl)
  have cov (i) (hi : i≠j) : insert root (f.arm i)⊆B := by
    intro u hu
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · rcases Finset.mem_insert.mp hu with rfl|h
      · exact rc
      · exact inc i h
    · rcases Finset.mem_insert.mp hu with rfl|h
      · exact f.root_out j
      · exact Finset.disjoint_left.mp (f.disjoint i j hi) h
  have incB : s+1 ≤ (patterns E S B).card := by
    by_cases read : root∈S
    · let J := band e (s+1) s (by omega)
      have hj (i : Fin s) : j≠J i := fun eq => by
        have ee := congrArg Fin.val (e.injective eq)
        dsimp [md] at ee; omega
      apply arm_count f B J (fun i => cov (J i) (hj i).symm) (fun i => conn _)
      intro i
      obtain ⟨u,hu,hr⟩ := pending (J i)
      have time : t ≤ ts (J i) := mr (show md ≤ (⟨s+1+i.val,by omega⟩ : Fin _) from by apply Fin.le_iff_val_le_val.mpr; dsimp [md]; omega)
      have nr : u∉S := fun h => hr (mem_below.mpr ((mem_below.mp h).trans_le time))
      exact ⟨u,hu,by simp [read,nr]⟩
    · let J := band e 0 s (by omega)
      have hj (i : Fin s) : J i≠j := fun eq => by
        have ee := congrArg Fin.val (e.injective eq)
        dsimp [md] at ee; omega
      apply arm_count f B J (fun i => cov (J i) (hj i)) (fun i => conn _)
      intro i
      obtain ⟨u,hu,hr,_⟩ := passed (J i)
      have time : ts (J i) ≤ t := mr (show (⟨0+i.val,by omega⟩ : Fin _) ≤ md from by apply Fin.le_iff_val_le_val.mpr; dsimp [md]; omega)
      have nr : u∈S := mem_below.mpr ((mem_below.mp hr).trans_le time)
      exact ⟨u,hu,by simp [read,nr]⟩
  have d : Disjoint (f.arm j) B := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact (Finset.mem_sdiff.mp hv).2 hu
  have contained : f.arm j ∪ B ⊆ C := Finset.union_subset (inc j) Finset.sdiff_subset
  refine ⟨t,bounded j,((Nat.mul_le_mul (lb j) incB).trans (product_patterns E S _ _ d)).trans
    (Finset.card_le_card (patterns_mono E S contained)),?_,?_⟩
  · obtain ⟨u,hu,x,v,hv,y,ne⟩ := passed j
    exact ⟨u,inc j hu,x,v,inc j hv,y,ne⟩
  · obtain ⟨u,hu,x⟩ := pending j
    exact ⟨u,inc j hu,x⟩

theorem height_witness {E : V → V → Prop} {s p : ℕ} (hs : 1 ≤ s)
    (r : V → ℕ) (ri : Function.Injective r) (rp : ∀ v, r v < p) (h : ℕ) {root : V} {C : Finset V}
    (tree : Rooted E (2*s+1) (h+1) root C) : bigcut E C r p ((s+2)*(s+1)^h) := by
  induction h generalizing root C with
  | zero =>
    cases tree with
    | branch f children => simpa using median_base hs f (fun i => rooted_connected (children i)) r ri rp
  | succ h ih =>
    cases tree with
    | branch f children =>
      simpa [pow_succ,Nat.mul_assoc] using median_step f (fun i => rooted_connected (children i)) r (fun i => ih (children i))

end PEqualNP.Outside.L_lib_3078.Scan

namespace PEqualNP.Outside.L_lib_3078.Forest

def ar (s : ℕ) := 2*s+1

def count (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => 1+a*count a h

theorem count_formula (a h : ℕ) (ha : 2≤a) : count a h=(a^(h+1)-1)/(a-1) := by
  have aux (h : ℕ) : (a-1)*count a h+1=a^(h+1) := by
    induction h with
    | zero => simp [count]; omega
    | succ h ih =>
      rw [pow_succ _ (h+1),← ih,count]
      have ha' : a-1+1=a := by omega
      nlinarith only [ha']
  rw [← aux]; simp [Nat.mul_div_cancel_left _ (by omega : 0<a-1)]

abbrev Parts := List ℕ × List ℕ × List ℕ

def flat (t : Parts) := t.1 ++ t.2.1 ++ t.2.2

def part (s : ℕ) : ℕ → ℕ → Parts :=
  Nat.rec (fun v => ([], [v], []))
    (fun _ prev v =>
      let child := fun j => prev (ar s*v+1+j)
      let mid := child s
      (((List.range s).flatMap (fun j => flat (child j))) ++ mid.1,
       v :: mid.2.1,
       mid.2.2 ++ (List.range s).flatMap (fun j => flat (child (s+1+j)))))

def pre (a : ℕ) : ℕ → ℕ → List ℕ
  | 0,v => [v]
  | h+1,v => v :: (List.range' (a*v+1) a).flatMap (pre a h)

theorem flat_perm (s h v : ℕ) : (flat (part s h v)).Perm (pre (ar s) h v) := by
  induction h generalizing v with
  | zero => rfl
  | succ h ih =>
    let a := ar s; let b := a*v+1
    let f (j : ℕ) := flat (part s h (b+j))
    have split : List.range a=List.range s ++ [s] ++ (List.range s).map (s+1+·) := by
      rw [← List.range'_eq_map_range,List.range_eq_range']
      have e₁ : List.range' 0 s ++ [s] = List.range' 0 (s+1) := by
        simpa using (List.range'_append_1 (s:=0) (m:=s) (n:=1))
      rw [List.range_eq_range' (n:=s),e₁]
      have e₂ := List.range'_append_1 (s:=0) (m:=s+1) (n:=s)
      simpa [a,ar,show 2*s+1=s+1+s by omega] using e₂.symm
    have sh : (flat (part s (h+1) v)).Perm (v :: (List.range a).flatMap f) := by
      rw [split]
      simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_map]
      let L := (List.range s).flatMap f
      let R := (List.range s).flatMap (fun j => f (s+1+j))
      let mid := part s h (b+s)
      change ((L ++ mid.1) ++ (v :: mid.2.1) ++ (mid.2.2 ++ R)).Perm
        (v :: ((L ++ ((mid.1 ++ mid.2.1) ++ mid.2.2)) ++ R))
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (l₁:=
          ((List.range s).flatMap (fun j => flat (part s h (ar s*v+1+j)))) ++ (part s h (ar s*v+1+s)).1)
          (l₂:= (part s h (ar s*v+1+s)).2.1 ++ (part s h (ar s*v+1+s)).2.2 ++
            ((List.range s).flatMap (fun j => flat (part s h (ar s*v+1+(s+1+j))))))
          (a:=v))
    apply sh.trans
    apply List.Perm.cons
    rw [List.range'_eq_map_range,List.flatMap_map]
    exact List.Perm.flatMap_left _ fun j _ => ih (b+j)

theorem blocks (a b w : ℕ) :
    (List.range' b w).flatMap (fun v => List.range' (a*v+1) a) = List.range' (a*b+1) (a*w) := by
  induction w generalizing b with
  | zero => simp
  | succ w ih =>
    rw [List.range'_succ,List.flatMap_cons,ih]
    rw [show a*(b+1)+1=a*b+1+a by ring, List.range'_append_1]
    congr 1; ring

theorem forest_perm (a h b w : ℕ) (next : a*b+1=b+w) :
    ((List.range' b w).flatMap (pre a h)).Perm (List.range' b (w*count a h)) := by
  induction h generalizing b w with
  | zero => simp [pre,count]
  | succ h ih =>
    let roots := List.range' b w
    let kids (v : ℕ) := (List.range' (a*v+1) a).flatMap (pre a h)
    have e := (List.flatMap_append_perm roots (fun v => [v]) kids).symm
    change (roots.flatMap (fun v => [v] ++ kids v)).Perm _
    apply e.trans
    have kid_eq : roots.flatMap kids=(List.range' (a*b+1) (a*w)).flatMap (pre a h) := by
      rw [← blocks]; simp [roots,kids,List.flatMap_assoc]
    rw [kid_eq]
    have hn : a*(a*b+1)+1=(a*b+1)+a*w := by nlinarith [congrArg (a*·) next]
    have sub := ih (a*b+1) (a*w) hn
    have h := sub.append_left roots
    simpa [roots,next,List.range'_append_1,count,show w*(1+a*count a _) = w+a*w*count a _ by ring] using h

theorem root_perm (s h : ℕ) : (flat (part s h 0)).Perm (List.range (count (ar s) h)) := by
  apply (flat_perm s h 0).trans
  simpa [List.range_eq_range'] using forest_perm (ar s) h 0 1 (by simp)

theorem seq_perm (s h p : ℕ) (hn : count (ar s) h≤p) :
    (flat (part s h 0) ++ (List.range p).drop (count (ar s) h)).Perm (List.range p) := by
  have parts := (root_perm s h).append_right ((List.range p).drop (count (ar s) h))
  apply parts.trans
  rw [← List.take_append_drop (count (ar s) h) (List.range p)] at ⊢
  simp [hn,List.take_range]

end PEqualNP.Outside.L_lib_3078.Forest

namespace PEqualNP.Outside.L_lib_3078.Forest

theorem seq_pos {p : ℕ} [NeZero p] {l : List ℕ} (perm : l.Perm (List.range p)) :
    Function.Bijective (fun i : Fin p => Fin.ofNat p (l[i.val]?.getD 0)) := by
  have sur : Function.Surjective (fun i : Fin p => Fin.ofNat p (l[i.val]?.getD 0)) := by
    intro v
    have hv : v.val∈l := perm.mem_iff.mpr (List.mem_range.mpr v.isLt)
    obtain ⟨i,hi,ev⟩ := List.mem_iff_getElem.mp hv
    have hl : l.length=p := by simpa using perm.length_eq
    refine ⟨⟨i,by omega⟩,?_⟩
    apply Fin.ext
    simp [List.getElem?_eq_getElem hi,ev,Fin.ofNat,Nat.mod_eq_of_lt v.isLt]
  exact ⟨Finite.injective_iff_surjective.mpr sur,sur⟩

end PEqualNP.Outside.L_lib_3078.Forest

namespace PEqualNP.Outside.L_lib_3078.Scan

def timecut {p : ℕ} (r : Fin p → ℕ) (t : ℕ) := Finset.univ.filter (fun i => r i<t)

theorem perm_timecut {p : ℕ} [NeZero p] (e : Equiv.Perm (Fin p)) (t : ℕ) (ht : t≤p) :
    cut (fun j => e (Fin.ofNat p j)) t=timecut (fun v => (e.symm v).val) t := by
  ext v
  simp only [cut,timecut,Finset.mem_image,Finset.mem_range,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,e₁⟩
    rw [← e₁,e.symm_apply_apply]
    simpa [Fin.ofNat,Nat.mod_eq_of_lt (by omega : j<p)] using hj
  · intro h
    exact ⟨(e.symm v).val,h,by simp⟩

theorem perm_suffix {p : ℕ} [NeZero p] (e : Equiv.Perm (Fin p)) (t : ℕ) (ht : t≤p) :
    ∀ j, t≤j → j<p → e (Fin.ofNat p j)∉cut (fun n => e (Fin.ofNat p n)) t := by
  intro j hj hp
  rw [perm_timecut _ _ ht]
  simp [timecut,Fin.ofNat,Nat.mod_eq_of_lt hp,hj]

theorem perm_done {p : ℕ} [NeZero p] (e : Equiv.Perm (Fin p)) :
    cut (fun j => e (Fin.ofNat p j)) p=Finset.univ := by
  rw [perm_timecut _ _ le_rfl]
  ext v; simp [timecut]

end PEqualNP.Outside.L_lib_3078.Scan

namespace PEqualNP.Outside.L_lib_3078.Scan

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Star (V : Type*) := V × Finset V

def price (L : List (Star V)) := (L.map (fun z => z.2.card+1)).prod

def accounts (E : V → V → Prop) (S : Finset V) (L : List (Star V)) : Prop :=
  ∀ u∈S, ∀ v, v∉S → E u v → ∃ z∈L, (z.1=u ∧ v∈z.2) ∨ (z.1=v ∧ u∈z.2)

def budget (E : V → V → Prop) (S : Finset V) (n : ℕ) := ∃ L, accounts E S L ∧ price L≤n

theorem budget_rows {E : V → V → Prop} {S : Finset V} {n : ℕ} (h : budget E S n) :
    (rows S (legal E)).card≤n+1 := by
  obtain ⟨L,cover,w⟩ := h
  have cc := star_card S (fun i : Fin L.length => (L.get i).1) (fun i => (L.get i).2) (by
    intro u hu v hv he
    obtain ⟨z,hz,hh⟩ := cover u hu v hv he
    obtain ⟨i,ei⟩ := List.mem_iff_get.mp hz
    exact ⟨i,ei ▸ hh⟩)
  have e : (∏ i : Fin L.length, ((L.get i).2.card+1))=price L := by
    rw [← Fin.prod_ofFn]; exact congrArg List.prod (List.ofFn_getElem_eq_map L (fun z => z.2.card+1))
  rw [e] at cc
  exact cc.trans (Nat.add_le_add_right w 1)

omit [Fintype V] [DecidableEq V] in
theorem void_budget {E : V → V → Prop} {S : Finset V}
    (h : ∀ u∈S, ∀ v, v∉S → ¬E u v) : budget E S 1 :=
  ⟨[],fun u hu v hv he => (h u hu v hv he).elim,by simp [price]⟩

omit [Fintype V] [DecidableEq V] in
theorem plus_star {E G : V → V → Prop} {S A : Finset V} {c : V} {n : ℕ}
    (new : ∀ u∈S, ∀ v, v∉S → E u v → G u v ∨ (c=u ∧ v∈A) ∨ (c=v ∧ u∈A))
    (body : budget G S n) : budget E S ((A.card+1)*n) := by
  obtain ⟨L,hL,hp⟩ := body
  refine ⟨(c,A)::L,?_,?_⟩
  · intro u hu v hv he
    rcases new u hu v hv he with e|e
    · obtain ⟨z,hz,hh⟩ := hL u hu v hv e
      exact ⟨z,List.mem_cons_of_mem _ hz,hh⟩
    · exact ⟨(c,A),by simp,e⟩
  · simpa [price] using Nat.mul_le_mul_left (A.card+1) hp

end PEqualNP.Outside.L_lib_3078.Scan

namespace PEqualNP.Outside.L_lib_3078.Forest

def kid (s root i : ℕ) := ar s*root+1+i

def graph (s : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | 0,_,_,_ => False
  | h+1,r,u,v => ∃ i : Fin (ar s),
      (u=r ∧ v=kid s r i.val) ∨ (v=r ∧ u=kid s r i.val) ∨ graph s h (kid s r i.val) u v

theorem part_head (s h v : ℕ) : ∃ tail, (part s h v).2.1 = v::tail := by
  cases h <;> exact ⟨_,rfl⟩

theorem root_mem (s h r : ℕ) : r∈flat (part s h r) := by
  obtain ⟨l,e⟩ := part_head s h r; simp [flat,e]

theorem graph_mem {s h r u v : ℕ} (he : graph s h r u v) :
    u∈pre (ar s) h r ∧ v∈pre (ar s) h r := by
  induction h generalizing r u v with
  | zero => exact he.elim
  | succ h ih =>
    obtain ⟨i,he⟩ := he
    have sub (x : ℕ) (hx : x∈pre (ar s) h (kid s r i)) : x∈pre (ar s) (h+1) r := by
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      exact ⟨_,(by simp [kid,List.mem_range']),hx⟩
    have own : kid s r i∈pre (ar s) h (kid s r i) := (flat_perm ..).mem_iff.mp (root_mem ..)
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|he
    · exact ⟨List.Mem.head _,sub _ own⟩
    · exact ⟨sub _ own,List.Mem.head _⟩
    · exact ⟨sub _ (ih he).1, sub _ (ih he).2⟩

end PEqualNP.Outside.L_lib_3078.Forest

namespace PEqualNP.Outside.L_lib_3078.Forest

def group (s h r j : ℕ) := flat (part s h (kid s r j))
def lefts (s h r : ℕ) := (List.range s).flatMap (group s h r)
def rights (s h r : ℕ) := (List.range s).flatMap (fun j => group s h r (s+1+j))
def middle (s h r : ℕ) := part s h (kid s r s)

theorem layout (s h r : ℕ) : flat (part s (h+1) r) =
    (lefts s h r ++ (middle s h r).1) ++
      r :: ((middle s h r).2.1 ++ (middle s h r).2.2 ++ rights s h r) := by
  change ((lefts s h r ++ (middle s h r).1) ++ (r :: (middle s h r).2.1) ++
    ((middle s h r).2.2 ++ rights s h r)) = _
  simp only [List.append_assoc,List.cons_append]

theorem lay_left {s h r j u : ℕ} (hj : j < s) (hu : u∈group s h r j) : u∈lefts s h r :=
  List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,hu⟩

theorem lay_right {s h r j u : ℕ} (hj : s < j) (ha : j < ar s) (hu : u∈group s h r j) : u∈rights s h r := by
  have js : j-(s+1)<s := by dsimp [ar] at ha; omega
  exact List.mem_flatMap.mpr ⟨j-(s+1),List.mem_range.mpr js,by simpa [show s+1+(j-(s+1))=j by omega] using hu⟩

theorem range_split (s : ℕ) : List.range (ar s) = List.range s ++ [s] ++ (List.range s).map (s+1+·) := by
  rw [← List.range'_eq_map_range,List.range_eq_range' (n:=ar s),List.range_eq_range' (n:=s)]
  have e₁ : List.range' 0 s ++ [s] = List.range' 0 (s+1) := by
    simpa using (List.range'_append_1 (s:=0) (m:=s) (n:=1))
  rw [e₁]
  simpa [ar,show 2*s+1=s+1+s by omega] using (List.range'_append_1 (s:=0) (m:=s+1) (n:=s)).symm

theorem groups_sub (s h r : ℕ) :
    ((List.range (ar s)).flatMap (group s h r)).Sublist (flat (part s (h+1) r)) := by
  rw [layout,range_split]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_map]
  let L := lefts s h r ++ (middle s h r).1
  let R := (middle s h r).2.1 ++ (middle s h r).2.2 ++ rights s h r
  have sub := (List.sublist_cons_self r R).append_left L
  simpa only [L,R,lefts,rights,middle,group,flat,Function.comp,List.append_assoc] using sub

def sorted (S : Finset ℕ) (l : List ℕ) := l.Pairwise (fun u v => v∈S → u∈S)

def mixed (S : Finset ℕ) (l : List ℕ) := (∃u∈l,u∈S) ∧ ∃v∈l,v∉S

def special (S : Finset ℕ) (t : Parts) := (∀u∈t.1, u∈S) ∧ ∀u∈t.2.1++t.2.2,u∉S

theorem groups_sorted {s h r : ℕ} {S : Finset ℕ} (hs : sorted S (flat (part s (h+1) r))) :
    (∀ j < ar s, sorted S (group s h r j)) ∧
    (∀ i j, i < j → j < ar s → ∀ u∈group s h r i, ∀ v∈group s h r j, v∈S → u∈S) := by
  have hr := List.pairwise_flatMap.mp (hs.sublist (groups_sub ..))
  refine ⟨fun j hj => hr.1 j (List.mem_range.mpr hj),?_⟩
  intro i j hij hj
  have h := hr.2.rel_getElem_of_lt (by simpa using (hij.trans hj)) (by simpa using hj) hij
  simpa using h

theorem active_only {s h r : ℕ} {S : Finset ℕ} (hs : sorted S (flat (part s (h+1) r))) :
    ∃ j : Fin (ar s), ∀ i : Fin (ar s), mixed S (group s h r i) → i=j := by
  classical
  have sep := (groups_sorted hs).2
  by_cases yes : ∃ j : Fin (ar s), mixed S (group s h r j)
  · obtain ⟨j,hj⟩ := yes
    refine ⟨j,fun i hi => ?_⟩
    obtain ⟨iu,im,ir⟩ := hi.1; obtain ⟨iv,inm,inu⟩ := hi.2
    obtain ⟨ju,jm,jr⟩ := hj.1; obtain ⟨jv,jnm,jnu⟩ := hj.2
    rcases lt_trichotomy i j with h|h|h
    · exact (inu (sep i j h j.isLt iv inm ju jm jr)).elim
    · exact h
    · exact (jnu (sep j i h i.isLt jv jnm iu im ir)).elim
  · refine ⟨⟨s,by dsimp [ar]; omega⟩,fun i hi => ?_⟩
    exact (yes ⟨i,hi⟩).elim

theorem graph_mixed {s h r u v : ℕ} {S : Finset ℕ} (he : graph s h r u v) (hu : u∈S) (hv : v∉S) :
    mixed S (flat (part s h r)) := by
  have h := graph_mem he
  exact ⟨⟨u,(flat_perm ..).mem_iff.mpr h.1,hu⟩,v,(flat_perm ..).mem_iff.mpr h.2,hv⟩

end PEqualNP.Outside.L_lib_3078.Forest

namespace PEqualNP.Outside.L_lib_3078.Forest

theorem graph_symm {s h r u v : ℕ} (he : graph s h r u v) : graph s h r v u := by
  induction h generalizing r u v with
  | zero => exact he.elim
  | succ h ih =>
    obtain ⟨i,hi⟩ := he
    rcases hi with h|h|h
    · exact ⟨i,Or.inr (Or.inl h)⟩
    · exact ⟨i,Or.inl h⟩
    · exact ⟨i,Or.inr (Or.inr (ih h))⟩

theorem kid_parent {s r j : ℕ} (hj : j < ar s) : (kid s r j-1)/(ar s)=r := by
  have ha : 0 < ar s := by dsimp [ar]; omega
  rw [show kid s r j-1=j+ar s*r by dsimp [kid]; omega,Nat.add_mul_div_left _ _ ha,Nat.div_eq_of_lt hj]
  simp

theorem from_parent {s h r u : ℕ} (hu : u∈ pre (ar s) h r) (hr : u≠r) :
    graph s h r ((u-1)/(ar s)) u := by
  induction h generalizing r u with
  | zero => exact (hr (by simpa [pre] using hu)).elim
  | succ h ih =>
    rcases List.mem_cons.mp hu with hu|hu
    · exact (hr hu).elim
    · obtain ⟨c,hc,hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨j,hj,e⟩ := List.mem_range'.mp hc
      have ec : c=kid s r j := by simpa [kid] using e
      rw [ec] at hu
      refine ⟨⟨j,hj⟩,?_⟩
      by_cases isroot : u=kid s r j
      · subst u; exact Or.inl ⟨kid_parent hj,rfl⟩
      · exact Or.inr (Or.inr (ih hu isroot))

theorem heap_edge {s h u v : ℕ} (hu : u<count (ar s) h) (hv : v<count (ar s) h)
    (he : (0<v ∧ (v-1)/(ar s)=u) ∨ (0<u ∧ (u-1)/(ar s)=v)) : graph s h 0 u v := by
  have mem (x : ℕ) (hx : x<count (ar s) h) : x∈pre (ar s) h 0 :=
    (flat_perm s h 0).mem_iff.mp ((root_perm s h).mem_iff.mpr (List.mem_range.mpr hx))
  rcases he with ⟨hp,rfl⟩|⟨hp,rfl⟩
  · exact from_parent (mem _ hv) (by omega)
  · exact graph_symm (from_parent (mem _ hu) (by omega))

end PEqualNP.Outside.L_lib_3078.Forest

namespace PEqualNP.Outside.L_lib_3078.Forest

open Scan

def leftA (s r : ℕ) := (Finset.range s).image (kid s r)
def rightA (s r : ℕ) := (Finset.range s).image (fun j => kid s r (s+1+j))

theorem left_size (s r : ℕ) : (leftA s r).card ≤ s := by simpa [leftA] using (Finset.card_image_le (s:=Finset.range s) (f:=kid s r))
theorem right_size (s r : ℕ) : (rightA s r).card ≤ s := by simpa [rightA] using (Finset.card_image_le (s:=Finset.range s) (f:=fun j => kid s r (s+1+j)))

theorem child_L {s r j : ℕ} (hj : j < s) : kid s r j ∈ leftA s r :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)

theorem child_R {s r j : ℕ} (hj : s < j) (ha : j < ar s) : kid s r j∈rightA s r := by
  have js : j-(s+1) < s := by dsimp [ar] at ha; omega
  exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr js,by rw [show s+1+(j-(s+1))=j by omega]⟩

theorem layer {s h r b : ℕ} (S A : Finset ℕ) (j : ℕ)
    (active : ∀ i : Fin (ar s), mixed S (group s h r i) → (i:ℕ)=j)
    (spokes : ∀ i : Fin (ar s), (r∈S ↔ kid s r i∉S) → kid s r i∈A)
    (sub : budget (graph s h (kid s r j)) S b) : budget (graph s (h+1) r) S ((A.card+1)*b) := by
  apply plus_star (c:=r) _ sub
  intro u hu v hv he
  obtain ⟨i,he⟩ := he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|he
  · exact Or.inr (Or.inl ⟨rfl,spokes i (by tauto)⟩)
  · exact Or.inr (Or.inr ⟨rfl,spokes i (by tauto)⟩)
  · exact Or.inl (by simpa only [← active i (graph_mixed he hu hv)] using he)

theorem geometry {s h r : ℕ} {S : Finset ℕ} (hs : sorted S (flat (part s (h+1) r))) :
    (∀u∈ lefts s h r ++ (middle s h r).1, r∈S → u∈S) ∧
    (∀u∈ (middle s h r).2.1 ++ (middle s h r).2.2 ++ rights s h r, u∈S → r∈S) ∧
    (∀u∈ (middle s h r).2.1 ++ (middle s h r).2.2 ++ rights s h r, u∈S → kid s r s∈S) := by
  rw [sorted,layout] at hs
  have hp := List.pairwise_append.mp hs
  have later := List.pairwise_cons.mp hp.2.1
  refine ⟨fun u hu => hp.2.2 u hu r (by simp),later.1,?_⟩
  have tail := later.2
  obtain ⟨l,eq⟩ := part_head s h (kid s r s)
  change (middle s h r).2.1=_ at eq
  rw [eq,List.cons_append,List.cons_append] at tail ⊢
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hw
  · exact id
  · exact (List.pairwise_cons.mp tail).1 u hw

theorem special_parts {s h r : ℕ} {S : Finset ℕ} (sp : special S (part s (h+1) r)) :
    (∀u∈lefts s h r, u∈S) ∧ (special S (middle s h r)) ∧ (r∉S) ∧ (∀u∈rights s h r, u∉S) := by
  change (∀u∈lefts s h r ++ (middle s h r).1,u∈S) ∧
    (∀u∈(r::(middle s h r).2.1) ++ ((middle s h r).2.2 ++ rights s h r),u∉S) at sp
  refine ⟨fun u hu => sp.1 u (by simp [hu]),⟨fun u hu => sp.1 u (by simp [hu]),?_⟩,
    sp.2 r (by simp),fun u hu => sp.2 u (by simp [hu])⟩
  intro u hu; apply sp.2 u
  rcases List.mem_append.mp hu with h|h <;> simp [h]

theorem middle_only {s h r : ℕ} {S : Finset ℕ} (L : ∀ u∈lefts s h r, u∈S)
    (R : ∀u∈rights s h r, u∉S) : ∀ i : Fin (ar s), mixed S (group s h r i) → i.val=s := by
  intro i hi
  rcases lt_trichotomy i.val s with z|z|z
  · obtain ⟨u,hu,hnot⟩ := hi.2; exact (hnot (L u (lay_left z hu))).elim
  · exact z
  · obtain ⟨u,hu,hyes⟩ := hi.1; exact (R u (lay_right z i.isLt hu) hyes).elim

theorem special_bound (s h r : ℕ) (S : Finset ℕ) (sp : special S (part s h r)) :
    budget (graph s h r) S ((s+1)^h) := by
  induction h generalizing r with
  | zero => simpa using (void_budget (E:=graph s 0 r) (S:=S) (fun _ _ _ _ he => he.elim))
  | succ h ih =>
    obtain ⟨L,mid,hr,R⟩ := special_parts sp
    have dmem := (part_head s h (kid s r s))
    obtain ⟨tail,eq⟩ := dmem
    have dn : kid s r s∉S := mid.2 _ (by change _∈(part s h _).2.1 ++ _; simp [eq])
    have spokes (i : Fin (ar s)) (z : r∈S ↔ kid s r i∉S) : kid s r i∈leftA s r := by
      have yes : kid s r i∈S := by tauto
      rcases lt_trichotomy i.val s with j|j|j
      · exact child_L j
      · exact (dn (by simpa only [j] using yes)).elim
      · exact (R _ (lay_right j i.isLt (root_mem s h _)) yes).elim
    obtain ⟨l,hl,hp⟩ := layer S (leftA s r) s (middle_only L R) spokes (ih _ mid)
    exact ⟨l,hl,hp.trans (by simpa [pow_succ,Nat.mul_comm] using (Nat.mul_le_mul_right ((s+1)^h) (Nat.add_le_add_right (left_size s r) 1)))⟩

end PEqualNP.Outside.L_lib_3078.Forest

namespace PEqualNP.Outside.L_lib_3078.Forest
open Scan

def bound (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => (s+2)*(s+1)^h

theorem budget_le {E : ℕ → ℕ → Prop} {S : Finset ℕ} {a b : ℕ} (ha : budget E S a) (hb : a≤b) :
    budget E S b := by obtain ⟨l,e,m⟩ := ha; exact ⟨l,e,m.trans hb⟩

theorem regular_mul (s h : ℕ) : (s+1)*bound s h ≤ bound s (h+1) := by
  cases h with
  | zero => simp [bound]
  | succ h => apply le_of_eq; simp [bound,pow_succ]; ac_rfl

theorem upper (s h r : ℕ) (S : Finset ℕ) (hs : sorted S (flat (part s h r))) :
    budget (graph s h r) S (bound s h) := by
  induction h generalizing r with
  | zero => exact void_budget (fun _ _ _ _ he => he.elim)
  | succ h ih =>
    obtain ⟨j,hj⟩ := active_only hs
    have active (i : Fin (ar s)) (hm : mixed S (group s h r i)) : i.val=j.val := congrArg Fin.val (hj i hm)
    have inner := ih (kid s r j) ((groups_sorted hs).1 j j.isLt)
    obtain ⟨early,late,md⟩ := geometry hs
    have Lroot (i : Fin (ar s)) (hi : i.val < s) : r∈S → kid s r i∈S :=
      early _ (List.mem_append_left _ (lay_left hi (root_mem ..)))
    have Rlate (i : Fin (ar s)) (hi : s < i.val) : kid s r i∈S → r∈S :=
      late _ (List.mem_append_right _ (lay_right hi i.isLt (root_mem ..)))
    have d : kid s r s∈ (middle s h r).2.1 := by
      obtain ⟨tail,e⟩ := part_head s h (kid s r s)
      change _∈(part s h _).2.1; simp [e]
    have dlate : kid s r s∈S → r∈S := late _ (by simp [d])
    by_cases hr : r∈S
    · by_cases hd : kid s r s∈S
      · have spokes (i : Fin (ar s)) (z : r∈S ↔ kid s r i∉S) : kid s r i∈rightA s r := by
          have no := z.mp hr
          rcases lt_trichotomy i.val s with hi|hi|hi
          · exact (no (Lroot i hi hr)).elim
          · exact (no (by simpa only [hi] using hd)).elim
          · exact child_R hi i.isLt
        apply budget_le (layer S (rightA s r) j active spokes inner)
        exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right (right_size s r) 1)).trans (regular_mul s h)
      · have L (u : ℕ) (hu : u∈lefts s h r) : u∈S := early u (List.mem_append_left _ hu) hr
        have R (u : ℕ) (hu : u∈rights s h r) : u∉S := fun x => hd (md u (List.mem_append_right _ hu) x)
        have sp : special S (middle s h r) := ⟨fun u hu => early u (List.mem_append_right _ hu) hr,
          fun u hu x => hd (md u (List.mem_append_left _ hu) x)⟩
        let A := insert (kid s r s) (rightA s r)
        have spokes (i : Fin (ar s)) (z : r∈S ↔ kid s r i∉S) : kid s r i∈A := by
          rcases lt_trichotomy i.val s with hi|hi|hi
          · exact (z.mp hr (Lroot i hi hr)).elim
          · simp [A,hi]
          · exact Finset.mem_insert_of_mem (child_R hi i.isLt)
        have sz : A.card ≤ s+1 := (Finset.card_insert_le ..).trans (Nat.add_le_add_right (right_size s r) 1)
        apply budget_le (layer S A s (middle_only L R) spokes (special_bound s h _ S sp))
        exact Nat.mul_le_mul_right _ (Nat.add_le_add_right sz 1)
    · have spokes (i : Fin (ar s)) (z : r∈S ↔ kid s r i∉S) : kid s r i∈leftA s r := by
        have yes : kid s r i∈S := by tauto
        rcases lt_trichotomy i.val s with hi|hi|hi
        · exact child_L hi
        · exact (hr (dlate (by simpa only [hi] using yes))).elim
        · exact (hr (Rlate i hi yes)).elim
      apply budget_le (layer S (leftA s r) j active spokes inner)
      exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right (left_size s r) 1)).trans (regular_mul s h)

end PEqualNP.Outside.L_lib_3078.Forest

namespace PEqualNP.Outside.L_lib_3078.Forest
open Scan

def valOrder {p : ℕ} [NeZero p] (l : List ℕ) (i : Fin p) := Fin.ofNat p (l[i.val]?.getD 0)
def byIndex {p : ℕ} [NeZero p] (e : Fin p → Fin p) (j : ℕ) := e (Fin.ofNat p j)

def heapE (s h : ℕ) {p : ℕ} (u v : Fin p) := u.val<count (ar s) h ∧ v.val<count (ar s) h ∧
  ((0<v.val ∧ (v.val-1)/(ar s)=u.val) ∨ (0<u.val ∧ (u.val-1)/(ar s)=v.val))

def sequence (s h p : ℕ) := flat (part s h 0) ++ (List.range p).drop (count (ar s) h)

theorem lookup {p : ℕ} [NeZero p] {l : List ℕ} (perm : l.Perm (List.range p)) {j : ℕ} (hj : j < l.length) :
    (byIndex (valOrder (p:=p) l) j).val=l[j] := by
  have len : l.length=p := by simpa using perm.length_eq
  have jp : j < p := by omega
  have vp : l[j] < p := List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem ..))
  simp [byIndex,valOrder,Fin.ofNat,Nat.mod_eq_of_lt jp,List.getElem?_eq_getElem hj,Nat.mod_eq_of_lt vp]

theorem sorted_cut {p : ℕ} [NeZero p] {l : List ℕ} (perm : l.Perm (List.range p)) (t : ℕ) (ht : t≤p) :
    sorted ((cut (byIndex (valOrder (p:=p) l)) t).image Fin.val) l := by
  have len : l.length=p := by simpa using perm.length_eq
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij hr
  obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp hr
  obtain ⟨m,hm,em⟩ := Finset.mem_image.mp hv
  have hmt : m<t := Finset.mem_range.mp hm
  have hml : m<l.length := by omega
  have e : l[m]=l[j] := (lookup perm hml).symm.trans ((congrArg Fin.val em).trans ev)
  have nd : l.Nodup := perm.nodup_iff.mpr List.nodup_range
  have ij := nd.eq_of_getElem_eq hml hj e
  refine Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (show i<t by omega)),lookup perm hi⟩

theorem from_budget {s h p n : ℕ} [NeZero p] (S : Finset (Fin p))
    (hb : budget (graph s h 0) (S.image Fin.val) n) : (rows S (legal (heapE s h))).card≤n+1 := by
  obtain ⟨L,cover,priceL⟩ := hb
  let cv (i : Fin L.length) := Fin.ofNat p (L.get i).1
  let av (i : Fin L.length) := (L.get i).2.image (Fin.ofNat p)
  have ss (u : Fin p) : u.val∈S.image Fin.val ↔ u∈S  := by
    constructor
    · rintro h; obtain ⟨v,hv,e⟩ := Finset.mem_image.mp h
      exact (Fin.ext e : v=u) ▸ hv
    · exact Finset.mem_image_of_mem _
  have cov : ∀u∈S, ∀v, v∉S → heapE s h u v → ∃ i, (cv i=u ∧ v∈av i) ∨ (cv i=v ∧ u∈av i) := by
    intro u hu v hv he
    obtain ⟨z,hz,c⟩ := cover _ ((ss u).mpr hu) _ (fun q => hv ((ss v).mp q)) (heap_edge he.1 he.2.1 he.2.2)
    obtain ⟨i,ei⟩ := List.mem_iff_get.mp hz
    refine ⟨i,?_⟩
    have form (u : Fin p) : Fin.ofNat p u.val=u := by simp
    have put (u : Fin p) (mem : u.val∈z.2) : u∈av i := by
      rw [← form u]; apply Finset.mem_image_of_mem; rw [ei]; exact mem
    rcases c with ⟨e,m⟩|⟨e,m⟩
    · exact Or.inl ⟨by dsimp only [cv]; rw [ei,e,form],put _ m⟩
    · exact Or.inr ⟨by dsimp only [cv]; rw [ei,e,form],put _ m⟩
  have prodcomp : (∏ i, ((av i).card+1)) ≤ ∏ i : Fin L.length, ((L.get i).2.card+1) :=
    Finset.prod_le_prod (fun i _ => Nat.add_le_add_right Finset.card_image_le 1)
  have e : (∏ i : Fin L.length, ((L.get i).2.card+1))=price L := by
    rw [← Fin.prod_ofFn]; exact congrArg List.prod (List.ofFn_getElem_eq_map L (fun z => z.2.card+1))
  exact (star_card S cv av cov).trans (Nat.add_le_add_right ((prodcomp.trans_eq e).trans priceL) 1)

theorem upper_reader (s h p q : ℕ) [NeZero p] (hn : count (ar s) h≤p)
    (hq : bound s h+1≤q) :
    executable p q (byIndex (valOrder (p:=p) (sequence s h p))) (legal (heapE s h)) := by
  let l := sequence s h p
  have per := seq_perm s h p hn
  let ord := Equiv.ofBijective (valOrder (p:=p) l) (seq_pos per)
  apply build
  · intro i hi
    exact perm_suffix ord i hi.le i le_rfl hi
  · exact perm_done ord
  · intro t ht
    let S := cut (byIndex (valOrder (p:=p) l)) t
    have hs := sorted_cut per t ht
    have first := List.pairwise_append.mp hs
    exact (from_budget S (upper s h 0 (S.image Fin.val) first.1)).trans hq

end PEqualNP.Outside.L_lib_3078.Forest

namespace PEqualNP.Outside.L_lib_3078.Forest
open Scan

def carrier (p s h r : ℕ) : Finset (Fin p) := Finset.univ.filter (fun v => v.val∈pre (ar s) h r)

theorem carrier_mem {p s h r : ℕ} {v : Fin p} : v∈carrier p s h r ↔ v.val∈pre (ar s) h r := by simp [carrier]

theorem pre_succ (s h r : ℕ) : pre (ar s) (h+1) r = r :: (List.range (ar s)).flatMap (fun j => pre (ar s) h (kid s r j)) := by
  simp [pre,List.range'_eq_map_range,List.flatMap_map,kid]

theorem tree_region (p s H h r : ℕ) [NeZero p] (hn : count (ar s) H≤p)
    (reg : ∀x∈pre (ar s) h r, x < count (ar s) H) (nd : (pre (ar s) h r).Nodup) :
    Rooted (heapE s H) (ar s) h (Fin.ofNat p r) (carrier p s h r) := by
  have rmem := (flat_perm s h r).mem_iff.mp (root_mem s h r)
  have rr := reg r rmem
  have rsmall : r<p := rr.trans_le hn
  have fr : (Fin.ofNat p r).val=r := Nat.mod_eq_of_lt rsmall
  induction h generalizing r with
  | zero =>
    have eq : carrier p s 0 r = {Fin.ofNat p r} := by ext v; simp [carrier,pre,← Fin.val_inj,Nat.mod_eq_of_lt rsmall]
    rw [eq]; exact Rooted.leaf _
  | succ h ih =>
    let slim (j : ℕ) := pre (ar s) h (kid s r j)
    let whole := (List.range (ar s)).flatMap slim
    have spell : pre (ar s) (h+1) r=r::whole := pre_succ ..
    have isnd := List.nodup_cons.mp (spell ▸ nd)
    have bands := List.nodup_flatMap.mp isnd.2
    have inside (i : Fin (ar s)) {x : ℕ} (hx : x∈slim i) : x∈whole :=
      List.mem_flatMap.mpr ⟨i,List.mem_range.mpr i.isLt,hx⟩
    have sub (i : Fin (ar s)) (x : ℕ) (hx : x∈slim i) : x < count (ar s) H :=
      reg x (spell ▸ List.mem_cons_of_mem _ (inside i hx))
    have km (i : Fin (ar s)) : kid s r i∈slim i := (flat_perm ..).mem_iff.mp (root_mem ..)
    have ksmall (i : Fin (ar s)) : kid s r i < p := (sub i _ (km i)).trans_le hn
    have fv (i : Fin (ar s)) : (Fin.ofNat p (kid s r i)).val=kid s r i := Nat.mod_eq_of_lt (ksmall i)
    let f : Frame (heapE s H) (ar s) (Fin.ofNat p r) (carrier p s (h+1) r) := {
      node := fun i => Fin.ofNat p (kid s r i)
      arm := fun i => carrier p s h (kid s r i)
      joined := by
        intro u
        simp only [carrier_mem,spell,List.mem_cons]
        have uv : u.val=r ↔ u=Fin.ofNat p r := by rw [← Fin.val_inj,fr]
        rw [uv]; apply or_congr_right
        constructor
        · intro e
          obtain ⟨i,hr,hi⟩ := List.mem_flatMap.mp e
          exact ⟨⟨i,List.mem_range.mp hr⟩,hi⟩
        · rintro ⟨i,hi⟩
          exact inside i hi
      root_out := by
        intro i hi
        exact isnd.1 (inside i (by simpa only [carrier_mem,fr] using hi))
      disjoint := by
        intro i j ne
        apply Finset.disjoint_left.mpr
        intro v hv hw
        have one (i j : Fin (ar s)) (lt : i<j) : List.Disjoint (slim i) (slim j) := by
          have z := bands.2.rel_getElem_of_lt (by simp) (by simp) lt
          simpa using z
        rcases lt_or_gt_of_ne ne with ij|ji
        · exact one i j ij (carrier_mem.mp hv) (carrier_mem.mp hw)
        · exact one j i ji (carrier_mem.mp hw) (carrier_mem.mp hv)
      node_mem := by
        intro i; simpa only [carrier_mem,fv] using km i
      edges := by
        intro i
        have pos : 0 < kid s r i := by dsimp [kid]; omega
        simp only [heapE,fr,fv]
        exact ⟨⟨rr,sub i _ (km i),Or.inl ⟨pos,kid_parent i.isLt⟩⟩,
          ⟨sub i _ (km i),rr,Or.inr ⟨pos,kid_parent i.isLt⟩⟩⟩
    }
    apply Rooted.branch f
    intro i
    exact ih (kid s r i) (sub i) (bands.1 i (List.mem_range.mpr i.isLt)) (km i) (sub i _ (km i)) (ksmall i) (fv i)

theorem actual_tree (s h p : ℕ) [NeZero p] (hn : count (ar s) h≤p) :
    Rooted (heapE s h) (ar s) h (Fin.ofNat p 0) (carrier p s h 0) := by
  have perm := (flat_perm s h 0).symm.trans (root_perm s h)
  exact tree_region p s h h 0 hn (fun _ h => List.mem_range.mp (perm.mem_iff.mp h))
    (perm.nodup_iff.mpr List.nodup_range)

end PEqualNP.Outside.L_lib_3078.Forest

namespace PEqualNP.Outside.L_lib_3078.Forest
open Scan

def reads {p : ℕ} [NeZero p] (q : ℕ) (o : Fin p → Fin p) (D : Word (Fin p) → Prop) :=
  executable p q (byIndex o) D

def covering {p : ℕ} [NeZero p] (q : ℕ) (o : Fin p → Fin p) (E : Fin p → Fin p → Prop)
    (F : Word (Fin p) → Prop) := ∃ D, reads q o D ∧ ∀ x, (legal E x → D x) ∧ (D x → ¬F x)

theorem read_cover {p : ℕ} [NeZero p] {q : ℕ} {o : Fin p → Fin p} {E : Fin p → Fin p → Prop}
    {F : Word (Fin p) → Prop} (phys : ∀ x, F x ↔ ¬Function.Surjective x) (read : reads q o (legal E)) :
    covering q o E F := ⟨_,read,fun x => ⟨id,fun h hx => (phys x).mp hx (legal_bij h).2⟩⟩

theorem any_lower {p : ℕ} [NeZero p] (two : 2≤p) (s H q : ℕ) (hs : 1 ≤ s) (hn : count (ar s) H≤p)
    (ord : Equiv.Perm (Fin p)) (D : Word (Fin p) → Prop) (read : reads q ord D)
    (target : ∀ w, legal (heapE s H) w→D w) (surj : ∀ w, D w→Function.Surjective w) :
    bound s H+1≤q := by
  cases H with
  | zero =>
    let a : Fin p := ⟨0,by omega⟩
    let b : Fin p := ⟨1,by omega⟩
    have d : cut (byIndex ord) p=Finset.univ := perm_done ord
    have many : ∃u∈cut (byIndex ord) p, ∃v∈cut (byIndex ord) p, u≠v :=
      ⟨a,by simp [d],b,by simp [d],fun e => (by decide : (0:ℕ)≠1) (congrArg Fin.val e)⟩
    have small := lower_image (byIndex ord) D read (t:=p) le_rfl (perm_suffix ord p le_rfl) surj
      (fun _ : Unit => (id : Word (Fin p))) (fun _ => target _ (fun _ => ⟨rfl, Or.inl rfl⟩))
      (fun _ _ _ => Subsingleton.elim _ _) many
    simpa [bound] using small
  | succ H =>
    let rank (v : Fin p) := (ord.symm v).val
    have ri : Function.Injective rank := Fin.val_injective.comp ord.symm.injective
    obtain ⟨t,ht,lb,passed,pending⟩ := height_witness hs rank ri (fun x => (ord.symm x).isLt) H
      (actual_tree s (H+1) p hn)
    have ct : cut (byIndex ord) t=below rank t := perm_timecut ord t ht
    rw [← ct] at lb passed
    obtain ⟨u,_,hu,v,_,hv,ne⟩ := passed
    exact (Nat.add_le_add_right lb 1).trans (lower_patterns (byIndex ord) D (heapE s (H+1)) read ht
      (perm_suffix ord t ht) target surj (carrier p s (H+1) 0) ⟨u,hu,v,hv,ne⟩)

theorem all_width {p : ℕ} [NeZero p] (two : 2≤p) (s H : ℕ) (hs : 1 ≤ s) (hn : count (ar s) H≤p)
    (F : Word (Fin p) → Prop) (phys : ∀ x, F x ↔ ¬Function.Surjective x) :
    let pos := valOrder (p:=p) (sequence s H p)
    let E := heapE (p:=p) s H
    Function.Bijective pos ∧ ∀ q,
      (covering q pos E F ↔ bound s H+1≤q) ∧ (reads q pos (legal E) ↔ bound s H+1≤q) ∧
      ∀ ord : Equiv.Perm (Fin p), covering q ord E F ∨ reads q ord (legal E) → bound s H+1≤q := by
  classical
  dsimp only
  have bij := seq_pos (seq_perm s H p hn)
  let ord := Equiv.ofBijective (valOrder (p:=p) (sequence s H p)) bij
  refine ⟨bij,fun q => ?_⟩
  have lb (o : Equiv.Perm (Fin p)) (c : covering q o (heapE s H) F) : bound s H+1≤q := by
    obtain ⟨D,hread,hd⟩ := c
    exact any_lower two s H q hs hn o D hread (fun w => (hd w).1)
      (fun w hw => Classical.byContradiction (fun ns => (hd w).2 hw ((phys w).mpr ns)))
  have up (hq : bound s H+1≤q) := upper_reader s H p q hn hq
  refine ⟨⟨lb ord,fun h => read_cover phys (up h)⟩,⟨fun h => lb ord (read_cover phys h),up⟩,?_⟩
  intro e h
  exact h.elim (lb e) (fun read => lb e (read_cover phys read))

end PEqualNP.Outside.L_lib_3078.Forest

theorem PEqualNP.Outside.L_lib_3078 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
  ∀ s height : Nat, 1 ≤ s →
    let arity := 2*s+1
    let N := (arity^(height+1)-1)/(arity-1)
    N ≤ p →
    let E := fun i j : V => i.val < N ∧ j.val < N ∧
      ((0 < j.val ∧ (j.val-1)/arity = i.val) ∨ (0 < i.val ∧ (i.val-1)/arity = j.val))
    let flatten := fun (t : List Nat × List Nat × List Nat) => t.1 ++ t.2.1 ++ t.2.2
    let parts := Nat.rec (motive := fun _ => Nat → List Nat × List Nat × List Nat)
      (fun v => ([], [v], []))
      (fun _ prev v =>
        let child := fun j => prev (arity*v+1+j)
        let mid := child s
        (((List.range s).flatMap (fun j => flatten (child j))) ++ mid.1,
         v :: mid.2.1,
         mid.2.2 ++ (List.range s).flatMap (fun j => flatten (child (s+1+j))))) height
    let seq := flatten (parts 0) ++ (List.range p).drop N
    let pos := fun i : V => Fin.ofNat p (seq[i.val]?.getD 0)
    let cap := if height=0 then 2 else (s+2)*(s+1)^(height-1)+1
    Function.Bijective pos ∧ ∀ q : Nat,
      (covers q pos E ↔ cap ≤ q) ∧ (reader q pos (target E) ↔ cap ≤ q) ∧
      (∀ ord : Equiv.Perm V,
        covers q (fun i => ord i) E ∨ reader q (fun i => ord i) (target E) → cap ≤ q)) := by
  classical
  dsimp only
  intro k s h hs hN
  have ha : 2 ≤ PEqualNP.Outside.L_lib_3078.Forest.ar s := by
    dsimp [PEqualNP.Outside.L_lib_3078.Forest.ar]; omega
  have geom := PEqualNP.Outside.L_lib_3078.Forest.count_formula _ h ha
  change PEqualNP.Outside.L_lib_3078.Forest.count _ h = ((2*s+1)^(h+1)-1)/((2*s+1)-1) at geom
  rw [← geom] at hN ⊢
  have cap : @ite Nat (h=0) (Classical.propDecidable _) 2 ((s+2)*(s+1)^(h-1)+1) =
      PEqualNP.Outside.L_lib_3078.Forest.bound s h+1 := by
    cases h <;> simp [PEqualNP.Outside.L_lib_3078.Forest.bound]
  rw [cap]
  exact PEqualNP.Outside.L_lib_3078.Forest.all_width (p:=2*(k+1)) (by omega) s h hs hN
    (PEqualNP.Outside.L_lib_3078.Physics.phys k) (PEqualNP.Outside.L_lib_3078.Physics.physIff k)
