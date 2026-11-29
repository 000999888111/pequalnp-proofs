import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2937_aux

-- Winding-strip geometry and omitted-name equivalence adapted from jdilley,
-- L-lib-2894, open-goat/pequalnp-proofs PR 66759.
namespace K29Winding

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

end K29Winding

namespace K29Winding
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


theorem physBij (k) (x : Fin (sz k) → Fin (sz k)) : phys k x ↔ ¬Function.Bijective x := by
  rw [physIff]
  exact not_congr ⟨fun s => ⟨Finite.injective_iff_surjective.mpr s,s⟩,fun b=>b.2⟩
end K29Winding

namespace K29D2937

open scoped Classical

def upperSweep (p : Nat) [NeZero p] (j : Nat) : Fin p :=
  Fin.ofNat p (if (j / p) % 2 = 0 then j % p else p-1-(j % p))

private def orient (p r : Nat) : Fin p ≃ Fin p :=
  if r % 2 = 0 then Equiv.refl _ else Fin.revPerm

private theorem sweep_at {p : Nat} [NeZero p] (r t : Nat) (ht : t < p) :
    upperSweep p (r*p+t) = orient p r ⟨t, ht⟩ := by
  have hp : 0 < p := NeZero.pos p
  have hd : (r*p+t) / p = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht]; omega
  have hm : (r*p+t) % p = t := by simp [Nat.mul_comm r p, Nat.add_mod, Nat.mod_eq_of_lt ht]
  unfold upperSweep orient
  rw [hd, hm]
  split
  · apply Fin.ext; exact Nat.mod_eq_of_lt ht
  · apply Fin.ext
    change (p-1-t) % p = p-(t+1)
    rw [Nat.mod_eq_of_lt (by omega)]; omega

private def upHit {p : Nat} [NeZero p] (x : Fin p → Fin p) (r t : Nat) : Nat :=
  if (x (orient p r (Fin.ofNat p t))).val = r then 1 else 0

private def pref {p : Nat} [NeZero p] (x : Fin p → Fin p) (r t : Nat) : Nat :=
  ∑ u ∈ Finset.range t, upHit x r u

private def upFiber {p : Nat} (x : Fin p → Fin p) (y : Fin p) : Nat :=
  (Finset.univ.filter fun z => x z = y).card

private def upGood {p : Nat} (x : Fin p → Fin p) (r : Nat) : Prop :=
  ∀ y : Fin p, y.val < r → upFiber x y = 1

private theorem pref_full {p : Nat} [NeZero p] (x : Fin p → Fin p) (r : Nat) (hr : r < p) :
    pref x r p = upFiber x ⟨r,hr⟩ := by
  classical
  rw [pref, Finset.sum_range, upFiber, Finset.card_filter]
  calc
    _ = ∑ i : Fin p, (if x (orient p r i) = ⟨r,hr⟩ then 1 else 0 : Nat) := by
      apply Finset.sum_congr rfl
      intro i _
      have he : Fin.ofNat p i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      simp only [upHit, he, Fin.ext_iff]
    _ = _ := (orient p r).sum_comp (fun i => if x i = ⟨r,hr⟩ then 1 else 0)

private theorem upGood_succ {p : Nat} (x : Fin p → Fin p) (r : Nat) (hr : r < p) :
    upGood x (r+1) ↔ upGood x r ∧ upFiber x ⟨r,hr⟩ = 1 := by
  constructor
  · intro h
    exact ⟨fun y hy => h y (by omega), h ⟨r,hr⟩ (by simp)⟩
  · rintro ⟨h,e⟩ y hy
    by_cases H : y.val = r
    · obtain rfl : y = ⟨r,hr⟩ := Fin.ext H
      exact e
    · exact h y (by omega)

private def upperNext (p j s a : Nat) : Nat :=
  let w := min 2 (s + if a = j / p then 1 else 0)
  if j % p + 1 = p then (if w = 1 then 0 else 2) else w

private theorem upperNext_le (p j s a : Nat) : upperNext p j s a ≤ 2 := by
  dsimp only [upperNext]; split_ifs <;> omega

private def numRun {p : Nat} [NeZero p] (x : Fin p → Fin p) : Nat → Nat
  | 0 => 0
  | j+1 => upperNext p j (numRun x j) (x (upperSweep p j)).val

private theorem initSweep {p : Nat} [NeZero p] (x : Fin p → Fin p) (r : Nat) (hr : r ≤ p) :
    numRun x (r*p) = if upGood x r then 0 else 2 := by
  classical
  induction r with
  | zero =>
    simp [numRun, upGood]
  | succ r ih =>
    have hp := NeZero.pos p
    have hri : r < p := by omega
    have hbase := ih (by omega)
    have localstate : ∀ t, t < p →
        numRun x (r*p+t) = if upGood x r then min 2 (pref x r t) else 2 := by
      intro t; induction t with
      | zero => intro _; simpa [pref] using hbase
      | succ t ih' =>
        intro ht
        have ht' : t < p := by omega
        have hd : (r*p+t)/p = r := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht']; omega
        have hm : (r*p+t)%p = t := by simp [Nat.add_mod, Nat.mod_eq_of_lt ht']
        have E : Fin.ofNat p t = ⟨t,ht'⟩ := Fin.ext (Nat.mod_eq_of_lt ht')
        rw [show r*p+(t+1)=r*p+t+1 by omega, numRun, ih' ht', sweep_at r t ht']
        simp only [upperNext, hd, hm, show t+1 ≠ p by omega, ite_false,
          pref, Finset.sum_range_succ, upHit, E]
        by_cases hg : upGood x r <;>
          by_cases ha : (x (orient p r ⟨t,ht'⟩)).val = r <;>
          simp only [hg, ha, ite_true, ite_false] <;> omega
    let t := p-1
    have ht : t < p := by dsimp [t]; omega
    have hs : t+1 = p := by dsimp [t]; omega
    have hd : (r*p+t)/p = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt ht]; omega
    have hm : (r*p+t)%p = t := by simp [Nat.add_mod, Nat.mod_eq_of_lt ht]
    have E : Fin.ofNat p t = ⟨t,ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
    have full : pref x r t + (if (x (orient p r ⟨t,ht⟩)).val = r then 1 else 0) =
         upFiber x ⟨r,hri⟩ := by
      have he : pref x r (t+1) = _ := pref_full x r hri ▸ congrArg (pref x r) hs
      simpa only [pref, Finset.sum_range_succ, upHit, E] using he
    rw [show (r+1)*p = r*p+t+1 by rw [Nat.succ_mul]; omega, numRun, localstate t ht, sweep_at r t ht]
    simp only [upperNext, hd, hm, hs, ite_true]
    rw [upGood_succ x r hri]
    by_cases hg : upGood x r <;>
      by_cases ha : (x (orient p r ⟨t,ht⟩)).val = r <;>
      simp only [hg, ha, ite_true, ite_false, true_and, false_and] at * <;>
      split_ifs <;> omega

private theorem good_iff_bij {p : Nat} [NeZero p] (x : Fin p → Fin p) :
    upGood x (p-1) ↔ Function.Bijective x := by
  classical
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
    have hsum : n+1 = ∑ y, upFiber x y := by
      simpa [upFiber] using (Finset.card_eq_sum_card_fiberwise (f:=x)
        (s:=Finset.univ) (t:=Finset.univ) (by simp))
    have he (i : Fin n) : upFiber x i.castSucc = 1 := h _ (by simp)
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_one] at hsum
    apply Finite.surjective_iff_bijective.mp
    intro y
    have H : upFiber x y = 1 := Fin.lastCases (by omega) he y
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun z => x z = y)).card by
      change 0 < upFiber x y; omega)
    exact ⟨a,(Finset.mem_filter.mp ha).2⟩
  · intro h y _
    obtain ⟨a,ha⟩ := h.surjective y
    have H : (Finset.univ.filter (fun z => x z = y)) = {a} := by
      ext b; simp [← ha,h.injective.eq_iff]
    simp [upFiber,H]

def upperRun {p q : Nat} (len : Nat) (pos : Nat → Fin p) (start : Fin q)
    (stepAt : Nat → Fin q → Fin p → Fin q) (x : Fin p → Fin p) : Fin q :=
  (List.range len).foldl (fun state j => stepAt j state (x (pos j))) start

def upperDecides {p : Nat} (F : (Fin p → Fin p) → Prop) (q len : Nat)
    (pos : Nat → Fin p) : Prop :=
  ∃ (start : Fin q) (stepAt : Nat → Fin q → Fin p → Fin q) (accept : Fin q → Prop),
    ∀ x, F x ↔ accept (upperRun len pos start stepAt x)

theorem upperThree {p : Nat} [NeZero p] (F : (Fin p → Fin p) → Prop)
    (hF : ∀ x, F x ↔ ¬ Function.Bijective x) (q : Nat) (hq : 3 ≤ q) :
    upperDecides F q ((p-1)*p) (upperSweep p) := by
  classical
  let start : Fin q := ⟨0,by omega⟩
  let stepAt (j : Nat) (s : Fin q) (a : Fin p) : Fin q :=
    ⟨upperNext p j s.val a.val, Nat.lt_of_le_of_lt (upperNext_le ..) (by omega)⟩
  refine ⟨start, stepAt, fun s => s.val = 2, ?_⟩
  intro x
  have he (len : Nat) :
      (upperRun len (upperSweep p) start stepAt x).val = numRun x len := by
    induction len with
    | zero => rfl
    | succ j ih =>
      simp only [upperRun,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      change upperNext p j (upperRun j _ start stepAt x).val _ = _
      rw [ih]
      rfl
  change F x ↔ (upperRun _ _ start stepAt x).val = 2
  rw [he, initSweep x (p-1) (by omega), hF x, ← good_iff_bij x]
  by_cases h : upGood x (p-1) <;> simp [h]

theorem upperTwo (F : (Fin 2 → Fin 2) → Prop)
    (hF : ∀ x, F x ↔ ¬ Function.Bijective x) (q : Nat) (hq : 2 ≤ q) :
    ∃ len pos, upperDecides F q len pos := by
  classical
  let pos (j : Nat) := Fin.ofNat 2 j
  let start : Fin q := ⟨0,by omega⟩
  let stepAt (j : Nat) (z : Fin q) (a : Fin 2) : Fin q :=
    if j = 0 then ⟨a.val, Nat.lt_of_lt_of_le a.isLt hq⟩
    else if z.val = a.val then ⟨1,by omega⟩ else ⟨0,by omega⟩
  refine ⟨2, pos, start, stepAt, fun s => s.val = 1, ?_⟩
  intro x
  have reader : upperRun 2 pos start stepAt x =
       (if (x 0).val = (x 1).val then (⟨1,by omega⟩ : Fin q) else ⟨0,by omega⟩) := by
    rfl
  rw [hF, reader]
  by_cases h : x 0 = x 1
  · have nf (hf : Function.Bijective x) : False := by
      have H : (0 : Fin 2) = 1 := hf.injective h
      contradiction
    simp only [ite_eq_left (congrArg Fin.val h)]
    exact ⟨fun _ => True.intro, fun _ => nf⟩
  · have hf : Function.Injective x := by
      intro a b hEq
      fin_cases a <;> fin_cases b <;> simp_all [ne_comm]
    have hn : (x 0).val ≠ (x 1).val := fun he => h (Fin.ext he)
    simp only [ite_eq_right hn]
    constructor
    · exact fun bad => (bad (Finite.injective_iff_bijective.mp hf)).elim
    · intro z; contradiction

end K29D2937


namespace K29D2937

private theorem two_translate (f : Fin 2 → Fin 2) (h : f 0 ≠ f 1) (z : Fin 2) :
    f z = z + f 0 := by
  have hz := (f 0).isLt
  have ho := (f 1).isLt
  fin_cases z
  · simp
  · have hn : (f 0).val ≠ (f 1).val := fun e => h (Fin.ext e)
    apply Fin.ext
    change (f 1).val = (1 + (f 0).val) % 2
    omega

private theorem sliced_sum {p : Nat} (hp : 4 ≤ p) (L : List Nat) (pos : Nat → Fin p)
    (start : Fin 2) (stepAt : Nat → Fin 2 → Fin p → Fin 2) :
    ∃ (pin symbol : Fin p) (base : Fin 2) (g : Fin p → Fin p → Fin 2),
      ∀ x : Fin p → Fin p, x pin = symbol →
        L.foldl (fun state j => stepAt j state (x (pos j))) start = base + ∑ i, g i (x i) := by
  classical
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, start, fun _ _ => 0, ?_⟩
    simp
  | append_singleton L j ih =>
    by_cases reset : ∃ s, stepAt j 0 s = stepAt j 1 s
    · obtain ⟨s,hs⟩ := reset
      refine ⟨pos j,s,stepAt j 0 s,fun _ _ => 0, ?_⟩
      intro x hx
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hx, Finset.sum_const_zero, add_zero]
      generalize L.foldl _ start = z
      fin_cases z <;> simp_all
    · obtain ⟨pin,s,base,g,hg⟩ := ih
      refine ⟨pin,s,base,fun i a => g i a + if i = pos j then stepAt j 0 a else 0, ?_⟩
      intro x hx
      have h := two_translate (fun z => stepAt j z (x (pos j))) (fun h => reset ⟨_,h⟩)
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [h, hg x hx, Finset.sum_add_distrib]
      simp [add_assoc]

private theorem sum_flips {p : Nat} (g : Fin p → Fin p → Fin 2) (j a b : Fin p)
    (h : g j a ≠ g j b) (x : Fin p → Fin p) :
    (∑ i, g i (Function.update x j a i)) ≠ ∑ i, g i (Function.update x j b i) := by
  classical
  intro eq
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add Finset.univ (fun i => g i (Function.update x j b i)) (Finset.mem_univ j)] at eq
  have he : ∑ i ∈ Finset.univ.erase j, g i (Function.update x j a i) =
      ∑ i ∈ Finset.univ.erase j, g i (Function.update x j b i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  simp only [he, Function.update_self, add_right_inj] at eq
  exact h eq

private theorem same_accept (P : Fin 2 → Prop) (h : P 0 ↔ P 1) (s t : Fin 2) : P s ↔ P t := by
  fin_cases s <;> fin_cases t <;> simp_all

private theorem flip_accept (P : Fin 2 → Prop) (h : ¬(P 0 ↔ P 1)) (s t : Fin 2) (hst : s ≠ t) :
    P s ↔ ¬P t := by
  classical
  fin_cases s <;> fin_cases t <;> simp_all <;> tauto

theorem reset_slice {p : Nat} (hp : 4 ≤ p) (len : Nat) (pos : Nat → Fin p)
    (start : Fin 2) (stepAt : Nat → Fin 2 → Fin p → Fin 2) (accept : Fin 2 → Prop) :
    let R := fun x : Fin p → Fin p => accept ((List.range len).foldl
      (fun state j => stepAt j state (x (pos j))) start)
    ∃ pin symbol : Fin p,
      (∀ x y : Fin p → Fin p, x pin = symbol → y pin = symbol → (R x ↔ R y)) ∨
      ∃ j a b : Fin p, j ≠ pin ∧ ∀ x : Fin p → Fin p, x pin = symbol →
        (R (Function.update x j a) ↔ ¬R (Function.update x j b)) := by
  classical
  dsimp only
  obtain ⟨pin,s,base,g,hg⟩ := sliced_sum hp (List.range len) pos start stepAt
  refine ⟨pin,s,?_⟩
  by_cases ha : accept 0 ↔ accept 1
  · exact Or.inl fun _ _ _ _ => same_accept _ ha _ _
  by_cases vary : ∃ j a b, j ≠ pin ∧ g j a ≠ g j b
  · obtain ⟨j,a,b,hj,h⟩ := vary
    right
    refine ⟨j,a,b,hj,?_⟩
    intro x hx
    apply flip_accept _ ha
    have hpa : Function.update x j a pin = s := by simpa [Function.update_of_ne hj.symm] using hx
    have hpb : Function.update x j b pin = s := by simpa [Function.update_of_ne hj.symm] using hx
    rw [hg _ hpa, hg _ hpb]
    exact fun h' => sum_flips g j a b h x (add_left_cancel h')
  · left
    intro x y hx hy
    rw [hg _ hx, hg _ hy]
    have eq : (∑ i, g i (x i)) = ∑ i, g i (y i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = pin
      · subst i; rw [hx,hy]
      · by_contra hn; exact vary ⟨i,x i,y i,hi,hn⟩
    rw [eq]

end K29D2937

namespace K2937
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable _
theorem permSlice (p : ℕ) (pin symbol : Fin p) :
  ((Finset.univ : Finset (Fin p → Fin p)).filter (fun x => x pin = symbol ∧ Function.Bijective x)).card =
  (p-1).factorial := by
  classical
  cases p with
  | zero => exact Fin.elim0 pin
  | succ n =>
    let S := (Finset.univ : Finset (Fin (n+1) → Fin (n+1))).filter
      (fun x => x pin = symbol ∧ Function.Bijective x)
    let σ : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 pin
    let lift (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
      σ.trans (Equiv.Perm.decomposeFin.symm (symbol,e))
    have key (e : Equiv.Perm (Fin n)) : lift e pin = symbol := by
      simp [lift,σ]
    let φ (e : Equiv.Perm (Fin n)) : ↥S := ⟨lift e,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, key e, (lift e).bijective⟩⟩
    have inj : Function.Injective φ := by
      intro e f hef
      have h : lift e = lift f := Equiv.ext (congrFun (congrArg Subtype.val hef))
      have heq : Equiv.Perm.decomposeFin.symm (symbol,e) =
          Equiv.Perm.decomposeFin.symm (symbol,f) := by
        apply Equiv.ext; intro i
        simpa [lift] using DFunLike.congr_fun h (σ.symm i)
      exact congrArg Prod.snd (Equiv.Perm.decomposeFin.symm.injective heq)
    have sur : Function.Surjective φ := by
      rintro ⟨f,hf⟩
      obtain ⟨hpin,hbij⟩ := (Finset.mem_filter.mp hf).2
      let g := σ.symm.trans (Equiv.ofBijective f hbij)
      let z := Equiv.Perm.decomposeFin g
      have hz : Equiv.Perm.decomposeFin.symm z = g := Equiv.symm_apply_apply _ _
      have hz1 : z.1 = symbol := by
        have hval := DFunLike.congr_fun hz 0
        have hde : Equiv.Perm.decomposeFin.symm z 0 = z.1 := by
          rw [show z = (z.1,z.2) by rfl, Equiv.Perm.decomposeFin_symm_apply_zero]
        rw [hde] at hval
        simpa [g,σ,hpin] using hval
      have hpair : (symbol,z.2) = z := by rw [← hz1]
      refine ⟨z.2, Subtype.ext (funext fun i => ?_)⟩
      change Equiv.Perm.decomposeFin.symm (symbol,z.2) (σ i) = f i
      rw [hpair,hz]
      simp [g]
    have hc := Fintype.card_of_bijective ⟨inj,sur⟩
    rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_coe S] at hc
    simpa [S] using hc.symm
end K2937

namespace K2937
open Finset Function
noncomputable local instance propDec (p : Prop) : Decidable p := Classical.propDecidable p

private theorem factorial_gap_aux (n : ℕ) : 2 * (n+3).factorial ≤ (n+4)^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n.succ+3 = (n+3)+1 by omega, Nat.factorial_succ, show n.succ+2 = (n+2)+1 by omega, pow_succ]
    have h : (n+4)^(n+2) ≤ (n.succ+4)^(n+2) := Nat.pow_le_pow_left (by omega) _
    calc 2 * ((n+3+1) * (n+3).factorial) = (2*(n+3).factorial)*(n+4) := by ring
         _ ≤ (n.succ+4)^(n+2)*(n.succ+4) := Nat.mul_le_mul (ih.trans h) (by omega)

private theorem factorial_gap {p : ℕ} (hp : 4 ≤ p) : 2*(p-1).factorial ≤ p^(p-2) := by
  have e : p-4+4=p := by omega
  simpa only [show p-4+3=p-1 by omega, show p-4+2=p-2 by omega, e] using factorial_gap_aux (p-4)

private theorem plenty {p : Nat} (pin symbol j : Fin p) (hj : j ≠ pin)
    (R : (Fin p → Fin p) → Prop)
    (h : ∀ x : Fin p → Fin p, x pin = symbol →
      ∃ y : Fin p → Fin p, y pin = symbol ∧ ¬ R y ∧ ∀ i, i ≠ j → y i = x i) :
    p^(p-2) ≤ (Finset.univ.filter (fun x : Fin p → Fin p => x pin = symbol ∧ ¬R x)).card := by
  classical
  let coords : Finset (Fin p) := (Finset.univ.erase pin).erase j
  let Words := ↥coords → Fin p
  let extend (g : Words) (i : Fin p) := if hi : i ∈ coords then g ⟨i, hi⟩ else symbol
  have hpin (g : Words) : extend g pin = symbol := by simp [extend,coords]
  choose y hy using fun g : Words => h (extend g) (hpin g)
  let target := Finset.univ.filter (fun x : Fin p → Fin p => x pin = symbol ∧ ¬R x)
  let lift (g : Words) : ↥target := ⟨y g, by simp [target,(hy g).1,(hy g).2.1]⟩
  have hinj : Function.Injective lift := by
    intro f g he
    have eq : y f = y g := congrArg Subtype.val he
    funext i
    have hi := i.property
    have hij : i.val ≠ j := (Finset.mem_erase.mp hi).1
    have ef := (hy f).2.2 i hij
    have eg := (hy g).2.2 i hij
    simpa [extend,hi] using (ef.symm.trans ((congrFun eq i).trans eg))
  have hc : coords.card = p-2 := by
    simp only [coords, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcard := Fintype.card_le_of_injective lift hinj
  rw [Fintype.card_coe target] at hcard
  simpa only [Words, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hc] using hcard

theorem sliceErrors_of_card (p : ℕ) (hp : 4 ≤ p) (F R : (Fin p → Fin p) → Prop)
    (hf : ∀ x, F x ↔ ¬ Function.Bijective x)
    (hper : ∀ pin symbol : Fin p, ((Finset.univ : Finset (Fin p → Fin p)).filter
      (fun x => x pin = symbol ∧ Function.Bijective x)).card = (p-1).factorial)
    (hreset : ∃ pin symbol : Fin p,
      (∀ x y : Fin p → Fin p, x pin = symbol → y pin = symbol → (R x ↔ R y)) ∨
      ∃ (j a b : Fin p), j ≠ pin ∧ ∀ x : Fin p → Fin p, x pin = symbol →
        (R (Function.update x j a) ↔ ¬ R (Function.update x j b))) :
    ∃ pin symbol : Fin p, (p-1).factorial ≤ ((Finset.univ : Finset (Fin p → Fin p)).filter
      (fun x => x pin = symbol ∧ ¬ (F x ↔ R x))).card := by
  classical
  obtain ⟨pin, symbol, hr⟩ := hreset
  refine ⟨pin,symbol,?_⟩
  let err := Finset.univ.filter (fun x : Fin p → Fin p => x pin = symbol ∧ ¬(F x ↔ R x))
  let perm := Finset.univ.filter (fun x : Fin p → Fin p => x pin = symbol ∧ Function.Bijective x)
  let neg := Finset.univ.filter (fun x : Fin p → Fin p => x pin = symbol ∧ ¬R x)
  change (p-1).factorial ≤ err.card
  have hpos : perm.card = (p-1).factorial := hper pin symbol
  have enough (h : p^(p-2) ≤ neg.card) : (p-1).factorial ≤ err.card := by
    have inc : neg ⊆ perm ∪ err := by
      intro x hx
      obtain ⟨hxpin,hxneg⟩ : x pin = symbol ∧ ¬R x := by simpa [neg] using hx
      by_cases hbi : Function.Bijective x
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxpin,hbi⟩)
      · have hFx := (hf x).2 hbi
        simp [err,hxpin,hFx,hxneg]
    have hu := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
    have hn := factorial_gap hp
    omega
  rcases hr with hc | ⟨j,a,b,hj,hflip⟩
  · by_cases hall : ∀ x : Fin p → Fin p, x pin = symbol → R x
    · rw [← hpos]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hi,hb⟩ : x pin = symbol ∧ Function.Bijective x := by simpa [perm] using hx
      have hrx := hall x hi
      simpa [err,hi,hrx,hf x] using hb
    · push Not at hall
      obtain ⟨z,hz,hn⟩ := hall
      let zero : Fin p := ⟨0,by omega⟩
      let one : Fin p := ⟨1,by omega⟩
      have hjex : ∃ j : Fin p, j ≠ pin := by
        by_cases he : zero = pin
        · exact ⟨one, by rw [← he]; exact fun e => by have := congrArg Fin.val e; simp [zero,one] at this⟩
        · exact ⟨zero,he⟩
      obtain ⟨j,hj⟩ := hjex
      apply enough
      apply plenty pin symbol j hj R
      intro x hx
      exact ⟨x,hx,fun e => hn ((hc x z hx hz).1 e),fun _ _ => rfl⟩
  · apply enough
    apply plenty pin symbol j hj R
    intro x hx
    by_cases ha : R (Function.update x j a)
    · refine ⟨Function.update x j b,?_,(hflip x hx).1 ha,?_⟩
      · simpa [Function.update_of_ne (Ne.symm hj)] using hx
      · intro i hi
        exact Function.update_of_ne hi _ _
    · refine ⟨Function.update x j a,?_,ha,?_⟩
      · simpa [Function.update_of_ne (Ne.symm hj)] using hx
      · intro i hi
        exact Function.update_of_ne hi _ _
end K2937

namespace K2937
open K29D2937
open scoped Classical

theorem logic {p : Nat} [NeZero p] (hp : p=2 ∨ 4 ≤ p)
    (F : (Fin p → Fin p) → Prop) (hf : ∀ x, F x ↔ ¬Function.Bijective x) :
    (∀ q : Nat, (∃ len pos, upperDecides F q len pos) ↔
      (if p=2 then 2 else 3) ≤ q) ∧
    upperDecides F 3 ((p-1)*p) (upperSweep p) ∧
    (4 ≤ p → ∀ (len : Nat) (pos : Nat → Fin p) (start : Fin 2)
       (stepAt : Nat → Fin 2 → Fin p → Fin 2) (accept : Fin 2 → Prop),
       ∃ pin symbol : Fin p, (p-1).factorial ≤ ((Finset.univ : Finset (Fin p → Fin p)).filter
         (fun x => x pin = symbol ∧ ¬(F x ↔ accept (upperRun len pos start stepAt x)))).card) := by
  classical
  have errors (H : 4 ≤ p) (len : Nat) (pos : Nat → Fin p) (start : Fin 2)
      (stepAt : Nat → Fin 2 → Fin p → Fin 2) (accept : Fin 2 → Prop) :=
    sliceErrors_of_card p H F (fun x => accept (upperRun len pos start stepAt x)) hf
      (permSlice p) (reset_slice H len pos start stepAt accept)
  refine ⟨?_,upperThree F hf 3 (by omega),errors⟩
  intro q
  constructor
  · rintro ⟨len,pos,start,stepAt,accept,correct⟩
    have q2 : 2 ≤ q := by
      by_contra! small
      have stateEq (x y : Fin p → Fin p) :
          upperRun len pos start stepAt x = upperRun len pos start stepAt y :=
        Fin.ext (by have ha := (upperRun len pos start stepAt x).isLt
                    have hb := (upperRun len pos start stepAt y).isLt; omega)
      let a : Fin p := ⟨0,by omega⟩
      let b : Fin p := ⟨1,by omega⟩
      have hab : a ≠ b := fun e => by have := congrArg Fin.val e; simp [a,b] at this
      have hconst : ¬Function.Bijective (fun _ : Fin p => a) := fun h => hab (h.1 (show (fun _ : Fin p => a) a = a by rfl))
      have hh := (correct (fun _ => a)).1 ((hf _).2 hconst)
      rw [stateEq (fun _ => a) id] at hh
      exact (hf id).1 ((correct _).2 hh) Function.bijective_id
    by_cases h2 : p=2
    · simpa [h2] using q2
    · simp only [if_neg h2]
      by_contra! hq
      obtain rfl : q=2 := by omega
      obtain ⟨pin,symbol,err⟩ := errors (hp.resolve_left h2) len pos start stepAt accept
      have z : (Finset.univ.filter (fun x : Fin p → Fin p =>
          x pin = symbol ∧ ¬(F x ↔ accept (upperRun len pos start stepAt x)))) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        exact fun x _ hx => hx.2 (correct x)
      rw [z,Finset.card_empty] at err
      have := Nat.factorial_pos (p-1)
      omega
  · intro h
    rcases hp with rfl | hp
    · exact upperTwo F hf q (by simpa using h)
    · have hp2 : p ≠ 2 := by omega
      exact ⟨_,_,upperThree F hf q (by simpa [hp2] using h)⟩
end K2937

end PEqualNP.Outside.L_lib_2937_aux

theorem PEqualNP.Outside.L_lib_2937 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
  (∀ q : Nat, (∃ (len : Nat) (pos : Nat → V), decides q len pos) ↔
    (if p=2 then 2 else 3) ≤ q) ∧
  decides 3 ((p-1)*p) sweep ∧
  (4 ≤ p → ∀ (len : Nat) (pos : Nat → V) (start : Fin 2)
      (stepAt : Nat → Fin 2 → Fin p → Fin 2) (accept : Fin 2 → Prop),
    ∃ (pin : V) (symbol : Fin p), (p-1).factorial ≤ ((Finset.univ : Finset (V → Fin p)).filter (fun x =>
      x pin = symbol ∧ ¬ (F x ↔ accept (run 2 len pos start stepAt x)))).card) := by
  intro k n p m V h bottom fits F run decides sweep
  have hp : p = 2 ∨ 4 ≤ p := by dsimp [p,n]; omega
  have hf : ∀ x : Fin p → Fin p, F x ↔ ¬Function.Bijective x :=
    fun x => PEqualNP.Outside.L_lib_2937_aux.K29Winding.physBij k x
  convert PEqualNP.Outside.L_lib_2937_aux.K2937.logic hp F hf using 0
  dsimp only [decides,run,sweep,V,m,PEqualNP.Outside.L_lib_2937_aux.K29D2937.upperDecides,
    PEqualNP.Outside.L_lib_2937_aux.K29D2937.upperRun,PEqualNP.Outside.L_lib_2937_aux.K29D2937.upperSweep]
  congr!
  exact congrArg (fun d => @Finset.filter _ _ d) (Subsingleton.elim _ _)
