import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_2415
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

lemma offset (x y : Int) (hy : 0 ≤ y) (hy' : y < 3) :
    ∃ r : Nat, r < 3 ∧ (x + 2*(r : Int)) % 3 = y := by
  let k := (2 * (y - x)) % 3
  have hk : 0 ≤ k := Int.emod_nonneg _ (by decide)
  have hk' : k < 3 := Int.emod_lt_of_pos _ (by decide)
  refine ⟨k.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hk]
  dsimp [k]
  omega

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

theorem block {A B : Word} (ha : Valid 1 A) (hb : Valid 1 B) (d : Nat) :
    ∃ start : Nat, ∀ j < d, Occurs 1 (3*d) A B (start+3*j) := by
  let a := pref A 1
  have ha1 : a ≤ 1 := pref_le_length A 1
  have hb1 := pref_le_length B 1
  obtain ⟨r, hr, cong⟩ := offset ((A 0).val + 2 * (a : Int) - (3*d : Nat)) (B 0).val
    (by omega) (by have := (B 0).isLt; omega)
  refine ⟨a+r, ?_⟩
  intro j hj
  apply (local_iff ha hb).mpr
  dsimp [a] at *
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem sharp {A B : Word} (ha : Valid 1 A) (hb : Valid 1 B)
    (diff : pref A 1 = pref B 1)
    (phase : (B 0).val = ((A 0).val + 1) % 3) (d t : Nat) :
    Occurs 1 (3*d) A B t ↔ ∃ j < d, t = 2+3*j := by
  rw [local_iff ha hb, diff]
  push_cast
  have hc : ((B 0).val : Int) = (((A 0).val : Int)+1) % 3 := by exact_mod_cast phase
  constructor
  · rintro ⟨ht, hm, _, _⟩
    refine ⟨t/3, by omega, by omega⟩
  · rintro ⟨j,hj,rfl⟩
    push_cast
    exact ⟨by omega, by omega, by omega, by omega⟩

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

def binPeriod (m B : Nat) := m*(2*B+4)
def holeMod (m B j : Nat) := if j=0 then 2*B+4 else binPeriod m B
def halfHeight (m B : Nat) (item : Nat → Nat) (j : Nat) :=
  if j=0 then B+2 else m*(B+2)-item (j-1)
def arcWidth (item : Nat → Nat) (j : Nat) :=
  if j=0 then 1 else 2*item (j-1)+1

theorem holeDimensions (m B : Nat) (hm : 0 < m) (item : Nat → Nat)
    (bounds : ∀ i < 3*m, B < 4*item i ∧ 2*item i < B)
    {j : Nat} (hj : j < 3*m+1) :
    0 < halfHeight m B item j ∧ 0 < holeMod m B j ∧ holeMod m B j ≤ binPeriod m B ∧
    2*halfHeight m B item j-1+arcWidth item j = holeMod m B j := by
  have hmul : B+2 ≤ m*(B+2) := by
    simpa using Nat.mul_le_mul_right (B+2) hm
  have heq : binPeriod m B = 2*(m*(B+2)) := by unfold binPeriod; ring
  cases j with
  | zero => simp [halfHeight, holeMod, arcWidth, heq]; omega
  | succ i =>
    have hi := (bounds i (by omega)).2
    simp [halfHeight, holeMod, arcWidth, heq]
    omega

def arc (n : Nat) (start : Int) (width : Nat) (offset : Int) : Prop :=
  ∃ t : Nat, t < width ∧ (start + (t:Int)) % (n:Int) = offset % (n:Int)

theorem arc_cases {n l w : Nat} (hn : 0<n) (hs : l+w = n) (a x : Int) :
    arc n a l x ∨ arc n (a+l) w x := by
  let r := (x-a) % (n : Int)
  have h0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hmax : r < n := Int.emod_lt_of_pos _ (by omega)
  have hr : r ≡ x-a [ZMOD (n:Int)] := by dsimp [r,Int.ModEq]; simp
  have hx : a+r ≡ x [ZMOD (n:Int)] := by
    convert (Int.ModEq.refl a).add hr using 1
    omega
  by_cases h : r < (l:Int)
  · exact Or.inl ⟨r.toNat, by omega, by simpa [Int.ModEq, Int.toNat_of_nonneg h0] using hx⟩
  · right
    refine ⟨(r-l).toNat, by omega, ?_⟩
    have eq : a+l+((r-l).toNat:Int) = a+r := by omega
    rw [eq]; exact hx

theorem arc_disjoint {n l w : Nat} (hs : l+w = n) {a x : Int} :
    arc n a l x → ¬arc n (a+l) w x := by
  rintro ⟨i,hi,ei⟩ ⟨j,hj,ej⟩
  have h : a + i ≡ a + ((l:Int)+j) [ZMOD (n:Int)] := by
    change _ % _ = _ % _
    rw [← add_assoc]; exact ei.trans ej.symm
  have h' : (i:Int) ≡ (l:Int)+j [ZMOD (n:Int)] := by
    simpa only [add_sub_cancel_left] using h.sub (Int.ModEq.refl a)
  change (i:Int) % n = ((l:Int)+j) % n at h'
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h'
  omega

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

theorem pairStep :
    ∀ u v w : Fin 3, u ≠ v → v ≠ w →
    (((u.val : Int) + (Ladder.step u v + Ladder.step v w)) % 3 = w.val ∧
      (Ladder.step u v + Ladder.step v w) % 2 = 0) := by decide +kernel

theorem crossMod {a : Row} (ha : ∀ x < 4, a x ≠ a (x+1)) :
    ((a 1).val + crossRow a) % 3 = ((a 3).val : Int) ∧ crossRow a % 2 = 0 := by
  rw [cross_eq]
  exact pairStep (a 1) (a 2) (a 3) (ha 1 (by decide)) (ha 2 (by decide))

theorem startWind {a b : Row} {h l r : Nat}
    (ha : ∀ x < 4, a x ≠ a (x+1)) (hb : ∀ x < 4, b x ≠ b (x+1))
    (hl : Ladder.Occurs 1 h (leftRail a) (leftRail b) l)
    (hr : Ladder.Occurs 1 h (rightRail a) (rightRail b) r) :
    ∃ w : Int, crossRow a - crossRow b + 2*((r : Int)-l) = 6*w := by
  have hL := ((Ladder.local_iff (railValid ha).1 (railValid hb).1).mp hl).2.1
  have hR := ((Ladder.local_iff (railValid ha).2 (railValid hb).2).mp hr).2.1
  change (((a 1).val : Int) + 2*(l : Int) - h) % 3 = (b 1).val at hL
  change (((a 3).val : Int) + 2*(r : Int) - h) % 3 = (b 3).val at hR
  obtain ⟨a3,a2⟩ := crossMod ha
  obtain ⟨b3,b2⟩ := crossMod hb
  let total := crossRow a - crossRow b + 2*((r : Int)-l)
  refine ⟨total / 6, ?_⟩
  dsimp [total]
  omega

theorem holeInterval {a b : Row} (d : Nat) (hd : 0 < d)
    (ha : ∀ x < 4, a x ≠ a (x+1)) (hb : ∀ x < 4, b x ≠ b (x+1)) :
    ∃ start : Int, ∀ j < 2*d-1, holeWind (3*d) a b (start+j) := by
  obtain ⟨l,hl⟩ := Ladder.block (railValid ha).1 (railValid hb).1 d
  obtain ⟨r,hr⟩ := Ladder.block (railValid ha).2 (railValid hb).2 d
  obtain ⟨w,hw⟩ := startWind ha hb (by simpa using hl 0 hd) (by simpa using hr 0 hd)
  refine ⟨w - (d : Int) + 1, ?_⟩
  intro j hj
  let iL := d-1-j
  let iR := j-(d-1)
  have hL : iL < d := by dsimp [iL]; omega
  have hR : iR < d := by dsimp [iR]; omega
  refine ⟨l+3*iL, r+3*iR, hl iL hL, hr iR hR, ?_⟩
  dsimp [iL,iR]
  omega

def rowPhase (z : Nat) : Fin 3 := ⟨z % 3, Nat.mod_lt _ (by decide)⟩

def sharpFrame (j x : Nat) : Fin 3 := rowPhase (j + if x % 2=0 then 1 else 0)

def sharpMarks (i : Fin 4) (j : Nat) : Fin 3 := sharpFrame j (markX i)

theorem rowPhase_step (j : Nat) :
    ((rowPhase j).val+1)%3 = (rowPhase (j+1)).val := by
  dsimp [rowPhase]
  omega

theorem sharpFrameOK (n : Nat) : frameOK n sharpMarks sharpFrame := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj x hx eq
    have he := congrArg Fin.val eq
    interval_cases x <;> simp [sharpFrame, rowPhase] at he <;> omega
  · intro i hi x hx eq
    have he := congrArg Fin.val eq
    interval_cases x <;> simp [sharpFrame, rowPhase] at he <;> omega
  · intro i j hj
    rfl

theorem sharpValues {n : Nat} {R : Frame} (ok : frameOK n sharpMarks R)
    (j : Nat) (hj : j ≤ 2*n+1) :
    R j 0 = rowPhase (j+1) ∧ R j 1 = rowPhase j ∧
    R j 3 = rowPhase j ∧ R j 4 = rowPhase (j+1) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [markX,sharpMarks,sharpFrame] using ok.2.2 (0 : Fin 4) j hj
  · simpa [markX,sharpMarks,sharpFrame] using ok.2.2 (1 : Fin 4) j hj
  · simpa [markX,sharpMarks,sharpFrame] using ok.2.2 (2 : Fin 4) j hj
  · simpa [markX,sharpMarks,sharpFrame] using ok.2.2 (3 : Fin 4) j hj

theorem sharpCross {n : Nat} {R : Frame} (ok : frameOK n sharpMarks R)
    (j : Nat) (hj : j ≤ 2*n+1) : crossRow (R j) = 0 := by
  obtain ⟨_,h1,h3,_⟩ := sharpValues ok j hj
  have cancel : ∀ u v : Fin 3, u ≠ v → Ladder.step u v + Ladder.step v u = 0 := by decide +kernel
  have diff := ok.1 j hj 1 (by decide)
  rw [h1] at diff
  rw [cross_eq, h1, h3]
  exact cancel _ _ diff

theorem rungPref {A : Ladder.Word} {j : Nat}
    (h0 : A 0 = rowPhase j) (h1 : A 1 = rowPhase (j+1)) : Ladder.pref A 1 = 1 := by
  rw [show 1 = 0+1 by decide, Ladder.pref_succ, Ladder.pref_zero, h0, h1]
  simp [rowPhase_step]

theorem sharpRails {n : Nat} {R : Frame} (ok : frameOK n sharpMarks R)
    (j d t : Nat) (hj : j+1 ≤ 2*n+1) :
    (Ladder.Occurs 1 (3*d) (leftRail (R j)) (leftRail (R (j+1))) t ↔ ∃ k < d, t = 2+3*k) ∧
    (Ladder.Occurs 1 (3*d) (rightRail (R j)) (rightRail (R (j+1))) t ↔ ∃ k < d, t = 2+3*k) := by
  obtain ⟨a0,a1,a3,a4⟩ := sharpValues ok j (by omega)
  obtain ⟨b0,b1,b3,b4⟩ := sharpValues ok (j+1) hj
  have ra := railValid (ok.1 j (by omega))
  have rb := railValid (ok.1 (j+1) hj)
  constructor
  · apply Ladder.sharp ra.1 rb.1
    · rw [rungPref (A := leftRail (R j)) a1 a0, rungPref (A := leftRail (R (j+1))) b1 b0]
    · change (R (j+1) 1).val = ((R j 1).val+1)%3
      rw [a1,b1,rowPhase_step]
  · apply Ladder.sharp ra.2 rb.2
    · rw [rungPref (A := rightRail (R j)) a3 a4, rungPref (A := rightRail (R (j+1))) b3 b4]
    · change (R (j+1) 3).val = ((R j 3).val+1)%3
      rw [a3,b3,rowPhase_step]

theorem sharpHole {n : Nat} {R : Frame} (ok : frameOK n sharpMarks R)
    (i d : Nat) (hi : i < n) (_hd : 0 < d) (w : Int) :
    holeWind (3*d) (R (2*i+1)) (R (2*i+2)) w ↔
    -((d : Int)-1) ≤ w ∧ w ≤ (d : Int)-1 := by
  let j := 2*i+1
  have hj : j+1 ≤ 2*n+1 := by dsimp [j]; omega
  change holeWind (3*d) (R j) (R (j+1)) w ↔ _
  have c1 := sharpCross ok j (by omega)
  have c2 := sharpCross ok (j+1) hj
  constructor
  · rintro ⟨l,r,hl,hr,hw⟩
    obtain ⟨u,hu,rfl⟩ := (sharpRails ok j d l hj).1.mp hl
    obtain ⟨v,hv,rfl⟩ := (sharpRails ok j d r hj).2.mp hr
    rw [c1,c2] at hw
    push_cast at hw
    omega
  · rintro ⟨hw1,hw2⟩
    let u := (-w).toNat
    let v := w.toNat
    have hu : u < d := by dsimp [u]; omega
    have hv : v < d := by dsimp [v]; omega
    refine ⟨2+3*u,2+3*v,(sharpRails ok j d _ hj).1.mpr ⟨u,hu,rfl⟩,
      (sharpRails ok j d _ hj).2.mpr ⟨v,hv,rfl⟩, ?_⟩
    rw [c1,c2]
    dsimp [u,v]
    omega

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

def tileStamp {m b : Nat} (cell : Fin m × Fin (b-1)) : Nat :=
  cell.2.val+1+b*cell.1.val

def tileCover (m b n : Nat) (w : Fin n → Nat) : Prop :=
  ∃ start : Fin n → Nat, ∀ cell : Fin m × Fin (b-1),
    ∃ i : Fin n, ∃ t < w i, (start i + t) % (m*b) = tileStamp cell

theorem tileStampMod {m b : Nat} (cell : Fin m × Fin (b-1)) :
    tileStamp cell % b = cell.2.val+1 := by
  have h := cell.2.isLt
  simp [tileStamp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show cell.2.val+1 < b by omega)]

theorem tileStampDiv {m b : Nat} (cell : Fin m × Fin (b-1)) :
    tileStamp cell / b = cell.1.val := by
  have h := cell.2.isLt
  rw [tileStamp, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem tileStampLt {m b : Nat} (cell : Fin m × Fin (b-1)) :
    tileStamp cell < m*b := by
  have hi := cell.2.isLt
  have hj := cell.1.isLt
  have hle := Nat.mul_le_mul_right b (show cell.1.val+1 ≤ m by omega)
  unfold tileStamp
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm cell.1.val] at hle
  omega

theorem tileStampInj {m b : Nat} : Function.Injective (@tileStamp m b) := by
  intro a c h
  apply Prod.ext
  · apply Fin.ext
    simpa only [tileStampDiv] using congrArg (fun v => v / b) h
  · apply Fin.ext
    have e := congrArg (fun v => v % b) h
    change tileStamp a % b = tileStamp c % b at e
    rw [tileStampMod, tileStampMod] at e
    omega

theorem tileBlock {m b s w : Nat} (hm : 0 < m) (hb : 0 < b)
    (nonblock : ∀ t < w, (s+t) % (m*b) % b ≠ 0) {t : Nat} (ht : t < w) :
    ((s+t) % (m*b))/b = (s % (m*b))/b := by
  let a := s % (m*b)
  have hP : 0 < m*b := Nat.mul_pos hm hb
  have ha : a < m*b := Nat.mod_lt _ hP
  have rem : a % b < b := Nat.mod_lt _ hb
  have hmod : a % b = s % b := Nat.mod_mod_of_dvd _ (dvd_mul_left b m)
  have cap : a % b + w ≤ b := by
    by_contra! bad
    have ht' : b-a % b < w := by omega
    apply nonblock _ ht'
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left b m), Nat.add_mod, ← hmod]
    have de : (b-a % b) % b = b-a % b := by
      have ha0 := nonblock 0 (by omega)
      simp only [Nat.add_zero, Nat.mod_mod_of_dvd _ (dvd_mul_left b m), ← hmod] at ha0
      exact Nat.mod_eq_of_lt (by omega)
    rw [de, Nat.add_sub_of_le (by omega), Nat.mod_self]
  have divlt : a/b < m := (Nat.div_lt_iff_lt_mul hb).2 ha
  have upper := Nat.mul_le_mul_left b (show a/b+1 ≤ m by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm b m] at upper
  have form := Nat.mod_add_div a b
  have atlt : a+t < m*b := by omega
  have htrem : a % b+t < b := by omega
  have sm : (s+t)%(m*b) = a+t := by
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt atlt]
  rw [sm, show a+t = (a % b+t)+b*(a/b) by omega,
    Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt htrem, Nat.zero_add]

theorem tileToBins {m b n : Nat} {w : Fin n → Nat}
    (hm : 0 < m) (hb : 1 < b) (size : (∑ i, w i) = m*(b-1))
    (cov : tileCover m b n w) :
    ∃ assign : Fin n → Fin m, ∀ j, (∑ i, if assign i = j then w i else 0) = b-1 := by
  classical
  obtain ⟨start, cover⟩ := cov
  let D := (i : Fin n) × Fin (w i)
  let G := Fin m × Fin (b-1)
  let pos (p : D) := (start p.1 + p.2.val) % (m*b)
  have fill (c : G) : ∃ p : D, pos p = tileStamp c := by
    obtain ⟨i,t,ht,e⟩ := cover c
    exact ⟨⟨i, t, ht⟩, e⟩
  choose f hf using fill
  have inj : Function.Injective f := by
    intro a c e
    exact tileStampInj ((hf a).symm.trans ((congrArg pos e).trans (hf c)))
  have card : Fintype.card G = Fintype.card D := by simpa [G,D] using size.symm
  let e : G ≃ D := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj, card⟩)
  have addr (p : D) : pos p = tileStamp (e.symm p) := by
    have h := hf (e.symm p)
    change pos (e (e.symm p)) = _ at h
    simpa using h
  have nonblock (i : Fin n) (t : Nat) (ht : t < w i) :
      (start i+t)%(m*b)%b ≠ 0 := by
    change pos ⟨i,t,ht⟩ % b ≠ 0
    rw [addr, tileStampMod]
    omega
  let assign (i : Fin n) : Fin m :=
    ⟨(start i % (m*b))/b, (Nat.div_lt_iff_lt_mul (by omega)).2 (Nat.mod_lt _ (Nat.mul_pos hm (by omega)))⟩
  have which (p : D) : assign p.1 = (e.symm p).1 := by
    apply Fin.ext
    change (start p.1 % (m*b))/b = _
    rw [← tileBlock hm (by omega) (nonblock p.1) p.2.isLt]
    change pos p / b = _
    rw [addr, tileStampDiv]
  refine ⟨assign, fun j => ?_⟩
  have summ := e.sum_comp (fun p : D => if assign p.1 = j then 1 else 0 : D → Nat)
  have hleft : (∑ c : G, if assign (e c).1 = j then 1 else 0 : Nat) = b-1 := by
    simp_rw [which (e _), Equiv.symm_apply_apply]
    change (∑ c : Fin m × Fin (b-1), if c.1 = j then 1 else 0 : Nat) = b-1
    rw [Fintype.sum_prod_type]
    change (∑ x : Fin m, ∑ _k : Fin (b-1), if x = j then (1 : Nat) else 0) = b-1
    have indicator (x : Fin m) : (∑ _k : Fin (b-1), if x = j then (1 : Nat) else 0) =
        (if x = j then b-1 else 0) := by
      by_cases h : x = j <;> simp [h]
    simp_rw [indicator]
    simp
  have hright : (∑ p : D, if assign p.1 = j then 1 else 0 : Nat) =
      ∑ i, if assign i = j then w i else 0 := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : assign i = j <;> simp [h]
  exact hright.symm.trans (summ.symm.trans hleft)

theorem tileFiberSum {n m : Nat} (item : Fin n → Nat) (assign : Fin n → Fin m) (j : Fin m) :
    (∑ i, if assign i = j then 2*item i+1 else 0) =
      2 * (∑ i, if assign i = j then item i else 0) +
      (Finset.univ.filter (fun i => assign i = j)).card := by
  classical
  simp only [← Finset.sum_filter]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp

theorem tileTriple {n m B : Nat} (item : Fin n → Nat) (assign : Fin n → Fin m)
    (bounds : ∀ i, B < 4*item i ∧ 2*item i < B)
    (bins : ∀ j, (∑ i, if assign i = j then 2*item i+1 else 0) = 2*B+3)
    (j : Fin m) :
    (Finset.univ.filter (fun i => assign i = j)).card = 3 ∧
    (∑ i, if assign i = j then item i else 0) = B := by
  classical
  let S := Finset.univ.filter (fun i => assign i = j)
  have sum := bins j
  rw [tileFiberSum] at sum
  have total : 2 * (∑ i ∈ S, item i) + S.card = 2*B+3 := by
    simpa only [S, Finset.sum_filter] using sum
  have lower : S.card*(B+1) ≤ 4 * ∑ i ∈ S, item i := by
    calc
      _ = ∑ _i ∈ S, (B+1) := by simp
      _ ≤ ∑ i ∈ S, 4*item i := Finset.sum_le_sum (fun i _ => (bounds i).1)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have upper : 2 * (∑ i ∈ S, item i) + S.card ≤ S.card*B := by
    calc
      _ = ∑ i ∈ S, (2*item i+1) := by simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum (fun i _ => (bounds i).2)
      _ = _ := by simp
  have three : S.card = 3 := by
    have h3 : 3 ≤ S.card := by
      by_contra! sm
      have := Nat.mul_le_mul_right B (show S.card ≤ 2 by omega)
      omega
    have h4 : S.card < 4 := by
      by_contra! big
      have := Nat.mul_le_mul_right (B+1) big
      omega
    omega
  refine ⟨three, ?_⟩
  rw [← Finset.sum_filter]
  change ∑ i ∈ S, item i = B
  omega

theorem tilePrefix (v : Nat → Nat) {k n : Nat} (h : k < ∑ u ∈ Finset.range n, v u) :
    ∃ i < n, (∑ u ∈ Finset.range i, v u) ≤ k ∧ k < (∑ u ∈ Finset.range i, v u) + v i := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [Finset.sum_range_succ] at h
    by_cases lt : k < ∑ u ∈ Finset.range n, v u
    · obtain ⟨i, ilt, left, right⟩ := ih lt
      exact ⟨i, by omega, left, right⟩
    · exact ⟨n, by omega, by omega, h⟩

theorem tileOfBins {m b n : Nat} {w : Fin n → Nat}
    (assign : Fin n → Fin m)
    (bins : ∀ j, (∑ i, if assign i = j then w i else 0) = b-1) :
    tileCover m b n w := by
  classical
  let v (j : Fin m) (k : Nat) : Nat := if hk : k < n then
    if assign ⟨k,hk⟩ = j then w ⟨k,hk⟩ else 0 else 0
  have tot (j : Fin m) : (∑ u ∈ Finset.range n, v j u) = b-1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [v] using bins j
  let before (j : Fin m) (i : Nat) := ∑ k ∈ Finset.range i, v j k
  let start (i : Fin n) := 1 + b*(assign i).val + before (assign i) i.val
  refine ⟨start, fun c => ?_⟩
  obtain ⟨k, hk, lo, hi⟩ := tilePrefix (v c.1) (show c.2.val < ∑ u ∈ Finset.range n, v c.1 u by rw [tot]; exact c.2.isLt)
  let i : Fin n := ⟨k,hk⟩
  have mem : assign i = c.1 := by
    by_contra ne
    have hz : v c.1 k = 0 := by simp [v, hk, show assign ⟨k,hk⟩ ≠ c.1 from ne]
    omega
  have vi : v c.1 k = w i := by simp [v, hk, ← mem, i]
  change before c.1 k ≤ c.2.val at lo
  change c.2.val < before c.1 k + v c.1 k at hi
  rw [vi] at hi
  refine ⟨i, c.2.val - before c.1 k, by omega, ?_⟩
  have hstart : start i + (c.2.val - before c.1 k) = tileStamp c := by
    simp only [start, mem, i, tileStamp]
    omega
  rw [hstart, Nat.mod_eq_of_lt (tileStampLt c)]

theorem tileIffPartition (m B : Nat) (hm : 0 < m) (item : Nat → Nat)
    (bounds : ∀ i < 3*m, B < 4*item i ∧ 2*item i < B)
    (total : (∑ i ∈ Finset.range (3*m), item i) = m*B) :
    tileCover m (2*B+4) (3*m) (fun i => 2*item i.val+1) ↔
    ∃ assign : Fin (3*m) → Fin m, ∀ j : Fin m,
      (Finset.univ.filter (fun i => assign i = j)).card = 3 ∧
      (∑ i : Fin (3*m), if assign i = j then item i.val else 0) = B := by
  constructor
  · intro cover
    have tots : (∑ i : Fin (3*m), item i.val) = m*B := by
      simpa only [Fin.sum_univ_eq_sum_range] using total
    have size : (∑ i : Fin (3*m), (2*item i.val+1)) = m*(2*B+4-1) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, tots]
      simp
      ring
    obtain ⟨assign,bins⟩ := tileToBins (b := 2*B+4) (w := fun i : Fin (3*m) => 2*item i.val+1) hm (by omega) size cover
    exact ⟨assign, tileTriple _ assign (fun i => bounds i.val i.isLt) (by simpa using bins)⟩
  · rintro ⟨assign,bins⟩
    apply tileOfBins assign
    intro j
    rw [tileFiberSum, (bins j).1, (bins j).2]
    omega

def tileZeroCover (m b n : Nat) (w : Fin n → Nat) : Prop :=
  ∃ start : Fin n → Int, ∀ q : Int, q % (b : Int) ≠ 0 →
    ∃ i : Fin n, ∃ t < w i, (start i+(t : Int)) % ((m*b : Nat) : Int) = q % ((m*b : Nat) : Int)

theorem tileZeroNormalize {m b n : Nat} (hm : 0 < m) (hb : 1 < b) (w : Fin n → Nat) :
    tileZeroCover m b n w ↔ tileCover m b n w := by
  let P := m*b
  have ppos : 0 < P := Nat.mul_pos hm (by omega)
  have ipos : 0 < (P : Int) := by exact_mod_cast ppos
  have imod (v : Int) : (((v % (P : Int)).toNat : Nat) : Int) = v % (P : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have chooseRep (v : Int) : (((v % (P : Int)).toNat : Nat) : Int) ≡ v [ZMOD (P : Int)] := by
    rw [imod]
    simp [Int.ModEq]
  constructor
  · rintro ⟨start, covers⟩
    let newStart (i : Fin n) := ((start i) % (P : Int)).toNat
    refine ⟨newStart, fun c => ?_⟩
    have away : (tileStamp c : Int) % (b : Int) ≠ 0 := by
      exact_mod_cast (show tileStamp c % b ≠ 0 by rw [tileStampMod]; omega)
    obtain ⟨i,t,ht,found⟩ := covers (tileStamp c : Int) away
    have h : (start i+(t : Int)) ≡ (tileStamp c : Int) [ZMOD (P : Int)] := found
    have hr := (chooseRep (start i)).add_right (t : Int)
    have got : newStart i + t ≡ tileStamp c [MOD P] :=
      Int.natCast_modEq_iff.mp (by simpa [newStart] using hr.trans h)
    exact ⟨i,t,ht, Eq.trans got (Nat.mod_eq_of_lt (tileStampLt c))⟩
  · rintro ⟨start, cover⟩
    refine ⟨fun i => (start i : Int), fun q hq => ?_⟩
    let x := (q % (P : Int)).toNat
    have xeq : (x : Int) = q % (P : Int) := imod q
    have xl : x < P := by exact_mod_cast (show (x : Int) < P by rw [xeq]; exact Int.emod_lt_of_pos _ ipos)
    have xq : (x : Int) ≡ q [ZMOD (P : Int)] := chooseRep q
    have nb : x % b ≠ 0 := by
      intro zero
      apply hq
      have dvd : (b : Int) ∣ (P : Int) := by exact_mod_cast (dvd_mul_left b m)
      have hit : (x : Int) ≡ (0 : Nat) [ZMOD (b : Int)] :=
        Int.natCast_modEq_iff.mpr (by simpa [Nat.ModEq] using zero)
      simpa [Int.ModEq] using (xq.of_dvd dvd).symm.trans hit
    have xmod := Nat.mod_lt x (show 0 < b by omega)
    let c : Fin m × Fin (b-1) :=
      (⟨x/b, (Nat.div_lt_iff_lt_mul (by omega)).mpr xl⟩, ⟨x % b-1, by omega⟩)
    have stamp : tileStamp c = x := by
      change x % b-1+1+b*(x/b)=x
      have := Nat.mod_add_div x b
      omega
    obtain ⟨i,t,ht,h⟩ := cover c
    have nmod : start i + t ≡ x [MOD P] := by
      change (start i + t)%P = x % P
      rw [Nat.mod_eq_of_lt xl, ← stamp]
      exact h
    exact ⟨i,t,ht, (show (start i : Int) + t ≡ (x : Int) [ZMOD (P : Int)] by
      simpa using Int.natCast_modEq_iff.mpr nmod).trans xq⟩

theorem tileCoverPartitionInt (m B : Nat) (hm : 0 < m) (item : Nat → Nat)
    (bounds : ∀ i < 3*m, B < 4*item i ∧ 2*item i < B)
    (total : (∑ i ∈ Finset.range (3*m), item i) = m*B) :
    (∃ start : Fin (3*m) → Int, ∀ offset : Int, offset % ((2*B+4 : Nat) : Int) ≠ 0 →
      ∃ i : Fin (3*m), ∃ t : Nat, t < 2*item i.val+1 ∧
        (start i+(t : Int)) % ((m*(2*B+4) : Nat) : Int) = offset % ((m*(2*B+4) : Nat) : Int)) ↔
    ∃ assign : Fin (3*m) → Fin m, ∀ j : Fin m,
      (Finset.univ.filter (fun i => assign i = j)).card = 3 ∧
      (∑ i : Fin (3*m), if assign i = j then item i.val else 0) = B :=
  (tileZeroNormalize (b := 2*B+4) hm (by omega) _).trans
    (tileIffPartition m B hm item bounds total)


theorem forwardCover (m B : Nat) (hm : 0 < m) (item : Nat → Nat)
    (bounds : ∀ i < 3*m, B < 4*item i ∧ 2*item i < B)
    (C : Marks) (z : Nat → Int)
    (long : modelFits (3*m+1) (holeMod m B) (fun _ => 3*binPeriod m B) C z)
    (short : ¬ modelFits (3*m+1) (holeMod m B) (fun j => 3*halfHeight m B item j) C z) :
    ∃ start : Fin (3*m) → Int, ∀ offset : Int, offset % ((2*B+4 : Nat) : Int) ≠ 0 →
      ∃ i : Fin (3*m), ∃ t : Nat, t < 2*item i.val+1 ∧
        (start i+(t : Int)) % ((m*(2*B+4) : Nat) : Int) = offset % ((m*(2*B+4) : Nat) : Int) := by
  classical
  obtain ⟨R, ok, _⟩ := long
  let N := 3*m+1
  let L (i : Fin N) := 2*halfHeight m B item i.val-1
  have dims (i : Fin N) := holeDimensions m B hm item bounds i.isLt
  have intervals (i : Fin N) : ∃ u : Int, ∀ t < L i,
      holeWind (3*halfHeight m B item i.val) (R (2*i.val+1)) (R (2*i.val+2)) (u+t) :=
    holeInterval _ (dims i).1 (ok.1 _ (by have := i.isLt; dsimp [N] at *; omega))
      (ok.1 _ (by have := i.isLt; dsimp [N] at *; omega))
  choose u hu using intervals
  let base (i : Fin N) := u i-z i.val
  let excluded (i : Fin N) := base i + (L i : Int)
  have hit (q : Int) : ∃ i : Fin N,
      arc (holeMod m B i.val) (excluded i) (arcWidth item i.val) q := by
    by_contra! none
    apply short
    refine ⟨R, ok, q, ?_⟩
    intro j hj
    let i : Fin N := ⟨j,hj⟩
    rcases arc_cases (dims i).2.1 (dims i).2.2.2 (base i) q with good | bad
    · obtain ⟨t,ht,hq⟩ := good
      refine ⟨u i+t, ?_, hu i t ht⟩
      change ((u i-z j)+t) % (holeMod m B j : Int) = _ at hq
      rwa [show (u i+t)-z j = (u i-z j)+t by omega]
    · exact (none i bad).elim
  let zero : Fin N := ⟨0,by dsimp [N]; omega⟩
  let hole (i : Fin (3*m)) : Fin N := ⟨i.val+1, by dsimp [N]; omega⟩
  let pivot := excluded zero
  refine ⟨fun i => excluded (hole i)-pivot, ?_⟩
  intro offset away
  obtain ⟨⟨j,hj⟩, t, ht, h⟩ := hit (offset+pivot)
  cases j with
  | zero =>
    have t0 : t=0 := by simpa [arcWidth] using ht
    subst t
    change (pivot+(0 : Nat)) % ((2*B+4 : Nat) : Int) = (offset+pivot) % ((2*B+4 : Nat) : Int) at h
    have bad : offset ≡ (0 : Int) [ZMOD ((2*B+4 : Nat) : Int)] :=
      Int.ModEq.add_right_cancel' pivot (by simpa [Int.ModEq] using h.symm)
    exact (away (by simpa [Int.ModEq] using bad)).elim
  | succ k =>
    let i : Fin (3*m) := ⟨k,by dsimp [N] at hj; omega⟩
    refine ⟨i,t, by simpa [arcWidth,i] using ht, ?_⟩
    have hh : excluded (hole i) + (t : Int) ≡ offset+pivot [ZMOD ((m*(2*B+4) : Nat) : Int)] := by
      simpa [holeMod, binPeriod, hole, i, Int.ModEq] using h
    have shifted := hh.sub_right pivot
    change excluded (hole i)-pivot+(t : Int) ≡ offset [ZMOD ((m*(2*B+4) : Nat) : Int)]
    rw [show excluded (hole i)-pivot+(t : Int) = excluded (hole i)+(t : Int)-pivot by omega]
    simpa using shifted

theorem sharpForbiddenArc {d M width : Nat} (hd : 0 < d)
    (size : 2*d-1+width = M) {w z shift : Int}
    (small : -((d : Int)-1) ≤ w ∧ w ≤ (d : Int)-1)
    (cong : (w-z) % (M : Int) = shift % (M : Int)) :
    ¬ arc M ((d : Int)-z) width shift := by
  let a : Int := 1-d-z
  let k : Int := w + (d : Int)-1
  have hk : 0 ≤ k := by dsimp [k]; omega
  have first : arc M a (2*d-1) shift := by
    refine ⟨k.toNat, by dsimp [k]; omega, ?_⟩
    rw [Int.toNat_of_nonneg hk]
    have eq : a+k = w-z := by dsimp [a,k]; ring
    exact eq ▸ cong
  have endPt : a + ((2*d-1 : Nat) : Int) = (d : Int)-z := by
    dsimp [a]; omega
  rw [← endPt]
  exact arc_disjoint size first

theorem reverseCover (m B : Nat) (hm : 0 < m) (item : Nat → Nat)
    (bounds : ∀ i < 3*m, B < 4*item i ∧ 2*item i < B)
    (tiling : ∃ start : Fin (3*m) → Int, ∀ offset : Int, offset % ((2*B+4 : Nat) : Int) ≠ 0 →
      ∃ i : Fin (3*m), ∃ t : Nat, t < 2*item i.val+1 ∧
        (start i+(t : Int)) % ((m*(2*B+4) : Nat) : Int) = offset % ((m*(2*B+4) : Nat) : Int)) :
    ∃ (C : Marks) (z : Nat → Int),
      modelFits (3*m+1) (holeMod m B) (fun _ => 3*binPeriod m B) C z ∧
      ¬ modelFits (3*m+1) (holeMod m B) (fun j => 3*halfHeight m B item j) C z := by
  obtain ⟨start, cover⟩ := tiling
  let s : Nat → Int := fun j =>
    match j with
    | 0 => 0
    | i+1 => if hi : i < 3*m then start ⟨i,hi⟩ else 0
  let z (j : Nat) : Int := (halfHeight m B item j : Int) - s j
  refine ⟨sharpMarks,z,?_,?_⟩
  · refine ⟨sharpFrame, sharpFrameOK _, 0, ?_⟩
    intro j hj
    obtain ⟨_,pos,bound,_⟩ := holeDimensions m B hm item bounds hj
    let M := holeMod m B j
    have hp : 0 < (M : Int) := by exact_mod_cast pos
    let w := z j % (M : Int)
    have w0 : 0 ≤ w := Int.emod_nonneg _ (by omega)
    have wM : w < M := Int.emod_lt_of_pos _ hp
    have hP : 0 < binPeriod m B := by omega
    have eq : w ≡ z j [ZMOD (M : Int)] := by simp [w, Int.ModEq]
    refine ⟨w,?_,(sharpHole (sharpFrameOK _) j _ hj hP w).mpr ?_⟩
    · change w-z j ≡ 0 [ZMOD (M : Int)]
      simpa only [sub_self] using eq.sub (Int.ModEq.refl (z j))
    · dsimp [M] at wM
      constructor <;> omega
  · rintro ⟨R,ok,shift,valid⟩
    have blocked (j : Nat) (hj : j < 3*m+1) :
        ¬ arc (holeMod m B j) (s j) (arcWidth item j) shift := by
      obtain ⟨w,cong,wind⟩ := valid j hj
      obtain ⟨hd,_,_,size⟩ := holeDimensions m B hm item bounds hj
      have small := (sharpHole ok j _ hj hd w).mp wind
      have bad := sharpForbiddenArc hd size small cong
      have e : ((halfHeight m B item j : Nat) : Int) - z j = s j := by dsimp [z]; ring
      rwa [e] at bad
    by_cases zero : shift % ((2*B+4 : Nat) : Int) = 0
    · apply blocked 0 (by omega)
      refine ⟨0, by simp [arcWidth], ?_⟩
      simpa [s,holeMod] using zero.symm
    · obtain ⟨i,t,ht,hit⟩ := cover shift zero
      apply blocked (i.val+1) (by have := i.isLt; omega)
      refine ⟨t, ?_, ?_⟩
      · simpa [arcWidth] using ht
      · simpa [s,holeMod,binPeriod,i.isLt] using hit

end PEqualNP.Outside.L_lib_2415

open PEqualNP.Outside.L_lib_2415 in
theorem PEqualNP.Outside.L_lib_2415 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ m B : Nat, 0 < m → ∀ item : Nat → Nat,
  (∀ i < 3*m, B < 4*item i ∧ 2*item i < B) → (∑ i ∈ Finset.range (3*m), item i) = m*B →
  let n := 3*m+1
  let b := 2*B+4
  let P := m*b
  let h := fun (i : Nat) => if i = 0 then 3*(B+2) else 3*(m*(B+2)-item (i-1))
  let modulus := fun (i : Nat) => if i = 0 then b else P
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let fits := fun (H : Nat → Nat) (C : Fin 4 → Nat → Fin 3) (z : Nat → Int) =>
    let bottom := fun (i : Nat) => 1 + ∑ j ∈ Finset.range i, (H j+1)
    let ceilY := bottom n
    let X := fun (i : Fin 4) => if i.val < 2 then i.val else i.val+1
    let Y := fun (j : Nat) => if j = 0 then 0 else if j = 2*n+1 then ceilY else
      bottom ((j-1)/2) + (if j % 2 = 0 then H ((j-1)/2) else 0)
    let live := fun (x y : Nat) => ∀ i < n, ¬ (x = 2 ∧ bottom i < y ∧ y < bottom i + H i)
    ∃ f : Nat → Nat → Fin 3,
      (∀ x ≤ 4, ∀ y ≤ ceilY, live x y →
        (x < 4 → live (x+1) y → f x y ≠ f (x+1) y) ∧
        (y < ceilY → live x (y+1) → f x y ≠ f x (y+1))) ∧
      (∀ i : Fin 4, ∀ j ≤ 2*n+1, f (X i) (Y j) = C i j) ∧
      ∃ shift : Int, ∀ i < n, ∃ w : Int,
        (w-z i) % (modulus i : Int) = (shift) % (modulus i : Int) ∧
        (∑ j ∈ Finset.range 2, (step (f (1+j) (bottom i)) (f (2+j) (bottom i)) -
          step (f (1+j) (bottom i+H i)) (f (2+j) (bottom i+H i)))) +
        (∑ j ∈ Finset.range (H i), (step (f 3 (bottom i+j)) (f 3 (bottom i+j+1)) -
          step (f 1 (bottom i+j)) (f 1 (bottom i+j+1)))) = 6*w
  (∃ C : Fin 4 → Nat → Fin 3, ∃ z : Nat → Int, fits (fun _ => 3*P) C z ∧ ¬ fits h C z) ↔
    ∃ assign : Fin (3*m) → Fin m, ∀ j : Fin m,
      (Finset.univ.filter (fun i => assign i = j)).card = 3 ∧
      (∑ i : Fin (3*m), if assign i = j then item i.val else 0) = B) := by
  classical
  intro m B hm item bounds total
  let long : Nat → Nat := fun _ => 3*binPeriod m B
  let short : Nat → Nat := fun i => 3*halfHeight m B item i
  let stated : Nat → Nat := fun i =>
    if i=0 then 3*(B+2) else 3*(m*(B+2)-item (i-1))
  let n := 3*m+1
  have result : (∃ C : Marks, ∃ z : Nat → Int,
    physicalFits n (holeMod m B) long C z ∧ ¬ physicalFits n (holeMod m B) stated C z) ↔
    ∃ assign : Fin (3*m) → Fin m, ∀ j : Fin m,
      (Finset.univ.filter (fun i => assign i = j)).card = 3 ∧
      (∑ i : Fin (3*m), if assign i = j then item i.val else 0) = B := by
    have eq : stated = short := by
      funext i
      by_cases h : i=0 <;> simp [stated,short,halfHeight,h]
    rw [eq]
    have hn : 0 < n := by dsimp [n]; omega
    have longHeight : ∀ i<n, 2 ≤ long i := by
      intro i _
      have p : 0 < binPeriod m B := Nat.mul_pos hm (by omega)
      dsimp only [long]
      omega
    have shortHeight : ∀ i<n, 2 ≤ short i := by
      intro i hi
      have p := (holeDimensions m B hm item bounds hi).1
      dsimp only [short]
      omega
    have pLong (C : Marks) (z : Nat → Int) := physical_iff_model
      (M := holeMod m B) (H := long) (C := C) (z := z) hn longHeight
    have pShort (C : Marks) (z : Nat → Int) := physical_iff_model
      (M := holeMod m B) (H := short) (C := C) (z := z) hn shortHeight
    constructor
    · rintro ⟨C,z,yes,no⟩
      apply (tileCoverPartitionInt m B hm item bounds total).mp
      exact forwardCover m B hm item bounds C z ((pLong C z).mp yes) (fun hs => no ((pShort C z).mpr hs))
    · intro partition
      have cover := (tileCoverPartitionInt m B hm item bounds total).mpr partition
      obtain ⟨C,z,yes,no⟩ := reverseCover m B hm item bounds cover
      exact ⟨C,z,(pLong C z).mpr yes,fun hs => no ((pShort C z).mp hs)⟩
  convert result using 0
  dsimp only [physicalFits, bot, markX, markY, liveAt, Ladder.step, n, long, short, stated,
    holeMod, binPeriod]
  congr!
