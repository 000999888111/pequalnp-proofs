import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1899_aux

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

lemma lower (b l : Nat) (A B : Word) : (l+1-b)/3 ≤ (options b l A B).card := by
  classical
  let a := pref A b
  obtain ⟨r, hr, hcong⟩ := offset ((A 0).val + 2*(a : Int) - (l : Int)) (B 0).val (by omega) (by have := (B 0).isLt; omega)
  let f : Nat → Nat := fun i => a + r + 3*i
  have inj : Function.Injective f := by intro x y h; dsimp [f] at h; omega
  have incl : (Finset.range ((l+1-b)/3)).image f ⊆ options b l A B := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    have hi' := Finset.mem_range.mp hi
    have ha := (pref_bounds A (j := 0) (b := b) (by omega)).2
    rw [pref_zero] at ha
    have ha' : a ≤ b := by dsimp [a]; omega
    simp only [options, Finset.mem_filter, Finset.mem_range]
    refine ⟨by dsimp [f]; omega, ?_, ?_⟩
    · dsimp [f]
      omega
    · intro j hj
      have hA := pref_bounds A hj
      have hB := (pref_bounds B (j := 0) (b := j) (by omega)).2
      rw [pref_zero] at hB
      dsimp [f, a] at *
      constructor <;> omega
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card incl

def descending (j : ℕ) : Fin 3 := ⟨(2*j)%3, by omega⟩
def ascending (l j : ℕ) : Fin 3 := ⟨(((4-(l:ℤ))%3).toNat + j)%3, by omega⟩

theorem attain_bound (b l : Nat) : ∃ A B, Valid b A ∧ Valid b B ∧ (options b l A B).card = (l+1-b)/3 := by
  classical
  refine ⟨descending, ascending l, ?_, ?_, ?_⟩
  · intro j hj heq
    have h := congrArg Fin.val heq
    simp only [descending] at h
    omega
  · intro j hj heq
    have h := congrArg Fin.val heq
    simp only [ascending] at h
    omega
  · have ha : ∀ i : ℕ, ¬ ((descending i).val+1)%3 = (descending (i+1)).val := by
      intro i; simp only [descending]; omega
    have hb : ∀ i : ℕ, ((ascending l i).val+1)%3 = (ascending l (i+1)).val := by
      intro i; simp only [ascending]; omega
    have ha0 : (descending 0).val = 0 := rfl
    have hb0 : ((ascending l 0).val : ℤ) = (4-(l:ℤ))%3 := by
      simp only [ascending, Nat.add_zero]
      omega
    simp only [options, pref, Up, ha, hb, Finset.filter_false, Finset.card_empty, Finset.filter_true,
      Finset.card_range, Nat.cast_zero, Int.sub_zero, ha0, hb0, Int.zero_add]
    let f := fun i : ℕ => 3*i+2
    rw [show (l+1-b)/3 = ((Finset.range ((l+1-b)/3)).image f).card by
      rw [Finset.card_image_of_injective _ (by intro x y h; dsimp [f] at h; omega),
        Finset.card_range]]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ht, hm, hj⟩
      obtain ⟨_, hd⟩ := hj b le_rfl
      exact ⟨t/3, by omega, by dsimp [f]; omega⟩
    · rintro ⟨i, hi, rfl⟩
      dsimp [f]
      refine ⟨by omega, by omega, ?_⟩
      intro j hj
      constructor <;> omega

end PEqualNP.Outside.L_lib_1899_aux

open PEqualNP.Outside.L_lib_1899_aux in
theorem PEqualNP.Outside.L_lib_1899 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ b l : Nat,
  let W := Nat → Fin 3
  let up := fun (a c : Fin 3) => (a.val+1)%3 = c.val
  let valid := fun (A : W) => ∀ j < b, A j ≠ A (j+1)
  let pref := fun (A : W) (j : Nat) => ((Finset.range j).filter (fun i => up (A i) (A (i+1)))).card
  let options := fun (A B : W) => (Finset.range (l+1)).filter (fun (t : Nat) =>
    (((A 0).val : Int) + 2*(t : Int) - (l : Int)) % 3 = ((B 0).val : Int) ∧
    ∀ j ≤ b, 0 ≤ (t : Int) + (pref B j : Int) - (pref A j : Int) ∧
      (t : Int) + (pref B j : Int) - (pref A j : Int) ≤ (l : Int))
  let occurs := fun (A B : W) (t : Nat) =>
    ∃ f : Nat → Nat → Fin 3,
      (∀ j ≤ b, f 0 j = A j ∧ f l j = B j) ∧
      (∀ i < l, ∀ j ≤ b, f i j ≠ f (i+1) j) ∧ (∀ i ≤ l, ∀ j < b, f i j ≠ f i (j+1)) ∧
      ((Finset.range l).filter (fun i => up (f i 0) (f (i+1) 0))).card = t
  (∀ A B, valid A → valid B →
    (∀ t, occurs A B t ↔ t ∈ options A B) ∧ (l+1-b)/3 ≤ (options A B).card) ∧
  ∃ A B, valid A ∧ valid B ∧ (options A B).card = (l+1-b)/3) := by
  intro b l
  change (∀ A B, Valid b A → Valid b B →
    (∀ t, Occurs b l A B t ↔ t ∈ options b l A B) ∧ (l+1-b)/3 ≤ (options b l A B).card) ∧
    ∃ A B, Valid b A ∧ Valid b B ∧ (options b l A B).card = (l+1-b)/3
  exact ⟨fun A B ha hb => ⟨fun _ => ⟨necessary ha hb, sufficient ha hb⟩, lower b l A B⟩, attain_bound b l⟩
