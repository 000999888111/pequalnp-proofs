import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3268

open Classical

noncomputable section

def seqAB : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => let p := seqAB n; (p.1 + 2 * p.2, p.1 + 5 * p.2)

def seqA (n : ℕ) : ℕ := (seqAB n).1

def seqB (n : ℕ) : ℕ := (seqAB n).2

lemma seqA_zero : seqA 0 = 1 := rfl
lemma seqB_zero : seqB 0 = 0 := rfl

lemma seqA_succ (n : ℕ) : seqA (n + 1) = seqA n + 2 * seqB n := by
  simp [seqA, seqB, seqAB]

lemma seqB_succ (n : ℕ) : seqB (n + 1) = seqA n + 5 * seqB n := by
  simp [seqA, seqB, seqAB]

lemma seqA_pos (n : ℕ) : 1 ≤ seqA n := by
  induction n with
  | zero => simp [seqA_zero]
  | succ n ih => rw [seqA_succ]; omega

lemma seqA_le_seqB (n : ℕ) (hn : 1 ≤ n) : seqA n ≤ seqB n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [seqA_succ, seqB_succ]
    omega

lemma seqAB_add (i j : ℕ) :
    seqA (i + j) = seqA i * seqA j + 2 * seqB i * seqB j ∧
    seqB (i + j) = seqA i * seqB j + seqB i * seqA j + 4 * seqB i * seqB j := by
  induction j with
  | zero => simp [seqA_zero, seqB_zero]
  | succ j ih =>
    rcases ih with ⟨ihA, ihB⟩
    rw [← Nat.add_assoc, seqA_succ (i + j), seqB_succ (i + j), seqA_succ j, seqB_succ j, ihA, ihB]
    constructor <;> ring

lemma seqA_mul_le (i j : ℕ) : seqA (i + 1) * seqA (j + 1) ≤ seqA (i + j + 1) := by
  have h1 : seqA (i + j + 1) = seqA (i + (j + 1)) := by ring_nf
  rw [h1, (seqAB_add i (j + 1)).1, seqA_succ i]
  have hle : seqA (j + 1) ≤ seqB (j + 1) := seqA_le_seqB (j + 1) (by omega)
  nlinarith

lemma seqA_closed (n : ℕ) :
    (seqA n : ℝ) = ((3 - Real.sqrt 6) / 6) * (3 + Real.sqrt 6) ^ n +
      ((3 + Real.sqrt 6) / 6) * (3 - Real.sqrt 6) ^ n ∧
    (seqB n : ℝ) = ((3 - Real.sqrt 6) / 6) * ((2 + Real.sqrt 6) / 2) * (3 + Real.sqrt 6) ^ n +
      ((3 + Real.sqrt 6) / 6) * ((2 - Real.sqrt 6) / 2) * (3 - Real.sqrt 6) ^ n := by
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  induction n with
  | zero =>
    simp [seqA_zero, seqB_zero]
    constructor
    · ring
    · nlinarith [hs]
  | succ n ih =>
    rcases ih with ⟨ihA, ihB⟩
    rw [seqA_succ, seqB_succ]
    push_cast
    rw [ihA, ihB]
    constructor
    · rw [pow_succ, pow_succ]
      nlinarith [hs]
    · rw [pow_succ, pow_succ]
      nlinarith [hs]

lemma seqA_bounds (n : ℕ) :
    ((3 - Real.sqrt 6) / 6) * (3 + Real.sqrt 6) ^ n ≤ (seqA n : ℝ) ∧
    (seqA n : ℝ) ≤ (3 + Real.sqrt 6) ^ n := by
  have h6lt : Real.sqrt 6 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlamM_pos : 0 < 3 - Real.sqrt 6 := by linarith
  have hlamP_pos : 0 < 3 + Real.sqrt 6 := by positivity
  have hlamM_le : 3 - Real.sqrt 6 ≤ 3 + Real.sqrt 6 := by
    have := Real.sqrt_nonneg 6
    linarith
  have hcl := (seqA_closed n).1
  have hα : 0 < (3 - Real.sqrt 6) / 6 := by positivity
  have hβ : 0 < (3 + Real.sqrt 6) / 6 := by positivity
  constructor
  · have h2 : 0 ≤ ((3 + Real.sqrt 6) / 6) * (3 - Real.sqrt 6) ^ n := by positivity
    linarith
  · have hpow : (3 - Real.sqrt 6) ^ n ≤ (3 + Real.sqrt 6) ^ n :=
      pow_le_pow_left₀ hlamM_pos.le hlamM_le n
    calc (seqA n : ℝ)
        = ((3 - Real.sqrt 6) / 6) * (3 + Real.sqrt 6) ^ n +
          ((3 + Real.sqrt 6) / 6) * (3 - Real.sqrt 6) ^ n := hcl
      _ ≤ ((3 - Real.sqrt 6) / 6) * (3 + Real.sqrt 6) ^ n +
          ((3 + Real.sqrt 6) / 6) * (3 + Real.sqrt 6) ^ n := by
            gcongr
      _ = (3 + Real.sqrt 6) ^ n := by ring

lemma tendsto_const_div_sq_rpow (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => Real.rpow (c / (n : ℝ) ^ 2) (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  have hn_tendsto : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have hc_tendsto : Filter.Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Real.rpow_zero] using (tendsto_const_nhds (x := c)).rpow h0 (Or.inl hc.ne')
  have hsq : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 2) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h_eq : (fun n : ℕ => ((n : ℝ) ^ 2) ^ (1 / (n : ℝ))) =
        (fun n : ℕ => ((n : ℝ) ^ (1 / (n : ℝ))) ^ (2 : ℝ)) := by
      ext n
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n),
        ← Real.rpow_mul (Nat.cast_nonneg n), mul_comm]
      norm_cast
    rw [h_eq]
    simpa using (hn_tendsto.rpow (tendsto_const_nhds (x := (2 : ℝ))) (Or.inl one_ne_zero))
  have hdiv : Filter.Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ)) / ((n : ℝ) ^ 2) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (1 / 1)) := hc_tendsto.div hsq one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  change c ^ (1 / (n : ℝ)) / ((n : ℝ) ^ 2) ^ (1 / (n : ℝ)) = (c / (n : ℝ) ^ 2) ^ (1 / (n : ℝ))
  rw [← Real.div_rpow hc.le (by positivity)]

lemma tendsto_const_mul_sq_rpow (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => Real.rpow (c * (n : ℝ) ^ 2) (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  have hn_tendsto : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have hc_tendsto : Filter.Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Real.rpow_zero] using (tendsto_const_nhds (x := c)).rpow h0 (Or.inl hc.ne')
  have hsq : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ 2) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have h_eq : (fun n : ℕ => ((n : ℝ) ^ 2) ^ (1 / (n : ℝ))) =
        (fun n : ℕ => ((n : ℝ) ^ (1 / (n : ℝ))) ^ (2 : ℝ)) := by
      ext n
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n),
        ← Real.rpow_mul (Nat.cast_nonneg n), mul_comm]
      norm_cast
    rw [h_eq]
    simpa using (hn_tendsto.rpow (tendsto_const_nhds (x := (2 : ℝ))) (Or.inl one_ne_zero))
  have hmul : Filter.Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ)) * ((n : ℝ) ^ 2) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (1 * 1)) := hc_tendsto.mul hsq
  rw [mul_one] at hmul
  refine hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  change c ^ (1 / (n : ℝ)) * ((n : ℝ) ^ 2) ^ (1 / (n : ℝ)) = (c * (n : ℝ) ^ 2) ^ (1 / (n : ℝ))
  rw [← Real.mul_rpow hc.le (by positivity)]

def acceptsOf {V : Type} (g : V → Bool) (p : Equiv.Perm V) (x : V → Bool) : Prop :=
  ∃ f : Bool → Bool, f false ≠ f true ∧
    ∀ i, Bool.xor (x i) (f (g i)) ≠ Bool.xor (x (p i)) (f (g (p i)))

lemma xor_not_right (a b : Bool) : Bool.xor a (!b) = !(Bool.xor a b) := by
  cases a <;> cases b <;> rfl

lemma acceptsOf_iff {V : Type} (g : V → Bool) (p : Equiv.Perm V) (x : V → Bool) :
    acceptsOf g p x ↔ ∀ i, Bool.xor (x i) (g i) ≠ Bool.xor (x (p i)) (g (p i)) := by
  constructor
  · rintro ⟨f, hf, h⟩ i
    cases h0 : f false <;> cases h1 : f true
    · exact False.elim (hf (h0.trans h1.symm))
    · have hf_id : ∀ b, f b = b := fun b => by cases b <;> assumption
      simpa [hf_id] using h i
    · have hf_not : ∀ b, f b = !b := fun b => by cases b <;> assumption
      have hi := h i
      simp only [hf_not, xor_not_right] at hi
      intro hne
      exact hi (congrArg not hne)
    · exact False.elim (hf (h0.trans h1.symm))
  · intro h
    exact ⟨id, by decide, h⟩

def crossSet {V : Type} [Fintype V] [DecidableEq V] (p : Equiv.Perm V) (S : Finset V) : Finset V :=
  Finset.univ.filter (fun i => i ∈ S ∧ p i ∉ S)

def splice {V : Type} [DecidableEq V] (S : Finset V) (x y : V → Bool) : V → Bool :=
  fun i => if i ∈ S then x i else y i

def goodInt {V : Type} [DecidableEq V] (g : V → Bool) (p : Equiv.Perm V) (S : Finset V)
    (x : V → Bool) : Prop :=
  ∀ i ∈ S, p i ∈ S → Bool.xor (x i) (g i) ≠ Bool.xor (x (p i)) (g (p i))

def goodExt {V : Type} [DecidableEq V] (g : V → Bool) (p : Equiv.Perm V) (S : Finset V)
    (y : V → Bool) : Prop :=
  ∀ i, i ∉ S → p i ∉ S → Bool.xor (y i) (g i) ≠ Bool.xor (y (p i)) (g (p i))

def rowFn {V : Type} [DecidableEq V] (g : V → Bool) (p : Equiv.Perm V) (S : Finset V)
    (inst : ∀ P : Prop, Decidable P) (x : V → Bool) : (V → Bool) → Bool :=
  fun y => @decide (acceptsOf g p (splice S x y)) (inst _)

def encodeRow {V : Type} [Fintype V] [DecidableEq V] (g : V → Bool) (p : Equiv.Perm V)
    (S : Finset V) (x : V → Bool) : Option (crossSet p S → Bool) :=
  if goodInt g p S x then some (fun i => Bool.xor (x i.1) (g i.1)) else none

def decodeRow {V : Type} [Fintype V] [DecidableEq V] (g : V → Bool) (p : Equiv.Perm V)
    (S : Finset V) (inst : ∀ P : Prop, Decidable P) :
    Option (crossSet p S → Bool) → (V → Bool) → Bool
  | none => fun _ => false
  | some u => fun y => @decide
      (goodExt g p S y ∧ ∀ i : crossSet p S, u i ≠ Bool.xor (y (p i.1)) (g (p i.1))) (inst _)

lemma rowFn_eq_decode {V : Type} [Fintype V] [DecidableEq V] (g : V → Bool)
    (p : Equiv.Perm V) (hp : ∀ i, p (p i) = i ∧ p i ≠ i) (S : Finset V)
    (inst : ∀ P : Prop, Decidable P) (x : V → Bool) :
    rowFn g p S inst x = decodeRow g p S inst (encodeRow g p S x) := by
  funext y
  simp only [rowFn, encodeRow]
  split_ifs with hgi
  · simp only [decodeRow]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, acceptsOf_iff]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro i hi hpi
        simpa [splice, hi, hpi] using h i
      · rintro ⟨i, hi⟩
        simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simpa [splice, hi.1, hi.2] using h i
    · rintro ⟨hExt, hCross⟩ i
      by_cases hi : i ∈ S <;> by_cases hpi : p i ∈ S
      · simpa [splice, hi, hpi] using hgi i hi hpi
      · have hmem : i ∈ crossSet p S := by simp [crossSet, hi, hpi]
        simpa [splice, hi, hpi] using hCross ⟨i, hmem⟩
      · have hppi : p (p i) ∉ S := by rw [(hp i).1]; exact hi
        have hmem : p i ∈ crossSet p S := by simp [crossSet, hpi, hppi]
        have hc := hCross ⟨p i, hmem⟩
        rw [(hp i).1] at hc
        simpa [splice, hi, hpi] using hc.symm
      · simpa [splice, hi, hpi] using hExt i hi hpi
  · simp only [decodeRow]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.false_eq_true, iff_false]
    intro hacc
    rw [acceptsOf_iff] at hacc
    apply hgi
    intro i hi hpi
    simpa [splice, hi, hpi] using hacc i

lemma width_le_five_of_cross_le {V : Type} [Fintype V] [DecidableEq V] (g : V → Bool)
    (p : Equiv.Perm V) (hp : ∀ i, p (p i) = i ∧ p i ≠ i) (S : Finset V)
    (inst : ∀ P : Prop, Decidable P) (hc : (crossSet p S).card ≤ 2) :
    (Set.range (rowFn g p S inst)).ncard ≤ 5 := by
  have hsub : Set.range (rowFn g p S inst) ⊆ Set.range (decodeRow g p S inst) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨encodeRow g p S x, (rowFn_eq_decode g p hp S inst x).symm⟩
  have h1 : (Set.range (rowFn g p S inst)).ncard ≤ (Set.range (decodeRow g p S inst)).ncard :=
    Set.ncard_le_ncard hsub
  have h2 : (Set.range (decodeRow g p S inst)).ncard ≤ Fintype.card (Option (crossSet p S → Bool)) := by
    rw [← Set.image_univ]
    calc (decodeRow g p S inst '' Set.univ).ncard
        ≤ (Set.univ : Set (Option (crossSet p S → Bool))).ncard := Set.ncard_image_le
      _ = Fintype.card (Option (crossSet p S → Bool)) := by simp
  have h3 : Fintype.card (Option (crossSet p S → Bool)) = 1 + 2 ^ (crossSet p S).card := by
    simp [add_comm]
  have hpow : 2 ^ (crossSet p S).card ≤ 4 := by
    simpa using Nat.pow_le_pow_right (by norm_num) hc
  linarith

def xWitness {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] (g : V → Bool)
    (p : Equiv.Perm V) (S : Finset V) (u : crossSet p S → Bool) : V → Bool :=
  fun i => Bool.xor (if h : i ∈ crossSet p S then u ⟨i, h⟩ else decide (i < p i)) (g i)

def yWitness {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V] (g : V → Bool)
    (p : Equiv.Perm V) (S : Finset V) (v : crossSet p S → Bool) : V → Bool :=
  fun i => Bool.xor (if h : p i ∈ crossSet p S then !(v ⟨p i, h⟩) else decide (i < p i)) (g i)

lemma xor_xor_cancel (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by
  cases a <;> cases b <;> rfl

lemma not_decide_lt_symm {V : Type} [LinearOrder V] {a b : V} (hab : b ≠ a) :
    decide (a < b) ≠ decide (b < a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, lt_asymm h]
  · exact False.elim (hab rfl)
  · simp [h, lt_asymm h]

lemma witness_accepts_iff {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    (g : V → Bool) (p : Equiv.Perm V) (hp : ∀ i, p (p i) = i ∧ p i ≠ i) (S : Finset V)
    (u v : crossSet p S → Bool) :
    acceptsOf g p (splice S (xWitness g p S u) (yWitness g p S v)) ↔ u = v := by
  rw [acceptsOf_iff]
  constructor
  · intro h
    funext ⟨i, hi⟩
    have hi' := hi
    simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    have hpi : p i ∉ S := hi'.2
    have hppi : p (p i) ∈ crossSet p S := by rw [(hp i).1]; exact hi
    have h0 := h i
    simp only [splice, hi'.1, ↓reduceIte, hpi, xWitness, yWitness, xor_xor_cancel, hi,
      hppi, dite_true] at h0
    have heq_sub : (⟨p (p i), hppi⟩ : crossSet p S) = ⟨i, hi⟩ := Subtype.ext (hp i).1
    rw [heq_sub] at h0
    cases hu : u ⟨i, hi⟩ <;> cases hv : v ⟨i, hi⟩ <;> simp_all
  · rintro rfl i
    by_cases hi : i ∈ S <;> by_cases hpi : p i ∈ S
    · have h1 : i ∉ crossSet p S := by simp [crossSet, hpi]
      have h2 : p i ∉ crossSet p S := by simp [crossSet, (hp i).1, hi]
      simp only [splice, hi, hpi, ↓reduceIte, xWitness, yWitness, xor_xor_cancel, h1, h2,
        dite_false]
      rw [(hp i).1]
      exact not_decide_lt_symm (hp i).2
    · have h1 : i ∈ crossSet p S := by simp [crossSet, hi, hpi]
      have h2 : p (p i) ∈ crossSet p S := by rw [(hp i).1]; exact h1
      simp only [splice, hi, hpi, ↓reduceIte, xWitness, yWitness, xor_xor_cancel, h1, h2,
        dite_true]
      have heq_sub : (⟨p (p i), h2⟩ : crossSet p S) = ⟨i, h1⟩ := Subtype.ext (hp i).1
      rw [heq_sub]
      cases u ⟨i, h1⟩ <;> simp
    · have h1 : p i ∈ crossSet p S := by simp [crossSet, hpi, (hp i).1, hi]
      have h2 : p (p i) ∉ crossSet p S := by rw [(hp i).1]; simp [crossSet, hi]
      simp only [splice, hi, hpi, ↓reduceIte, xWitness, yWitness, xor_xor_cancel, h1, h2,
        dite_true]
      cases u ⟨p i, h1⟩ <;> simp
    · have h1 : p i ∉ crossSet p S := by simp [crossSet, hpi]
      have h2 : p (p i) ∉ crossSet p S := by rw [(hp i).1]; simp [crossSet, hi]
      simp only [splice, hi, hpi, ↓reduceIte, xWitness, yWitness, xor_xor_cancel, h1, h2,
        dite_false]
      rw [(hp i).1]
      exact not_decide_lt_symm (hp i).2

lemma cross_le_of_width_le_five {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    (g : V → Bool) (p : Equiv.Perm V) (hp : ∀ i, p (p i) = i ∧ p i ≠ i) (S : Finset V)
    (inst : ∀ P : Prop, Decidable P) (hw : (Set.range (rowFn g p S inst)).ncard ≤ 5) :
    (crossSet p S).card ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ (crossSet p S).card := by
    change ¬ ((crossSet p S).card ≤ 2) at hgt
    exact Nat.lt_of_not_ge hgt
  have hinj : Function.Injective (fun u : crossSet p S → Bool => rowFn g p S inst (xWitness g p S u)) := by
    intro u v huv
    have hev := congr_fun huv (yWitness g p S v)
    simp only [rowFn] at hev
    have hv : @decide (acceptsOf g p (splice S (xWitness g p S v) (yWitness g p S v))) (inst _) = true := by
      rw [decide_eq_true_eq, witness_accepts_iff g p hp S v v]
    rw [hv, decide_eq_true_eq, witness_accepts_iff g p hp S u v] at hev
    exact hev
  have hsub : Set.range (fun u => rowFn g p S inst (xWitness g p S u)) ⊆ Set.range (rowFn g p S inst) := by
    rintro _ ⟨u, rfl⟩
    exact ⟨xWitness g p S u, rfl⟩
  have hcard1 : 2 ^ (crossSet p S).card =
      (Set.range (fun u => rowFn g p S inst (xWitness g p S u))).ncard := by
    rw [Set.ncard_range_of_injective hinj]
    simp
  have hcard2 : (Set.range (fun u => rowFn g p S inst (xWitness g p S u))).ncard ≤
      (Set.range (rowFn g p S inst)).ncard := Set.ncard_le_ncard hsub
  have hpow : 8 ≤ 2 ^ (crossSet p S).card := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hge3
  linarith

lemma width_le_five_iff {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    (g : V → Bool) (p : Equiv.Perm V) (hp : ∀ i, p (p i) = i ∧ p i ≠ i) (S : Finset V)
    (inst : ∀ P : Prop, Decidable P) :
    (Set.range (rowFn g p S inst)).ncard ≤ 5 ↔ (crossSet p S).card ≤ 2 :=
  ⟨cross_le_of_width_le_five g p hp S inst, width_le_five_of_cross_le g p hp S inst⟩

abbrev Mat (n : ℕ) : Type :=
  {p : Equiv.Perm (Fin (2 * n)) // ∀ i, p (p i) = i ∧ p i ≠ i}

def conjMat {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Mat n) : Mat n :=
  ⟨π⁻¹ * p.1 * π, fun i => by
    have h1 := (p.2 (π i)).1
    have h2 := (p.2 (π i)).2
    constructor
    · simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, h1,
        Equiv.symm_apply_apply]
    · intro heq
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at heq
      have heq' := congrArg π heq
      simp only [Equiv.apply_symm_apply] at heq'
      exact h2 heq'⟩

lemma conjMat_mul {n : ℕ} (σ π : Equiv.Perm (Fin (2 * n))) (p : Mat n) :
    conjMat (σ * π) p = conjMat π (conjMat σ p) := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  simp [conjMat, mul_assoc]

lemma conjMat_one {n : ℕ} (p : Mat n) : conjMat 1 p = p := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  simp [conjMat]

lemma conjMat_inj {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    Function.Injective (conjMat π) := by
  intro p q h
  have h' := congrArg (conjMat π⁻¹) h
  rw [← conjMat_mul, ← conjMat_mul, mul_inv_cancel, conjMat_one, conjMat_one] at h'
  exact h'

lemma crossSet_conj {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Equiv.Perm (Fin (2 * n)))
    (S : Finset (Fin (2 * n))) :
    (crossSet (π⁻¹ * p * π) S).card = (crossSet p (S.image π)).card := by
  refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
  · intro i hi
    rw [crossSet, Finset.mem_filter] at hi
    rw [crossSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.mem_image_of_mem π hi.2.1, ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
    apply hi.2.2
    simp only [Equiv.Perm.mul_apply]
    have hinv : π⁻¹ (p (π i)) = j := by rw [← hjeq]; simp
    rw [hinv]
    exact hj
  · intro a _ b _ hab
    exact π.injective hab
  · intro y hy
    rw [crossSet, Finset.mem_filter] at hy
    rcases Finset.mem_image.mp hy.2.1 with ⟨i, hiS, rfl⟩
    refine ⟨i, ?_, rfl⟩
    rw [crossSet, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hiS, ?_⟩
    simp only [Equiv.Perm.mul_apply]
    intro hmem
    exact hy.2.2 (by simpa using Finset.mem_image_of_mem π hmem)

def relab {V : Type} [DecidableEq V] (π : Equiv.Perm V) (C : Finset (Finset V)) :
    Finset (Finset V) :=
  C.image (Finset.image π)

def isOrderCuts {n : ℕ} (C : Finset (Finset (Fin (2 * n)))) : Prop :=
  ∃ pos : Equiv.Perm (Fin (2 * n)), ∀ S : Finset (Fin (2 * n)), S ∈ C ↔
    ∃ t : Nat, S = Finset.univ.filter (fun v => (pos v).val < t)

def isTree {V : Type} [Fintype V] [DecidableEq V] (C : Finset (Finset V)) : Prop :=
  Finset.univ ∈ C ∧ (∀ S ∈ C, S.Nonempty) ∧
  (∀ S ∈ C, ∀ T ∈ C, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
  ∀ S ∈ C, 1 < S.card → ∃ A ∈ C, ∃ B ∈ C, Disjoint A B ∧ A ∪ B = S

lemma relab_orderCuts {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    {C : Finset (Finset (Fin (2 * n)))} (hC : isOrderCuts C) : isOrderCuts (relab π C) := by
  rcases hC with ⟨pos, hpos⟩
  refine ⟨pos * π⁻¹, fun S' => ?_⟩
  simp only [relab, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rcases (hpos S).mp hS with ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    ext v
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Finset.mem_filter] at hu
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Equiv.Perm.mul_apply] using hu.2
    · rintro ⟨_, hv⟩
      refine ⟨π⁻¹ v, ?_, π.apply_symm_apply v⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hv⟩
  · rintro ⟨t, rfl⟩
    refine ⟨Finset.univ.filter (fun v => (pos v).val < t), (hpos _).mpr ⟨t, rfl⟩, ?_⟩
    ext v
    rw [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Finset.mem_filter] at hu
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Equiv.Perm.mul_apply] using hu.2
    · rintro ⟨_, hv⟩
      refine ⟨π⁻¹ v, ?_, π.apply_symm_apply v⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hv⟩

lemma relab_tree {V : Type} [Fintype V] [DecidableEq V] (π : Equiv.Perm V)
    {C : Finset (Finset V)} (hC : isTree C) : isTree (relab π C) := by
  rcases hC with ⟨hUniv, hNe, hLam, hSplit⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [relab, Finset.mem_image]
    refine ⟨Finset.univ, hUniv, ?_⟩
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨π⁻¹ v, π.apply_symm_apply v⟩
  · intro S' hS'
    simp only [relab, Finset.mem_image] at hS'
    rcases hS' with ⟨S, hS, rfl⟩
    exact (hNe S hS).image π
  · intro S' hS' T' hT'
    simp only [relab, Finset.mem_image] at hS' hT'
    rcases hS' with ⟨S, hS, rfl⟩
    rcases hT' with ⟨T, hT, rfl⟩
    rcases hLam S hS T hT with hD | hST | hTS
    · left
      rw [Finset.disjoint_left] at hD ⊢
      intro x hxS hxT
      rcases Finset.mem_image.mp hxS with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hxT with ⟨b, hb, hba⟩
      exact hD ha (π.injective hba ▸ hb)
    · right; left; exact Finset.image_subset_image hST
    · right; right; exact Finset.image_subset_image hTS
  · intro S' hS' hcard
    simp only [relab, Finset.mem_image] at hS'
    rcases hS' with ⟨S, hS, rfl⟩
    rw [Finset.card_image_of_injective S π.injective] at hcard
    rcases hSplit S hS hcard with ⟨A, hA, B, hB, hAB, hU⟩
    refine ⟨A.image π, Finset.mem_image_of_mem _ hA, B.image π, Finset.mem_image_of_mem _ hB, ?_, ?_⟩
    · rw [Finset.disjoint_left] at hAB ⊢
      intro x hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hxB with ⟨b, hb, hba⟩
      exact hAB ha (π.injective hba ▸ hb)
    · rw [← Finset.image_union, hU]

def stdFun (n : ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if i.val < n then i.val + n else i.val - n, by
    have hi := i.isLt
    split_ifs <;> omega⟩

lemma stdFun_invol (n : ℕ) : Function.Involutive (stdFun n) := by
  intro i
  ext
  simp only [stdFun]
  have hi := i.isLt
  split_ifs <;> omega

def stdMat (n : ℕ) : Mat n :=
  ⟨⟨stdFun n, stdFun n, stdFun_invol n, stdFun_invol n⟩, fun i => by
    constructor
    · exact stdFun_invol n i
    · intro h
      have h' := congrArg Fin.val h
      change (stdFun n i).val = i.val at h'
      simp only [stdFun] at h'
      have hi := i.isLt
      split_ifs at h' <;> omega⟩

lemma conj_to_std (n : ℕ) (p : Mat n) :
    ∃ σ : Equiv.Perm (Fin (2 * n)), conjMat σ p = stdMat n := by
  let H : Finset (Fin (2 * n)) := Finset.univ.filter (fun i => i < p.1 i)
  have hDisj : Disjoint H (H.image p.1) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨y, hy, rfl⟩
    rw [(p.2 y).1] at hx1
    exact lt_asymm hx1 hy
  have hUnion : H ∪ H.image p.1 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, iff_true, H]
    rcases lt_trichotomy x (p.1 x) with h | h | h
    · exact Or.inl h
    · exact False.elim ((p.2 x).2 h.symm)
    · exact Or.inr ⟨p.1 x, by rw [(p.2 x).1]; exact h, (p.2 x).1⟩
  have hCard : H.card = n := by
    have h1 : (H ∪ H.image p.1).card = 2 * n := by
      rw [hUnion, Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hDisj, Finset.card_image_of_injective H p.1.injective] at h1
    omega
  let e : Fin n ≃ H := (Fintype.equivFinOfCardEq (by simp [hCard])).symm
  let σFun : Fin (2 * n) → Fin (2 * n) := fun k =>
    if h : k.val < n then (e ⟨k.val, h⟩).1 else p.1 (e ⟨k.val - n, by omega⟩).1
  have hInj : Function.Injective σFun := by
    intro a b hab
    by_cases ha : a.val < n <;> by_cases hb : b.val < n
    · simp only [σFun, ha, hb, dite_true] at hab
      have he : (⟨a.val, ha⟩ : Fin n) = ⟨b.val, hb⟩ := e.injective (Subtype.ext hab)
      exact Fin.ext (by simpa using congrArg Fin.val he)
    · simp only [σFun, ha, hb, dite_true, dite_false] at hab
      have h1 : (e ⟨a.val, ha⟩).1 ∈ H := (e ⟨a.val, ha⟩).2
      have h2 : p.1 (e ⟨b.val - n, by omega⟩).1 ∈ H.image p.1 :=
        Finset.mem_image_of_mem p.1 (e ⟨b.val - n, by omega⟩).2
      rw [hab] at h1
      exact False.elim ((Finset.disjoint_left.mp hDisj) h1 h2)
    · simp only [σFun, ha, hb, dite_true, dite_false] at hab
      have h1 : p.1 (e ⟨a.val - n, by omega⟩).1 ∈ H.image p.1 :=
        Finset.mem_image_of_mem p.1 (e ⟨a.val - n, by omega⟩).2
      have h2 : (e ⟨b.val, hb⟩).1 ∈ H := (e ⟨b.val, hb⟩).2
      rw [← hab] at h2
      exact False.elim ((Finset.disjoint_left.mp hDisj) h2 h1)
    · simp only [σFun, ha, hb, dite_false] at hab
      have he : (⟨a.val - n, by omega⟩ : Fin n) = ⟨b.val - n, by omega⟩ :=
        e.injective (Subtype.ext (p.1.injective hab))
      have hev := congrArg Fin.val he
      dsimp only at hev
      exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin (2 * n)) :=
    Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hInj, rfl⟩)
  refine ⟨σ, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro k
  change σ⁻¹ (p.1 (σ k)) = stdFun n k
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  change p.1 (σFun k) = σFun (stdFun n k)
  by_cases hk : k.val < n
  · have hstd : (stdFun n k).val = k.val + n := by simp [stdFun, hk]
    have hnot : ¬ (stdFun n k).val < n := by omega
    simp only [σFun, hk, dite_true, hnot, dite_false]
    have hidx : (⟨(stdFun n k).val - n, by omega⟩ : Fin n) = ⟨k.val, hk⟩ := by
      apply Fin.ext; dsimp; rw [hstd]; omega
    rw [hidx]
  · have hstd : (stdFun n k).val = k.val - n := by simp [stdFun, hk]
    have hlt : (stdFun n k).val < n := by omega
    simp only [σFun, hk, dite_false, hlt, dite_true]
    have hidx : (⟨(stdFun n k).val, hlt⟩ : Fin n) = ⟨k.val - n, by omega⟩ := by
      apply Fin.ext; dsimp; rw [hstd]
    rw [hidx, (p.2 _).1]

def covSet {n : ℕ} (C : Finset (Finset (Fin (2 * n)))) : Finset (Mat n) :=
  Finset.univ.filter (fun p => ∀ S ∈ C, (crossSet p.1 S).card ≤ 2)

lemma covSet_relab {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (C : Finset (Finset (Fin (2 * n))))
    (p : Mat n) : p ∈ covSet (relab π C) ↔ conjMat π p ∈ covSet C := by
  simp only [covSet, Finset.mem_filter, Finset.mem_univ, true_and, relab, Finset.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h S hS
    rw [conjMat, crossSet_conj]
    exact h S hS
  · intro h S hS
    have := h S hS
    rwa [conjMat, crossSet_conj] at this

lemma covSet_relab_card {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (C : Finset (Finset (Fin (2 * n)))) :
    (covSet (relab π C)).card = (covSet C).card := by
  refine Finset.card_bij (fun p _ => conjMat π p) ?_ ?_ ?_
  · intro p hp
    exact (covSet_relab π C p).mp hp
  · intro p _ q _ h
    exact conjMat_inj π h
  · intro q hq
    refine ⟨conjMat π⁻¹ q, ?_, ?_⟩
    · rw [covSet_relab, ← conjMat_mul, inv_mul_cancel, conjMat_one]
      exact hq
    · rw [← conjMat_mul, inv_mul_cancel, conjMat_one]

lemma deg_cov_const {n : ℕ} (C : Finset (Finset (Fin (2 * n)))) (p q : Mat n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => p ∈ covSet (relab π C))).card =
    (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => q ∈ covSet (relab π C))).card := by
  obtain ⟨σp, hσp⟩ := conj_to_std n p
  obtain ⟨σq, hσq⟩ := conj_to_std n q
  have htrans : conjMat (σp * σq⁻¹) p = q := by
    rw [conjMat_mul, hσp, ← hσq, ← conjMat_mul, mul_inv_cancel, conjMat_one]
  refine Finset.card_bij (fun π _ => (σq * σp⁻¹) * π) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, covSet_relab] at hπ ⊢
    rw [conjMat_mul, show conjMat (σq * σp⁻¹) q = p from by
      rw [← htrans, ← conjMat_mul, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, conjMat_one]]
    exact hπ
  · intro a _ b _ h
    exact mul_left_cancel h
  · intro π hπ
    refine ⟨(σp * σq⁻¹) * π, ?_, by simp [mul_assoc]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, covSet_relab] at hπ ⊢
    rwa [conjMat_mul, htrans]

lemma deg_cov_eq {n : ℕ} (C : Finset (Finset (Fin (2 * n)))) (p : Mat n) :
    Fintype.card (Mat n) *
      (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => p ∈ covSet (relab π C))).card =
    Fintype.card (Equiv.Perm (Fin (2 * n))) * (covSet C).card := by
  let N := Fintype.card (Equiv.Perm (Fin (2 * n)))
  let M := Fintype.card (Mat n)
  let deg := fun q : Mat n =>
    (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) => q ∈ covSet (relab π C))).card
  have hsum1 : ∑ q : Mat n, deg q = M * deg p := by
    calc ∑ q : Mat n, deg q
        = ∑ _q : Mat n, deg p := Finset.sum_congr rfl (fun q _ => deg_cov_const C q p)
      _ = M * deg p := by simp [M]
  have hsum2 : ∑ q : Mat n, deg q =
      ∑ π : Equiv.Perm (Fin (2 * n)), (covSet (relab π C)).card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun π _ => ?_)
    simp
  have hsum3 : ∑ π : Equiv.Perm (Fin (2 * n)), (covSet (relab π C)).card =
      N * (covSet C).card := by
    calc ∑ π : Equiv.Perm (Fin (2 * n)), (covSet (relab π C)).card
        = ∑ _π : Equiv.Perm (Fin (2 * n)), (covSet C).card :=
          Finset.sum_congr rfl (fun π _ => covSet_relab_card π C)
      _ = N * (covSet C).card := by simp [N]
  linarith

lemma greedy_step {n : ℕ} (C : Finset (Finset (Fin (2 * n)))) (R : Finset (Mat n)) :
    ∃ π : Equiv.Perm (Fin (2 * n)),
      Fintype.card (Mat n) * (R \ covSet (relab π C)).card ≤
        (Fintype.card (Mat n) - (covSet C).card) * R.card := by
  let M := Fintype.card (Mat n)
  let K := (covSet C).card
  let N := Fintype.card (Equiv.Perm (Fin (2 * n)))
  have hKM : K ≤ M := Finset.card_le_univ _
  have hsum : M * ∑ π : Equiv.Perm (Fin (2 * n)), (R ∩ covSet (relab π C)).card =
      N * (R.card * K) := by
    have hs1 : ∑ π : Equiv.Perm (Fin (2 * n)), (R ∩ covSet (relab π C)).card =
        ∑ p ∈ R, (Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * n)) =>
          p ∈ covSet (relab π C))).card := by
      have h1 : ∀ π : Equiv.Perm (Fin (2 * n)), (R ∩ covSet (relab π C)).card =
          ∑ x ∈ R, if x ∈ covSet (relab π C) then 1 else 0 := by
        intro π
        rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
      have h2 : ∑ π : Equiv.Perm (Fin (2 * n)), (R ∩ covSet (relab π C)).card =
          ∑ π : Equiv.Perm (Fin (2 * n)), ∑ x ∈ R, if x ∈ covSet (relab π C) then 1 else 0 :=
        Finset.sum_congr rfl (fun π _ => h1 π)
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.card_filter]
    rw [hs1, Finset.mul_sum]
    calc ∑ p ∈ R, M * (Finset.univ.filter (fun π => p ∈ covSet (relab π C))).card
        = ∑ _p ∈ R, N * K := Finset.sum_congr rfl (fun p _ => deg_cov_eq C p)
      _ = R.card * (N * K) := by rw [Finset.sum_const, smul_eq_mul]
      _ = N * (R.card * K) := by ring
  have hex : ∃ π : Equiv.Perm (Fin (2 * n)),
      R.card * K ≤ M * (R ∩ covSet (relab π C)).card := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ π : Equiv.Perm (Fin (2 * n)), M * (R ∩ covSet (relab π C)).card <
        ∑ _π : Equiv.Perm (Fin (2 * n)), R.card * K :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun π _ => hnone π)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    change N * (R.card * K) > M * ∑ π, (R ∩ covSet (relab π C)).card at hlt
    linarith
  rcases hex with ⟨π, hπ⟩
  refine ⟨π, ?_⟩
  have hdiff : (R \ covSet (relab π C)).card + (R ∩ covSet (relab π C)).card = R.card :=
    Finset.card_sdiff_add_card_inter R (covSet (relab π C))
  have hle : (R ∩ covSet (relab π C)).card ≤ R.card := by omega
  change M * (R \ covSet (relab π C)).card ≤ (M - K) * R.card
  zify [hKM, hle, hdiff] at hπ ⊢
  nlinarith

lemma greedy_iter {n : ℕ} (P : Finset (Finset (Fin (2 * n))) → Prop)
    (hP : ∀ π C, P C → P (relab π C))
    (C0 : Finset (Finset (Fin (2 * n)))) (hC0 : P C0) (t : ℕ) :
    ∃ layouts : Fin t → Finset (Finset (Fin (2 * n))),
      (∀ j, P (layouts j)) ∧
      ((Finset.univ.filter (fun p : Mat n => ∀ j, p ∉ covSet (layouts j))).card : ℝ) ≤
        (Fintype.card (Mat n) : ℝ) *
          (1 - ((covSet C0).card : ℝ) / (Fintype.card (Mat n) : ℝ)) ^ t := by
  let M := Fintype.card (Mat n)
  let K := (covSet C0).card
  have hKM : K ≤ M := Finset.card_le_univ _
  induction t with
  | zero =>
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
    simp
  | succ t ih =>
    rcases ih with ⟨layouts, hlay, hcard⟩
    let R := Finset.univ.filter (fun p : Mat n => ∀ j : Fin t, p ∉ covSet (layouts j))
    obtain ⟨π, hπ⟩ := greedy_step C0 R
    let layouts' : Fin (t + 1) → Finset (Finset (Fin (2 * n))) :=
      Fin.snoc layouts (relab π C0)
    refine ⟨layouts', ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [layouts'] using hP π C0 hC0
      · intro i
        simpa [layouts'] using hlay i
    · have hR' : Finset.univ.filter (fun p : Mat n => ∀ j : Fin (t + 1), p ∉ covSet (layouts' j)) =
          R \ covSet (relab π C0) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, R]
        rw [Fin.forall_fin_succ']
        simp only [layouts', Fin.snoc_castSucc, Fin.snoc_last]
      rw [hR']
      by_cases hM0 : M = 0
      · have hR0 : (R \ covSet (relab π C0)).card = 0 := by
          have : (R \ covSet (relab π C0)).card ≤ M := Finset.card_le_univ _
          omega
        simp only [hR0, Nat.cast_zero]
        change (0 : ℝ) ≤ (M : ℝ) * (1 - (K : ℝ) / (M : ℝ)) ^ (t + 1)
        rw [hM0]
        simp
      · have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
        have hπR : (M : ℝ) * ((R \ covSet (relab π C0)).card : ℝ) ≤
            ((M : ℝ) - (K : ℝ)) * (R.card : ℝ) := by
          have h1 : ((M * (R \ covSet (relab π C0)).card : ℕ) : ℝ) ≤
              (((M - K) * R.card : ℕ) : ℝ) := by exact_mod_cast hπ
          push_cast [hKM] at h1
          exact h1
        have hstep : ((R \ covSet (relab π C0)).card : ℝ) ≤
            (1 - (K : ℝ) / (M : ℝ)) * (R.card : ℝ) := by
          have h2 : ((R \ covSet (relab π C0)).card : ℝ) ≤
              ((M : ℝ) - (K : ℝ)) * (R.card : ℝ) / (M : ℝ) :=
            (le_div_iff₀ hMpos).mpr (by linarith)
          calc ((R \ covSet (relab π C0)).card : ℝ)
              ≤ ((M : ℝ) - (K : ℝ)) * (R.card : ℝ) / (M : ℝ) := h2
            _ = (1 - (K : ℝ) / (M : ℝ)) * (R.card : ℝ) := by field_simp
        have h1K : 0 ≤ 1 - (K : ℝ) / (M : ℝ) := by
          rw [sub_nonneg, div_le_one hMpos]
          exact_mod_cast hKM
        calc ((R \ covSet (relab π C0)).card : ℝ)
            ≤ (1 - (K : ℝ) / (M : ℝ)) * (R.card : ℝ) := hstep
          _ ≤ (1 - (K : ℝ) / (M : ℝ)) *
              ((M : ℝ) * (1 - (K : ℝ) / (M : ℝ)) ^ t) := by
                gcongr
          _ = (M : ℝ) * (1 - (K : ℝ) / (M : ℝ)) ^ (t + 1) := by ring

lemma greedy_cover {n : ℕ} (P : Finset (Finset (Fin (2 * n))) → Prop)
    (hP : ∀ π C, P C → P (relab π C))
    (C0 : Finset (Finset (Fin (2 * n)))) (hC0 : P C0) (hK : 1 ≤ (covSet C0).card) :
    ∃ k : ℕ,
      (k : ℝ) ≤ (Fintype.card (Mat n) : ℝ) / ((covSet C0).card : ℝ) *
        (Real.log (Fintype.card (Mat n) : ℝ) + 1) + 1 ∧
      ∃ layouts : Fin k → Finset (Finset (Fin (2 * n))),
        (∀ j, P (layouts j)) ∧ ∀ p : Mat n, ∃ j, p ∈ covSet (layouts j) := by
  let M := Fintype.card (Mat n)
  let K := (covSet C0).card
  have hKM : K ≤ M := Finset.card_le_univ _
  have hMpos : (0 : ℝ) < M := by
    have : 1 ≤ M := le_trans hK hKM
    exact_mod_cast this
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  let t : ℕ := Nat.ceil ((M : ℝ) / (K : ℝ) * (Real.log (M : ℝ) + 1))
  obtain ⟨layouts, hlay, hcard⟩ := greedy_iter P hP C0 hC0 t
  refine ⟨t, ?_, layouts, hlay, ?_⟩
  · have hnonneg : 0 ≤ (M : ℝ) / (K : ℝ) * (Real.log (M : ℝ) + 1) := by
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans hK hKM)
      have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
      positivity
    exact (Nat.ceil_lt_add_one hnonneg).le
  · intro p
    by_contra hp
    push Not at hp
    have hmem : p ∈ Finset.univ.filter (fun q : Mat n => ∀ j, q ∉ covSet (layouts j)) := by
      simp [hp]
    have hpos : 1 ≤ (Finset.univ.filter (fun q : Mat n => ∀ j, q ∉ covSet (layouts j))).card :=
      Finset.card_pos.mpr ⟨p, hmem⟩
    have h1 : (1 : ℝ) ≤ (M : ℝ) * (1 - (K : ℝ) / (M : ℝ)) ^ t := by
      have : (1 : ℝ) ≤ (Finset.univ.filter (fun q : Mat n => ∀ j, q ∉ covSet (layouts j))).card := by
        exact_mod_cast hpos
      exact this.trans hcard
    have h1K : 0 ≤ 1 - (K : ℝ) / (M : ℝ) := by
      rw [sub_nonneg, div_le_one hMpos]
      exact_mod_cast hKM
    have hexp : 1 - (K : ℝ) / (M : ℝ) ≤ Real.exp (-((K : ℝ) / (M : ℝ))) := by
      have hadd := Real.add_one_le_exp (-((K : ℝ) / (M : ℝ)))
      linarith
    have hpow : (1 - (K : ℝ) / (M : ℝ)) ^ t ≤ (Real.exp (-((K : ℝ) / (M : ℝ)))) ^ t :=
      pow_le_pow_left₀ h1K hexp t
    have ht : (M : ℝ) / (K : ℝ) * (Real.log (M : ℝ) + 1) ≤ t := Nat.le_ceil _
    have harg : -((K : ℝ) / (M : ℝ)) * (t : ℝ) ≤ -(Real.log (M : ℝ) + 1) := by
      have hkm : (K : ℝ) / (M : ℝ) * ((M : ℝ) / (K : ℝ) * (Real.log (M : ℝ) + 1)) =
          Real.log (M : ℝ) + 1 := by field_simp
      have hmul := mul_le_mul_of_nonneg_left ht (div_nonneg hKpos.le hMpos.le)
      rw [hkm] at hmul
      linarith
    have hexp2 : (Real.exp (-((K : ℝ) / (M : ℝ)))) ^ t ≤ Real.exp (-(Real.log (M : ℝ) + 1)) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      linarith
    have hexp3 : (M : ℝ) * Real.exp (-(Real.log (M : ℝ) + 1)) = Real.exp (-1) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hMpos]
      field_simp
    have hlt1 : Real.exp (-1 : ℝ) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    have hcontra : (1 : ℝ) ≤ Real.exp (-1 : ℝ) := by
      calc (1 : ℝ) ≤ (M : ℝ) * (1 - (K : ℝ) / (M : ℝ)) ^ t := h1
        _ ≤ (M : ℝ) * (Real.exp (-((K : ℝ) / (M : ℝ)))) ^ t := by gcongr
        _ ≤ (M : ℝ) * Real.exp (-(Real.log (M : ℝ) + 1)) := by gcongr
        _ = Real.exp (-1) := hexp3
    linarith

lemma card_mat_le_pow {n : ℕ} :
    Fintype.card (Mat n) ≤ (2 * n) ^ (2 * n) := by
  have h1 : Fintype.card (Mat n) ≤ Fintype.card (Equiv.Perm (Fin (2 * n))) :=
    Fintype.card_le_of_injective (fun p => p.1) Subtype.val_injective
  have h2 : Fintype.card (Equiv.Perm (Fin (2 * n))) = (2 * n).factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have h3 : (2 * n).factorial ≤ (2 * n) ^ (2 * n) := by
    have : ∀ m : ℕ, m.factorial ≤ m ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, pow_succ']
        have hpow : m ^ m ≤ (m + 1) ^ m := Nat.pow_le_pow_left (by omega) m
        exact Nat.mul_le_mul_left (m + 1) (ih.trans hpow)
    exact this (2 * n)
  omega

lemma log_card_mat_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Fintype.card (Mat n) : ℝ) + 1 ≤ 5 * (n : ℝ) ^ 2 := by
  have hMpos : (0 : ℝ) < Fintype.card (Mat n) := by
    have hmem : (0 : ℕ) < Fintype.card (Mat n) := Fintype.card_pos_iff.mpr ⟨stdMat n⟩
    exact_mod_cast hmem
  have hle : (Fintype.card (Mat n) : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (2 * n) := by
    exact_mod_cast card_mat_le_pow
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog1 : Real.log (Fintype.card (Mat n) : ℝ) ≤ Real.log (((2 * n : ℕ) : ℝ) ^ (2 * n)) :=
    Real.log_le_log hMpos hle
  have hlog2 : Real.log (((2 * n : ℕ) : ℝ) ^ (2 * n)) = (2 * (n : ℝ)) * Real.log (2 * (n : ℝ)) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hlog3 : Real.log (2 * (n : ℝ)) ≤ 2 * (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma dite_pos' {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} (hc : c) :
    dite c t e = t hc := by
  split_ifs
  rfl

lemma dite_neg' {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α} (hc : ¬c) :
    dite c t e = e hc := by
  split_ifs
  rfl

def Prefix (m t : ℕ) : Finset (Fin (2 * m)) :=
  Finset.univ.filter (fun v => v.val < t)

lemma Prefix_min (m t : ℕ) : Prefix m t = Prefix m (min t (2 * m)) := by
  ext v
  have hv := v.isLt
  simp only [Prefix, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

lemma Prefix_univ_of_ge (m t : ℕ) (ht : 2 * m ≤ t) : Prefix m t = Finset.univ := by
  ext v
  have hv := v.isLt
  simp only [Prefix, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  omega

def IsPartialInv {V : Type} (X : Finset V) (q : Equiv.Perm V) : Prop :=
  (∀ i, q (q i) = i) ∧ (∀ i ∈ X, q i = i) ∧ (∀ i, i ∉ X → q i ≠ i)

lemma IsPartialInv_mem_compl {V : Type} {X : Finset V} {q : Equiv.Perm V}
    (hq : IsPartialInv X q) {i : V} (hi : i ∉ X) : q i ∉ X := by
  intro hmem
  have h1 := hq.2.1 (q i) hmem
  rw [hq.1 i] at h1
  exact hq.2.2 i hi h1.symm

def crossOf {V : Type} [DecidableEq V] (X : Finset V) (q : Equiv.Perm V) (S : Finset V) :
    Finset V :=
  S.filter (fun i => i ∈ X ∨ q i ∉ S)

lemma crossOf_empty {V : Type} [Fintype V] [DecidableEq V] (q : Equiv.Perm V) (S : Finset V) :
    crossOf ∅ q S = crossSet q S := by
  ext i
  simp [crossOf, crossSet]

lemma crossOf_univ {V : Type} [Fintype V] [DecidableEq V] (X : Finset V) (q : Equiv.Perm V) :
    crossOf X q Finset.univ = X := by
  ext i
  simp [crossOf]

lemma perm_mul_swap_invol {V : Type} [DecidableEq V] {q : Equiv.Perm V}
    (hq : ∀ i, q (q i) = i) {a b : V} (ha : q a = a) (hb : q b = b) :
    ∀ i, (q * Equiv.swap a b) ((q * Equiv.swap a b) i) = i := by
  intro i
  simp only [Equiv.Perm.mul_apply]
  by_cases hia : i = a
  · subst hia
    simp only [Equiv.swap_apply_left, hb, Equiv.swap_apply_right, ha]
  · by_cases hib : i = b
    · subst hib
      simp only [Equiv.swap_apply_right, ha, Equiv.swap_apply_left, hb]
    · rw [Equiv.swap_apply_of_ne_of_ne hia hib]
      have hqa : q i ≠ a := by intro h; exact hia (by rw [← hq i, h, ha])
      have hqb : q i ≠ b := by intro h; exact hib (by rw [← hq i, h, hb])
      rw [Equiv.swap_apply_of_ne_of_ne hqa hqb, hq i]

lemma perm_mul_swap_apply_left {V : Type} [DecidableEq V] {q : Equiv.Perm V}
    {a b : V} (hb : q b = b) : (q * Equiv.swap a b) a = b := by
  simp [Equiv.Perm.mul_apply, hb]

lemma perm_mul_swap_apply_right {V : Type} [DecidableEq V] {q : Equiv.Perm V}
    {a b : V} (ha : q a = a) : (q * Equiv.swap a b) b = a := by
  simp [Equiv.Perm.mul_apply, ha]

lemma perm_mul_swap_apply_of_ne {V : Type} [DecidableEq V] {q : Equiv.Perm V}
    {a b i : V} (hia : i ≠ a) (hib : i ≠ b) : (q * Equiv.swap a b) i = q i := by
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hib]

def twoMin {V : Type} [LinearOrder V] (S : Finset V) (hS : S.card = 2) : V :=
  S.min' (Finset.card_pos.mp (by omega))

def twoMax {V : Type} [LinearOrder V] (S : Finset V) (hS : S.card = 2) : V :=
  S.max' (Finset.card_pos.mp (by omega))

lemma twoMin_mem {V : Type} [LinearOrder V] (S : Finset V) (hS : S.card = 2) :
    twoMin S hS ∈ S := Finset.min'_mem S _

lemma twoMax_mem {V : Type} [LinearOrder V] (S : Finset V) (hS : S.card = 2) :
    twoMax S hS ∈ S := Finset.max'_mem S _

lemma twoMin_lt_twoMax {V : Type} [LinearOrder V] (S : Finset V) (hS : S.card = 2) :
    twoMin S hS < twoMax S hS := by
  have hle : twoMin S hS ≤ twoMax S hS := Finset.min'_le S _ (twoMax_mem S hS)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hsub : S ⊆ {twoMin S hS} := by
    intro x hx
    rw [Finset.mem_singleton]
    have h1 : twoMin S hS ≤ x := Finset.min'_le S x hx
    have h2 : x ≤ twoMax S hS := Finset.le_max' S x hx
    rw [← heq] at h2
    exact le_antisymm h2 h1
  have hcard : S.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

lemma twoMin_congr {V : Type} [LinearOrder V] {S T : Finset V} (h : S = T)
    (hS : S.card = 2) (hT : T.card = 2) : twoMin S hS = twoMin T hT := by
  subst h; rfl

lemma eq_twoMin_or_twoMax {V : Type} [LinearOrder V] (S : Finset V) (hS : S.card = 2)
    {x : V} (hx : x ∈ S) : x = twoMin S hS ∨ x = twoMax S hS := by
  by_contra hnone
  push Not at hnone
  have hlt : twoMin S hS < twoMax S hS := twoMin_lt_twoMax S hS
  have hsub : insert x (insert (twoMin S hS) ({twoMax S hS} : Finset V)) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hx
    · exact twoMin_mem S hS
    · exact twoMax_mem S hS
  have hcard : (insert x (insert (twoMin S hS) ({twoMax S hS} : Finset V))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hlt.ne]
    · simp [hnone.1, hnone.2]
  have hle := Finset.card_le_card hsub
  omega

def emb {m : ℕ} (i : Fin (2 * m)) : Fin (2 * (m + 1)) := ⟨i.val, by omega⟩

lemma emb_inj {m : ℕ} : Function.Injective (@emb m) := by
  intro a b h
  exact Fin.ext (by simpa [emb] using congrArg Fin.val h)

def u0 (m : ℕ) : Fin (2 * (m + 1)) := ⟨2 * m, by omega⟩
def u1 (m : ℕ) : Fin (2 * (m + 1)) := ⟨2 * m + 1, by omega⟩

lemma emb_ne_u0 {m : ℕ} (i : Fin (2 * m)) : emb i ≠ u0 m := by
  intro h
  have hv := congrArg Fin.val h
  simp only [emb, u0] at hv
  omega

lemma emb_ne_u1 {m : ℕ} (i : Fin (2 * m)) : emb i ≠ u1 m := by
  intro h
  have hv := congrArg Fin.val h
  simp only [emb, u1] at hv
  omega

lemma u0_ne_u1 (m : ℕ) : u0 m ≠ u1 m := by
  intro h
  have hv := congrArg Fin.val h
  simp only [u0, u1] at hv
  omega

lemma emb_lt_u1 {m : ℕ} (i : Fin (2 * m)) : emb i < u1 m := by
  change (emb i).val < (u1 m).val
  have := i.isLt
  simp [emb, u1]

def liftFun {m : ℕ} (q : Equiv.Perm (Fin (2 * m))) (j : Fin (2 * (m + 1))) :
    Fin (2 * (m + 1)) :=
  if h : j.val < 2 * m then emb (q ⟨j.val, h⟩) else j

lemma liftFun_left_inv {m : ℕ} (q : Equiv.Perm (Fin (2 * m))) :
    Function.LeftInverse (liftFun q⁻¹) (liftFun q) := by
  intro j
  by_cases hj : j.val < 2 * m
  · have hlt : (emb (q ⟨j.val, hj⟩)).val < 2 * m := (q ⟨j.val, hj⟩).isLt
    simp only [liftFun, hj, dite_true, hlt]
    apply Fin.ext
    dsimp [emb]
    have hidx : (⟨(q ⟨j.val, hj⟩).val, hlt⟩ : Fin (2 * m)) = q ⟨j.val, hj⟩ := by ext; rfl
    rw [hidx]
    simp
  · simp only [liftFun, hj, dite_false]

def liftPerm {m : ℕ} (q : Equiv.Perm (Fin (2 * m))) : Equiv.Perm (Fin (2 * (m + 1))) :=
  ⟨liftFun q, liftFun q⁻¹, liftFun_left_inv q, liftFun_left_inv q⁻¹⟩

lemma liftPerm_emb {m : ℕ} (q : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * m)) :
    liftPerm q (emb i) = emb (q i) := by
  have hi : (emb i).val < 2 * m := i.isLt
  simp only [liftPerm, Equiv.coe_fn_mk, liftFun, hi, dite_true]
  rfl

lemma liftPerm_u0 {m : ℕ} (q : Equiv.Perm (Fin (2 * m))) : liftPerm q (u0 m) = u0 m := by
  have hnot : ¬ (u0 m).val < 2 * m := by simp [u0]
  simp [liftPerm, liftFun, hnot]

lemma liftPerm_u1 {m : ℕ} (q : Equiv.Perm (Fin (2 * m))) : liftPerm q (u1 m) = u1 m := by
  have hnot : ¬ (u1 m).val < 2 * m := by simp [u1]
  simp [liftPerm, liftFun, hnot]

lemma liftPerm_invol {m : ℕ} {q : Equiv.Perm (Fin (2 * m))} (hq : ∀ i, q (q i) = i) :
    ∀ j, liftPerm q (liftPerm q j) = j := by
  intro j
  by_cases hj : j.val < 2 * m
  · have heq : j = emb ⟨j.val, hj⟩ := by ext; rfl
    rw [heq, liftPerm_emb, liftPerm_emb, hq]
  · simp [liftPerm, liftFun, hj]

def restFun {m : ℕ} (q' : Equiv.Perm (Fin (2 * (m + 1))))
    (hfix : ∀ j : Fin (2 * (m + 1)), 2 * m ≤ j.val → q' j = j) (i : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(q' (emb i)).val, by
    by_contra hge
    have hle : 2 * m ≤ (q' (emb i)).val := Nat.le_of_not_lt hge
    have hf := hfix (q' (emb i)) hle
    have heq : q' (emb i) = emb i := by
      calc q' (emb i) = q'⁻¹ (q' (q' (emb i))) := by simp
        _ = q'⁻¹ (q' (emb i)) := by rw [hf]
        _ = emb i := by simp
    have hlt := i.isLt
    have hval : (q' (emb i)).val = i.val := congrArg Fin.val heq
    omega⟩

lemma restFun_left_inv {m : ℕ} (q' : Equiv.Perm (Fin (2 * (m + 1))))
    (hfix : ∀ j : Fin (2 * (m + 1)), 2 * m ≤ j.val → q' j = j)
    (hfix_inv : ∀ j : Fin (2 * (m + 1)), 2 * m ≤ j.val → q'⁻¹ j = j) :
    Function.LeftInverse (restFun q'⁻¹ hfix_inv) (restFun q' hfix) := by
  intro i
  apply Fin.ext
  dsimp [restFun]
  have heq : emb ⟨(q' (emb i)).val, (restFun q' hfix i).isLt⟩ = q' (emb i) := by
    ext; rfl
  rw [heq]
  simp [emb]

def restPerm {m : ℕ} (q' : Equiv.Perm (Fin (2 * (m + 1))))
    (hfix : ∀ j : Fin (2 * (m + 1)), 2 * m ≤ j.val → q' j = j) : Equiv.Perm (Fin (2 * m)) :=
  have hfix_inv : ∀ j : Fin (2 * (m + 1)), 2 * m ≤ j.val → q'⁻¹ j = j := by
    intro j hj
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    exact (hfix j hj).symm
  ⟨restFun q' hfix, restFun q'⁻¹ hfix_inv,
    restFun_left_inv q' hfix hfix_inv, restFun_left_inv q'⁻¹ hfix_inv hfix⟩

lemma emb_restPerm {m : ℕ} (q' : Equiv.Perm (Fin (2 * (m + 1))))
    (hfix : ∀ j : Fin (2 * (m + 1)), 2 * m ≤ j.val → q' j = j) (i : Fin (2 * m)) :
    emb (restPerm q' hfix i) = q' (emb i) := by
  ext; rfl

lemma crossOf_lift_le {m : ℕ} (X : Finset (Fin (2 * m))) (q : Equiv.Perm (Fin (2 * m)))
    (X' : Finset (Fin (2 * (m + 1)))) (q' : Equiv.Perm (Fin (2 * (m + 1))))
    (h1 : ∀ i : Fin (2 * m), emb i ∈ X' ∨ 2 * m ≤ (q' (emb i)).val → i ∈ X)
    (h2 : ∀ i : Fin (2 * m), i ∈ X → emb i ∈ X' ∨ 2 * m ≤ (q' (emb i)).val)
    (h3 : ∀ i : Fin (2 * m), i ∉ X → q' (emb i) = emb (q i))
    {t : ℕ} (ht : t ≤ 2 * m) :
    (crossOf X' q' (Prefix (m + 1) t)).card = (crossOf X q (Prefix m t)).card := by
  have himg : crossOf X' q' (Prefix (m + 1) t) = (crossOf X q (Prefix m t)).image emb := by
    ext j
    simp only [crossOf, Prefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      not_lt]
    constructor
    · rintro ⟨hjt, hcond⟩
      have hj2 : j.val < 2 * m := lt_of_lt_of_le hjt ht
      let i : Fin (2 * m) := ⟨j.val, hj2⟩
      refine ⟨i, ⟨hjt, ?_⟩, by ext; rfl⟩
      by_cases hiX : i ∈ X
      · exact Or.inl hiX
      · right
        rcases hcond with hX' | hqt
        · exact False.elim (hiX (h1 i (Or.inl hX')))
        · have hqeq : q' (emb i) = emb (q i) := h3 i hiX
          have he : emb i = j := by ext; rfl
          rw [← he, hqeq] at hqt
          exact hqt
    · rintro ⟨i, ⟨hit, hcond⟩, rfl⟩
      refine ⟨hit, ?_⟩
      rcases hcond with hiX | hqt
      · rcases h2 i hiX with hX' | hge
        · exact Or.inl hX'
        · exact Or.inr (le_trans ht hge)
      · by_cases hiX : i ∈ X
        · rcases h2 i hiX with hX' | hge
          · exact Or.inl hX'
          · exact Or.inr (le_trans ht hge)
        · right
          rw [h3 i hiX]
          exact hqt
  rw [himg, Finset.card_image_of_injective _ emb_inj]

def IsValidLin (m : ℕ) (X : Finset (Fin (2 * m))) (q : Equiv.Perm (Fin (2 * m))) : Prop :=
  IsPartialInv X q ∧ ∀ t : ℕ, (crossOf X q (Prefix m t)).card ≤ 2

def Lin0 (m : ℕ) : Finset (Equiv.Perm (Fin (2 * m))) :=
  Finset.univ.filter (fun q => IsValidLin m ∅ q)

def Lin2 (m : ℕ) : Finset (Finset (Fin (2 * m)) × Equiv.Perm (Fin (2 * m))) :=
  Finset.univ.filter (fun p => p.1.card = 2 ∧ IsValidLin m p.1 p.2)

lemma isValidLin_of_bounded {m : ℕ} {X : Finset (Fin (2 * (m + 1)))}
    {q : Equiv.Perm (Fin (2 * (m + 1)))}
    (hq : IsPartialInv X q) (hX : X.card ≤ 2)
    (hcuts : ∀ t : ℕ, t ≤ 2 * m + 1 → (crossOf X q (Prefix (m + 1) t)).card ≤ 2) :
    IsValidLin (m + 1) X q := by
  refine ⟨hq, fun t => ?_⟩
  by_cases ht : t ≤ 2 * m + 1
  · exact hcuts t ht
  · have hge : 2 * (m + 1) ≤ t := by omega
    rw [Prefix_univ_of_ge (m + 1) t hge, crossOf_univ]
    exact hX

lemma crossOf_odd_empty_le {m : ℕ} {q' : Equiv.Perm (Fin (2 * (m + 1)))}
    (hq' : ∀ j, q' (q' j) = j) :
    (crossOf ∅ q' (Prefix (m + 1) (2 * m + 1))).card ≤ 2 := by
  have hsub : crossOf ∅ q' (Prefix (m + 1) (2 * m + 1)) ⊆ {q' (u1 m)} := by
    intro j hj
    simp only [crossOf, Prefix, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, false_or, not_lt, Finset.mem_singleton] at hj ⊢
    have hjlt := j.isLt
    have hq_val : (q' j).val = 2 * m + 1 := by omega
    have hq_eq : q' j = u1 m := Fin.ext hq_val
    rw [← hq_eq, hq' j]
  exact (Finset.card_le_card hsub).trans (by simp)

lemma crossOf_odd_u1_le {m : ℕ} {X' : Finset (Fin (2 * (m + 1)))}
    {q' : Equiv.Perm (Fin (2 * (m + 1)))} (hq' : ∀ j, q' (q' j) = j)
    (hu1 : u1 m ∈ X') (hqu1 : q' (u1 m) = u1 m) (hcard : X'.card = 2) :
    (crossOf X' q' (Prefix (m + 1) (2 * m + 1))).card ≤ 2 := by
  have hsub : crossOf X' q' (Prefix (m + 1) (2 * m + 1)) ⊆ X' \ {u1 m} := by
    intro j hj
    simp only [crossOf, Prefix, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      Finset.mem_sdiff, Finset.mem_singleton] at hj ⊢
    have hjne : j ≠ u1 m := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [u1] at hv
      omega
    rcases hj with ⟨hjlt, hjX | hjq⟩
    · exact ⟨hjX, hjne⟩
    · have hjlt2 := (q' j).isLt
      have hq_eq : q' j = u1 m := Fin.ext (by simp [u1]; omega)
      have hj1 : j = u1 m := by rw [← hq' j, hq_eq, hqu1]
      exact False.elim (hjne hj1)
  have hc : (X' \ {u1 m}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu1), Finset.card_singleton, hcard]
  exact (Finset.card_le_card hsub).trans (by omega)

def lin0Fwd {m : ℕ}
    (s : {q // q ∈ Lin0 m} ⊕ {p // p ∈ Lin2 m} ⊕ {p // p ∈ Lin2 m}) :
    {q' // q' ∈ Lin0 (m + 1)} :=
  match s with
  | Sum.inl ⟨q, hq⟩ =>
    let q' := liftPerm q * Equiv.swap (u0 m) (u1 m)
    ⟨q', by
      have hqv := (Finset.mem_filter.mp hq).2
      have hpi : IsPartialInv ∅ q' := by
        refine ⟨perm_mul_swap_invol (liftPerm_invol hqv.1.1) (liftPerm_u0 q) (liftPerm_u1 q),
          fun _ h => False.elim (Finset.notMem_empty _ h), fun j _ => ?_⟩
        by_cases hj0 : j = u0 m
        · subst hj0; rw [perm_mul_swap_apply_left (liftPerm_u1 q)]; exact (u0_ne_u1 m).symm
        · by_cases hj1 : j = u1 m
          · subst hj1; rw [perm_mul_swap_apply_right (liftPerm_u0 q)]; exact u0_ne_u1 m
          · rw [perm_mul_swap_apply_of_ne hj0 hj1]
            have hjlt : j.val < 2 * m := by
              have := j.isLt
              have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
              have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
              omega
            have heq : j = emb ⟨j.val, hjlt⟩ := by ext; rfl
            rw [heq, liftPerm_emb]
            intro hemb
            exact hqv.1.2.2 ⟨j.val, hjlt⟩ (Finset.notMem_empty _) (emb_inj hemb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidLin_of_bounded hpi (by simp) (fun t ht => ?_)⟩
      by_cases ht2 : t ≤ 2 * m
      · rw [crossOf_lift_le ∅ q ∅ q' (fun i hi => by
          rcases hi with hmem | hge
          · exact False.elim (Finset.notMem_empty _ hmem)
          · have hqemb : q' (emb i) = emb (q i) := by
              rw [perm_mul_swap_apply_of_ne (emb_ne_u0 i) (emb_ne_u1 i), liftPerm_emb]
            rw [hqemb] at hge
            have hlt := (q i).isLt
            simp only [emb] at hge
            omega) (fun _ hi => False.elim (Finset.notMem_empty _ hi)) (fun i _ => by
              rw [perm_mul_swap_apply_of_ne (emb_ne_u0 i) (emb_ne_u1 i), liftPerm_emb]) ht2]
        exact hqv.2 t
      · have hteq : t = 2 * m + 1 := by omega
        rw [hteq]
        exact crossOf_odd_empty_le hpi.1⟩
  | Sum.inr (Sum.inl ⟨⟨X, q⟩, hp⟩) =>
    have hp' := (Finset.mem_filter.mp hp).2
    have hXc := hp'.1
    have hqv := hp'.2
    let x1 := twoMin X hXc
    let x2 := twoMax X hXc
    have hx1 : x1 ∈ X := twoMin_mem X hXc
    have hx2 : x2 ∈ X := twoMax_mem X hXc
    have hx12 : x1 ≠ x2 := (twoMin_lt_twoMax X hXc).ne
    let q1 := liftPerm q * Equiv.swap (emb x1) (u0 m)
    have hq1_invol : ∀ j, q1 (q1 j) = j :=
      perm_mul_swap_invol (liftPerm_invol hqv.1.1)
        (by rw [liftPerm_emb, hqv.1.2.1 x1 hx1]) (liftPerm_u0 q)
    have hq1_x2 : q1 (emb x2) = emb x2 := by
      rw [perm_mul_swap_apply_of_ne (fun h => hx12 (emb_inj h).symm) (emb_ne_u0 x2),
        liftPerm_emb, hqv.1.2.1 x2 hx2]
    have hq1_u1 : q1 (u1 m) = u1 m := by
      rw [perm_mul_swap_apply_of_ne (emb_ne_u1 x1).symm (u0_ne_u1 m).symm, liftPerm_u1]
    let q' := q1 * Equiv.swap (emb x2) (u1 m)
    ⟨q', by
      have hq'_invol : ∀ j, q' (q' j) = j :=
        perm_mul_swap_invol hq1_invol hq1_x2 hq1_u1
      have hq'x1 : q' (emb x1) = u0 m := by
        rw [perm_mul_swap_apply_of_ne (fun h => hx12 (emb_inj h)) (emb_ne_u1 x1),
          perm_mul_swap_apply_left (liftPerm_u0 q)]
      have hq'u0 : q' (u0 m) = emb x1 := by
        rw [perm_mul_swap_apply_of_ne (emb_ne_u0 x2).symm (u0_ne_u1 m),
          perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv.1.2.1 x1 hx1])]
      have hq'x2 : q' (emb x2) = u1 m := perm_mul_swap_apply_left hq1_u1
      have hq'u1 : q' (u1 m) = emb x2 := perm_mul_swap_apply_right hq1_x2
      have hq'other : ∀ i : Fin (2 * m), i ∉ X → q' (emb i) = emb (q i) := by
        intro i hiX
        have hix1 : i ≠ x1 := fun h => hiX (h ▸ hx1)
        have hix2 : i ≠ x2 := fun h => hiX (h ▸ hx2)
        rw [perm_mul_swap_apply_of_ne (fun h => hix2 (emb_inj h)) (emb_ne_u1 i),
          perm_mul_swap_apply_of_ne (fun h => hix1 (emb_inj h)) (emb_ne_u0 i),
          liftPerm_emb]
      have hpi : IsPartialInv ∅ q' := by
        refine ⟨hq'_invol, fun _ h => False.elim (Finset.notMem_empty _ h), fun j _ => ?_⟩
        by_cases hj0 : j = u0 m
        · subst hj0; rw [hq'u0]; exact emb_ne_u0 x1
        · by_cases hj1 : j = u1 m
          · subst hj1; rw [hq'u1]; exact emb_ne_u1 x2
          · have hjlt : j.val < 2 * m := by
              have := j.isLt
              have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
              have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
              omega
            have heq : j = emb ⟨j.val, hjlt⟩ := by ext; rfl
            rw [heq]
            let i : Fin (2 * m) := ⟨j.val, hjlt⟩
            by_cases hiX : i ∈ X
            · rcases eq_twoMin_or_twoMax X hXc hiX with h | h
              · change q' (emb i) ≠ emb i
                rw [h, hq'x1]; exact (emb_ne_u0 x1).symm
              · change q' (emb i) ≠ emb i
                rw [h, hq'x2]; exact (emb_ne_u1 x2).symm
            · change q' (emb i) ≠ emb i
              rw [hq'other i hiX]
              intro hemb
              exact hqv.1.2.2 i hiX (emb_inj hemb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidLin_of_bounded hpi (by simp) (fun t ht => ?_)⟩
      by_cases ht2 : t ≤ 2 * m
      · rw [crossOf_lift_le X q ∅ q' (fun i hi => by
          rcases hi with hmem | hge
          · exact False.elim (Finset.notMem_empty _ hmem)
          · by_cases hiX : i ∈ X
            · exact hiX
            · rw [hq'other i hiX] at hge
              have hlt := (q i).isLt
              simp only [emb] at hge
              omega) (fun i hi => by
          right
          rcases eq_twoMin_or_twoMax X hXc hi with h | h
          · rw [h, hq'x1]; simp [u0]
          · rw [h, hq'x2]; simp [u1]) hq'other ht2]
        exact hqv.2 t
      · have hteq : t = 2 * m + 1 := by omega
        rw [hteq]
        exact crossOf_odd_empty_le hpi.1⟩
  | Sum.inr (Sum.inr ⟨⟨X, q⟩, hp⟩) =>
    have hp' := (Finset.mem_filter.mp hp).2
    have hXc := hp'.1
    have hqv := hp'.2
    let x1 := twoMin X hXc
    let x2 := twoMax X hXc
    have hx1 : x1 ∈ X := twoMin_mem X hXc
    have hx2 : x2 ∈ X := twoMax_mem X hXc
    have hx12 : x1 ≠ x2 := (twoMin_lt_twoMax X hXc).ne
    let q1 := liftPerm q * Equiv.swap (emb x1) (u1 m)
    have hq1_invol : ∀ j, q1 (q1 j) = j :=
      perm_mul_swap_invol (liftPerm_invol hqv.1.1)
        (by rw [liftPerm_emb, hqv.1.2.1 x1 hx1]) (liftPerm_u1 q)
    have hq1_x2 : q1 (emb x2) = emb x2 := by
      rw [perm_mul_swap_apply_of_ne (fun h => hx12 (emb_inj h).symm) (emb_ne_u1 x2),
        liftPerm_emb, hqv.1.2.1 x2 hx2]
    have hq1_u0 : q1 (u0 m) = u0 m := by
      rw [perm_mul_swap_apply_of_ne (emb_ne_u0 x1).symm (u0_ne_u1 m), liftPerm_u0]
    let q' := q1 * Equiv.swap (emb x2) (u0 m)
    ⟨q', by
      have hq'_invol : ∀ j, q' (q' j) = j :=
        perm_mul_swap_invol hq1_invol hq1_x2 hq1_u0
      have hq'x1 : q' (emb x1) = u1 m := by
        rw [perm_mul_swap_apply_of_ne (fun h => hx12 (emb_inj h)) (emb_ne_u0 x1),
          perm_mul_swap_apply_left (liftPerm_u1 q)]
      have hq'u1 : q' (u1 m) = emb x1 := by
        rw [perm_mul_swap_apply_of_ne (emb_ne_u1 x2).symm (u0_ne_u1 m).symm,
          perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv.1.2.1 x1 hx1])]
      have hq'x2 : q' (emb x2) = u0 m := perm_mul_swap_apply_left hq1_u0
      have hq'u0 : q' (u0 m) = emb x2 := perm_mul_swap_apply_right hq1_x2
      have hq'other : ∀ i : Fin (2 * m), i ∉ X → q' (emb i) = emb (q i) := by
        intro i hiX
        have hix1 : i ≠ x1 := fun h => hiX (h ▸ hx1)
        have hix2 : i ≠ x2 := fun h => hiX (h ▸ hx2)
        rw [perm_mul_swap_apply_of_ne (fun h => hix2 (emb_inj h)) (emb_ne_u0 i),
          perm_mul_swap_apply_of_ne (fun h => hix1 (emb_inj h)) (emb_ne_u1 i),
          liftPerm_emb]
      have hpi : IsPartialInv ∅ q' := by
        refine ⟨hq'_invol, fun _ h => False.elim (Finset.notMem_empty _ h), fun j _ => ?_⟩
        by_cases hj0 : j = u0 m
        · subst hj0; rw [hq'u0]; exact emb_ne_u0 x2
        · by_cases hj1 : j = u1 m
          · subst hj1; rw [hq'u1]; exact emb_ne_u1 x1
          · have hjlt : j.val < 2 * m := by
              have := j.isLt
              have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
              have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
              omega
            have heq : j = emb ⟨j.val, hjlt⟩ := by ext; rfl
            rw [heq]
            let i : Fin (2 * m) := ⟨j.val, hjlt⟩
            by_cases hiX : i ∈ X
            · rcases eq_twoMin_or_twoMax X hXc hiX with h | h
              · change q' (emb i) ≠ emb i
                rw [h, hq'x1]; exact (emb_ne_u1 x1).symm
              · change q' (emb i) ≠ emb i
                rw [h, hq'x2]; exact (emb_ne_u0 x2).symm
            · change q' (emb i) ≠ emb i
              rw [hq'other i hiX]
              intro hemb
              exact hqv.1.2.2 i hiX (emb_inj hemb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidLin_of_bounded hpi (by simp) (fun t ht => ?_)⟩
      by_cases ht2 : t ≤ 2 * m
      · rw [crossOf_lift_le X q ∅ q' (fun i hi => by
          rcases hi with hmem | hge
          · exact False.elim (Finset.notMem_empty _ hmem)
          · by_cases hiX : i ∈ X
            · exact hiX
            · rw [hq'other i hiX] at hge
              have hlt := (q i).isLt
              simp only [emb] at hge
              omega) (fun i hi => by
          right
          rcases eq_twoMin_or_twoMax X hXc hi with h | h
          · rw [h, hq'x1]; simp [u1]
          · rw [h, hq'x2]; simp [u0]) hq'other ht2]
        exact hqv.2 t
      · have hteq : t = 2 * m + 1 := by omega
        rw [hteq]
        exact crossOf_odd_empty_le hpi.1⟩

lemma lin0Fwd_inl_val {m : ℕ} (q : {q // q ∈ Lin0 m}) :
    (lin0Fwd (Sum.inl q)).1 = liftPerm q.1 * Equiv.swap (u0 m) (u1 m) := rfl

lemma lin0Fwd_inr_inl_val {m : ℕ} (p : {p // p ∈ Lin2 m}) :
    (lin0Fwd (Sum.inr (Sum.inl p))).1 =
      liftPerm p.1.2 * Equiv.swap (emb (twoMin p.1.1 (Finset.mem_filter.mp p.2).2.1)) (u0 m) *
        Equiv.swap (emb (twoMax p.1.1 (Finset.mem_filter.mp p.2).2.1)) (u1 m) := rfl

lemma lin0Fwd_inr_inr_val {m : ℕ} (p : {p // p ∈ Lin2 m}) :
    (lin0Fwd (Sum.inr (Sum.inr p))).1 =
      liftPerm p.1.2 * Equiv.swap (emb (twoMin p.1.1 (Finset.mem_filter.mp p.2).2.1)) (u1 m) *
        Equiv.swap (emb (twoMax p.1.1 (Finset.mem_filter.mp p.2).2.1)) (u0 m) := rfl

lemma lin0Bwd_pos_fix {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) = u1 m) :
    ∀ j : Fin (2 * (m + 1)), 2 * m ≤ j.val → (s.1 * Equiv.swap (u0 m) (u1 m)) j = j := by
  have hqv := (Finset.mem_filter.mp s.2).2
  have hq'invol : ∀ j, s.1 (s.1 j) = j := hqv.1.1
  intro j hj
  have hj_cases : j = u0 m ∨ j = u1 m := by
    have := j.isLt
    by_cases hj0 : j.val = 2 * m
    · exact Or.inl (Fin.ext hj0)
    · exact Or.inr (Fin.ext (by simp [u1]; omega))
  rcases hj_cases with rfl | rfl
  · simp [Equiv.Perm.mul_apply, ← h01, hq'invol (u0 m)]
  · simp [Equiv.Perm.mul_apply, h01]

lemma lin0Bwd_pos_mem {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) = u1 m) :
    restPerm (s.1 * Equiv.swap (u0 m) (u1 m)) (lin0Bwd_pos_fix s h01) ∈ Lin0 m := by
  have hqv := (Finset.mem_filter.mp s.2).2
  have hq'invol : ∀ j, s.1 (s.1 j) = j := hqv.1.1
  let q := restPerm (s.1 * Equiv.swap (u0 m) (u1 m)) (lin0Bwd_pos_fix s h01)
  have hpi : IsPartialInv ∅ q := by
    refine ⟨fun i => ?_, fun _ h => False.elim (Finset.notMem_empty _ h), fun i _ => ?_⟩
    · apply emb_inj
      rw [emb_restPerm, emb_restPerm]
      simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (emb_ne_u0 i) (emb_ne_u1 i)]
      have hqne0 : s.1 (emb i) ≠ u0 m := fun h => by
        have := congrArg s.1 h; rw [hq'invol, h01] at this; exact emb_ne_u1 i this
      have hqne1 : s.1 (emb i) ≠ u1 m := fun h => by
        have := congrArg s.1 h; rw [hq'invol, ← h01, hq'invol] at this; exact emb_ne_u0 i this
      rw [Equiv.swap_apply_of_ne_of_ne hqne0 hqne1, hq'invol]
    · intro heq
      have hemb := congrArg emb heq
      rw [emb_restPerm] at hemb
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (emb_ne_u0 i) (emb_ne_u1 i)] at hemb
      exact hqv.1.2.2 (emb i) (Finset.notMem_empty _) hemb
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi, fun t => ?_⟩
  rw [Prefix_min m t]
  have hle : min t (2 * m) ≤ 2 * m := min_le_right _ _
  have hcard := crossOf_lift_le ∅ q ∅ s.1 (fun i hi => by
    rcases hi with hmem | hge
    · exact False.elim (Finset.notMem_empty _ hmem)
    · have hqne0 : s.1 (emb i) ≠ u0 m := fun h => by
        have := congrArg s.1 h; rw [hq'invol, h01] at this; exact emb_ne_u1 i this
      have hqne1 : s.1 (emb i) ≠ u1 m := fun h => by
        have := congrArg s.1 h; rw [hq'invol, ← h01, hq'invol] at this; exact emb_ne_u0 i this
      have hlt := (s.1 (emb i)).isLt
      have hval0 : (s.1 (emb i)).val ≠ 2 * m := fun h => hqne0 (Fin.ext h)
      have hval1 : (s.1 (emb i)).val ≠ 2 * m + 1 := fun h => hqne1 (Fin.ext h)
      omega) (fun _ hi => False.elim (Finset.notMem_empty _ hi)) (fun i _ => by
        rw [emb_restPerm]
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (emb_ne_u0 i) (emb_ne_u1 i)]) hle
  rw [← hcard]
  exact hqv.2 (min t (2 * m))

lemma lin0Bwd_a_lt {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m) :
    (s.1 (u0 m)).val < 2 * m := by
  have hqv := (Finset.mem_filter.mp s.2).2
  have h0ne0 : s.1 (u0 m) ≠ u0 m := hqv.1.2.2 (u0 m) (Finset.notMem_empty _)
  have := (s.1 (u0 m)).isLt
  have h0 : (s.1 (u0 m)).val ≠ 2 * m := fun h => h0ne0 (Fin.ext h)
  have h1 : (s.1 (u0 m)).val ≠ 2 * m + 1 := fun h => h01 (Fin.ext h)
  omega

lemma lin0Bwd_b_lt {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m) :
    (s.1 (u1 m)).val < 2 * m := by
  have hqv := (Finset.mem_filter.mp s.2).2
  have h1ne1 : s.1 (u1 m) ≠ u1 m := hqv.1.2.2 (u1 m) (Finset.notMem_empty _)
  have h1ne0 : s.1 (u1 m) ≠ u0 m := fun h => h01 (by rw [← h, hqv.1.1])
  have := (s.1 (u1 m)).isLt
  have h0 : (s.1 (u1 m)).val ≠ 2 * m := fun h => h1ne0 (Fin.ext h)
  have h1 : (s.1 (u1 m)).val ≠ 2 * m + 1 := fun h => h1ne1 (Fin.ext h)
  omega

def lin0Bwd_a {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m) : Fin (2 * m) :=
  ⟨(s.1 (u0 m)).val, lin0Bwd_a_lt s h01⟩

def lin0Bwd_b {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m) : Fin (2 * m) :=
  ⟨(s.1 (u1 m)).val, lin0Bwd_b_lt s h01⟩

lemma emb_lin0Bwd_a {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m) :
    emb (lin0Bwd_a s h01) = s.1 (u0 m) := by ext; rfl

lemma emb_lin0Bwd_b {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m) :
    emb (lin0Bwd_b s h01) = s.1 (u1 m) := by ext; rfl

lemma lin0Bwd_ab_ne {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m) :
    lin0Bwd_a s h01 ≠ lin0Bwd_b s h01 := by
  intro h
  have h' := congrArg emb h
  rw [emb_lin0Bwd_a, emb_lin0Bwd_b] at h'
  exact u0_ne_u1 m (s.1.injective h')

def lin0Bwd_q0 {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m) :
    Equiv.Perm (Fin (2 * (m + 1))) :=
  s.1 * Equiv.swap (emb (lin0Bwd_a s h01)) (u0 m) * Equiv.swap (emb (lin0Bwd_b s h01)) (u1 m)

lemma lin0Bwd_neg_fix {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m) :
    ∀ j : Fin (2 * (m + 1)), 2 * m ≤ j.val → lin0Bwd_q0 s h01 j = j := by
  have hqv := (Finset.mem_filter.mp s.2).2
  have hq'invol := hqv.1.1
  have hab := lin0Bwd_ab_ne s h01
  intro j hj
  have hj_cases : j = u0 m ∨ j = u1 m := by
    have := j.isLt
    by_cases hj0 : j.val = 2 * m
    · exact Or.inl (Fin.ext hj0)
    · exact Or.inr (Fin.ext (by simp [u1]; omega))
  rcases hj_cases with rfl | rfl
  · simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (emb_ne_u0 _).symm (u0_ne_u1 m),
      Equiv.swap_apply_right, emb_lin0Bwd_a, hq'invol]
  · simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (fun h => hab.symm (emb_inj h)) (emb_ne_u0 _),
      emb_lin0Bwd_b, hq'invol]

def lin0Bwd_q {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m) :
    Equiv.Perm (Fin (2 * m)) :=
  restPerm (lin0Bwd_q0 s h01) (lin0Bwd_neg_fix s h01)

lemma emb_lin0Bwd_q {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m)
    (i : Fin (2 * m)) : emb (lin0Bwd_q s h01 i) = lin0Bwd_q0 s h01 (emb i) :=
  emb_restPerm _ _ i

lemma lin0Bwd_neg_mem {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) (h01 : s.1 (u0 m) ≠ u1 m) :
    ({lin0Bwd_a s h01, lin0Bwd_b s h01}, lin0Bwd_q s h01) ∈ Lin2 m := by
  have hqv := (Finset.mem_filter.mp s.2).2
  have hq'invol := hqv.1.1
  let a := lin0Bwd_a s h01
  let b := lin0Bwd_b s h01
  have ha_emb : emb a = s.1 (u0 m) := emb_lin0Bwd_a s h01
  have hb_emb : emb b = s.1 (u1 m) := emb_lin0Bwd_b s h01
  have hab : a ≠ b := lin0Bwd_ab_ne s h01
  let X : Finset (Fin (2 * m)) := {a, b}
  have hXc : X.card = 2 := Finset.card_pair hab
  let q := lin0Bwd_q s h01
  have hq0_other : ∀ i : Fin (2 * m), i ∉ X → lin0Bwd_q0 s h01 (emb i) = s.1 (emb i) := by
    intro i hiX
    have hia : i ≠ a := fun h => hiX (by simp [X, h])
    have hib : i ≠ b := fun h => hiX (by simp [X, h])
    simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hib (emb_inj h)) (emb_ne_u1 i),
      Equiv.swap_apply_of_ne_of_ne (fun h => hia (emb_inj h)) (emb_ne_u0 i)]
  have hq_other : ∀ i : Fin (2 * m), i ∉ X → s.1 (emb i) = emb (q i) := by
    intro i hiX
    dsimp only [q]; rw [emb_lin0Bwd_q, hq0_other i hiX]
  have hpi : IsPartialInv X q := by
    refine ⟨fun i => ?_, fun i hiX => ?_, fun i hiX => ?_⟩
    · apply emb_inj
      rw [emb_lin0Bwd_q, emb_lin0Bwd_q]
      by_cases hiX : i ∈ X
      · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hiX
        rcases hiX with rfl | rfl
        · have hqa : lin0Bwd_q0 s h01 (emb a) = emb a := by
            simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne (fun h => hab (emb_inj h)) (emb_ne_u1 a),
              Equiv.swap_apply_left, ← ha_emb]
          rw [hqa, hqa]
        · have hqb : lin0Bwd_q0 s h01 (emb b) = emb b := by
            simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (emb_ne_u1 a).symm (u0_ne_u1 m).symm, ← hb_emb]
          rw [hqb, hqb]
      · have hqi : s.1 (emb i) = emb (q i) := hq_other i hiX
        have hq_notin : q i ∉ X := by
          intro hqX
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hqX
          rcases hqX with hqa | hqb
          · have := congrArg s.1 (hqa ▸ hqi.symm)
            rw [hq'invol, ha_emb, hq'invol] at this
            exact emb_ne_u0 i this.symm
          · have := congrArg s.1 (hqb ▸ hqi.symm)
            rw [hq'invol, hb_emb, hq'invol] at this
            exact emb_ne_u1 i this.symm
        rw [hq0_other i hiX, hqi, hq0_other (q i) hq_notin, ← hqi, hq'invol]
    · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hiX
      apply emb_inj
      rw [emb_lin0Bwd_q]
      rcases hiX with rfl | rfl
      · simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => hab (emb_inj h)) (emb_ne_u1 a),
          Equiv.swap_apply_left, ← ha_emb]
      · simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (emb_ne_u1 a).symm (u0_ne_u1 m).symm, ← hb_emb]
    · intro heq
      have hemb := congrArg emb heq
      rw [← hq_other i hiX] at hemb
      exact hqv.1.2.2 (emb i) (Finset.notMem_empty _) hemb
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXc, hpi, fun t => ?_⟩
  rw [Prefix_min m t]
  have hle : min t (2 * m) ≤ 2 * m := min_le_right _ _
  have hcard := crossOf_lift_le X q ∅ s.1 (fun i hi => by
    rcases hi with hmem | hge
    · exact False.elim (Finset.notMem_empty _ hmem)
    · by_cases hiX : i ∈ X
      · exact hiX
      · rw [hq_other i hiX] at hge
        have hlt := (q i).isLt
        simp only [emb] at hge
        omega) (fun i hi => by
    right
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · rw [ha_emb, hq'invol]; simp [u0]
    · rw [hb_emb, hq'invol]; simp [u1]) hq_other hle
  rw [← hcard]
  exact hqv.2 (min t (2 * m))

def lin0Bwd {m : ℕ} (s : {q' // q' ∈ Lin0 (m + 1)}) :
    {q // q ∈ Lin0 m} ⊕ {p // p ∈ Lin2 m} ⊕ {p // p ∈ Lin2 m} :=
  if h01 : s.1 (u0 m) = u1 m then
    Sum.inl ⟨restPerm (s.1 * Equiv.swap (u0 m) (u1 m)) (lin0Bwd_pos_fix s h01),
      lin0Bwd_pos_mem s h01⟩
  else
    if lin0Bwd_a s h01 < lin0Bwd_b s h01 then
      Sum.inr (Sum.inl ⟨({lin0Bwd_a s h01, lin0Bwd_b s h01}, lin0Bwd_q s h01),
        lin0Bwd_neg_mem s h01⟩)
    else
      Sum.inr (Sum.inr ⟨({lin0Bwd_a s h01, lin0Bwd_b s h01}, lin0Bwd_q s h01),
        lin0Bwd_neg_mem s h01⟩)

lemma lin0_left_inv {m : ℕ} : Function.LeftInverse (@lin0Bwd m) (@lin0Fwd m) := by
  intro s
  rcases s with ⟨q, hq⟩ | ⟨⟨⟨X, q⟩, hp⟩ | ⟨⟨X, q⟩, hp⟩⟩
  · have hq01 : (lin0Fwd (Sum.inl ⟨q, hq⟩)).1 (u0 m) = u1 m := by
      rw [lin0Fwd_inl_val]; exact perm_mul_swap_apply_left (liftPerm_u1 q)
    unfold lin0Bwd
    rw [dite_pos' hq01]
    congr 1
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply emb_inj
    rw [emb_restPerm]
    change ((lin0Fwd (Sum.inl ⟨q, hq⟩)).1 * Equiv.swap (u0 m) (u1 m)) (emb i) = emb (q i)
    rw [lin0Fwd_inl_val, mul_assoc, Equiv.swap_mul_self, mul_one, liftPerm_emb]
  · have hp' := (Finset.mem_filter.mp hp).2
    have hXc := hp'.1
    have hqv := hp'.2
    let x1 := twoMin X hXc
    let x2 := twoMax X hXc
    have hx1 : x1 ∈ X := twoMin_mem X hXc
    have hx2 : x2 ∈ X := twoMax_mem X hXc
    have hx12 : x1 < x2 := twoMin_lt_twoMax X hXc
    let s' := lin0Fwd (Sum.inr (Sum.inl ⟨⟨X, q⟩, hp⟩))
    have h0 : s'.1 (u0 m) = emb x1 := by
      dsimp only [s']; rw [lin0Fwd_inr_inl_val]
      exact perm_mul_swap_apply_of_ne (emb_ne_u0 x2).symm (u0_ne_u1 m) |>.trans
        (perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv.1.2.1 x1 hx1]))
    have h1 : s'.1 (u1 m) = emb x2 := by
      dsimp only [s']; rw [lin0Fwd_inr_inl_val]
      exact perm_mul_swap_apply_right (by
        rw [perm_mul_swap_apply_of_ne (fun h => hx12.ne (emb_inj h).symm) (emb_ne_u0 x2),
          liftPerm_emb, hqv.1.2.1 x2 hx2])
    have hq01 : s'.1 (u0 m) ≠ u1 m := by rw [h0]; exact emb_ne_u1 x1
    have ha_eq : lin0Bwd_a s' hq01 = x1 := emb_inj (by rw [emb_lin0Bwd_a, h0])
    have hb_eq : lin0Bwd_b s' hq01 = x2 := emb_inj (by rw [emb_lin0Bwd_b, h1])
    change lin0Bwd s' = _
    unfold lin0Bwd
    rw [dite_neg' hq01, if_pos (by rw [ha_eq, hb_eq]; exact hx12)]
    refine congrArg Sum.inr (congrArg Sum.inl (Subtype.ext ?_))
    ext1
    · dsimp only
      rw [ha_eq, hb_eq]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hz => hz.elim (fun h => h ▸ hx1) (fun h => h ▸ hx2), fun hz => eq_twoMin_or_twoMax X hXc hz⟩
    · dsimp only
      apply Equiv.ext
      intro i
      apply emb_inj
      rw [emb_lin0Bwd_q]
      simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
      rw [ha_eq, hb_eq]
      dsimp only [s']
      rw [lin0Fwd_inr_inl_val]
      simp only [Equiv.Perm.mul_apply]
      have hsw : Equiv.swap (emb x1) (u0 m) (Equiv.swap (emb x2) (u1 m)
          (Equiv.swap (emb x1) (u0 m) (Equiv.swap (emb x2) (u1 m) (emb i)))) = emb i := by
        by_cases hi2 : i = x2
        · subst hi2
          rw [Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne (emb_ne_u1 x1).symm (u0_ne_u1 m).symm,
            Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (fun h => hx12.ne (emb_inj h).symm) (emb_ne_u0 x2)]
        · by_cases hi1 : i = x1
          · subst hi1
            rw [Equiv.swap_apply_of_ne_of_ne (fun h => hi2 (emb_inj h)) (emb_ne_u1 x1),
              Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (emb_ne_u0 x2).symm (u0_ne_u1 m),
              Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hi2 (emb_inj h)) (emb_ne_u1 i),
              Equiv.swap_apply_of_ne_of_ne (fun h => hi1 (emb_inj h)) (emb_ne_u0 i),
              Equiv.swap_apply_of_ne_of_ne (fun h => hi2 (emb_inj h)) (emb_ne_u1 i),
              Equiv.swap_apply_of_ne_of_ne (fun h => hi1 (emb_inj h)) (emb_ne_u0 i)]
      change liftPerm q (Equiv.swap (emb x1) (u0 m) (Equiv.swap (emb x2) (u1 m)
        (Equiv.swap (emb x1) (u0 m) (Equiv.swap (emb x2) (u1 m) (emb i))))) = emb (q i)
      rw [hsw]
      exact liftPerm_emb q i
  · have hp' := (Finset.mem_filter.mp hp).2
    have hXc := hp'.1
    have hqv := hp'.2
    let x1 := twoMin X hXc
    let x2 := twoMax X hXc
    have hx1 : x1 ∈ X := twoMin_mem X hXc
    have hx2 : x2 ∈ X := twoMax_mem X hXc
    have hx12 : x1 < x2 := twoMin_lt_twoMax X hXc
    let s' := lin0Fwd (Sum.inr (Sum.inr ⟨⟨X, q⟩, hp⟩))
    have h0 : s'.1 (u0 m) = emb x2 := by
      dsimp only [s']; rw [lin0Fwd_inr_inr_val]
      exact perm_mul_swap_apply_right (by
        rw [perm_mul_swap_apply_of_ne (fun h => hx12.ne (emb_inj h).symm) (emb_ne_u1 x2),
          liftPerm_emb, hqv.1.2.1 x2 hx2])
    have h1 : s'.1 (u1 m) = emb x1 := by
      dsimp only [s']; rw [lin0Fwd_inr_inr_val]
      exact perm_mul_swap_apply_of_ne (emb_ne_u1 x2).symm (u0_ne_u1 m).symm |>.trans
        (perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv.1.2.1 x1 hx1]))
    have hq01 : s'.1 (u0 m) ≠ u1 m := by rw [h0]; exact emb_ne_u1 x2
    have ha_eq : lin0Bwd_a s' hq01 = x2 := emb_inj (by rw [emb_lin0Bwd_a, h0])
    have hb_eq : lin0Bwd_b s' hq01 = x1 := emb_inj (by rw [emb_lin0Bwd_b, h1])
    change lin0Bwd s' = _
    unfold lin0Bwd
    rw [dite_neg' hq01, if_neg (by rw [ha_eq, hb_eq]; exact not_lt.mpr hx12.le)]
    refine congrArg Sum.inr (congrArg Sum.inr (Subtype.ext ?_))
    ext1
    · dsimp only
      rw [ha_eq, hb_eq]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hz => hz.elim (fun h => h ▸ hx2) (fun h => h ▸ hx1), fun hz => (eq_twoMin_or_twoMax X hXc hz).symm⟩
    · dsimp only
      apply Equiv.ext
      intro i
      apply emb_inj
      rw [emb_lin0Bwd_q]
      simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
      rw [ha_eq, hb_eq]
      dsimp only [s']
      rw [lin0Fwd_inr_inr_val]
      simp only [Equiv.Perm.mul_apply]
      have hsw : Equiv.swap (emb x1) (u1 m) (Equiv.swap (emb x2) (u0 m)
          (Equiv.swap (emb x2) (u0 m) (Equiv.swap (emb x1) (u1 m) (emb i)))) = emb i := by simp
      change liftPerm q (Equiv.swap (emb x1) (u1 m) (Equiv.swap (emb x2) (u0 m)
        (Equiv.swap (emb x2) (u0 m) (Equiv.swap (emb x1) (u1 m) (emb i))))) = emb (q i)
      rw [hsw]
      exact liftPerm_emb q i

lemma lin0_right_inv {m : ℕ} : Function.RightInverse (@lin0Bwd m) (@lin0Fwd m) := by
  intro s
  rcases s with ⟨q', hq'⟩
  have hqv := (Finset.mem_filter.mp hq').2
  have hq'invol : ∀ j, q' (q' j) = j := hqv.1.1
  by_cases h01 : q' (u0 m) = u1 m
  · unfold lin0Bwd
    rw [dite_pos' h01]
    apply Subtype.ext
    rw [lin0Fwd_inl_val]
    apply Equiv.ext
    intro j
    by_cases hj0 : j = u0 m
    · subst hj0
      rw [perm_mul_swap_apply_left (liftPerm_u1 _), h01]
    · by_cases hj1 : j = u1 m
      · subst hj1
        rw [perm_mul_swap_apply_right (liftPerm_u0 _), ← h01, hq'invol]
      · have hjlt : j.val < 2 * m := by
          have := j.isLt
          have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
          have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
          omega
        obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), j = emb i := ⟨⟨j.val, hjlt⟩, by ext; rfl⟩
        rw [perm_mul_swap_apply_of_ne (emb_ne_u0 _) (emb_ne_u1 _), liftPerm_emb, emb_restPerm]
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (emb_ne_u0 _) (emb_ne_u1 _)]
  · unfold lin0Bwd
    rw [dite_neg' h01]
    let a := lin0Bwd_a ⟨q', hq'⟩ h01
    let b := lin0Bwd_b ⟨q', hq'⟩ h01
    have ha_emb : emb a = q' (u0 m) := emb_lin0Bwd_a ⟨q', hq'⟩ h01
    have hb_emb : emb b = q' (u1 m) := emb_lin0Bwd_b ⟨q', hq'⟩ h01
    have hab : a ≠ b := lin0Bwd_ab_ne ⟨q', hq'⟩ h01
    let X : Finset (Fin (2 * m)) := {a, b}
    have hXc : X.card = 2 := Finset.card_pair hab
    by_cases hlt : a < b
    · rw [if_pos hlt]
      have hmin : twoMin X hXc = a := by
        apply le_antisymm
        · exact Finset.min'_le X a (by simp [X])
        · exact (Finset.le_min'_iff X _).mpr (fun y hy => by
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> [exact le_rfl; exact hlt.le])
      have hmax : twoMax X hXc = b := by
        apply le_antisymm
        · exact (Finset.max'_le_iff X _).mpr (fun y hy => by
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> [exact hlt.le; exact le_rfl])
        · exact Finset.le_max' X b (by simp [X])
      apply Subtype.ext
      rw [lin0Fwd_inr_inl_val, hmin, hmax]
      apply Equiv.ext
      intro j
      by_cases hj0 : j = u0 m
      · subst hj0
        rw [perm_mul_swap_apply_of_ne (emb_ne_u0 b).symm (u0_ne_u1 m),
          perm_mul_swap_apply_right (by
            rw [liftPerm_emb, emb_lin0Bwd_q]
            simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne (fun h => hab (emb_inj h)) (emb_ne_u1 a),
              Equiv.swap_apply_left, ha_emb]),
          ha_emb]
      · by_cases hj1 : j = u1 m
        · subst hj1
          rw [perm_mul_swap_apply_right (by
            rw [perm_mul_swap_apply_of_ne (fun h => hab (emb_inj h).symm) (emb_ne_u0 b),
              liftPerm_emb, emb_lin0Bwd_q]
            simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (emb_ne_u1 a).symm (u0_ne_u1 m).symm, hb_emb]),
            hb_emb]
        · have hjlt : j.val < 2 * m := by
            have := j.isLt
            have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
            have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
            omega
          obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), j = emb i := ⟨⟨j.val, hjlt⟩, by ext; rfl⟩
          by_cases hia : i = a
          · subst hia
            rw [perm_mul_swap_apply_of_ne (fun h => hab (emb_inj h)) (emb_ne_u1 a),
              perm_mul_swap_apply_left (liftPerm_u0 _), ha_emb, hq'invol]
          · by_cases hib : i = b
            · subst hib
              rw [perm_mul_swap_apply_left (by
                rw [perm_mul_swap_apply_of_ne (emb_ne_u1 a).symm (u0_ne_u1 m).symm, liftPerm_u1]),
                hb_emb, hq'invol]
            · rw [perm_mul_swap_apply_of_ne (fun h => hib (emb_inj h)) (emb_ne_u1 i),
                perm_mul_swap_apply_of_ne (fun h => hia (emb_inj h)) (emb_ne_u0 i),
                liftPerm_emb, emb_lin0Bwd_q]
              simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
              rw [Equiv.swap_apply_of_ne_of_ne (fun h => hib (emb_inj h)) (emb_ne_u1 i),
                Equiv.swap_apply_of_ne_of_ne (fun h => hia (emb_inj h)) (emb_ne_u0 i)]
    · rw [if_neg hlt]
      have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
      have hmin : twoMin X hXc = b := by
        apply le_antisymm
        · exact Finset.min'_le X b (by simp [X])
        · exact (Finset.le_min'_iff X _).mpr (fun y hy => by
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> [exact hba.le; exact le_rfl])
      have hmax : twoMax X hXc = a := by
        apply le_antisymm
        · exact (Finset.max'_le_iff X _).mpr (fun y hy => by
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> [exact le_rfl; exact hba.le])
        · exact Finset.le_max' X a (by simp [X])
      apply Subtype.ext
      rw [lin0Fwd_inr_inr_val, hmin, hmax]
      apply Equiv.ext
      intro j
      by_cases hj0 : j = u0 m
      · subst hj0
        rw [perm_mul_swap_apply_right (by
          rw [perm_mul_swap_apply_of_ne (fun h => hab (emb_inj h)) (emb_ne_u1 a),
            liftPerm_emb, emb_lin0Bwd_q]
          simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (fun h => hab (emb_inj h)) (emb_ne_u1 a),
            Equiv.swap_apply_left, ha_emb]),
          ha_emb]
      · by_cases hj1 : j = u1 m
        · subst hj1
          rw [perm_mul_swap_apply_of_ne (emb_ne_u1 a).symm (u0_ne_u1 m).symm,
            perm_mul_swap_apply_right (by
              rw [liftPerm_emb, emb_lin0Bwd_q]
              simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
              rw [Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne (emb_ne_u1 a).symm (u0_ne_u1 m).symm, hb_emb]),
            hb_emb]
        · have hjlt : j.val < 2 * m := by
            have := j.isLt
            have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
            have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
            omega
          obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), j = emb i := ⟨⟨j.val, hjlt⟩, by ext; rfl⟩
          by_cases hia : i = a
          · subst hia
            rw [perm_mul_swap_apply_left (by
              rw [perm_mul_swap_apply_of_ne (emb_ne_u0 b).symm (u0_ne_u1 m), liftPerm_u0]),
              ha_emb, hq'invol]
          · by_cases hib : i = b
            · subst hib
              rw [perm_mul_swap_apply_of_ne (fun h => hab.symm (emb_inj h)) (emb_ne_u0 b),
                perm_mul_swap_apply_left (liftPerm_u1 _), hb_emb, hq'invol]
            · rw [perm_mul_swap_apply_of_ne (fun h => hia (emb_inj h)) (emb_ne_u0 i),
                perm_mul_swap_apply_of_ne (fun h => hib (emb_inj h)) (emb_ne_u1 i),
                liftPerm_emb, emb_lin0Bwd_q]
              simp only [lin0Bwd_q0, Equiv.Perm.mul_apply]
              rw [Equiv.swap_apply_of_ne_of_ne (fun h => hib (emb_inj h)) (emb_ne_u1 i),
                Equiv.swap_apply_of_ne_of_ne (fun h => hia (emb_inj h)) (emb_ne_u0 i)]

lemma card_lin0_succ (m : ℕ) :
    (Lin0 (m + 1)).card = (Lin0 m).card + 2 * (Lin2 m).card := by
  have he : ({q // q ∈ Lin0 m} ⊕ {p // p ∈ Lin2 m} ⊕ {p // p ∈ Lin2 m}) ≃
      {q' // q' ∈ Lin0 (m + 1)} :=
    ⟨lin0Fwd, lin0Bwd, lin0_left_inv, lin0_right_inv⟩
  have hcard := Fintype.card_congr he
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  omega
lemma lin2_u1_mem {m : ℕ} {X' : Finset (Fin (2 * (m + 1)))}
    {q' : Equiv.Perm (Fin (2 * (m + 1)))} (hXc : X'.card = 2)
    (hv : IsValidLin (m + 1) X' q') : u1 m ∈ X' := by
  by_contra hu1
  by_cases hu0 : u0 m ∈ X'
  · have hsub : insert (q' (u1 m)) X' ⊆ crossOf X' q' (Prefix (m + 1) (2 * m + 1)) := by
      intro j hj
      rw [Finset.mem_insert] at hj
      rw [crossOf, Finset.mem_filter, Prefix, Finset.mem_filter]
      rcases hj with rfl | hjX
      · have hne1 : q' (u1 m) ≠ u1 m := hv.1.2.2 (u1 m) hu1
        have hlt := (q' (u1 m)).isLt
        have hval : (q' (u1 m)).val < 2 * m + 1 := by
          have h1 : (q' (u1 m)).val ≠ 2 * m + 1 := fun h => hne1 (Fin.ext h)
          omega
        refine ⟨⟨Finset.mem_univ _, hval⟩, Or.inr ?_⟩
        simp [Prefix, hv.1.1, u1]
      · have hne1 : j ≠ u1 m := fun h => hu1 (h ▸ hjX)
        have hlt := j.isLt
        have hval : j.val < 2 * m + 1 := by
          have h1 : j.val ≠ 2 * m + 1 := fun h => hne1 (Fin.ext h)
          omega
        exact ⟨⟨Finset.mem_univ _, hval⟩, Or.inl hjX⟩
    have hq_notin : q' (u1 m) ∉ X' := IsPartialInv_mem_compl hv.1 hu1
    have hcard := (Finset.card_le_card hsub).trans (hv.2 (2 * m + 1))
    rw [Finset.card_insert_of_notMem hq_notin, hXc] at hcard
    omega
  · by_cases h01 : q' (u0 m) = u1 m
    · have hsub : insert (u0 m) X' ⊆ crossOf X' q' (Prefix (m + 1) (2 * m + 1)) := by
        intro j hj
        rw [Finset.mem_insert] at hj
        rw [crossOf, Finset.mem_filter, Prefix, Finset.mem_filter]
        rcases hj with rfl | hjX
        · refine ⟨⟨Finset.mem_univ _, by simp [u0]⟩, Or.inr ?_⟩
          simp [Prefix, h01, u1]
        · have hne1 : j ≠ u1 m := fun h => hu1 (h ▸ hjX)
          have hlt := j.isLt
          have hval : j.val < 2 * m + 1 := by
            have h1 : j.val ≠ 2 * m + 1 := fun h => hne1 (Fin.ext h)
            omega
          exact ⟨⟨Finset.mem_univ _, hval⟩, Or.inl hjX⟩
      have hcard := (Finset.card_le_card hsub).trans (hv.2 (2 * m + 1))
      rw [Finset.card_insert_of_notMem hu0, hXc] at hcard
      omega
    · have h0ne0 : q' (u0 m) ≠ u0 m := hv.1.2.2 (u0 m) hu0
      have h1ne1 : q' (u1 m) ≠ u1 m := hv.1.2.2 (u1 m) hu1
      have h1ne0 : q' (u1 m) ≠ u0 m := fun h => h01 (by rw [← h, hv.1.1])
      have hq0_notin : q' (u0 m) ∉ X' := IsPartialInv_mem_compl hv.1 hu0
      have hq1_notin : q' (u1 m) ∉ X' := IsPartialInv_mem_compl hv.1 hu1
      have hq01 : q' (u0 m) ≠ q' (u1 m) := fun h => u0_ne_u1 m (q'.injective h)
      have hsub : insert (q' (u0 m)) (insert (q' (u1 m)) X') ⊆ crossOf X' q' (Prefix (m + 1) (2 * m)) := by
        intro j hj
        simp only [Finset.mem_insert] at hj
        rw [crossOf, Finset.mem_filter, Prefix, Finset.mem_filter]
        rcases hj with rfl | rfl | hjX
        · have hlt := (q' (u0 m)).isLt
          have hval0 : (q' (u0 m)).val ≠ 2 * m := fun h => h0ne0 (Fin.ext h)
          have hval1 : (q' (u0 m)).val ≠ 2 * m + 1 := fun h => h01 (Fin.ext h)
          refine ⟨⟨Finset.mem_univ _, by omega⟩, Or.inr ?_⟩
          simp [Prefix, hv.1.1, u0]
        · have hlt := (q' (u1 m)).isLt
          have hval0 : (q' (u1 m)).val ≠ 2 * m := fun h => h1ne0 (Fin.ext h)
          have hval1 : (q' (u1 m)).val ≠ 2 * m + 1 := fun h => h1ne1 (Fin.ext h)
          refine ⟨⟨Finset.mem_univ _, by omega⟩, Or.inr ?_⟩
          simp [Prefix, hv.1.1, u1]
        · have hne0 : j ≠ u0 m := fun h => hu0 (h ▸ hjX)
          have hne1 : j ≠ u1 m := fun h => hu1 (h ▸ hjX)
          have hlt := j.isLt
          have hval0 : j.val ≠ 2 * m := fun h => hne0 (Fin.ext h)
          have hval1 : j.val ≠ 2 * m + 1 := fun h => hne1 (Fin.ext h)
          exact ⟨⟨Finset.mem_univ _, by omega⟩, Or.inl hjX⟩
      have hcard := (Finset.card_le_card hsub).trans (hv.2 (2 * m))
      rw [Finset.card_insert_of_notMem (by simp [hq01, hq0_notin]),
        Finset.card_insert_of_notMem hq1_notin, hXc] at hcard
      omega

def lin2Fwd {m : ℕ}
    (s : {q // q ∈ Lin0 m} ⊕ {p // p ∈ Lin2 m} ⊕ {p // p ∈ Lin2 m}) :
    {p' // p' ∈ Lin2 (m + 1)} :=
  match s with
  | Sum.inl ⟨q, hq⟩ =>
    have hqv := (Finset.mem_filter.mp hq).2
    let X' : Finset (Fin (2 * (m + 1))) := {u0 m, u1 m}
    let q' := liftPerm q
    ⟨(X', q'), by
      have hXc : X'.card = 2 := Finset.card_pair (u0_ne_u1 m)
      have hpi : IsPartialInv X' q' := by
        refine ⟨liftPerm_invol hqv.1.1, fun j hj => ?_, fun j hj => ?_⟩
        · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> [exact liftPerm_u0 q; exact liftPerm_u1 q]
        · have hj0 : j ≠ u0 m := fun h => hj (by simp [X', h])
          have hj1 : j ≠ u1 m := fun h => hj (by simp [X', h])
          have hjlt : j.val < 2 * m := by
            have := j.isLt
            have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
            have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
            omega
          have heq : j = emb ⟨j.val, hjlt⟩ := by ext; rfl
          rw [heq]
          change liftPerm q (emb ⟨j.val, hjlt⟩) ≠ emb ⟨j.val, hjlt⟩
          rw [liftPerm_emb]
          intro hemb
          exact hqv.1.2.2 ⟨j.val, hjlt⟩ (Finset.notMem_empty _) (emb_inj hemb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXc, isValidLin_of_bounded hpi hXc.le (fun t ht => ?_)⟩
      by_cases ht2 : t ≤ 2 * m
      · rw [crossOf_lift_le ∅ q X' q' (fun i hi => by
          rcases hi with hmem | hge
          · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h0 | h1
            · exact False.elim (emb_ne_u0 i h0)
            · exact False.elim (emb_ne_u1 i h1)
          · change 2 * m ≤ (liftPerm q (emb i)).val at hge
            rw [liftPerm_emb] at hge
            have hlt := (q i).isLt
            simp only [emb] at hge
            omega) (fun _ hi => False.elim (Finset.notMem_empty _ hi)) (fun i _ => liftPerm_emb q i) ht2]
        exact hqv.2 t
      · have hteq : t = 2 * m + 1 := by omega
        rw [hteq]
        exact crossOf_odd_u1_le hpi.1 (by simp [X']) (liftPerm_u1 q) hXc⟩
  | Sum.inr (Sum.inl ⟨⟨X, q⟩, hp⟩) =>
    have hp' := (Finset.mem_filter.mp hp).2
    have hXc := hp'.1
    have hqv := hp'.2
    let x1 := twoMin X hXc
    let x2 := twoMax X hXc
    have hx1 : x1 ∈ X := twoMin_mem X hXc
    have hx2 : x2 ∈ X := twoMax_mem X hXc
    have hx12 : x1 ≠ x2 := (twoMin_lt_twoMax X hXc).ne
    let X' : Finset (Fin (2 * (m + 1))) := {emb x2, u1 m}
    let q' := liftPerm q * Equiv.swap (emb x1) (u0 m)
    ⟨(X', q'), by
      have hXc' : X'.card = 2 := Finset.card_pair (emb_ne_u1 x2)
      have hq'invol : ∀ j, q' (q' j) = j :=
        perm_mul_swap_invol (liftPerm_invol hqv.1.1) (by rw [liftPerm_emb, hqv.1.2.1 x1 hx1]) (liftPerm_u0 q)
      have hq'other : ∀ i : Fin (2 * m), i ∉ X → q' (emb i) = emb (q i) := by
        intro i hiX
        have hix1 : i ≠ x1 := fun h => hiX (h ▸ hx1)
        rw [perm_mul_swap_apply_of_ne (fun h => hix1 (emb_inj h)) (emb_ne_u0 i), liftPerm_emb]
      have hpi : IsPartialInv X' q' := by
        refine ⟨hq'invol, fun j hj => ?_, fun j hj => ?_⟩
        · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · rw [perm_mul_swap_apply_of_ne (fun h => hx12 (emb_inj h).symm) (emb_ne_u0 x2),
              liftPerm_emb, hqv.1.2.1 x2 hx2]
          · rw [perm_mul_swap_apply_of_ne (emb_ne_u1 x1).symm (u0_ne_u1 m).symm, liftPerm_u1]
        · by_cases hj0 : j = u0 m
          · subst hj0
            rw [perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv.1.2.1 x1 hx1])]
            exact emb_ne_u0 x1
          · have hj1 : j ≠ u1 m := fun h => hj (by simp [X', h])
            have hjlt : j.val < 2 * m := by
              have := j.isLt
              have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
              have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
              omega
            have heq : j = emb ⟨j.val, hjlt⟩ := by ext; rfl
            rw [heq]
            let i : Fin (2 * m) := ⟨j.val, hjlt⟩
            by_cases hi1 : i = x1
            · change q' (emb i) ≠ emb i
              rw [hi1, perm_mul_swap_apply_left (liftPerm_u0 q)]
              exact (emb_ne_u0 x1).symm
            · have hi2 : i ≠ x2 := fun h => hj (by rw [heq]; change emb i ∈ X'; rw [h]; simp [X'])
              have hiX : i ∉ X := fun hi => by
                rcases eq_twoMin_or_twoMax X hXc hi with h | h <;> [exact hi1 h; exact hi2 h]
              change q' (emb i) ≠ emb i
              rw [hq'other i hiX]
              intro hemb
              exact hqv.1.2.2 i hiX (emb_inj hemb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXc', isValidLin_of_bounded hpi hXc'.le (fun t ht => ?_)⟩
      by_cases ht2 : t ≤ 2 * m
      · rw [crossOf_lift_le X q X' q' (fun i hi => by
          rcases hi with hmem | hge
          · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h2 | h1
            · rw [emb_inj h2]; exact hx2
            · exact False.elim (emb_ne_u1 i h1)
          · by_cases hiX : i ∈ X
            · exact hiX
            · rw [hq'other i hiX] at hge
              have hlt := (q i).isLt
              simp only [emb] at hge
              omega) (fun i hi => by
          rcases eq_twoMin_or_twoMax X hXc hi with h | h
          · right; rw [h, perm_mul_swap_apply_left (liftPerm_u0 q)]; simp [u0]
          · left; rw [h]; simp [X', x2]) hq'other ht2]
        exact hqv.2 t
      · have hteq : t = 2 * m + 1 := by omega
        rw [hteq]
        exact crossOf_odd_u1_le hpi.1 (by simp [X']) (hpi.2.1 (u1 m) (by simp [X'])) hXc'⟩
  | Sum.inr (Sum.inr ⟨⟨X, q⟩, hp⟩) =>
    have hp' := (Finset.mem_filter.mp hp).2
    have hXc := hp'.1
    have hqv := hp'.2
    let x1 := twoMin X hXc
    let x2 := twoMax X hXc
    have hx1 : x1 ∈ X := twoMin_mem X hXc
    have hx2 : x2 ∈ X := twoMax_mem X hXc
    have hx12 : x1 ≠ x2 := (twoMin_lt_twoMax X hXc).ne
    let X' : Finset (Fin (2 * (m + 1))) := {emb x1, u1 m}
    let q' := liftPerm q * Equiv.swap (emb x2) (u0 m)
    ⟨(X', q'), by
      have hXc' : X'.card = 2 := Finset.card_pair (emb_ne_u1 x1)
      have hq'invol : ∀ j, q' (q' j) = j :=
        perm_mul_swap_invol (liftPerm_invol hqv.1.1) (by rw [liftPerm_emb, hqv.1.2.1 x2 hx2]) (liftPerm_u0 q)
      have hq'other : ∀ i : Fin (2 * m), i ∉ X → q' (emb i) = emb (q i) := by
        intro i hiX
        have hix2 : i ≠ x2 := fun h => hiX (h ▸ hx2)
        rw [perm_mul_swap_apply_of_ne (fun h => hix2 (emb_inj h)) (emb_ne_u0 i), liftPerm_emb]
      have hpi : IsPartialInv X' q' := by
        refine ⟨hq'invol, fun j hj => ?_, fun j hj => ?_⟩
        · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · rw [perm_mul_swap_apply_of_ne (fun h => hx12 (emb_inj h)) (emb_ne_u0 x1),
              liftPerm_emb, hqv.1.2.1 x1 hx1]
          · rw [perm_mul_swap_apply_of_ne (emb_ne_u1 x2).symm (u0_ne_u1 m).symm, liftPerm_u1]
        · by_cases hj0 : j = u0 m
          · subst hj0
            rw [perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv.1.2.1 x2 hx2])]
            exact emb_ne_u0 x2
          · have hj1 : j ≠ u1 m := fun h => hj (by simp [X', h])
            have hjlt : j.val < 2 * m := by
              have := j.isLt
              have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
              have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
              omega
            have heq : j = emb ⟨j.val, hjlt⟩ := by ext; rfl
            rw [heq]
            let i : Fin (2 * m) := ⟨j.val, hjlt⟩
            by_cases hi2 : i = x2
            · change q' (emb i) ≠ emb i
              rw [hi2, perm_mul_swap_apply_left (liftPerm_u0 q)]
              exact (emb_ne_u0 x2).symm
            · have hi1 : i ≠ x1 := fun h => hj (by rw [heq]; change emb i ∈ X'; rw [h]; simp [X'])
              have hiX : i ∉ X := fun hi => by
                rcases eq_twoMin_or_twoMax X hXc hi with h | h <;> [exact hi1 h; exact hi2 h]
              change q' (emb i) ≠ emb i
              rw [hq'other i hiX]
              intro hemb
              exact hqv.1.2.2 i hiX (emb_inj hemb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXc', isValidLin_of_bounded hpi hXc'.le (fun t ht => ?_)⟩
      by_cases ht2 : t ≤ 2 * m
      · rw [crossOf_lift_le X q X' q' (fun i hi => by
          rcases hi with hmem | hge
          · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h1
            · rw [emb_inj h1]; exact hx1
            · exact False.elim (emb_ne_u1 i h1)
          · by_cases hiX : i ∈ X
            · exact hiX
            · rw [hq'other i hiX] at hge
              have hlt := (q i).isLt
              simp only [emb] at hge
              omega) (fun i hi => by
          rcases eq_twoMin_or_twoMax X hXc hi with h | h
          · left; rw [h]; simp [X', x1]
          · right; rw [h, perm_mul_swap_apply_left (liftPerm_u0 q)]; simp [u0]) hq'other ht2]
        exact hqv.2 t
      · have hteq : t = 2 * m + 1 := by omega
        rw [hteq]
        exact crossOf_odd_u1_le hpi.1 (by simp [X']) (hpi.2.1 (u1 m) (by simp [X'])) hXc'⟩

lemma lin2Fwd_inl_val {m : ℕ} (q : {q // q ∈ Lin0 m}) :
    (lin2Fwd (Sum.inl q)).1 = ({u0 m, u1 m}, liftPerm q.1) := rfl

lemma lin2Fwd_inr_inl_val {m : ℕ} (p : {p // p ∈ Lin2 m}) :
    (lin2Fwd (Sum.inr (Sum.inl p))).1 =
      ({emb (twoMax p.1.1 (Finset.mem_filter.mp p.2).2.1), u1 m},
        liftPerm p.1.2 * Equiv.swap (emb (twoMin p.1.1 (Finset.mem_filter.mp p.2).2.1)) (u0 m)) := rfl

lemma lin2Fwd_inr_inr_val {m : ℕ} (p : {p // p ∈ Lin2 m}) :
    (lin2Fwd (Sum.inr (Sum.inr p))).1 =
      ({emb (twoMin p.1.1 (Finset.mem_filter.mp p.2).2.1), u1 m},
        liftPerm p.1.2 * Equiv.swap (emb (twoMax p.1.1 (Finset.mem_filter.mp p.2).2.1)) (u0 m)) := rfl

lemma lin2Bwd_pos_fix {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∈ s.1.1) :
    ∀ j : Fin (2 * (m + 1)), 2 * m ≤ j.val → s.1.2 j = j := by
  have hs' := (Finset.mem_filter.mp s.2).2
  have hqv := hs'.2
  have hu1 : u1 m ∈ s.1.1 := lin2_u1_mem hs'.1 hqv
  intro j hj
  have hj_cases : j = u0 m ∨ j = u1 m := by
    have := j.isLt
    by_cases hj0 : j.val = 2 * m
    · exact Or.inl (Fin.ext hj0)
    · exact Or.inr (Fin.ext (by simp [u1]; omega))
  rcases hj_cases with rfl | rfl <;> [exact hqv.1.2.1 _ hu0; exact hqv.1.2.1 _ hu1]

lemma lin2Bwd_pos_mem {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∈ s.1.1) :
    restPerm s.1.2 (lin2Bwd_pos_fix s hu0) ∈ Lin0 m := by
  have hs' := (Finset.mem_filter.mp s.2).2
  have hXc' := hs'.1
  have hqv := hs'.2
  have hu1 : u1 m ∈ s.1.1 := lin2_u1_mem hXc' hqv
  let q := restPerm s.1.2 (lin2Bwd_pos_fix s hu0)
  have hX'eq : s.1.1 = {u0 m, u1 m} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      rcases eq_twoMin_or_twoMax s.1.1 hXc' hz with h | h <;>
        rcases eq_twoMin_or_twoMax s.1.1 hXc' hu0 with h0 | h0 <;>
        rcases eq_twoMin_or_twoMax s.1.1 hXc' hu1 with h1 | h1
      all_goals try (exfalso; exact u0_ne_u1 m (h0.trans h1.symm))
      all_goals try exact Or.inl (h.trans h0.symm)
      all_goals exact Or.inr (h.trans h1.symm)
    · rintro (rfl | rfl) <;> assumption
  have hpi : IsPartialInv ∅ q := by
    refine ⟨fun i => ?_, fun _ h => False.elim (Finset.notMem_empty _ h), fun i _ => ?_⟩
    · apply emb_inj
      rw [emb_restPerm, emb_restPerm, hqv.1.1]
    · intro heq
      have hemb := congrArg emb heq
      rw [emb_restPerm] at hemb
      have hnot : emb i ∉ s.1.1 := by
        rw [hX'eq]
        simp [emb_ne_u0 i, emb_ne_u1 i]
      exact hqv.1.2.2 (emb i) hnot hemb
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpi, fun t => ?_⟩
  rw [Prefix_min m t]
  have hle : min t (2 * m) ≤ 2 * m := min_le_right _ _
  have hcard := crossOf_lift_le ∅ q s.1.1 s.1.2 (fun i hi => by
    rcases hi with hmem | hge
    · rw [hX'eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h0 | h1 <;> [exact False.elim (emb_ne_u0 i h0); exact False.elim (emb_ne_u1 i h1)]
    · rw [← emb_restPerm s.1.2 (lin2Bwd_pos_fix s hu0) i] at hge
      have hlt := (q i).isLt
      simp only [emb] at hge
      omega) (fun _ hi => False.elim (Finset.notMem_empty _ hi)) (fun i _ => (emb_restPerm s.1.2 (lin2Bwd_pos_fix s hu0) i).symm) hle
  rw [← hcard]
  exact hqv.2 (min t (2 * m))

def lin2Bwd_z' {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) : Fin (2 * (m + 1)) :=
  let hXc' := (Finset.mem_filter.mp s.2).2.1
  if twoMin s.1.1 hXc' = u1 m then twoMax s.1.1 hXc' else twoMin s.1.1 hXc'

lemma lin2Bwd_z'_mem {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) : lin2Bwd_z' s ∈ s.1.1 := by
  have hXc' := (Finset.mem_filter.mp s.2).2.1
  dsimp only [lin2Bwd_z']
  split_ifs <;> [exact twoMax_mem s.1.1 hXc'; exact twoMin_mem s.1.1 hXc']

lemma lin2Bwd_z'_ne1 {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) : lin2Bwd_z' s ≠ u1 m := by
  have hXc' := (Finset.mem_filter.mp s.2).2.1
  dsimp only [lin2Bwd_z']
  split_ifs with h
  · exact fun h1 => (twoMin_lt_twoMax s.1.1 hXc').ne (h.trans h1.symm)
  · exact h

lemma lin2Bwd_z'_lt {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1) :
    (lin2Bwd_z' s).val < 2 * m := by
  have hz'ne0 : lin2Bwd_z' s ≠ u0 m := fun h => hu0 (h ▸ lin2Bwd_z'_mem s)
  have hz'ne1 := lin2Bwd_z'_ne1 s
  have := (lin2Bwd_z' s).isLt
  have h0 : (lin2Bwd_z' s).val ≠ 2 * m := fun h => hz'ne0 (Fin.ext h)
  have h1 : (lin2Bwd_z' s).val ≠ 2 * m + 1 := fun h => hz'ne1 (Fin.ext h)
  omega

def lin2Bwd_z {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1) : Fin (2 * m) :=
  ⟨(lin2Bwd_z' s).val, lin2Bwd_z'_lt s hu0⟩

lemma emb_lin2Bwd_z {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1) :
    emb (lin2Bwd_z s hu0) = lin2Bwd_z' s := by ext; rfl

lemma lin2Bwd_a_lt {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1) :
    (s.1.2 (u0 m)).val < 2 * m := by
  have hs' := (Finset.mem_filter.mp s.2).2
  have hqv := hs'.2
  have hu1 := lin2_u1_mem hs'.1 hqv
  have h0ne0 : s.1.2 (u0 m) ≠ u0 m := hqv.1.2.2 (u0 m) hu0
  have h0notin : s.1.2 (u0 m) ∉ s.1.1 := IsPartialInv_mem_compl hqv.1 hu0
  have h0ne1 : s.1.2 (u0 m) ≠ u1 m := fun h => h0notin (h ▸ hu1)
  have := (s.1.2 (u0 m)).isLt
  have h0 : (s.1.2 (u0 m)).val ≠ 2 * m := fun h => h0ne0 (Fin.ext h)
  have h1 : (s.1.2 (u0 m)).val ≠ 2 * m + 1 := fun h => h0ne1 (Fin.ext h)
  omega

def lin2Bwd_a {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1) : Fin (2 * m) :=
  ⟨(s.1.2 (u0 m)).val, lin2Bwd_a_lt s hu0⟩

lemma emb_lin2Bwd_a {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1) :
    emb (lin2Bwd_a s hu0) = s.1.2 (u0 m) := by ext; rfl

lemma lin2Bwd_az_ne {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1) :
    lin2Bwd_a s hu0 ≠ lin2Bwd_z s hu0 := by
  have hqv := (Finset.mem_filter.mp s.2).2.2
  have h0notin : s.1.2 (u0 m) ∉ s.1.1 := IsPartialInv_mem_compl hqv.1 hu0
  intro h
  have h' := congrArg emb h
  rw [emb_lin2Bwd_a, emb_lin2Bwd_z] at h'
  exact h0notin (h' ▸ lin2Bwd_z'_mem s)

def lin2Bwd_q0 {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1) :
    Equiv.Perm (Fin (2 * (m + 1))) :=
  s.1.2 * Equiv.swap (emb (lin2Bwd_a s hu0)) (u0 m)

lemma lin2Bwd_neg_fix {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1) :
    ∀ j : Fin (2 * (m + 1)), 2 * m ≤ j.val → lin2Bwd_q0 s hu0 j = j := by
  have hs' := (Finset.mem_filter.mp s.2).2
  have hqv := hs'.2
  have hu1 := lin2_u1_mem hs'.1 hqv
  intro j hj
  have hj_cases : j = u0 m ∨ j = u1 m := by
    have := j.isLt
    by_cases hj0 : j.val = 2 * m
    · exact Or.inl (Fin.ext hj0)
    · exact Or.inr (Fin.ext (by simp [u1]; omega))
  rcases hj_cases with rfl | rfl
  · simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_right, emb_lin2Bwd_a, hqv.1.1]
  · simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (emb_ne_u1 _).symm (u0_ne_u1 m).symm, hqv.1.2.1 _ hu1]

def lin2Bwd_q {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1) :
    Equiv.Perm (Fin (2 * m)) :=
  restPerm (lin2Bwd_q0 s hu0) (lin2Bwd_neg_fix s hu0)

lemma emb_lin2Bwd_q {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1)
    (i : Fin (2 * m)) : emb (lin2Bwd_q s hu0 i) = lin2Bwd_q0 s hu0 (emb i) :=
  emb_restPerm _ _ i

lemma lin2Bwd_neg_mem {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) (hu0 : u0 m ∉ s.1.1) :
    ({lin2Bwd_a s hu0, lin2Bwd_z s hu0}, lin2Bwd_q s hu0) ∈ Lin2 m := by
  have hs' := (Finset.mem_filter.mp s.2).2
  have hXc' := hs'.1
  have hqv := hs'.2
  have hq'invol := hqv.1.1
  have hu1 := lin2_u1_mem hXc' hqv
  let a := lin2Bwd_a s hu0
  let z := lin2Bwd_z s hu0
  have ha_emb : emb a = s.1.2 (u0 m) := emb_lin2Bwd_a s hu0
  have hz_emb : emb z = lin2Bwd_z' s := emb_lin2Bwd_z s hu0
  have haz : a ≠ z := lin2Bwd_az_ne s hu0
  let X : Finset (Fin (2 * m)) := {a, z}
  have hXc : X.card = 2 := Finset.card_pair haz
  let q := lin2Bwd_q s hu0
  have hX'eq : s.1.1 = {emb z, u1 m} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      rcases eq_twoMin_or_twoMax s.1.1 hXc' hw with h | h
      · dsimp only [lin2Bwd_z'] at hz_emb
        split_ifs at hz_emb with hmin
        · rw [h, hmin]; exact Or.inr rfl
        · rw [← hz_emb] at h; exact Or.inl h
      · dsimp only [lin2Bwd_z'] at hz_emb
        split_ifs at hz_emb with hmin
        · rw [← hz_emb] at h; exact Or.inl h
        · rcases eq_twoMin_or_twoMax s.1.1 hXc' hu1 with h1 | h1
          · exact False.elim (hmin h1.symm)
          · exact Or.inr (h.trans h1.symm)
    · rintro (rfl | rfl)
      · rw [hz_emb]; exact lin2Bwd_z'_mem s
      · exact hu1
  have hq0_other : ∀ i : Fin (2 * m), i ∉ X → lin2Bwd_q0 s hu0 (emb i) = s.1.2 (emb i) := by
    intro i hiX
    have hia : i ≠ a := fun h => hiX (by simp [X, h])
    simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hia (emb_inj h)) (emb_ne_u0 i)]
  have hq_other : ∀ i : Fin (2 * m), i ∉ X → s.1.2 (emb i) = emb (q i) := by
    intro i hiX
    dsimp only [q]; rw [emb_lin2Bwd_q, hq0_other i hiX]
  have hpi : IsPartialInv X q := by
    refine ⟨fun i => ?_, fun i hiX => ?_, fun i hiX => ?_⟩
    · apply emb_inj
      rw [emb_lin2Bwd_q, emb_lin2Bwd_q]
      by_cases hiX : i ∈ X
      · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hiX
        rcases hiX with rfl | rfl
        · have hqa : lin2Bwd_q0 s hu0 (emb a) = emb a := by
            simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_left, ← ha_emb]
          rw [hqa, hqa]
        · have hze : emb z ∈ s.1.1 := by rw [hz_emb]; exact lin2Bwd_z'_mem s
          have hqz : lin2Bwd_q0 s hu0 (emb z) = emb z := by
            simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne (fun h => haz.symm (emb_inj h)) (emb_ne_u0 z),
              hqv.1.2.1 _ hze]
          rw [hqz, hqz]
      · have hqi : s.1.2 (emb i) = emb (q i) := hq_other i hiX
        have hq_notin : q i ∉ X := by
          intro hqX
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hqX
          rcases hqX with hqa | hqz
          · have := congrArg s.1.2 (hqa ▸ hqi.symm)
            rw [hq'invol, ha_emb, hq'invol] at this
            exact emb_ne_u0 i this.symm
          · have hze : emb z ∈ s.1.1 := by rw [hz_emb]; exact lin2Bwd_z'_mem s
            have := congrArg s.1.2 (hqz ▸ hqi.symm)
            rw [hq'invol, hqv.1.2.1 _ hze] at this
            have hin : emb i ∈ s.1.1 := this ▸ hze
            rw [hX'eq] at hin
            simp only [Finset.mem_insert, Finset.mem_singleton] at hin
            rcases hin with hiz | hi1
            · exact hiX (by simp [X, emb_inj hiz])
            · exact emb_ne_u1 i hi1
        rw [hq0_other i hiX, hqi, hq0_other (q i) hq_notin, ← hqi, hq'invol]
    · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hiX
      apply emb_inj
      rw [emb_lin2Bwd_q]
      rcases hiX with rfl | rfl
      · simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_left, ← ha_emb]
      · simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
        have hze : emb z ∈ s.1.1 := by rw [hz_emb]; exact lin2Bwd_z'_mem s
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => haz.symm (emb_inj h)) (emb_ne_u0 z),
          hqv.1.2.1 _ hze]
    · intro heq
      have hemb := congrArg emb heq
      rw [← hq_other i hiX] at hemb
      have hin : emb i ∉ s.1.1 := by
        rw [hX'eq]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => hiX (by simp [X, emb_inj h]), emb_ne_u1 i⟩
      exact hqv.1.2.2 (emb i) hin hemb
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXc, hpi, fun t => ?_⟩
  rw [Prefix_min m t]
  have hle : min t (2 * m) ≤ 2 * m := min_le_right _ _
  have hcard := crossOf_lift_le X q s.1.1 s.1.2 (fun i hi => by
    rcases hi with hmem | hge
    · rw [hX'eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hiz | hi1
      · rw [emb_inj hiz]; simp [X]
      · exact False.elim (emb_ne_u1 i hi1)
    · by_cases hiX : i ∈ X
      · exact hiX
      · rw [hq_other i hiX] at hge
        have hlt := (q i).isLt
        simp only [emb] at hge
        omega) (fun i hi => by
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · right; rw [ha_emb, hq'invol]; simp [u0]
    · left; rw [hz_emb]; exact lin2Bwd_z'_mem s) hq_other hle
  rw [← hcard]
  exact hqv.2 (min t (2 * m))

def lin2Bwd {m : ℕ} (s : {p' // p' ∈ Lin2 (m + 1)}) :
    {q // q ∈ Lin0 m} ⊕ {p // p ∈ Lin2 m} ⊕ {p // p ∈ Lin2 m} :=
  if hu0 : u0 m ∈ s.1.1 then
    Sum.inl ⟨restPerm s.1.2 (lin2Bwd_pos_fix s hu0), lin2Bwd_pos_mem s hu0⟩
  else
    if lin2Bwd_a s hu0 < lin2Bwd_z s hu0 then
      Sum.inr (Sum.inl ⟨({lin2Bwd_a s hu0, lin2Bwd_z s hu0}, lin2Bwd_q s hu0),
        lin2Bwd_neg_mem s hu0⟩)
    else
      Sum.inr (Sum.inr ⟨({lin2Bwd_a s hu0, lin2Bwd_z s hu0}, lin2Bwd_q s hu0),
        lin2Bwd_neg_mem s hu0⟩)

lemma lin2_left_inv {m : ℕ} : Function.LeftInverse (@lin2Bwd m) (@lin2Fwd m) := by
  intro s
  rcases s with ⟨q, hq⟩ | ⟨⟨⟨X, q⟩, hp⟩ | ⟨⟨X, q⟩, hp⟩⟩
  · have hu0 : u0 m ∈ (lin2Fwd (Sum.inl ⟨q, hq⟩)).1.1 := by
      rw [lin2Fwd_inl_val]; simp
    unfold lin2Bwd
    rw [dite_pos' hu0]
    congr 1
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply emb_inj
    rw [emb_restPerm, lin2Fwd_inl_val]
    exact liftPerm_emb q i
  · have hp' := (Finset.mem_filter.mp hp).2
    have hXc := hp'.1
    have hqv := hp'.2
    let x1 := twoMin X hXc
    let x2 := twoMax X hXc
    have hx1 : x1 ∈ X := twoMin_mem X hXc
    have hx2 : x2 ∈ X := twoMax_mem X hXc
    have hx12 : x1 < x2 := twoMin_lt_twoMax X hXc
    let s' := lin2Fwd (Sum.inr (Sum.inl ⟨⟨X, q⟩, hp⟩))
    have hs1 : s'.1.1 = {emb x2, u1 m} := by
      dsimp only [s']; exact congrArg Prod.fst (lin2Fwd_inr_inl_val ⟨⟨X, q⟩, hp⟩)
    have hu0 : u0 m ∉ s'.1.1 := by
      rw [hs1]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact not_or.mpr ⟨(emb_ne_u0 x2).symm, u0_ne_u1 m⟩
    have hmin_eq : twoMin ({emb x2, u1 m} : Finset (Fin (2 * (m + 1))))
        (Finset.card_pair (emb_ne_u1 x2)) = emb x2 := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp)
      · exact (Finset.le_min'_iff _ _).mpr (fun y hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> [exact le_rfl; exact (emb_lt_u1 x2).le])
    have h0_eq : s'.1.2 (u0 m) = emb x1 := by
      dsimp only [s']; rw [lin2Fwd_inr_inl_val]
      exact perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv.1.2.1 x1 hx1])
    have hz'_eq : lin2Bwd_z' s' = emb x2 := by
      dsimp only [lin2Bwd_z']
      have hmin' : twoMin s'.1.1 (Finset.mem_filter.mp s'.2).2.1 = emb x2 :=
        (twoMin_congr hs1 _ _).trans hmin_eq
      rw [hmin', if_neg (emb_ne_u1 x2)]
    have hz_eq : lin2Bwd_z s' hu0 = x2 := emb_inj (by rw [emb_lin2Bwd_z, hz'_eq])
    have ha_eq : lin2Bwd_a s' hu0 = x1 := emb_inj (by rw [emb_lin2Bwd_a, h0_eq])
    change lin2Bwd s' = _
    unfold lin2Bwd
    rw [dite_neg' hu0, if_pos (by rw [ha_eq, hz_eq]; exact hx12)]
    refine congrArg Sum.inr (congrArg Sum.inl (Subtype.ext ?_))
    ext1
    · dsimp only
      rw [ha_eq, hz_eq]
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hw => hw.elim (fun h => h ▸ hx1) (fun h => h ▸ hx2), fun hw => eq_twoMin_or_twoMax X hXc hw⟩
    · dsimp only
      apply Equiv.ext
      intro i
      apply emb_inj
      rw [emb_lin2Bwd_q]
      simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
      rw [ha_eq]
      dsimp only [s']
      rw [lin2Fwd_inr_inl_val]
      simp only [Equiv.Perm.mul_apply]
      change liftPerm q (Equiv.swap (emb x1) (u0 m) (Equiv.swap (emb x1) (u0 m) (emb i))) = emb (q i)
      simp [liftPerm_emb]
  · have hp' := (Finset.mem_filter.mp hp).2
    have hXc := hp'.1
    have hqv := hp'.2
    let x1 := twoMin X hXc
    let x2 := twoMax X hXc
    have hx1 : x1 ∈ X := twoMin_mem X hXc
    have hx2 : x2 ∈ X := twoMax_mem X hXc
    have hx12 : x1 < x2 := twoMin_lt_twoMax X hXc
    let s' := lin2Fwd (Sum.inr (Sum.inr ⟨⟨X, q⟩, hp⟩))
    have hs1 : s'.1.1 = {emb x1, u1 m} := by
      dsimp only [s']; exact congrArg Prod.fst (lin2Fwd_inr_inr_val ⟨⟨X, q⟩, hp⟩)
    have hu0 : u0 m ∉ s'.1.1 := by
      rw [hs1]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact not_or.mpr ⟨(emb_ne_u0 x1).symm, u0_ne_u1 m⟩
    have hmin_eq : twoMin ({emb x1, u1 m} : Finset (Fin (2 * (m + 1))))
        (Finset.card_pair (emb_ne_u1 x1)) = emb x1 := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (by simp)
      · exact (Finset.le_min'_iff _ _).mpr (fun y hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> [exact le_rfl; exact (emb_lt_u1 x1).le])
    have h0_eq : s'.1.2 (u0 m) = emb x2 := by
      dsimp only [s']; rw [lin2Fwd_inr_inr_val]
      exact perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv.1.2.1 x2 hx2])
    have hz'_eq : lin2Bwd_z' s' = emb x1 := by
      dsimp only [lin2Bwd_z']
      have hmin' : twoMin s'.1.1 (Finset.mem_filter.mp s'.2).2.1 = emb x1 :=
        (twoMin_congr hs1 _ _).trans hmin_eq
      rw [hmin', if_neg (emb_ne_u1 x1)]
    have hz_eq : lin2Bwd_z s' hu0 = x1 := emb_inj (by rw [emb_lin2Bwd_z, hz'_eq])
    have ha_eq : lin2Bwd_a s' hu0 = x2 := emb_inj (by rw [emb_lin2Bwd_a, h0_eq])
    change lin2Bwd s' = _
    unfold lin2Bwd
    rw [dite_neg' hu0, if_neg (by rw [ha_eq, hz_eq]; exact not_lt.mpr hx12.le)]
    refine congrArg Sum.inr (congrArg Sum.inr (Subtype.ext ?_))
    ext1
    · dsimp only
      rw [ha_eq, hz_eq]
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hw => hw.elim (fun h => h ▸ hx2) (fun h => h ▸ hx1), fun hw => (eq_twoMin_or_twoMax X hXc hw).symm⟩
    · dsimp only
      apply Equiv.ext
      intro i
      apply emb_inj
      rw [emb_lin2Bwd_q]
      simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
      rw [ha_eq]
      dsimp only [s']
      rw [lin2Fwd_inr_inr_val]
      simp only [Equiv.Perm.mul_apply]
      change liftPerm q (Equiv.swap (emb x2) (u0 m) (Equiv.swap (emb x2) (u0 m) (emb i))) = emb (q i)
      simp [liftPerm_emb]

lemma lin2_right_inv {m : ℕ} : Function.RightInverse (@lin2Bwd m) (@lin2Fwd m) := by
  intro ⟨⟨X', q'⟩, hp'⟩
  have hs' := (Finset.mem_filter.mp hp').2
  have hXc' : X'.card = 2 := hs'.1
  have hqv : IsValidLin (m + 1) X' q' := hs'.2
  have hq'invol : ∀ j, q' (q' j) = j := hqv.1.1
  have hu1 : u1 m ∈ X' := lin2_u1_mem hXc' hqv
  by_cases hu0 : u0 m ∈ X'
  · unfold lin2Bwd
    rw [dite_pos' hu0]
    have hX'eq : X' = {u0 m, u1 m} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        rcases eq_twoMin_or_twoMax X' hXc' hz with h | h <;>
          rcases eq_twoMin_or_twoMax X' hXc' hu0 with h0 | h0 <;>
          rcases eq_twoMin_or_twoMax X' hXc' hu1 with h1 | h1
        all_goals try (exfalso; exact u0_ne_u1 m (h0.trans h1.symm))
        all_goals try exact Or.inl (h.trans h0.symm)
        all_goals exact Or.inr (h.trans h1.symm)
      · rintro (rfl | rfl) <;> assumption
    apply Subtype.ext
    rw [lin2Fwd_inl_val]
    ext1
    · exact hX'eq.symm
    · apply Equiv.ext
      intro j
      by_cases hj0 : j = u0 m
      · subst hj0; rw [liftPerm_u0]; change u0 m = q' (u0 m); exact (hqv.1.2.1 _ hu0).symm
      · by_cases hj1 : j = u1 m
        · subst hj1; rw [liftPerm_u1]; change u1 m = q' (u1 m); exact (hqv.1.2.1 _ hu1).symm
        · have hjlt : j.val < 2 * m := by
            have := j.isLt
            have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
            have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
            omega
          obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), j = emb i := ⟨⟨j.val, hjlt⟩, by ext; rfl⟩
          rw [liftPerm_emb, emb_restPerm]
  · unfold lin2Bwd
    rw [dite_neg' hu0]
    let s : {p' // p' ∈ Lin2 (m + 1)} := ⟨(X', q'), hp'⟩
    let z := lin2Bwd_z s hu0
    let a := lin2Bwd_a s hu0
    have hz_emb : emb z = lin2Bwd_z' s := emb_lin2Bwd_z s hu0
    have ha_emb : emb a = q' (u0 m) := emb_lin2Bwd_a s hu0
    have haz : a ≠ z := lin2Bwd_az_ne s hu0
    let X : Finset (Fin (2 * m)) := {a, z}
    have hXc : X.card = 2 := Finset.card_pair haz
    have hX'eq : X' = {emb z, u1 m} := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        rcases eq_twoMin_or_twoMax X' hXc' hw with h1 | h1
        · dsimp only [lin2Bwd_z', s] at hz_emb
          split_ifs at hz_emb with hmin'
          · rw [h1, hmin']; exact Or.inr rfl
          · rw [← hz_emb] at h1; exact Or.inl h1
        · dsimp only [lin2Bwd_z', s] at hz_emb
          split_ifs at hz_emb with hmin'
          · rw [← hz_emb] at h1; exact Or.inl h1
          · rcases eq_twoMin_or_twoMax X' hXc' hu1 with h2 | h2
            · exact False.elim (hmin' h2.symm)
            · exact Or.inr (h1.trans h2.symm)
      · rintro (rfl | rfl)
        · rw [hz_emb]; exact lin2Bwd_z'_mem s
        · exact hu1
    by_cases hlt : a < z
    · rw [if_pos hlt]
      have hmin : twoMin X hXc = a := by
        apply le_antisymm
        · exact Finset.min'_le X a (by simp [X])
        · exact (Finset.le_min'_iff X _).mpr (fun y hy => by
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> [exact le_rfl; exact hlt.le])
      have hmax : twoMax X hXc = z := by
        apply le_antisymm
        · exact (Finset.max'_le_iff X _).mpr (fun y hy => by
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> [exact hlt.le; exact le_rfl])
        · exact Finset.le_max' X z (by simp [X])
      apply Subtype.ext
      rw [lin2Fwd_inr_inl_val, hmax, hmin]
      ext1
      · exact hX'eq.symm
      · apply Equiv.ext
        intro j
        by_cases hj0 : j = u0 m
        · subst hj0
          dsimp only
          rw [perm_mul_swap_apply_right (by
            rw [liftPerm_emb, emb_lin2Bwd_q]
            simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_left, ← ha_emb]), ha_emb]
        · by_cases hj1 : j = u1 m
          · subst hj1
            dsimp only
            rw [perm_mul_swap_apply_of_ne (emb_ne_u1 a).symm (u0_ne_u1 m).symm, liftPerm_u1]
            change u1 m = q' (u1 m)
            exact (hqv.1.2.1 _ hu1).symm
          · have hjlt : j.val < 2 * m := by
              have := j.isLt
              have h0 : j.val ≠ 2 * m := fun h0 => hj0 (Fin.ext h0)
              have h1 : j.val ≠ 2 * m + 1 := fun h1 => hj1 (Fin.ext h1)
              omega
            obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), j = emb i := ⟨⟨j.val, hjlt⟩, by ext; rfl⟩
            dsimp only
            by_cases hia : i = a
            · subst hia
              rw [perm_mul_swap_apply_left (liftPerm_u0 _), ha_emb, hq'invol]
            · rw [perm_mul_swap_apply_of_ne (fun h1 => hia (emb_inj h1)) (emb_ne_u0 i),
                liftPerm_emb, emb_lin2Bwd_q]
              simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
              rw [Equiv.swap_apply_of_ne_of_ne (fun h1 => hia (emb_inj h1)) (emb_ne_u0 i)]
    · rw [if_neg hlt]
      have hza : z < a := lt_of_le_of_ne (not_lt.mp hlt) haz.symm
      have hmin : twoMin X hXc = z := by
        apply le_antisymm
        · exact Finset.min'_le X z (by simp [X])
        · exact (Finset.le_min'_iff X _).mpr (fun y hy => by
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> [exact hza.le; exact le_rfl])
      have hmax : twoMax X hXc = a := by
        apply le_antisymm
        · exact (Finset.max'_le_iff X _).mpr (fun y hy => by
            simp only [X, Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> [exact le_rfl; exact hza.le])
        · exact Finset.le_max' X a (by simp [X])
      apply Subtype.ext
      rw [lin2Fwd_inr_inr_val, hmin, hmax]
      ext1
      · exact hX'eq.symm
      · apply Equiv.ext
        intro j
        by_cases hj0 : j = u0 m
        · subst hj0
          dsimp only
          rw [perm_mul_swap_apply_right (by
            rw [liftPerm_emb, emb_lin2Bwd_q]
            simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_left, ← ha_emb]), ha_emb]
        · by_cases hj1 : j = u1 m
          · subst hj1
            dsimp only
            rw [perm_mul_swap_apply_of_ne (emb_ne_u1 a).symm (u0_ne_u1 m).symm, liftPerm_u1]
            change u1 m = q' (u1 m)
            exact (hqv.1.2.1 _ hu1).symm
          · have hjlt : j.val < 2 * m := by
              have := j.isLt
              have h0 : j.val ≠ 2 * m := fun h0 => hj0 (Fin.ext h0)
              have h1 : j.val ≠ 2 * m + 1 := fun h1 => hj1 (Fin.ext h1)
              omega
            obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), j = emb i := ⟨⟨j.val, hjlt⟩, by ext; rfl⟩
            dsimp only
            by_cases hia : i = a
            · subst hia
              rw [perm_mul_swap_apply_left (liftPerm_u0 _), ha_emb, hq'invol]
            · rw [perm_mul_swap_apply_of_ne (fun h1 => hia (emb_inj h1)) (emb_ne_u0 i),
                liftPerm_emb, emb_lin2Bwd_q]
              simp only [lin2Bwd_q0, Equiv.Perm.mul_apply]
              rw [Equiv.swap_apply_of_ne_of_ne (fun h1 => hia (emb_inj h1)) (emb_ne_u0 i)]

lemma card_lin2_succ (m : ℕ) :
    (Lin2 (m + 1)).card = (Lin0 m).card + 2 * (Lin2 m).card := by
  have he : ({q // q ∈ Lin0 m} ⊕ {p // p ∈ Lin2 m} ⊕ {p // p ∈ Lin2 m}) ≃
      {p' // p' ∈ Lin2 (m + 1)} :=
    ⟨lin2Fwd, lin2Bwd, lin2_left_inv, lin2_right_inv⟩
  have hcard := Fintype.card_congr he
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  omega

lemma card_lin_base : (Lin0 1).card = 1 ∧ (Lin2 1).card = 1 := by
  constructor
  · have hEq : Lin0 1 = {Equiv.swap (0 : Fin 2) 1} := by
      ext q
      simp only [Lin0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hq
        have h0ne : q 0 ≠ 0 := hq.1.2.2 0 (Finset.notMem_empty _)
        have h1ne : q 1 ≠ 1 := hq.1.2.2 1 (Finset.notMem_empty _)
        have h0 : q 0 = 1 := by
          have hlt : (q 0).val < 2 := (q 0).isLt
          have hnz : (q 0).val ≠ 0 := fun h => h0ne (Fin.ext h)
          exact Fin.ext (by change (q 0).val = 1; omega)
        have h1 : q 1 = 0 := by
          have hlt : (q 1).val < 2 := (q 1).isLt
          have hno : (q 1).val ≠ 1 := fun h => h1ne (Fin.ext h)
          exact Fin.ext (by change (q 1).val = 0; omega)
        ext i
        fin_cases i <;> simp [h0, h1]
      · rintro rfl
        refine ⟨⟨fun i => by fin_cases i <;> decide,
          fun _ h => False.elim (Finset.notMem_empty _ h),
          fun i _ => by fin_cases i <;> decide⟩, fun t => ?_⟩
        rw [Prefix_min 1 t]
        have hlt : min t 2 = 0 ∨ min t 2 = 1 ∨ min t 2 = 2 := by omega
        rcases hlt with h | h | h <;> rw [h] <;> decide
    rw [hEq, Finset.card_singleton]
  · have hEq : Lin2 1 = {(Finset.univ, (1 : Equiv.Perm (Fin 2)))} := by
      ext ⟨X, q⟩
      simp only [Lin2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hXc, hqv⟩
        have hXu : X = Finset.univ := Finset.eq_univ_of_card X (by simpa using hXc)
        refine ⟨hXu, ?_⟩
        apply Equiv.ext
        intro i
        exact hqv.1.2.1 i (hXu ▸ Finset.mem_univ i)
      · rintro ⟨rfl, rfl⟩
        refine ⟨by simp, ⟨fun _ => rfl, fun _ _ => rfl, fun _ h => False.elim (h (Finset.mem_univ _))⟩,
          fun t => ?_⟩
        have hsub : crossOf (Finset.univ : Finset (Fin 2)) 1 (Prefix 1 t) ⊆ Finset.univ :=
          Finset.subset_univ _
        exact (Finset.card_le_card hsub).trans (by simp)
    rw [hEq, Finset.card_singleton]

lemma card_lin (m : ℕ) (hm : 1 ≤ m) :
    (Lin0 m).card = 3 ^ (m - 1) ∧ (Lin2 m).card = 3 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using card_lin_base
    | succ k =>
      rcases ih (by omega) with ⟨ih0, ih2⟩
      rw [card_lin0_succ (k + 1), card_lin2_succ (k + 1), ih0, ih2]
      have hp : 3 ^ (k + 1) = 3 ^ k + 2 * 3 ^ k := by ring
      simp only [Nat.add_sub_cancel]
      exact ⟨hp.symm, hp.symm⟩
def C_lin_id (n : ℕ) : Finset (Finset (Fin (2 * n))) :=
  (Finset.range (2 * n + 1)).image (Prefix n)

lemma C_lin_id_isOrderCuts (n : ℕ) : isOrderCuts (C_lin_id n) := by
  refine ⟨1, fun S => ?_⟩
  simp only [C_lin_id, Finset.mem_image, Finset.mem_range, Equiv.Perm.coe_one, id_eq]
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨min t (2 * n), by omega, (Prefix_min n t).symm⟩

lemma covSet_C_lin_id_card (n : ℕ) (hn : 1 ≤ n) :
    (covSet (C_lin_id n)).card = 3 ^ (n - 1) := by
  have hcard : (covSet (C_lin_id n)).card = (Lin0 n).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rw [covSet, Finset.mem_filter] at hp
      rw [Lin0, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨fun i => (p.2 i).1,
        fun _ h => False.elim (Finset.notMem_empty _ h), fun i _ => (p.2 i).2⟩, fun t => ?_⟩
      rw [crossOf_empty, Prefix_min n t]
      exact hp.2 (Prefix n (min t (2 * n))) (Finset.mem_image.mpr ⟨min t (2 * n),
        Finset.mem_range.mpr (by omega), rfl⟩)
    · intro p _ q _ h
      exact Subtype.ext h
    · intro q hq
      rw [Lin0, Finset.mem_filter] at hq
      refine ⟨⟨q, fun i => ⟨hq.2.1.1 i, hq.2.1.2.2 i (Finset.notMem_empty _)⟩⟩, ?_, rfl⟩
      rw [covSet, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun S hS => ?_⟩
      rcases Finset.mem_image.mp hS with ⟨t, _, rfl⟩
      rw [← crossOf_empty]
      exact hq.2.2 t
  rw [hcard, (card_lin n hn).1]

lemma covSet_orderCuts_card {n : ℕ} (hn : 1 ≤ n) {C : Finset (Finset (Fin (2 * n)))}
    (hC : isOrderCuts C) : (covSet C).card = 3 ^ (n - 1) := by
  rcases hC with ⟨pos, hpos⟩
  have hrelab : C = relab pos⁻¹ (C_lin_id n) := by
    ext S
    rw [hpos S]
    simp only [relab, C_lin_id, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨Prefix n (min t (2 * n)), ⟨min t (2 * n), by omega, rfl⟩, ?_⟩
      ext v
      rw [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [Prefix, Finset.mem_filter] at hu
        refine ⟨Finset.mem_univ _, ?_⟩
        have hlt : u.val < t := lt_of_lt_of_le hu.2 (min_le_left _ _)
        simpa using hlt
      · rintro ⟨_, hv⟩
        refine ⟨pos v, ?_, by simp⟩
        rw [Prefix, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, lt_min hv (pos v).isLt⟩
    · rintro ⟨_, ⟨t, _, rfl⟩, rfl⟩
      refine ⟨t, ?_⟩
      ext v
      rw [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [Prefix, Finset.mem_filter] at hu
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa using hu.2
      · rintro ⟨_, hv⟩
        refine ⟨pos v, ?_, by simp⟩
        rw [Prefix, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hv⟩
  rw [hrelab, covSet_relab_card, covSet_C_lin_id_card n hn]

def treeCherry (n : ℕ) (k : Fin n) : Finset (Fin (2 * n)) :=
  {⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩}

def C_tree_opt (n : ℕ) : Finset (Finset (Fin (2 * n))) :=
  (Finset.univ.image (fun v : Fin (2 * n) => ({v} : Finset (Fin (2 * n))))) ∪
    ((Finset.univ.image (treeCherry n)) ∪
      (Finset.univ.image (fun k : Fin n => Prefix n (2 * (k.val + 1)))))

lemma C_tree_opt_isTree {n : ℕ} (hn : 1 ≤ n) : isTree (C_tree_opt n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Finset.mem_union_right
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Prefix_univ_of_ge n (2 * (n - 1 + 1)) (by omega)
  · intro S hS
    simp only [C_tree_opt, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨v, rfl⟩ | (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact Finset.singleton_nonempty v
    · exact ⟨⟨2 * k.val, by omega⟩, by simp [treeCherry]⟩
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [Prefix]
  · intro S hS T hT
    simp only [C_tree_opt, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hS hT
    rcases hS with ⟨v, rfl⟩ | (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · by_cases hv : v ∈ T
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hv))
      · exact Or.inl (Finset.disjoint_singleton_left.mpr hv)
    · rcases hT with ⟨w, rfl⟩ | (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · by_cases hw : w ∈ treeCherry n k
        · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hw))
        · exact Or.inl (Finset.disjoint_singleton_right.mpr hw)
      · by_cases hkj : k = j
        · subst hkj; exact Or.inr (Or.inl Finset.Subset.rfl)
        · left
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [treeCherry, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2 <;>
            [have hv := congrArg Fin.val (h1.symm.trans h2);
             have hv := congrArg Fin.val (h1.symm.trans h2);
             have hv := congrArg Fin.val (h1.symm.trans h2);
             have hv := congrArg Fin.val (h1.symm.trans h2)] <;>
            dsimp at hv <;> exact hkj (Fin.ext (by omega))
      · by_cases hkj : k.val ≤ j.val
        · right; left
          intro x hx
          simp only [treeCherry, Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Prefix, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | rfl <;> dsimp <;> omega
        · left
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [treeCherry, Finset.mem_insert, Finset.mem_singleton] at hx1
          rw [Prefix, Finset.mem_filter] at hx2
          rcases hx1 with rfl | rfl <;> dsimp at hx2 <;> omega
    · rcases hT with ⟨w, rfl⟩ | (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · by_cases hw : w ∈ Prefix n (2 * (k.val + 1))
        · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hw))
        · exact Or.inl (Finset.disjoint_singleton_right.mpr hw)
      · by_cases hjk : j.val ≤ k.val
        · right; right
          intro x hx
          simp only [treeCherry, Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Prefix, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | rfl <;> dsimp <;> omega
        · left
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Prefix, Finset.mem_filter] at hx1
          simp only [treeCherry, Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl <;> dsimp at hx1 <;> omega
      · by_cases hkj : k.val ≤ j.val
        · right; left
          intro x hx
          simp only [Prefix, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          omega
        · right; right
          intro x hx
          simp only [Prefix, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          omega
  · intro S hS hcard
    simp only [C_tree_opt, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rcases hS with ⟨v, rfl⟩ | (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · simp at hcard
    · refine ⟨{⟨2 * k.val, by omega⟩}, ?_, {⟨2 * k.val + 1, by omega⟩}, ?_, ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      · rw [Finset.disjoint_singleton]
        intro h; have hv := congrArg Fin.val h; simp at hv
      · rfl
    · cases hk : k.val with
      | zero =>
        have hP : Prefix n (2 * (k.val + 1)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext x
          simp only [Prefix, Finset.mem_filter, Finset.mem_univ, true_and, hk,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        refine ⟨{⟨0, by omega⟩}, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩),
          {⟨1, by omega⟩}, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩), ?_, ?_⟩
        · rw [Finset.disjoint_singleton]; intro h; have hv := congrArg Fin.val h; simp at hv
        · have hP0 : Prefix n (2 * (0 + 1)) = {⟨0, by omega⟩, ⟨1, by omega⟩} :=
            (congrArg (fun t => Prefix n (2 * (t + 1))) hk.symm).trans hP
          rw [hP0]
          ext x
          simp
      | succ k' =>
        have hklt : k' < n := by omega
        let k0 : Fin n := ⟨k', hklt⟩
        refine ⟨Prefix n (2 * (k0.val + 1)), ?_, treeCherry n k, ?_, ?_, ?_⟩
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨k0, Finset.mem_univ _, rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Prefix, Finset.mem_filter] at hx1
          simp only [treeCherry, Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with rfl | rfl <;> dsimp [k0] at hx1 <;> omega
        · ext x
          simp only [Finset.mem_union, Prefix, Finset.mem_filter, Finset.mem_univ, true_and,
            treeCherry, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          dsimp [k0]
          omega

def IsValidTreeEven (m : ℕ) (X : Finset (Fin (2 * m))) (q : Equiv.Perm (Fin (2 * m))) : Prop :=
  IsPartialInv X q ∧ ∀ k : ℕ, k ≤ m → (crossOf X q (Prefix m (2 * k))).card ≤ 2

def Tree0 (m : ℕ) : Finset (Equiv.Perm (Fin (2 * m))) :=
  Finset.univ.filter (fun q => IsValidTreeEven m ∅ q)

def Tree2 (m : ℕ) : Finset (Finset (Fin (2 * m)) × Equiv.Perm (Fin (2 * m))) :=
  Finset.univ.filter (fun p => p.1.card = 2 ∧ IsValidTreeEven m p.1 p.2)

lemma emb_lt_u0 {m : ℕ} (i : Fin (2 * m)) : emb i < u0 m := by
  change (emb i).val < (u0 m).val
  exact i.isLt

lemma twoMin_lt_u0 {m : ℕ} {X' : Finset (Fin (2 * (m + 1)))} (hX' : X'.card = 2)
    (hx : ∃ x : Fin (2 * m), emb x ∈ X') : (twoMin X' hX').val < 2 * m := by
  rcases hx with ⟨x, hxmem⟩
  have hle := Finset.min'_le X' (emb x) hxmem
  exact lt_of_le_of_lt hle x.isLt

lemma isValidTreeEven_of_bounded {m : ℕ} {X : Finset (Fin (2 * (m + 1)))}
    {q : Equiv.Perm (Fin (2 * (m + 1)))}
    (hq : IsPartialInv X q) (hX : X.card ≤ 2)
    (hcuts : ∀ k : ℕ, k ≤ m → (crossOf X q (Prefix (m + 1) (2 * k))).card ≤ 2) :
    IsValidTreeEven (m + 1) X q := by
  refine ⟨hq, fun k hk => ?_⟩
  by_cases hkm : k ≤ m
  · exact hcuts k hkm
  · have hkeq : k = m + 1 := by omega
    subst hkeq
    rw [Prefix_univ_of_ge (m + 1) (2 * (m + 1)) le_rfl, crossOf_univ]
    exact hX

def tree0Fwd {m : ℕ}
    (s : {q // q ∈ Tree0 m} ⊕ (Bool × {p // p ∈ Tree2 m})) :
    {q' // q' ∈ Tree0 (m + 1)} :=
  match s with
  | Sum.inl ⟨q, hq⟩ =>
    let q' := liftPerm q * Equiv.swap (u0 m) (u1 m)
    ⟨q', by
      have hqv := (Finset.mem_filter.mp hq).2
      have hpi : IsPartialInv ∅ q' := by
        refine ⟨perm_mul_swap_invol (liftPerm_invol hqv.1.1) (liftPerm_u0 q) (liftPerm_u1 q),
          fun _ h => False.elim (Finset.notMem_empty _ h), fun j _ => ?_⟩
        by_cases hj0 : j = u0 m
        · subst hj0; rw [perm_mul_swap_apply_left (liftPerm_u1 q)]; exact (u0_ne_u1 m).symm
        · by_cases hj1 : j = u1 m
          · subst hj1; rw [perm_mul_swap_apply_right (liftPerm_u0 q)]; exact u0_ne_u1 m
          · rw [perm_mul_swap_apply_of_ne hj0 hj1]
            have hjlt : j.val < 2 * m := by
              have := j.isLt
              have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
              have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
              omega
            obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), j = emb i := ⟨⟨j.val, hjlt⟩, by ext; rfl⟩
            rw [liftPerm_emb]
            intro hemb
            exact hqv.1.2.2 i (Finset.notMem_empty _) (emb_inj hemb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidTreeEven_of_bounded hpi (by simp) (fun k hk => ?_)⟩
      rw [crossOf_lift_le ∅ q ∅ q' (fun i hi => by
        rcases hi with hmem | hge
        · exact False.elim (Finset.notMem_empty _ hmem)
        · have hqemb : q' (emb i) = emb (q i) := by
            rw [perm_mul_swap_apply_of_ne (emb_ne_u0 i) (emb_ne_u1 i), liftPerm_emb]
          rw [hqemb] at hge
          have hlt := (q i).isLt
          simp only [emb] at hge
          omega) (fun _ hi => False.elim (Finset.notMem_empty _ hi)) (fun i _ => by
            rw [perm_mul_swap_apply_of_ne (emb_ne_u0 i) (emb_ne_u1 i), liftPerm_emb]) (by omega)]
      exact hqv.2 k hk⟩
  | Sum.inr (b, ⟨⟨X, q⟩, hp⟩) =>
    let ua := if b then u0 m else u1 m
    let ub := if b then u1 m else u0 m
    have huab : ua ≠ ub := by cases b <;> [exact (u0_ne_u1 m).symm; exact u0_ne_u1 m]
    have hemb_ua : ∀ i : Fin (2 * m), emb i ≠ ua := by
      intro i; cases b <;> [exact emb_ne_u1 i; exact emb_ne_u0 i]
    have hemb_ub : ∀ i : Fin (2 * m), emb i ≠ ub := by
      intro i; cases b <;> [exact emb_ne_u0 i; exact emb_ne_u1 i]
    have hlua : liftPerm q ua = ua := by
      cases b <;> [exact liftPerm_u1 q; exact liftPerm_u0 q]
    have hlub : liftPerm q ub = ub := by
      cases b <;> [exact liftPerm_u0 q; exact liftPerm_u1 q]
    have hp' := (Finset.mem_filter.mp hp).2
    have hXc := hp'.1
    have hqv := hp'.2
    let x1 := twoMin X hXc
    let x2 := twoMax X hXc
    have hx1 : x1 ∈ X := twoMin_mem X hXc
    have hx2 : x2 ∈ X := twoMax_mem X hXc
    have hx12 : x1 ≠ x2 := (twoMin_lt_twoMax X hXc).ne
    let q1 := liftPerm q * Equiv.swap (emb x1) ua
    have hq1_invol : ∀ j, q1 (q1 j) = j :=
      perm_mul_swap_invol (liftPerm_invol hqv.1.1) (by rw [liftPerm_emb, hqv.1.2.1 x1 hx1]) hlua
    have hq1_x2 : q1 (emb x2) = emb x2 := by
      rw [perm_mul_swap_apply_of_ne (fun h => hx12 (emb_inj h).symm) (hemb_ua x2),
        liftPerm_emb, hqv.1.2.1 x2 hx2]
    have hq1_ub : q1 ub = ub := by
      rw [perm_mul_swap_apply_of_ne (hemb_ub x1).symm huab.symm, hlub]
    let q' := q1 * Equiv.swap (emb x2) ub
    ⟨q', by
      have hq'_invol : ∀ j, q' (q' j) = j := perm_mul_swap_invol hq1_invol hq1_x2 hq1_ub
      have hq'x1 : q' (emb x1) = ua := by
        rw [perm_mul_swap_apply_of_ne (fun h => hx12 (emb_inj h)) (hemb_ub x1),
          perm_mul_swap_apply_left hlua]
      have hq'ua : q' ua = emb x1 := by
        rw [perm_mul_swap_apply_of_ne (hemb_ua x2).symm huab,
          perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv.1.2.1 x1 hx1])]
      have hq'x2 : q' (emb x2) = ub := perm_mul_swap_apply_left hq1_ub
      have hq'ub : q' ub = emb x2 := perm_mul_swap_apply_right hq1_x2
      have hq'other : ∀ i : Fin (2 * m), i ∉ X → q' (emb i) = emb (q i) := by
        intro i hiX
        have hix1 : i ≠ x1 := fun h => hiX (h ▸ hx1)
        have hix2 : i ≠ x2 := fun h => hiX (h ▸ hx2)
        rw [perm_mul_swap_apply_of_ne (fun h => hix2 (emb_inj h)) (hemb_ub i),
          perm_mul_swap_apply_of_ne (fun h => hix1 (emb_inj h)) (hemb_ua i), liftPerm_emb]
      have hpi : IsPartialInv ∅ q' := by
        refine ⟨hq'_invol, fun _ h => False.elim (Finset.notMem_empty _ h), fun j _ => ?_⟩
        by_cases hjua : j = ua
        · subst hjua; rw [hq'ua]; exact hemb_ua x1
        · by_cases hjub : j = ub
          · subst hjub; rw [hq'ub]; exact hemb_ub x2
          · have hjlt : j.val < 2 * m := by
              have := j.isLt
              cases b
              · have h0 : j.val ≠ 2 * m + 1 := fun h => hjua (Fin.ext h)
                have h1 : j.val ≠ 2 * m := fun h => hjub (Fin.ext h)
                omega
              · have h0 : j.val ≠ 2 * m := fun h => hjua (Fin.ext h)
                have h1 : j.val ≠ 2 * m + 1 := fun h => hjub (Fin.ext h)
                omega
            obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), j = emb i := ⟨⟨j.val, hjlt⟩, by ext; rfl⟩
            by_cases hiX : i ∈ X
            · rcases eq_twoMin_or_twoMax X hXc hiX with h | h
              · rw [h, hq'x1]; exact (hemb_ua x1).symm
              · rw [h, hq'x2]; exact (hemb_ub x2).symm
            · rw [hq'other i hiX]
              intro hemb
              exact hqv.1.2.2 i hiX (emb_inj hemb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidTreeEven_of_bounded hpi (by simp) (fun k hk => ?_)⟩
      rw [crossOf_lift_le X q ∅ q' (fun i hi => by
        rcases hi with hmem | hge
        · exact False.elim (Finset.notMem_empty _ hmem)
        · by_cases hiX : i ∈ X
          · exact hiX
          · rw [hq'other i hiX] at hge
            have hlt := (q i).isLt
            simp only [emb] at hge
            omega) (fun i hi => by
        right
        rcases eq_twoMin_or_twoMax X hXc hi with h | h
        · rw [h, hq'x1]; cases b <;> [simp [ua, u1]; simp [ua, u0]]
        · rw [h, hq'x2]; cases b <;> [simp [ub, u0]; simp [ub, u1]]) hq'other (by omega)]
      exact hqv.2 k hk⟩

lemma tree0Fwd_inj {m : ℕ} : Function.Injective (@tree0Fwd m) := by
  intro s1 s2 h
  have hv : (tree0Fwd s1).1 = (tree0Fwd s2).1 := congrArg Subtype.val h
  rcases s1 with ⟨q1, hq1⟩ | ⟨b1, ⟨⟨X1, q1⟩, hp1⟩⟩ <;>
    rcases s2 with ⟨q2, hq2⟩ | ⟨b2, ⟨⟨X2, q2⟩, hp2⟩⟩
  · dsimp only [tree0Fwd] at hv
    congr 1; apply Subtype.ext; apply Equiv.ext; intro i; apply emb_inj
    have := congrArg (fun p => (p * Equiv.swap (u0 m) (u1 m)) (emb i)) hv
    simpa [mul_assoc, liftPerm_emb] using this
  · exfalso
    have hu0 := congrArg (fun p => p (u0 m)) hv
    dsimp only [tree0Fwd] at hu0
    have hp2' := (Finset.mem_filter.mp hp2).2
    have hqv2 := hp2'.2
    have hX2 := hp2'.1
    have hlt2 := (twoMin_lt_twoMax X2 hX2).ne
    rw [perm_mul_swap_apply_left (liftPerm_u1 q1)] at hu0
    cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu0
    · have h2 : (liftPerm q2 * Equiv.swap (emb (twoMin X2 hX2)) (u1 m) *
          Equiv.swap (emb (twoMax X2 hX2)) (u0 m)) (u0 m) = emb (twoMax X2 hX2) := by
        rw [perm_mul_swap_apply_right (by
          rw [perm_mul_swap_apply_of_ne (fun h => hlt2 (emb_inj h).symm) (emb_ne_u1 _),
            liftPerm_emb, hqv2.1.2.1 _ (twoMax_mem X2 hX2)])]
      rw [h2] at hu0
      exact emb_ne_u1 _ hu0.symm
    · have h2 : (liftPerm q2 * Equiv.swap (emb (twoMin X2 hX2)) (u0 m) *
          Equiv.swap (emb (twoMax X2 hX2)) (u1 m)) (u0 m) = emb (twoMin X2 hX2) := by
        rw [perm_mul_swap_apply_of_ne (emb_ne_u0 _).symm (u0_ne_u1 m),
          perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv2.1.2.1 _ (twoMin_mem X2 hX2)])]
      rw [h2] at hu0
      exact emb_ne_u1 _ hu0.symm
  · exfalso
    have hu0 := congrArg (fun p => p (u0 m)) hv
    dsimp only [tree0Fwd] at hu0
    have hp1' := (Finset.mem_filter.mp hp1).2
    have hqv1 := hp1'.2
    have hX1 := hp1'.1
    have hlt1 := (twoMin_lt_twoMax X1 hX1).ne
    rw [perm_mul_swap_apply_left (liftPerm_u1 q2)] at hu0
    cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu0
    · have h1 : (liftPerm q1 * Equiv.swap (emb (twoMin X1 hX1)) (u1 m) *
          Equiv.swap (emb (twoMax X1 hX1)) (u0 m)) (u0 m) = emb (twoMax X1 hX1) := by
        rw [perm_mul_swap_apply_right (by
          rw [perm_mul_swap_apply_of_ne (fun h => hlt1 (emb_inj h).symm) (emb_ne_u1 _),
            liftPerm_emb, hqv1.1.2.1 _ (twoMax_mem X1 hX1)])]
      rw [h1] at hu0
      exact emb_ne_u1 _ hu0
    · have h1 : (liftPerm q1 * Equiv.swap (emb (twoMin X1 hX1)) (u0 m) *
          Equiv.swap (emb (twoMax X1 hX1)) (u1 m)) (u0 m) = emb (twoMin X1 hX1) := by
        rw [perm_mul_swap_apply_of_ne (emb_ne_u0 _).symm (u0_ne_u1 m),
          perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv1.1.2.1 _ (twoMin_mem X1 hX1)])]
      rw [h1] at hu0
      exact emb_ne_u1 _ hu0
  · have hp1' := (Finset.mem_filter.mp hp1).2
    have hp2' := (Finset.mem_filter.mp hp2).2
    have hXc1 := hp1'.1
    have hXc2 := hp2'.1
    have hqv1 := hp1'.2
    have hqv2 := hp2'.2
    let x1_1 := twoMin X1 hXc1; let x2_1 := twoMax X1 hXc1
    let x1_2 := twoMin X2 hXc2; let x2_2 := twoMax X2 hXc2
    have hlt1 : x1_1 < x2_1 := twoMin_lt_twoMax X1 hXc1
    have hlt2 : x1_2 < x2_2 := twoMin_lt_twoMax X2 hXc2
    have hu0 := congrArg (fun p => p (u0 m)) hv
    have hu1 := congrArg (fun p => p (u1 m)) hv
    dsimp only [tree0Fwd] at hu0 hu1
    have hb_eq : b1 = b2 := by
      cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu0 hu1
      · rfl
      · exfalso
        have h10 : (liftPerm q1 * Equiv.swap (emb x1_1) (u1 m) * Equiv.swap (emb x2_1) (u0 m)) (u0 m) = emb x2_1 :=
          perm_mul_swap_apply_right (by
            rw [perm_mul_swap_apply_of_ne (fun h => hlt1.ne (emb_inj h).symm) (emb_ne_u1 _),
              liftPerm_emb, hqv1.1.2.1 _ (twoMax_mem X1 hXc1)])
        have h11 : (liftPerm q1 * Equiv.swap (emb x1_1) (u1 m) * Equiv.swap (emb x2_1) (u0 m)) (u1 m) = emb x1_1 :=
          perm_mul_swap_apply_of_ne (emb_ne_u1 _).symm (u0_ne_u1 m).symm |>.trans
            (perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv1.1.2.1 _ (twoMin_mem X1 hXc1)]))
        have h20 : (liftPerm q2 * Equiv.swap (emb x1_2) (u0 m) * Equiv.swap (emb x2_2) (u1 m)) (u0 m) = emb x1_2 :=
          perm_mul_swap_apply_of_ne (emb_ne_u0 _).symm (u0_ne_u1 m) |>.trans
            (perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv2.1.2.1 _ (twoMin_mem X2 hXc2)]))
        have h21 : (liftPerm q2 * Equiv.swap (emb x1_2) (u0 m) * Equiv.swap (emb x2_2) (u1 m)) (u1 m) = emb x2_2 :=
          perm_mul_swap_apply_right (by
            rw [perm_mul_swap_apply_of_ne (fun h => hlt2.ne (emb_inj h).symm) (emb_ne_u0 _),
              liftPerm_emb, hqv2.1.2.1 _ (twoMax_mem X2 hXc2)])
        change (liftPerm q1 * Equiv.swap (emb x1_1) (u1 m) * Equiv.swap (emb x2_1) (u0 m)) (u0 m) =
          (liftPerm q2 * Equiv.swap (emb x1_2) (u0 m) * Equiv.swap (emb x2_2) (u1 m)) (u0 m) at hu0
        change (liftPerm q1 * Equiv.swap (emb x1_1) (u1 m) * Equiv.swap (emb x2_1) (u0 m)) (u1 m) =
          (liftPerm q2 * Equiv.swap (emb x1_2) (u0 m) * Equiv.swap (emb x2_2) (u1 m)) (u1 m) at hu1
        rw [h10, h20] at hu0; rw [h11, h21] at hu1
        have := emb_inj hu0; have := emb_inj hu1; omega
      · exfalso
        have h10 : (liftPerm q1 * Equiv.swap (emb x1_1) (u0 m) * Equiv.swap (emb x2_1) (u1 m)) (u0 m) = emb x1_1 :=
          perm_mul_swap_apply_of_ne (emb_ne_u0 _).symm (u0_ne_u1 m) |>.trans
            (perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv1.1.2.1 _ (twoMin_mem X1 hXc1)]))
        have h11 : (liftPerm q1 * Equiv.swap (emb x1_1) (u0 m) * Equiv.swap (emb x2_1) (u1 m)) (u1 m) = emb x2_1 :=
          perm_mul_swap_apply_right (by
            rw [perm_mul_swap_apply_of_ne (fun h => hlt1.ne (emb_inj h).symm) (emb_ne_u0 _),
              liftPerm_emb, hqv1.1.2.1 _ (twoMax_mem X1 hXc1)])
        have h20 : (liftPerm q2 * Equiv.swap (emb x1_2) (u1 m) * Equiv.swap (emb x2_2) (u0 m)) (u0 m) = emb x2_2 :=
          perm_mul_swap_apply_right (by
            rw [perm_mul_swap_apply_of_ne (fun h => hlt2.ne (emb_inj h).symm) (emb_ne_u1 _),
              liftPerm_emb, hqv2.1.2.1 _ (twoMax_mem X2 hXc2)])
        have h21 : (liftPerm q2 * Equiv.swap (emb x1_2) (u1 m) * Equiv.swap (emb x2_2) (u0 m)) (u1 m) = emb x1_2 :=
          perm_mul_swap_apply_of_ne (emb_ne_u1 _).symm (u0_ne_u1 m).symm |>.trans
            (perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv2.1.2.1 _ (twoMin_mem X2 hXc2)]))
        change (liftPerm q1 * Equiv.swap (emb x1_1) (u0 m) * Equiv.swap (emb x2_1) (u1 m)) (u0 m) =
          (liftPerm q2 * Equiv.swap (emb x1_2) (u1 m) * Equiv.swap (emb x2_2) (u0 m)) (u0 m) at hu0
        change (liftPerm q1 * Equiv.swap (emb x1_1) (u0 m) * Equiv.swap (emb x2_1) (u1 m)) (u1 m) =
          (liftPerm q2 * Equiv.swap (emb x1_2) (u1 m) * Equiv.swap (emb x2_2) (u0 m)) (u1 m) at hu1
        rw [h10, h20] at hu0; rw [h11, h21] at hu1
        have := emb_inj hu0; have := emb_inj hu1; omega
      · rfl
    subst hb_eq
    have hx1_eq : x1_1 = x1_2 := by
      apply emb_inj
      cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu0 hu1
      · have h11 : (liftPerm q1 * Equiv.swap (emb x1_1) (u1 m) * Equiv.swap (emb x2_1) (u0 m)) (u1 m) = emb x1_1 :=
          perm_mul_swap_apply_of_ne (emb_ne_u1 _).symm (u0_ne_u1 m).symm |>.trans
            (perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv1.1.2.1 _ (twoMin_mem X1 hXc1)]))
        have h21 : (liftPerm q2 * Equiv.swap (emb x1_2) (u1 m) * Equiv.swap (emb x2_2) (u0 m)) (u1 m) = emb x1_2 :=
          perm_mul_swap_apply_of_ne (emb_ne_u1 _).symm (u0_ne_u1 m).symm |>.trans
            (perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv2.1.2.1 _ (twoMin_mem X2 hXc2)]))
        change (liftPerm q1 * Equiv.swap (emb x1_1) (u1 m) * Equiv.swap (emb x2_1) (u0 m)) (u1 m) =
          (liftPerm q2 * Equiv.swap (emb x1_2) (u1 m) * Equiv.swap (emb x2_2) (u0 m)) (u1 m) at hu1
        rw [← h11, ← h21]; exact hu1
      · have h10 : (liftPerm q1 * Equiv.swap (emb x1_1) (u0 m) * Equiv.swap (emb x2_1) (u1 m)) (u0 m) = emb x1_1 :=
          perm_mul_swap_apply_of_ne (emb_ne_u0 _).symm (u0_ne_u1 m) |>.trans
            (perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv1.1.2.1 _ (twoMin_mem X1 hXc1)]))
        have h20 : (liftPerm q2 * Equiv.swap (emb x1_2) (u0 m) * Equiv.swap (emb x2_2) (u1 m)) (u0 m) = emb x1_2 :=
          perm_mul_swap_apply_of_ne (emb_ne_u0 _).symm (u0_ne_u1 m) |>.trans
            (perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv2.1.2.1 _ (twoMin_mem X2 hXc2)]))
        change (liftPerm q1 * Equiv.swap (emb x1_1) (u0 m) * Equiv.swap (emb x2_1) (u1 m)) (u0 m) =
          (liftPerm q2 * Equiv.swap (emb x1_2) (u0 m) * Equiv.swap (emb x2_2) (u1 m)) (u0 m) at hu0
        rw [← h10, ← h20]; exact hu0
    have hx2_eq : x2_1 = x2_2 := by
      apply emb_inj
      cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu0 hu1
      · have h10 : (liftPerm q1 * Equiv.swap (emb x1_1) (u1 m) * Equiv.swap (emb x2_1) (u0 m)) (u0 m) = emb x2_1 :=
          perm_mul_swap_apply_right (by
            rw [perm_mul_swap_apply_of_ne (fun h => hlt1.ne (emb_inj h).symm) (emb_ne_u1 _),
              liftPerm_emb, hqv1.1.2.1 _ (twoMax_mem X1 hXc1)])
        have h20 : (liftPerm q2 * Equiv.swap (emb x1_2) (u1 m) * Equiv.swap (emb x2_2) (u0 m)) (u0 m) = emb x2_2 :=
          perm_mul_swap_apply_right (by
            rw [perm_mul_swap_apply_of_ne (fun h => hlt2.ne (emb_inj h).symm) (emb_ne_u1 _),
              liftPerm_emb, hqv2.1.2.1 _ (twoMax_mem X2 hXc2)])
        change (liftPerm q1 * Equiv.swap (emb x1_1) (u1 m) * Equiv.swap (emb x2_1) (u0 m)) (u0 m) =
          (liftPerm q2 * Equiv.swap (emb x1_2) (u1 m) * Equiv.swap (emb x2_2) (u0 m)) (u0 m) at hu0
        rw [← h10, ← h20]; exact hu0
      · have h11 : (liftPerm q1 * Equiv.swap (emb x1_1) (u0 m) * Equiv.swap (emb x2_1) (u1 m)) (u1 m) = emb x2_1 :=
          perm_mul_swap_apply_right (by
            rw [perm_mul_swap_apply_of_ne (fun h => hlt1.ne (emb_inj h).symm) (emb_ne_u0 _),
              liftPerm_emb, hqv1.1.2.1 _ (twoMax_mem X1 hXc1)])
        have h21 : (liftPerm q2 * Equiv.swap (emb x1_2) (u0 m) * Equiv.swap (emb x2_2) (u1 m)) (u1 m) = emb x2_2 :=
          perm_mul_swap_apply_right (by
            rw [perm_mul_swap_apply_of_ne (fun h => hlt2.ne (emb_inj h).symm) (emb_ne_u0 _),
              liftPerm_emb, hqv2.1.2.1 _ (twoMax_mem X2 hXc2)])
        change (liftPerm q1 * Equiv.swap (emb x1_1) (u0 m) * Equiv.swap (emb x2_1) (u1 m)) (u1 m) =
          (liftPerm q2 * Equiv.swap (emb x1_2) (u0 m) * Equiv.swap (emb x2_2) (u1 m)) (u1 m) at hu1
        rw [← h11, ← h21]; exact hu1
    have hX_eq : X1 = X2 := by
      ext z
      constructor
      · intro hz
        rcases eq_twoMin_or_twoMax X1 hXc1 hz with h | h
        · rw [h]; change x1_1 ∈ X2; rw [hx1_eq]; exact twoMin_mem X2 hXc2
        · rw [h]; change x2_1 ∈ X2; rw [hx2_eq]; exact twoMax_mem X2 hXc2
      · intro hz
        rcases eq_twoMin_or_twoMax X2 hXc2 hz with h | h
        · rw [h]; change x1_2 ∈ X1; rw [← hx1_eq]; exact twoMin_mem X1 hXc1
        · rw [h]; change x2_2 ∈ X1; rw [← hx2_eq]; exact twoMax_mem X1 hXc1
    have hq_eq : q1 = q2 := by
      apply Equiv.ext; intro i; apply emb_inj
      dsimp only [tree0Fwd] at hv
      have hi := congrArg (fun p => p (emb i)) hv
      by_cases h1 : i = x1_1
      · rw [h1, hqv1.1.2.1 x1_1 (twoMin_mem X1 hXc1), hx1_eq, hqv2.1.2.1 x1_2 (twoMin_mem X2 hXc2)]
      · by_cases h2 : i = x2_1
        · rw [h2, hqv1.1.2.1 x2_1 (twoMax_mem X1 hXc1), hx2_eq, hqv2.1.2.1 x2_2 (twoMax_mem X2 hXc2)]
        · have h1' : i ≠ x1_2 := hx1_eq ▸ h1
          have h2' : i ≠ x2_2 := hx2_eq ▸ h2
          cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi
          · change (liftPerm q1 * Equiv.swap (emb x1_1) (u1 m) * Equiv.swap (emb x2_1) (u0 m)) (emb i) =
              (liftPerm q2 * Equiv.swap (emb x1_2) (u1 m) * Equiv.swap (emb x2_2) (u0 m)) (emb i) at hi
            rw [perm_mul_swap_apply_of_ne (fun h => h2 (emb_inj h)) (emb_ne_u0 i),
              perm_mul_swap_apply_of_ne (fun h => h1 (emb_inj h)) (emb_ne_u1 i),
              perm_mul_swap_apply_of_ne (fun h => h2' (emb_inj h)) (emb_ne_u0 i),
              perm_mul_swap_apply_of_ne (fun h => h1' (emb_inj h)) (emb_ne_u1 i),
              liftPerm_emb, liftPerm_emb] at hi
            exact hi
          · change (liftPerm q1 * Equiv.swap (emb x1_1) (u0 m) * Equiv.swap (emb x2_1) (u1 m)) (emb i) =
              (liftPerm q2 * Equiv.swap (emb x1_2) (u0 m) * Equiv.swap (emb x2_2) (u1 m)) (emb i) at hi
            rw [perm_mul_swap_apply_of_ne (fun h => h2 (emb_inj h)) (emb_ne_u1 i),
              perm_mul_swap_apply_of_ne (fun h => h1 (emb_inj h)) (emb_ne_u0 i),
              perm_mul_swap_apply_of_ne (fun h => h2' (emb_inj h)) (emb_ne_u1 i),
              perm_mul_swap_apply_of_ne (fun h => h1' (emb_inj h)) (emb_ne_u0 i),
              liftPerm_emb, liftPerm_emb] at hi
            exact hi
    refine congrArg Sum.inr (congrArg (Prod.mk b1) (Subtype.ext (Prod.ext hX_eq hq_eq)))

def tree2Fwd {m : ℕ}
    (s : {q // q ∈ Tree0 m} ⊕ {p // p ∈ Tree2 m} ⊕ (Bool × Bool × {p // p ∈ Tree2 m})) :
    {p' // p' ∈ Tree2 (m + 1)} :=
  match s with
  | Sum.inl ⟨q, hq⟩ =>
    have hqv := (Finset.mem_filter.mp hq).2
    let X' : Finset (Fin (2 * (m + 1))) := {u0 m, u1 m}
    let q' := liftPerm q
    ⟨(X', q'), by
      have hXc : X'.card = 2 := Finset.card_pair (u0_ne_u1 m)
      have hpi : IsPartialInv X' q' := by
        refine ⟨liftPerm_invol hqv.1.1, fun j hj => ?_, fun j hj => ?_⟩
        · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> [exact liftPerm_u0 q; exact liftPerm_u1 q]
        · have hj0 : j ≠ u0 m := fun h => hj (by simp [X', h])
          have hj1 : j ≠ u1 m := fun h => hj (by simp [X', h])
          have hjlt : j.val < 2 * m := by
            have := j.isLt
            have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
            have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
            omega
          obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), j = emb i := ⟨⟨j.val, hjlt⟩, by ext; rfl⟩
          rw [liftPerm_emb]
          intro hemb
          exact hqv.1.2.2 i (Finset.notMem_empty _) (emb_inj hemb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXc, isValidTreeEven_of_bounded hpi hXc.le (fun k hk => ?_)⟩
      rw [crossOf_lift_le ∅ q X' q' (fun i hi => by
        rcases hi with hmem | hge
        · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h0 | h1 <;> [exact False.elim (emb_ne_u0 i h0); exact False.elim (emb_ne_u1 i h1)]
        · change 2 * m ≤ (liftPerm q (emb i)).val at hge
          rw [liftPerm_emb] at hge
          have hlt := (q i).isLt
          simp only [emb] at hge
          omega) (fun _ hi => False.elim (Finset.notMem_empty _ hi)) (fun i _ => liftPerm_emb q i) (by omega)]
      exact hqv.2 k hk⟩
  | Sum.inr (Sum.inl ⟨⟨X, q⟩, hp⟩) =>
    have hp' := (Finset.mem_filter.mp hp).2
    have hXc := hp'.1
    have hqv := hp'.2
    let x1 := twoMin X hXc
    let x2 := twoMax X hXc
    have hx1 : x1 ∈ X := twoMin_mem X hXc
    have hx2 : x2 ∈ X := twoMax_mem X hXc
    have hx12 : x1 ≠ x2 := (twoMin_lt_twoMax X hXc).ne
    let X' : Finset (Fin (2 * (m + 1))) := {emb x1, emb x2}
    let q' := liftPerm q * Equiv.swap (u0 m) (u1 m)
    ⟨(X', q'), by
      have hXc' : X'.card = 2 := Finset.card_pair (fun h => hx12 (emb_inj h))
      have hpi : IsPartialInv X' q' := by
        refine ⟨perm_mul_swap_invol (liftPerm_invol hqv.1.1) (liftPerm_u0 q) (liftPerm_u1 q),
          fun j hj => ?_, fun j hj => ?_⟩
        · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · rw [perm_mul_swap_apply_of_ne (emb_ne_u0 x1) (emb_ne_u1 x1), liftPerm_emb, hqv.1.2.1 x1 hx1]
          · rw [perm_mul_swap_apply_of_ne (emb_ne_u0 x2) (emb_ne_u1 x2), liftPerm_emb, hqv.1.2.1 x2 hx2]
        · by_cases hj0 : j = u0 m
          · subst hj0; rw [perm_mul_swap_apply_left (liftPerm_u1 q)]; exact (u0_ne_u1 m).symm
          · by_cases hj1 : j = u1 m
            · subst hj1; rw [perm_mul_swap_apply_right (liftPerm_u0 q)]; exact u0_ne_u1 m
            · rw [perm_mul_swap_apply_of_ne hj0 hj1]
              have hjlt : j.val < 2 * m := by
                have := j.isLt
                have h0 : j.val ≠ 2 * m := fun h => hj0 (Fin.ext h)
                have h1 : j.val ≠ 2 * m + 1 := fun h => hj1 (Fin.ext h)
                omega
              obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), j = emb i := ⟨⟨j.val, hjlt⟩, by ext; rfl⟩
              have hiX : i ∉ X := fun hi => hj (by
                rcases eq_twoMin_or_twoMax X hXc hi with h | h <;> simp [X', h, x1, x2])
              rw [liftPerm_emb]
              intro hemb
              exact hqv.1.2.2 i hiX (emb_inj hemb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXc', isValidTreeEven_of_bounded hpi hXc'.le (fun k hk => ?_)⟩
      rw [crossOf_lift_le X q X' q' (fun i hi => by
        rcases hi with hmem | hge
        · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2 <;> [rw [emb_inj h1]; rw [emb_inj h2]] <;> assumption
        · have hqemb : q' (emb i) = emb (q i) := by
            rw [perm_mul_swap_apply_of_ne (emb_ne_u0 i) (emb_ne_u1 i), liftPerm_emb]
          rw [hqemb] at hge
          have hlt := (q i).isLt
          simp only [emb] at hge
          omega) (fun i hi => by
        left
        rcases eq_twoMin_or_twoMax X hXc hi with h | h <;> simp [X', h, x1, x2]) (fun i _ => by
          rw [perm_mul_swap_apply_of_ne (emb_ne_u0 i) (emb_ne_u1 i), liftPerm_emb]) (by omega)]
      exact hqv.2 k hk⟩
  | Sum.inr (Sum.inr (uB, xB, ⟨⟨X, q⟩, hp⟩)) =>
    have hp' := (Finset.mem_filter.mp hp).2
    have hXc := hp'.1
    have hqv := hp'.2
    let x1 := twoMin X hXc
    let x2 := twoMax X hXc
    have hx1 : x1 ∈ X := twoMin_mem X hXc
    have hx2 : x2 ∈ X := twoMax_mem X hXc
    have hx12 : x1 ≠ x2 := (twoMin_lt_twoMax X hXc).ne
    let uk := if uB then u0 m else u1 m
    let up := if uB then u1 m else u0 m
    let xk := if xB then x2 else x1
    let xp := if xB then x1 else x2
    have hukp : uk ≠ up := by cases uB <;> [exact (u0_ne_u1 m).symm; exact u0_ne_u1 m]
    have hxkp : xk ≠ xp := by cases xB <;> [exact hx12; exact hx12.symm]
    have hxk : xk ∈ X := by cases xB <;> assumption
    have hxp : xp ∈ X := by cases xB <;> assumption
    have hemb_uk : ∀ i : Fin (2 * m), emb i ≠ uk := by
      intro i; cases uB <;> [exact emb_ne_u1 i; exact emb_ne_u0 i]
    have hemb_up : ∀ i : Fin (2 * m), emb i ≠ up := by
      intro i; cases uB <;> [exact emb_ne_u0 i; exact emb_ne_u1 i]
    have hlup : liftPerm q up = up := by
      cases uB <;> [exact liftPerm_u0 q; exact liftPerm_u1 q]
    have hluk : liftPerm q uk = uk := by
      cases uB <;> [exact liftPerm_u1 q; exact liftPerm_u0 q]
    let X' : Finset (Fin (2 * (m + 1))) := {emb xk, uk}
    let q' := liftPerm q * Equiv.swap (emb xp) up
    ⟨(X', q'), by
      have hXc' : X'.card = 2 := Finset.card_pair (hemb_uk xk)
      have hpi : IsPartialInv X' q' := by
        refine ⟨perm_mul_swap_invol (liftPerm_invol hqv.1.1)
            (by rw [liftPerm_emb, hqv.1.2.1 xp hxp]) hlup,
          fun j hj => ?_, fun j hj => ?_⟩
        · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · rw [perm_mul_swap_apply_of_ne (fun h => hxkp (emb_inj h)) (hemb_up xk),
              liftPerm_emb, hqv.1.2.1 xk hxk]
          · rw [perm_mul_swap_apply_of_ne (hemb_uk xp).symm hukp, hluk]
        · by_cases hjup : j = up
          · subst hjup
            rw [perm_mul_swap_apply_right (by rw [liftPerm_emb, hqv.1.2.1 xp hxp])]
            exact hemb_up xp
          · have hjuk : j ≠ uk := fun h => hj (by simp [X', h])
            have hjlt : j.val < 2 * m := by
              have := j.isLt
              cases uB
              · have h0 : j.val ≠ 2 * m := fun h => hjup (Fin.ext h)
                have h1 : j.val ≠ 2 * m + 1 := fun h => hjuk (Fin.ext h)
                omega
              · have h0 : j.val ≠ 2 * m + 1 := fun h => hjup (Fin.ext h)
                have h1 : j.val ≠ 2 * m := fun h => hjuk (Fin.ext h)
                omega
            obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m), j = emb i := ⟨⟨j.val, hjlt⟩, by ext; rfl⟩
            by_cases hip : i = xp
            · rw [hip, perm_mul_swap_apply_left hlup]
              exact (hemb_up xp).symm
            · have hik : i ≠ xk := fun h => hj (by simp [X', h])
              have hiX : i ∉ X := fun hi => by
                rcases eq_twoMin_or_twoMax X hXc hi with h | h <;> cases xB <;>
                  first | exact hik h | exact hip h
              rw [perm_mul_swap_apply_of_ne (fun h => hip (emb_inj h)) (hemb_up i), liftPerm_emb]
              intro hemb
              exact hqv.1.2.2 i hiX (emb_inj hemb)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXc', isValidTreeEven_of_bounded hpi hXc'.le (fun k hk => ?_)⟩
      rw [crossOf_lift_le X q X' q' (fun i hi => by
        rcases hi with hmem | hge
        · simp only [X', Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h2
          · rw [emb_inj h1]; exact hxk
          · exact False.elim (hemb_uk i h2)
        · by_cases hiX : i ∈ X
          · exact hiX
          · have hip : i ≠ xp := fun h => hiX (h ▸ hxp)
            rw [perm_mul_swap_apply_of_ne (fun h => hip (emb_inj h)) (hemb_up i), liftPerm_emb] at hge
            have hlt := (q i).isLt
            simp only [emb] at hge
            omega) (fun i hi => by
        rcases eq_twoMin_or_twoMax X hXc hi with h | h <;> cases xB
        · left; simp [X', xk, x1, h]
        · right; rw [h, show twoMin X hXc = xp from rfl, perm_mul_swap_apply_left hlup]; cases uB <;> simp [up, u0, u1]
        · right; rw [h, show twoMax X hXc = xp from rfl, perm_mul_swap_apply_left hlup]; cases uB <;> simp [up, u0, u1]
        · left; simp [X', xk, x2, h]) (fun i hiX => by
        have hip : i ≠ xp := fun h => hiX (h ▸ hxp)
        rw [perm_mul_swap_apply_of_ne (fun h => hip (emb_inj h)) (hemb_up i), liftPerm_emb]) (by omega)]
      exact hqv.2 k hk⟩

lemma tree2Fwd_inj {m : ℕ} : Function.Injective (@tree2Fwd m) := by
  intro s1 s2 h
  have hX : (tree2Fwd s1).1.1 = (tree2Fwd s2).1.1 := congrArg (fun p => p.1.1) h
  have hq : (tree2Fwd s1).1.2 = (tree2Fwd s2).1.2 := congrArg (fun p => p.1.2) h
  rcases s1 with ⟨q1, hq1⟩ | (⟨⟨⟨X1, q1⟩, hp1⟩⟩ | ⟨uB1, xB1, ⟨⟨X1, q1⟩, hp1⟩⟩) <;>
    rcases s2 with ⟨q2, hq2⟩ | (⟨⟨⟨X2, q2⟩, hp2⟩⟩ | ⟨uB2, xB2, ⟨⟨X2, q2⟩, hp2⟩⟩)
  · congr 1; apply Subtype.ext; apply Equiv.ext; intro i; apply emb_inj
    have := congrArg (fun p => p (emb i)) hq
    simpa [tree2Fwd, liftPerm_emb] using this
  · exfalso
    have hmem : u0 m ∈ (tree2Fwd (Sum.inl ⟨q1, hq1⟩)).1.1 := by simp [tree2Fwd]
    rw [hX] at hmem
    simp [tree2Fwd, (emb_ne_u0 _).symm] at hmem
  · exfalso
    have hm0 : u0 m ∈ (tree2Fwd (Sum.inl ⟨q1, hq1⟩)).1.1 := by simp [tree2Fwd]
    have hm1 : u1 m ∈ (tree2Fwd (Sum.inl ⟨q1, hq1⟩)).1.1 := by simp [tree2Fwd]
    rw [hX] at hm0 hm1
    cases uB2
    · simp [tree2Fwd, (emb_ne_u0 _).symm, (u0_ne_u1 m)] at hm0
    · simp [tree2Fwd, (emb_ne_u1 _).symm, (u0_ne_u1 m).symm] at hm1
  · exfalso
    have hmem : u0 m ∈ (tree2Fwd (Sum.inl ⟨q2, hq2⟩)).1.1 := by simp [tree2Fwd]
    rw [← hX] at hmem
    simp [tree2Fwd, (emb_ne_u0 _).symm] at hmem
  · have hp1' := (Finset.mem_filter.mp hp1).2
    have hp2' := (Finset.mem_filter.mp hp2).2
    have hX_eq : X1 = X2 := by
      ext z
      have h1 : emb z ∈ (tree2Fwd (Sum.inr (Sum.inl ⟨⟨X1, q1⟩, hp1⟩))).1.1 ↔ z ∈ X1 := by
        simp only [tree2Fwd, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hz => hz.elim (fun h => emb_inj h ▸ twoMin_mem X1 hp1'.1)
          (fun h => emb_inj h ▸ twoMax_mem X1 hp1'.1),
          fun hz => (eq_twoMin_or_twoMax X1 hp1'.1 hz).imp (congrArg emb) (congrArg emb)⟩
      have h2 : emb z ∈ (tree2Fwd (Sum.inr (Sum.inl ⟨⟨X2, q2⟩, hp2⟩))).1.1 ↔ z ∈ X2 := by
        simp only [tree2Fwd, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hz => hz.elim (fun h => emb_inj h ▸ twoMin_mem X2 hp2'.1)
          (fun h => emb_inj h ▸ twoMax_mem X2 hp2'.1),
          fun hz => (eq_twoMin_or_twoMax X2 hp2'.1 hz).imp (congrArg emb) (congrArg emb)⟩
      rw [← h1, hX, h2]
    have hq_eq : q1 = q2 := by
      apply Equiv.ext; intro i; apply emb_inj
      have hi := congrArg (fun p => p (emb i)) hq
      dsimp only [tree2Fwd] at hi
      rw [perm_mul_swap_apply_of_ne (emb_ne_u0 i) (emb_ne_u1 i),
        perm_mul_swap_apply_of_ne (emb_ne_u0 i) (emb_ne_u1 i), liftPerm_emb, liftPerm_emb] at hi
      exact hi
    exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext (Prod.ext hX_eq hq_eq)))
  · exfalso
    dsimp only [tree2Fwd] at hX
    cases uB2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hX
    · have hu1 : u1 m ∈ ({emb (if xB2 then twoMax X2 (Finset.mem_filter.mp hp2).2.1 else twoMin X2 (Finset.mem_filter.mp hp2).2.1), u1 m} : Finset _) := by simp
      rw [← hX] at hu1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with h | h <;> exact emb_ne_u1 _ h.symm
    · have hu0 : u0 m ∈ ({emb (if xB2 then twoMax X2 (Finset.mem_filter.mp hp2).2.1 else twoMin X2 (Finset.mem_filter.mp hp2).2.1), u0 m} : Finset _) := by simp
      rw [← hX] at hu0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu0
      rcases hu0 with h | h <;> exact emb_ne_u0 _ h.symm
  · exfalso
    have hm0 : u0 m ∈ (tree2Fwd (Sum.inl ⟨q2, hq2⟩)).1.1 := by simp [tree2Fwd]
    have hm1 : u1 m ∈ (tree2Fwd (Sum.inl ⟨q2, hq2⟩)).1.1 := by simp [tree2Fwd]
    rw [← hX] at hm0 hm1
    cases uB1
    · simp [tree2Fwd, (emb_ne_u0 _).symm, (u0_ne_u1 m)] at hm0
    · simp [tree2Fwd, (emb_ne_u1 _).symm, (u0_ne_u1 m).symm] at hm1
  · exfalso
    dsimp only [tree2Fwd] at hX
    cases uB1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hX
    · have hu1 : u1 m ∈ ({emb (if xB1 then twoMax X1 (Finset.mem_filter.mp hp1).2.1 else twoMin X1 (Finset.mem_filter.mp hp1).2.1), u1 m} : Finset _) := by simp
      rw [hX] at hu1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
      rcases hu1 with h | h <;> exact emb_ne_u1 _ h.symm
    · have hu0 : u0 m ∈ ({emb (if xB1 then twoMax X1 (Finset.mem_filter.mp hp1).2.1 else twoMin X1 (Finset.mem_filter.mp hp1).2.1), u0 m} : Finset _) := by simp
      rw [hX] at hu0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu0
      rcases hu0 with h | h <;> exact emb_ne_u0 _ h.symm
  · have hp1' := (Finset.mem_filter.mp hp1).2
    have hp2' := (Finset.mem_filter.mp hp2).2
    have hXc1 := hp1'.1; have hXc2 := hp2'.1
    have hqv1 := hp1'.2; have hqv2 := hp2'.2
    have hu_eq : uB1 = uB2 := by
      cases uB1 <;> cases uB2
      · rfl
      · exfalso
        have hu1 : u1 m ∈ (tree2Fwd (Sum.inr (Sum.inr (false, xB1, ⟨(X1, q1), hp1⟩)))).1.1 := by
          simp [tree2Fwd]
        rw [hX] at hu1
        simp only [tree2Fwd, Finset.mem_insert, Finset.mem_singleton] at hu1
        rcases hu1 with h | h
        · exact emb_ne_u1 _ h.symm
        · exact u0_ne_u1 m h.symm
      · exfalso
        have hu0 : u0 m ∈ (tree2Fwd (Sum.inr (Sum.inr (true, xB1, ⟨(X1, q1), hp1⟩)))).1.1 := by
          simp [tree2Fwd]
        rw [hX] at hu0
        simp only [tree2Fwd, Finset.mem_insert, Finset.mem_singleton] at hu0
        rcases hu0 with h | h
        · exact emb_ne_u0 _ h.symm
        · exact u0_ne_u1 m h
      · rfl
    subst hu_eq
    let uk := if uB1 then u0 m else u1 m
    let up := if uB1 then u1 m else u0 m
    have hemb_uk : ∀ i : Fin (2 * m), emb i ≠ uk := by
      intro i; cases uB1 <;> [exact emb_ne_u1 i; exact emb_ne_u0 i]
    have hx1_lt1 : twoMin X1 hXc1 < twoMax X1 hXc1 := twoMin_lt_twoMax X1 hXc1
    have hx1_lt2 : twoMin X2 hXc2 < twoMax X2 hXc2 := twoMin_lt_twoMax X2 hXc2
    let xk1 := if xB1 then twoMax X1 hXc1 else twoMin X1 hXc1
    let xp1 := if xB1 then twoMin X1 hXc1 else twoMax X1 hXc1
    let xk2 := if xB2 then twoMax X2 hXc2 else twoMin X2 hXc2
    let xp2 := if xB2 then twoMin X2 hXc2 else twoMax X2 hXc2
    have hxkp1_eq : xk1 = xk2 := by
      have hm : emb xk1 ∈ ({emb xk2, uk} : Finset (Fin (2 * (m + 1)))) := by
        have h1 : emb xk1 ∈ (tree2Fwd (Sum.inr (Sum.inr (uB1, xB1, ⟨(X1, q1), hp1⟩)))).1.1 := by
          simp [tree2Fwd, xk1]
        rw [hX] at h1
        simpa [tree2Fwd, xk2, uk] using h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · exact emb_inj h1
      · exact False.elim (hemb_uk xk1 h2)
    have hxpp_eq : xp1 = xp2 := by
      have hup := congrArg (fun p => p up) hq
      dsimp only [tree2Fwd] at hup
      have hxp1 : xp1 ∈ X1 := by cases xB1 <;> [exact twoMax_mem X1 hXc1; exact twoMin_mem X1 hXc1]
      have hxp2 : xp2 ∈ X2 := by cases xB2 <;> [exact twoMax_mem X2 hXc2; exact twoMin_mem X2 hXc2]
      have hl1 : liftPerm q1 (emb xp1) = emb xp1 := by rw [liftPerm_emb, hqv1.1.2.1 xp1 hxp1]
      have hl2 : liftPerm q2 (emb xp2) = emb xp2 := by rw [liftPerm_emb, hqv2.1.2.1 xp2 hxp2]
      change (liftPerm q1 * Equiv.swap (emb xp1) up) up = (liftPerm q2 * Equiv.swap (emb xp2) up) up at hup
      rw [perm_mul_swap_apply_right hl1, perm_mul_swap_apply_right hl2] at hup
      exact emb_inj hup
    have hxB_eq : xB1 = xB2 := by
      cases xB1 <;> cases xB2
      · rfl
      · exfalso; dsimp [xk1, xk2, xp1, xp2] at hxkp1_eq hxpp_eq; omega
      · exfalso; dsimp [xk1, xk2, xp1, xp2] at hxkp1_eq hxpp_eq; omega
      · rfl
    subst hxB_eq
    have hxk1 : xk1 ∈ X1 := by cases xB1 <;> [exact twoMin_mem X1 hXc1; exact twoMax_mem X1 hXc1]
    have hxp1 : xp1 ∈ X1 := by cases xB1 <;> [exact twoMax_mem X1 hXc1; exact twoMin_mem X1 hXc1]
    have hxk2 : xk2 ∈ X2 := by cases xB1 <;> [exact twoMin_mem X2 hXc2; exact twoMax_mem X2 hXc2]
    have hxp2 : xp2 ∈ X2 := by cases xB1 <;> [exact twoMax_mem X2 hXc2; exact twoMin_mem X2 hXc2]
    have hX_eq : X1 = X2 := by
      cases xB1 <;> dsimp [xk1, xk2, xp1, xp2] at hxkp1_eq hxpp_eq
      · ext z
        exact ⟨fun hz => by rcases eq_twoMin_or_twoMax X1 hXc1 hz with h | h <;>
          [(rw [h, hxkp1_eq]; exact twoMin_mem X2 hXc2); (rw [h, hxpp_eq]; exact twoMax_mem X2 hXc2)],
          fun hz => by rcases eq_twoMin_or_twoMax X2 hXc2 hz with h | h <;>
          [(rw [h, ← hxkp1_eq]; exact twoMin_mem X1 hXc1); (rw [h, ← hxpp_eq]; exact twoMax_mem X1 hXc1)]⟩
      · ext z
        exact ⟨fun hz => by rcases eq_twoMin_or_twoMax X1 hXc1 hz with h | h <;>
          [(rw [h, hxpp_eq]; exact twoMin_mem X2 hXc2); (rw [h, hxkp1_eq]; exact twoMax_mem X2 hXc2)],
          fun hz => by rcases eq_twoMin_or_twoMax X2 hXc2 hz with h | h <;>
          [(rw [h, ← hxpp_eq]; exact twoMin_mem X1 hXc1); (rw [h, ← hxkp1_eq]; exact twoMax_mem X1 hXc1)]⟩
    have hq_eq : q1 = q2 := by
      apply Equiv.ext; intro i; apply emb_inj
      by_cases hi : i = xp1
      · rw [hi, hqv1.1.2.1 xp1 hxp1, hxpp_eq, hqv2.1.2.1 xp2 hxp2]
      · have hi2 : i ≠ xp2 := hxpp_eq ▸ hi
        have hemb_up : emb i ≠ up := by cases uB1 <;> [exact emb_ne_u0 i; exact emb_ne_u1 i]
        have h1 := congrArg (fun p => p (emb i)) hq
        change (liftPerm q1 * Equiv.swap (emb xp1) up) (emb i) =
          (liftPerm q2 * Equiv.swap (emb xp2) up) (emb i) at h1
        rw [perm_mul_swap_apply_of_ne (fun h => hi (emb_inj h)) hemb_up,
          perm_mul_swap_apply_of_ne (fun h => hi2 (emb_inj h)) hemb_up,
          liftPerm_emb, liftPerm_emb] at h1
        exact h1
    exact congrArg Sum.inr (congrArg Sum.inr (congrArg (Prod.mk uB1)
      (congrArg (Prod.mk xB1) (Subtype.ext (Prod.ext hX_eq hq_eq)))))

lemma seqA_le_tree_card (m : ℕ) : seqA m ≤ (Tree0 m).card ∧ seqB m ≤ (Tree2 m).card := by
  induction m with
  | zero =>
    constructor
    · rw [seqA_zero]
      exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun _ => rfl, fun _ h => False.elim (Finset.notMem_empty _ h), fun i _ => Fin.elim0 i⟩,
        fun k _ => (Finset.card_le_univ _).trans (by simp)⟩⟩
    · rw [seqB_zero]; omega
  | succ m ih =>
    rcases ih with ⟨ih0, ih2⟩
    have hc0 := Fintype.card_le_of_injective (@tree0Fwd m) (@tree0Fwd_inj m)
    have hc2 := Fintype.card_le_of_injective (@tree2Fwd m) (@tree2Fwd_inj m)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hc0 hc2
    rw [seqA_succ, seqB_succ]
    omega

lemma covSet_C_tree_opt_ge_seqA {n : ℕ} (_hn : 1 ≤ n) : seqA n ≤ (covSet (C_tree_opt n)).card := by
  refine le_trans (seqA_le_tree_card n).1 ?_
  let f : {q // q ∈ Tree0 n} → {p // p ∈ covSet (C_tree_opt n)} := fun ⟨q, hq⟩ =>
    let hqv := (Finset.mem_filter.mp hq).2
    ⟨⟨q, fun i => ⟨hqv.1.1 i, hqv.1.2.2 i (Finset.notMem_empty _)⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S hS => by
      simp only [C_tree_opt, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hS
      rcases hS with ⟨v, rfl⟩ | (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact (Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2.1)).trans
          (by rw [Finset.card_singleton]; omega)
      · exact (Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2.1)).trans
          (by dsimp [treeCherry]; exact Finset.card_le_two)
      · rw [← crossOf_empty]
        by_cases hkn : k.val + 1 = n
        · rw [Prefix_univ_of_ge n (2 * (k.val + 1)) (by omega), crossOf_univ]; simp
        · exact hqv.2 (k.val + 1) (by omega)⟩⟩
  have hle := Fintype.card_le_of_injective f (fun ⟨q1, _⟩ ⟨q2, _⟩ h =>
    Subtype.ext (congrArg (fun x => x.1.1) h))
  simpa only [Fintype.card_coe] using hle

def IsTreePartialInv {V : Type} (S X : Finset V) (q : Equiv.Perm V) : Prop :=
  (∀ i, q (q i) = i) ∧ (∀ i ∈ X, q i = i) ∧ (∀ i ∉ S, q i = i) ∧ (∀ i ∈ S, i ∉ X → q i ≠ i)

lemma isTreePartialInv_mem {V : Type} {S X : Finset V} {q : Equiv.Perm V}
    (hq : IsTreePartialInv S X q) {i : V} (hi : i ∈ S) : q i ∈ S := by
  by_contra hnot
  have h1 := hq.2.2.1 (q i) hnot
  rw [hq.1 i] at h1
  exact hnot (h1 ▸ hi)

lemma isTreePartialInv_compl {V : Type} {S X : Finset V} {q : Equiv.Perm V}
    (hq : IsTreePartialInv S X q) {i : V} (hiS : i ∈ S) (hiX : i ∉ X) :
    q i ∈ S ∧ q i ∉ X ∧ q i ≠ i := by
  refine ⟨isTreePartialInv_mem hq hiS, ?_, hq.2.2.2 i hiS hiX⟩
  intro hmem
  have h1 := hq.2.1 (q i) hmem
  rw [hq.1 i] at h1
  exact hq.2.2.2 i hiS hiX h1.symm

lemma even_card_of_fpf_invol {V : Type} [DecidableEq V] (n : ℕ) :
    ∀ T : Finset V, T.card = n → ∀ f : V → V,
      (∀ x ∈ T, f x ∈ T ∧ f (f x) = x ∧ f x ≠ x) → Even T.card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hT f hf
    by_cases hne : T.Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hfx, hffx, hfne⟩ := hf x hx
      let T' := T \ {x, f x}
      have hsub : {x, f x} ⊆ T := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> assumption
      have hpair : ({x, f x} : Finset V).card = 2 := Finset.card_pair hfne.symm
      have hcard : T'.card = T.card - 2 := by
        rw [← hpair]
        exact Finset.card_sdiff_of_subset hsub
      have hle2 : 2 ≤ T.card := hpair ▸ Finset.card_le_card hsub
      have hlt : T'.card < n := by omega
      have hT' : Even T'.card := ih T'.card hlt T' rfl f (fun y hy => by
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        obtain ⟨hyT, hyx, hyfx⟩ := hy
        obtain ⟨hfy, hffy, hfyne⟩ := hf y hyT
        refine ⟨Finset.mem_sdiff.mpr ⟨hfy, ?_⟩, hffy, hfyne⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => hyfx (by rw [← h, hffy]), fun h => hyx (by rw [← hffy, h, hffx])⟩)
      rcases hT' with ⟨m, hm⟩
      refine ⟨m + 1, by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact ⟨0, rfl⟩

def GoodTree {V : Type} [Fintype V] [DecidableEq V]
    (C : Finset (Finset V)) (S : Finset V) (k : ℕ) : Finset (Finset V × Equiv.Perm V) :=
  Finset.univ.filter (fun p =>
    p.1 ⊆ S ∧ p.1.card = k ∧ IsTreePartialInv S p.1 p.2 ∧
    ∀ U ∈ C, U ⊆ S → (crossOf p.1 p.2 U).card ≤ 2)

lemma goodTree_parity {V : Type} [Fintype V] [DecidableEq V]
    {C : Finset (Finset V)} {S : Finset V} {k : ℕ}
    {p : Finset V × Equiv.Perm V} (hp : p ∈ GoodTree C S k) :
    ∃ m : ℕ, S.card = 2 * m + k := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hsub := hp'.1
  have hcard := hp'.2.1
  have hpi := hp'.2.2.1
  have hev := even_card_of_fpf_invol (S \ p.1).card (S \ p.1) rfl p.2 (fun x hx => by
    rw [Finset.mem_sdiff] at hx ⊢
    obtain ⟨hmem, hnot, hne⟩ := isTreePartialInv_compl hpi hx.1 hx.2
    exact ⟨⟨hmem, hnot⟩, hpi.1 x, hne⟩)
  rcases hev with ⟨m, hm⟩
  have hsd := Finset.card_sdiff_of_subset hsub
  have hle := Finset.card_le_card hsub
  exact ⟨m, by omega⟩

def restrictFun {V : Type} [DecidableEq V] (A XA : Finset V) (q : Equiv.Perm V) (i : V) : V :=
  if i ∈ A \ XA then q i else i

lemma restrictFun_invol {V : Type} [Fintype V] [DecidableEq V]
    {S X A : Finset V} {q : Equiv.Perm V}
    (hq : IsTreePartialInv S X q) (hAS : A ⊆ S) (i : V) :
    restrictFun A (crossOf X q A) q (restrictFun A (crossOf X q A) q i) = i := by
  by_cases hi : i ∈ A \ crossOf X q A
  · have hiA : i ∈ A := (Finset.mem_sdiff.mp hi).1
    have hi_n : i ∉ crossOf X q A := (Finset.mem_sdiff.mp hi).2
    have hiX : i ∉ X := fun h => hi_n (Finset.mem_filter.mpr ⟨hiA, Or.inl h⟩)
    have hqA : q i ∈ A := by
      by_contra hnot
      exact hi_n (Finset.mem_filter.mpr ⟨hiA, Or.inr hnot⟩)
    have hqi : q i ∈ A \ crossOf X q A := by
      refine Finset.mem_sdiff.mpr ⟨hqA, ?_⟩
      simp only [crossOf, Finset.mem_filter, not_and, not_or]
      intro _
      refine ⟨(isTreePartialInv_compl hq (hAS hiA) hiX).2.1, ?_⟩
      rw [hq.1 i]
      exact not_not.mpr hiA
    simp only [restrictFun, hi, ↓reduceIte, hqi, hq.1 i]
  · simp only [restrictFun, hi, ↓reduceIte]

def restrictPerm {V : Type} [Fintype V] [DecidableEq V]
    {S X A : Finset V} {q : Equiv.Perm V}
    (hq : IsTreePartialInv S X q) (hAS : A ⊆ S) : Equiv.Perm V :=
  ⟨restrictFun A (crossOf X q A) q, restrictFun A (crossOf X q A) q,
    restrictFun_invol hq hAS, restrictFun_invol hq hAS⟩

def restPair {V : Type} [Fintype V] [DecidableEq V]
    (A S : Finset V) (p : Finset V × Equiv.Perm V) : Finset V × Equiv.Perm V :=
  if hp : IsTreePartialInv S p.1 p.2 ∧ A ⊆ S then
    (crossOf p.1 p.2 A, restrictPerm hp.1 hp.2)
  else (∅, 1)

lemma restPair_mem {V : Type} [Fintype V] [DecidableEq V]
    {C : Finset (Finset V)} {S A : Finset V} {k : ℕ}
    {p : Finset V × Equiv.Perm V} (hp : p ∈ GoodTree C S k)
    (hAC : A ∈ C) (hAS : A ⊆ S) :
    restPair A S p ∈ GoodTree C A (crossOf p.1 p.2 A).card ∧
      (restPair A S p).1 = crossOf p.1 p.2 A ∧
      (crossOf p.1 p.2 A).card ≤ 2 ∧
      ∀ i ∈ A \ crossOf p.1 p.2 A, (restPair A S p).2 i = p.2 i := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hpi := hp'.2.2.1
  have hcov := hp'.2.2.2
  have hcond : IsTreePartialInv S p.1 p.2 ∧ A ⊆ S := ⟨hpi, hAS⟩
  have hval : restPair A S p = (crossOf p.1 p.2 A, restrictPerm hpi hAS) := by
    simp [restPair, hcond]
  rw [hval]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, rfl, ?_, fun U hUC hUA => ?_⟩,
    rfl, hcov A hAC hAS, fun i hi => by simp [restrictPerm, restrictFun, hi]⟩
  · dsimp only; exact Finset.filter_subset _ _
  · refine ⟨fun i => restrictFun_invol hpi hAS i,
      fun i hi => by simp [restrictPerm, restrictFun, Finset.mem_sdiff, hi],
      fun i hi => by simp [restrictPerm, restrictFun, Finset.mem_sdiff, hi],
      fun i hiA hiXA => ?_⟩
    have hi_diff : i ∈ A \ crossOf p.1 p.2 A := Finset.mem_sdiff.mpr ⟨hiA, hiXA⟩
    have hi_notX : i ∉ p.1 := fun hiX => hiXA (Finset.mem_filter.mpr ⟨hiA, Or.inl hiX⟩)
    change restrictFun A (crossOf p.1 p.2 A) p.2 i ≠ i
    simp only [restrictFun, hi_diff, ↓reduceIte]
    exact hpi.2.2.2 i (hAS hiA) hi_notX
  · have hsub : crossOf (crossOf p.1 p.2 A) (restrictPerm hpi hAS) U ⊆ crossOf p.1 p.2 U := by
      intro i hiU
      rw [crossOf, Finset.mem_filter] at hiU ⊢
      refine ⟨hiU.1, ?_⟩
      rcases hiU.2 with hiXA | hqU
      · rw [crossOf, Finset.mem_filter] at hiXA
        rcases hiXA.2 with hiX | hqA
        · exact Or.inl hiX
        · exact Or.inr (fun hmem => hqA (hUA hmem))
      · by_cases hiXA : i ∈ crossOf p.1 p.2 A
        · rw [crossOf, Finset.mem_filter] at hiXA
          rcases hiXA.2 with hiX | hqA
          · exact Or.inl hiX
          · exact Or.inr (fun hmem => hqA (hUA hmem))
        · right
          have hi_diff : i ∈ A \ crossOf p.1 p.2 A := Finset.mem_sdiff.mpr ⟨hUA hiU.1, hiXA⟩
          change restrictFun A (crossOf p.1 p.2 A) p.2 i ∉ U at hqU
          simpa [restrictFun, hi_diff] using hqU
    exact (Finset.card_le_card hsub).trans (hcov U hUC (hUA.trans hAS))

lemma reconstruct_eq {V : Type} [Fintype V] [DecidableEq V]
    {C : Finset (Finset V)} {S A B : Finset V} {k : ℕ}
    (hAB : A ∪ B = S)
    {p1 p2 : Finset V × Equiv.Perm V}
    (hp1 : p1 ∈ GoodTree C S k) (hp2 : p2 ∈ GoodTree C S k)
    (hA : restPair A S p1 = restPair A S p2)
    (hB : restPair B S p1 = restPair B S p2)
    (hAC : A ∈ C) (hBC : B ∈ C) (hAS : A ⊆ S) (hBS : B ⊆ S)
    (hX : p1.1 = p2.1)
    (hbridge : ∀ i ∈ crossOf p1.1 p1.2 A ∪ crossOf p1.1 p1.2 B, p1.2 i = p2.2 i) :
    p1 = p2 := by
  obtain ⟨_, hXA1, _, hqA1⟩ := restPair_mem hp1 hAC hAS
  obtain ⟨_, hXA2, _, hqA2⟩ := restPair_mem hp2 hAC hAS
  obtain ⟨_, hXB1, _, hqB1⟩ := restPair_mem hp1 hBC hBS
  obtain ⟨_, hXB2, _, hqB2⟩ := restPair_mem hp2 hBC hBS
  have hXAB_A : crossOf p1.1 p1.2 A = crossOf p2.1 p2.2 A := by
    rw [← hXA1, hA, hXA2]
  have hXAB_B : crossOf p1.1 p1.2 B = crossOf p2.1 p2.2 B := by
    rw [← hXB1, hB, hXB2]
  ext1
  · exact hX
  · apply Equiv.ext
    intro i
    by_cases hbr : i ∈ crossOf p1.1 p1.2 A ∪ crossOf p1.1 p1.2 B
    · exact hbridge i hbr
    · rw [Finset.mem_union, not_or] at hbr
      by_cases hiA : i ∈ A
      · have hd1 : i ∈ A \ crossOf p1.1 p1.2 A := Finset.mem_sdiff.mpr ⟨hiA, hbr.1⟩
        have hd2 : i ∈ A \ crossOf p2.1 p2.2 A := hXAB_A ▸ hd1
        rw [← hqA1 i hd1, hA, hqA2 i hd2]
      · by_cases hiB : i ∈ B
        · have hd1 : i ∈ B \ crossOf p1.1 p1.2 B := Finset.mem_sdiff.mpr ⟨hiB, hbr.2⟩
          have hd2 : i ∈ B \ crossOf p2.1 p2.2 B := hXAB_B ▸ hd1
          rw [← hqB1 i hd1, hB, hqB2 i hd2]
        · have hiS : i ∉ S := fun hiS => by
            rw [← hAB, Finset.mem_union] at hiS
            exact hiS.elim hiA hiB
          have hp1' := (Finset.mem_filter.mp hp1).2.2.2.1
          have hp2' := (Finset.mem_filter.mp hp2).2.2.2.1
          rw [hp1'.2.2.1 i hiS, hp2'.2.2.1 i hiS]

lemma bridge_card_eq {V : Type} [Fintype V] [DecidableEq V]
    {C : Finset (Finset V)} {S A B : Finset V} {k : ℕ}
    (hDisj : Disjoint A B) (hAB : A ∪ B = S)
    {p : Finset V × Equiv.Perm V} (hp : p ∈ GoodTree C S k) :
    (p.1 ∩ A).card + (p.1 ∩ B).card = k ∧
      (p.1 ∩ A) ⊆ crossOf p.1 p.2 A ∧ (p.1 ∩ B) ⊆ crossOf p.1 p.2 B ∧
      (crossOf p.1 p.2 A).card - (p.1 ∩ A).card = (crossOf p.1 p.2 B).card - (p.1 ∩ B).card ∧
      (∀ i ∈ crossOf p.1 p.2 A \ p.1, p.2 i ∈ crossOf p.1 p.2 B \ p.1) ∧
      (∀ j ∈ crossOf p.1 p.2 B \ p.1, p.2 j ∈ crossOf p.1 p.2 A \ p.1) := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hXS := hp'.1
  have hXk := hp'.2.1
  have hpi := hp'.2.2.1
  have hAS : A ⊆ S := hAB ▸ Finset.subset_union_left
  have hBS : B ⊆ S := hAB ▸ Finset.subset_union_right
  have hsum : (p.1 ∩ A).card + (p.1 ∩ B).card = k := by
    have hdisjX : Disjoint (p.1 ∩ A) (p.1 ∩ B) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hDisj
    have hu : p.1 ∩ A ∪ p.1 ∩ B = p.1 := by
      rw [← Finset.inter_union_distrib_left, hAB, Finset.inter_eq_left.mpr hXS]
    rw [← Finset.card_union_of_disjoint hdisjX, hu, hXk]
  have hsubA : p.1 ∩ A ⊆ crossOf p.1 p.2 A := fun i hi => by
    rw [Finset.mem_inter] at hi
    exact Finset.mem_filter.mpr ⟨hi.2, Or.inl hi.1⟩
  have hsubB : p.1 ∩ B ⊆ crossOf p.1 p.2 B := fun i hi => by
    rw [Finset.mem_inter] at hi
    exact Finset.mem_filter.mpr ⟨hi.2, Or.inl hi.1⟩
  have hmapA : ∀ i ∈ crossOf p.1 p.2 A \ p.1, p.2 i ∈ crossOf p.1 p.2 B \ p.1 := by
    intro i hi
    rw [Finset.mem_sdiff, crossOf, Finset.mem_filter] at hi
    rcases hi with ⟨⟨hiA, hcond⟩, hiX⟩
    have hqnotinA : p.2 i ∉ A := hcond.elim (fun h => False.elim (hiX h)) id
    obtain ⟨hqS, hqX, _⟩ := isTreePartialInv_compl hpi (hAS hiA) hiX
    rw [← hAB, Finset.mem_union] at hqS
    have hqB : p.2 i ∈ B := hqS.resolve_left hqnotinA
    have hi_notB : i ∉ B := Finset.disjoint_left.mp hDisj hiA
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hqB, Or.inr ?_⟩, hqX⟩
    rw [hpi.1 i]
    exact hi_notB
  have hmapB : ∀ j ∈ crossOf p.1 p.2 B \ p.1, p.2 j ∈ crossOf p.1 p.2 A \ p.1 := by
    intro j hj
    rw [Finset.mem_sdiff, crossOf, Finset.mem_filter] at hj
    rcases hj with ⟨⟨hjB, hcond⟩, hjX⟩
    have hqnotinB : p.2 j ∉ B := hcond.elim (fun h => False.elim (hjX h)) id
    obtain ⟨hqS, hqX, _⟩ := isTreePartialInv_compl hpi (hBS hjB) hjX
    rw [← hAB, Finset.mem_union] at hqS
    have hqA : p.2 j ∈ A := hqS.resolve_right hqnotinB
    have hj_notA : j ∉ A := Finset.disjoint_right.mp hDisj hjB
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hqA, Or.inr ?_⟩, hqX⟩
    rw [hpi.1 j]
    exact hj_notA
  have hbij : (crossOf p.1 p.2 A \ p.1).card = (crossOf p.1 p.2 B \ p.1).card := by
    refine Finset.card_bij (fun i _ => p.2 i) hmapA (fun _ _ _ _ h => p.2.injective h)
      (fun j hj => ⟨p.2 j, hmapB j hj, hpi.1 j⟩)
  have hsdA : crossOf p.1 p.2 A \ p.1 = crossOf p.1 p.2 A \ (p.1 ∩ A) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_inter, crossOf, Finset.mem_filter]
    tauto
  have hsdB : crossOf p.1 p.2 B \ p.1 = crossOf p.1 p.2 B \ (p.1 ∩ B) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_inter, crossOf, Finset.mem_filter]
    tauto
  have hcA := Finset.card_sdiff_of_subset hsubA
  have hcB := Finset.card_sdiff_of_subset hsubB
  rw [← hsdA] at hcA
  rw [← hsdB, ← hbij] at hcB
  exact ⟨hsum, hsubA, hsubB, by omega, hmapA, hmapB⟩

lemma twoMax_congr {V : Type} [LinearOrder V] {S T : Finset V} (h : S = T)
    (hS : S.card = 2) (hT : T.card = 2) : twoMax S hS = twoMax T hT := by
  subst h; rfl

lemma two_split_of_b {V : Type} [LinearOrder V]
    {Z Y : Finset V} (hZ : Z.card = 2) (hYZ : Y ⊆ Z) (hY1 : Y.card = 1) :
    let b := decide (twoMin Z hZ ∈ Y)
    (b = true → Y = {twoMin Z hZ} ∧ twoMax Z hZ ∈ Z \ Y) ∧
    (b = false → Y = {twoMax Z hZ} ∧ twoMin Z hZ ∈ Z \ Y) := by
  intro b
  have hlt : twoMin Z hZ < twoMax Z hZ := twoMin_lt_twoMax Z hZ
  have hmem_min := twoMin_mem Z hZ
  have hmem_max := twoMax_mem Z hZ
  have hY_eq : ∀ y ∈ Y, y = twoMin Z hZ ∨ y = twoMax Z hZ := fun y hy =>
    eq_twoMin_or_twoMax Z hZ (hYZ hy)
  obtain ⟨y0, hy0⟩ := Finset.card_eq_one.mp hY1
  have hy0_mem : y0 ∈ Y := by rw [hy0]; exact Finset.mem_singleton_self y0
  rcases hY_eq y0 hy0_mem with rfl | rfl
  · have hb : b = true := by simp [b, hy0]
    refine ⟨fun _ => ⟨hy0, Finset.mem_sdiff.mpr ⟨hmem_max, by simp [hy0, hlt.ne.symm]⟩⟩,
      fun h => by simp [hb] at h⟩
  · have hb : b = false := by simp [b, hy0, hlt.ne]
    refine ⟨fun h => by simp [hb] at h,
      fun _ => ⟨hy0, Finset.mem_sdiff.mpr ⟨hmem_min, by simp [hy0, hlt.ne]⟩⟩⟩

lemma goodTree_one_le {V : Type} [Fintype V] [DecidableEq V]
    {C : Finset (Finset V)} {S : Finset V} (hS : S.card = 1) :
    (GoodTree C S 1).card ≤ 1 := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS
  have hsub : GoodTree C {v} 1 ⊆ {({v}, (1 : Equiv.Perm V))} := by
    intro ⟨X, q⟩ hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hX : X = {v} := Finset.eq_of_subset_of_card_le hp'.1 (by simp [hp'.2.1])
    have hq : q = 1 := by
      apply Equiv.ext
      intro i
      by_cases hiv : i = v
      · rw [hiv]; exact hp'.2.2.1.2.1 v (by simp [hX])
      · exact hp'.2.2.1.2.2.1 i (by simp [hiv])
    simp [hX, hq]
  exact (Finset.card_le_card hsub).trans (by simp)

lemma goodTree_even_even_zero {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    {C : Finset (Finset V)} {S A B : Finset V}
    (hAC : A ∈ C) (hBC : B ∈ C) (hDisj : Disjoint A B) (hAB : A ∪ B = S)
    {a0 a2 b0 b2 : ℕ}
    (ha0 : (GoodTree C A 0).card ≤ a0) (ha2 : (GoodTree C A 2).card ≤ a2)
    (hb0 : (GoodTree C B 0).card ≤ b0) (hb2 : (GoodTree C B 2).card ≤ b2)
    (hAev : ∃ i, A.card = 2 * i) (hBev : ∃ j, B.card = 2 * j) :
    (GoodTree C S 0).card ≤ a0 * b0 + 2 * a2 * b2 := by
  have hAS : A ⊆ S := hAB ▸ Finset.subset_union_left
  have hBS : B ⊆ S := hAB ▸ Finset.subset_union_right
  let F : {p // p ∈ GoodTree C S 0} →
      ({p // p ∈ GoodTree C A 0} × {p // p ∈ GoodTree C B 0}) ⊕
      (Bool × {p // p ∈ GoodTree C A 2} × {p // p ∈ GoodTree C B 2}) := fun ⟨p, hp⟩ =>
    let rA := restPair A S p
    let rB := restPair B S p
    have hmrA := restPair_mem hp hAC hAS
    have hmrB := restPair_mem hp hBC hBS
    have hbr := bridge_card_eq hDisj hAB hp
    have hparA := goodTree_parity hmrA.1
    have hparB := goodTree_parity hmrB.1
    have hX0 : (p.1 ∩ A).card = 0 ∧ (p.1 ∩ B).card = 0 := by omega
    have hc_eq : (crossOf p.1 p.2 A).card = (crossOf p.1 p.2 B).card := by omega
    have hA_cases : (crossOf p.1 p.2 A).card = 0 ∨ (crossOf p.1 p.2 A).card = 2 := by
      rcases hAev with ⟨i, hi⟩; rcases hparA with ⟨mA, hmA⟩; have := hmrA.2.2.1; omega
    if hA0 : (crossOf p.1 p.2 A).card = 0 then
      have hB0 : (crossOf p.1 p.2 B).card = 0 := hc_eq ▸ hA0
      Sum.inl (⟨rA, hA0 ▸ hmrA.1⟩, ⟨rB, hB0 ▸ hmrB.1⟩)
    else
      have hA2 : (crossOf p.1 p.2 A).card = 2 := hA_cases.resolve_left hA0
      have hB2 : (crossOf p.1 p.2 B).card = 2 := hc_eq ▸ hA2
      let tag := decide (p.2 (twoMin (crossOf p.1 p.2 A) hA2) = twoMin (crossOf p.1 p.2 B) hB2)
      Sum.inr (tag, ⟨rA, hA2 ▸ hmrA.1⟩, ⟨rB, hB2 ▸ hmrB.1⟩)
  have hFinj : Function.Injective F := by
    intro ⟨p1, hp1⟩ ⟨p2, hp2⟩ hEq
    have hmrA1 := restPair_mem hp1 hAC hAS
    have hmrB1 := restPair_mem hp1 hBC hBS
    have hmrA2 := restPair_mem hp2 hAC hAS
    have hmrB2 := restPair_mem hp2 hBC hBS
    have hbr1 := bridge_card_eq hDisj hAB hp1
    have hbr2 := bridge_card_eq hDisj hAB hp2
    have hparA1 := goodTree_parity hmrA1.1
    have hparB1 := goodTree_parity hmrB1.1
    have hparA2 := goodTree_parity hmrA2.1
    have hparB2 := goodTree_parity hmrB2.1
    have hX1_e : p1.1 = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hp1).2.2.1
    have hX2_e : p2.1 = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hp2).2.2.1
    have hX12 : p1.1 = p2.1 := hX1_e.trans hX2_e.symm
    dsimp only [F] at hEq
    by_cases h10 : (crossOf p1.1 p1.2 A).card = 0 <;> by_cases h20 : (crossOf p2.1 p2.2 A).card = 0
    · rw [dite_pos' h10, dite_pos' h20] at hEq
      obtain ⟨hA, hB⟩ := Prod.ext_iff.mp (Sum.inl.inj hEq)
      have hA' := congrArg Subtype.val hA
      have hB' := congrArg Subtype.val hB
      change restPair A S p1 = restPair A S p2 at hA'
      change restPair B S p1 = restPair B S p2 at hB'
      apply Subtype.ext
      refine reconstruct_eq hAB hp1 hp2 hA' hB' hAC hBC hAS hBS hX12 (fun i hi => ?_)
      have hX0 : (p1.1 ∩ A).card = 0 ∧ (p1.1 ∩ B).card = 0 := by omega
      have hB10 : (crossOf p1.1 p1.2 B).card = 0 := by omega
      rw [Finset.card_eq_zero.mp h10, Finset.card_eq_zero.mp hB10, Finset.union_empty] at hi
      exact False.elim (Finset.notMem_empty _ hi)
    · rw [dite_pos' h10, dite_neg' h20] at hEq
      cases hEq
    · rw [dite_neg' h10, dite_pos' h20] at hEq
      cases hEq
    · rw [dite_neg' h10, dite_neg' h20] at hEq
      have htmp := Prod.ext_iff.mp (Sum.inr.inj hEq)
      have htag := htmp.1
      have hA' := congrArg Subtype.val (Prod.ext_iff.mp htmp.2).1
      have hB' := congrArg Subtype.val (Prod.ext_iff.mp htmp.2).2
      change restPair A S p1 = restPair A S p2 at hA'
      change restPair B S p1 = restPair B S p2 at hB'
      have hXA_eq : crossOf p1.1 p1.2 A = crossOf p2.1 p2.2 A := by rw [← hmrA1.2.1, hA', hmrA2.2.1]
      have hXB_eq : crossOf p1.1 p1.2 B = crossOf p2.1 p2.2 B := by rw [← hmrB1.2.1, hB', hmrB2.2.1]
      have hA2_1 : (crossOf p1.1 p1.2 A).card = 2 := by
        rcases hAev with ⟨ia, hia⟩; rcases hparA1 with ⟨m1, hm1⟩; have := hmrA1.2.2.1; omega
      have hB2_1 : (crossOf p1.1 p1.2 B).card = 2 := by
        rcases hBev with ⟨ib, hib⟩; rcases hparB1 with ⟨m1, hm1⟩
        have hX0 : (p1.1 ∩ A).card = 0 ∧ (p1.1 ∩ B).card = 0 := by omega
        omega
      have hA2_2 : (crossOf p2.1 p2.2 A).card = 2 := by rw [← hXA_eq]; exact hA2_1
      have hB2_2 : (crossOf p2.1 p2.2 B).card = 2 := by rw [← hXB_eq]; exact hB2_1
      change decide (p1.2 (twoMin (crossOf p1.1 p1.2 A) hA2_1) = twoMin (crossOf p1.1 p1.2 B) hB2_1) =
        decide (p2.2 (twoMin (crossOf p2.1 p2.2 A) hA2_2) = twoMin (crossOf p2.1 p2.2 B) hB2_2) at htag
      let a1 := twoMin (crossOf p1.1 p1.2 A) hA2_1
      let a2' := twoMax (crossOf p1.1 p1.2 A) hA2_1
      let b1' := twoMin (crossOf p1.1 p1.2 B) hB2_1
      let b2' := twoMax (crossOf p1.1 p1.2 B) hB2_1
      have hma1 : a1 ∈ crossOf p1.1 p1.2 A := twoMin_mem _ _
      have hma2 : a2' ∈ crossOf p1.1 p1.2 A := twoMax_mem _ _
      have hltA : a1 ≠ a2' := (twoMin_lt_twoMax _ _).ne
      have hq1_in : ∀ x ∈ crossOf p1.1 p1.2 A, p1.2 x ∈ crossOf p1.1 p1.2 B := fun x hx => by
        have hx' : x ∈ crossOf p1.1 p1.2 A \ p1.1 := Finset.mem_sdiff.mpr ⟨hx, hX1_e ▸ Finset.notMem_empty _⟩
        exact (Finset.mem_sdiff.mp (hbr1.2.2.2.2.1 x hx')).1
      have hq2_in : ∀ x ∈ crossOf p2.1 p2.2 A, p2.2 x ∈ crossOf p2.1 p2.2 B := fun x hx => by
        have hx' : x ∈ crossOf p2.1 p2.2 A \ p2.1 := Finset.mem_sdiff.mpr ⟨hx, hX2_e ▸ Finset.notMem_empty _⟩
        exact (Finset.mem_sdiff.mp (hbr2.2.2.2.2.1 x hx')).1
      have hq_a1 : p1.2 a1 = p2.2 a1 := by
        have hm1 : p1.2 a1 ∈ crossOf p1.1 p1.2 B := hq1_in a1 hma1
        have hm2 : p2.2 a1 ∈ crossOf p1.1 p1.2 B := hXB_eq ▸ hq2_in a1 (hXA_eq ▸ hma1)
        by_cases hc : p1.2 a1 = b1'
        · have hc2 : p2.2 a1 = twoMin (crossOf p2.1 p2.2 B) hB2_2 := by
            have hd : decide (p1.2 (twoMin (crossOf p1.1 p1.2 A) hA2_1) = twoMin (crossOf p1.1 p1.2 B) hB2_1) = true := by
              simpa [a1, b1'] using hc
            rw [htag] at hd
            have := of_decide_eq_true hd
            dsimp only [a1]
            rw [twoMin_congr hXA_eq hA2_1 hA2_2]
            exact this
          rw [hc, hc2]
          dsimp only [b1']
          exact twoMin_congr hXB_eq hB2_1 hB2_2
        · have h1b : p1.2 a1 = b2' := (eq_twoMin_or_twoMax _ hB2_1 hm1).resolve_left hc
          have hc2 : p2.2 a1 ≠ twoMin (crossOf p2.1 p2.2 B) hB2_2 := by
            have hd : decide (p1.2 (twoMin (crossOf p1.1 p1.2 A) hA2_1) = twoMin (crossOf p1.1 p1.2 B) hB2_1) = false := by
              simpa [a1, b1'] using hc
            rw [htag] at hd
            have := of_decide_eq_false hd
            intro heq
            apply this
            rw [← twoMin_congr hXA_eq hA2_1 hA2_2]
            exact heq
          have hm2' : p2.2 a1 ∈ crossOf p2.1 p2.2 B := by rw [← hXB_eq]; exact hm2
          have h2b : p2.2 a1 = twoMax (crossOf p2.1 p2.2 B) hB2_2 :=
            (eq_twoMin_or_twoMax _ hB2_2 hm2').resolve_left hc2
          rw [h1b, h2b]
          dsimp only [b2']
          exact twoMax_congr hXB_eq hB2_1 hB2_2
      have hq_a2 : p1.2 a2' = p2.2 a2' := by
        have hm1 : p1.2 a2' ∈ crossOf p1.1 p1.2 B := hq1_in a2' hma2
        have hm2 : p2.2 a2' ∈ crossOf p1.1 p1.2 B := hXB_eq ▸ hq2_in a2' (hXA_eq ▸ hma2)
        have hne1 : p1.2 a2' ≠ p1.2 a1 := fun h => hltA (p1.2.injective h.symm)
        have hne2 : p2.2 a2' ≠ p2.2 a1 := fun h => hltA (p2.2.injective h.symm)
        rw [← hq_a1] at hne2
        rcases eq_twoMin_or_twoMax _ hB2_1 (hq1_in a1 hma1) with h11 | h11
        · have h1a2 : p1.2 a2' = b2' := (eq_twoMin_or_twoMax _ hB2_1 hm1).resolve_left (h11 ▸ hne1)
          have h2a2 : p2.2 a2' = b2' := (eq_twoMin_or_twoMax _ hB2_1 hm2).resolve_left (h11 ▸ hne2)
          exact h1a2.trans h2a2.symm
        · have h1a2 : p1.2 a2' = b1' := (eq_twoMin_or_twoMax _ hB2_1 hm1).resolve_right (h11 ▸ hne1)
          have h2a2 : p2.2 a2' = b1' := (eq_twoMin_or_twoMax _ hB2_1 hm2).resolve_right (h11 ▸ hne2)
          exact h1a2.trans h2a2.symm
      apply Subtype.ext
      refine reconstruct_eq hAB hp1 hp2 hA' hB' hAC hBC hAS hBS hX12 (fun i hi => ?_)
      rw [Finset.mem_union] at hi
      rcases hi with hiA | hiB
      · rcases eq_twoMin_or_twoMax _ hA2_1 hiA with rfl | rfl <;> [exact hq_a1; exact hq_a2]
      · have hB_eq : p1.2 i ∈ crossOf p1.1 p1.2 A := by
          have hi' : i ∈ crossOf p1.1 p1.2 B \ p1.1 := Finset.mem_sdiff.mpr ⟨hiB, hX1_e ▸ Finset.notMem_empty _⟩
          exact (Finset.mem_sdiff.mp (hbr1.2.2.2.2.2 i hi')).1
        have hp1pi := (Finset.mem_filter.mp hp1).2.2.2.1
        have hp2pi := (Finset.mem_filter.mp hp2).2.2.2.1
        rcases eq_twoMin_or_twoMax _ hA2_1 hB_eq with hia | hia
        · have hinv : p2.2 (p1.2 i) = p1.2 (p1.2 i) := by rw [hia, hq_a1]
          rw [hp1pi.1 i] at hinv
          exact ((hp2pi.1 (p1.2 i)).symm.trans (congrArg p2.2 hinv))
        · have hinv : p2.2 (p1.2 i) = p1.2 (p1.2 i) := by rw [hia, hq_a2]
          rw [hp1pi.1 i] at hinv
          exact ((hp2pi.1 (p1.2 i)).symm.trans (congrArg p2.2 hinv))
  have hle := Fintype.card_le_of_injective F hFinj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hle
  have hmul1 : (GoodTree C A 0).card * (GoodTree C B 0).card ≤ a0 * b0 := Nat.mul_le_mul ha0 hb0
  have hmul2 : (GoodTree C A 2).card * (GoodTree C B 2).card ≤ a2 * b2 := Nat.mul_le_mul ha2 hb2
  nlinarith

lemma two_split_inter_eq {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    {X1 X2 A Z1 Z2 : Finset V} (hZ_eq : Z1 = Z2) (hZ1 : Z1.card = 2) (hZ2 : Z2.card = 2)
    (h1Z : X1 ∩ A ⊆ Z1) (h2Z : X2 ∩ A ⊆ Z2)
    (hc1 : (X1 ∩ A).card = 1) (hc2 : (X2 ∩ A).card = 1)
    (hZA : Z1 ⊆ A)
    (hb : decide (twoMin Z1 hZ1 ∈ X1) = decide (twoMin Z2 hZ2 ∈ X2)) :
    X1 ∩ A = X2 ∩ A := by
  subst hZ_eq
  have hmA : twoMin Z1 hZ1 ∈ A := hZA (twoMin_mem Z1 hZ1)
  have hlt : twoMin Z1 hZ1 < twoMax Z1 hZ1 := twoMin_lt_twoMax Z1 hZ1
  obtain ⟨y1, hy1⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨y2, hy2⟩ := Finset.card_eq_one.mp hc2
  have hy1m : y1 ∈ X1 ∩ A := by rw [hy1]; exact Finset.mem_singleton_self y1
  have hy2m : y2 ∈ X2 ∩ A := by rw [hy2]; exact Finset.mem_singleton_self y2
  rcases eq_twoMin_or_twoMax Z1 hZ1 (h1Z hy1m) with rfl | rfl <;>
    rcases eq_twoMin_or_twoMax Z1 hZ1 (h2Z hy2m) with h2 | h2
  · rw [hy1, hy2, h2]
  · exfalso
    have hm1 : twoMin Z1 hZ1 ∈ X1 := (Finset.mem_inter.mp hy1m).1
    have hm2 : twoMin Z1 hZ1 ∉ X2 := fun hm2 => by
      have hm2' : twoMin Z1 hZ1 ∈ X2 ∩ A := Finset.mem_inter.mpr ⟨hm2, hmA⟩
      rw [hy2, Finset.mem_singleton, h2] at hm2'
      exact hlt.ne hm2'
    have hb1 : decide (twoMin Z1 hZ1 ∈ X1) = true := decide_eq_true hm1
    have hb2 : decide (twoMin Z1 hZ2 ∈ X2) = false := decide_eq_false hm2
    rw [hb, hb2] at hb1
    exact Bool.false_ne_true hb1
  · exfalso
    have hm2 : twoMin Z1 hZ1 ∈ X2 := by
      have hm2' : y2 ∈ X2 ∩ A := hy2m
      rw [h2] at hm2'
      exact (Finset.mem_inter.mp hm2').1
    have hm1 : twoMin Z1 hZ1 ∉ X1 := fun hm1 => by
      have hm1' : twoMin Z1 hZ1 ∈ X1 ∩ A := Finset.mem_inter.mpr ⟨hm1, hmA⟩
      rw [hy1, Finset.mem_singleton] at hm1'
      exact hlt.ne hm1'
    have hb1 : decide (twoMin Z1 hZ1 ∈ X1) = false := decide_eq_false hm1
    have hb2 : decide (twoMin Z1 hZ2 ∈ X2) = true := decide_eq_true hm2
    rw [hb, hb2] at hb1
    exact Bool.false_ne_true hb1.symm
  · rw [hy1, hy2, h2]

lemma crossOf_sdiff_uniq {V : Type} [Fintype V] [DecidableEq V]
    {X A : Finset V} {q : Equiv.Perm V}
    (hc : (crossOf X q A).card = 2) (hsub : X ∩ A ⊆ crossOf X q A) (hc1 : (X ∩ A).card = 1) :
    ∃ e ∈ crossOf X q A \ X, ∀ x ∈ crossOf X q A \ X, x = e := by
  have hsd : crossOf X q A \ X = crossOf X q A \ (X ∩ A) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, crossOf, Finset.mem_filter]
    tauto
  have hce : (crossOf X q A \ X).card = 1 := by
    rw [hsd, Finset.card_sdiff_of_subset hsub, hc, hc1]
  exact Finset.card_eq_one.mp hce |>.elim (fun e he => ⟨e, by simp [he], fun x hx => by simp [he] at hx; exact hx⟩)

lemma goodTree_even_even_two {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    {C : Finset (Finset V)} {S A B : Finset V}
    (hAC : A ∈ C) (hBC : B ∈ C) (hDisj : Disjoint A B) (hAB : A ∪ B = S)
    {a0 a2 b0 b2 : ℕ}
    (ha0 : (GoodTree C A 0).card ≤ a0) (ha2 : (GoodTree C A 2).card ≤ a2)
    (hb0 : (GoodTree C B 0).card ≤ b0) (hb2 : (GoodTree C B 2).card ≤ b2)
    (hAev : ∃ i, A.card = 2 * i) (hBev : ∃ j, B.card = 2 * j) :
    (GoodTree C S 2).card ≤ a0 * b2 + a2 * b0 + 4 * a2 * b2 := by
  have hAS : A ⊆ S := hAB ▸ Finset.subset_union_left
  have hBS : B ⊆ S := hAB ▸ Finset.subset_union_right
  let F : {p // p ∈ GoodTree C S 2} →
      ({p // p ∈ GoodTree C A 0} × {p // p ∈ GoodTree C B 2}) ⊕
      ({p // p ∈ GoodTree C A 2} × {p // p ∈ GoodTree C B 0}) ⊕
      ((Bool × Bool) × {p // p ∈ GoodTree C A 2} × {p // p ∈ GoodTree C B 2}) := fun ⟨p, hp⟩ =>
    let rA := restPair A S p
    let rB := restPair B S p
    have hmrA := restPair_mem hp hAC hAS
    have hmrB := restPair_mem hp hBC hBS
    have hbr := bridge_card_eq hDisj hAB hp
    have hparA := goodTree_parity hmrA.1
    have hparB := goodTree_parity hmrB.1
    have hA_cases : (crossOf p.1 p.2 A).card = 0 ∨ (crossOf p.1 p.2 A).card = 2 := by
      rcases hAev with ⟨i, hi⟩; rcases hparA with ⟨mA, hmA⟩; have := hmrA.2.2.1; omega
    have hB_cases : (crossOf p.1 p.2 B).card = 0 ∨ (crossOf p.1 p.2 B).card = 2 := by
      rcases hBev with ⟨j, hj⟩; rcases hparB with ⟨mB, hmB⟩; have := hmrB.2.2.1; omega
    if hA0 : (crossOf p.1 p.2 A).card = 0 then
      have hB2 : (crossOf p.1 p.2 B).card = 2 := by
        have hXA0 : (p.1 ∩ A).card = 0 := by have := Finset.card_le_card hbr.2.1; omega
        have hXB2 : (p.1 ∩ B).card = 2 := by omega
        have := Finset.card_le_card hbr.2.2.1
        rcases hB_cases with h | h <;> [omega; exact h]
      Sum.inl (⟨rA, hA0 ▸ hmrA.1⟩, ⟨rB, hB2 ▸ hmrB.1⟩)
    else if hB0 : (crossOf p.1 p.2 B).card = 0 then
      have hA2 : (crossOf p.1 p.2 A).card = 2 := hA_cases.resolve_left hA0
      Sum.inr (Sum.inl (⟨rA, hA2 ▸ hmrA.1⟩, ⟨rB, hB0 ▸ hmrB.1⟩))
    else
      have hA2 : (crossOf p.1 p.2 A).card = 2 := hA_cases.resolve_left hA0
      have hB2 : (crossOf p.1 p.2 B).card = 2 := hB_cases.resolve_left hB0
      let bA := decide (twoMin (crossOf p.1 p.2 A) hA2 ∈ p.1)
      let bB := decide (twoMin (crossOf p.1 p.2 B) hB2 ∈ p.1)
      Sum.inr (Sum.inr ((bA, bB), ⟨rA, hA2 ▸ hmrA.1⟩, ⟨rB, hB2 ▸ hmrB.1⟩))
  have hFinj : Function.Injective F := by
    intro ⟨p1, hp1⟩ ⟨p2, hp2⟩ hEq
    have hmrA1 := restPair_mem hp1 hAC hAS
    have hmrB1 := restPair_mem hp1 hBC hBS
    have hmrA2 := restPair_mem hp2 hAC hAS
    have hmrB2 := restPair_mem hp2 hBC hBS
    have hbr1 := bridge_card_eq hDisj hAB hp1
    have hbr2 := bridge_card_eq hDisj hAB hp2
    have hparA1 := goodTree_parity hmrA1.1
    have hparB1 := goodTree_parity hmrB1.1
    have hparA2 := goodTree_parity hmrA2.1
    have hparB2 := goodTree_parity hmrB2.1
    have hp1' := (Finset.mem_filter.mp hp1).2
    have hp2' := (Finset.mem_filter.mp hp2).2
    have hA_cases1 : (crossOf p1.1 p1.2 A).card = 0 ∨ (crossOf p1.1 p1.2 A).card = 2 := by
      rcases hAev with ⟨i, hi⟩; rcases hparA1 with ⟨mA, hmA⟩; have := hmrA1.2.2.1; omega
    have hB_cases1 : (crossOf p1.1 p1.2 B).card = 0 ∨ (crossOf p1.1 p1.2 B).card = 2 := by
      rcases hBev with ⟨j, hj⟩; rcases hparB1 with ⟨mB, hmB⟩; have := hmrB1.2.2.1; omega
    have hA_cases2 : (crossOf p2.1 p2.2 A).card = 0 ∨ (crossOf p2.1 p2.2 A).card = 2 := by
      rcases hAev with ⟨i, hi⟩; rcases hparA2 with ⟨mA, hmA⟩; have := hmrA2.2.2.1; omega
    have hB_cases2 : (crossOf p2.1 p2.2 B).card = 0 ∨ (crossOf p2.1 p2.2 B).card = 2 := by
      rcases hBev with ⟨j, hj⟩; rcases hparB2 with ⟨mB, hmB⟩; have := hmrB2.2.2.1; omega
    dsimp only [F] at hEq
    by_cases h1A0 : (crossOf p1.1 p1.2 A).card = 0
    · rw [dite_pos' h1A0] at hEq
      by_cases h2A0 : (crossOf p2.1 p2.2 A).card = 0
      · rw [dite_pos' h2A0] at hEq
        obtain ⟨hA, hB⟩ := Prod.ext_iff.mp (Sum.inl.inj hEq)
        have hA' := congrArg Subtype.val hA
        have hB' := congrArg Subtype.val hB
        change restPair A S p1 = restPair A S p2 at hA'
        change restPair B S p1 = restPair B S p2 at hB'
        have hXB_eq : crossOf p1.1 p1.2 B = crossOf p2.1 p2.2 B := by rw [← hmrB1.2.1, hB', hmrB2.2.1]
        have hXA10_card : (p1.1 ∩ A).card = 0 := by have := Finset.card_le_card hbr1.2.1; omega
        have hXA20_card : (p2.1 ∩ A).card = 0 := by have := Finset.card_le_card hbr2.2.1; omega
        have hXA10 : p1.1 ∩ A = ∅ := Finset.card_eq_zero.mp hXA10_card
        have hXA20 : p2.1 ∩ A = ∅ := Finset.card_eq_zero.mp hXA20_card
        have hB2_1 : (crossOf p1.1 p1.2 B).card = 2 := by
          have := hbr1.1
          have := Finset.card_le_card hbr1.2.2.1
          rcases hB_cases1 with h | h <;> [omega; exact h]
        have hB2_2 : (crossOf p2.1 p2.2 B).card = 2 := by
          have := hbr2.1
          have := Finset.card_le_card hbr2.2.2.1
          rcases hB_cases2 with h | h <;> [omega; exact h]
        have hX1_B : p1.1 = crossOf p1.1 p1.2 B := by
          have hXB1 : p1.1 ⊆ B := fun x hx => by
            have hxS := hp1'.1 hx; rw [← hAB, Finset.mem_union] at hxS
            exact hxS.resolve_left (fun hxA => by
              have hmem : x ∈ p1.1 ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩
              rw [hXA10] at hmem
              exact Finset.notMem_empty x hmem)
          have hsub : p1.1 ⊆ crossOf p1.1 p1.2 B := fun x hx => Finset.mem_filter.mpr ⟨hXB1 hx, Or.inl hx⟩
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hp1'.2.1, hB2_1])
        have hX2_B : p2.1 = crossOf p2.1 p2.2 B := by
          have hXB2 : p2.1 ⊆ B := fun x hx => by
            have hxS := hp2'.1 hx; rw [← hAB, Finset.mem_union] at hxS
            exact hxS.resolve_left (fun hxA => by
              have hmem : x ∈ p2.1 ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩
              rw [hXA20] at hmem
              exact Finset.notMem_empty x hmem)
          have hsub : p2.1 ⊆ crossOf p2.1 p2.2 B := fun x hx => Finset.mem_filter.mpr ⟨hXB2 hx, Or.inl hx⟩
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hp2'.2.1, hB2_2])
        have hX12 : p1.1 = p2.1 := by rw [hX1_B, hXB_eq, ← hX2_B]
        apply Subtype.ext
        refine reconstruct_eq hAB hp1 hp2 hA' hB' hAC hBC hAS hBS hX12 (fun i hi => ?_)
        rw [Finset.card_eq_zero.mp h1A0, Finset.empty_union] at hi
        have hi1 : i ∈ p1.1 := by rw [hX1_B]; exact hi
        have hi2 : i ∈ p2.1 := by rw [hX2_B, ← hXB_eq]; exact hi
        rw [hp1'.2.2.1.2.1 i hi1, hp2'.2.2.1.2.1 i hi2]
      · rw [dite_neg' h2A0] at hEq
        by_cases h2B0 : (crossOf p2.1 p2.2 B).card = 0
        · rw [dite_pos' h2B0] at hEq; cases hEq
        · rw [dite_neg' h2B0] at hEq; cases hEq
    · rw [dite_neg' h1A0] at hEq
      by_cases h2A0 : (crossOf p2.1 p2.2 A).card = 0
      · rw [dite_pos' h2A0] at hEq
        by_cases h1B0 : (crossOf p1.1 p1.2 B).card = 0
        · rw [dite_pos' h1B0] at hEq; cases hEq
        · rw [dite_neg' h1B0] at hEq; cases hEq
      · rw [dite_neg' h2A0] at hEq
        by_cases h1B0 : (crossOf p1.1 p1.2 B).card = 0 <;> by_cases h2B0 : (crossOf p2.1 p2.2 B).card = 0
        · rw [dite_pos' h1B0, dite_pos' h2B0] at hEq
          obtain ⟨hA, hB⟩ := Prod.ext_iff.mp (Sum.inl.inj (Sum.inr.inj hEq))
          have hA' := congrArg Subtype.val hA
          have hB' := congrArg Subtype.val hB
          change restPair A S p1 = restPair A S p2 at hA'
          change restPair B S p1 = restPair B S p2 at hB'
          have hXA_eq : crossOf p1.1 p1.2 A = crossOf p2.1 p2.2 A := by rw [← hmrA1.2.1, hA', hmrA2.2.1]
          have hXB10 : p1.1 ∩ B = ∅ := Finset.card_eq_zero.mp (by have := Finset.card_le_card hbr1.2.2.1; omega)
          have hXB20 : p2.1 ∩ B = ∅ := Finset.card_eq_zero.mp (by have := Finset.card_le_card hbr2.2.2.1; omega)
          have hA2_1 := hA_cases1.resolve_left h1A0
          have hA2_2 := hA_cases2.resolve_left h2A0
          have hX1_A : p1.1 = crossOf p1.1 p1.2 A := by
            have hXA1 : p1.1 ⊆ A := fun x hx => by
              have hxS := hp1'.1 hx; rw [← hAB, Finset.mem_union] at hxS
              exact hxS.resolve_right (fun hxB => by
                have hmem : x ∈ p1.1 ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩
                rw [hXB10] at hmem
                exact Finset.notMem_empty x hmem)
            have hsub : p1.1 ⊆ crossOf p1.1 p1.2 A := fun x hx => Finset.mem_filter.mpr ⟨hXA1 hx, Or.inl hx⟩
            exact Finset.eq_of_subset_of_card_le hsub (by rw [hp1'.2.1, hA2_1])
          have hX2_A : p2.1 = crossOf p2.1 p2.2 A := by
            have hXA2 : p2.1 ⊆ A := fun x hx => by
              have hxS := hp2'.1 hx; rw [← hAB, Finset.mem_union] at hxS
              exact hxS.resolve_right (fun hxB => by
                have hmem : x ∈ p2.1 ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩
                rw [hXB20] at hmem
                exact Finset.notMem_empty x hmem)
            have hsub : p2.1 ⊆ crossOf p2.1 p2.2 A := fun x hx => Finset.mem_filter.mpr ⟨hXA2 hx, Or.inl hx⟩
            exact Finset.eq_of_subset_of_card_le hsub (by rw [hp2'.2.1, hA2_2])
          have hX12 : p1.1 = p2.1 := by rw [hX1_A, hXA_eq, ← hX2_A]
          apply Subtype.ext
          refine reconstruct_eq hAB hp1 hp2 hA' hB' hAC hBC hAS hBS hX12 (fun i hi => ?_)
          rw [Finset.card_eq_zero.mp h1B0, Finset.union_empty] at hi
          have hi1 : i ∈ p1.1 := by rw [hX1_A]; exact hi
          have hi2 : i ∈ p2.1 := by rw [hX2_A, ← hXA_eq]; exact hi
          rw [hp1'.2.2.1.2.1 i hi1, hp2'.2.2.1.2.1 i hi2]
        · rw [dite_pos' h1B0, dite_neg' h2B0] at hEq; cases hEq
        · rw [dite_neg' h1B0, dite_pos' h2B0] at hEq; cases hEq
        · rw [dite_neg' h1B0, dite_neg' h2B0] at hEq
          have htmp := Prod.ext_iff.mp (Sum.inr.inj (Sum.inr.inj hEq))
          have hb_eq := Prod.ext_iff.mp htmp.1
          have hA' := congrArg Subtype.val (Prod.ext_iff.mp htmp.2).1
          have hB' := congrArg Subtype.val (Prod.ext_iff.mp htmp.2).2
          change restPair A S p1 = restPair A S p2 at hA'
          change restPair B S p1 = restPair B S p2 at hB'
          have hXA_eq : crossOf p1.1 p1.2 A = crossOf p2.1 p2.2 A := by rw [← hmrA1.2.1, hA', hmrA2.2.1]
          have hXB_eq : crossOf p1.1 p1.2 B = crossOf p2.1 p2.2 B := by rw [← hmrB1.2.1, hB', hmrB2.2.1]
          have hA2_1 := hA_cases1.resolve_left h1A0
          have hB2_1 := hB_cases1.resolve_left h1B0
          have hA2_2 := hA_cases2.resolve_left h2A0
          have hB2_2 := hB_cases2.resolve_left h2B0
          have hcA1 : (p1.1 ∩ A).card = 1 ∧ (p1.1 ∩ B).card = 1 := by
            have := hbr1.1
            have := Finset.card_le_card hbr1.2.1
            have := Finset.card_le_card hbr1.2.2.1
            have := hbr1.2.2.2.1
            omega
          have hcA2 : (p2.1 ∩ A).card = 1 ∧ (p2.1 ∩ B).card = 1 := by
            have := hbr2.1
            have := Finset.card_le_card hbr2.2.1
            have := Finset.card_le_card hbr2.2.2.1
            have := hbr2.2.2.2.1
            omega
          have hbA_eq := hb_eq.1
          have hbB_eq := hb_eq.2
          change decide (twoMin (crossOf p1.1 p1.2 A) hA2_1 ∈ p1.1) =
            decide (twoMin (crossOf p2.1 p2.2 A) hA2_2 ∈ p2.1) at hbA_eq
          change decide (twoMin (crossOf p1.1 p1.2 B) hB2_1 ∈ p1.1) =
            decide (twoMin (crossOf p2.1 p2.2 B) hB2_2 ∈ p2.1) at hbB_eq
          have hXintA : p1.1 ∩ A = p2.1 ∩ A :=
            two_split_inter_eq hXA_eq hA2_1 hA2_2 hbr1.2.1 hbr2.2.1 hcA1.1 hcA2.1
              (Finset.filter_subset _ _) hbA_eq
          have hXintB : p1.1 ∩ B = p2.1 ∩ B :=
            two_split_inter_eq hXB_eq hB2_1 hB2_2 hbr1.2.2.1 hbr2.2.2.1 hcA1.2 hcA2.2
              (Finset.filter_subset _ _) hbB_eq
          have hX12 : p1.1 = p2.1 := by
            have h1 : p1.1 = p1.1 ∩ A ∪ p1.1 ∩ B := by
              rw [← Finset.inter_union_distrib_left, hAB, Finset.inter_eq_left.mpr hp1'.1]
            have h2 : p2.1 = p2.1 ∩ A ∪ p2.1 ∩ B := by
              rw [← Finset.inter_union_distrib_left, hAB, Finset.inter_eq_left.mpr hp2'.1]
            rw [h1, hXintA, hXintB, ← h2]
          apply Subtype.ext
          refine reconstruct_eq hAB hp1 hp2 hA' hB' hAC hBC hAS hBS hX12 (fun i hi => ?_)
          by_cases hiX : i ∈ p1.1
          · have hiX2 : i ∈ p2.1 := by rw [← hX12]; exact hiX
            rw [hp1'.2.2.1.2.1 i hiX, hp2'.2.2.1.2.1 i hiX2]
          · have heA1_uniq := crossOf_sdiff_uniq hA2_1 hbr1.2.1 hcA1.1
            have heB1_uniq := crossOf_sdiff_uniq hB2_1 hbr1.2.2.1 hcA1.2
            obtain ⟨eA, heA_mem, heA_uniq⟩ := heA1_uniq
            obtain ⟨eB, heB_mem, heB_uniq⟩ := heB1_uniq
            have heA2_mem : eA ∈ crossOf p2.1 p2.2 A \ p2.1 := by rw [← hXA_eq, ← hX12]; exact heA_mem
            have heB2_mem : eB ∈ crossOf p2.1 p2.2 B \ p2.1 := by rw [← hXB_eq, ← hX12]; exact heB_mem
            rw [Finset.mem_union] at hi
            rcases hi with hiA | hiB
            · have hie : i = eA := heA_uniq i (Finset.mem_sdiff.mpr ⟨hiA, hiX⟩)
              rw [hie]
              have hm2 := hbr2.2.2.2.2.1 eA heA2_mem
              rw [← hXB_eq, ← hX12] at hm2
              rw [heB_uniq _ (hbr1.2.2.2.2.1 eA heA_mem), heB_uniq _ hm2]
            · have hie : i = eB := heB_uniq i (Finset.mem_sdiff.mpr ⟨hiB, hiX⟩)
              rw [hie]
              have hm2 := hbr2.2.2.2.2.2 eB heB2_mem
              rw [← hXA_eq, ← hX12] at hm2
              rw [heA_uniq _ (hbr1.2.2.2.2.2 eB heB_mem), heA_uniq _ hm2]
  have hle := Fintype.card_le_of_injective F hFinj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hle
  have hm1 : (GoodTree C A 0).card * (GoodTree C B 2).card ≤ a0 * b2 := Nat.mul_le_mul ha0 hb2
  have hm2 : (GoodTree C A 2).card * (GoodTree C B 0).card ≤ a2 * b0 := Nat.mul_le_mul ha2 hb0
  have hm3 : (GoodTree C A 2).card * (GoodTree C B 2).card ≤ a2 * b2 := Nat.mul_le_mul ha2 hb2
  nlinarith

lemma goodTree_even_odd_one {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    {C : Finset (Finset V)} {S A B : Finset V}
    (hAC : A ∈ C) (hBC : B ∈ C) (hDisj : Disjoint A B) (hAB : A ∪ B = S)
    {a0 a2 d1 : ℕ}
    (ha0 : (GoodTree C A 0).card ≤ a0) (ha2 : (GoodTree C A 2).card ≤ a2)
    (hd1 : (GoodTree C B 1).card ≤ d1)
    (hAev : ∃ i, A.card = 2 * i) (hBod : ∃ j, B.card = 2 * j + 1) :
    (GoodTree C S 1).card ≤ (a0 + 2 * a2) * d1 := by
  have hAS : A ⊆ S := hAB ▸ Finset.subset_union_left
  have hBS : B ⊆ S := hAB ▸ Finset.subset_union_right
  let F : {p // p ∈ GoodTree C S 1} →
      ({p // p ∈ GoodTree C A 0} × {p // p ∈ GoodTree C B 1}) ⊕
      (Bool × {p // p ∈ GoodTree C A 2} × {p // p ∈ GoodTree C B 1}) := fun ⟨p, hp⟩ =>
    let rA := restPair A S p
    let rB := restPair B S p
    have hmrA := restPair_mem hp hAC hAS
    have hmrB := restPair_mem hp hBC hBS
    have hparA := goodTree_parity hmrA.1
    have hparB := goodTree_parity hmrB.1
    have hA_cases : (crossOf p.1 p.2 A).card = 0 ∨ (crossOf p.1 p.2 A).card = 2 := by
      rcases hAev with ⟨i, hi⟩; rcases hparA with ⟨mA, hmA⟩; have := hmrA.2.2.1; omega
    have hB1 : (crossOf p.1 p.2 B).card = 1 := by
      rcases hBod with ⟨j, hj⟩; rcases hparB with ⟨mB, hmB⟩; have := hmrB.2.2.1; omega
    if hA0 : (crossOf p.1 p.2 A).card = 0 then
      Sum.inl (⟨rA, hA0 ▸ hmrA.1⟩, ⟨rB, hB1 ▸ hmrB.1⟩)
    else
      have hA2 : (crossOf p.1 p.2 A).card = 2 := hA_cases.resolve_left hA0
      let bA := decide (twoMin (crossOf p.1 p.2 A) hA2 ∈ p.1)
      Sum.inr (bA, ⟨rA, hA2 ▸ hmrA.1⟩, ⟨rB, hB1 ▸ hmrB.1⟩)
  have hFinj : Function.Injective F := by
    intro ⟨p1, hp1⟩ ⟨p2, hp2⟩ hEq
    have hmrA1 := restPair_mem hp1 hAC hAS
    have hmrB1 := restPair_mem hp1 hBC hBS
    have hmrA2 := restPair_mem hp2 hAC hAS
    have hmrB2 := restPair_mem hp2 hBC hBS
    have hbr1 := bridge_card_eq hDisj hAB hp1
    have hbr2 := bridge_card_eq hDisj hAB hp2
    have hparA1 := goodTree_parity hmrA1.1
    have hparB1 := goodTree_parity hmrB1.1
    have hparA2 := goodTree_parity hmrA2.1
    have hparB2 := goodTree_parity hmrB2.1
    have hp1' := (Finset.mem_filter.mp hp1).2
    have hp2' := (Finset.mem_filter.mp hp2).2
    have hA_cases1 : (crossOf p1.1 p1.2 A).card = 0 ∨ (crossOf p1.1 p1.2 A).card = 2 := by
      rcases hAev with ⟨i, hi⟩; rcases hparA1 with ⟨mA, hmA⟩; have := hmrA1.2.2.1; omega
    have hA_cases2 : (crossOf p2.1 p2.2 A).card = 0 ∨ (crossOf p2.1 p2.2 A).card = 2 := by
      rcases hAev with ⟨i, hi⟩; rcases hparA2 with ⟨mA, hmA⟩; have := hmrA2.2.2.1; omega
    have hB1_1 : (crossOf p1.1 p1.2 B).card = 1 := by
      rcases hBod with ⟨j, hj⟩; rcases hparB1 with ⟨mB, hmB⟩; have := hmrB1.2.2.1; omega
    have hB1_2 : (crossOf p2.1 p2.2 B).card = 1 := by
      rcases hBod with ⟨j, hj⟩; rcases hparB2 with ⟨mB, hmB⟩; have := hmrB2.2.2.1; omega
    dsimp only [F] at hEq
    by_cases h10 : (crossOf p1.1 p1.2 A).card = 0 <;> by_cases h20 : (crossOf p2.1 p2.2 A).card = 0
    · rw [dite_pos' h10, dite_pos' h20] at hEq
      obtain ⟨hA, hB⟩ := Prod.ext_iff.mp (Sum.inl.inj hEq)
      have hA' := congrArg Subtype.val hA
      have hB' := congrArg Subtype.val hB
      change restPair A S p1 = restPair A S p2 at hA'
      change restPair B S p1 = restPair B S p2 at hB'
      have hXB_eq : crossOf p1.1 p1.2 B = crossOf p2.1 p2.2 B := by rw [← hmrB1.2.1, hB', hmrB2.2.1]
      have hXA10 : p1.1 ∩ A = ∅ := Finset.card_eq_zero.mp (by have := Finset.card_le_card hbr1.2.1; omega)
      have hXA20 : p2.1 ∩ A = ∅ := Finset.card_eq_zero.mp (by have := Finset.card_le_card hbr2.2.1; omega)
      have hX1_B : p1.1 = crossOf p1.1 p1.2 B := by
        have hXB1 : p1.1 ⊆ B := fun x hx => by
          have hxS := hp1'.1 hx; rw [← hAB, Finset.mem_union] at hxS
          exact hxS.resolve_left (fun hxA => by
            have hmem : x ∈ p1.1 ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩
            rw [hXA10] at hmem
            exact Finset.notMem_empty x hmem)
        have hsub : p1.1 ⊆ crossOf p1.1 p1.2 B := fun x hx => Finset.mem_filter.mpr ⟨hXB1 hx, Or.inl hx⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hp1'.2.1, hB1_1])
      have hX2_B : p2.1 = crossOf p2.1 p2.2 B := by
        have hXB2 : p2.1 ⊆ B := fun x hx => by
          have hxS := hp2'.1 hx; rw [← hAB, Finset.mem_union] at hxS
          exact hxS.resolve_left (fun hxA => by
            have hmem : x ∈ p2.1 ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩
            rw [hXA20] at hmem
            exact Finset.notMem_empty x hmem)
        have hsub : p2.1 ⊆ crossOf p2.1 p2.2 B := fun x hx => Finset.mem_filter.mpr ⟨hXB2 hx, Or.inl hx⟩
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hp2'.2.1, hB1_2])
      have hX12 : p1.1 = p2.1 := by rw [hX1_B, hXB_eq, ← hX2_B]
      apply Subtype.ext
      refine reconstruct_eq hAB hp1 hp2 hA' hB' hAC hBC hAS hBS hX12 (fun i hi => ?_)
      rw [Finset.card_eq_zero.mp h10, Finset.empty_union] at hi
      have hi1 : i ∈ p1.1 := by rw [hX1_B]; exact hi
      have hi2 : i ∈ p2.1 := by rw [hX2_B, ← hXB_eq]; exact hi
      rw [hp1'.2.2.1.2.1 i hi1, hp2'.2.2.1.2.1 i hi2]
    · rw [dite_pos' h10, dite_neg' h20] at hEq; cases hEq
    · rw [dite_neg' h10, dite_pos' h20] at hEq; cases hEq
    · rw [dite_neg' h10, dite_neg' h20] at hEq
      have htmp := Prod.ext_iff.mp (Sum.inr.inj hEq)
      have hbA_eq := htmp.1
      have hA' := congrArg Subtype.val (Prod.ext_iff.mp htmp.2).1
      have hB' := congrArg Subtype.val (Prod.ext_iff.mp htmp.2).2
      change restPair A S p1 = restPair A S p2 at hA'
      change restPair B S p1 = restPair B S p2 at hB'
      have hXA_eq : crossOf p1.1 p1.2 A = crossOf p2.1 p2.2 A := by rw [← hmrA1.2.1, hA', hmrA2.2.1]
      have hXB_eq : crossOf p1.1 p1.2 B = crossOf p2.1 p2.2 B := by rw [← hmrB1.2.1, hB', hmrB2.2.1]
      have hA2_1 := hA_cases1.resolve_left h10
      have hA2_2 := hA_cases2.resolve_left h20
      have hc1 : (p1.1 ∩ A).card = 1 ∧ (p1.1 ∩ B).card = 0 := by
        have := hbr1.1
        have := Finset.card_le_card hbr1.2.1
        have := Finset.card_le_card hbr1.2.2.1
        have := hbr1.2.2.2.1
        omega
      have hc2 : (p2.1 ∩ A).card = 1 ∧ (p2.1 ∩ B).card = 0 := by
        have := hbr2.1
        have := Finset.card_le_card hbr2.2.1
        have := Finset.card_le_card hbr2.2.2.1
        have := hbr2.2.2.2.1
        omega
      change decide (twoMin (crossOf p1.1 p1.2 A) hA2_1 ∈ p1.1) =
        decide (twoMin (crossOf p2.1 p2.2 A) hA2_2 ∈ p2.1) at hbA_eq
      have hXintA : p1.1 ∩ A = p2.1 ∩ A :=
        two_split_inter_eq hXA_eq hA2_1 hA2_2 hbr1.2.1 hbr2.2.1 hc1.1 hc2.1
          (Finset.filter_subset _ _) hbA_eq
      have hX1_A : p1.1 = p1.1 ∩ A := by
        have hXB10 : p1.1 ∩ B = ∅ := Finset.card_eq_zero.mp hc1.2
        have hXA1 : p1.1 ⊆ A := fun x hx => by
          have hxS := hp1'.1 hx; rw [← hAB, Finset.mem_union] at hxS
          exact hxS.resolve_right (fun hxB => by
            have hmem : x ∈ p1.1 ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩
            rw [hXB10] at hmem
            exact Finset.notMem_empty x hmem)
        exact (Finset.inter_eq_left.mpr hXA1).symm
      have hX2_A : p2.1 = p2.1 ∩ A := by
        have hXB20 : p2.1 ∩ B = ∅ := Finset.card_eq_zero.mp hc2.2
        have hXA2 : p2.1 ⊆ A := fun x hx => by
          have hxS := hp2'.1 hx; rw [← hAB, Finset.mem_union] at hxS
          exact hxS.resolve_right (fun hxB => by
            have hmem : x ∈ p2.1 ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩
            rw [hXB20] at hmem
            exact Finset.notMem_empty x hmem)
        exact (Finset.inter_eq_left.mpr hXA2).symm
      have hX12 : p1.1 = p2.1 := by rw [hX1_A, hXintA, ← hX2_A]
      apply Subtype.ext
      refine reconstruct_eq hAB hp1 hp2 hA' hB' hAC hBC hAS hBS hX12 (fun i hi => ?_)
      by_cases hiX : i ∈ p1.1
      · have hiX2 : i ∈ p2.1 := by rw [← hX12]; exact hiX
        rw [hp1'.2.2.1.2.1 i hiX, hp2'.2.2.1.2.1 i hiX2]
      · have heA1_uniq := crossOf_sdiff_uniq hA2_1 hbr1.2.1 hc1.1
        obtain ⟨eB, heB⟩ := Finset.card_eq_one.mp hB1_1
        have heB_in : eB ∈ crossOf p1.1 p1.2 B := by rw [heB]; exact Finset.mem_singleton_self eB
        have heB_inB : eB ∈ B := (Finset.mem_filter.mp heB_in).1
        have heB_mem1 : eB ∈ crossOf p1.1 p1.2 B \ p1.1 := by
          refine Finset.mem_sdiff.mpr ⟨heB_in, fun h => ?_⟩
          have hmem : eB ∈ p1.1 ∩ B := Finset.mem_inter.mpr ⟨h, heB_inB⟩
          rw [Finset.card_eq_zero.mp hc1.2] at hmem
          exact Finset.notMem_empty _ hmem
        have heB_uniq : ∀ y ∈ crossOf p1.1 p1.2 B \ p1.1, y = eB := fun y hy => by
          have hy' := (Finset.mem_sdiff.mp hy).1; rw [heB, Finset.mem_singleton] at hy'; exact hy'
        obtain ⟨eA, heA_mem, heA_uniq⟩ := heA1_uniq
        have heA2_mem : eA ∈ crossOf p2.1 p2.2 A \ p2.1 := by rw [← hXA_eq, ← hX12]; exact heA_mem
        have heB2_mem : eB ∈ crossOf p2.1 p2.2 B \ p2.1 := by rw [← hXB_eq, ← hX12]; exact heB_mem1
        rw [Finset.mem_union] at hi
        rcases hi with hiA | hiB
        · have hie : i = eA := heA_uniq i (Finset.mem_sdiff.mpr ⟨hiA, hiX⟩)
          rw [hie]
          have hm2 := hbr2.2.2.2.2.1 eA heA2_mem
          rw [← hXB_eq, ← hX12] at hm2
          rw [heB_uniq _ (hbr1.2.2.2.2.1 eA heA_mem), heB_uniq _ hm2]
        · have hie : i = eB := heB_uniq i (Finset.mem_sdiff.mpr ⟨hiB, hiX⟩)
          rw [hie]
          have hm2 := hbr2.2.2.2.2.2 eB heB2_mem
          rw [← hXA_eq, ← hX12] at hm2
          rw [heA_uniq _ (hbr1.2.2.2.2.2 eB heB_mem1), heA_uniq _ hm2]
  have hle := Fintype.card_le_of_injective F hFinj
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe] at hle
  have hm1 : (GoodTree C A 0).card * (GoodTree C B 1).card ≤ a0 * d1 := Nat.mul_le_mul ha0 hd1
  have hm2 : (GoodTree C A 2).card * (GoodTree C B 1).card ≤ a2 * d1 := Nat.mul_le_mul ha2 hd1
  nlinarith

lemma goodTree_odd_odd_zero {V : Type} [Fintype V] [DecidableEq V]
    {C : Finset (Finset V)} {S A B : Finset V}
    (hAC : A ∈ C) (hBC : B ∈ C) (hDisj : Disjoint A B) (hAB : A ∪ B = S)
    {dA dB : ℕ}
    (hdA : (GoodTree C A 1).card ≤ dA) (hdB : (GoodTree C B 1).card ≤ dB)
    (hAod : ∃ i, A.card = 2 * i + 1) (hBod : ∃ j, B.card = 2 * j + 1) :
    (GoodTree C S 0).card ≤ dA * dB := by
  have hAS : A ⊆ S := hAB ▸ Finset.subset_union_left
  have hBS : B ⊆ S := hAB ▸ Finset.subset_union_right
  let F : {p // p ∈ GoodTree C S 0} →
      {p // p ∈ GoodTree C A 1} × {p // p ∈ GoodTree C B 1} := fun ⟨p, hp⟩ =>
    have hmrA := restPair_mem hp hAC hAS
    have hmrB := restPair_mem hp hBC hBS
    have hparA := goodTree_parity hmrA.1
    have hparB := goodTree_parity hmrB.1
    have hA1 : (crossOf p.1 p.2 A).card = 1 := by
      rcases hAod with ⟨i, hi⟩; rcases hparA with ⟨mA, hmA⟩; have := hmrA.2.2.1; omega
    have hB1 : (crossOf p.1 p.2 B).card = 1 := by
      rcases hBod with ⟨j, hj⟩; rcases hparB with ⟨mB, hmB⟩; have := hmrB.2.2.1; omega
    (⟨restPair A S p, hA1 ▸ hmrA.1⟩, ⟨restPair B S p, hB1 ▸ hmrB.1⟩)
  have hFinj : Function.Injective F := by
    intro ⟨p1, hp1⟩ ⟨p2, hp2⟩ hEq
    have hmrA1 := restPair_mem hp1 hAC hAS
    have hmrB1 := restPair_mem hp1 hBC hBS
    have hmrA2 := restPair_mem hp2 hAC hAS
    have hmrB2 := restPair_mem hp2 hBC hBS
    have hbr1 := bridge_card_eq hDisj hAB hp1
    have hbr2 := bridge_card_eq hDisj hAB hp2
    have hparA1 := goodTree_parity hmrA1.1
    have hparB1 := goodTree_parity hmrB1.1
    have hX1_e : p1.1 = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hp1).2.2.1
    have hX2_e : p2.1 = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hp2).2.2.1
    have hX12 : p1.1 = p2.1 := hX1_e.trans hX2_e.symm
    dsimp only [F] at hEq
    obtain ⟨hA, hB⟩ := Prod.ext_iff.mp hEq
    have hA' := congrArg Subtype.val hA
    have hB' := congrArg Subtype.val hB
    change restPair A S p1 = restPair A S p2 at hA'
    change restPair B S p1 = restPair B S p2 at hB'
    have hXA_eq : crossOf p1.1 p1.2 A = crossOf p2.1 p2.2 A := by rw [← hmrA1.2.1, hA', hmrA2.2.1]
    have hXB_eq : crossOf p1.1 p1.2 B = crossOf p2.1 p2.2 B := by rw [← hmrB1.2.1, hB', hmrB2.2.1]
    have hA1 : (crossOf p1.1 p1.2 A).card = 1 := by
      rcases hAod with ⟨i, hi⟩; rcases hparA1 with ⟨mA, hmA⟩; have := hmrA1.2.2.1; omega
    have hB1 : (crossOf p1.1 p1.2 B).card = 1 := by
      rcases hBod with ⟨j, hj⟩; rcases hparB1 with ⟨mB, hmB⟩; have := hmrB1.2.2.1; omega
    obtain ⟨eA, heA⟩ := Finset.card_eq_one.mp hA1
    obtain ⟨eB, heB⟩ := Finset.card_eq_one.mp hB1
    apply Subtype.ext
    refine reconstruct_eq hAB hp1 hp2 hA' hB' hAC hBC hAS hBS hX12 (fun i hi => ?_)
    have heA1_mem : eA ∈ crossOf p1.1 p1.2 A \ p1.1 :=
      Finset.mem_sdiff.mpr ⟨by rw [heA]; exact Finset.mem_singleton_self eA,
        by rw [hX1_e]; exact Finset.notMem_empty eA⟩
    have heB1_mem : eB ∈ crossOf p1.1 p1.2 B \ p1.1 :=
      Finset.mem_sdiff.mpr ⟨by rw [heB]; exact Finset.mem_singleton_self eB,
        by rw [hX1_e]; exact Finset.notMem_empty eB⟩
    have heA2_mem : eA ∈ crossOf p2.1 p2.2 A \ p2.1 := by rw [← hXA_eq, ← hX12]; exact heA1_mem
    have heB2_mem : eB ∈ crossOf p2.1 p2.2 B \ p2.1 := by rw [← hXB_eq, ← hX12]; exact heB1_mem
    rw [Finset.mem_union] at hi
    rcases hi with hiA | hiB
    · have hie : i = eA := by rw [heA, Finset.mem_singleton] at hiA; exact hiA
      rw [hie]
      have h1 := (Finset.mem_sdiff.mp (hbr1.2.2.2.2.1 eA heA1_mem)).1
      have h2 := (Finset.mem_sdiff.mp (hbr2.2.2.2.2.1 eA heA2_mem)).1
      rw [← hXB_eq, heB, Finset.mem_singleton] at h2
      rw [heB, Finset.mem_singleton] at h1
      exact h1.trans h2.symm
    · have hie : i = eB := by rw [heB, Finset.mem_singleton] at hiB; exact hiB
      rw [hie]
      have h1 := (Finset.mem_sdiff.mp (hbr1.2.2.2.2.2 eB heB1_mem)).1
      have h2 := (Finset.mem_sdiff.mp (hbr2.2.2.2.2.2 eB heB2_mem)).1
      rw [← hXA_eq, heA, Finset.mem_singleton] at h2
      rw [heA, Finset.mem_singleton] at h1
      exact h1.trans h2.symm
  have hle := Fintype.card_le_of_injective F hFinj
  simp only [Fintype.card_prod, Fintype.card_coe] at hle
  exact hle.trans (Nat.mul_le_mul hdA hdB)

lemma goodTree_odd_odd_two {V : Type} [Fintype V] [DecidableEq V]
    {C : Finset (Finset V)} {S A B : Finset V}
    (hAC : A ∈ C) (hBC : B ∈ C) (hDisj : Disjoint A B) (hAB : A ∪ B = S)
    {dA dB : ℕ}
    (hdA : (GoodTree C A 1).card ≤ dA) (hdB : (GoodTree C B 1).card ≤ dB)
    (hAod : ∃ i, A.card = 2 * i + 1) (hBod : ∃ j, B.card = 2 * j + 1) :
    (GoodTree C S 2).card ≤ dA * dB := by
  have hAS : A ⊆ S := hAB ▸ Finset.subset_union_left
  have hBS : B ⊆ S := hAB ▸ Finset.subset_union_right
  let F : {p // p ∈ GoodTree C S 2} →
      {p // p ∈ GoodTree C A 1} × {p // p ∈ GoodTree C B 1} := fun ⟨p, hp⟩ =>
    have hmrA := restPair_mem hp hAC hAS
    have hmrB := restPair_mem hp hBC hBS
    have hparA := goodTree_parity hmrA.1
    have hparB := goodTree_parity hmrB.1
    have hA1 : (crossOf p.1 p.2 A).card = 1 := by
      rcases hAod with ⟨i, hi⟩; rcases hparA with ⟨mA, hmA⟩; have := hmrA.2.2.1; omega
    have hB1 : (crossOf p.1 p.2 B).card = 1 := by
      rcases hBod with ⟨j, hj⟩; rcases hparB with ⟨mB, hmB⟩; have := hmrB.2.2.1; omega
    (⟨restPair A S p, hA1 ▸ hmrA.1⟩, ⟨restPair B S p, hB1 ▸ hmrB.1⟩)
  have hFinj : Function.Injective F := by
    intro ⟨p1, hp1⟩ ⟨p2, hp2⟩ hEq
    have hmrA1 := restPair_mem hp1 hAC hAS
    have hmrB1 := restPair_mem hp1 hBC hBS
    have hmrA2 := restPair_mem hp2 hAC hAS
    have hmrB2 := restPair_mem hp2 hBC hBS
    have hbr1 := bridge_card_eq hDisj hAB hp1
    have hbr2 := bridge_card_eq hDisj hAB hp2
    have hparA1 := goodTree_parity hmrA1.1
    have hparB1 := goodTree_parity hmrB1.1
    have hparA2 := goodTree_parity hmrA2.1
    have hparB2 := goodTree_parity hmrB2.1
    have hp1' := (Finset.mem_filter.mp hp1).2
    have hp2' := (Finset.mem_filter.mp hp2).2
    have hA1_1 : (crossOf p1.1 p1.2 A).card = 1 := by
      rcases hAod with ⟨i, hi⟩; rcases hparA1 with ⟨mA, hmA⟩; have := hmrA1.2.2.1; omega
    have hB1_1 : (crossOf p1.1 p1.2 B).card = 1 := by
      rcases hBod with ⟨j, hj⟩; rcases hparB1 with ⟨mB, hmB⟩; have := hmrB1.2.2.1; omega
    have hA1_2 : (crossOf p2.1 p2.2 A).card = 1 := by
      rcases hAod with ⟨i, hi⟩; rcases hparA2 with ⟨mA, hmA⟩; have := hmrA2.2.2.1; omega
    have hB1_2 : (crossOf p2.1 p2.2 B).card = 1 := by
      rcases hBod with ⟨j, hj⟩; rcases hparB2 with ⟨mB, hmB⟩; have := hmrB2.2.2.1; omega
    dsimp only [F] at hEq
    obtain ⟨hA, hB⟩ := Prod.ext_iff.mp hEq
    have hA' := congrArg Subtype.val hA
    have hB' := congrArg Subtype.val hB
    change restPair A S p1 = restPair A S p2 at hA'
    change restPair B S p1 = restPair B S p2 at hB'
    have hXA_eq : crossOf p1.1 p1.2 A = crossOf p2.1 p2.2 A := by rw [← hmrA1.2.1, hA', hmrA2.2.1]
    have hXB_eq : crossOf p1.1 p1.2 B = crossOf p2.1 p2.2 B := by rw [← hmrB1.2.1, hB', hmrB2.2.1]
    have heqX1A : p1.1 ∩ A = crossOf p1.1 p1.2 A :=
      Finset.eq_of_subset_of_card_le hbr1.2.1 (by have := Finset.card_le_card hbr1.2.1; have := Finset.card_le_card hbr1.2.2.1; omega)
    have heqX1B : p1.1 ∩ B = crossOf p1.1 p1.2 B :=
      Finset.eq_of_subset_of_card_le hbr1.2.2.1 (by have := Finset.card_le_card hbr1.2.1; have := Finset.card_le_card hbr1.2.2.1; omega)
    have heqX2A : p2.1 ∩ A = crossOf p2.1 p2.2 A :=
      Finset.eq_of_subset_of_card_le hbr2.2.1 (by have := Finset.card_le_card hbr2.2.1; have := Finset.card_le_card hbr2.2.2.1; omega)
    have heqX2B : p2.1 ∩ B = crossOf p2.1 p2.2 B :=
      Finset.eq_of_subset_of_card_le hbr2.2.2.1 (by have := Finset.card_le_card hbr2.2.1; have := Finset.card_le_card hbr2.2.2.1; omega)
    have hX1_U : p1.1 = crossOf p1.1 p1.2 A ∪ crossOf p1.1 p1.2 B := by
      rw [← heqX1A, ← heqX1B, ← Finset.inter_union_distrib_left, hAB, Finset.inter_eq_left.mpr hp1'.1]
    have hX2_U : p2.1 = crossOf p2.1 p2.2 A ∪ crossOf p2.1 p2.2 B := by
      rw [← heqX2A, ← heqX2B, ← Finset.inter_union_distrib_left, hAB, Finset.inter_eq_left.mpr hp2'.1]
    have hX12 : p1.1 = p2.1 := by rw [hX1_U, hXA_eq, hXB_eq, ← hX2_U]
    apply Subtype.ext
    refine reconstruct_eq hAB hp1 hp2 hA' hB' hAC hBC hAS hBS hX12 (fun i hi => ?_)
    have hi1 : i ∈ p1.1 := by rw [hX1_U]; exact hi
    have hi2 : i ∈ p2.1 := by rw [← hX12]; exact hi1
    rw [hp1'.2.2.1.2.1 i hi1, hp2'.2.2.1.2.1 i hi2]
  have hle := Fintype.card_le_of_injective F hFinj
  simp only [Fintype.card_prod, Fintype.card_coe] at hle
  exact hle.trans (Nat.mul_le_mul hdA hdB)

lemma goodTree_le_seq {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    {C : Finset (Finset V)} (hC : isTree C) :
    ∀ s : ℕ, ∀ S ∈ C, S.card = s →
      (∀ m, S.card = 2 * m → (GoodTree C S 0).card ≤ seqA m ∧ (GoodTree C S 2).card ≤ seqB m) ∧
      (∀ m, S.card = 2 * m + 1 → (GoodTree C S 1).card ≤ seqA (m + 1)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro S hSC hSlen
    by_cases h1 : S.card ≤ 1
    · have hne := hC.2.1 S hSC
      have hS1 : S.card = 1 := le_antisymm h1 (Finset.card_pos.mpr hne)
      refine ⟨fun m hm => False.elim (by omega), fun m hm => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0
      exact (goodTree_one_le hS1).trans (by have := seqA_succ 0; have := seqA_zero; have := seqB_zero; omega)
    · have hgt : 1 < S.card := Nat.lt_of_not_le h1
      obtain ⟨A, hAC, B, hBC, hDisj, hAB⟩ := hC.2.2.2 S hSC hgt
      have hAne := hC.2.1 A hAC
      have hBne := hC.2.1 B hBC
      have hcard_sum : A.card + B.card = S.card := by
        rw [← Finset.card_union_of_disjoint hDisj, hAB]
      have hAlt : A.card < s := by have := Finset.card_pos.mpr hBne; omega
      have hBlt : B.card < s := by have := Finset.card_pos.mpr hAne; omega
      have ihA := ih A.card hAlt A hAC rfl
      have ihB := ih B.card hBlt B hBC rfl
      rcases Nat.even_or_odd' A.card with ⟨i, hiA | hiA⟩ <;>
        rcases Nat.even_or_odd' B.card with ⟨j, hjB | hjB⟩
      · have ihA' := ihA.1 i hiA
        have ihB' := ihB.1 j hjB
        refine ⟨fun m hm => ?_, fun m hm => False.elim (by omega)⟩
        have hm_eq : m = i + j := by omega
        subst hm_eq
        rw [(seqAB_add i j).1, (seqAB_add i j).2]
        exact ⟨goodTree_even_even_zero hAC hBC hDisj hAB ihA'.1 ihA'.2 ihB'.1 ihB'.2 ⟨i, hiA⟩ ⟨j, hjB⟩,
          goodTree_even_even_two hAC hBC hDisj hAB ihA'.1 ihA'.2 ihB'.1 ihB'.2 ⟨i, hiA⟩ ⟨j, hjB⟩⟩
      · have ihA' := ihA.1 i hiA
        have ihB' := ihB.2 j hjB
        refine ⟨fun m hm => False.elim (by omega), fun m hm => ?_⟩
        have hm_eq : m = i + j := by omega
        subst hm_eq
        have hc := goodTree_even_odd_one hAC hBC hDisj hAB ihA'.1 ihA'.2 ihB' ⟨i, hiA⟩ ⟨j, hjB⟩
        rw [← seqA_succ i] at hc
        exact hc.trans (seqA_mul_le i j)
      · have ihA' := ihA.2 i hiA
        have ihB' := ihB.1 j hjB
        refine ⟨fun m hm => False.elim (by omega), fun m hm => ?_⟩
        have hm_eq : m = i + j := by omega
        subst hm_eq
        have hBA : B ∪ A = S := by rw [Finset.union_comm, hAB]
        have hc := goodTree_even_odd_one hBC hAC hDisj.symm hBA
          ihB'.1 ihB'.2 ihA' ⟨j, hjB⟩ ⟨i, hiA⟩
        rw [← seqA_succ j] at hc
        have hmle := seqA_mul_le j i
        rw [Nat.add_comm j i] at hmle
        exact hc.trans hmle
      · have ihA' := ihA.2 i hiA
        have ihB' := ihB.2 j hjB
        refine ⟨fun m hm => ?_, fun m hm => False.elim (by omega)⟩
        have hm_eq : m = i + j + 1 := by omega
        subst hm_eq
        have hm0 := (goodTree_odd_odd_zero hAC hBC hDisj hAB ihA' ihB' ⟨i, hiA⟩ ⟨j, hjB⟩).trans
          (seqA_mul_le i j)
        have hm2 := (goodTree_odd_odd_two hAC hBC hDisj hAB ihA' ihB' ⟨i, hiA⟩ ⟨j, hjB⟩).trans
          ((seqA_mul_le i j).trans (seqA_le_seqB (i + j + 1) (by omega)))
        exact ⟨hm0, hm2⟩

lemma covSet_tree_le_seqA {n : ℕ} {C : Finset (Finset (Fin (2 * n)))}
    (hC : isTree C) : (covSet C).card ≤ seqA n := by
  have hgt := (goodTree_le_seq hC (2 * n) Finset.univ hC.1 (by simp)).1 n (by simp)
  refine le_trans ?_ hgt.1
  let F : {p // p ∈ covSet C} → {p // p ∈ GoodTree C Finset.univ 0} := fun ⟨⟨q, hq⟩, hp⟩ =>
    ⟨(∅, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _, rfl,
      ⟨fun i => (hq i).1, fun _ h => False.elim (Finset.notMem_empty _ h),
       fun i hi => False.elim (hi (Finset.mem_univ i)), fun i _ _ => (hq i).2⟩,
      fun U hUC _ => by rw [crossOf_empty]; exact (Finset.mem_filter.mp hp).2 U hUC⟩⟩
  have hle := Fintype.card_le_of_injective F (fun ⟨⟨q1, _⟩, _⟩ ⟨⟨q2, _⟩, _⟩ h =>
    Subtype.ext (Subtype.ext (congrArg (fun x => x.1.2) h)))
  simpa only [Fintype.card_coe] using hle


def menuCore (n : ℕ) (P : Finset (Finset (Fin (2 * n))) → Prop) : ℕ :=
  sInf {k : ℕ | ∃ layouts : Fin k → Finset (Finset (Fin (2 * n))),
    (∀ j, P (layouts j)) ∧ ∀ p : Mat n, ∃ j, p ∈ covSet (layouts j)}

lemma orderCuts_congr {n : ℕ}
    (instP : ∀ (pos : Equiv.Perm (Fin (2 * n))) (t : ℕ) (v : Fin (2 * n)),
      Decidable ((pos v).val < t))
    (C : Finset (Finset (Fin (2 * n)))) :
    (∃ pos : Equiv.Perm (Fin (2 * n)), ∀ S : Finset (Fin (2 * n)), S ∈ C ↔
      ∃ t : ℕ, S = @Finset.filter (Fin (2 * n)) (fun v => (pos v).val < t) (instP pos t) Finset.univ) ↔
    isOrderCuts C := by
  constructor <;> rintro ⟨pos, hpos⟩ <;> refine ⟨pos, fun S => (hpos S).trans ?_⟩ <;>
    constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩ <;> rw [ht] <;>
    exact Finset.ext (fun v => by simp only [Finset.mem_filter])

lemma tree_congr {n : ℕ} (instDE1 instDE2 : DecidableEq (Fin (2 * n)))
    (C : Finset (Finset (Fin (2 * n)))) :
    (Finset.univ ∈ C ∧ (∀ S ∈ C, S.Nonempty) ∧
      (∀ S ∈ C, ∀ T ∈ C, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
      ∀ S ∈ C, 1 < S.card → ∃ A ∈ C, ∃ B ∈ C, Disjoint A B ∧
        @Max.max (Finset (Fin (2 * n))) (@Finset.instMax (Fin (2 * n)) instDE1) A B = S) ↔
    @isTree (Fin (2 * n)) (Fin.fintype (2 * n)) instDE2 C := by
  have hde1 : instDE1 = (inferInstance : DecidableEq (Fin (2 * n))) := by
    funext a b
    exact Subsingleton.elim _ _
  have hde2 : instDE2 = (inferInstance : DecidableEq (Fin (2 * n))) := by
    funext a b
    exact Subsingleton.elim _ _
  rw [hde1, hde2]
  rfl

lemma crossSet_congr_de {n : ℕ} (d1 d2 : DecidableEq (Fin (2 * n)))
    (p : Equiv.Perm (Fin (2 * n))) (S : Finset (Fin (2 * n))) :
    (@crossSet (Fin (2 * n)) (Fin.fintype (2 * n)) d1 p S).card =
    (@crossSet (Fin (2 * n)) (Fin.fintype (2 * n)) d2 p S).card := by
  have h : d1 = d2 := by funext a b; exact Subsingleton.elim _ _
  rw [h]

lemma width_eq_cross_iff {n : ℕ} (g : Fin (2 * n) → Bool)
    (instD : ∀ P : Prop, Decidable P)
    {S : Finset (Fin (2 * n))}
    (instM : ∀ i : Fin (2 * n), Decidable (i ∈ S))
    (instDE : DecidableEq (Fin (2 * n)))
    (p : Equiv.Perm (Fin (2 * n))) (hp : ∀ i, p (p i) = i ∧ p i ≠ i) :
    (Set.range (fun x : Fin (2 * n) → Bool => fun y : Fin (2 * n) → Bool =>
      @decide (acceptsOf g p (fun i => @ite Bool (i ∈ S) (instM i) (x i) (y i))) (instD _))).ncard ≤ 5 ↔
    (@crossSet (Fin (2 * n)) (Fin.fintype (2 * n)) instDE p S).card ≤ 2 := by
  have hr : (fun x y => @decide (acceptsOf g p (fun i => @ite Bool (i ∈ S) (instM i) (x i) (y i))) (instD _)) =
      rowFn g p S instD := by
    funext x y
    dsimp only [rowFn, splice]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact iff_of_eq (congrArg (acceptsOf g p) (funext fun i => by dsimp only [splice]; split_ifs <;> rfl))
  rw [hr, crossSet_congr_de instDE _ p S]
  exact width_le_five_iff g p hp S instD

lemma card_mat_le_of_cover {n k U : ℕ}
    (layouts : Fin k → Finset (Finset (Fin (2 * n))))
    (hcov : ∀ p : Mat n, ∃ j, p ∈ covSet (layouts j))
    (hU : ∀ j, (covSet (layouts j)).card ≤ U) :
    Fintype.card (Mat n) ≤ k * U := by
  have hsub : (Finset.univ : Finset (Mat n)) ⊆ Finset.univ.biUnion (fun j => covSet (layouts j)) := by
    intro p _
    rw [Finset.mem_biUnion]
    obtain ⟨j, hj⟩ := hcov p
    exact ⟨j, Finset.mem_univ j, hj⟩
  calc Fintype.card (Mat n)
      = (Finset.univ : Finset (Mat n)).card := (Finset.card_univ).symm
    _ ≤ (Finset.univ.biUnion (fun j => covSet (layouts j))).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin k, (covSet (layouts j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin k, U := Finset.sum_le_sum (fun j _ => hU j)
    _ = k * U := by simp

lemma menuCore_lin_bounds {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) ≤ (menuCore n isOrderCuts : ℝ) ∧
    (menuCore n isOrderCuts : ℝ) ≤ (Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) * (6 * (n : ℝ) ^ 2) := by
  have hK : (covSet (C_lin_id n)).card = 3 ^ (n - 1) := covSet_C_lin_id_card n hn
  have hKpos_nat : 1 ≤ (covSet (C_lin_id n)).card := by
    rw [hK]
    exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨k0, hk0_le, lay0, hlay0, hcov0⟩ :=
    greedy_cover isOrderCuts (fun π _ h => relab_orderCuts π h) (C_lin_id n) (C_lin_id_isOrderCuts n) hKpos_nat
  have hS_ne : {k : ℕ | ∃ layouts : Fin k → Finset (Finset (Fin (2 * n))),
      (∀ j, isOrderCuts (layouts j)) ∧ ∀ p : Mat n, ∃ j, p ∈ covSet (layouts j)}.Nonempty :=
    ⟨k0, lay0, hlay0, hcov0⟩
  have hpow_pos : (0 : ℝ) < ((3 ^ (n - 1) : ℕ) : ℝ) := by positivity
  constructor
  · obtain ⟨lay_min, hlay_min, hcov_min⟩ := Nat.sInf_mem hS_ne
    have hcard := card_mat_le_of_cover lay_min hcov_min (fun j => (covSet_orderCuts_card hn (hlay_min j)).le)
    have hcardR : ((Fintype.card (Mat n) : ℕ) : ℝ) ≤ ((menuCore n isOrderCuts * 3 ^ (n - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard
    rw [Nat.cast_mul] at hcardR
    exact (div_le_iff₀ hpow_pos).mpr hcardR
  · have hle_min : menuCore n isOrderCuts ≤ k0 := Nat.sInf_le ⟨lay0, hlay0, hcov0⟩
    have hle_minR : (menuCore n isOrderCuts : ℝ) ≤ (k0 : ℝ) := Nat.cast_le.mpr hle_min
    have hk0_le' : (k0 : ℝ) ≤ (Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) *
        (Real.log (Fintype.card (Mat n) : ℝ) + 1) + 1 := by
      simpa [hK] using hk0_le
    have hlog := log_card_mat_le hn
    have hKM_nat : 3 ^ (n - 1) ≤ Fintype.card (Mat n) := by
      rw [← hK]
      exact Finset.card_le_univ _
    have hKM_R : ((3 ^ (n - 1) : ℕ) : ℝ) ≤ (Fintype.card (Mat n) : ℝ) := Nat.cast_le.mpr hKM_nat
    have hM_div_one : (1 : ℝ) ≤ (Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) :=
      (one_le_div hpow_pos).mpr hKM_R
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hprod1 : (1 : ℝ) ≤ (Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) * (n : ℝ) ^ 2 := by nlinarith
    have hprod2 : (Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) * (Real.log (Fintype.card (Mat n) : ℝ) + 1) ≤
        (Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) * (5 * (n : ℝ) ^ 2) := by
      have hdiv_nn : 0 ≤ (Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left hlog hdiv_nn
    linarith

lemma menuCore_tree_bounds {n : ℕ} (hn : 1 ≤ n) :
    (Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) ≤ (menuCore n isTree : ℝ) ∧
    (menuCore n isTree : ℝ) ≤ (Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) * (6 * (n : ℝ) ^ 2) := by
  have hC0 : isTree (C_tree_opt n) := C_tree_opt_isTree hn
  have hA_le : seqA n ≤ (covSet (C_tree_opt n)).card := covSet_C_tree_opt_ge_seqA hn
  have hApos_nat : 1 ≤ seqA n := seqA_pos n
  have hKpos_nat : 1 ≤ (covSet (C_tree_opt n)).card := hApos_nat.trans hA_le
  obtain ⟨k0, hk0_le, lay0, hlay0, hcov0⟩ :=
    greedy_cover isTree (fun π _ h => relab_tree π h) (C_tree_opt n) hC0 hKpos_nat
  have hS_ne : {k : ℕ | ∃ layouts : Fin k → Finset (Finset (Fin (2 * n))),
      (∀ j, isTree (layouts j)) ∧ ∀ p : Mat n, ∃ j, p ∈ covSet (layouts j)}.Nonempty :=
    ⟨k0, lay0, hlay0, hcov0⟩
  have hA_pos : (0 : ℝ) < (seqA n : ℝ) := by exact_mod_cast hApos_nat
  constructor
  · obtain ⟨lay_min, hlay_min, hcov_min⟩ := Nat.sInf_mem hS_ne
    have hcard := card_mat_le_of_cover lay_min hcov_min (fun j => covSet_tree_le_seqA (hlay_min j))
    have hcardR : ((Fintype.card (Mat n) : ℕ) : ℝ) ≤ ((menuCore n isTree * seqA n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard
    push_cast at hcardR
    exact (div_le_iff₀ hA_pos).mpr hcardR
  · have hle_min : menuCore n isTree ≤ k0 := Nat.sInf_le ⟨lay0, hlay0, hcov0⟩
    have hle_minR : (menuCore n isTree : ℝ) ≤ (k0 : ℝ) := Nat.cast_le.mpr hle_min
    have hA_le_K : (seqA n : ℝ) ≤ ((covSet (C_tree_opt n)).card : ℝ) := Nat.cast_le.mpr hA_le
    have hAM : (seqA n : ℝ) ≤ (Fintype.card (Mat n) : ℝ) :=
      Nat.cast_le.mpr (hA_le.trans (Finset.card_le_univ _))
    have hM_nn : (0 : ℝ) ≤ (Fintype.card (Mat n) : ℝ) := by positivity
    have hdiv_le : (Fintype.card (Mat n) : ℝ) / ((covSet (C_tree_opt n)).card : ℝ) ≤
        (Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) :=
      div_le_div_of_nonneg_left hM_nn hA_pos hA_le_K
    have hM1_nat : 1 ≤ Fintype.card (Mat n) := Fintype.card_pos_iff.mpr ⟨stdMat n⟩
    have hM1 : (1 : ℝ) ≤ (Fintype.card (Mat n) : ℝ) := Nat.cast_le.mpr hM1_nat |>.trans' (by norm_num)
    have hlog_nn : 0 ≤ Real.log (Fintype.card (Mat n) : ℝ) + 1 := by
      have := Real.log_nonneg hM1
      linarith
    have hlog := log_card_mat_le hn
    have hk0_le1 : (k0 : ℝ) ≤ (Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) *
        (Real.log (Fintype.card (Mat n) : ℝ) + 1) + 1 :=
      hk0_le.trans (by gcongr)
    have hM_div_one : (1 : ℝ) ≤ (Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) := (one_le_div hA_pos).mpr hAM
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hprod1 : (1 : ℝ) ≤ (Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) * (n : ℝ) ^ 2 := by nlinarith
    have hprod2 : (Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) * (Real.log (Fintype.card (Mat n) : ℝ) + 1) ≤
        (Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) * (5 * (n : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith

lemma menuCore_ratio_tendsto :
    Filter.Tendsto (fun n : ℕ =>
      Real.rpow ((menuCore n isOrderCuts : ℝ) / (menuCore n isTree : ℝ)) (1 / (n : ℝ)))
      Filter.atTop (nhds ((3 + Real.sqrt 6) / 3)) := by
  let r : ℝ := (3 + Real.sqrt 6) / 3
  let c1 : ℝ := (3 - Real.sqrt 6) / 12
  let c2 : ℝ := 18
  have h6lt : Real.sqrt 6 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hc1_pos : 0 < c1 := by dsimp [c1]; linarith
  have hc2_pos : 0 < c2 := by dsimp [c2]; norm_num
  have hlo : Filter.Tendsto (fun n : ℕ => Real.rpow (c1 / (n : ℝ) ^ 2) (1 / (n : ℝ)) * r)
      Filter.atTop (nhds r) := by
    simpa using (tendsto_const_div_sq_rpow c1 hc1_pos).mul_const r
  have hhi : Filter.Tendsto (fun n : ℕ => Real.rpow (c2 * (n : ℝ) ^ 2) (1 / (n : ℝ)) * r)
      Filter.atTop (nhds r) := by
    simpa using (tendsto_const_mul_sq_rpow c2 hc2_pos).mul_const r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1n_nn : 0 ≤ 1 / (n : ℝ) := by positivity
    have hM_pos : 0 < (Fintype.card (Mat n) : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨stdMat n⟩)
    have h3_pos : 0 < ((3 ^ (n - 1) : ℕ) : ℝ) := by positivity
    have hA_pos : 0 < (seqA n : ℝ) := by exact_mod_cast seqA_pos n
    obtain ⟨hL_lo, _⟩ := menuCore_lin_bounds hn
    obtain ⟨hT_lo, hT_hi⟩ := menuCore_tree_bounds hn
    have hT_pos : 0 < (menuCore n isTree : ℝ) := lt_of_lt_of_le (div_pos hM_pos hA_pos) hT_lo
    have hpow3 : ((3 ^ (n - 1) : ℕ) : ℝ) = (3 : ℝ) ^ n / 3 := by
      have h1 : (3 : ℝ) ^ (n - 1) * 3 = (3 : ℝ) ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      push_cast
      linarith
    have hAb := (seqA_bounds n).1
    have hratio1 : (c1 / (n : ℝ) ^ 2) * r ^ n ≤
        (seqA n : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) / (6 * (n : ℝ) ^ 2) := by
      have heq : (c1 / (n : ℝ) ^ 2) * r ^ n =
          (((3 - Real.sqrt 6) / 6) * (3 + Real.sqrt 6) ^ n) / ((3 ^ (n - 1) : ℕ) : ℝ) / (6 * (n : ℝ) ^ 2) := by
        dsimp [c1, r]
        rw [hpow3, div_pow]
        field_simp
        ring
      rw [heq]
      gcongr
    have hratio2 : (seqA n : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) / (6 * (n : ℝ) ^ 2) ≤
        (menuCore n isOrderCuts : ℝ) / (menuCore n isTree : ℝ) := by
      have hmid : (seqA n : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) / (6 * (n : ℝ) ^ 2) =
          ((Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ)) /
          ((Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) * (6 * (n : ℝ) ^ 2)) := by
        field_simp
      rw [hmid]
      have h1 : ((Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ)) /
            ((Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) * (6 * (n : ℝ) ^ 2)) ≤
          (menuCore n isOrderCuts : ℝ) / ((Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) * (6 * (n : ℝ) ^ 2)) :=
        div_le_div_of_nonneg_right hL_lo (by positivity)
      have h2 : (menuCore n isOrderCuts : ℝ) / ((Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) * (6 * (n : ℝ) ^ 2)) ≤
          (menuCore n isOrderCuts : ℝ) / (menuCore n isTree : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hT_pos hT_hi
      exact h1.trans h2
    have hc1_div_nn : 0 ≤ c1 / (n : ℝ) ^ 2 := div_nonneg hc1_pos.le (sq_nonneg _)
    have hrn_nn : 0 ≤ r ^ n := pow_nonneg hr_pos.le _
    have hpow_simp : Real.rpow (c1 / (n : ℝ) ^ 2) (1 / (n : ℝ)) * r =
        Real.rpow ((c1 / (n : ℝ) ^ 2) * r ^ n) (1 / (n : ℝ)) := by
      change (c1 / (n : ℝ) ^ 2) ^ (1 / (n : ℝ)) * r = ((c1 / (n : ℝ) ^ 2) * r ^ n) ^ (1 / (n : ℝ))
      rw [Real.mul_rpow hc1_div_nn hrn_nn]
      congr 1
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hnR.ne', Real.rpow_one]
    rw [hpow_simp]
    exact Real.rpow_le_rpow (mul_nonneg hc1_div_nn hrn_nn) (hratio1.trans hratio2) h1n_nn
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1n_nn : 0 ≤ 1 / (n : ℝ) := by positivity
    have hM_pos : 0 < (Fintype.card (Mat n) : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨stdMat n⟩)
    have h3_pos : 0 < ((3 ^ (n - 1) : ℕ) : ℝ) := by positivity
    have hA_pos : 0 < (seqA n : ℝ) := by exact_mod_cast seqA_pos n
    obtain ⟨_, hL_hi⟩ := menuCore_lin_bounds hn
    obtain ⟨hT_lo, _⟩ := menuCore_tree_bounds hn
    have hMA_pos : 0 < (Fintype.card (Mat n) : ℝ) / (seqA n : ℝ) := div_pos hM_pos hA_pos
    have hpow3 : ((3 ^ (n - 1) : ℕ) : ℝ) = (3 : ℝ) ^ n / 3 := by
      have h1 : (3 : ℝ) ^ (n - 1) * 3 = (3 : ℝ) ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      push_cast
      linarith
    have hAb := (seqA_bounds n).2
    have hratio1 : (menuCore n isOrderCuts : ℝ) / (menuCore n isTree : ℝ) ≤
        (seqA n : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) * (6 * (n : ℝ) ^ 2) := by
      have h1 : (menuCore n isOrderCuts : ℝ) / (menuCore n isTree : ℝ) ≤
          ((Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) * (6 * (n : ℝ) ^ 2)) /
            (menuCore n isTree : ℝ) :=
        div_le_div_of_nonneg_right hL_hi (by positivity)
      have h2 : ((Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) * (6 * (n : ℝ) ^ 2)) /
            (menuCore n isTree : ℝ) ≤
          ((Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) * (6 * (n : ℝ) ^ 2)) /
            ((Fintype.card (Mat n) : ℝ) / (seqA n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hMA_pos hT_lo
      have hmid : ((Fintype.card (Mat n) : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) * (6 * (n : ℝ) ^ 2)) /
            ((Fintype.card (Mat n) : ℝ) / (seqA n : ℝ)) =
          (seqA n : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) * (6 * (n : ℝ) ^ 2) := by
        field_simp
      exact (h1.trans h2).trans_eq hmid
    have hratio2 : (seqA n : ℝ) / ((3 ^ (n - 1) : ℕ) : ℝ) * (6 * (n : ℝ) ^ 2) ≤ (c2 * (n : ℝ) ^ 2) * r ^ n := by
      have heq : (c2 * (n : ℝ) ^ 2) * r ^ n = (3 + Real.sqrt 6) ^ n / ((3 ^ (n - 1) : ℕ) : ℝ) * (6 * (n : ℝ) ^ 2) := by
        dsimp [c2, r]
        rw [hpow3, div_pow]
        field_simp
        ring
      rw [heq]
      gcongr
    have hc2_mul_nn : 0 ≤ c2 * (n : ℝ) ^ 2 := mul_nonneg hc2_pos.le (sq_nonneg _)
    have hrn_nn : 0 ≤ r ^ n := pow_nonneg hr_pos.le _
    have hpow_simp : Real.rpow (c2 * (n : ℝ) ^ 2) (1 / (n : ℝ)) * r =
        Real.rpow ((c2 * (n : ℝ) ^ 2) * r ^ n) (1 / (n : ℝ)) := by
      change (c2 * (n : ℝ) ^ 2) ^ (1 / (n : ℝ)) * r = ((c2 * (n : ℝ) ^ 2) * r ^ n) ^ (1 / (n : ℝ))
      rw [Real.mul_rpow hc2_mul_nn hrn_nn]
      congr 1
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hr_pos.le, mul_one_div_cancel hnR.ne', Real.rpow_one]
    rw [hpow_simp]
    exact Real.rpow_le_rpow (by positivity) (hratio1.trans hratio2) h1n_nn

end

end PEqualNP.Outside.L_lib_3268

theorem PEqualNP.Outside.L_lib_3268 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let menu := fun (n : Nat) (g : Fin (2*n) → Bool) (linear : Bool) =>
  let V := Fin (2*n)
  let tree := fun (C : Finset (Finset V)) =>
    Finset.univ ∈ C ∧ (∀ S ∈ C, S.Nonempty) ∧
    (∀ S ∈ C, ∀ T ∈ C, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
    ∀ S ∈ C, 1 < S.card → ∃ A ∈ C, ∃ B ∈ C, Disjoint A B ∧ A ∪ B = S
  let orderCuts := fun (C : Finset (Finset V)) =>
    ∃ pos : Equiv.Perm V, ∀ S : Finset V, S ∈ C ↔
      ∃ t : Nat, S = Finset.univ.filter (fun v : V => (pos v).val < t)
  let accepts := fun (p : Equiv.Perm V) (x : V → Bool) =>
    ∃ f : Bool → Bool, f false ≠ f true ∧
      ∀ i, Bool.xor (x i) (f (g i)) ≠ Bool.xor (x (p i)) (f (g (p i)))
  let width := fun (p : Equiv.Perm V) (S : Finset V) =>
    (Set.range (fun x : V → Bool => fun y : V → Bool =>
      decide (accepts p (fun i => if i ∈ S then x i else y i)))).ncard
  sInf {k : Nat | ∃ layouts : Fin k → Finset (Finset V),
    (∀ j, if linear then orderCuts (layouts j) else tree (layouts j)) ∧
    ∀ p : Equiv.Perm V, (∀ i, p (p i) = i ∧ p i ≠ i) →
      ∃ j, ∀ S ∈ layouts j, width p S ≤ 5}
∀ g : (n : Nat) → Fin (2*n) → Bool,
  Filter.Tendsto (fun n : Nat =>
    Real.rpow ((menu n (g n) true : ℝ) / (menu n (g n) false : ℝ)) (1/(n : ℝ)))
    Filter.atTop (nhds ((3 + Real.sqrt 6)/3))) := by
  intro menu g
  have hlin : ∀ n : ℕ, menu n (g n) true = PEqualNP.Outside.L_lib_3268.menuCore n PEqualNP.Outside.L_lib_3268.isOrderCuts := by
    intro n
    dsimp only [menu, PEqualNP.Outside.L_lib_3268.menuCore]
    congr 1
    ext k
    constructor
    · rintro ⟨layouts, hlay, hcov⟩
      refine ⟨layouts, fun j => ?_, fun p => ?_⟩
      · have hj := hlay j
        simp only [↓reduceIte] at hj
        exact (@PEqualNP.Outside.L_lib_3268.orderCuts_congr n _ (layouts j)).mp hj
      · obtain ⟨j, hj⟩ := hcov p.1 p.2
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S hS => ?_⟩⟩
        exact (@PEqualNP.Outside.L_lib_3268.width_eq_cross_iff n (g n) _ S _ _ p.1 p.2).mp (hj S hS)
    · rintro ⟨layouts, hlay, hcov⟩
      refine ⟨layouts, fun j => ?_, fun p hp => ?_⟩
      · simp only [↓reduceIte]
        exact (@PEqualNP.Outside.L_lib_3268.orderCuts_congr n _ (layouts j)).mpr (hlay j)
      · obtain ⟨j, hj⟩ := hcov ⟨p, hp⟩
        rw [PEqualNP.Outside.L_lib_3268.covSet, Finset.mem_filter] at hj
        exact ⟨j, fun S hS => (@PEqualNP.Outside.L_lib_3268.width_eq_cross_iff n (g n) _ S _ _ p hp).mpr (hj.2 S hS)⟩
  have htree : ∀ n : ℕ, menu n (g n) false = PEqualNP.Outside.L_lib_3268.menuCore n PEqualNP.Outside.L_lib_3268.isTree := by
    intro n
    dsimp only [menu, PEqualNP.Outside.L_lib_3268.menuCore]
    congr 1
    ext k
    constructor
    · rintro ⟨layouts, hlay, hcov⟩
      refine ⟨layouts, fun j => ?_, fun p => ?_⟩
      · have hj := hlay j
        simp only [Bool.false_eq_true, ↓reduceIte] at hj
        exact (@PEqualNP.Outside.L_lib_3268.tree_congr n _ _ (layouts j)).mp hj
      · obtain ⟨j, hj⟩ := hcov p.1 p.2
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S hS => ?_⟩⟩
        exact (@PEqualNP.Outside.L_lib_3268.width_eq_cross_iff n (g n) _ S _ _ p.1 p.2).mp (hj S hS)
    · rintro ⟨layouts, hlay, hcov⟩
      refine ⟨layouts, fun j => ?_, fun p hp => ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (@PEqualNP.Outside.L_lib_3268.tree_congr n _ _ (layouts j)).mpr (hlay j)
      · obtain ⟨j, hj⟩ := hcov ⟨p, hp⟩
        rw [PEqualNP.Outside.L_lib_3268.covSet, Finset.mem_filter] at hj
        exact ⟨j, fun S hS => (@PEqualNP.Outside.L_lib_3268.width_eq_cross_iff n (g n) _ S _ _ p hp).mpr (hj.2 S hS)⟩
  have heq : (fun n : ℕ => Real.rpow ((menu n (g n) true : ℝ) / (menu n (g n) false : ℝ)) (1 / (n : ℝ))) =
      (fun n : ℕ => Real.rpow ((PEqualNP.Outside.L_lib_3268.menuCore n PEqualNP.Outside.L_lib_3268.isOrderCuts : ℝ) /
        (PEqualNP.Outside.L_lib_3268.menuCore n PEqualNP.Outside.L_lib_3268.isTree : ℝ)) (1 / (n : ℝ))) := by
    funext n
    rw [hlin n, htree n]
  rw [heq]
  exact PEqualNP.Outside.L_lib_3268.menuCore_ratio_tendsto
