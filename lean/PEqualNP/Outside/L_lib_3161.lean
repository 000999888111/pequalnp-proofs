import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_lib_3161

private abbrev P := Equiv.Perm (Fin 3)
private abbrev Board := Fin 3 → Fin 3 → Bool
private abbrev Code := Fin 6
private abbrev Mask := Fin 64

-- The identity and the two three-cycles are the first three rows.
private def row (i : Code) : Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1], ![0, 2, 1], ![1, 0, 2], ![2, 1, 0]] i

private def inverseCode (i : Code) : Code := ![0, 2, 1, 3, 4, 5] i

private theorem row_left_inverse :
    ∀ (i : Code) (a : Fin 3), row (inverseCode i) (row i a) = a := by
  decide +kernel

private theorem row_right_inverse :
    ∀ (i : Code) (a : Fin 3), row i (row (inverseCode i) a) = a := by
  decide +kernel

private def perm (i : Code) : P where
  toFun := row i
  invFun := row (inverseCode i)
  left_inv := row_left_inverse i
  right_inv := row_right_inverse i

private theorem perm_injective : Function.Injective perm := by
  have distinct : ∀ i j : Code, (∀ a : Fin 3, row i a = row j a) → i = j := by
    decide +kernel
  intro i j h
  exact distinct i j (fun a => congrArg (fun p : P => p a) h)

private theorem perm_surjective : Function.Surjective perm := by
  have exhaustive : ∀ f : Fin 3 → Fin 3,
      (∀ a b, f a = f b → a = b) → ∃ i : Code, ∀ a, row i a = f a := by
    decide +kernel
  intro p
  obtain ⟨i, hi⟩ := exhaustive p (fun _ _ h => p.injective h)
  exact ⟨i, Equiv.ext hi⟩

private theorem perm_one : perm 0 = 1 := by
  apply Equiv.ext
  exact (by decide +kernel : ∀ a : Fin 3, row 0 a = a)

private def mulCode (i j : Code) : Code :=
  ![![0, 1, 2, 3, 4, 5],
    ![1, 2, 0, 4, 5, 3],
    ![2, 0, 1, 5, 3, 4],
    ![3, 5, 4, 0, 2, 1],
    ![4, 3, 5, 1, 0, 2],
    ![5, 4, 3, 2, 1, 0]] i j

private theorem perm_mul (i j : Code) : perm i * perm j = perm (mulCode i j) := by
  have table : ∀ (i j : Code) (a : Fin 3), row i (row j a) = row (mulCode i j) a := by
    decide +kernel
  exact Equiv.ext (table i j)

private theorem perm_inv (i : Code) : (perm i)⁻¹ = perm (inverseCode i) := by
  exact Equiv.ext (fun _ => rfl)

private def pack : {n : Nat} → (Fin n → Bool) → Fin (2 ^ n)
  | 0, _ => 0
  | n + 1, f =>
    let rest := pack (fun i : Fin n => f i.succ)
    ⟨Nat.bit (f 0) rest.val, Nat.bit_lt_two_pow_succ_iff.mpr rest.isLt⟩

private theorem bit_pack {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (pack f).val.testBit i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.testBit_bit_zero _ _
    · change (Nat.bit (f 0) (pack (fun k : Fin n => f k.succ)).val).testBit
        j.val.succ = f j.succ
      rw [Nat.testBit_succ, Nat.bit_div_two]
      exact ih _ _

private def bit (m : Mask) (i : Code) : Bool := m.val.testBit i.val

private def represented (m : Mask) : Set P := {p | ∃ i : Code, bit m i = true ∧ perm i = p}

private theorem mem_represented (m : Mask) (i : Code) :
    perm i ∈ represented m ↔ bit m i = true := by
  constructor
  · rintro ⟨j, hj, he⟩
    rwa [perm_injective he] at hj
  · intro h
    exact ⟨i, h, rfl⟩

private theorem represent_all (S : Set P) : ∃ m : Mask, represented m = S := by
  classical
  refine ⟨pack (fun i : Code => decide (perm i ∈ S)), ?_⟩
  ext p
  obtain ⟨i, rfl⟩ := perm_surjective p
  rw [mem_represented]
  change (pack (fun i : Code => decide (perm i ∈ S))).val.testBit i.val = true ↔ _
  rw [bit_pack, decide_eq_true_eq]

private def evenPerm (p : P) : Prop := p = 1 ∨ ∀ a : Fin 3, p a ≠ a

private def exceptional (S : Set P) : Prop :=
  ∃ u v : P, u ≠ v ∧ (evenPerm u ↔ evenPerm v) ∧ S = {g | g ≠ u ∧ g ≠ v}

private theorem even_perm (i : Code) : evenPerm (perm i) ↔ i.val < 3 := by
  have table : ∀ i : Code, (i = 0 ∨ ∀ a : Fin 3, row i a ≠ a) ↔ i.val < 3 := by
    decide +kernel
  have identity : perm i = 1 ↔ i = 0 := by
    rw [← perm_one]
    exact perm_injective.eq_iff
  change (perm i = 1 ∨ ∀ a : Fin 3, row i a ≠ a) ↔ _
  rw [identity]
  exact table i

private abbrev Good (m : Mask) : Prop :=
  m ≠ 15 ∧ m ≠ 23 ∧ m ≠ 39 ∧ m ≠ 57 ∧ m ≠ 58 ∧ m ≠ 60

private abbrev OmitsSameParityPair (m : Mask) : Prop :=
  ∃ i j : Code, i ≠ j ∧ (i.val < 3 ↔ j.val < 3) ∧
    ∀ k : Code, bit m k = true ↔ k ≠ i ∧ k ≠ j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem good_characterization : ∀ m : Mask, Good m ↔ ¬ OmitsSameParityPair m := by
  decide +kernel

private theorem perm_ne (i j : Code) : perm i ≠ perm j ↔ i ≠ j :=
  not_congr perm_injective.eq_iff

private theorem exceptional_represented (m : Mask) :
    exceptional (represented m) ↔ OmitsSameParityPair m := by
  constructor
  · rintro ⟨u, v, huv, hpar, he⟩
    obtain ⟨i, rfl⟩ := perm_surjective u
    obtain ⟨j, rfl⟩ := perm_surjective v
    refine ⟨i, j, (perm_ne i j).mp huv, ?_, ?_⟩
    · simpa only [even_perm] using hpar
    · intro k
      rw [← mem_represented, he]
      change (perm k ≠ perm i ∧ perm k ≠ perm j) ↔ _
      rw [perm_ne, perm_ne]
  · rintro ⟨i, j, hij, hpar, hmem⟩
    refine ⟨perm i, perm j, (perm_ne i j).mpr hij, ?_, ?_⟩
    · simpa only [even_perm] using hpar
    · ext p
      obtain ⟨k, rfl⟩ := perm_surjective p
      change (perm k ∈ represented m) ↔ perm k ≠ perm i ∧ perm k ≠ perm j
      rw [mem_represented, perm_ne, perm_ne]
      exact hmem k

private theorem good_iff (m : Mask) : Good m ↔ ¬ exceptional (represented m) :=
  (good_characterization m).trans (not_congr (exceptional_represented m).symm)

private def someCode (f : Code → Bool) : Bool := (List.finRange 6).any f

private theorem someCode_true (f : Code → Bool) :
    someCode f = true ↔ ∃ i : Code, f i = true := by
  simp [someCode, List.any_eq_true]

private def mulMask (s t : Mask) : Mask :=
  pack (fun k : Code => someCode (fun i =>
    bit s i && bit t (mulCode (inverseCode i) k)))

private def product (S T : Set P) : Set P := {g | ∃ p ∈ S, ∃ q ∈ T, p * q = g}

private theorem represented_product (s t : Mask) :
    represented (mulMask s t) = product (represented s) (represented t) := by
  ext g
  obtain ⟨k, rfl⟩ := perm_surjective g
  rw [mem_represented]
  change (pack _).val.testBit k.val = true ↔
    ∃ p ∈ represented s, ∃ q ∈ represented t, p * q = perm k
  rw [bit_pack, someCode_true]
  constructor
  · rintro ⟨i, hi⟩
    rw [Bool.and_eq_true] at hi
    refine ⟨perm i, (mem_represented _ _).mpr hi.1, perm (mulCode (inverseCode i) k),
      (mem_represented _ _).mpr hi.2, ?_⟩
    rw [← perm_mul, ← perm_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  · rintro ⟨p, hp, q, hq, he⟩
    obtain ⟨i, rfl⟩ := perm_surjective p
    obtain ⟨j, rfl⟩ := perm_surjective q
    refine ⟨i, Bool.and_eq_true_iff.mpr ⟨(mem_represented _ _).mp hp, ?_⟩⟩
    have hj : mulCode (inverseCode i) k = j := by
      apply perm_injective
      rw [← perm_mul, ← perm_inv, ← he, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hj]
    exact (mem_represented _ _).mp hq

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem good_product : ∀ s t : Mask, Good s → Good t → Good (mulMask s t) := by
  decide +kernel

private def edge (B : Board) : Set P :=
  {p | ∀ a b : Fin 3, B a b = true → p a ≠ b}

private def boardMask (B : Board) : Mask :=
  pack (fun i : Code => !(B 0 (row i 0) || B 1 (row i 1) || B 2 (row i 2)))

private theorem represented_board (B : Board) : represented (boardMask B) = edge B := by
  ext g
  obtain ⟨i, rfl⟩ := perm_surjective g
  rw [mem_represented]
  change (pack _).val.testBit i.val = true ↔
    ∀ a b : Fin 3, B a b = true → row i a ≠ b
  rw [bit_pack]
  have constraints :
      (∀ a b : Fin 3, B a b = true → row i a ≠ b) ↔
        ∀ a : Fin 3, B a (row i a) = false := by
    constructor
    · intro h a
      cases hB : B a (row i a)
      · rfl
      · exact (h a _ hB rfl).elim
    · intro h a b hb eq
      subst b
      simp [h a] at hb
  rw [constraints]
  constructor
  · intro h a
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h
    fin_cases a
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · intro h
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff]
    exact ⟨⟨h 0, h 1⟩, h 2⟩

private def decodeBoard (m : Fin 512) : Board :=
  fun a b => m.val.testBit (a.val + 3 * b.val)

private def encodeBoard (B : Board) : Fin 512 :=
  pack (fun i : Fin 9 => B (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
    (⟨i.val / 3, by omega⟩))

private theorem decode_encode (B : Board) : decodeBoard (encodeBoard B) = B := by
  funext a b
  let i : Fin 9 := ⟨a.val + 3 * b.val, by omega⟩
  change (pack _).val.testBit i.val = B a b
  rw [bit_pack]
  have ha : (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = a := by
    apply Fin.ext
    change (a.val + 3 * b.val) % 3 = a.val
    omega
  have hb : (⟨i.val / 3, by omega⟩ : Fin 3) = b := by
    apply Fin.ext
    change (a.val + 3 * b.val) / 3 = b.val
    omega
  rw [ha, hb]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem good_decoded_board : ∀ b : Fin 512, Good (boardMask (decodeBoard b)) := by
  decide +kernel

private theorem good_board (B : Board) : Good (boardMask B) := by
  simpa only [decode_encode] using good_decoded_board (encodeBoard B)

-- Mark a cell exactly when none of the selected permutations occupies it.
private def basicBoard (m : Mask) : Board := fun a b =>
  !(someCode (fun i => bit m i && (row i a == b)))

-- The two pure triples and the six five-element sets need two factors.
private def factors (m : Mask) : Mask × Mask :=
  match m.val with
  | 7 => (3, 3)
  | 31 => (3, 11)
  | 47 => (3, 35)
  | 55 => (3, 19)
  | 56 => (3, 24)
  | 59 => (3, 25)
  | 61 => (3, 28)
  | 62 => (3, 26)
  | _ => (m, 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem good_realizes : ∀ m : Mask, Good m →
    mulMask (boardMask (basicBoard (factors m).1))
      (boardMask (basicBoard (factors m).2)) = m := by
  decide +kernel

private def ends (n : Nat) (B : Fin n → Board) : Set P :=
  {g : P | ∃ c : Fin (n + 1) → P,
    c 0 = 1 ∧ c (Fin.last n) = g.symm ∧
    ∀ (i : Fin n) (a b : Fin 3),
      B i a b = true → c i.castSucc a ≠ c i.succ b}

private theorem edge_relative (B : Board) (l r : P) :
    r⁻¹ * l ∈ edge B ↔ ∀ a b : Fin 3, B a b = true → l a ≠ r b := by
  change (∀ a b : Fin 3, B a b = true → r.symm (l a) ≠ b) ↔ _
  constructor
  · intro h a b hB eq
    exact h a b hB (by rw [eq, Equiv.symm_apply_apply])
  · intro h a b hB eq
    exact h a b hB (by simpa only [Equiv.apply_symm_apply] using congrArg r eq)

private theorem ends_zero (B : Fin 0 → Board) : ends 0 B = represented 1 := by
  ext p
  obtain ⟨i, rfl⟩ := perm_surjective p
  rw [mem_represented]
  have base : ∀ i : Code, bit 1 i = true ↔ i = 0 := by decide +kernel
  rw [base]
  change (∃ c : Fin 1 → P, c 0 = 1 ∧ c (Fin.last 0) = (perm i).symm ∧ _) ↔ _
  constructor
  · rintro ⟨c, h₀, h₁, _⟩
    have he : (perm i)⁻¹ = (1 : P) := h₁.symm.trans h₀
    apply perm_injective
    simpa only [perm_one, inv_inv, inv_one] using congrArg (fun p : P => p⁻¹) he
  · intro h
    subst i
    refine ⟨fun _ => 1, rfl, ?_, fun i => Fin.elim0 i⟩
    rw [perm_one]
    rfl

private theorem ends_succ (n : Nat) (B : Fin (n + 1) → Board) :
    ends (n + 1) B =
      product (edge (B (Fin.last n))) (ends n (fun i => B i.castSucc)) := by
  ext g
  constructor
  · rintro ⟨c, h₀, hlast, hc⟩
    let x : P := (c (Fin.last n).castSucc)⁻¹
    refine ⟨g * x⁻¹, ?_, x, ?_, inv_mul_cancel_right g x⟩
    · have h := (edge_relative (B (Fin.last n)) (c (Fin.last n).castSucc)
          (c (Fin.last (n + 1)))).mpr (hc (Fin.last n))
      change c (Fin.last (n + 1)) = g⁻¹ at hlast
      simpa only [hlast, inv_inv, x] using h
    · refine ⟨fun i => c i.castSucc, h₀, ?_, ?_⟩
      · change c (Fin.last n).castSucc = x⁻¹
        simp [x]
      · intro i a b hB
        exact hc i.castSucc a b hB
  · rintro ⟨p, hp, x, ⟨c, h₀, hlast, hc⟩, rfl⟩
    let d : Fin (n + 2) → P := Fin.snoc c (p * x).symm
    refine ⟨d, ?_, ?_, ?_⟩
    · simpa only [d, Fin.snoc_apply_zero] using h₀
    · exact Fin.snoc_last _ _
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hp' : ((p * x)⁻¹)⁻¹ * c (Fin.last n) ∈ edge (B (Fin.last n)) := by
          change c (Fin.last n) = x⁻¹ at hlast
          simpa only [hlast, inv_inv, mul_inv_cancel_right] using hp
        have h := (edge_relative (B (Fin.last n)) (c (Fin.last n)) (p * x).symm).mp hp'
        simpa only [d, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last] using h
      · simpa only [d, Fin.succ_castSucc, Fin.snoc_castSucc] using hc j

private theorem ends_one (B : Fin 1 → Board) : ends 1 B = edge (B 0) := by
  rw [ends_succ, ends_zero, ← represented_board]
  rw [← represented_product]
  have identity : ∀ m : Mask, mulMask m 1 = m := by decide +kernel
  rw [identity, represented_board]
  rfl

private theorem all_ends_good : ∀ (n : Nat) (B : Fin n → Board),
    ∃ m : Mask, Good m ∧ represented m = ends n B := by
  intro n
  induction n with
  | zero =>
    intro B
    exact ⟨1, by decide, (ends_zero B).symm⟩
  | succ n ih =>
    intro B
    obtain ⟨m, hm, he⟩ := ih (fun i => B i.castSucc)
    refine ⟨mulMask (boardMask (B (Fin.last n))) m,
      good_product _ _ (good_board _) hm, ?_⟩
    rw [represented_product, represented_board, he, ends_succ]

private theorem classification :
    (∀ (n : Nat) (B : Fin n → Board), ¬ exceptional (ends n B)) ∧
    (∀ S : Set P, ¬ exceptional S → ∃ B : Fin 2 → Board, ends 2 B = S) := by
  constructor
  · intro n B
    obtain ⟨m, hm, he⟩ := all_ends_good n B
    rw [← he]
    exact (good_iff m).mp hm
  · intro S hS
    obtain ⟨m, rfl⟩ := represent_all S
    let left := basicBoard (factors m).1
    let right := basicBoard (factors m).2
    let B : Fin 2 → Board := Fin.snoc (fun _ : Fin 1 => right) left
    refine ⟨B, ?_⟩
    rw [ends_succ, ends_one]
    change product (edge left) (edge right) = represented m
    rw [← represented_board left, ← represented_board right, ← represented_product]
    exact congrArg represented (good_realizes m ((good_iff m).mpr hS))

end PEqualNP.Outside.L_lib_3161

theorem PEqualNP.Outside.L_lib_3161 : let P := Equiv.Perm (Fin 3)
let Board := Fin 3 → Fin 3 → Bool
let even := fun (u : P) => u = 1 ∨ ∀ a : Fin 3, u a ≠ a
let exceptional := fun (S : Set P) =>
  ∃ u v : P, u ≠ v ∧ (even u ↔ even v) ∧ S = {g | g ≠ u ∧ g ≠ v}
let ends := fun (n : Nat) (B : Fin n → Board) =>
  {g : P | ∃ c : Fin (n + 1) → P,
    c 0 = 1 ∧ c (Fin.last n) = g.symm ∧
    ∀ (i : Fin n) (a b : Fin 3),
      B i a b = true → c i.castSucc a ≠ c i.succ b}
(∀ (n : Nat) (B : Fin n → Board), ¬ exceptional (ends n B)) ∧
  (∀ S : Set P, ¬ exceptional S → ∃ B : Fin 2 → Board, ends 2 B = S) := by
  exact PEqualNP.Outside.L_lib_3161.classification
