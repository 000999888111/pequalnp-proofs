import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3231

open Finset

private def Ld {n : ℕ} (w : Fin n → ℕ) (x : Fin n → Bool) (s : Bool) : ℕ :=
  ∑ i : Fin n, if x i = s then w i else 0

private def Dst {n : ℕ} (w : Fin n → ℕ) (x y : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i = y i then 0 else w i

private def Aa {n : ℕ} (w : Fin n → ℕ) (p q x : Fin n → Bool) (s : Bool) : ℕ :=
  ∑ i : Fin n, if p i = q i ∧ x i = s then w i else 0

private def Dd {n : ℕ} (w : Fin n → ℕ) (p q x : Fin n → Bool) (s : Bool) : ℕ :=
  ∑ i : Fin n, if p i ≠ q i ∧ x i = s then w i else 0

private def Om {n : ℕ} (w : Fin n → ℕ) (p q : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if p i = q i then w i else 0

private def sg {n : ℕ} (p y : Fin n → Bool) : Fin n → Bool :=
  fun i => if p i = true then !y i else y i

private def tg {n : ℕ} (p q y : Fin n → Bool) : Fin n → Bool :=
  fun i => if p i = q i then !y i else y i

private def zg {n : ℕ} (p q y : Fin n → Bool) : Fin n → Bool :=
  fun i => if p i = q i then true else y i

private theorem Ld_split {n : ℕ} (w : Fin n → ℕ) (p q x : Fin n → Bool) (s : Bool) :
    Ld w x s = Aa w p q x s + Dd w p q x s := by
  unfold Ld Aa Dd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i = q i <;> by_cases h2 : x i = s <;> simp [h, h2]

private theorem Aa_tot {n : ℕ} (w : Fin n → ℕ) (p q x : Fin n → Bool) :
    Aa w p q x false + Aa w p q x true = Om w p q := by
  unfold Aa Om
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i = q i <;> cases x i <;> simp [h]

private theorem sg_p {n : ℕ} (w : Fin n → ℕ) (p y : Fin n → Bool) :
    Dst w (sg p y) p = Ld w y true := by
  unfold Dst Ld sg
  refine Finset.sum_congr rfl fun i _ => ?_
  cases y i <;> cases p i <;> simp

private theorem sg_q {n : ℕ} (w : Fin n → ℕ) (p q y : Fin n → Bool) :
    Dst w (sg p y) q = Aa w p q y true + Dd w p q y false := by
  unfold Dst Aa Dd sg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases y i <;> cases p i <;> cases q i <;> simp

private theorem sg_inv {n : ℕ} (p : Fin n → Bool) : Function.Involutive (sg p) := by
  intro y
  funext i
  unfold sg
  cases y i <;> cases p i <;> simp

private theorem tg_inv {n : ℕ} (p q : Fin n → Bool) : Function.Involutive (tg p q) := by
  intro y
  funext i
  unfold tg
  by_cases h : p i = q i <;> simp [h]

private theorem tg_A {n : ℕ} (w : Fin n → ℕ) (p q y : Fin n → Bool) (s : Bool) :
    Aa w p q (tg p q y) s = Aa w p q y (!s) := by
  unfold Aa tg
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i = q i <;> cases y i <;> cases s <;> simp [h]

private theorem tg_D {n : ℕ} (w : Fin n → ℕ) (p q y : Fin n → Bool) (s : Bool) :
    Dd w p q (tg p q y) s = Dd w p q y s := by
  unfold Dd tg
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i = q i <;> simp [h]

private theorem zg_A0 {n : ℕ} (w : Fin n → ℕ) (p q y : Fin n → Bool) :
    Aa w p q (zg p q y) false = 0 := by
  unfold Aa zg
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : p i = q i <;> simp [h]

private theorem zg_A1 {n : ℕ} (w : Fin n → ℕ) (p q y : Fin n → Bool) :
    Aa w p q (zg p q y) true = Om w p q := by
  unfold Aa zg Om
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i = q i <;> simp [h]

private theorem zg_D {n : ℕ} (w : Fin n → ℕ) (p q y : Fin n → Bool) (s : Bool) :
    Dd w p q (zg p q y) s = Dd w p q y s := by
  unfold Dd zg
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i = q i <;> simp [h]

private theorem pair {n : ℕ} (w : Fin n → ℕ) (p q : Fin n → Bool) :
    (∑ x, min (Ld w x false) (Ld w x true)) ≤ ∑ x, min (Dst w x p) (Dst w x q) ∧
    ((∑ x, min (Dst w x p) (Dst w x q)) = ∑ x, min (Ld w x false) (Ld w x true) ↔
      ∀ x, Dd w p q x false + Om w p q ≤ Dd w p q x true ∨
        Dd w p q x true + Om w p q ≤ Dd w p q x false) := by
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → Bool) → ℕ, ∀ y,
      F y = Aa w p q y true + min (Dd w p q y false) (Dd w p q y true) := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (Fin n → Bool) → ℕ, ∀ y,
      G y = min (Ld w y false) (Ld w y true) := ⟨_, fun _ => rfl⟩
  have S1 : (∑ y, F y) = ∑ x, min (Dst w x p) (Dst w x q) :=
    Fintype.sum_bijective (sg p) (sg_inv p).bijective _ _ (fun y => by
      rw [hF, sg_p, sg_q, Ld_split w p q y true]; omega)
  have S0 : (∑ y, G y) = ∑ x, min (Ld w x false) (Ld w x true) :=
    Finset.sum_congr rfl fun y _ => hG y
  have SG : (∑ y, G (tg p q y)) = ∑ y, G y :=
    Fintype.sum_bijective (tg p q) (tg_inv p q).bijective _ _ (fun y => rfl)
  have SF : (∑ y, F (tg p q y)) = ∑ y, F y :=
    Fintype.sum_bijective (tg p q) (tg_inv p q).bijective _ _ (fun y => rfl)
  have pt : ∀ y, G y + G (tg p q y) ≤ F y + F (tg p q y) := by
    intro y
    rw [hG, hG, hF, hF, Ld_split w p q y false, Ld_split w p q y true,
      Ld_split w p q (tg p q y) false, Ld_split w p q (tg p q y) true]
    simp only [tg_A, tg_D, Bool.not_true, Bool.not_false]
    omega
  have ptE : ∀ y, G y + G (tg p q y) = F y + F (tg p q y) ↔
      (Aa w p q y false + Dd w p q y false ≤ Aa w p q y true + Dd w p q y true ∧
        Aa w p q y true + Dd w p q y false ≤ Aa w p q y false + Dd w p q y true) ∨
      (Aa w p q y true + Dd w p q y true ≤ Aa w p q y false + Dd w p q y false ∧
        Aa w p q y false + Dd w p q y true ≤ Aa w p q y true + Dd w p q y false) := by
    intro y
    rw [hG, hG, hF, hF, Ld_split w p q y false, Ld_split w p q y true,
      Ld_split w p q (tg p q y) false, Ld_split w p q (tg p q y) true]
    simp only [tg_A, tg_D, Bool.not_true, Bool.not_false]
    omega
  have sumG : (∑ y, (G y + G (tg p q y))) = 2 * ∑ y, G y := by
    rw [Finset.sum_add_distrib, SG]; ring
  have sumF : (∑ y, (F y + F (tg p q y))) = 2 * ∑ y, F y := by
    rw [Finset.sum_add_distrib, SF]; ring
  have le2 : (∑ y, (G y + G (tg p q y))) ≤ ∑ y, (F y + F (tg p q y)) :=
    Finset.sum_le_sum fun y _ => pt y
  rw [← S1, ← S0]
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq x
    have e2 : (∑ y, (G y + G (tg p q y))) = ∑ y, (F y + F (tg p q y)) := by omega
    have hall := (Finset.sum_eq_sum_iff_of_le (fun y _ => pt y)).1 e2
    have h1 := (ptE (zg p q x)).1 (hall _ (Finset.mem_univ _))
    rw [zg_A0, zg_A1, zg_D, zg_D] at h1
    omega
  · intro hc
    have hall : ∀ y ∈ (Finset.univ : Finset (Fin n → Bool)),
        G y + G (tg p q y) = F y + F (tg p q y) := by
      intro y _
      refine (ptE y).2 ?_
      have h1 := hc y
      have h2 := Aa_tot w p q y
      omega
    have := (Finset.sum_eq_sum_iff_of_le (fun y _ => pt y)).2 hall
    omega

private theorem Dst_const {n : ℕ} (w : Fin n → ℕ) (x : Fin n → Bool) (b : Bool) :
    Dst w x (fun _ => b) = Ld w x (!b) := by
  unfold Dst Ld
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> cases b <;> simp

private theorem main (n : ℕ) (w : Fin n → ℕ) {F : Fintype (Fin n → Bool)} :
    (∀ (enc : (Fin n → Bool) → Bool) (dec : Bool → Fin n → Bool),
      (∑ x ∈ @Finset.univ _ F, min (Ld w x false) (Ld w x true)) ≤
        ∑ x ∈ @Finset.univ _ F, Dst w x (dec (enc x))) ∧
    (∑ x ∈ @Finset.univ _ F, Dst w x (fun _ => decide (Ld w x false ≤ Ld w x true))) =
      ∑ x ∈ @Finset.univ _ F, min (Ld w x false) (Ld w x true) ∧
    ∀ p q : Fin n → Bool,
      ((∑ x ∈ @Finset.univ _ F, min (Dst w x p) (Dst w x q)) =
          ∑ x ∈ @Finset.univ _ F, min (Ld w x false) (Ld w x true) ↔
        ∀ x, Dd w p q x false + Om w p q ≤ Dd w p q x true ∨
          Dd w p q x true + Om w p q ≤ Dd w p q x false) := by
  obtain rfl : F = @Pi.instFintype (Fin n) (fun _ => Bool) (instDecidableEqFin n) (Fin.fintype n) (fun _ => Bool.fintype) := Subsingleton.elim _ _
  refine ⟨fun enc dec => ?_, ?_, fun p q => (pair w p q).2⟩
  · refine le_trans (pair w (dec false) (dec true)).1 (Finset.sum_le_sum fun x _ => ?_)
    cases enc x
    · exact min_le_left _ _
    · exact min_le_right _ _
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Dst_const]
    by_cases h : Ld w x false ≤ Ld w x true
    · simp only [h, decide_true, Bool.not_true]; omega
    · simp only [h, decide_false, Bool.not_false]; omega

theorem ite_c {α : Type} {P : Prop} [d : Decidable P] (a b : α) :
    @ite α P (Classical.propDecidable P) a b = @ite α P d a b := by
  congr

theorem dec_c {P : Prop} [d : Decidable P] :
    @decide P (Classical.propDecidable P) = @decide P d := by
  congr

end PEqualNP.Outside.L_lib_3231

theorem PEqualNP.Outside.L_lib_3231 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ, let I := Fin n
  let W := I → Bool
  ∀ w : I → ℕ,
    let dist := fun (x y : W) => ∑ i : I, if x i = y i then 0 else w i
    let load := fun (x : W) (s : Bool) => ∑ i : I, if x i = s then w i else 0
    let value := ∑ x : W, min (load x false) (load x true)
    let majority := fun (x : W) => decide (load x false ≤ load x true)
    (∀ (enc : W → Bool) (dec : Bool → W), value ≤ ∑ x : W, dist x (dec (enc x))) ∧
    (∑ x : W, dist x (fun _ => majority x)) = value ∧
    ∀ p q : W,
      let omitted := ∑ i : I, if p i = q i then w i else 0
      let part := fun (x : W) (s : Bool) =>
        ∑ i : I, if p i ≠ q i ∧ x i = s then w i else 0
      (∑ x : W, min (dist x p) (dist x q)) = value ↔
        ∀ x : W, part x false + omitted ≤ part x true ∨ part x true + omitted ≤ part x false) := by
  intro n
  dsimp only
  intro w
  simp only [PEqualNP.Outside.L_lib_3231.ite_c, PEqualNP.Outside.L_lib_3231.dec_c]
  exact PEqualNP.Outside.L_lib_3231.main n w
