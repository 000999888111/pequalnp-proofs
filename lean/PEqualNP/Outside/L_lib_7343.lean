import Mathlib

namespace PEqualNP.Outside.L_lib_7343

open scoped BigOperators

abbrev E := QuadraticAlgebra ℤ (-1) (-1)

def cr (v : ZMod 3) : ℤ := if v = 0 then 1 else if v = 1 then 0 else -1

def ci (v : ZMod 3) : ℤ := if v = 0 then 0 else if v = 1 then 1 else -1

def chi (v : ZMod 3) : E := ⟨cr v, ci v⟩

lemma chi_zero : chi 0 = 1 := by decide

lemma chi_add (v w : ZMod 3) : chi (v + w) = chi v * chi w := by
  fin_cases v <;> fin_cases w <;> decide

lemma chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 3) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert i s hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, chi_add, ih]

lemma local_norm (a b : ZMod 3) :
    QuadraticAlgebra.norm (∑ t : ZMod 3, chi (a * t * t + b * t)) =
      if a = 0 then if b = 0 then (9 : ℤ) else 0 else 3 := by
  fin_cases a <;> fin_cases b <;> decide

lemma norm_sum (n : ℕ) (a b : Fin n → ZMod 3) :
    QuadraticAlgebra.norm (Finset.univ.sum (fun (x : Fin n → ZMod 3) =>
      chi (Finset.univ.sum (fun (i : Fin n) => a i * x i * x i + b i * x i)))) =
      ∏ i : Fin n, (if a i = 0 then if b i = 0 then (9 : ℤ) else 0 else 3) := by
  simp_rw [chi_sum]
  rw [← Fintype.prod_sum (fun (i : Fin n) (t : ZMod 3) => chi (a i * t * t + b i * t))]
  rw [map_prod]
  simp_rw [local_norm]

lemma product_value (n : ℕ) (a b : Fin n → ZMod 3)
    (h : ∀ i, a i = 0 → b i = 0) :
    (∏ i : Fin n, (if a i = 0 then if b i = 0 then (9 : ℤ) else 0 else 3)) =
      (3 : ℤ) ^ (2 * n - (Finset.univ.filter (fun i => a i ≠ 0)).card) := by
  classical
  have ht (i : Fin n) : (if a i = 0 then if b i = 0 then (9 : ℤ) else 0 else 3) =
      if a i = 0 then (9 : ℤ) else 3 := by
    by_cases hi : a i = 0
    · simp [hi, h i hi]
    · simp [hi]
  simp_rw [ht]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => a i = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have he : 2 * (Finset.univ.filter (fun i => a i = 0)).card +
      (Finset.univ.filter (fun i => ¬ a i = 0)).card =
      2 * n - (Finset.univ.filter (fun i => a i ≠ 0)).card := by
    simp only [ne_eq] at *
    omega
  rw [show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_add, he]

lemma result (n : ℕ) (a b : Fin n → ZMod 3) :
    let z : E := Finset.univ.sum (fun (x : Fin n → ZMod 3) =>
      chi (Finset.univ.sum (fun (i : Fin n) => a i * x i * x i + b i * x i)))
    let r := (Finset.univ.filter (fun i => a i ≠ 0)).card
    ((∃ i, a i = 0 ∧ b i ≠ 0) → QuadraticAlgebra.norm z = 0) ∧
    ((∀ i, a i = 0 → b i = 0) → QuadraticAlgebra.norm z = (3 : ℤ) ^ (2 * n - r) ∧
      0 < QuadraticAlgebra.norm z) := by
  classical
  dsimp only
  rw [norm_sum]
  constructor
  · rintro ⟨i, ha, hb⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [ha, hb]
  · intro h
    rw [product_value n a b h]
    exact ⟨rfl, pow_pos (by norm_num) _⟩

lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → E) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (QuadraticAlgebra.reₗ (-1 : ℤ) (-1)) f s

lemma im_sum {ι : Type*} (s : Finset ι) (f : ι → E) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum (QuadraticAlgebra.imₗ (-1 : ℤ) (-1)) f s

end PEqualNP.Outside.L_lib_7343

open PEqualNP.Outside.L_lib_7343

theorem PEqualNP.Outside.L_lib_7343 :
∀ (n : ℕ) (a b : Fin n → ZMod 3),
  let chiRe (v : ZMod 3) : ℤ :=
    if v = (0 : ZMod 3) then (1 : ℤ) else if v = (1 : ZMod 3) then (0 : ℤ) else (-1 : ℤ)
  let chiIm (v : ZMod 3) : ℤ :=
    if v = (0 : ZMod 3) then (0 : ℤ) else if v = (1 : ZMod 3) then (1 : ℤ) else (-1 : ℤ)
  let Q (x : Fin n → ZMod 3) : ZMod 3 :=
    (Finset.univ : Finset (Fin n)).sum (fun i : Fin n => a i * x i * x i + b i * x i)
  let SRe : ℤ :=
    (Finset.univ : Finset (Fin n → ZMod 3)).sum (fun x => chiRe (Q x))
  let SIm : ℤ :=
    (Finset.univ : Finset (Fin n → ZMod 3)).sum (fun x => chiIm (Q x))
  let normSq : ℤ := SRe * SRe - SRe * SIm + SIm * SIm
  let r : ℕ :=
    ((Finset.univ : Finset (Fin n)).filter (fun i : Fin n => a i ≠ (0 : ZMod 3))).card
  ((∃ i : Fin n, a i = (0 : ZMod 3) ∧ b i ≠ (0 : ZMod 3)) → normSq = (0 : ℤ)) ∧
  ((∀ i : Fin n, a i = (0 : ZMod 3) → b i = (0 : ZMod 3)) →
    normSq = (3 : ℤ) ^ (2 * n - r) ∧ (0 : ℤ) < normSq) := by
  intro n a b
  have h := result n a b
  simpa [QuadraticAlgebra.norm_def, chi, cr, ci,
    re_sum, im_sum, sub_eq_add_neg, mul_assoc, neg_mul] using h
