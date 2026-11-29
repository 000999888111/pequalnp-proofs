import PEqualNP.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PEqualNP.Outside.L_lib_2074

open Finset Equiv

noncomputable def avg {n : ℕ} (f : Perm (Fin n) → ℝ) : ℝ :=
  (∑ σ, f σ) / Fintype.card (Perm (Fin n))

lemma avg_const {n : ℕ} (c : ℝ) : avg (n := n) (fun _ => c) = c := by
  have h : (Fintype.card (Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, h, mul_div_cancel_left₀]

lemma avg_linear {n : ℕ} (f g : Perm (Fin n) → ℝ) (a b : ℝ) :
    avg (fun σ => a*f σ + b*g σ) = a*avg f + b*avg g := by
  simp only [avg, sum_add_distrib, ← mul_sum]; ring

lemma avg_mono {n : ℕ} {f g : Perm (Fin n) → ℝ} (h : ∀ σ, f σ ≤ g σ) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun σ _ => h σ)) (by positivity)

lemma avg_right {n : ℕ} (f : Perm (Fin n) → ℝ) (t : Perm (Fin n)) :
    avg (fun σ => f (σ*t)) = avg f := by
  unfold avg
  rw [show (∑ σ, f (σ*t)) = ∑ σ, f σ from Equiv.sum_comp (Equiv.mulRight t) f]

def middle {n : ℕ} (a b c : Fin n) : ℝ := if a < c ∧ c < b ∨ b < c ∧ c < a then 1 else 0

lemma middle_avg {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    avg (fun σ : Perm (Fin n) => middle (σ a) (σ b) (σ c)) = 1/3 := by
  classical
  let f := fun σ : Perm (Fin n) => middle (σ a) (σ b) (σ c)
  let g := fun σ : Perm (Fin n) => f (σ * swap a c)
  let h := fun σ : Perm (Fin n) => f (σ * swap b c)
  have hg : avg g = avg f := avg_right f _
  have hh : avg h = avg f := avg_right f _
  have ones : (fun σ => f σ + g σ + h σ) = fun _ => (1 : ℝ) := by
    funext σ
    have ab := σ.injective.ne hab
    have ac := σ.injective.ne hac
    have bc := σ.injective.ne hbc
    simp only [g, h, f, Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne hab.symm hbc, swap_apply_of_ne_of_ne hab hac, middle]
    split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  have H := congrArg avg ones
  have H₁ := avg_linear (fun σ => f σ+g σ) h 1 1
  have H₂ := avg_linear f g 1 1
  simp only [one_mul] at H₁ H₂
  rw [H₁, H₂, hg, hh, avg_const] at H
  change avg f = 1/3
  linarith

noncomputable def fac {n : ℕ} (p : ℝ) (a b : Fin n) : ℝ :=
  if b < a then 1-p else 1

lemma paired {n : ℕ} {a b c : Fin n} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (p r : ℝ) :
    (1-p/2-fac p a b)*fac r b c + (1-p/2-fac p b a)*fac r a c =
      (p*r/2)*middle a b c := by
  unfold fac middle
  split_ifs <;> first | (exfalso; omega) | ring

lemma local_gap {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (w : Perm (Fin n) → ℝ)
    (hw : ∀ σ, 0 ≤ w σ ∧ w σ ≤ 1) (hs : ∀ σ, w (σ * swap a b) = w σ) :
    let next := fun σ : Perm (Fin n) => fac r (σ b) (σ c) * w σ
    let both := fun σ : Perm (Fin n) => fac p (σ a) (σ b) * next σ
    0 ≤ (1-p/2)*avg next - avg both ∧ (1-p/2)*avg next - avg both ≤ p*r/12 := by
  intro next both
  let δ := fun σ : Perm (Fin n) => (1-p/2)*next σ - both σ
  have hδ : avg δ = (1-p/2)*avg next - avg both := by
    simpa [δ, sub_eq_add_neg] using avg_linear next both (1-p/2) (-1)
  let m := fun σ : Perm (Fin n) => middle (σ a) (σ b) (σ c)
  have hm : avg m = 1/3 := middle_avg hab hac hbc
  let sw := swap a b
  have hsδ : (fun σ => δ σ + δ (σ*sw)) = fun σ => (p*r/2)*m σ*w σ := by
    funext σ
    simp only [δ, next, both, sw, Perm.mul_apply, swap_apply_left, swap_apply_right,
      swap_apply_of_ne_of_ne hac.symm hbc.symm, hs, m]
    linear_combination w σ * paired (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne hbc) p r
  have hav := avg_linear δ (fun σ => δ (σ*sw)) 1 1
  simp only [one_mul, avg_right] at hav
  rw [hsδ] at hav
  have mpos (σ : Perm (Fin n)) : 0 ≤ m σ := by unfold m middle; split <;> norm_num
  have co : 0 ≤ p*r/2 := by positivity
  have hlo : avg (n := n) (fun _ => 0) ≤ avg (fun σ => p*r/2*m σ*w σ) :=
    avg_mono fun σ => mul_nonneg (mul_nonneg co (mpos σ)) (hw σ).1
  have hup : avg (fun σ => p*r/2*m σ*w σ) ≤ avg (fun σ => p*r/2*m σ + 0*m σ) :=
    avg_mono fun σ => by simpa using mul_le_mul_of_nonneg_left (hw σ).2 (mul_nonneg co (mpos σ))
  rw [avg_const, hav] at hlo
  rw [hav, avg_linear, hm] at hup
  rw [← hδ]
  constructor <;> linarith

lemma last_gap {n : ℕ} {a b : Fin n} (hab : a ≠ b) (p : ℝ) :
    avg (fun σ : Perm (Fin n) => fac p (σ a) (σ b)) = 1-p/2 := by
  let f := fun σ : Perm (Fin n) => fac p (σ a) (σ b)
  have pair : (fun σ => f σ + f (σ * swap a b)) = fun _ => 2-p := by
    funext σ
    have h := σ.injective.ne hab
    simp only [f, Perm.mul_apply, swap_apply_left, swap_apply_right, fac]
    split_ifs <;> first | (exfalso; omega) | ring
  have h := avg_linear f (fun σ => f (σ * swap a b)) 1 1
  simp only [one_mul, avg_right] at h
  rw [pair, avg_const] at h
  change avg f = 1-p/2
  linarith


def tailSet (k m : ℕ) : Finset (Fin k) := univ.filter (fun i => m ≤ i.val)

lemma tail_zero (k : ℕ) : tailSet k 0 = univ := by ext i; simp [tailSet]

lemma tail_empty {k m : ℕ} (hm : k ≤ m) : tailSet k m = ∅ := by
  ext i
  simp [tailSet, show ¬m ≤ i.val by omega]

lemma tail_split {k : ℕ} (i : Fin k) : tailSet k i.val = insert i (tailSet k (i.val+1)) := by
  ext j
  simp only [tailSet, mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
  omega

lemma not_tail {k : ℕ} (i : Fin k) : i ∉ tailSet k (i.val+1) := by simp [tailSet]

noncomputable def edgeVal {k : ℕ} (q : Fin k → ℝ) (σ : Perm (Fin (k+1))) (i : Fin k) : ℝ :=
  fac (q i) (σ i.castSucc) (σ i.succ)

noncomputable def weight {k : ℕ} (q : Fin k → ℝ) (m : ℕ) (σ : Perm (Fin (k+1))) : ℝ :=
  ∏ i ∈ tailSet k m, edgeVal q σ i

lemma weight_split {k : ℕ} (q : Fin k → ℝ) (i : Fin k) (σ : Perm (Fin (k+1))) :
    weight q i.val σ = edgeVal q σ i * weight q (i.val+1) σ := by
  simp only [weight, tail_split i, prod_insert (not_tail i)]

lemma weight_range {k : ℕ} {q : Fin k → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (m : ℕ)
    (σ : Perm (Fin (k+1))) : 0 ≤ weight q m σ ∧ weight q m σ ≤ 1 := by
  have h (i : Fin k) : 0 ≤ edgeVal q σ i ∧ edgeVal q σ i ≤ 1 := by
    unfold edgeVal fac
    split <;> constructor <;> linarith [(hq i).1, (hq i).2]
  exact ⟨prod_nonneg (fun i _ => (h i).1), prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

lemma weight_unchanged {k : ℕ} (q : Fin k → ℝ) (i : Fin k) (σ : Perm (Fin (k+1))) :
    weight q (i.val+2) (σ * swap i.castSucc i.succ) = weight q (i.val+2) σ := by
  unfold weight
  refine prod_congr rfl fun j hj => ?_
  have hjv := (mem_filter.mp hj).2
  change i.val+2 ≤ j.val at hjv
  have hfix (a : Fin (k+1)) (h : i.val+2 ≤ a.val) : swap i.castSucc i.succ a = a := by
    apply swap_apply_of_ne_of_ne <;> intro he <;> have he' := congrArg Fin.val he <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at he' <;> omega
  simp only [edgeVal, Perm.mul_apply, hfix j.castSucc (by simpa using hjv),
    hfix j.succ (by simp only [Fin.val_succ]; omega)]

noncomputable def adjTerm {k : ℕ} (q : Fin k → ℝ) (i : Fin k) : ℝ :=
  (univ.filter (fun j : Fin k => i.val+1 = j.val)).sum (fun j => q i*q j)

lemma peel {k : ℕ} (q : Fin k → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (i : Fin k) :
    let diff := (1-q i/2)*avg (weight q (i.val+1)) - avg (weight q i.val)
    0 ≤ diff ∧ diff ≤ adjTerm q i/12 := by
  dsimp only
  have hab : i.castSucc ≠ i.succ := by exact fun e => by have h := congrArg Fin.val e; simp at h
  by_cases hn : i.val+1 < k
  · let j : Fin k := ⟨i.val+1, hn⟩
    have hb : j.castSucc = i.succ := Fin.ext rfl
    have hac : i.castSucc ≠ j.succ := by intro e; have h := congrArg Fin.val e; simp only [Fin.val_castSucc, Fin.val_succ, j] at h; omega
    have hbc : i.succ ≠ j.succ := by intro e; have h := congrArg Fin.val e; simp [j] at h
    have hv : univ.filter (fun s : Fin k => i.val+1 = s.val) = {j} := by
      ext s; simp [j, Fin.ext_iff, eq_comm]
    have step := local_gap hab hac hbc (q i) (q j) (hq i).1 (hq j).1
      (weight q (i.val+2)) (weight_range hq _) (weight_unchanged q i)
    have wn : weight q (i.val+1) = fun σ => fac (q j) (σ i.succ) (σ j.succ) * weight q (i.val+2) σ := by
      funext σ
      have H := weight_split q j σ
      simpa only [edgeVal, hb] using H
    have wb : weight q i.val = fun σ => fac (q i) (σ i.castSucc) (σ i.succ) * weight q (i.val+1) σ := by
      funext σ; exact weight_split q i σ
    rw [adjTerm, hv, sum_singleton, wb, wn]
    exact step
  · have hn' : k ≤ i.val+1 := by omega
    have empty : univ.filter (fun s : Fin k => i.val+1 = s.val) = ∅ := by
      ext s; simp [show i.val+1 ≠ s.val by omega]
    have wn : weight q (i.val+1) = fun _ => 1 := by funext σ; simp [weight, tail_empty hn']
    have wb : weight q i.val = fun σ => fac (q i) (σ i.castSucc) (σ i.succ) := by
      funext σ; rw [weight_split, wn, mul_one]; rfl
    rw [adjTerm, empty, sum_empty, wn, wb, avg_const, last_gap hab]
    simp

noncomputable def ideal {k : ℕ} (q : Fin k → ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ tailSet k m, (1-q i/2)

lemma approx {k : ℕ} (q : Fin k → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    0 ≤ ideal q 0 - avg (weight q 0) ∧ ideal q 0 - avg (weight q 0) ≤ (∑ i, adjTerm q i)/12 := by
  have alltails : ∀ t m : ℕ, m+t=k →
      0 ≤ ideal q m - avg (weight q m) ∧
        ideal q m - avg (weight q m) ≤ (∑ i ∈ tailSet k m, adjTerm q i)/12 := by
    intro t; induction t with
    | zero =>
      intro m h; have hm : k ≤ m := by omega
      have ew : weight q m = fun _ => 1 := by funext σ; simp [weight, tail_empty hm]
      simp [ideal, tail_empty hm, ew, avg_const]
    | succ t ih =>
      intro m h
      let i : Fin k := ⟨m, by omega⟩
      have H := ih (m+1) (by omega)
      have L := peel q hq i
      have lo : 0 ≤ 1-q i/2 := by linarith [(hq i).2]
      have hi : 1-q i/2 ≤ 1 := by linarith [(hq i).1]
      have z := mul_nonneg lo H.1
      have u := mul_le_of_le_one_left H.1 hi
      have p : ideal q m = (1-q i/2)*ideal q (m+1) := by
        change ideal q i.val = _; simp only [ideal, tail_split i, prod_insert (not_tail i)]; rfl
      change 0 ≤ (1-q i/2)*avg (weight q (m+1)) - avg (weight q m) ∧ _ at L
      have s : (∑ j ∈ tailSet k m, adjTerm q j) = adjTerm q i + ∑ j ∈ tailSet k (m+1), adjTerm q j := by
        rw [show tailSet k m = insert i (tailSet k (m+1)) from tail_split i, sum_insert (not_tail i)]
      rw [p,s]
      constructor <;> nlinarith [L.1, L.2, H.2]
  simpa only [tail_zero] using alltails k 0 (by omega)

lemma exp_corner (x : ℝ) (hx : 0 ≤ x) :
    1-x ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 1-x+x^2/2 := by
  constructor
  · linarith [Real.add_one_le_exp (-x)]
  · rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos x)]
    have h : 0 ≤ 1-x+x^2/2 := by nlinarith [sq_nonneg (x-1)]
    have := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hx) h
    nlinarith [sq_nonneg (x^2)]

lemma exp_prod {k : ℕ} (q : Fin k → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (s : Finset (Fin k)) :
    let A := ∏ i ∈ s, (1-q i/2)
    let E := Real.exp (-(s.sum q)/2)
    0 ≤ E-A ∧ E-A ≤ (∑ i ∈ s, (q i)^2)/8 := by
  dsimp only
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h := exp_corner (q i/2) (by positivity [(hq i).1])
    have hlo : 0 ≤ 1-q i/2 := by linarith [(hq i).2]
    have hle : Real.exp (-(q i/2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [(hq i).1])
    have A0 : 0 ≤ ∏ j ∈ s, (1-q j/2) := prod_nonneg (fun j _ => by linarith [(hq j).2])
    have A1 : (∏ j ∈ s, (1-q j/2)) ≤ 1 := prod_le_one₀ (fun j _ => by linarith [(hq j).2]) (fun j _ => by linarith [(hq j).1])
    rw [sum_insert hi, prod_insert hi, sum_insert hi, show -(q i+s.sum q)/2 = -(q i/2) + -(s.sum q)/2 by ring, Real.exp_add]
    have d := sub_nonneg.mpr h.1
    have v := mul_nonneg (Real.exp_nonneg (-(q i/2))) ih.1
    have y := mul_nonneg d A0
    have u := mul_le_of_le_one_left ih.1 hle
    have z := mul_le_of_le_one_right d A1
    constructor <;> nlinarith [ih.2, h.2]


lemma combined : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : Nat) (q : Fin k → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
let V := Fin (k+1)
let desc := fun (σ : Equiv.Perm V) => (Finset.univ : Finset (Fin k)).filter
  (fun i => σ i.succ < σ i.castSucc)
let U := (Finset.univ : Finset (Equiv.Perm V)).sum
  (fun σ => (desc σ).prod (fun i => 1 - q i)) / (k+1).factorial
let A := Finset.univ.prod (fun i => 1 - q i/2)
let adjacent := (Finset.univ : Finset (Fin k)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin k => i.val+1 = j.val)).sum (fun j => q i * q j))
0 ≤ A-U ∧ A-U ≤ adjacent/12 ∧
  0 ≤ Real.exp (-(Finset.univ.sum q)/2)-U ∧
  Real.exp (-(Finset.univ.sum q)/2)-U ≤
    (Finset.univ.sum (fun i => (q i)^2))/8 + adjacent/12) := by
  intro k q hq V desc U A adjacent
  classical
  have hw : avg (weight q 0) = U := by
    simp only [U, desc, V, avg, Fintype.card_perm, Fintype.card_fin, weight, tail_zero,
      edgeVal, fac, prod_filter]
    congr 1
    refine sum_congr (by ext; simp) fun σ _ => ?_
    refine prod_congr (by ext; simp) fun i _ => ?_
    by_cases hi : σ i.succ < σ i.castSucc <;> simp [hi]
  have ha : ideal q 0 = A := by simp [ideal, tail_zero, A]
  have hadj : (∑ i, adjTerm q i) = adjacent := by
    unfold adjacent adjTerm
    refine sum_congr (by ext; simp) fun i _ => ?_
    exact sum_congr (by ext j; simp) fun _ _ => rfl
  have h := approx q hq
  rw [ha, hw, hadj] at h
  have e := exp_prod q hq univ
  change 0 ≤ Real.exp (-(univ.sum q)/2)-A ∧ Real.exp (-(univ.sum q)/2)-A ≤ _ at e
  exact ⟨h.1, h.2, by linarith [e.1,h.1], by linarith [e.2,h.2]⟩

end PEqualNP.Outside.L_lib_2074

theorem PEqualNP.Outside.L_lib_2074 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : Nat) (q : Fin k → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
let V := Fin (k+1)
let desc := fun (σ : Equiv.Perm V) => (Finset.univ : Finset (Fin k)).filter
  (fun i => σ i.succ < σ i.castSucc)
let U := (Finset.univ : Finset (Equiv.Perm V)).sum
  (fun σ => (desc σ).prod (fun i => 1 - q i)) / (k+1).factorial
let A := Finset.univ.prod (fun i => 1 - q i/2)
let adjacent := (Finset.univ : Finset (Fin k)).sum (fun i =>
  (Finset.univ.filter (fun j : Fin k => i.val+1 = j.val)).sum (fun j => q i * q j))
0 ≤ A-U ∧ A-U ≤ adjacent/12 ∧
  0 ≤ Real.exp (-(Finset.univ.sum q)/2)-U ∧
  Real.exp (-(Finset.univ.sum q)/2)-U ≤
    (Finset.univ.sum (fun i => (q i)^2))/8 + adjacent/12) := PEqualNP.Outside.L_lib_2074.combined
