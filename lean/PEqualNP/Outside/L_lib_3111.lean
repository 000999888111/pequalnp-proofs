import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_3111_aux

private lemma finRotate_val_lt {q : ℕ} (i : Fin q) (hi : i.val + 1 < q) :
    (finRotate q i).val = i.val + 1 := by
  cases q with
  | zero => omega
  | succ m =>
    have hlt : i.val < m := by omega
    have h : finRotate (m + 1) ⟨i.val, i.isLt⟩ = ⟨i.val + 1, by omega⟩ := finRotate_of_lt hlt
    exact congrArg Fin.val h

private lemma finRotate_val_last {q : ℕ} (hq : 1 ≤ q) :
    (finRotate q ⟨q - 1, by omega⟩).val = 0 := by
  cases q with
  | zero => omega
  | succ m =>
    have h : finRotate (m + 1) ⟨m, Nat.lt_succ_self m⟩ = ⟨0, Nat.zero_lt_succ m⟩ := finRotate_last'
    exact congrArg Fin.val h

private lemma finRotate_symm_zero {q : ℕ} (hq : 1 ≤ q) :
    (finRotate q).symm ⟨0, by omega⟩ = ⟨q - 1, by omega⟩ := by
  apply (finRotate q).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  exact (finRotate_val_last hq).symm

private lemma finRotate_symm_succ {q : ℕ} (i : Fin q) (hi : 0 < i.val) :
    (finRotate q).symm i = ⟨i.val - 1, by omega⟩ := by
  apply (finRotate q).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  have h1 := finRotate_val_lt (⟨i.val - 1, by omega⟩ : Fin q) (by dsimp; omega)
  dsimp at h1
  omega

private lemma card_fin_lt {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun x : Fin n => x.val < k)).card = k := by
  have heq : Finset.univ.filter (fun x : Fin n => x.val < k) =
      (Finset.range k).attach.image (fun x => ⟨x.val, lt_of_lt_of_le (Finset.mem_range.mp x.property) hk⟩) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    exact ⟨fun hx => ⟨x.val, hx, Fin.ext rfl⟩, fun ⟨m, hm, heq⟩ => heq ▸ hm⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]

private lemma discrete_ivt {m : ℕ} (hm : 0 < m) (f : Fin m → ℕ)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < m), f ⟨k + 1, hk⟩ ≤ f ⟨k, by omega⟩ + 1) :
    ∀ y : ℕ, f ⟨0, hm⟩ ≤ y → y ≤ f ⟨m - 1, by omega⟩ → ∃ i : Fin m, f i = y := by
  intro y hy0 hym
  have haux : ∀ k : ℕ, (hk : k < m) → y ≤ f ⟨k, hk⟩ → ∃ i : Fin m, f i = y := by
    intro k
    induction k with
    | zero => intro hk hle; exact ⟨⟨0, hk⟩, by omega⟩
    | succ k ih =>
      intro hk hle
      by_cases hprev : y ≤ f ⟨k, by omega⟩
      · exact ih (by omega) hprev
      · have hs := hstep k hk; exact ⟨⟨k + 1, hk⟩, by omega⟩
  exact haux (m - 1) (by omega) hym

private lemma blk_card_step {n : ℕ} (A : Finset (Fin (n - 1))) (k : ℕ) (hk : k + 1 < n) :
    (A.filter (fun a => a.val < k + 1)).card =
      (A.filter (fun a => a.val < k)).card +
      if (⟨k, by omega⟩ : Fin (n - 1)) ∈ A then 1 else 0 := by
  by_cases hmem : (⟨k, by omega⟩ : Fin (n - 1)) ∈ A
  · simp only [hmem, ↓reduceIte]
    have heq : A.filter (fun a => a.val < k + 1) =
        insert ⟨k, by omega⟩ (A.filter (fun a => a.val < k)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨ha, hlt⟩
        by_cases hkeq : a.val = k
        · exact Or.inl hkeq
        · exact Or.inr ⟨ha, by omega⟩
      · rintro (hkeq | ⟨ha, hlt⟩)
        · have hEq : (⟨k, by omega⟩ : Fin (n - 1)) = a := Fin.ext hkeq.symm
          exact ⟨hEq ▸ hmem, by omega⟩
        · exact ⟨ha, by omega⟩
    rw [heq, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, not_and, not_lt]
    intro _; exact le_rfl
  · simp only [hmem, ↓reduceIte, add_zero]
    congr 1
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, hlt⟩
      refine ⟨ha, ?_⟩
      by_contra hge
      have heq : a = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
      exact hmem (heq ▸ ha)
    · rintro ⟨ha, hlt⟩; exact ⟨ha, by omega⟩

private lemma blk_mono {n : ℕ} (A : Finset (Fin (n - 1))) {i j : Fin n} (hij : i ≤ j) :
    (A.filter (fun a => a.val < i.val)).card ≤ (A.filter (fun a => a.val < j.val)).card := by
  apply Finset.card_le_card
  intro a ha
  rcases Finset.mem_filter.mp ha with ⟨haA, hlt⟩
  exact Finset.mem_filter.mpr ⟨haA, lt_of_lt_of_le hlt hij⟩

private lemma blk_last {n : ℕ} (A : Finset (Fin (n - 1))) :
    (A.filter (fun a => a.val < n - 1)).card = A.card := by
  have heq : A.filter (fun a => a.val < n - 1) = A := by
    ext a; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact a.isLt
  rw [heq]

private lemma choose_succ_left_mul (n k : ℕ) (hk : k ≤ n) :
    (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
  have h1 : (n + 1).choose k * k.factorial * (n + 1 - k).factorial = (n + 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  have h3 : (n + 1 - k).factorial = (n + 1 - k) * (n - k).factorial := by
    rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
  have h4 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have h5 : ((n + 1).choose k * (n + 1 - k)) * (k.factorial * (n - k).factorial) =
      ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) := by
    calc ((n + 1).choose k * (n + 1 - k)) * (k.factorial * (n - k).factorial)
        = (n + 1).choose k * k.factorial * ((n + 1 - k) * (n - k).factorial) := by ring
      _ = (n + 1).choose k * k.factorial * (n + 1 - k).factorial := by rw [← h3]
      _ = (n + 1).factorial := h1
      _ = (n + 1) * n.factorial := h4
      _ = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by rw [← h2]
      _ = ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))) h5

private lemma choose_four_mul_le : ∀ t : ℕ, 4 ^ t ≤ (4 * t).choose t
  | 0 => by decide
  | t + 1 => by
    have ih := choose_four_mul_le t
    have h1 : (4 * t + 4).choose (t + 1) * (t + 1) = (4 * t + 4) * (4 * t + 3).choose t := by
      have := Nat.add_one_mul_choose_eq (4 * t + 3) t; linarith
    have h2 : (4 * t + 3).choose t * (3 * t + 3) = (4 * t + 3) * (4 * t + 2).choose t := by
      have := choose_succ_left_mul (4 * t + 2) t (by omega)
      rwa [show 4 * t + 2 + 1 - t = 3 * t + 3 by omega] at this
    have h3 : (4 * t + 2).choose t * (3 * t + 2) = (4 * t + 2) * (4 * t + 1).choose t := by
      have := choose_succ_left_mul (4 * t + 1) t (by omega)
      rwa [show 4 * t + 1 + 1 - t = 3 * t + 2 by omega] at this
    have h4 : (4 * t + 1).choose t * (3 * t + 1) = (4 * t + 1) * (4 * t).choose t := by
      have := choose_succ_left_mul (4 * t) t (by omega)
      rwa [show 4 * t + 1 - t = 3 * t + 1 by omega] at this
    have hprod : (4 * (t + 1)).choose (t + 1) * ((t + 1) * (3 * t + 3) * (3 * t + 2) * (3 * t + 1)) =
        (4 * t + 4) * (4 * t + 3) * (4 * t + 2) * (4 * t + 1) * (4 * t).choose t := by
      rw [show 4 * (t + 1) = 4 * t + 4 by ring]
      calc (4 * t + 4).choose (t + 1) * ((t + 1) * (3 * t + 3) * (3 * t + 2) * (3 * t + 1))
          = ((4 * t + 4).choose (t + 1) * (t + 1)) * (3 * t + 3) * (3 * t + 2) * (3 * t + 1) := by ring
        _ = (4 * t + 4) * ((4 * t + 3).choose t * (3 * t + 3)) * (3 * t + 2) * (3 * t + 1) := by rw [h1]; ring
        _ = (4 * t + 4) * (4 * t + 3) * ((4 * t + 2).choose t * (3 * t + 2)) * (3 * t + 1) := by rw [h2]; ring
        _ = (4 * t + 4) * (4 * t + 3) * (4 * t + 2) * ((4 * t + 1).choose t * (3 * t + 1)) := by rw [h3]; ring
        _ = (4 * t + 4) * (4 * t + 3) * (4 * t + 2) * (4 * t + 1) * (4 * t).choose t := by rw [h4]; ring
    have hge : 4 * (4 * t).choose t * ((t + 1) * (3 * t + 3) * (3 * t + 2) * (3 * t + 1)) ≤
        (4 * t + 4) * (4 * t + 3) * (4 * t + 2) * (4 * t + 1) * (4 * t).choose t := by
      have ha : 4 * (t + 1) = 4 * t + 4 := by ring
      have h12 : (4 * (t + 1)) * (3 * t + 3) ≤ (4 * t + 4) * (4 * t + 3) := by
        rw [ha]; exact Nat.mul_le_mul_left _ (by omega)
      have h123 : (4 * (t + 1)) * (3 * t + 3) * (3 * t + 2) ≤ (4 * t + 4) * (4 * t + 3) * (4 * t + 2) :=
        Nat.mul_le_mul h12 (by omega)
      have h1234 : (4 * (t + 1)) * (3 * t + 3) * (3 * t + 2) * (3 * t + 1) ≤
          (4 * t + 4) * (4 * t + 3) * (4 * t + 2) * (4 * t + 1) :=
        Nat.mul_le_mul h123 (by omega)
      have h1234' := Nat.mul_le_mul_right ((4 * t).choose t) h1234
      linarith
    have hpos : 0 < (t + 1) * (3 * t + 3) * (3 * t + 2) * (3 * t + 1) := by positivity
    rw [← hprod] at hge
    have hcancel := Nat.le_of_mul_le_mul_right hge hpos
    calc 4 ^ (t + 1) = 4 * 4 ^ t := by ring
      _ ≤ 4 * (4 * t).choose t := Nat.mul_le_mul_left 4 ih
      _ ≤ (4 * (t + 1)).choose (t + 1) := hcancel

private lemma choose_unimodal_step {q k : ℕ} (hk : 2 * k + 1 ≤ q) :
    q.choose k ≤ q.choose (k + 1) := by
  have h := Nat.choose_succ_right_eq q k
  have hle : (k + 1) * q.choose k ≤ (q - k) * q.choose k := Nat.mul_le_mul_right _ (by omega)
  have : q.choose k * (k + 1) ≤ q.choose (k + 1) * (k + 1) := by linarith
  exact Nat.le_of_mul_le_mul_right this (by omega)

private lemma choose_ge_of_balanced {q t s : ℕ} (ht : t ≤ s) (hs : s ≤ q - t) :
    q.choose t ≤ q.choose s := by
  by_cases hmid : 2 * s ≤ q
  · have haux : ∀ d : ℕ, 2 * (t + d) ≤ q → q.choose t ≤ q.choose (t + d) := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih => intro hle; exact le_trans (ih (by omega)) (choose_unimodal_step (by omega))
    have := haux (s - t) (by omega)
    rwa [show t + (s - t) = s by omega] at this
  · rw [show q.choose s = q.choose (q - s) from (Nat.choose_symm (by omega)).symm]
    have haux : ∀ d : ℕ, 2 * (t + d) ≤ q → q.choose t ≤ q.choose (t + d) := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih => intro hle; exact le_trans (ih (by omega)) (choose_unimodal_step (by omega))
    have := haux (q - s - t) (by omega)
    rwa [show t + (q - s - t) = q - s by omega] at this

private lemma num_step_ratio : 33 ^ 64 < 4 ^ 8 * 32 ^ 62 := by decide

private lemma num_base_64_95 :
    ∀ r : Fin 32, 4 * 33 ^ (2 * (64 + r.val)) < 4 ^ ((64 + r.val) / 4) * 32 ^ (2 * ((64 + r.val) - (64 + r.val) / 32)) := by
  decide

private lemma num_ineq_all : ∀ q : ℕ, 64 ≤ q →
    4 * 33 ^ (2 * q) < 4 ^ (q / 4) * 32 ^ (2 * (q - q / 32)) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq
    by_cases hsmall : q < 96
    · have := num_base_64_95 ⟨q - 64, by omega⟩
      rwa [show 64 + (q - 64) = q by omega] at this
    · have hprev := ih (q - 32) (by omega) (by omega)
      have hdiv4 : q / 4 = (q - 32) / 4 + 8 := by omega
      have hdiv32 : q - q / 32 = (q - 32 - (q - 32) / 32) + 31 := by omega
      have h2q : 2 * q = 2 * (q - 32) + 64 := by omega
      rw [h2q, hdiv4, hdiv32]
      have h1 : 4 * 33 ^ (2 * (q - 32) + 64) = 33 ^ 64 * (4 * 33 ^ (2 * (q - 32))) := by
        rw [Nat.pow_add]; ring
      have h2 : 4 ^ ((q - 32) / 4 + 8) * 32 ^ (2 * (q - 32 - (q - 32) / 32 + 31)) =
          (4 ^ 8 * 32 ^ 62) * (4 ^ ((q - 32) / 4) * 32 ^ (2 * (q - 32 - (q - 32) / 32))) := by
        rw [Nat.mul_add, Nat.pow_add, Nat.pow_add]; ring
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_lt_of_le' num_step_ratio (le_of_lt hprev) (by positivity)

open Classical in
private noncomputable def cutFn (q : ℕ) (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) : ℕ :=
  (Finset.univ.filter (fun i : Fin q =>
    (π i ∈ S ∧ π (finRotate q i) ∉ S) ∨ (π i ∉ S ∧ π (finRotate q i) ∈ S))).card

open Classical in
private noncomputable def startsFn (q : ℕ) (S : Finset (Fin q)) : Finset (Fin q) :=
  Finset.univ.filter (fun i : Fin q => i ∈ S ∧ (finRotate q).symm i ∉ S)

open Classical in
private noncomputable def endsFn (q : ℕ) (S : Finset (Fin q)) : Finset (Fin q) :=
  Finset.univ.filter (fun i : Fin q => i ∈ S ∧ finRotate q i ∉ S)

open Classical in
private noncomputable def upFn (q : ℕ) (S : Finset (Fin q)) : Finset (Fin q) :=
  Finset.univ.filter (fun i : Fin q => i ∉ S ∧ finRotate q i ∈ S)

open Classical in
private lemma cutFn_perm {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    cutFn q π S = cutFn q 1 (S.image π.symm) := by
  unfold cutFn
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  have hiff : ∀ j : Fin q, π j ∈ S ↔ ∃ a ∈ S, π.symm a = j := by
    intro j
    constructor
    · intro hj; exact ⟨π j, hj, π.symm_apply_apply j⟩
    · rintro ⟨a, ha, rfl⟩; simpa using ha
  have hone : ∀ j : Fin q, (1 : Equiv.Perm (Fin q)) j = j := fun _ => rfl
  simp only [hone]
  rw [hiff i, hiff (finRotate q i)]

open Classical in
private lemma perm_fiber_card {q : ℕ} (S T : Finset (Fin q)) (hST : S.card = T.card) :
    ((Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun π => S.image π.symm = T)).card =
      S.card.factorial * (q - S.card).factorial := by
  let s := S.card
  have hSc : Fintype.card {x : Fin q // x ∉ S} = q - s := by
    have hbij : Fintype.card {x : Fin q // x ∉ S} = Fintype.card {x : Fin q // x ∈ Sᶜ} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun x => (Finset.mem_compl).symm)
    rw [hbij, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  have hTc : Fintype.card {x : Fin q // x ∉ T} = q - s := by
    have hbij : Fintype.card {x : Fin q // x ∉ T} = Fintype.card {x : Fin q // x ∈ Tᶜ} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun x => (Finset.mem_compl).symm)
    rw [hbij, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, ← hST]
  have hSin : Fintype.card {x : Fin q // x ∈ S} = s := Fintype.card_coe S
  have hTin : Fintype.card {x : Fin q // x ∈ T} = s := by rw [Fintype.card_coe T, ← hST]
  let eIn : {x : Fin q // x ∈ T} ≃ {x : Fin q // x ∈ S} :=
    (Fintype.equivFinOfCardEq hTin).trans (Fintype.equivFinOfCardEq hSin).symm
  let eOut : {x : Fin q // x ∉ T} ≃ {x : Fin q // x ∉ S} :=
    (Fintype.equivFinOfCardEq hTc).trans (Fintype.equivFinOfCardEq hSc).symm
  let e0 : Equiv.Perm (Fin q) :=
    (Equiv.sumCompl (· ∈ T)).symm.trans ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (· ∈ S)))
  have he0_mem : ∀ x : Fin q, e0 x ∈ S ↔ x ∈ T := by
    intro x
    dsimp [e0]
    by_cases hx : x ∈ T
    · simp [Equiv.sumCompl_symm_apply_of_pos hx, hx]
    · simp [Equiv.sumCompl_symm_apply_of_neg hx, hx, (eOut ⟨x, hx⟩).property]
  let Φ : Equiv.Perm {x : Fin q // x ∈ T} × Equiv.Perm {x : Fin q // x ∉ T} → Equiv.Perm (Fin q) :=
    fun ⟨σ1, σ2⟩ =>
      e0 * ((Equiv.sumCompl (· ∈ T)).symm.trans
        ((Equiv.sumCongr σ1 σ2).trans (Equiv.sumCompl (· ∈ T))))
  have hΦ_mem : ∀ p, S.image (Φ p).symm = T := by
    rintro ⟨σ1, σ2⟩
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h1 : (Φ (σ1, σ2)) ((Φ (σ1, σ2)).symm a) ∈ S := by simpa using ha
      by_cases hx : (Φ (σ1, σ2)).symm a ∈ T
      · exact hx
      · dsimp [Φ] at h1
        rw [he0_mem] at h1
        have h2 : (Equiv.sumCompl (· ∈ T)).symm ((Φ (σ1, σ2)).symm a) =
            Sum.inr ⟨(Φ (σ1, σ2)).symm a, hx⟩ := Equiv.sumCompl_symm_apply_of_neg hx
        rw [h2] at h1
        exact False.elim ((σ2 ⟨(Φ (σ1, σ2)).symm a, hx⟩).property h1)
    · intro hx
      refine ⟨Φ (σ1, σ2) x, ?_, (Φ (σ1, σ2)).symm_apply_apply x⟩
      dsimp [Φ]
      rw [he0_mem]
      simp [Equiv.sumCompl_symm_apply_of_pos hx]
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨σ1, σ2⟩ ⟨τ1, τ2⟩ heq
    have hmul : ((Equiv.sumCompl (· ∈ T)).symm.trans
          ((Equiv.sumCongr σ1 σ2).trans (Equiv.sumCompl (· ∈ T)))) =
        ((Equiv.sumCompl (· ∈ T)).symm.trans
          ((Equiv.sumCongr τ1 τ2).trans (Equiv.sumCompl (· ∈ T)))) :=
      mul_left_cancel heq
    have h1 : σ1 = τ1 := by
      ext ⟨x, hx⟩
      have hx' := Equiv.congr_fun hmul x
      simpa [Equiv.sumCompl_symm_apply_of_pos hx] using congrArg Fin.val hx'
    have h2 : σ2 = τ2 := by
      ext ⟨x, hx⟩
      have hx' := Equiv.congr_fun hmul x
      simpa [Equiv.sumCompl_symm_apply_of_neg hx] using congrArg Fin.val hx'
    rw [h1, h2]
  have hΦ_surj : ∀ π : Equiv.Perm (Fin q), S.image π.symm = T → ∃ p, Φ p = π := by
    intro π hπ
    let ρ : Equiv.Perm (Fin q) := e0⁻¹ * π
    have hρ_mem : ∀ x : Fin q, ρ x ∈ T ↔ x ∈ T := by
      intro x
      dsimp [ρ]
      rw [← he0_mem, Equiv.apply_symm_apply]
      constructor
      · intro h
        have : π.symm (π x) ∈ S.image π.symm := Finset.mem_image.mpr ⟨π x, h, rfl⟩
        rwa [π.symm_apply_apply, hπ] at this
      · intro hx
        rw [← hπ] at hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        simpa using ha
    let σ1 : Equiv.Perm {x : Fin q // x ∈ T} :=
      { toFun := fun x => ⟨ρ x.val, (hρ_mem x.val).mpr x.property⟩
        invFun := fun x => ⟨ρ.symm x.val, by
          have := (hρ_mem (ρ.symm x.val)).mp (by simpa using x.property); exact this⟩
        left_inv := fun x => Subtype.ext (ρ.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (ρ.apply_symm_apply x.val) }
    let σ2 : Equiv.Perm {x : Fin q // x ∉ T} :=
      { toFun := fun x => ⟨ρ x.val, fun h => x.property ((hρ_mem x.val).mp h)⟩
        invFun := fun x => ⟨ρ.symm x.val, fun h => x.property (by
          have := (hρ_mem (ρ.symm x.val)).mpr h; simpa using this)⟩
        left_inv := fun x => Subtype.ext (ρ.symm_apply_apply x.val)
        right_inv := fun x => Subtype.ext (ρ.apply_symm_apply x.val) }
    refine ⟨(σ1, σ2), ?_⟩
    ext x
    dsimp [Φ]
    by_cases hx : x ∈ T
    · simp [Equiv.sumCompl_symm_apply_of_pos hx, σ1, ρ]
    · simp [Equiv.sumCompl_symm_apply_of_neg hx, σ2, ρ]
  have hset : (Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun π => S.image π.symm = T) =
      Finset.univ.image Φ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨hΦ_surj π, fun ⟨p, hp⟩ => hp ▸ hΦ_mem p⟩
  rw [hset, Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_perm, hTin, hTc]

open Classical in
private lemma up_card_eq_starts {q : ℕ} (S : Finset (Fin q)) :
    (upFn q S).card = (startsFn q S).card := by
  have heq : (upFn q S).image (finRotate q) = startsFn q S := by
    ext j
    simp only [Finset.mem_image, upFn, startsFn, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      exact ⟨hi2, by rw [(finRotate q).symm_apply_apply]; exact hi1⟩
    · rintro ⟨hj1, hj2⟩
      exact ⟨(finRotate q).symm j, ⟨hj2, by rw [(finRotate q).apply_symm_apply]; exact hj1⟩, (finRotate q).apply_symm_apply j⟩
  rw [← heq, Finset.card_image_of_injective _ (finRotate q).injective]

open Classical in
private lemma ends_card_eq_up {q : ℕ} (S : Finset (Fin q)) :
    (endsFn q S).card = (upFn q S).card := by
  have htele : (∑ i : Fin q, ((if i ∈ S then (1 : ℤ) else 0) -
      (if finRotate q i ∈ S then (1 : ℤ) else 0))) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate q) (fun i : Fin q => if i ∈ S then (1 : ℤ) else 0)]
    exact sub_self _
  have hterm : ∀ i : Fin q,
      ((if i ∈ S then (1 : ℤ) else 0) - (if finRotate q i ∈ S then (1 : ℤ) else 0)) =
      (if i ∈ endsFn q S then (1 : ℤ) else 0) - (if i ∈ upFn q S then (1 : ℤ) else 0) := by
    intro i
    by_cases h1 : i ∈ S <;> by_cases h2 : finRotate q i ∈ S <;>
      simp only [endsFn, upFn, Finset.mem_filter, Finset.mem_univ, h1, h2,
        not_true_eq_false, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte,
        sub_self, sub_zero, zero_sub]
  simp_rw [hterm, Finset.sum_sub_distrib] at htele
  have hcast : ∀ T : Finset (Fin q), (∑ i : Fin q, if i ∈ T then (1 : ℤ) else 0) = (T.card : ℤ) := by
    intro T
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcast, hcast] at htele
  omega

open Classical in
private lemma cutFn_one_eq {q : ℕ} (S : Finset (Fin q)) :
    cutFn q 1 S = 2 * (startsFn q S).card := by
  have hun : Finset.univ.filter (fun i : Fin q =>
      ((1 : Equiv.Perm (Fin q)) i ∈ S ∧ (1 : Equiv.Perm (Fin q)) (finRotate q i) ∉ S) ∨
      ((1 : Equiv.Perm (Fin q)) i ∉ S ∧ (1 : Equiv.Perm (Fin q)) (finRotate q i) ∈ S)) =
      endsFn q S ∪ upFn q S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, endsFn, upFn]
    rfl
  have hdisj : Disjoint (endsFn q S) (upFn q S) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  unfold cutFn
  rw [hun, Finset.card_union_of_disjoint hdisj, ends_card_eq_up S, up_card_eq_starts S]
  omega

open Classical in
set_option maxHeartbeats 800000 in
private lemma starts_zero_count {q s c : ℕ} (hs : 0 < s) (hsq : s < q) (hc : 0 < c) :
    (Finset.univ.filter (fun T : Finset (Fin q) =>
      T.card = s ∧ (startsFn q T).card = c ∧ (⟨0, by omega⟩ : Fin q) ∈ startsFn q T)).card =
      (s - 1).choose (c - 1) * (q - s - 1).choose (c - 1) := by
  let i0 : Fin q := ⟨0, by omega⟩
  let Z0 : Finset (Finset (Fin q)) :=
    Finset.univ.filter (fun T : Finset (Fin q) => T.card = s ∧ (startsFn q T).card = c ∧ i0 ∈ startsFn q T)
  let PA : Finset (Finset (Fin (s - 1))) := Finset.powersetCard (c - 1) Finset.univ
  let PB : Finset (Finset (Fin (q - s - 1))) := Finset.powersetCard (c - 1) Finset.univ
  have hPAPB : (PA ×ˢ PB).card = (s - 1).choose (c - 1) * (q - s - 1).choose (c - 1) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  rw [← hPAPB]
  let blkA : Finset (Fin (s - 1)) → Fin s → ℕ := fun A u => (A.filter (fun a => a.val < u.val)).card
  let blkB : Finset (Fin (q - s - 1)) → Fin (q - s) → ℕ := fun B' v => (B'.filter (fun b => b.val < v.val)).card
  let posA : Finset (Fin (s - 1)) → Finset (Fin (q - s - 1)) → Fin s → Fin q := fun A B' u =>
    ⟨u.val + (Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u)).card, by
      have hle : (Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u)).card ≤ q - s := by
        have := Finset.card_filter_le (Finset.univ : Finset (Fin (q - s))) (fun v => blkB B' v < blkA A u)
        simpa [Fintype.card_fin] using this
      have hu := u.isLt; omega⟩
  let posB : Finset (Fin (s - 1)) → Finset (Fin (q - s - 1)) → Fin (q - s) → Fin q := fun A B' v =>
    ⟨v.val + (Finset.univ.filter (fun u : Fin s => blkA A u ≤ blkB B' v)).card, by
      have hle : (Finset.univ.filter (fun u : Fin s => blkA A u ≤ blkB B' v)).card ≤ s := by
        have := Finset.card_filter_le (Finset.univ : Finset (Fin s)) (fun u => blkA A u ≤ blkB B' v)
        simpa [Fintype.card_fin] using this
      have hv := v.isLt; omega⟩
  have hposA_lt : ∀ A B' (u1 u2 : Fin s), u1 < u2 → posA A B' u1 < posA A B' u2 := by
    intro A B' u1 u2 hlt
    dsimp [posA]
    have hsub : (Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u1)).card ≤
        (Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u2)).card := by
      apply Finset.card_le_card; intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, lt_of_lt_of_le (Finset.mem_filter.mp hv).2 (blk_mono A (le_of_lt hlt))⟩
    exact Fin.mk_lt_mk.mpr (by have : u1.val < u2.val := hlt; omega)
  have hposB_lt : ∀ A B' (v1 v2 : Fin (q - s)), v1 < v2 → posB A B' v1 < posB A B' v2 := by
    intro A B' v1 v2 hlt
    dsimp [posB]
    have hsub : (Finset.univ.filter (fun u : Fin s => blkA A u ≤ blkB B' v1)).card ≤
        (Finset.univ.filter (fun u : Fin s => blkA A u ≤ blkB B' v2)).card := by
      apply Finset.card_le_card; intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_trans (Finset.mem_filter.mp hu).2 (blk_mono B' (le_of_lt hlt))⟩
    exact Fin.mk_lt_mk.mpr (by have : v1.val < v2.val := hlt; omega)
  have hposA_inj : ∀ A B', Function.Injective (posA A B') := fun A B' u1 u2 h => by
    rcases lt_trichotomy u1 u2 with hlt | rfl | hgt
    · exact False.elim (ne_of_lt (hposA_lt A B' u1 u2 hlt) h)
    · rfl
    · exact False.elim (ne_of_gt (hposA_lt A B' u2 u1 hgt) h)
  have hposB_inj : ∀ A B', Function.Injective (posB A B') := fun A B' v1 v2 h => by
    rcases lt_trichotomy v1 v2 with hlt | rfl | hgt
    · exact False.elim (ne_of_lt (hposB_lt A B' v1 v2 hlt) h)
    · rfl
    · exact False.elim (ne_of_gt (hposB_lt A B' v2 v1 hgt) h)
  have hpos_disj : ∀ A B' (u : Fin s) (v : Fin (q - s)), posA A B' u ≠ posB A B' v := by
    intro A B' u v
    by_cases hle : blkA A u ≤ blkB B' v
    · apply ne_of_lt
      dsimp [posA, posB]
      have h1 : (Finset.univ.filter (fun v' : Fin (q - s) => blkB B' v' < blkA A u)).card ≤ v.val := by
        have hsub : Finset.univ.filter (fun v' : Fin (q - s) => blkB B' v' < blkA A u) ⊆
            Finset.univ.filter (fun v' : Fin (q - s) => v'.val < v.val) := by
          intro v' hv'
          have hlt := (Finset.mem_filter.mp hv').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v', ?_⟩
          by_contra hge
          have hm : blkB B' v ≤ blkB B' v' := blk_mono B' (Nat.le_of_not_lt hge)
          omega
        exact le_trans (Finset.card_le_card hsub) (le_of_eq (card_fin_lt v.val (le_of_lt v.isLt)))
      have h2 : u.val + 1 ≤ (Finset.univ.filter (fun u' : Fin s => blkA A u' ≤ blkB B' v)).card := by
        have hsub : Finset.univ.filter (fun u' : Fin s => u'.val < u.val + 1) ⊆
            Finset.univ.filter (fun u' : Fin s => blkA A u' ≤ blkB B' v) := by
          intro u' hu'
          have hlt : u'.val < u.val + 1 := (Finset.mem_filter.mp hu').2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u', le_trans (blk_mono A (show u' ≤ u by exact Nat.lt_succ_iff.mp hlt)) hle⟩
        exact le_trans (le_of_eq (card_fin_lt (u.val + 1) u.isLt).symm) (Finset.card_le_card hsub)
      exact Fin.mk_lt_mk.mpr (by omega)
    · apply ne_of_gt
      dsimp [posA, posB]
      have hltAB : blkB B' v < blkA A u := by omega
      have h1 : (Finset.univ.filter (fun u' : Fin s => blkA A u' ≤ blkB B' v)).card ≤ u.val := by
        have hsub : Finset.univ.filter (fun u' : Fin s => blkA A u' ≤ blkB B' v) ⊆
            Finset.univ.filter (fun u' : Fin s => u'.val < u.val) := by
          intro u' hu'
          have hle' := (Finset.mem_filter.mp hu').2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u', ?_⟩
          by_contra hge
          have hm : blkA A u ≤ blkA A u' := blk_mono A (Nat.le_of_not_lt hge)
          omega
        exact le_trans (Finset.card_le_card hsub) (le_of_eq (card_fin_lt u.val (le_of_lt u.isLt)))
      have h2 : v.val + 1 ≤ (Finset.univ.filter (fun v' : Fin (q - s) => blkB B' v' < blkA A u)).card := by
        have hsub : Finset.univ.filter (fun v' : Fin (q - s) => v'.val < v.val + 1) ⊆
            Finset.univ.filter (fun v' : Fin (q - s) => blkB B' v' < blkA A u) := by
          intro v' hv'
          have hlt : v'.val < v.val + 1 := (Finset.mem_filter.mp hv').2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v', lt_of_le_of_lt (blk_mono B' (show v' ≤ v by exact Nat.lt_succ_iff.mp hlt)) hltAB⟩
        exact le_trans (le_of_eq (card_fin_lt (v.val + 1) v.isLt).symm) (Finset.card_le_card hsub)
      exact Fin.mk_lt_mk.mpr (by omega)
  let bwd : Finset (Fin (s - 1)) × Finset (Fin (q - s - 1)) → Finset (Fin q) :=
    fun ⟨A, B'⟩ => Finset.univ.image (posA A B')
  have hTcompl_all : ∀ A B', (bwd (A, B'))ᶜ = Finset.univ.image (posB A B') := by
    intro A B'
    have hsub : Finset.univ.image (posB A B') ⊆ (bwd (A, B'))ᶜ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
      rw [Finset.mem_compl]; intro hm
      rcases Finset.mem_image.mp hm with ⟨u, _, hu⟩
      exact hpos_disj A B' u v hu
    have hcard_eq : (bwd (A, B'))ᶜ.card ≤ (Finset.univ.image (posB A B')).card := by
      rw [Finset.card_compl, Fintype.card_fin,
          show (bwd (A, B')).card = s by dsimp [bwd]; rw [Finset.card_image_of_injective _ (hposA_inj A B'), Finset.card_univ, Fintype.card_fin],
          Finset.card_image_of_injective _ (hposB_inj A B'), Finset.card_univ, Fintype.card_fin]
    exact (Finset.eq_of_subset_of_card_le hsub hcard_eq).symm
  have hbwd_props : ∀ A ∈ PA, ∀ B' ∈ PB,
      let T := bwd (A, B')
      T ∈ Z0 ∧
      (∀ u : Fin s, (T.filter (· < posA A B' u)).card = u.val) ∧
      (∀ (u : Fin s) (hu : 0 < u.val), (posA A B' u ∈ startsFn q T ↔ (⟨u.val - 1, by have := u.isLt; omega⟩ : Fin (s - 1)) ∈ A)) ∧
      (∀ v : Fin (q - s), (Tᶜ.filter (· < posB A B' v)).card = v.val) ∧
      (∀ (v : Fin (q - s)) (hv : v.val + 1 < q - s),
        (posB A B' v ∈ upFn q T ↔ (⟨v.val, by omega⟩ : Fin (q - s - 1)) ∈ B')) := by
    intro A hA B' hB' T
    have hAcard : A.card = c - 1 := (Finset.mem_powersetCard.mp hA).2
    have hBcard : B'.card = c - 1 := (Finset.mem_powersetCard.mp hB').2
    have hTcard : T.card = s := by
      dsimp [T, bwd]; rw [Finset.card_image_of_injective _ (hposA_inj A B'), Finset.card_univ, Fintype.card_fin]
    have hTcompl : Tᶜ = Finset.univ.image (posB A B') := hTcompl_all A B'
    have hposA0 : posA A B' ⟨0, hs⟩ = i0 := by
      apply Fin.ext; dsimp [posA, i0, blkA]; simp
    have hposBlast : posB A B' ⟨q - s - 1, by omega⟩ = ⟨q - 1, by omega⟩ := by
      apply Fin.ext; dsimp [posB]
      have hlastB : blkB B' ⟨q - s - 1, by omega⟩ = c - 1 := by
        dsimp [blkB]; rw [blk_last, hBcard]
      have hall : Finset.univ.filter (fun u : Fin s => blkA A u ≤ blkB B' ⟨q - s - 1, by omega⟩) = Finset.univ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlastB]
        have hle : blkA A u ≤ A.card := Finset.card_filter_le _ _
        rw [hAcard] at hle; exact iff_true_intro hle
      rw [hall, Finset.card_univ, Fintype.card_fin]; omega
    have hi0_start : i0 ∈ startsFn q T := by
      simp only [startsFn, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rw [← hposA0]; exact Finset.mem_image.mpr ⟨⟨0, hs⟩, Finset.mem_univ _, rfl⟩
      · rw [finRotate_symm_zero (by omega), ← hposBlast]
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
        exact hpos_disj A B' u ⟨q - s - 1, by omega⟩ hu
    have hrankA : ∀ u : Fin s, (T.filter (· < posA A B' u)).card = u.val := by
      intro u
      have heq : T.filter (· < posA A B' u) =
          (Finset.univ.filter (fun u' : Fin s => u'.val < u.val)).image (posA A B') := by
        ext x
        simp only [T, bwd, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨u', rfl⟩, hlt⟩
          refine ⟨u', ?_, rfl⟩
          by_contra hge
          have hle : posA A B' u ≤ posA A B' u' := by
            rcases eq_or_lt_of_le (show u ≤ u' by exact Nat.le_of_not_lt hge) with rfl | hgt
            · exact le_rfl
            · exact le_of_lt (hposA_lt A B' u u' hgt)
          exact not_le_of_gt hlt hle
        · rintro ⟨u', hlt, rfl⟩; exact ⟨⟨u', rfl⟩, hposA_lt A B' u' u hlt⟩
      rw [heq, Finset.card_image_of_injective _ (hposA_inj A B'), card_fin_lt u.val (le_of_lt u.isLt)]
    have hrankB : ∀ v : Fin (q - s), (Tᶜ.filter (· < posB A B' v)).card = v.val := by
      intro v
      have heq : Tᶜ.filter (· < posB A B' v) =
          (Finset.univ.filter (fun v' : Fin (q - s) => v'.val < v.val)).image (posB A B') := by
        ext x
        simp only [hTcompl, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨v', rfl⟩, hlt⟩
          refine ⟨v', ?_, rfl⟩
          by_contra hge
          have hle : posB A B' v ≤ posB A B' v' := by
            rcases eq_or_lt_of_le (show v ≤ v' by exact Nat.le_of_not_lt hge) with rfl | hgt
            · exact le_rfl
            · exact le_of_lt (hposB_lt A B' v v' hgt)
          exact not_le_of_gt hlt hle
        · rintro ⟨v', hlt, rfl⟩; exact ⟨⟨v', rfl⟩, hposB_lt A B' v' v hlt⟩
      rw [heq, Finset.card_image_of_injective _ (hposB_inj A B'), card_fin_lt v.val (le_of_lt v.isLt)]
    have hstart_iff : ∀ (u : Fin s) (hu : 0 < u.val),
        (posA A B' u ∈ startsFn q T ↔ (⟨u.val - 1, by have := u.isLt; omega⟩ : Fin (s - 1)) ∈ A) := by
      intro u hu
      have hu_lt : u.val < s := u.isLt
      let u' : Fin s := ⟨u.val - 1, by omega⟩
      have hstepA : blkA A u = blkA A u' + if (⟨u.val - 1, by omega⟩ : Fin (s - 1)) ∈ A then 1 else 0 := by
        have := blk_card_step A (u.val - 1) (by omega)
        simpa [blkA, u', show u.val - 1 + 1 = u.val by omega] using this
      have hpos_pos : 0 < (posA A B' u).val := by
        have := hposA_lt A B' ⟨0, hs⟩ u (Fin.mk_lt_mk.mpr hu)
        rw [hposA0] at this; exact this
      have hmemT : posA A B' u ∈ T := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
      have hprev_eq : (finRotate q).symm (posA A B' u) = ⟨(posA A B' u).val - 1, by omega⟩ :=
        finRotate_symm_succ (posA A B' u) hpos_pos
      have hdiff_iff : (finRotate q).symm (posA A B' u) ∉ T ↔ (posA A B' u').val + 1 < (posA A B' u).val := by
        rw [hprev_eq]
        have hlt' : (posA A B' u').val < (posA A B' u).val :=
          hposA_lt A B' u' u (Fin.mk_lt_mk.mpr (by omega))
        constructor
        · intro hnot
          by_contra hle
          have heq : (⟨(posA A B' u).val - 1, by omega⟩ : Fin q) = posA A B' u' := Fin.ext (by dsimp; omega)
          rw [heq] at hnot
          exact hnot (Finset.mem_image.mpr ⟨u', Finset.mem_univ u', rfl⟩)
        · intro hgap hmem
          rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
          have hwlt : w < u := by
            by_contra hge
            have hle : (posA A B' u).val ≤ (posA A B' w).val := by
              rcases eq_or_lt_of_le (show u ≤ w by exact Nat.le_of_not_lt hge) with rfl | hgt
              · exact le_rfl
              · exact le_of_lt (hposA_lt A B' u w hgt)
            have hval : (posA A B' w).val = (posA A B' u).val - 1 := congrArg Fin.val hw
            omega
          have hwle : w ≤ u' := by show w.val ≤ u.val - 1; have : w.val < u.val := hwlt; omega
          have hposle : (posA A B' w).val ≤ (posA A B' u').val := by
            rcases eq_or_lt_of_le hwle with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (hposA_lt A B' w u' hlt)
          have hval : (posA A B' w).val = (posA A B' u).val - 1 := congrArg Fin.val hw
          omega
      simp only [startsFn, Finset.mem_filter, Finset.mem_univ, true_and, hmemT, hdiff_iff]
      constructor
      · intro hgap
        by_contra hnotA
        simp only [hnotA, ↓reduceIte, add_zero] at hstepA
        have hval_u : (posA A B' u).val = u.val + (Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u)).card := rfl
        have hval_u' : (posA A B' u').val = (u.val - 1) + (Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u')).card := rfl
        rw [hval_u, hval_u', hstepA] at hgap
        omega
      · intro hmemA
        simp only [hmemA, ↓reduceIte] at hstepA
        have hblk_lt : blkA A u' + 1 ≤ c - 1 := by
          have hle : blkA A u ≤ A.card := Finset.card_filter_le _ _
          omega
        have hblkB0 : blkB B' ⟨0, by omega⟩ = 0 := by simp [blkB]
        have hblkBlast : blkB B' ⟨q - s - 1, by omega⟩ = c - 1 := by
          dsimp [blkB]; rw [blk_last, hBcard]
        have hblkBstep : ∀ (k : ℕ) (hk : k + 1 < q - s),
            blkB B' ⟨k + 1, hk⟩ ≤ blkB B' ⟨k, by omega⟩ + 1 := by
          intro k hk; have := blk_card_step B' k hk; dsimp [blkB]; rw [this]; split_ifs <;> omega
        obtain ⟨v0, hv0⟩ := discrete_ivt (by omega) (blkB B') hblkBstep (blkA A u')
          (by rw [hblkB0]; omega) (by rw [hblkBlast]; omega)
        have hsub : insert v0 (Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u')) ⊆
            Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u) := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv0, hstepA]; omega⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hv').2; rw [hstepA]; omega⟩
        have hv0not : v0 ∉ Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u') := by
          simp [hv0]
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv0not] at hcard
        have hval_u : (posA A B' u).val = u.val + (Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u)).card := rfl
        have hval_u' : (posA A B' u').val = (u.val - 1) + (Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u')).card := rfl
        rw [hval_u, hval_u']
        omega
    have hup_iff : ∀ (v : Fin (q - s)) (hv : v.val + 1 < q - s),
        (posB A B' v ∈ upFn q T ↔ (⟨v.val, by omega⟩ : Fin (q - s - 1)) ∈ B') := by
      intro v hv
      let v' : Fin (q - s) := ⟨v.val + 1, hv⟩
      have hstepB : blkB B' v' = blkB B' v + if (⟨v.val, by omega⟩ : Fin (q - s - 1)) ∈ B' then 1 else 0 := by
        have := blk_card_step B' v.val hv
        simpa [blkB, v'] using this
      have hpos_lt : (posB A B' v).val + 1 < q := by
        have := hposB_lt A B' v ⟨q - s - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        rw [hposBlast] at this; have : (posB A B' v).val < q - 1 := this; omega
      have hnotT : posB A B' v ∉ T := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩; exact hpos_disj A B' u v hu
      have hnext_eq : finRotate q (posB A B' v) = ⟨(posB A B' v).val + 1, hpos_lt⟩ :=
        Fin.ext (finRotate_val_lt (posB A B' v) hpos_lt)
      have hdiff_iff : finRotate q (posB A B' v) ∈ T ↔ (posB A B' v).val + 1 < (posB A B' v').val := by
        rw [hnext_eq]
        have hlt' : (posB A B' v).val < (posB A B' v').val :=
          hposB_lt A B' v v' (Fin.mk_lt_mk.mpr (by omega))
        constructor
        · intro hmem
          by_contra hle
          have heq : (⟨(posB A B' v).val + 1, hpos_lt⟩ : Fin q) = posB A B' v' := Fin.ext (by dsimp; omega)
          rw [heq] at hmem
          rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩
          exact hpos_disj A B' u v' hu
        · intro hgap
          by_contra hnot
          have hmemc : (⟨(posB A B' v).val + 1, hpos_lt⟩ : Fin q) ∈ Tᶜ := Finset.mem_compl.mpr hnot
          rw [hTcompl] at hmemc
          rcases Finset.mem_image.mp hmemc with ⟨w, _, hw⟩
          have hwgt : v < w := by
            by_contra hle
            have hle' : (posB A B' w).val ≤ (posB A B' v).val := by
              rcases eq_or_lt_of_le (show w ≤ v by exact Nat.le_of_not_lt hle) with rfl | hlt
              · exact le_rfl
              · exact le_of_lt (hposB_lt A B' w v hlt)
            have hval : (posB A B' w).val = (posB A B' v).val + 1 := congrArg Fin.val hw
            omega
          have hwge : v' ≤ w := by show v.val + 1 ≤ w.val; have : v.val < w.val := hwgt; omega
          have hposge : (posB A B' v').val ≤ (posB A B' w).val := by
            rcases eq_or_lt_of_le hwge with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (hposB_lt A B' v' w hlt)
          have hval : (posB A B' w).val = (posB A B' v).val + 1 := congrArg Fin.val hw
          omega
      simp only [upFn, Finset.mem_filter, Finset.mem_univ, true_and, hnotT, not_false_eq_true, hdiff_iff]
      constructor
      · intro hgap
        by_contra hnotB
        simp only [hnotB, ↓reduceIte, add_zero] at hstepB
        have hval_v : (posB A B' v).val = v.val + (Finset.univ.filter (fun u : Fin s => blkA A u ≤ blkB B' v)).card := rfl
        have hval_v' : (posB A B' v').val = (v.val + 1) + (Finset.univ.filter (fun u : Fin s => blkA A u ≤ blkB B' v')).card := rfl
        rw [hval_v, hval_v', hstepB] at hgap
        omega
      · intro hmemB
        simp only [hmemB, ↓reduceIte] at hstepB
        have hblk_le : blkB B' v' ≤ c - 1 := by
          have := Finset.card_filter_le B' (fun b => b.val < v'.val); dsimp [blkB]; omega
        have hblkA0 : blkA A ⟨0, hs⟩ = 0 := by simp [blkA]
        have hblkAlast : blkA A ⟨s - 1, by omega⟩ = c - 1 := by
          dsimp [blkA]; rw [blk_last, hAcard]
        have hblkAstep : ∀ (k : ℕ) (hk : k + 1 < s),
            blkA A ⟨k + 1, hk⟩ ≤ blkA A ⟨k, by omega⟩ + 1 := by
          intro k hk; have := blk_card_step A k hk; dsimp [blkA]; rw [this]; split_ifs <;> omega
        obtain ⟨u0, hu0⟩ := discrete_ivt hs (blkA A) hblkAstep (blkB B' v')
          (by rw [hblkA0]; omega) (by rw [hblkAlast]; omega)
        have hsub : insert u0 (Finset.univ.filter (fun u : Fin s => blkA A u ≤ blkB B' v)) ⊆
            Finset.univ.filter (fun u : Fin s => blkA A u ≤ blkB B' v') := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu0]⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hu').2; rw [hstepB]; omega⟩
        have hu0not : u0 ∉ Finset.univ.filter (fun u : Fin s => blkA A u ≤ blkB B' v) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu0, hstepB]; omega
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu0not] at hcard
        dsimp only [posB, v'] at hcard ⊢
        omega
    have hstarts_card : (startsFn q T).card = c := by
      have heq : (startsFn q T).erase i0 = A.image (fun a : Fin (s - 1) => posA A B' ⟨a.val + 1, by omega⟩) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hxne, hxst⟩
          have hxT : x ∈ T := (Finset.mem_filter.mp hxst).2.1
          rcases Finset.mem_image.mp hxT with ⟨u, _, rfl⟩
          have hupos : 0 < u.val := by
            by_contra h0
            have : u = ⟨0, hs⟩ := Fin.ext (by dsimp; omega)
            subst this; exact hxne hposA0
          have hu_lt : u.val < s := u.isLt
          have haA : (⟨u.val - 1, by omega⟩ : Fin (s - 1)) ∈ A := (hstart_iff u hupos).mp hxst
          exact ⟨⟨u.val - 1, by omega⟩, haA, congrArg (posA A B') (Fin.ext (by dsimp; omega))⟩
        · rintro ⟨a, haA, rfl⟩
          have ha_lt : a.val < s - 1 := a.isLt
          have hupos : 0 < (⟨a.val + 1, by omega⟩ : Fin s).val := by dsimp; omega
          have hst : posA A B' ⟨a.val + 1, by omega⟩ ∈ startsFn q T :=
            (hstart_iff ⟨a.val + 1, by omega⟩ hupos).mpr (by simpa using haA)
          have hne : posA A B' ⟨a.val + 1, by omega⟩ ≠ i0 := by
            rw [← hposA0]; exact ne_of_gt (hposA_lt A B' ⟨0, hs⟩ ⟨a.val + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
          exact ⟨hne, hst⟩
      have hcard_er : ((startsFn q T).erase i0).card = c - 1 := by
        rw [heq, Finset.card_image_of_injective, hAcard]
        intro a1 a2 h12
        have := hposA_inj A B' h12
        exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      rw [Finset.card_erase_of_mem hi0_start] at hcard_er
      have hpos : 0 < (startsFn q T).card := Finset.card_pos.mpr ⟨i0, hi0_start⟩
      omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTcard, hstarts_card, hi0_start⟩,
      hrankA, hstart_iff, hrankB, hup_iff⟩
  have hbwd_inj : Set.InjOn bwd (PA ×ˢ PB : Finset _) := by
    rintro ⟨A1, B1⟩ h1 ⟨A2, B2⟩ h2 heq
    have h1' : (A1, B1) ∈ PA ×ˢ PB := h1
    have h2' : (A2, B2) ∈ PA ×ˢ PB := h2
    rcases Finset.mem_product.mp h1' with ⟨hA1, hB1⟩
    rcases Finset.mem_product.mp h2' with ⟨hA2, hB2⟩
    obtain ⟨_, hrA1, hst1, hrB1, hup1⟩ := hbwd_props A1 hA1 B1 hB1
    obtain ⟨_, hrA2, hst2, hrB2, hup2⟩ := hbwd_props A2 hA2 B2 hB2
    have hposA_eq : posA A1 B1 = posA A2 B2 := by
      funext u
      have hmem1 : posA A1 B1 u ∈ bwd (A2, B2) := by
        rw [← heq]; exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
      rcases Finset.mem_image.mp hmem1 with ⟨u2, _, hu2⟩
      have hr1 := hrA1 u; have hr2 := hrA2 u2
      rw [heq, ← hu2] at hr1
      have : u = u2 := Fin.ext (by omega)
      subst this; exact hu2.symm
    have hposB_eq : posB A1 B1 = posB A2 B2 := by
      funext v
      have hmem2 : posB A1 B1 v ∈ Finset.univ.image (posB A2 B2) := by
        rw [← hTcompl_all A2 B2, ← heq, hTcompl_all A1 B1]
        exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      rcases Finset.mem_image.mp hmem2 with ⟨v2, _, hv2⟩
      have hr1 := hrB1 v; have hr2 := hrB2 v2
      rw [heq, ← hv2] at hr1
      have : v = v2 := Fin.ext (by omega)
      subst this; exact hv2.symm
    have hAeq : A1 = A2 := by
      ext a
      have ha_lt : a.val < s - 1 := a.isLt
      let u : Fin s := ⟨a.val + 1, by omega⟩
      have h1'' := hst1 u (by dsimp [u]; omega)
      have h2'' := hst2 u (by dsimp [u]; omega)
      rw [hposA_eq, heq] at h1''
      have : (⟨u.val - 1, by have := u.isLt; omega⟩ : Fin (s - 1)) = a := Fin.ext (by dsimp [u])
      rw [this] at h1'' h2''
      exact h1''.symm.trans h2''
    have hBeq : B1 = B2 := by
      ext b
      have hb_lt : b.val < q - s - 1 := b.isLt
      let v : Fin (q - s) := ⟨b.val, by omega⟩
      have h1'' := hup1 v (by dsimp [v]; omega)
      have h2'' := hup2 v (by dsimp [v]; omega)
      rw [hposB_eq, heq] at h1''
      have : (⟨v.val, by omega⟩ : Fin (q - s - 1)) = b := Fin.ext rfl
      rw [this] at h1'' h2''
      exact h1''.symm.trans h2''
    exact Prod.ext hAeq hBeq
  have hbwd_surj : Z0 ⊆ (PA ×ˢ PB).image bwd := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨_, hTcard, hTst, hi0T⟩
    have hi0_mem : i0 ∈ T := (Finset.mem_filter.mp hi0T).2.1
    have hlast_not : (⟨q - 1, by omega⟩ : Fin q) ∉ T := by
      have := (Finset.mem_filter.mp hi0T).2.2
      rwa [finRotate_symm_zero (by omega)] at this
    have hlast_up : (⟨q - 1, by omega⟩ : Fin q) ∈ upFn q T := by
      simp only [upFn, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hlast_not, ?_⟩
      have : finRotate q ⟨q - 1, by omega⟩ = i0 := Fin.ext (finRotate_val_last (by omega))
      rwa [this]
    have hup_card : (upFn q T).card = c := by rw [up_card_eq_starts T]; exact hTst
    have hTccard : Tᶜ.card = q - s := by rw [Finset.card_compl, Fintype.card_fin, hTcard]
    let rankT : Fin q → ℕ := fun x => (T.filter (· < x)).card
    let rankTc : Fin q → ℕ := fun y => (Tᶜ.filter (· < y)).card
    have hrankT_pos : ∀ x ∈ T, x ≠ i0 → 0 < rankT x ∧ rankT x < s := by
      intro x hx hxne
      constructor
      · exact Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨hi0_mem, by
          show 0 < x.val; by_contra h0; exact hxne (Fin.ext (by dsimp [i0]; omega))⟩⟩
      · have hsub : insert x (T.filter (· < x)) ⊆ T := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hx
          · exact (Finset.mem_filter.mp hz').1
        have hnot : x ∉ T.filter (· < x) := by simp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, hTcard] at hle
        dsimp [rankT]; omega
    have hrankTc_lt : ∀ y ∈ Tᶜ, y ≠ ⟨q - 1, by omega⟩ → rankTc y < q - s - 1 := by
      intro y hy hyne
      have hsub : insert y (insert ⟨q - 1, by omega⟩ (Tᶜ.filter (· < y))) ⊆ Tᶜ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact hy
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact Finset.mem_compl.mpr hlast_not
          · exact (Finset.mem_filter.mp hz2).1
      have hn1 : (⟨q - 1, by omega⟩ : Fin q) ∉ Tᶜ.filter (· < y) := by
        simp only [Finset.mem_filter, not_and, not_lt]; intro _
        show y.val ≤ q - 1; have := y.isLt; omega
      have hn2 : y ∉ insert (⟨q - 1, by omega⟩ : Fin q) (Tᶜ.filter (· < y)) := by
        simp only [Finset.mem_insert, Finset.mem_filter, not_or]; exact ⟨hyne, fun h => lt_irrefl _ h.2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hn2, Finset.card_insert_of_notMem hn1, hTccard] at hle
      dsimp [rankTc]; omega
    have hrankT_inj : ∀ x1 ∈ T, ∀ x2 ∈ T, rankT x1 = rankT x2 → x1 = x2 := by
      intro x1 hx1 x2 hx2 hEq
      rcases lt_trichotomy x1 x2 with hlt | rfl | hgt
      · have hsub : insert x1 (T.filter (· < x1)) ⊆ T.filter (· < x2) := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hx1, hlt⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1, lt_trans (Finset.mem_filter.mp hz').2 hlt⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp)] at hle; dsimp [rankT] at hEq; omega
      · rfl
      · have hsub : insert x2 (T.filter (· < x2)) ⊆ T.filter (· < x1) := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hx2, hgt⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1, lt_trans (Finset.mem_filter.mp hz').2 hgt⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp)] at hle; dsimp [rankT] at hEq; omega
    have hrankTc_inj : ∀ y1 ∈ Tᶜ, ∀ y2 ∈ Tᶜ, rankTc y1 = rankTc y2 → y1 = y2 := by
      intro y1 hy1 y2 hy2 hEq
      rcases lt_trichotomy y1 y2 with hlt | rfl | hgt
      · have hsub : insert y1 (Tᶜ.filter (· < y1)) ⊆ Tᶜ.filter (· < y2) := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hy1, hlt⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1, lt_trans (Finset.mem_filter.mp hz').2 hlt⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp)] at hle; dsimp [rankTc] at hEq; omega
      · rfl
      · have hsub : insert y2 (Tᶜ.filter (· < y2)) ⊆ Tᶜ.filter (· < y1) := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_filter.mpr ⟨hy2, hgt⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1, lt_trans (Finset.mem_filter.mp hz').2 hgt⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp)] at hle; dsimp [rankTc] at hEq; omega
    let A : Finset (Fin (s - 1)) :=
      ((startsFn q T).erase i0).attach.image (fun x =>
        ⟨rankT x.val - 1, by
          have hx := Finset.mem_erase.mp x.property
          have h := hrankT_pos x.val (Finset.mem_filter.mp hx.2).2.1 hx.1
          omega⟩)
    let B' : Finset (Fin (q - s - 1)) :=
      ((upFn q T).erase ⟨q - 1, by omega⟩).attach.image (fun y =>
        ⟨rankTc y.val, by
          have hy := Finset.mem_erase.mp y.property
          exact hrankTc_lt y.val (Finset.mem_compl.mpr (Finset.mem_filter.mp hy.2).2.1) hy.1⟩)
    have hA_mem : A ∈ PA := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, ?_⟩
      dsimp [A]
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_erase_of_mem hi0T, hTst]
      · intro x1 x2 h12
        have hx1 := Finset.mem_erase.mp x1.property
        have hx2 := Finset.mem_erase.mp x2.property
        have hp1 := hrankT_pos x1.val (Finset.mem_filter.mp hx1.2).2.1 hx1.1
        have hp2 := hrankT_pos x2.val (Finset.mem_filter.mp hx2.2).2.1 hx2.1
        have hval : rankT x1.val - 1 = rankT x2.val - 1 := congrArg Fin.val h12
        exact Subtype.ext (hrankT_inj x1.val (Finset.mem_filter.mp hx1.2).2.1
          x2.val (Finset.mem_filter.mp hx2.2).2.1 (by omega))
    have hB_mem : B' ∈ PB := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B', ?_⟩
      dsimp [B']
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_erase_of_mem hlast_up, hup_card]
      · intro y1 y2 h12
        have hy1 := Finset.mem_erase.mp y1.property
        have hy2 := Finset.mem_erase.mp y2.property
        have hval : rankTc y1.val = rankTc y2.val := congrArg Fin.val h12
        exact Subtype.ext (hrankTc_inj y1.val (Finset.mem_compl.mpr (Finset.mem_filter.mp hy1.2).2.1)
          y2.val (Finset.mem_compl.mpr (Finset.mem_filter.mp hy2.2).2.1) hval)
    refine Finset.mem_image.mpr ⟨(A, B'), Finset.mem_product.mpr ⟨hA_mem, hB_mem⟩, ?_⟩
    have hT_card_eq : (bwd (A, B')).card = T.card := by
      rw [hTcard]; exact (Finset.mem_filter.mp (hbwd_props A hA_mem B' hB_mem).1).2.1
    symm
    apply Finset.eq_of_subset_of_card_le _ (le_of_eq hT_card_eq)
    intro x hx
    have hlt_s : rankT x < s := by
      have hsub : insert x (T.filter (· < x)) ⊆ T := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx
        · exact (Finset.mem_filter.mp hz').1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp), hTcard] at hle; dsimp [rankT]; omega
    let u : Fin s := ⟨rankT x, hlt_s⟩
    suffices hpos_eq : posA A B' u = x by
      rw [← hpos_eq]; exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
    have hblkA_eq : blkA A u = (((startsFn q T).erase i0).filter (· ≤ x)).card := by
      have heq : A.filter (fun a => a.val < u.val) =
          (((startsFn q T).erase i0).filter (· ≤ x)).attach.image (fun z =>
            ⟨rankT z.val - 1, by
              have hz := Finset.mem_erase.mp (Finset.mem_filter.mp z.property).1
              have h := hrankT_pos z.val (Finset.mem_filter.mp hz.2).2.1 hz.1
              omega⟩) := by
        ext a
        simp only [A, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hlt⟩
          refine ⟨z, ⟨hz, ?_⟩, rfl⟩
          have hzT := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2.1
          have hzpos := hrankT_pos z hzT (Finset.mem_erase.mp hz).1
          by_contra hgt
          have hxltz : x < z := lt_of_not_ge hgt
          have hsub : insert x (T.filter (· < x)) ⊆ T.filter (· < z) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_filter.mpr ⟨hx, hxltz⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw').1, lt_trans (Finset.mem_filter.mp hw').2 hxltz⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp)] at hle
          dsimp [u, rankT] at hlt hle hzpos; omega
        · rintro ⟨z, ⟨hz, hle⟩, rfl⟩
          refine ⟨⟨z, hz, rfl⟩, ?_⟩
          have hzT := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2.1
          have hzpos := hrankT_pos z hzT (Finset.mem_erase.mp hz).1
          have hsub : T.filter (· < z) ⊆ T.filter (· < x) := by
            intro w hw; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_of_lt_of_le (Finset.mem_filter.mp hw).2 hle⟩
          have hcard := Finset.card_le_card hsub
          dsimp [u, rankT] at hcard hzpos ⊢; omega
      dsimp [blkA]
      rw [heq, Finset.card_image_of_injective]
      · rw [Finset.card_attach]
      · intro z1 z2 h12
        have hz1 := Finset.mem_erase.mp (Finset.mem_filter.mp z1.property).1
        have hz2 := Finset.mem_erase.mp (Finset.mem_filter.mp z2.property).1
        have hp1 := hrankT_pos z1.val (Finset.mem_filter.mp hz1.2).2.1 hz1.1
        have hp2 := hrankT_pos z2.val (Finset.mem_filter.mp hz2.2).2.1 hz2.1
        have hval : rankT z1.val - 1 = rankT z2.val - 1 := congrArg Fin.val h12
        exact Subtype.ext (hrankT_inj z1.val (Finset.mem_filter.mp hz1.2).2.1
          z2.val (Finset.mem_filter.mp hz2.2).2.1 (by omega))
    have hrankTc_bound : ∀ y ∈ Tᶜ, rankTc y < q - s := by
      intro y hy
      have hsub : insert y (Tᶜ.filter (· < y)) ⊆ Tᶜ := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hy
        · exact (Finset.mem_filter.mp hz').1
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp), hTccard] at hle
      dsimp [rankTc]; omega
    have hblkB_eq : ∀ (y : Fin q) (hy : y ∈ Tᶜ),
        blkB B' ⟨rankTc y, hrankTc_bound y hy⟩ = (((startsFn q T).erase i0).filter (· < y)).card := by
      intro y hy
      have heq1 : B'.filter (fun b => b.val < rankTc y) =
          (((upFn q T).erase ⟨q - 1, by omega⟩).filter (· < y)).attach.image (fun z =>
            ⟨rankTc z.val, by
              have hz := Finset.mem_erase.mp (Finset.mem_filter.mp z.property).1
              exact hrankTc_lt z.val (Finset.mem_compl.mpr (Finset.mem_filter.mp hz.2).2.1) hz.1⟩) := by
        ext b
        simp only [B', Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hlt⟩
          refine ⟨z, ⟨hz, ?_⟩, rfl⟩
          by_contra hge
          have hsub : Tᶜ.filter (· < y) ⊆ Tᶜ.filter (· < z) := by
            intro w hw; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_of_lt_of_le (Finset.mem_filter.mp hw).2 (le_of_not_gt hge)⟩
          have hle := Finset.card_le_card hsub
          dsimp [rankTc] at hlt hle; omega
        · rintro ⟨z, ⟨hz, hlt⟩, rfl⟩
          refine ⟨⟨z, hz, rfl⟩, ?_⟩
          have hzTc : z ∈ Tᶜ := Finset.mem_compl.mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2.1
          have hsub : insert z (Tᶜ.filter (· < z)) ⊆ Tᶜ.filter (· < y) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_filter.mpr ⟨hzTc, hlt⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw').1, lt_trans (Finset.mem_filter.mp hw').2 hlt⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp)] at hle
          dsimp [rankTc] at hle ⊢; omega
      dsimp [blkB]
      rw [heq1, Finset.card_image_of_injective]
      · rw [Finset.card_attach]
        have heq2 : (((upFn q T).erase ⟨q - 1, by omega⟩).filter (· < y)).image (finRotate q) =
            ((startsFn q T).erase i0).filter (· < y) := by
          ext z
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨w, ⟨⟨hwne, hwup⟩, hwlt⟩, rfl⟩
            have hwltq : w.val + 1 < q := by
              have := w.isLt; by_contra hge; exact hwne (Fin.ext (by dsimp; omega))
            have hrotval : (finRotate q w).val = w.val + 1 := finRotate_val_lt w hwltq
            have hst : finRotate q w ∈ startsFn q T := by
              rcases Finset.mem_filter.mp hwup with ⟨_, h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, by rw [(finRotate q).symm_apply_apply]; exact h1⟩
            have hne0 : finRotate q w ≠ i0 := by
              intro h0; have := congrArg Fin.val h0; dsimp [i0] at this; omega
            have hltz : finRotate q w < y := by
              have hle : (finRotate q w).val ≤ y.val := by have : w.val < y.val := hwlt; omega
              rcases eq_or_lt_of_le hle with heq | hlt'
              · have : finRotate q w = y := Fin.ext heq
                rw [this] at hst
                exact False.elim ((Finset.mem_compl.mp hy) (Finset.mem_filter.mp hst).2.1)
              · exact hlt'
            exact ⟨⟨hne0, hst⟩, hltz⟩
          · rintro ⟨⟨hzne, hzst⟩, hzlt⟩
            have hzpos : 0 < z.val := by
              by_contra h0; exact hzne (Fin.ext (by dsimp [i0]; omega))
            let w : Fin q := (finRotate q).symm z
            have hwval : w.val = z.val - 1 := congrArg Fin.val (finRotate_symm_succ z hzpos)
            refine ⟨w, ⟨⟨?_, ?_⟩, ?_⟩, (finRotate q).apply_symm_apply z⟩
            · intro hlast; have := congrArg Fin.val hlast; dsimp at this; have := z.isLt; omega
            · rcases Finset.mem_filter.mp hzst with ⟨_, h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, by dsimp [w]; rw [(finRotate q).apply_symm_apply]; exact h1⟩
            · show w.val < y.val; have : z.val < y.val := hzlt; omega
        rw [← heq2, Finset.card_image_of_injective _ (finRotate q).injective]
      · intro z1 z2 h12
        have hz1 := Finset.mem_erase.mp (Finset.mem_filter.mp z1.property).1
        have hz2 := Finset.mem_erase.mp (Finset.mem_filter.mp z2.property).1
        have hval : rankTc z1.val = rankTc z2.val := congrArg Fin.val h12
        exact Subtype.ext (hrankTc_inj z1.val (Finset.mem_compl.mpr (Finset.mem_filter.mp hz1.2).2.1)
          z2.val (Finset.mem_compl.mpr (Finset.mem_filter.mp hz2.2).2.1) hval)
    have hTc_lt_eq : (Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u)).card =
        (Tᶜ.filter (· < x)).card := by
      have hrank_surj : ∀ v : Fin (q - s), ∃ y ∈ Tᶜ, rankTc y = v.val := by
        have himg : Tᶜ.attach.image (fun y => (⟨rankTc y.val, hrankTc_bound y.val y.property⟩ : Fin (q - s))) =
            Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_image_of_injective, Finset.card_attach, hTccard, Fintype.card_fin]
          intro y1 y2 h12
          exact Subtype.ext (hrankTc_inj y1.val y1.property y2.val y2.property (congrArg Fin.val h12))
        intro v
        have hv : v ∈ Finset.univ := Finset.mem_univ v
        rw [← himg] at hv
        rcases Finset.mem_image.mp hv with ⟨y, _, hyv⟩
        exact ⟨y.val, y.property, congrArg Fin.val hyv⟩
      have hbij : (Tᶜ.filter (· < x)).attach.image (fun y =>
          (⟨rankTc y.val, hrankTc_bound y.val (Finset.mem_filter.mp y.property).1⟩ : Fin (q - s))) =
          Finset.univ.filter (fun v : Fin (q - s) => blkB B' v < blkA A u) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_filter, Finset.mem_univ]
        constructor
        · rintro ⟨y, ⟨hyTc, hyltx⟩, rfl⟩
          rw [hblkB_eq y hyTc, hblkA_eq]
          have hnex : (T.filter (fun z => y < z)).Nonempty :=
            ⟨x, Finset.mem_filter.mpr ⟨hx, hyltx⟩⟩
          obtain ⟨z0, hz0mem, hz0min⟩ := Finset.exists_min_image (T.filter (fun z => y < z)) id hnex
          rcases Finset.mem_filter.mp hz0mem with ⟨hz0T, hyltz0⟩
          have hz0le : z0 ≤ x := hz0min x (Finset.mem_filter.mpr ⟨hx, hyltx⟩)
          have hz0pos : 0 < z0.val := by have : y.val < z0.val := hyltz0; omega
          have hz0st : z0 ∈ (startsFn q T).erase i0 := by
            refine Finset.mem_erase.mpr ⟨fun h0 => by have := congrArg Fin.val h0; dsimp [i0] at this; omega, ?_⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0T, ?_⟩
            rw [finRotate_symm_succ z0 hz0pos]
            intro hprevT
            by_cases hyeq : y = ⟨z0.val - 1, by omega⟩
            · exact (Finset.mem_compl.mp hyTc) (hyeq ▸ hprevT)
            · have hyltprev : y < ⟨z0.val - 1, by omega⟩ := by
                show y.val < z0.val - 1; have h1 : y.val < z0.val := hyltz0
                by_contra hge; exact hyeq (Fin.ext (by dsimp; omega))
              have hle := hz0min ⟨z0.val - 1, by omega⟩ (Finset.mem_filter.mpr ⟨hprevT, hyltprev⟩)
              have : z0.val ≤ z0.val - 1 := hle
              omega
          have hsub : insert z0 (((startsFn q T).erase i0).filter (· < y)) ⊆
              ((startsFn q T).erase i0).filter (· ≤ x) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨hz0st, hz0le⟩
            · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1,
                le_of_lt (lt_trans (Finset.mem_filter.mp hz').2 hyltx)⟩
          have hn : z0 ∉ ((startsFn q T).erase i0).filter (· < y) := by
            simp only [Finset.mem_filter, not_and, not_lt]; intro _; exact le_of_lt hyltz0
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hn] at hle; omega
        · intro hvlt
          obtain ⟨y, hyTc, hyv⟩ := hrank_surj v
          have hveq : (⟨rankTc y, hrankTc_bound y hyTc⟩ : Fin (q - s)) = v := Fin.ext hyv
          rw [← hveq, hblkB_eq y hyTc, hblkA_eq] at hvlt
          refine ⟨y, ⟨hyTc, ?_⟩, hveq⟩
          by_contra hge
          have hxlty : x < y := by
            rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hlt
            · exact False.elim ((Finset.mem_compl.mp hyTc) hx)
            · exact hlt
          have hsub : ((startsFn q T).erase i0).filter (· ≤ x) ⊆
              ((startsFn q T).erase i0).filter (· < y) := by
            intro z hz; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
              lt_of_le_of_lt (Finset.mem_filter.mp hz).2 hxlty⟩
          have hle := Finset.card_le_card hsub; omega
      rw [← hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach]
      · intro y1 y2 h12
        exact Subtype.ext (hrankTc_inj y1.val (Finset.mem_filter.mp y1.property).1
          y2.val (Finset.mem_filter.mp y2.property).1 (congrArg Fin.val h12))
    apply Fin.ext
    dsimp [posA, u]
    rw [hTc_lt_eq]
    have hpart : (T.filter (· < x)).card + (Tᶜ.filter (· < x)).card =
        (Finset.univ.filter (· < x)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
          Finset.mem_univ, true_and]; by_cases hz : z ∈ T <;> simp [hz]
      · rw [Finset.disjoint_left]; intro z h1 h2
        exact (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
    have hlt_x : (Finset.univ.filter (· < x)).card = x.val := card_fin_lt x.val (le_of_lt x.isLt)
    dsimp [rankT]; omega
  have hbwd_eq : (PA ×ˢ PB).image bwd = Z0 := by
    apply Finset.Subset.antisymm _ hbwd_surj
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨⟨A, B'⟩, hAB, rfl⟩
    rcases Finset.mem_product.mp hAB with ⟨hA, hB'⟩
    exact (hbwd_props A hA B' hB').1
  change Z0.card = (PA ×ˢ PB).card
  rw [← hbwd_eq, Finset.card_image_of_injOn hbwd_inj]

open Classical in
private lemma part1 (q : ℕ) (hq : 2 ≤ q) :
    ∀ s a b : ℕ, 0 < s → s < q → 0 < a → 0 < b →
      let count := (Finset.univ.filter (fun z : Equiv.Perm (Fin q) × Finset (Fin q) =>
        z.2.card = s ∧ cutFn q 1 z.2 = 2 * a ∧ cutFn q z.1 z.2 = 2 * b)).card
      let C := fun c : ℕ => (s - 1).choose (c - 1) * (q - s - 1).choose (c - 1)
      a * b * count = q * q * C a * C b * s.factorial * (q - s).factorial := by
  intro s a b hs hsq ha hb count C
  let N : ℕ → ℕ := fun c =>
    (Finset.univ.filter (fun S : Finset (Fin q) => S.card = s ∧ cutFn q 1 S = 2 * c)).card
  have hcount_eq : count = N a * N b * s.factorial * (q - s).factorial := by
    let SA : Finset (Finset (Fin q)) := Finset.univ.filter (fun S => S.card = s ∧ cutFn q 1 S = 2 * a)
    let SB : Finset (Finset (Fin q)) := Finset.univ.filter (fun T => T.card = s ∧ cutFn q 1 T = 2 * b)
    have hbi : (Finset.univ.filter (fun z : Equiv.Perm (Fin q) × Finset (Fin q) =>
          z.2.card = s ∧ cutFn q 1 z.2 = 2 * a ∧ cutFn q z.1 z.2 = 2 * b)) =
        (SA ×ˢ SB).biUnion (fun p =>
          ((Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun π => p.1.image π.symm = p.2)).image
            (fun π => (π, p.1))) := by
      ext ⟨π, S⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, Finset.mem_image, SA, SB]
      constructor
      · rintro ⟨hSc, hcut1, hcutπ⟩
        refine ⟨(S, S.image π.symm), ⟨⟨hSc, hcut1⟩, ?_⟩, π, rfl, rfl⟩
        exact ⟨by rw [Finset.card_image_of_injective _ π.symm.injective]; exact hSc,
          by rw [← cutFn_perm π S]; exact hcutπ⟩
      · rintro ⟨⟨S', T'⟩, ⟨⟨hS'c, hS'a⟩, ⟨_, hT'b⟩⟩, π', himg, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨hS'c, hS'a, by rw [cutFn_perm π' S', himg]; exact hT'b⟩
    have hdisj : Set.PairwiseDisjoint (↑(SA ×ˢ SB) : Set (Finset (Fin q) × Finset (Fin q)))
        (fun p => ((Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun π => p.1.image π.symm = p.2)).image
          (fun π => (π, p.1))) := by
      rintro ⟨S1, T1⟩ _ ⟨S2, T2⟩ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro z h1 h2
      rcases Finset.mem_image.mp h1 with ⟨π1, hπ1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨π2, hπ2, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hne (Prod.ext rfl ((Finset.mem_filter.mp hπ1).2.symm.trans (Finset.mem_filter.mp hπ2).2))
    dsimp [count]
    rw [hbi, Finset.card_biUnion hdisj]
    have hterm : ∀ p ∈ SA ×ˢ SB,
        (((Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun π => p.1.image π.symm = p.2)).image
          (fun π => (π, p.1))).card = s.factorial * (q - s).factorial := by
      rintro ⟨S, T⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hS, hT⟩
      have hSc : S.card = s := (Finset.mem_filter.mp hS).2.1
      have hTc : T.card = s := (Finset.mem_filter.mp hT).2.1
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
          perm_fiber_card S T (hSc.trans hTc.symm), hSc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    dsimp [N, SA, SB]; ring
  have hN_formula : ∀ c : ℕ, 0 < c → c * N c = q * C c := by
    intro c hc
    let Pairs : Finset (Finset (Fin q) × Fin q) :=
      Finset.univ.filter (fun p => p.1.card = s ∧ (startsFn q p.1).card = c ∧ p.2 ∈ startsFn q p.1)
    have hlhs : Pairs.card = c * N c := by
      let Scs : Finset (Finset (Fin q)) := Finset.univ.filter (fun S => S.card = s ∧ cutFn q 1 S = 2 * c)
      have hbi : Pairs = Scs.biUnion (fun S => (startsFn q S).image (fun i => (S, i))) := by
        ext ⟨S, i⟩
        simp only [Pairs, Scs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hSc, hstc, hi⟩
          refine ⟨S, ⟨hSc, ?_⟩, i, hi, rfl⟩
          rw [cutFn_one_eq S, hstc]
        · rintro ⟨S', ⟨hSc, hcut⟩, i', hi', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rw [cutFn_one_eq S'] at hcut
          exact ⟨hSc, by omega, hi'⟩
      have hdisj : Set.PairwiseDisjoint (↑Scs : Set (Finset (Fin q)))
          (fun S => (startsFn q S).image (fun i => (S, i))) := by
        intro S1 _ S2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
      rw [hbi, Finset.card_biUnion hdisj]
      have hterm : ∀ S ∈ Scs, ((startsFn q S).image (fun i => (S, i))).card = c := by
        intro S hS
        have hcut := (Finset.mem_filter.mp hS).2.2
        rw [cutFn_one_eq S] at hcut
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      dsimp [N, Scs]; ring
    let i0 : Fin q := ⟨0, by omega⟩
    let Z0 : Finset (Finset (Fin q)) :=
      Finset.univ.filter (fun T => T.card = s ∧ (startsFn q T).card = c ∧ i0 ∈ startsFn q T)
    have hrhs_rot : Pairs.card = q * Z0.card := by
      have hpow_comm : ∀ (k : ℕ) (x : Fin q), (finRotate q ^ k) ((finRotate q).symm x) =
          (finRotate q).symm ((finRotate q ^ k) x) := by
        intro k x; induction k with
        | zero => rfl
        | succ k ih =>
          simp only [pow_succ', Equiv.Perm.mul_apply]
          rw [ih, (finRotate q).apply_symm_apply, (finRotate q).symm_apply_apply]
      have hpow_zero : ∀ k : Fin q, (finRotate q ^ k.val) i0 = k := by
        intro ⟨k, hk⟩; induction k with
        | zero => rfl
        | succ k ih =>
          have hprev := ih (by omega)
          simp only [pow_succ', Equiv.Perm.mul_apply]
          rw [hprev]; exact Fin.ext (finRotate_val_lt ⟨k, by omega⟩ hk)
      have hstarts_img : ∀ (k : ℕ) (T : Finset (Fin q)),
          startsFn q (T.image (fun j : Fin q => (finRotate q ^ k) j)) =
            (startsFn q T).image (fun j : Fin q => (finRotate q ^ k) j) := by
        intro k T
        let σ : Equiv.Perm (Fin q) := finRotate q ^ k
        ext x
        simp only [startsFn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, haT, rfl⟩, hnot⟩
          exact ⟨a, ⟨haT, fun hmem => hnot ⟨(finRotate q).symm a, hmem, hpow_comm k a⟩⟩, rfl⟩
        · rintro ⟨a, ⟨haT, hnot⟩, rfl⟩
          refine ⟨⟨a, haT, rfl⟩, ?_⟩
          rintro ⟨b, hbT, heq⟩
          have hb : b = (finRotate q).symm a := σ.injective (heq.trans (hpow_comm k a).symm)
          subst hb; exact hnot hbT
      have hbi : Pairs = (Finset.univ : Finset (Fin q)).biUnion (fun i =>
          Z0.image (fun T => (T.image (fun j : Fin q => (finRotate q ^ i.val) j), i))) := by
        ext ⟨S, i⟩
        simp only [Pairs, Z0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hSc, hstc, hi⟩
          let σ : Equiv.Perm (Fin q) := finRotate q ^ i.val
          let T : Finset (Fin q) := S.image σ.symm
          have hTS : T.image (fun j : Fin q => σ j) = S := by
            ext x; simp only [T, Finset.mem_image]
            exact ⟨fun ⟨_, ⟨a, ha, h1⟩, h2⟩ => by rw [← h2, ← h1, σ.apply_symm_apply]; exact ha,
              fun hx => ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩⟩
          refine ⟨i, T, ⟨?_, ?_, ?_⟩, Prod.ext hTS rfl⟩
          · rw [Finset.card_image_of_injective _ σ.symm.injective]; exact hSc
          · have hst := hstarts_img i.val T; rw [hTS] at hst
            rw [hst, Finset.card_image_of_injective _ σ.injective] at hstc; exact hstc
          · have hst := hstarts_img i.val T; rw [hTS] at hst; rw [hst] at hi
            rcases Finset.mem_image.mp hi with ⟨a, ha, haeq⟩
            have : a = i0 := σ.injective (haeq.trans (hpow_zero i).symm)
            rwa [← this]
        · rintro ⟨i', T, ⟨hTc, hTst, hi0⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          let σ : Equiv.Perm (Fin q) := finRotate q ^ i'.val
          refine ⟨by rw [Finset.card_image_of_injective _ σ.injective]; exact hTc,
            by rw [hstarts_img i'.val T, Finset.card_image_of_injective _ σ.injective]; exact hTst,
            by rw [hstarts_img i'.val T]; exact Finset.mem_image.mpr ⟨i0, hi0, hpow_zero i'⟩⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin q)) : Set (Fin q))
          (fun i => Z0.image (fun T => (T.image (fun j : Fin q => (finRotate q ^ i.val) j), i))) := by
        intro i1 _ i2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (congrArg Prod.snd heq).symm
      rw [hbi, Finset.card_biUnion hdisj]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin q)),
          (Z0.image (fun T => (T.image (fun j : Fin q => (finRotate q ^ i.val) j), i))).card = Z0.card := by
        intro i _
        apply Finset.card_image_of_injective
        intro T1 T2 heq
        have himg := congrArg Prod.fst heq
        dsimp only at himg
        ext x
        have hiff : ∀ T : Finset (Fin q), (finRotate q ^ i.val) x ∈ T.image (fun j : Fin q => (finRotate q ^ i.val) j) ↔ x ∈ T := by
          intro T; simp only [Finset.mem_image]
          exact ⟨fun ⟨y, hy, hyx⟩ => (finRotate q ^ i.val).injective hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
        rw [← hiff T1, ← hiff T2, himg]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    have hZ0_eq : Z0.card = C c := starts_zero_count hs hsq hc
    rw [← hlhs, hrhs_rot, hZ0_eq]
  have hNa := hN_formula a ha
  have hNb := hN_formula b hb
  rw [hcount_eq]
  calc a * b * (N a * N b * s.factorial * (q - s).factorial)
      = (a * N a) * (b * N b) * s.factorial * (q - s).factorial := by ring
    _ = (q * C a) * (q * C b) * s.factorial * (q - s).factorial := by rw [hNa, hNb]
    _ = q * q * C a * C b * s.factorial * (q - s).factorial := by ring

open Classical in
private lemma part2 (q : ℕ) (hq64 : 64 ≤ q) :
    ∃ π : Equiv.Perm (Fin q), ∀ S : Finset (Fin q), q ≤ 3 * S.card → q ≤ 3 * (q - S.card) →
      q / 32 < cutFn q 1 S + cutFn q π S := by
  let m : ℕ := q / 32
  let L : Finset (Finset (Fin q)) := Finset.univ.filter (fun T => cutFn q 1 T ≤ m)
  let A : ℕ := 2 * ∑ j ∈ Finset.range (m + 1), q.choose j
  have hL_le_A : L.card ≤ A := by
    let bdry : Finset (Fin q) → Finset (Fin q) := fun T =>
      Finset.univ.filter (fun i : Fin q => (i ∈ T ∧ finRotate q i ∉ T) ∨ (i ∉ T ∧ finRotate q i ∈ T))
    let phi : Finset (Fin q) → Bool × Finset (Fin q) := fun T => (decide ((⟨0, by omega⟩ : Fin q) ∈ T), bdry T)
    have hphi_inj : Function.Injective phi := by
      intro T1 T2 hEq
      have h0 : ((⟨0, by omega⟩ : Fin q) ∈ T1) ↔ ((⟨0, by omega⟩ : Fin q) ∈ T2) := by
        have := congrArg Prod.fst hEq; dsimp [phi] at this; simpa using this
      have hbd : bdry T1 = bdry T2 := congrArg Prod.snd hEq
      have hind : ∀ k : ℕ, (hk : k < q) → ((⟨k, hk⟩ : Fin q) ∈ T1 ↔ (⟨k, hk⟩ : Fin q) ∈ T2) := by
        intro k; induction k with
        | zero => intro _; exact h0
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hmem_bd : (⟨k, by omega⟩ : Fin q) ∈ bdry T1 ↔ (⟨k, by omega⟩ : Fin q) ∈ bdry T2 := by rw [hbd]
          have hrot : finRotate q ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := Fin.ext (finRotate_val_lt ⟨k, by omega⟩ hk)
          simp only [bdry, Finset.mem_filter, Finset.mem_univ, true_and, hrot] at hmem_bd
          tauto
      ext x; exact hind x.val x.isLt
    let Target : Finset (Bool × Finset (Fin q)) :=
      Finset.univ ×ˢ ((Finset.range (m + 1)).biUnion (fun j => Finset.powersetCard j Finset.univ))
    have hsub : L.image phi ⊆ Target := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨T, hTL, rfl⟩
      have hcutT : (bdry T).card ≤ m := by
        have := (Finset.mem_filter.mp hTL).2
        have hEq : bdry T = Finset.univ.filter (fun i : Fin q =>
            ((1 : Equiv.Perm (Fin q)) i ∈ T ∧ (1 : Equiv.Perm (Fin q)) (finRotate q i) ∉ T) ∨
            ((1 : Equiv.Perm (Fin q)) i ∉ T ∧ (1 : Equiv.Perm (Fin q)) (finRotate q i) ∈ T)) := by
          ext i; simp only [bdry, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        rw [hEq]; exact this
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨(bdry T).card, Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩⟩
    rw [← Finset.card_image_of_injective L hphi_inj]
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    have hbi_le := Finset.card_biUnion_le (s := Finset.range (m + 1))
      (t := fun j => Finset.powersetCard j (Finset.univ : Finset (Fin q)))
    have hpow : ∀ j ∈ Finset.range (m + 1),
        (Finset.powersetCard j (Finset.univ : Finset (Fin q))).card = q.choose j := by
      intro j _; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hpow] at hbi_le
    exact Nat.mul_le_mul_left 2 hbi_le
  have hA_binom : A * 32 ^ (q - m) ≤ 2 * 33 ^ q := by
    have hbin : 33 ^ q = ∑ j ∈ Finset.range (q + 1), 1 ^ j * 32 ^ (q - j) * q.choose j := by
      rw [show (33 : ℕ) = 1 + 32 by decide, add_pow]; simp
    have hsub : Finset.range (m + 1) ⊆ Finset.range (q + 1) := Finset.range_mono (by dsimp [m]; omega)
    have hle1 : (∑ j ∈ Finset.range (m + 1), q.choose j * 32 ^ (q - m)) ≤
        ∑ j ∈ Finset.range (m + 1), 1 ^ j * 32 ^ (q - j) * q.choose j := by
      apply Finset.sum_le_sum; intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : 32 ^ (q - m) ≤ 32 ^ (q - j) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa [one_pow, mul_comm] using Nat.mul_le_mul_left (q.choose j) hpow
    have hle2 : (∑ j ∈ Finset.range (m + 1), 1 ^ j * 32 ^ (q - j) * q.choose j) ≤ 33 ^ q := by
      rw [hbin]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hsum_le : (∑ j ∈ Finset.range (m + 1), q.choose j) * 32 ^ (q - m) ≤ 33 ^ q := by
      rw [Finset.sum_mul]; exact le_trans hle1 hle2
    dsimp [A]; nlinarith
  let Bal : Finset (Finset (Fin q)) :=
    Finset.univ.filter (fun S => q ≤ 3 * S.card ∧ q ≤ 3 * (q - S.card))
  let Bad : Finset (Equiv.Perm (Fin q) × Finset (Fin q)) :=
    Finset.univ.filter (fun z => z.2 ∈ Bal ∧ cutFn q 1 z.2 + cutFn q z.1 z.2 ≤ m)
  have hBad_lt : Bad.card < q.factorial := by
    let PSet := Finset.univ.filter (fun p : Finset (Fin q) × Finset (Fin q) =>
      p.1 ∈ Bal ∧ p.1 ∈ L ∧ p.2 ∈ L ∧ p.1.card = p.2.card)
    have hsub_pairs : Bad ⊆ PSet.biUnion (fun p =>
        ((Finset.univ : Finset (Equiv.Perm (Fin q))).filter (fun π => p.1.image π.symm = p.2)).image
          (fun π => (π, p.1))) := by
      rintro ⟨π, S⟩ hz
      rcases Finset.mem_filter.mp hz with ⟨_, hSbal, hsum⟩
      dsimp only at hSbal hsum
      have hS1 : S ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ S, by omega⟩
      have hT1 : S.image π.symm ∈ L := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← cutFn_perm π S]; omega
      have hcard : S.card = (S.image π.symm).card := (Finset.card_image_of_injective _ π.symm.injective).symm
      exact Finset.mem_biUnion.mpr ⟨(S, S.image π.symm),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSbal, hS1, hT1, hcard⟩,
        Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π, rfl⟩, rfl⟩⟩
    have hcard_le : Bad.card ≤ ∑ p ∈ PSet, p.1.card.factorial * (q - p.1.card).factorial := by
      refine le_trans (Finset.card_le_card hsub_pairs) (le_trans Finset.card_biUnion_le ?_)
      apply Finset.sum_le_sum; rintro ⟨S, T⟩ hp
      have hST := (Finset.mem_filter.mp hp).2.2.2.2
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), perm_fiber_card S T hST]
    have hmul_4t : 4 ^ (q / 4) * Bad.card ≤ q.factorial * A ^ 2 := by
      have hterm : ∀ p ∈ PSet,
          4 ^ (q / 4) * (p.1.card.factorial * (q - p.1.card).factorial) ≤ q.factorial := by
        rintro ⟨S, T⟩ hp
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp).2.1 with ⟨_, h1, h2⟩
        dsimp only at h1 h2 ⊢
        have hSq : S.card ≤ q := by have := Finset.card_le_univ S; simpa [Fintype.card_fin] using this
        have hchoose : 4 ^ (q / 4) ≤ q.choose S.card :=
          le_trans (choose_four_mul_le (q / 4))
            (le_trans (Nat.choose_le_choose (q / 4) (by omega)) (choose_ge_of_balanced (by omega) (by omega)))
        have hfac : q.choose S.card * (S.card.factorial * (q - S.card).factorial) = q.factorial := by
          rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hSq
        rw [← hfac]; exact Nat.mul_le_mul_right _ hchoose
      have hsum_le := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_le
      have hsubLL : PSet ⊆ L ×ˢ L := by
        intro p hp; rcases Finset.mem_filter.mp hp with ⟨_, _, h1, h2, _⟩
        exact Finset.mem_product.mpr ⟨h1, h2⟩
      have hcardLL : PSet.card ≤ A ^ 2 := by
        have := Finset.card_le_card hsubLL; rw [Finset.card_product] at this
        calc PSet.card ≤ L.card * L.card := this
          _ ≤ A * A := Nat.mul_le_mul hL_le_A hL_le_A
          _ = A ^ 2 := by ring
      calc 4 ^ (q / 4) * Bad.card
          ≤ 4 ^ (q / 4) * ∑ p ∈ PSet, p.1.card.factorial * (q - p.1.card).factorial := Nat.mul_le_mul_left _ hcard_le
        _ ≤ PSet.card * q.factorial := hsum_le
        _ ≤ A ^ 2 * q.factorial := Nat.mul_le_mul_right _ hcardLL
        _ = q.factorial * A ^ 2 := by ring
    have hA2 : A ^ 2 * 32 ^ (2 * (q - m)) ≤ 4 * 33 ^ (2 * q) := by
      have hsq := Nat.mul_le_mul hA_binom hA_binom
      have hlhs : (A * 32 ^ (q - m)) * (A * 32 ^ (q - m)) = A ^ 2 * 32 ^ (2 * (q - m)) := by
        rw [show 2 * (q - m) = (q - m) + (q - m) by ring, Nat.pow_add]; ring
      have hrhs : (2 * 33 ^ q) * (2 * 33 ^ q) = 4 * 33 ^ (2 * q) := by
        rw [show 2 * q = q + q by ring, Nat.pow_add]; ring
      rw [hlhs, hrhs] at hsq; exact hsq
    have hA2_lt : A ^ 2 < 4 ^ (q / 4) :=
      Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hA2 (num_ineq_all q hq64))
    have hlt_mul : 4 ^ (q / 4) * Bad.card < 4 ^ (q / 4) * q.factorial := by
      calc 4 ^ (q / 4) * Bad.card ≤ q.factorial * A ^ 2 := hmul_4t
        _ < q.factorial * 4 ^ (q / 4) := Nat.mul_lt_mul_of_pos_left hA2_lt (Nat.factorial_pos q)
        _ = 4 ^ (q / 4) * q.factorial := by ring
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hex : ∃ π : Equiv.Perm (Fin q), ∀ S ∈ Bal, m < cutFn q 1 S + cutFn q π S := by
    by_contra hall
    push Not at hall
    have hcard_ge : q.factorial ≤ Bad.card := by
      have hinj : Function.Injective (fun π : Equiv.Perm (Fin q) => (π, Classical.choose (hall π))) :=
        fun _ _ h => congrArg Prod.fst h
      have hsub : (Finset.univ : Finset (Equiv.Perm (Fin q))).image
          (fun π => (π, Classical.choose (hall π))) ⊆ Bad := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨π, _, rfl⟩
        have hsp := Classical.choose_spec (hall π)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp.1, hsp.2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
      exact hcard
    omega
  obtain ⟨π, hπ⟩ := hex
  exact ⟨π, fun S h1 h2 => hπ S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h1, h2⟩)⟩

end PEqualNP.Outside.L_lib_3111_aux

theorem PEqualNP.Outside.L_lib_3111 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ q : ℕ, 2 ≤ q →
  let B := Fin q
  let cut := fun (π : Equiv.Perm B) (S : Finset B) =>
    (Finset.univ.filter (fun i : B =>
      (π i ∈ S ∧ π (finRotate q i) ∉ S) ∨ (π i ∉ S ∧ π (finRotate q i) ∈ S))).card
  (∀ s a b : ℕ, 0 < s → s < q → 0 < a → 0 < b →
    let count := (Finset.univ.filter (fun z : Equiv.Perm B × Finset B =>
      z.2.card = s ∧ cut 1 z.2 = 2*a ∧ cut z.1 z.2 = 2*b)).card
    let C := fun c : ℕ => (s-1).choose (c-1) * (q-s-1).choose (c-1)
    a*b*count = q*q*C a*C b*s.factorial*(q-s).factorial) ∧
  (64 ≤ q → ∃ π : Equiv.Perm B, ∀ S : Finset B, q ≤ 3*S.card → q ≤ 3*(q-S.card) →
    q/32 < cut 1 S + cut π S) := by
  intro q hq
  dsimp only
  have h1 := PEqualNP.Outside.L_lib_3111_aux.part1 q hq
  have h2 := PEqualNP.Outside.L_lib_3111_aux.part2 q
  constructor
  · intro s a b hs hsq ha hb
    convert h1 s a b hs hsq ha hb
    all_goals (unfold PEqualNP.Outside.L_lib_3111_aux.cutFn; congr 1; ext i; simp only [Finset.mem_filter])
  · intro hq64
    convert h2 hq64
    all_goals (unfold PEqualNP.Outside.L_lib_3111_aux.cutFn; congr 1; ext i; simp only [Finset.mem_filter])
