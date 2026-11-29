import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_494
noncomputable abbrev Zf (n s : Nat) (P : Finset (Fin n × Fin n)) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.univ : Finset (Equiv.Perm (Fin n))).sum (fun σ =>
      s ^ (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card)
open Classical in
noncomputable def p1a_per {α β : Type} [Fintype α] [Fintype β] (M : α → β → Prop) : ℕ :=
  Fintype.card {σ : α ≃ β // ∀ a, M a (σ a)}
open Classical in
noncomputable def p1a_pk {α β : Type} [Fintype α] [Fintype β] (M : α → β → Prop) (i : α) (k : β) : ℕ :=
  Fintype.card {σ : α ≃ β // (∀ a, M a (σ a)) ∧ σ i = k}
open Classical in
noncomputable def p1a_r {α β : Type} [Fintype β] (M : α → β → Prop) (a : α) : ℕ :=
  (Finset.univ.filter (fun b => M a b)).card
noncomputable def p1a_phi (r : ℕ) : ℝ := Real.log (r.factorial) / r
theorem p1a_mphi (m : ℕ) : (m:ℝ) * p1a_phi m = Real.log m.factorial := by
  unfold p1a_phi
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · have : (m:ℝ) ≠ 0 := by positivity
    field_simp
open Classical in
noncomputable def p1a_fib {α β : Type} (M : α → β → Prop) (i : α) :
    {σ : α ≃ β // ∀ a, M a (σ a)} ≃ (Σ k : β, {σ : α ≃ β // (∀ a, M a (σ a)) ∧ σ i = k}) where
  toFun x := ⟨x.1 i, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨y.2.1, y.2.2.1⟩
  left_inv x := rfl
  right_inv := by rintro ⟨k, σ, hσ, rfl⟩; rfl
open Classical in
theorem p1a_per_eq_sum {α β : Type} [Fintype α] [Fintype β] (M : α → β → Prop) (i : α) :
    p1a_per M = ∑ k, p1a_pk M i k := by
  unfold p1a_per p1a_pk
  rw [Fintype.card_congr (p1a_fib M i), Fintype.card_sigma]
open Classical in
theorem p1a_sum_fiber {α β : Type} [Fintype α] [Fintype β] (M : α → β → Prop) (i : α) (g : β → ℝ) :
    ∑ x : {σ : α ≃ β // ∀ a, M a (σ a)}, g (x.1 i) = ∑ k, (p1a_pk M i k : ℝ) * g k := by
  unfold p1a_pk
  rw [← Fintype.sum_equiv (p1a_fib M i).symm (fun y => g y.1) _ (fun y => by
    rcases y with ⟨k, σ, hσ, rfl⟩; rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp
theorem p1a_jensen {β : Type} (K : Finset β) (x : β → ℝ) (hx : ∀ k ∈ K, 0 ≤ x k)
    (hp : 0 < ∑ k ∈ K, x k) :
    (∑ k ∈ K, x k) * Real.log (∑ k ∈ K, x k) - (∑ k ∈ K, x k) * Real.log K.card
      ≤ ∑ k ∈ K, x k * Real.log (x k) := by
  set p := ∑ k ∈ K, x k with hpdef
  have hK : (0:ℝ) < K.card := by
    rcases Finset.eq_empty_or_nonempty K with h | h
    · simp [p, h] at hp
    · exact_mod_cast h.card_pos
  have hq : 0 < p / K.card := by positivity
  have key : ∀ k ∈ K, x k - p / K.card ≤ x k * Real.log (x k) - x k * Real.log (p / K.card) := by
    intro k hk
    rcases (hx k hk).eq_or_lt with h | h
    · rw [← h]; simp; positivity
    · have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < x k / (p / K.card) by positivity)
      rw [Real.log_div h.ne' hq.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h.le
      have e : x k * (1 - (x k / (p / K.card))⁻¹) = x k - p / K.card := by
        field_simp
      linarith
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul, ← hpdef, Real.log_div hp.ne' hK.ne'] at hs
  have : (K.card : ℝ) * (p / K.card) = p := by field_simp
  nlinarith
def p1a_res {α β : Type} (M : α → β → Prop) (i : α) (k : β)
    (x : {σ : α ≃ β // (∀ a, M a (σ a)) ∧ σ i = k}) :
    {τ : {a // a ≠ i} ≃ {b // b ≠ k} // ∀ a, M a.1 (τ a).1} :=
  ⟨Equiv.subtypeEquiv x.1 (fun a =>
    ⟨fun h1 h2 => h1 (x.1.injective (h2.trans x.2.2.symm)),
     fun h1 h2 => h1 (by rw [h2]; exact x.2.2)⟩), fun a => x.2.1 a.1⟩
open Classical in
theorem p1a_pk_le {α β : Type} [Fintype α] [Fintype β] (M : α → β → Prop) (i : α) (k : β) :
    p1a_pk M i k ≤ p1a_per (fun (a : {a // a ≠ i}) (b : {b // b ≠ k}) => M a.1 b.1) := by
  have hinj : Function.Injective (p1a_res M i k) := by
    intro x y hxy
    have h : ∀ a, x.1 a = y.1 a := by
      intro a
      by_cases ha : a = i
      · rw [ha, x.2.2, y.2.2]
      · have := congrArg (fun τ => (τ.1 ⟨a, ha⟩).1) hxy
        simpa [p1a_res] using this
    exact Subtype.ext (Equiv.ext h)
  have h := Fintype.card_le_of_injective _ hinj
  unfold p1a_pk p1a_per
  convert h
open Classical in
theorem p1a_r_minor {α β : Type} [Fintype β] (M : α → β → Prop) (i : α) (k : β) (a : {a // a ≠ i}) :
    p1a_r (fun (a : {a // a ≠ i}) (b : {b // b ≠ k}) => M a.1 b.1) a
      = p1a_r M a.1 - if M a.1 k then 1 else 0 := by
  unfold p1a_r
  have : (Finset.univ.filter (fun b : {b // b ≠ k} => M a.1 b.1)).map (Function.Embedding.subtype _)
      = (Finset.univ.filter (fun b => M a.1 b)).erase k := by
    ext b; simp [and_comm]
  rw [← Finset.card_map, this]
  split_ifs with h
  · rw [Finset.card_erase_of_mem (by simpa using h)]
  · rw [Finset.erase_eq_of_notMem (by simpa using h)]; simp
open Classical in
theorem p1a_sum_sub {α : Type} [Fintype α] (i : α) (f : α → ℝ) :
    ∑ a : {a // a ≠ i}, f a.1 = ∑ a, if a ≠ i then f a else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm
open Classical in
theorem p1a_count {α β : Type} [Fintype α] [Fintype β] (M : α → β → Prop) (σ : α ≃ β)
    (hσ : ∀ a, M a (σ a)) (j : α) :
    ∑ i, (if j ≠ i then p1a_phi (p1a_r M j - if M j (σ i) then 1 else 0) else 0)
      = ((p1a_r M j : ℝ) - 1) * p1a_phi (p1a_r M j - 1)
        + ((Fintype.card β : ℝ) - p1a_r M j) * p1a_phi (p1a_r M j) := by
  set r := p1a_r M j with hr
  let h : β → ℝ := fun b => if b ≠ σ j then p1a_phi (r - if M j b then 1 else 0) else 0
  let f : β → ℝ := fun b => if M j b then p1a_phi (r - 1) else p1a_phi r
  have e1 : ∀ i, (if j ≠ i then p1a_phi (r - if M j (σ i) then 1 else 0) else 0) = h (σ i) := by
    intro i
    simp only [h, ne_eq, σ.injective.eq_iff, eq_comm]
  simp only [e1]
  rw [Equiv.sum_comp σ h]
  have e2 : ∑ b, h b = ∑ b, f b - f (σ j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (σ j)), ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ j))]
    have : ∀ b ∈ Finset.univ.erase (σ j), h b = f b := by
      intro b hb
      have hb' : b ≠ σ j := Finset.ne_of_mem_erase hb
      simp only [h, f, hb', ne_eq, not_false_eq_true, ite_true]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this]
    simp [h]
  have hrpos : 1 ≤ r := by
    rw [hr]; unfold p1a_r
    exact Finset.card_pos.mpr ⟨σ j, by simpa using hσ j⟩
  have hrle : r ≤ Fintype.card β := by
    rw [hr]; unfold p1a_r; exact Finset.card_le_univ _
  have e3 : ∑ b, f b = r * p1a_phi (r - 1) + ((Fintype.card β : ℝ) - r) * p1a_phi r := by
    simp only [f]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun b => M j b)
    have hc2 : ((Finset.univ.filter (fun b => M j b)).card : ℝ) = r := by rw [hr]; rfl
    rw [Finset.card_univ] at hc
    have hc3 : ((Finset.univ.filter (fun b => ¬ M j b)).card : ℝ) = Fintype.card β - r := by
      rw [← hc]; push_cast; linarith
    rw [hc2, hc3]
  rw [e2, e3]
  simp only [f, hσ j, ite_true]
  ring
open Classical in
theorem p1a_breg (n : ℕ) : ∀ (α β : Type) [Fintype α] [Fintype β], Fintype.card α = n →
    Fintype.card β = n → ∀ M : α → β → Prop, 0 < p1a_per M →
    Real.log (p1a_per M) ≤ ∑ a, p1a_phi (p1a_r M a) := by
  induction n with
  | zero =>
    intro α β _ _ hα hβ M hp
    have he : IsEmpty α := Fintype.card_eq_zero_iff.mp hα
    have h1 : p1a_per M ≤ 1 := by
      unfold p1a_per
      exact Fintype.card_le_one_iff.mpr (fun x y => Subtype.ext (Equiv.ext (fun a => isEmptyElim a)))
    have : Real.log (p1a_per M) ≤ 0 := Real.log_nonpos (by positivity) (by exact_mod_cast h1)
    simpa using this
  | succ n ih =>
    intro α β _ _ hα hβ M hp
    set p : ℝ := (p1a_per M : ℝ) with hpdef
    have hp0 : 0 < p := by rw [hpdef]; exact_mod_cast hp
    have hpS : p = ∑ _x : {σ : α ≃ β // ∀ a, M a (σ a)}, (1:ℝ) := by
      simp [p, p1a_per]
    have F3 : ∀ i k, 0 < p1a_pk M i k → Real.log (p1a_pk M i k) ≤
        ∑ j, (if j ≠ i then p1a_phi (p1a_r M j - if M j k then 1 else 0) else 0) := by
      intro i k hk
      have hle := p1a_pk_le M i k
      have hca : Fintype.card {a // a ≠ i} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hα]; rfl
      have hcb : Fintype.card {b // b ≠ k} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hβ]; rfl
      have hI := ih {a // a ≠ i} {b // b ≠ k} hca hcb _ (lt_of_lt_of_le hk hle)
      simp only [p1a_r_minor] at hI
      rw [p1a_sum_sub i (fun a => p1a_phi (p1a_r M a - if M a k then 1 else 0))] at hI
      refine le_trans (Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast hle)) hI
    have J : ∀ i, p * Real.log p ≤ p * Real.log (p1a_r M i) +
        ∑ x : {σ : α ≃ β // ∀ a, M a (σ a)},
          ∑ j, (if j ≠ i then p1a_phi (p1a_r M j - if M j (x.1 i) then 1 else 0) else 0) := by
      intro i
      have hsum : ∑ k ∈ Finset.univ.filter (fun b => M i b), (p1a_pk M i k : ℝ) = p := by
        rw [Finset.sum_filter, hpdef, p1a_per_eq_sum M i]
        push_cast
        refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs with h
        · rfl
        · have : p1a_pk M i k = 0 := by
            unfold p1a_pk
            exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h (x.2.2 ▸ x.2.1 i)⟩
          simp [this]
      have hj := p1a_jensen (Finset.univ.filter (fun b => M i b)) (fun k => (p1a_pk M i k : ℝ))
        (fun k _ => by positivity) (by rw [hsum]; exact hp0)
      rw [hsum] at hj
      have hsum2 : ∑ k ∈ Finset.univ.filter (fun b => M i b),
          (p1a_pk M i k : ℝ) * Real.log (p1a_pk M i k) =
          ∑ k, (p1a_pk M i k : ℝ) * Real.log (p1a_pk M i k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs with h
        · rfl
        · have : p1a_pk M i k = 0 := by
            unfold p1a_pk
            exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h (x.2.2 ▸ x.2.1 i)⟩
          simp [this]
      rw [hsum2, ← p1a_sum_fiber M i (fun k => Real.log (p1a_pk M i k))] at hj
      have hb : ∀ x : {σ : α ≃ β // ∀ a, M a (σ a)}, Real.log (p1a_pk M i (x.1 i)) ≤
          ∑ j, (if j ≠ i then p1a_phi (p1a_r M j - if M j (x.1 i) then 1 else 0) else 0) := by
        intro x
        apply F3
        unfold p1a_pk
        exact Fintype.card_pos_iff.mpr ⟨⟨x.1, x.2, rfl⟩⟩
      have hb2 := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hb x)
      have hr : (p1a_r M i : ℝ) = ((Finset.univ.filter (fun b => M i b)).card : ℝ) := rfl
      rw [hr]
      linarith
    have hN : ((Fintype.card α : ℕ) : ℝ) = (n + 1 : ℕ) := by rw [hα]
    have hNb : ((Fintype.card β : ℕ) : ℝ) = (n + 1 : ℕ) := by rw [hβ]
    have F9 : ∀ x : {σ : α ≃ β // ∀ a, M a (σ a)}, ∀ j,
        Real.log (p1a_r M j) + ∑ i, (if j ≠ i then p1a_phi (p1a_r M j - if M j (x.1 i) then 1 else 0) else 0)
          = ((n + 1 : ℕ) : ℝ) * p1a_phi (p1a_r M j) := by
      intro x j
      rw [p1a_count M x.1 x.2 j, hNb]
      have hrpos : 1 ≤ p1a_r M j := by
        unfold p1a_r
        exact Finset.card_pos.mpr ⟨x.1 j, by simpa using x.2 j⟩
      have e1 := p1a_mphi (p1a_r M j - 1)
      have e2 := p1a_mphi (p1a_r M j)
      have e3 : ((p1a_r M j - 1 : ℕ) : ℝ) = (p1a_r M j : ℝ) - 1 := by
        rw [Nat.cast_sub hrpos]; simp
      rw [e3] at e1
      have e4 : Real.log ((p1a_r M j).factorial) = Real.log (p1a_r M j) + Real.log ((p1a_r M j - 1).factorial) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        rw [← Nat.mul_factorial_pred (by omega : p1a_r M j ≠ 0)]
        push_cast; ring
      rw [e1]
      nlinarith [e2, e4]
    have main : ((n + 1 : ℕ) : ℝ) * (p * Real.log p) ≤
        ((n + 1 : ℕ) : ℝ) * (p * ∑ a, p1a_phi (p1a_r M a)) := by
      calc ((n + 1 : ℕ) : ℝ) * (p * Real.log p) = ∑ _i : α, p * Real.log p := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
        _ ≤ ∑ i : α, (p * Real.log (p1a_r M i) + ∑ x : {σ : α ≃ β // ∀ a, M a (σ a)},
              ∑ j, (if j ≠ i then p1a_phi (p1a_r M j - if M j (x.1 i) then 1 else 0) else 0)) :=
            Finset.sum_le_sum (fun i _ => J i)
        _ = ∑ x : {σ : α ≃ β // ∀ a, M a (σ a)}, ∑ j, (Real.log (p1a_r M j) +
              ∑ i, (if j ≠ i then p1a_phi (p1a_r M j - if M j (x.1 i) then 1 else 0) else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            simp only [Finset.sum_add_distrib]
            rw [hpS]
            simp only [Finset.sum_mul, one_mul]
            rw [Finset.sum_comm (f := fun i x => Real.log (p1a_r M i))]
            congr 1
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_comm]
        _ = ∑ x : {σ : α ≃ β // ∀ a, M a (σ a)}, ∑ j, ((n + 1 : ℕ) : ℝ) * p1a_phi (p1a_r M j) := by
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun j _ => F9 x j))
        _ = ((n + 1 : ℕ) : ℝ) * (p * ∑ a, p1a_phi (p1a_r M a)) := by
            rw [hpS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            ring
    have hN0 : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have := le_of_mul_le_mul_left main hN0
    exact le_of_mul_le_mul_left this hp0
theorem p1a_logpad (x : ℝ) (hx : 0 ≤ x) : 2 * x / (2 + x) ≤ Real.log (1 + x) := by
  set a := x / (2 + x) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by rw [ha, div_lt_one (by positivity)]; linarith
  have habs : |a| < 1 := by rw [abs_of_nonneg ha0]; exact ha1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have h0 := le_hasSum hs 0 (fun j _ => by positivity)
  have e1 : Real.log (1 + a) - Real.log (1 - a) = Real.log (1 + x) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    rw [ha]; field_simp; ring
  rw [e1] at h0
  have e2 : 2 * x / (2 + x) = 2 * (1 / (2 * ((0:ℕ):ℝ) + 1)) * a ^ (2 * 0 + 1) := by
    rw [ha]; simp; ring
  rw [e2]; exact h0
theorem p1a_fact_up (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k.factorial) ≤ k * Real.log k - k + Real.log k / 2 + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Stirling.stirlingSeq_one, Nat.succ_eq_add_one, zero_add] at h
  unfold Stirling.stirlingSeq at h
  have hpos : (0:ℝ) < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  rw [div_le_iff₀ hpos] at h
  have hk0 : (0:ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have e1 : Real.exp 1 / √2 * (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1))
      = Real.exp 1 * √(((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    rw [Real.sqrt_mul (by norm_num)]
    have : (0:ℝ) < √2 := by positivity
    field_simp
  rw [e1] at h
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_sqrt hk0.le, Real.log_pow, Real.log_div hk0.ne' (by positivity),
    Real.log_exp] at h2
  push_cast at h2 ⊢
  nlinarith
theorem p1a_F (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Real.exp (p1a_phi k) ≤ (k + (Real.log n / 2 + 2)) / Real.exp 1 := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
  set L := Real.log k with hL
  set u := L / 2 + 2 with hu
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hk)
  have hv := Real.log_le_sub_one_of_pos (show 0 < √(k:ℝ) by positivity)
  rw [Real.log_sqrt hk0.le] at hv
  have hvv : √(k:ℝ) * √(k:ℝ) = k := Real.mul_self_sqrt hk0.le
  have hv1 : 1 ≤ √(k:ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hk
  have hquad : u * u - u ≤ 2 * k := by nlinarith
  have hpad := p1a_logpad (u / k) (by positivity)
  have hpad2 : (u - 1) / k ≤ 2 * (u / k) / (2 + u / k) := by
    rw [div_le_div_iff₀ hk0 (by positivity)]
    have : 2 * (u / k) * k = 2 * u := by field_simp
    rw [this]
    have : (u - 1) * (2 + u / k) = 2 * u - 2 + u * u / k - u / k := by ring
    rw [this]
    have h3 : u * u / k - u / k ≤ 2 := by
      rw [← sub_div, div_le_iff₀ hk0]; linarith
    linarith
  have hphi : p1a_phi k ≤ L - 1 + (u - 1) / k := by
    unfold p1a_phi
    have := p1a_fact_up k hk
    rw [div_le_iff₀ hk0]
    have e : (L - 1 + (u - 1) / k) * k = k * L - k + (u - 1) := by field_simp
    rw [e]; rw [hu]; linarith
  have hlog : L + Real.log (1 + u / k) = Real.log (k + u) := by
    rw [hL, ← Real.log_mul hk0.ne' (by positivity)]
    congr 1; field_simp
  have hmono : Real.log (k + u) ≤ Real.log (k + (Real.log n / 2 + 2)) := by
    apply Real.log_le_log (by positivity)
    have : L ≤ Real.log n := Real.log_le_log hk0 hkn'
    linarith
  have hfin : p1a_phi k ≤ Real.log (k + (Real.log n / 2 + 2)) - 1 := by linarith
  calc Real.exp (p1a_phi k) ≤ Real.exp (Real.log (k + (Real.log n / 2 + 2)) - 1) :=
        Real.exp_le_exp.mpr hfin
    _ = (k + (Real.log n / 2 + 2)) / Real.exp 1 := by
        rw [Real.exp_sub, Real.exp_log (by positivity)]
theorem p1a_fin (n : ℕ) (hn : 1 ≤ n) :
    ((n + Real.log n + 4) / Real.exp 1) ^ n ≤ 81 * √(n:ℝ) * n.factorial := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (1 + (Real.log n + 4) / n) ^ n ≤ n * Real.exp 4 := by
    have := Real.add_one_le_exp ((Real.log n + 4) / n)
    calc (1 + (Real.log n + 4) / n) ^ n ≤ Real.exp ((Real.log n + 4) / n) ^ n := by
          apply pow_le_pow_left₀ (by have := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn); positivity)
          linarith
      _ = n * Real.exp 4 := by
          rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn0.ne', Real.exp_add, Real.exp_log hn0]
  have e1 : ((n + Real.log n + 4) / Real.exp 1) ^ n = (n / Real.exp 1) ^ n * (1 + (Real.log n + 4) / n) ^ n := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have hst := Stirling.le_factorial_stirling n
  have he : Real.exp 4 ≤ 81 := by
    have : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have e : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]; calc Real.exp 1 ^ 4 ≤ 3 ^ 4 := by gcongr
      _ = 81 := by norm_num
  have hsq : (n:ℝ) ≤ √(n:ℝ) * √(2 * Real.pi * n) := by
    have : √(n:ℝ) * √(n:ℝ) = n := Real.mul_self_sqrt hn0.le
    have h2 : √(n:ℝ) ≤ √(2 * Real.pi * n) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
    nlinarith [Real.sqrt_nonneg (n:ℝ)]
  rw [e1]
  have hp : 0 ≤ (n / Real.exp 1) ^ n := by positivity
  calc (n / Real.exp 1) ^ n * (1 + (Real.log n + 4) / n) ^ n ≤ (n / Real.exp 1) ^ n * (n * 81) := by
        apply mul_le_mul_of_nonneg_left _ hp
        calc _ ≤ n * Real.exp 4 := h1
          _ ≤ n * 81 := by gcongr
    _ ≤ 81 * √(n:ℝ) * (√(2 * Real.pi * n) * (n / Real.exp 1) ^ n) := by nlinarith
    _ ≤ 81 * √(n:ℝ) * n.factorial := by gcongr
theorem p1a_R1 {γ : Type} (X : Finset γ) (q : ℝ) :
    ∑ t ∈ X.powerset, q ^ t.card * (1 - q) ^ (X.card - t.card) = 1 := by
  rw [Finset.sum_pow_mul_eq_add_pow]; simp
theorem p1a_R2 {γ : Type} [DecidableEq γ] (X : Finset γ) (c : γ) (hc : c ∈ X) (q : ℝ) :
    ∑ t ∈ X.powerset, (if c ∈ t then q ^ t.card * (1 - q) ^ (X.card - t.card) else 0) = q := by
  set Y := X.erase c with hY
  have hX : X = insert c Y := (Finset.insert_erase hc).symm
  have hne : c ∉ Y := Finset.notMem_erase c X
  have hcard : X.card = Y.card + 1 := by rw [hX, Finset.card_insert_of_notMem hne]
  rw [hcard, hX, Finset.sum_powerset_insert hne]
  have h1 : ∑ t ∈ Y.powerset, (if c ∈ t then q ^ t.card * (1 - q) ^ (Y.card + 1 - t.card) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro t ht
    rw [if_neg]; intro hct; exact hne (Finset.mem_powerset.mp ht hct)
  rw [h1, zero_add]
  have h2 : ∀ t ∈ Y.powerset, (if c ∈ insert c t then q ^ (insert c t).card * (1 - q) ^ (Y.card + 1 - (insert c t).card) else 0) = q * (q ^ t.card * (1-q) ^ (Y.card - t.card)) := by
    intro t ht
    have hct : c ∉ t := fun h => hne (Finset.mem_powerset.mp ht h)
    rw [if_pos (Finset.mem_insert_self c t), Finset.card_insert_of_notMem hct]
    rw [show Y.card + 1 - (t.card + 1) = Y.card - t.card by omega]
    ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, p1a_R1]
  ring
theorem p1a_R3 {γ : Type} [DecidableEq γ] (X : Finset γ) (q : ℝ) :
    ∑ t ∈ X.powerset, q ^ t.card * (1 - q) ^ (X.card - t.card) * (t.card : ℝ) = q * X.card := by
  have e : ∀ t ∈ X.powerset, q ^ t.card * (1 - q) ^ (X.card - t.card) * (t.card : ℝ) =
      ∑ c ∈ X, (if c ∈ t then q ^ t.card * (1 - q) ^ (X.card - t.card) else 0) := by
    intro t ht
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp ht)]
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun c hc => p1a_R2 X c hc q)]
  rw [Finset.sum_const, nsmul_eq_mul]; ring
noncomputable def p1a_G (k : ℕ) : ℝ := if k = 0 then 0 else Real.exp (p1a_phi k)
theorem p1a_G0 (k : ℕ) : 0 ≤ p1a_G k := by
  unfold p1a_G; split_ifs
  · exact le_refl 0
  · positivity
theorem p1a_Gle (n k : ℕ) (hk : k ≤ n) : p1a_G k ≤ (k + (Real.log n / 2 + 2)) / Real.exp 1 := by
  unfold p1a_G
  split_ifs with h
  · have := Real.log_natCast_nonneg n
    positivity
  · exact p1a_F n k (Nat.one_le_iff_ne_zero.mpr h) hk
open Classical in
theorem p1a_per_sum {α β : Type} [Fintype α] [Fintype β] (M : α → β → Prop) :
    (p1a_per M : ℝ) = ∑ σ : α ≃ β, ∏ a, (if M a (σ a) then (1:ℝ) else 0) := by
  simp only [Finset.prod_boole, Finset.mem_univ, true_implies]
  rw [Finset.sum_boole]
  unfold p1a_per
  rw [Fintype.card_subtype]
theorem p1a_bregG (n : ℕ) (M : Fin n → Fin n → Prop) [∀ i j, Decidable (M i j)] :
    (∑ σ : Equiv.Perm (Fin n), ∏ i, (if M i (σ i) then (1:ℝ) else 0)) ≤ ∏ i, p1a_G (p1a_r M i) := by
  have e : (∑ σ : Equiv.Perm (Fin n), ∏ i, (if M i (σ i) then (1:ℝ) else 0)) = (p1a_per M : ℝ) := by
    rw [p1a_per_sum]
    exact Finset.sum_congr (by ext; simp) (fun σ _ => Finset.prod_congr rfl (fun i _ => by split_ifs <;> rfl))
  rw [e]
  by_cases hp : p1a_per M = 0
  · rw [hp]; simp only [Nat.cast_zero]
    exact Finset.prod_nonneg (fun i _ => p1a_G0 _)
  · have hb := p1a_breg n (Fin n) (Fin n) (Fintype.card_fin n) (Fintype.card_fin n) M (Nat.pos_of_ne_zero hp)
    have hsum : (∑ σ : Equiv.Perm (Fin n), ∏ i, (if M i (σ i) then (1:ℝ) else 0)) ≠ 0 := by
      rw [e]; exact_mod_cast hp
    obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hM : ∀ i, M i (σ i) := fun i => by
      by_contra h
      exact hσ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))
    have hr : ∀ i, p1a_r M i ≠ 0 := by
      intro i
      unfold p1a_r
      exact (Finset.card_pos.mpr ⟨σ i, by simpa using hM i⟩).ne'
    have e2 : ∏ i, p1a_G (p1a_r M i) = Real.exp (∑ i, p1a_phi (p1a_r M i)) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      unfold p1a_G; rw [if_neg (hr i)]
    rw [e2]
    have hpos : (0:ℝ) < p1a_per M := by exact_mod_cast Nat.pos_of_ne_zero hp
    calc (p1a_per M : ℝ) = Real.exp (Real.log (p1a_per M)) := (Real.exp_log hpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hb
open Classical in
theorem p1a_thin (n s : ℕ) (hs : 1 ≤ s) (P : Finset (Fin n × Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i, (if (i, σ i) ∈ P then (s:ℝ) else 1)) ≤
      ∏ i : Fin n, ((s:ℝ) * (Finset.univ.filter (fun c => (i, c) ∈ P)).card
        + (n - (Finset.univ.filter (fun c => (i, c) ∈ P)).card) + (Real.log n / 2 + 2) * s)
          / Real.exp 1 := by
  set q : ℝ := 1 / s with hq
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hs0]; exact_mod_cast hs
  set c : ℝ := Real.log n / 2 + 2 with hc
  let X : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun c => (i, c) ∉ P)
  let pc : Fin n → ℕ := fun i => (Finset.univ.filter (fun c => (i, c) ∈ P)).card
  let w : Fin n → Finset (Fin n) → ℝ := fun i t => q ^ t.card * (1 - q) ^ ((X i).card - t.card)
  have hw0 : ∀ i t, 0 ≤ w i t := fun i t => by
    have : 0 ≤ 1 - q := by linarith
    positivity
  have e1 : ∀ σ : Equiv.Perm (Fin n), ∏ i, (if (i, σ i) ∈ P then (s:ℝ) else 1) =
      (s:ℝ) ^ n * ∏ i, (if (i, σ i) ∈ P then (1:ℝ) else q) := by
    intro σ
    rw [show (s:ℝ) ^ n = ∏ _i : Fin n, (s:ℝ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    split_ifs
    · ring
    · rw [hq]; field_simp
  have e2 : ∀ σ : Equiv.Perm (Fin n), ∀ i, (if (i, σ i) ∈ P then (1:ℝ) else q) =
      ∑ t ∈ (X i).powerset, (if ((i, σ i) ∈ P ∨ σ i ∈ t) then w i t else 0) := by
    intro σ i
    by_cases h : (i, σ i) ∈ P
    · simp only [h, true_or, if_true]
      exact (p1a_R1 (X i) q).symm
    · simp only [h, false_or, if_false]
      exact (p1a_R2 (X i) (σ i) (by simp [X, h]) q).symm
  let MT : (Fin n → Finset (Fin n)) → Fin n → Fin n → Prop := fun T i c => (i, c) ∈ P ∨ c ∈ T i
  have e3 : (∑ σ : Equiv.Perm (Fin n), ∏ i, (if (i, σ i) ∈ P then (1:ℝ) else q)) =
      ∑ T ∈ Fintype.piFinset (fun i => (X i).powerset),
        (∏ i, w i (T i)) * ∑ σ : Equiv.Perm (Fin n), ∏ i, (if MT T i (σ i) then (1:ℝ) else 0) := by
    simp only [e2]
    simp only [Finset.prod_univ_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [MT]
    split_ifs <;> simp
  have hr : ∀ T ∈ Fintype.piFinset (fun i => (X i).powerset), ∀ i,
      p1a_r (MT T) i = pc i + (T i).card := by
    intro T hT i
    have hTi : T i ⊆ X i := Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hT i)
    have : Finset.univ.filter (fun c => MT T i c) = Finset.univ.filter (fun c => (i, c) ∈ P) ∪ T i := by
      ext c; simp [MT]
    have e0 : p1a_r (MT T) i = (Finset.univ.filter (fun c => (i, c) ∈ P) ∪ T i).card := by
      unfold p1a_r; rw [← this]; exact congrArg Finset.card (by ext c; simp)
    rw [e0, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have := hTi hc2
    simp [X] at this
    simp at hc1
    exact this hc1
  have hle : ∀ T ∈ Fintype.piFinset (fun i => (X i).powerset), ∀ i, pc i + (T i).card ≤ n := by
    intro T hT i
    rw [← hr T hT i]; unfold p1a_r
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have e4 : ∑ T ∈ Fintype.piFinset (fun i => (X i).powerset),
        (∏ i, w i (T i)) * ∑ σ : Equiv.Perm (Fin n), ∏ i, (if MT T i (σ i) then (1:ℝ) else 0)
      ≤ ∏ i, ∑ t ∈ (X i).powerset, w i t * ((pc i + t.card + c) / Real.exp 1) := by
    rw [Finset.prod_univ_sum]
    apply Finset.sum_le_sum
    intro T hT
    have hW : 0 ≤ ∏ i, w i (T i) := Finset.prod_nonneg (fun i _ => hw0 i _)
    calc (∏ i, w i (T i)) * ∑ σ : Equiv.Perm (Fin n), ∏ i, (if MT T i (σ i) then (1:ℝ) else 0)
        ≤ (∏ i, w i (T i)) * ∏ i, p1a_G (p1a_r (MT T) i) :=
          mul_le_mul_of_nonneg_left (p1a_bregG n (MT T)) hW
      _ ≤ (∏ i, w i (T i)) * ∏ i, (((pc i + (T i).card : ℕ) : ℝ) + c) / Real.exp 1 := by
          refine mul_le_mul_of_nonneg_left ?_ hW
          apply Finset.prod_le_prod₀
          · intro i _; exact p1a_G0 _
          · intro i _
            rw [hr T hT i]
            exact p1a_Gle n _ (hle T hT i)
      _ = ∏ i, w i (T i) * ((pc i + (T i).card + c) / Real.exp 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun i _ => ?_)
          push_cast; ring
  have e5 : ∀ i, ∑ t ∈ (X i).powerset, w i t * ((pc i + t.card + c) / Real.exp 1)
      = (pc i + c + q * (n - pc i)) / Real.exp 1 := by
    intro i
    have hX : ((X i).card : ℝ) = n - pc i := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun c => (i, c) ∈ P)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      have h2 : ((X i).card : ℝ) + pc i = n := by
        simp only [X, pc]; exact_mod_cast (by omega : (Finset.univ.filter (fun c => (i, c) ∉ P)).card + (Finset.univ.filter (fun c => (i, c) ∈ P)).card = n)
      linarith
    have h1 : ∀ t ∈ (X i).powerset, w i t * ((pc i + t.card + c) / Real.exp 1) =
        (w i t * (pc i + c) + q ^ t.card * (1 - q) ^ ((X i).card - t.card) * t.card) / Real.exp 1 := by
      intro t _; simp only [w]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
      p1a_R3]
    simp only [w]
    rw [p1a_R1, hX]
    ring
  calc (∑ σ : Equiv.Perm (Fin n), ∏ i, (if (i, σ i) ∈ P then (s:ℝ) else 1))
      = (s:ℝ) ^ n * ∑ σ : Equiv.Perm (Fin n), ∏ i, (if (i, σ i) ∈ P then (1:ℝ) else q) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun σ _ => e1 σ)
    _ ≤ (s:ℝ) ^ n * ∏ i, (pc i + c + q * (n - pc i)) / Real.exp 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [e3]
        refine le_trans e4 (le_of_eq ?_)
        exact Finset.prod_congr rfl (fun i _ => e5 i)
    _ = _ := by
        rw [show (s:ℝ) ^ n = ∏ _i : Fin n, (s:ℝ) by simp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        simp only [pc]
        rw [hq]
        field_simp
        ring
theorem p1a_Zeq (n s : ℕ) (P : Finset (Fin n × Fin n)) :
    (Zf n s P : ℝ) = ∑ σ : Equiv.Perm (Fin n), ∏ i, (if (i, σ i) ∈ P then (s:ℝ) else 1) := by
  unfold Zf
  push_cast
  refine Finset.sum_congr (by ext; simp) (fun σ _ => ?_)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 2
  ext i; simp
theorem part1 (n s : Nat) (hn : 2 ≤ n) (hs : 1 ≤ s) (P : Finset (Fin n × Fin n)) :
    4^n * Zf n s P * Zf n s (Finset.univ \ P) ≤ 6561*n * (n.factorial ^ 2 * (s+1)^(2*n)) := by
  have hn1 : 1 ≤ n := by omega
  have h1 := p1a_thin n s hs P
  have h2 := p1a_thin n s hs (Finset.univ \ P)
  rw [← p1a_Zeq] at h1 h2
  have hpc : ∀ i : Fin n, (((Finset.univ.filter (fun c => (i, c) ∈ Finset.univ \ P)).card : ℕ) : ℝ)
      = n - (Finset.univ.filter (fun c => (i, c) ∈ P)).card := by
    intro i
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun c => (i, c) ∈ P)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    have e : Finset.univ.filter (fun c => (i, c) ∈ Finset.univ \ P) = Finset.univ.filter (fun c => (i, c) ∉ P) := by
      ext c; simp
    rw [e]
    have : ((Finset.univ.filter (fun c => (i, c) ∉ P)).card : ℝ) + (Finset.univ.filter (fun c => (i, c) ∈ P)).card = n := by
      exact_mod_cast (by omega : (Finset.univ.filter (fun c => (i, c) ∉ P)).card + (Finset.univ.filter (fun c => (i, c) ∈ P)).card = n)
    linarith
  simp only [hpc] at h2
  set L := Real.log n with hL
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg n
  set e := Real.exp 1 with he
  have he0 : 0 < e := Real.exp_pos 1
  have hs0 : (0:ℝ) ≤ s := by positivity
  set K : ℝ := ((s:ℝ) + 1) * (n + L + 4) / e with hK
  have hrow : ∀ i : Fin n,
      ((s:ℝ) * (Finset.univ.filter (fun c => (i, c) ∈ P)).card
        + (n - (Finset.univ.filter (fun c => (i, c) ∈ P)).card) + (L / 2 + 2) * s) / e *
      (((s:ℝ) * (n - (Finset.univ.filter (fun c => (i, c) ∈ P)).card)
        + (n - (n - ((Finset.univ.filter (fun c => (i, c) ∈ P)).card : ℝ))) + (L / 2 + 2) * s) / e)
      ≤ (K / 2) ^ 2 := by
    intro i
    set a : ℝ := ((Finset.univ.filter (fun c => (i, c) ∈ P)).card : ℝ) with ha
    have ha0 : 0 ≤ a := by positivity
    have han : a ≤ n := by
      rw [ha]; exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    set x := (s:ℝ) * a + (n - a) + (L / 2 + 2) * s
    set y := (s:ℝ) * (n - a) + (n - (n - a)) + (L / 2 + 2) * s
    have hsa := mul_nonneg hs0 ha0
    have hsb := mul_nonneg hs0 (sub_nonneg.mpr han)
    have hc2 : 0 ≤ (L / 2 + 2) * (s:ℝ) := by positivity
    have hx : 0 ≤ x := by simp only [x]; linarith
    have hy : 0 ≤ y := by simp only [y]; linarith
    have hxy0 : x + y = (s:ℝ) * n + n + (L + 4) * s := by simp only [x, y]; ring
    have hxy : x + y ≤ ((s:ℝ) + 1) * (n + L + 4) := by rw [hxy0]; nlinarith
    have hB := mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg (add_nonneg hx hy) (le_trans (add_nonneg hx hy) hxy))
    have hm : x * y ≤ (((s:ℝ) + 1) * (n + L + 4) / 2) ^ 2 := by
      nlinarith [sq_nonneg (x - y)]
    rw [hK, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : (((s:ℝ) + 1) * (n + L + 4) / e / 2) ^ 2 * (e * e) = (((s:ℝ) + 1) * (n + L + 4) / 2) ^ 2 := by
      field_simp
    rw [this]; exact hm
  have hZ : (Zf n s P : ℝ) * (Zf n s (Finset.univ \ P) : ℝ) ≤ ((K / 2) ^ 2) ^ n := by
    have hz1 : (0:ℝ) ≤ Zf n s P := by positivity
    calc (Zf n s P : ℝ) * (Zf n s (Finset.univ \ P) : ℝ)
        ≤ (∏ i : Fin n, ((s:ℝ) * (Finset.univ.filter (fun c => (i, c) ∈ P)).card
          + (n - (Finset.univ.filter (fun c => (i, c) ∈ P)).card) + (L / 2 + 2) * s) / e) *
          (∏ i : Fin n, ((s:ℝ) * (n - (Finset.univ.filter (fun c => (i, c) ∈ P)).card)
          + (n - (n - ((Finset.univ.filter (fun c => (i, c) ∈ P)).card : ℝ))) + (L / 2 + 2) * s) / e) := by
          have hz2 : (0:ℝ) ≤ Zf n s (Finset.univ \ P) := by positivity
          exact mul_le_mul_of_nonneg' h1 h2 hz2 (le_trans hz1 h1)
      _ = ∏ i : Fin n, (((s:ℝ) * (Finset.univ.filter (fun c => (i, c) ∈ P)).card
          + (n - (Finset.univ.filter (fun c => (i, c) ∈ P)).card) + (L / 2 + 2) * s) / e *
          (((s:ℝ) * (n - (Finset.univ.filter (fun c => (i, c) ∈ P)).card)
          + (n - (n - ((Finset.univ.filter (fun c => (i, c) ∈ P)).card : ℝ))) + (L / 2 + 2) * s) / e)) := by
          rw [Finset.prod_mul_distrib]
      _ ≤ ∏ _i : Fin n, (K / 2) ^ 2 := by
          apply Finset.prod_le_prod₀
          · intro i _
            have ha0 : (0:ℝ) ≤ (Finset.univ.filter (fun c => (i, c) ∈ P)).card := by positivity
            have han : ((Finset.univ.filter (fun c => (i, c) ∈ P)).card : ℝ) ≤ n := by
              exact_mod_cast (Finset.card_le_univ _).trans (by simp)
            apply mul_nonneg <;> apply div_nonneg _ he0.le <;> nlinarith
          · intro i _; exact hrow i
      _ = ((K / 2) ^ 2) ^ n := by simp
  have hF := p1a_fin n hn1
  rw [← hL, ← he] at hF
  have hsq : √(n:ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  have hfinal : (4:ℝ) ^ n * ((K / 2) ^ 2) ^ n ≤ 6561 * n * ((n.factorial : ℝ) ^ 2 * ((s:ℝ) + 1) ^ (2 * n)) := by
    have e1 : (4:ℝ) ^ n * ((K / 2) ^ 2) ^ n = ((s:ℝ) + 1) ^ (2 * n) * (((n + L + 4) / e) ^ n) ^ 2 := by
      rw [← mul_pow]
      have : 4 * (K / 2) ^ 2 = ((s:ℝ) + 1) ^ 2 * ((n + L + 4) / e) ^ 2 := by
        rw [hK]; field_simp; ring
      rw [this, mul_pow]
      simp only [← pow_mul]
      ring
    rw [e1]
    have hA : 0 ≤ ((n + L + 4) / e) ^ n := by positivity
    have h3 : (((n + L + 4) / e) ^ n) ^ 2 ≤ (81 * √(n:ℝ) * n.factorial) ^ 2 :=
      pow_le_pow_left₀ hA hF 2
    have h4 : (81 * √(n:ℝ) * n.factorial) ^ 2 = 6561 * n * (n.factorial : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, hsq]; ring
    rw [h4] at h3
    have : (0:ℝ) ≤ ((s:ℝ) + 1) ^ (2 * n) := by positivity
    nlinarith
  have hZ0 : (0:ℝ) ≤ (4:ℝ) ^ n := by positivity
  have key : (4:ℝ) ^ n * (Zf n s P : ℝ) * (Zf n s (Finset.univ \ P) : ℝ) ≤
      6561 * n * ((n.factorial : ℝ) ^ 2 * ((s:ℝ) + 1) ^ (2 * n)) := by
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hZ hZ0) hfinal
  exact_mod_cast key
def p2_F (n s : Nat) (σ : Equiv.Perm (Fin n)) (c : Fin n × Fin n) : Nat :=
  if c.2 = σ c.1 then s else 1
theorem p2_der : ∀ n, 2 ≤ n →
    n.factorial ≤ 3 * numDerangements n ∧ (n+1).factorial ≤ 3 * numDerangements (n+1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨h1, h2⟩ := ih
    rw [numDerangements_add_two, Nat.factorial_succ (n+1)]
    rw [Nat.factorial_succ n] at h2 ⊢
    calc (n + 1 + 1) * ((n + 1) * n.factorial)
        = (n+1) * (n.factorial + (n+1) * n.factorial) := by ring
      _ ≤ (n+1) * (3 * numDerangements n + 3 * numDerangements (n+1)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
      _ = 3 * ((n + 1) * (numDerangements n + numDerangements (n + 1))) := by ring
theorem p2_card (n : Nat) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ τ i)).card = numDerangements n := by
  have h := card_derangements_eq_numDerangements (Fin n)
  rw [Fintype.card_fin] at h
  rw [← h, Fintype.card_subtype]
  apply Finset.card_nbij' (fun τ => σ⁻¹ * τ) (fun f => σ * f)
  · intro τ hτ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hτ ⊢
    intro x hx
    apply hτ x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at hx
    exact hx.symm
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    intro x hx
    apply hf x
    rw [Equiv.Perm.mul_apply] at hx
    exact σ.injective hx.symm
  · intro τ _
    simp
  · intro f _
    simp
theorem p2_row (n s : Nat) (hn : 2 ≤ n) (σ τ : Equiv.Perm (Fin n)) (i : Fin n) (h : σ i ≠ τ i) :
    4 * ∏ j : Fin n, (p2_F n s σ (i, j) + p2_F n s τ (i, j)) = 2^n * (s+1)^2 := by
  have ha : σ i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  have hb : τ i ∈ (Finset.univ : Finset (Fin n)).erase (σ i) := by
    simp [Ne.symm h]
  rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ hb]
  have hr : ∏ j ∈ ((Finset.univ : Finset (Fin n)).erase (σ i)).erase (τ i),
      (p2_F n s σ (i, j) + p2_F n s τ (i, j)) = 2 ^ (n - 2) := by
    rw [Finset.prod_congr rfl (g := fun _ => 2)]
    · rw [Finset.prod_const, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha,
        Finset.card_univ, Fintype.card_fin]
      rfl
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      simp [p2_F, hj.1, hj.2]
  rw [hr]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [p2_F, ite_true, h, Ne.symm h, ite_false, Nat.add_sub_cancel]
  ring
theorem p2_prod (n s : Nat) (hn : 2 ≤ n) (σ τ : Equiv.Perm (Fin n)) (h : ∀ i, σ i ≠ τ i) :
    4^n * ∏ c : Fin n × Fin n, (p2_F n s σ c + p2_F n s τ c) = 2^(n*n) * (s+1)^(2*n) := by
  rw [Fintype.prod_prod_type]
  have : 4^n * ∏ i : Fin n, ∏ j : Fin n, (p2_F n s σ (i, j) + p2_F n s τ (i, j))
      = ∏ i : Fin n, (4 * ∏ j : Fin n, (p2_F n s σ (i, j) + p2_F n s τ (i, j))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [this, Finset.prod_congr rfl (fun i _ => p2_row n s hn σ τ i (h i)), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
theorem p2_Z (n s : Nat) (P : Finset (Fin n × Fin n)) :
    Zf n s P = ∑ σ : Equiv.Perm (Fin n), ∏ c ∈ P, p2_F n s σ c := by
  unfold Zf
  refine Finset.sum_congr (by ext; simp) ?_
  intro σ _
  unfold p2_F
  rw [← Finset.prod_filter, Finset.prod_const]
  congr 1
  apply Finset.card_nbij' (fun i => (i, σ i)) (fun c => c.1)
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
    exact ⟨hi, trivial⟩
  · intro c hc
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    have : c = (c.1, σ c.1) := Prod.ext rfl hc.2
    rw [← this]
    exact hc.1
  · intro i _
    rfl
  · intro c hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc
    exact Prod.ext rfl hc.2.symm
theorem p2_sumP (n s : Nat) :
    ∑ P : Finset (Fin n × Fin n), Zf n s P * Zf n s (Finset.univ \ P)
      = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ∏ c : Fin n × Fin n, (p2_F n s σ c + p2_F n s τ c) := by
  simp only [p2_Z, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.prod_add, Finset.powerset_univ]
theorem part2 (n s : Nat) (hn : 2 ≤ n) (hs : 1 ≤ s) :
    ∃ P : Finset (Fin n × Fin n),
      n.factorial ^ 2 * (s+1)^(2*n) ≤ 3 * 4^n * Zf n s P * Zf n s (Finset.univ \ P) := by
  have _hs := hs
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Finset (Fin n × Fin n)))
    (fun P _ => hcon P)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_prod,
    Fintype.card_fin, smul_eq_mul] at hlt
  have he : ∑ P : Finset (Fin n × Fin n), 3 * 4 ^ n * Zf n s P * Zf n s (Finset.univ \ P)
      = 3 * (4 ^ n * ∑ P : Finset (Fin n × Fin n), Zf n s P * Zf n s (Finset.univ \ P)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P _
    ring
  rw [he, p2_sumP] at hlt
  have hge : n.factorial * (numDerangements n * (2^(n*n) * (s+1)^(2*n))) ≤
      4 ^ n * ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ∏ c : Fin n × Fin n, (p2_F n s σ c + p2_F n s τ c) := by
    rw [Finset.mul_sum]
    have hc : n.factorial = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hc, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro σ _
    rw [Finset.mul_sum, ← p2_card n σ, ← smul_eq_mul, ← Finset.sum_const]
    calc ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ τ i),
          2^(n*n) * (s+1)^(2*n)
        = ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ τ i),
          4 ^ n * ∏ c : Fin n × Fin n, (p2_F n s σ c + p2_F n s τ c) := by
          apply Finset.sum_congr rfl
          intro τ hτ
          rw [Finset.mem_filter] at hτ
          rw [p2_prod n s hn σ τ hτ.2]
      _ ≤ ∑ τ : Equiv.Perm (Fin n), 4 ^ n * ∏ c : Fin n × Fin n, (p2_F n s σ c + p2_F n s τ c) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hd := (p2_der n hn).1
  have key : 2 ^ (n * n) * (n.factorial ^ 2 * (s + 1) ^ (2 * n)) ≤
      3 * (n.factorial * (numDerangements n * (2^(n*n) * (s+1)^(2*n)))) := by
    calc 2 ^ (n * n) * (n.factorial ^ 2 * (s + 1) ^ (2 * n))
        = n.factorial * (n.factorial * (2^(n*n) * (s+1)^(2*n))) := by ring
      _ ≤ n.factorial * ((3 * numDerangements n) * (2^(n*n) * (s+1)^(2*n))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)
      _ = 3 * (n.factorial * (numDerangements n * (2^(n*n) * (s+1)^(2*n)))) := by ring
  have := Nat.mul_le_mul_left 3 hge
  omega
theorem p3_bern (k : Nat) : ∀ t : Nat, (k+t+1)^k * t ≤ (k+t)^(k+1) := by
  induction k with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    have h1 := ih (t+1)
    have e1 : k + (t+1) + 1 = k + 1 + t + 1 := by ring
    have e2 : k + (t+1) = k + 1 + t := by ring
    rw [e1, e2] at h1
    have key : (k+1+t+1)^(k+1) * t * (t+1) ≤ (k+1+t)^(k+1+1) * (t+1) := by
      calc (k+1+t+1)^(k+1) * t * (t+1) = ((k+1+t+1)^k * (t+1)) * ((k+1+t+1) * t) := by ring
        _ ≤ (k+1+t)^(k+1) * ((k+1+t) * (t+1)) := by
          apply Nat.mul_le_mul h1
          nlinarith
        _ = (k+1+t)^(k+1+1) * (t+1) := by ring
    exact Nat.le_of_mul_le_mul_right key (by omega)
theorem p3_pow (k s : Nat) (hs : 2*k ≤ s) (hs1 : 1 ≤ s) : (s+1)^k ≤ 2 * s^k := by
  obtain ⟨t, rfl⟩ : ∃ t, s = k + t := ⟨s - k, by omega⟩
  have h := p3_bern k t
  have h2 : (k+t+1)^k * (k+t) ≤ 2 * (k+t)^k * (k+t) := by
    calc (k+t+1)^k * (k+t) ≤ (k+t+1)^k * (2*t) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((k+t+1)^k * t) := by ring
      _ ≤ 2 * (k+t)^(k+1) := Nat.mul_le_mul_left _ h
      _ = 2 * (k+t)^k * (k+t) := by ring
  exact Nat.le_of_mul_le_mul_right h2 (by omega)
theorem p3_fact (m : Nat) : (2*m+1) * ((m+m).factorial)^2 ≤ 16^m * (m.factorial)^4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m+1+(m+1) = (m+m+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ m]
    calc (2*(m+1)+1) * ((m+m+1+1) * ((m+m+1) * (m+m).factorial))^2
        = ((2*m+3)*(2*m+2)^2*(2*m+1)) * ((2*m+1) * ((m+m).factorial)^2) := by ring
      _ ≤ (16*(m+1)^4) * (16^m * (m.factorial)^4) := by
          apply Nat.mul_le_mul _ ih
          nlinarith [sq_nonneg (m+1)]
      _ = 16^(m+1) * ((m+1) * m.factorial)^4 := by ring
theorem p3_arith (m s : Nat) (hs : 8*m ≤ s) (hs1 : 1 ≤ s) :
    (m+1) * ((m+m).factorial^2 * (s+1)^(2*(m+m))) ≤
      2 * 4^(m+m) * (m.factorial^2 * s^(m+m)) * (m.factorial^2 * s^(m+m)) := by
  have hp := p3_pow (2*(m+m)) s (by omega) hs1
  have hf := p3_fact m
  have hf2 : (m+1) * ((m+m).factorial)^2 ≤ 16^m * (m.factorial)^4 :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hf
  have e4 : (4:Nat)^(m+m) = 16^m := by
    rw [← two_mul, pow_mul]; norm_num
  calc (m+1) * ((m+m).factorial^2 * (s+1)^(2*(m+m)))
      = ((m+1) * ((m+m).factorial)^2) * (s+1)^(2*(m+m)) := by ring
    _ ≤ (16^m * (m.factorial)^4) * (2 * s^(2*(m+m))) := Nat.mul_le_mul hf2 hp
    _ = 2 * 4^(m+m) * (m.factorial^2 * s^(m+m)) * (m.factorial^2 * s^(m+m)) := by
        rw [e4]; ring
theorem p3_Zge (n s : Nat) (P : Finset (Fin n × Fin n)) (T : Finset (Equiv.Perm (Fin n)))
    (hT : ∀ σ ∈ T, ∀ i, (i, σ i) ∈ P) : T.card * s^n ≤ Zf n s P := by
  let _ : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  unfold Zf
  calc T.card * s^n = T.sum (fun _ => s^n) := by simp
    _ = T.sum (fun σ => s ^ (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card) := by
        apply Finset.sum_congr rfl
        intro σ hσ
        rw [Finset.filter_true_of_mem (fun i _ => hT σ hσ i)]
        simp
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ T)
noncomputable def p3_f (m : Nat) (ab : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m+m)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr ab.1 ab.2)
noncomputable def p3_g (m : Nat) (ab : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m+m)) :=
  finSumFinEquiv.permCongr ((Equiv.sumCongr ab.1 ab.2).trans (Equiv.sumComm _ _))
theorem p3_f_l (m : Nat) (ab : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) (x : Fin m) :
    p3_f m ab (Fin.castAdd m x) = Fin.castAdd m (ab.1 x) := by
  simp [p3_f]
theorem p3_f_r (m : Nat) (ab : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) (x : Fin m) :
    p3_f m ab (Fin.natAdd m x) = Fin.natAdd m (ab.2 x) := by
  simp only [p3_f, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inr, finSumFinEquiv_apply_right]
theorem p3_g_l (m : Nat) (ab : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) (x : Fin m) :
    p3_g m ab (Fin.castAdd m x) = Fin.natAdd m (ab.1 x) := by
  simp [p3_g]
theorem p3_g_r (m : Nat) (ab : Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) (x : Fin m) :
    p3_g m ab (Fin.natAdd m x) = Fin.castAdd m (ab.2 x) := by
  simp only [p3_g, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]
theorem p3_f_inj (m : Nat) : Function.Injective (p3_f m) := by
  intro ab cd h
  apply Prod.ext
  · ext x
    have := congrArg (fun τ : Equiv.Perm (Fin (m+m)) => τ (Fin.castAdd m x)) h
    simp only [p3_f_l] at this
    exact congrArg Fin.val (Fin.castAdd_injective m m this)
  · ext x
    have := congrArg (fun τ : Equiv.Perm (Fin (m+m)) => τ (Fin.natAdd m x)) h
    simp only [p3_f_r] at this
    exact congrArg Fin.val (Fin.natAdd_injective m m this)
theorem p3_g_inj (m : Nat) : Function.Injective (p3_g m) := by
  intro ab cd h
  apply Prod.ext
  · ext x
    have := congrArg (fun τ : Equiv.Perm (Fin (m+m)) => τ (Fin.castAdd m x)) h
    simp only [p3_g_l] at this
    exact congrArg Fin.val (Fin.natAdd_injective m m this)
  · ext x
    have := congrArg (fun τ : Equiv.Perm (Fin (m+m)) => τ (Fin.natAdd m x)) h
    simp only [p3_g_r] at this
    exact congrArg Fin.val (Fin.castAdd_injective m m this)
def p3_P (m : Nat) : Finset (Fin (m+m) × Fin (m+m)) :=
  Finset.univ.filter (fun p => (p.1.val < m ↔ p.2.val < m))
theorem p3_card (m : Nat) (f : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) → Equiv.Perm (Fin (m+m)))
    (hf : Function.Injective f) : (Finset.univ.image f).card = m.factorial ^ 2 := by
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin]
  ring
theorem p3_ZP (m s : Nat) : m.factorial ^ 2 * s^(m+m) ≤ Zf (m+m) s (p3_P m) := by
  rw [← p3_card m (p3_f m) (p3_f_inj m)]
  apply p3_Zge
  intro σ hσ i
  obtain ⟨ab, -, rfl⟩ := Finset.mem_image.mp hσ
  induction i using Fin.addCases with
  | left x => simp [p3_P, p3_f_l]
  | right x => rw [p3_f_r]; simp [p3_P]
theorem p3_ZQ (m s : Nat) : m.factorial ^ 2 * s^(m+m) ≤ Zf (m+m) s (Finset.univ \ p3_P m) := by
  rw [← p3_card m (p3_g m) (p3_g_inj m)]
  apply p3_Zge
  intro σ hσ i
  obtain ⟨ab, -, rfl⟩ := Finset.mem_image.mp hσ
  induction i using Fin.addCases with
  | left x => simp [p3_P, p3_g_l]
  | right x => rw [p3_g_r]; simp [p3_P]
theorem part3 (n s : Nat) (hn : 2 ≤ n) (hs : 1 ≤ s) (he : n % 2 = 0) (hs4 : 4*n ≤ s) :
    ∃ P : Finset (Fin n × Fin n),
      (n/2+1) * (n.factorial ^ 2 * (s+1)^(2*n)) ≤ 2 * 4^n * Zf n s P * Zf n s (Finset.univ \ P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + m := ⟨n/2, by omega⟩
  refine ⟨p3_P m, ?_⟩
  rw [show (m+m)/2 = m by omega]
  calc (m+1) * ((m+m).factorial ^ 2 * (s+1)^(2*(m+m)))
      ≤ 2 * 4^(m+m) * (m.factorial^2 * s^(m+m)) * (m.factorial^2 * s^(m+m)) :=
        p3_arith m s (by omega) hs
    _ ≤ 2 * 4^(m+m) * Zf (m+m) s (p3_P m) * Zf (m+m) s (Finset.univ \ p3_P m) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (p3_ZP m s)) (p3_ZQ m s)
end PEqualNP.Outside.L_pcx_494
theorem PEqualNP.Outside.L_pcx_494 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n s : Nat, 2 ≤ n → 1 ≤ s →
  let V := Fin n
  let Z := fun (P : Finset (V × V)) =>
    (Finset.univ : Finset (Equiv.Perm V)).sum (fun σ =>
      s ^ (Finset.univ.filter (fun i : V => (i, σ i) ∈ P)).card)
  let base := n.factorial ^ 2 * (s+1)^(2*n)
  (∀ P : Finset (V × V),
    4^n * Z P * Z (Finset.univ \ P) ≤ 6561*n * base) ∧
  (∃ P : Finset (V × V),
    base ≤ 3 * 4^n * Z P * Z (Finset.univ \ P)) ∧
  (n % 2 = 0 → 4*n ≤ s → ∃ P : Finset (V × V),
    (n/2+1)*base ≤ 2 * 4^n * Z P * Z (Finset.univ \ P))
 := by
  intro n s hn hs
  refine ⟨fun P => ?_, ?_, fun he hs4 => ?_⟩
  · convert PEqualNP.Outside.L_pcx_494.part1 n s hn hs P
  · obtain ⟨P, hP⟩ := PEqualNP.Outside.L_pcx_494.part2 n s hn hs
    exact ⟨P, by convert hP⟩
  · obtain ⟨P, hP⟩ := PEqualNP.Outside.L_pcx_494.part3 n s hn hs he hs4
    exact ⟨P, by convert hP⟩
