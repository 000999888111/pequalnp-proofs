import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2376_aux

private theorem big_M {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (hg : ∀ i ∈ s, 0 < g i) :
    ∃ M : ℤ, 0 < M ∧ ∀ i ∈ s, f i < M * g i := by
  refine ⟨1 + ∑ i ∈ s, |f i|, ?_, ?_⟩
  · have : 0 ≤ ∑ i ∈ s, |f i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    omega
  · intro i hi
    have h1 : |f i| ≤ ∑ i ∈ s, |f i| :=
      Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) hi
    have h2 := hg i hi
    have h3 : f i ≤ |f i| := le_abs_self _
    nlinarith [mul_nonneg (sub_nonneg.2 h1) h2.le,
      mul_nonneg (abs_nonneg (f i)) (by omega : (0:ℤ) ≤ g i - 1)]

private theorem dot_self_pos {n : ℕ} (v : Fin n → ℤ) (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  by_contra hneg
  apply hv
  have h0 : v ⬝ᵥ v = 0 :=
    le_antisymm (not_lt.1 hneg) (Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  exact dotProduct_self_eq_zero.1 h0

private theorem gordan {n : ℕ} {ι : Type*} (s : Finset ι) :
    ∀ v : ι → Fin n → ℤ,
      (¬ ∃ w : ι → ℤ, (∀ i ∈ s, 0 ≤ w i) ∧ (∃ i ∈ s, 0 < w i) ∧ ∑ i ∈ s, w i • v i = 0) →
      ∃ a : Fin n → ℤ, ∀ i ∈ s, a ⬝ᵥ v i < 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro v _; exact ⟨0, by simp⟩
  | insert p s hp ih =>
    intro v hv
    have hv1 : ¬ ∃ w : ι → ℤ, (∀ i ∈ s, 0 ≤ w i) ∧ (∃ i ∈ s, 0 < w i) ∧
        ∑ i ∈ s, w i • v i = 0 := by
      rintro ⟨w, hw0, ⟨i0, hi0, hpos⟩, hsum⟩
      apply hv
      refine ⟨fun i => if i = p then 0 else w i, ?_, ⟨i0, Finset.mem_insert_of_mem hi0, ?_⟩, ?_⟩
      · intro i hi
        by_cases h : i = p
        · simp [h]
        · simp only [if_neg h]; exact hw0 i ((Finset.mem_insert.1 hi).resolve_left h)
      · have : i0 ≠ p := fun h => hp (h ▸ hi0)
        simp only [if_neg this]; exact hpos
      · rw [Finset.sum_insert hp]
        simp only [if_true, zero_smul, zero_add]
        rw [← hsum]
        apply Finset.sum_congr rfl
        intro i hi
        have : i ≠ p := fun h => hp (h ▸ hi)
        simp only [if_neg this]
    obtain ⟨a, ha⟩ := ih v hv1
    by_cases hap : a ⬝ᵥ v p < 0
    · refine ⟨a, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with h | h
      · rw [h]; exact hap
      · exact ha i h
    · have hap' : 0 ≤ a ⬝ᵥ v p := not_lt.1 hap
      have hu : ¬ ∃ w : ι → ℤ, (∀ i ∈ s, 0 ≤ w i) ∧ (∃ i ∈ s, 0 < w i) ∧
          ∑ i ∈ s, w i • ((a ⬝ᵥ v p) • v i - (a ⬝ᵥ v i) • v p) = 0 := by
        rintro ⟨w, hw0, ⟨i0, hi0, hpos⟩, hsum⟩
        apply hv
        refine ⟨fun i => if i = p then ∑ k ∈ s, w k * (-(a ⬝ᵥ v k)) else w i * (a ⬝ᵥ v p), ?_,
          ⟨p, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
        · intro i hi
          by_cases h : i = p
          · simp only [if_pos h]
            exact Finset.sum_nonneg (fun k hk => mul_nonneg (hw0 k hk)
              (by have := ha k hk; omega))
          · simp only [if_neg h]
            exact mul_nonneg (hw0 i ((Finset.mem_insert.1 hi).resolve_left h)) hap'
        · simp only [if_true]
          apply Finset.sum_pos' (fun k hk => mul_nonneg (hw0 k hk)
              (by have := ha k hk; omega))
          exact ⟨i0, hi0, mul_pos hpos (by have := ha i0 hi0; omega)⟩
        · rw [Finset.sum_insert hp]
          simp only [if_true]
          have e : ∑ i ∈ s, (if i = p then ∑ k ∈ s, w k * (-(a ⬝ᵥ v k))
              else w i * (a ⬝ᵥ v p)) • v i = ∑ i ∈ s, (w i * (a ⬝ᵥ v p)) • v i := by
            apply Finset.sum_congr rfl
            intro i hi
            have : i ≠ p := fun h => hp (h ▸ hi)
            simp only [if_neg this]
          rw [e, Finset.sum_smul, ← Finset.sum_add_distrib, ← hsum]
          apply Finset.sum_congr rfl
          intro i hi
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
      obtain ⟨c, hc⟩ := ih _ hu
      have hd : ∀ i ∈ s, ((a ⬝ᵥ v p) • c - (c ⬝ᵥ v p) • a) ⬝ᵥ v i < 0 := by
        intro i hi
        have := hc i hi
        simp only [dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_dotProduct,
          smul_eq_mul] at this ⊢
        linarith
      have hdp : ((a ⬝ᵥ v p) • c - (c ⬝ᵥ v p) • a) ⬝ᵥ v p = 0 := by
        simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
        ring
      have hvp : 0 < v p ⬝ᵥ v p := by
        apply dot_self_pos
        intro hz
        apply hv
        refine ⟨fun i => if i = p then 1 else 0, ?_, ⟨p, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
        · intro i _; dsimp only; split_ifs <;> simp
        · simp
        · rw [Finset.sum_insert hp]
          simp only [if_true, hz, smul_zero, zero_add]
          apply Finset.sum_eq_zero
          intro i hi
          have : i ≠ p := fun h => hp (h ▸ hi)
          simp only [if_neg this, zero_smul]
      obtain ⟨M, hM, hMs⟩ := big_M s (fun i => -(v p ⬝ᵥ v i))
        (fun i => -(((a ⬝ᵥ v p) • c - (c ⬝ᵥ v p) • a) ⬝ᵥ v i))
        (fun i hi => by have := hd i hi; omega)
      refine ⟨M • ((a ⬝ᵥ v p) • c - (c ⬝ᵥ v p) • a) - v p, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with h | h
      · rw [h, sub_dotProduct, smul_dotProduct, hdp]
        simp only [smul_eq_mul, mul_zero, zero_sub]
        omega
      · have := hMs i h
        rw [sub_dotProduct, smul_dotProduct]
        simp only [smul_eq_mul]
        simp only [mul_neg] at this
        linarith

private def Hull {n : ℕ} (A : Finset (Fin n → ℤ)) (y : Fin n → ℤ) : Prop :=
  ∃ w : (Fin n → ℤ) → ℚ, (∀ x ∈ A, 0 ≤ w x) ∧ (∑ x ∈ A, w x) = 1 ∧
    ∀ j, (y j : ℚ) = ∑ x ∈ A, w x * (x j : ℚ)

private def D {n : ℕ} (A : Finset (Fin n → ℤ)) (y : Fin n → ℤ) : Prop :=
  ∀ a : Fin n → ℤ, ∃ x ∈ A, a ⬝ᵥ y ≤ a ⬝ᵥ x

private theorem hull_D {n : ℕ} {A : Finset (Fin n → ℤ)} {y : Fin n → ℤ} (h : Hull A y) :
    D A y := by
  obtain ⟨w, hw0, hw1, hwy⟩ := h
  intro a
  by_contra hno
  push_neg at hno
  have key : ((a ⬝ᵥ y : ℤ) : ℚ) = ∑ x ∈ A, w x * ((a ⬝ᵥ x : ℤ) : ℚ) := by
    have e1 : ((a ⬝ᵥ y : ℤ) : ℚ) = ∑ j, (a j : ℚ) * ∑ x ∈ A, w x * (x j : ℚ) := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl (fun j _ => by rw [hwy j])
    rw [e1]
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro j _
    ring
  have h2 : ∑ x ∈ A, w x * ((a ⬝ᵥ x : ℤ) : ℚ) ≤ ∑ x ∈ A, w x * (((a ⬝ᵥ y : ℤ) : ℚ) - 1) := by
    apply Finset.sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (hw0 x hx)
    have := hno x hx
    have h3 : a ⬝ᵥ x ≤ a ⬝ᵥ y - 1 := by omega
    exact_mod_cast h3
  rw [← Finset.sum_mul, hw1, one_mul] at h2
  linarith

private theorem D_hull {n : ℕ} {A : Finset (Fin n → ℤ)} {y : Fin n → ℤ} (h : D A y) :
    Hull A y := by
  by_contra hno
  have hg : ¬ ∃ w : (Fin n → ℤ) → ℤ, (∀ x ∈ A, 0 ≤ w x) ∧ (∃ x ∈ A, 0 < w x) ∧
      ∑ x ∈ A, w x • (x - y) = 0 := by
    rintro ⟨w, hw0, ⟨x0, hx0, hpos⟩, hsum⟩
    apply hno
    have hW : 0 < ∑ x ∈ A, w x := Finset.sum_pos' hw0 ⟨x0, hx0, hpos⟩
    have hWq : (0:ℚ) < ((∑ x ∈ A, w x : ℤ) : ℚ) := by exact_mod_cast hW
    have hWc : ((∑ x ∈ A, w x : ℤ) : ℚ) = ∑ x ∈ A, (w x : ℚ) := by push_cast; rfl
    refine ⟨fun x => (w x : ℚ) / ((∑ x ∈ A, w x : ℤ) : ℚ), ?_, ?_, ?_⟩
    · intro x hx
      exact div_nonneg (by exact_mod_cast hw0 x hx) hWq.le
    · rw [← Finset.sum_div, ← hWc]
      exact div_self hWq.ne'
    · intro j
      have hj : ∑ x ∈ A, w x * (x j - y j) = 0 := by
        have := congrFun hsum j
        simpa [Finset.sum_apply] using this
      have hj' : (∑ x ∈ A, (w x : ℚ) * (x j : ℚ)) = ((∑ x ∈ A, w x : ℤ) : ℚ) * (y j : ℚ) := by
        have h1 : ((∑ x ∈ A, w x * (x j - y j) : ℤ) : ℚ) = 0 := by rw [hj]; simp
        push_cast at h1
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
        rw [hWc]
        linarith
      simp only [div_mul_eq_mul_div]
      rw [← Finset.sum_div, hj']
      field_simp
  obtain ⟨a, ha⟩ := gordan A (fun x => x - y) hg
  obtain ⟨x, hx, hle⟩ := h a
  have := ha x hx
  simp only [dotProduct_sub] at this
  omega

private theorem hull_iff {n : ℕ} {A : Finset (Fin n → ℤ)} {y : Fin n → ℤ} :
    Hull A y ↔ D A y := ⟨hull_D, D_hull⟩

private theorem D_self {n : ℕ} {A : Finset (Fin n → ℤ)} {y : Fin n → ℤ} (h : y ∈ A) :
    D A y := fun _ => ⟨y, h, le_rfl⟩

private theorem D_mono {n : ℕ} {A B : Finset (Fin n → ℤ)} {y : Fin n → ℤ} (hAB : A ⊆ B)
    (h : D A y) : D B y := fun a => by
  obtain ⟨x, hx, hle⟩ := h a
  exact ⟨x, hAB hx, hle⟩

private theorem D_trans {n : ℕ} {A B : Finset (Fin n → ℤ)} {z : Fin n → ℤ}
    (hB : ∀ b ∈ B, D A b) (h : D B z) : D A z := fun a => by
  obtain ⟨b, hb, hle⟩ := h a
  obtain ⟨x, hx, hle'⟩ := hB b hb a
  exact ⟨x, hx, le_trans hle hle'⟩

private theorem D_AE {n : ℕ} {d : DecidableEq (Fin n → ℤ)} (S : Finset (Fin n → ℤ))
    (y z : Fin n → ℤ) (hne : y ≠ z) (h1 : D (insert y S) z) (h2 : D (insert z S) y) :
    D S z := by
  by_contra h
  unfold D at h
  push_neg at h
  obtain ⟨a, ha⟩ := h
  have hzy : a ⬝ᵥ z ≤ a ⬝ᵥ y := by
    obtain ⟨x, hx, hle⟩ := h1 a
    rcases Finset.mem_insert.1 hx with hxy | hxS
    · rw [hxy] at hle; exact hle
    · have := ha x hxS; omega
  have hc : 0 < (y - z) ⬝ᵥ (y - z) := dot_self_pos _ (sub_ne_zero.2 hne)
  rw [dotProduct_sub] at hc
  obtain ⟨M, hM, hMs⟩ := big_M S (fun x => (y - z) ⬝ᵥ x - (y - z) ⬝ᵥ z)
    (fun x => a ⬝ᵥ z - a ⬝ᵥ x) (fun x hx => by have := ha x hx; omega)
  obtain ⟨x, hx, hle⟩ := h2 (M • a + (y - z))
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hle
  have hnn := mul_nonneg hM.le (sub_nonneg.2 hzy)
  rcases Finset.mem_insert.1 hx with hxz | hxS
  · rw [hxz] at hle
    nlinarith
  · have := hMs x hxS
    nlinarith

private theorem ext_gen {n : ℕ} {d : DecidableEq (Fin n → ℤ)} :
    ∀ (k : ℕ) (X : Finset (Fin n → ℤ)), X.card = k → ∀ E : Finset (Fin n → ℤ),
      (∀ y ∈ X, ¬ D (X.erase y) y → y ∈ E) → ∀ x ∈ X, D E x := by
  intro k
  induction k with
  | zero =>
    intro X hX E _ x hx
    rw [Finset.card_eq_zero.1 hX] at hx
    exact absurd hx (Finset.notMem_empty x)
  | succ k ih =>
    intro X hX E hE x hx
    by_cases h : ∃ y ∈ X, D (X.erase y) y
    · obtain ⟨y, hyX, hy⟩ := h
      have hcard : (X.erase y).card = k := by rw [Finset.card_erase_of_mem hyX, hX]; rfl
      have hIH := ih (X.erase y) hcard E (by
        intro e he hne
        have heX := Finset.mem_of_mem_erase he
        have hey : e ≠ y := Finset.ne_of_mem_erase he
        apply hE e heX
        intro hD
        apply hne
        apply D_AE (d := d) ((X.erase y).erase e) y e (Ne.symm hey)
        · apply D_mono _ hD
          intro t ht
          obtain ⟨hte, htX⟩ := Finset.mem_erase.1 ht
          by_cases hty : t = y
          · rw [hty]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_erase.2 ⟨hte, Finset.mem_erase.2 ⟨hty, htX⟩⟩)
        · apply D_mono _ hy
          intro t ht
          by_cases hte : t = e
          · rw [hte]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hte, ht⟩))
      by_cases hxy : x = y
      · rw [hxy]; exact D_trans hIH hy
      · exact hIH x (Finset.mem_erase.2 ⟨hxy, hx⟩)
    · push_neg at h
      exact D_self (hE x hx (h x hx))


private def Model (n : ℕ) (accept : (Fin n → ℤ) → Prop) : Prop :=
  ∃ (m : Fin n → ℕ) (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
      (src dst : (i : Fin n) → Fin (m i) → Fin N) (shift : (i : Fin n) → Fin (m i) → ℤ),
      (∀ label, 0 < m label) ∧ ∀ z, accept z ↔ ∃ H : Fin N → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)

private theorem closure {n : ℕ} {accept : (Fin n → ℤ) → Prop} (hm : Model n accept)
    (A : Finset (Fin n → ℤ)) (hA : ∀ x ∈ A, accept x) (y : Fin n → ℤ) (hy : Hull A y) :
    accept y := by
  obtain ⟨m, N, bound, src, dst, shift, hm0, hacc⟩ := hm
  obtain ⟨w, hw0, hw1, hwy⟩ := hy
  have hch : ∀ x : Fin n → ℤ, ∃ H : Fin N → ℤ, x ∈ A →
      ((∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i j, x i = shift i j + H (dst i j) - H (src i j)) := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨H, hH⟩ := (hacc x).1 (hA x hx)
      exact ⟨H, fun _ => hH⟩
    · exact ⟨fun _ => 0, fun h => absurd h hx⟩
  choose G hG using hch
  rw [hacc]
  have hdiff : ∀ u v : Fin N, (∑ x ∈ A, w x * (G x v : ℚ)) - (∑ x ∈ A, w x * (G x u : ℚ))
      = ∑ x ∈ A, w x * ((G x v : ℚ) - (G x u : ℚ)) := by
    intro u v
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  refine ⟨fun v => ⌊∑ x ∈ A, w x * (G x v : ℚ)⌋, ?_, ?_⟩
  · intro u v c hc
    have h0 : (∑ x ∈ A, w x * (G x v : ℚ)) - (∑ x ∈ A, w x * (G x u : ℚ)) ≤ (c : ℚ) := by
      rw [hdiff]
      calc ∑ x ∈ A, w x * ((G x v : ℚ) - (G x u : ℚ)) ≤ ∑ x ∈ A, w x * (c : ℚ) := by
            apply Finset.sum_le_sum
            intro x hx
            apply mul_le_mul_of_nonneg_left _ (hw0 x hx)
            have := (hG x hx).1 u v c hc
            exact_mod_cast this
        _ = (c : ℚ) := by rw [← Finset.sum_mul, hw1, one_mul]
    have h1 : (∑ x ∈ A, w x * (G x v : ℚ)) ≤ (∑ x ∈ A, w x * (G x u : ℚ)) + (c : ℚ) := by
      linarith
    have h2 := Int.floor_mono h1
    rw [Int.floor_add_intCast] at h2
    show ⌊∑ x ∈ A, w x * (G x v : ℚ)⌋ - ⌊∑ x ∈ A, w x * (G x u : ℚ)⌋ ≤ c
    omega
  · intro i j
    have h0 : (∑ x ∈ A, w x * (G x (dst i j) : ℚ)) - (∑ x ∈ A, w x * (G x (src i j) : ℚ))
        = ((y i - shift i j : ℤ) : ℚ) := by
      rw [hdiff]
      have e1 : ∑ x ∈ A, w x * ((G x (dst i j) : ℚ) - (G x (src i j) : ℚ))
          = ∑ x ∈ A, (w x * (x i : ℚ) - w x * (shift i j : ℚ)) := by
        apply Finset.sum_congr rfl
        intro x hx
        have := (hG x hx).2 i j
        rw [this]
        push_cast
        ring
      rw [e1, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, ← hwy i]
      push_cast
      ring
    have h1 : (∑ x ∈ A, w x * (G x (dst i j) : ℚ))
        = (∑ x ∈ A, w x * (G x (src i j) : ℚ)) + ((y i - shift i j : ℤ) : ℚ) := by
      linarith
    show y i = shift i j + ⌊∑ x ∈ A, w x * (G x (dst i j) : ℚ)⌋
      - ⌊∑ x ∈ A, w x * (G x (src i j) : ℚ)⌋
    rw [h1, Int.floor_add_intCast]
    omega

private theorem transport {n : ℕ} (accept : (Fin n → ℤ) → Prop)
    (W : Type) [Fintype W] (C : Fin n → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (bound : W → W → Option ℤ) (src dst : (i : Fin n) → C i → W)
    (shift : (i : Fin n) → C i → ℤ)
    (h : ∀ z, accept z ↔ ∃ H : W → ℤ, (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
      ∀ i j, z i = shift i j + H (dst i j) - H (src i j)) :
    Model n accept := by
  classical
  refine ⟨fun i => Fintype.card (C i), Fintype.card W,
    fun u v => bound ((Fintype.equivFin W).symm u) ((Fintype.equivFin W).symm v),
    fun i j => (Fintype.equivFin W) (src i ((Fintype.equivFin (C i)).symm j)),
    fun i j => (Fintype.equivFin W) (dst i ((Fintype.equivFin (C i)).symm j)),
    fun i j => shift i ((Fintype.equivFin (C i)).symm j), fun i => Fintype.card_pos, ?_⟩
  intro z
  rw [h z]
  constructor
  · rintro ⟨H, hb, he⟩
    refine ⟨fun v => H ((Fintype.equivFin W).symm v), fun u v c hc => hb _ _ c hc,
      fun i j => ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact he i _
  · rintro ⟨H, hb, he⟩
    refine ⟨fun v => H ((Fintype.equivFin W) v),
      fun u v c hc => hb ((Fintype.equivFin W) u) ((Fintype.equivFin W) v) c
        (by simpa using hc), fun i j => ?_⟩
    have := he i ((Fintype.equivFin (C i)) j)
    simpa using this

private def off {n : ℕ} (α : Fin n → ℤ) (t : ℕ) : ℕ :=
  ∑ i : Fin n, if i.val < t then (α i).natAbs else 0

private theorem sum_lt_succ {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) (t : ℕ)
    (ht : t < n) :
    (∑ i : Fin n, if i.val < t + 1 then f i else 0)
      = (∑ i : Fin n, if i.val < t then f i else 0) + f ⟨t, ht⟩ := by
  have e : f ⟨t, ht⟩ = ∑ i : Fin n, if i = ⟨t, ht⟩ then f i else 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h1 : i.val < t
  · have h2 : i ≠ ⟨t, ht⟩ := by
      intro h; rw [h] at h1; simp at h1
    simp [h1, h2, Nat.lt_succ_of_lt h1]
  · by_cases h2 : i = ⟨t, ht⟩
    · subst h2; simp
    · have h3 : ¬ i.val < t + 1 := by
        intro h; apply h2; apply Fin.ext; simp only; omega
      simp [h1, h2, h3]

private theorem off_zero {n : ℕ} (α : Fin n → ℤ) : off α 0 = 0 := by simp [off]

private theorem off_succ {n : ℕ} (α : Fin n → ℤ) (t : ℕ) (ht : t < n) :
    off α (t + 1) = off α t + (α ⟨t, ht⟩).natAbs :=
  sum_lt_succ (fun i => (α i).natAbs) t ht

private theorem off_le {n : ℕ} (α : Fin n → ℤ) {t t' : ℕ} (h : t ≤ t') :
    off α t ≤ off α t' := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h1 : i.val < t
  · have h2 : i.val < t' := by omega
    simp [h1, h2]
  · simp [h1]

private theorem off_fin {n : ℕ} (α : Fin n → ℤ) (i : Fin n) {t : ℕ} (h : i.val < t) :
    off α i.val + (α i).natAbs ≤ off α t := by
  have h1 := off_succ α i.val i.isLt
  have h2 := off_le α (show i.val + 1 ≤ t by omega)
  simp only [Fin.eta] at h1
  omega

private def Pf {n : ℕ} (α : Fin n → ℤ) (z : Fin n → ℤ) (p : ℕ) : ℤ :=
  ∑ i : Fin n, (if 0 ≤ α i then 1 else -1) * z i
    * ((min (α i).natAbs (p - off α i.val) : ℕ) : ℤ)

private theorem Pf_zero {n : ℕ} (α z : Fin n → ℤ) : Pf α z 0 = 0 := by simp [Pf]

private theorem sgn_abs (x y : ℤ) : (if 0 ≤ x then 1 else -1) * y * ((x.natAbs : ℕ) : ℤ) = x * y := by
  split_ifs with h
  · have e : ((x.natAbs : ℕ) : ℤ) = x := by omega
    rw [e]; ring
  · have e : ((x.natAbs : ℕ) : ℤ) = -x := by omega
    rw [e]; ring

private theorem Pf_top {n : ℕ} (α z : Fin n → ℤ) : Pf α z (off α n) = α ⬝ᵥ z := by
  unfold Pf dotProduct
  apply Finset.sum_congr rfl
  intro i _
  have h := off_fin α i i.isLt
  have e : min (α i).natAbs (off α n - off α i.val) = (α i).natAbs := by omega
  rw [e]
  exact sgn_abs _ _

private theorem Pf_step {n : ℕ} (α z : Fin n → ℤ) (i : Fin n) (r : ℕ)
    (hr : r < (α i).natAbs) :
    Pf α z (off α i.val + r + 1) - Pf α z (off α i.val + r)
      = (if 0 ≤ α i then 1 else -1) * z i := by
  unfold Pf
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · have e1 : min (α i).natAbs (off α i.val + r + 1 - off α i.val)
        = min (α i).natAbs (off α i.val + r - off α i.val) + 1 := by omega
    rw [e1]
    push_cast
    ring
  · intro j _ hji
    rcases Nat.lt_or_ge j.val i.val with h | h
    · have h1 := off_fin α j h
      have e1 : min (α j).natAbs (off α i.val + r + 1 - off α j.val) = (α j).natAbs := by omega
      have e2 : min (α j).natAbs (off α i.val + r - off α j.val) = (α j).natAbs := by omega
      rw [e1, e2]; ring
    · have h' : i.val < j.val := by
        rcases Nat.lt_or_ge i.val j.val with h2 | h2
        · exact h2
        · exact absurd (Fin.ext (by omega)) hji
      have h1 := off_fin α i h'
      have e1 : min (α j).natAbs (off α i.val + r + 1 - off α j.val) = 0 := by omega
      have e2 : min (α j).natAbs (off α i.val + r - off α j.val) = 0 := by omega
      rw [e1, e2]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem walk_sum {n : ℕ} (α z : Fin n → ℤ) (h : ℕ → ℤ)
    (hstep : ∀ i : Fin n, ∀ r, r < (α i).natAbs →
      h (off α i.val + r + 1) - h (off α i.val + r) = (if 0 ≤ α i then 1 else -1) * z i) :
    h (off α n) - h 0 = α ⬝ᵥ z := by
  have sc : ∀ i : Fin n, ∀ r, r ≤ (α i).natAbs →
      h (off α i.val + r) - h (off α i.val) = (if 0 ≤ α i then 1 else -1) * z i * (r : ℤ) := by
    intro i r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have h2 := hstep i r (by omega)
      rw [← add_assoc]
      push_cast
      linarith
  have main : ∀ t, t ≤ n → h (off α t) - h 0 = ∑ i : Fin n, if i.val < t then α i * z i else 0 := by
    intro t
    induction t with
    | zero => intro _; simp [off_zero]
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := sc ⟨t, by omega⟩ _ le_rfl
      rw [sgn_abs] at h2
      rw [sum_lt_succ (fun i => α i * z i) t (by omega), off_succ α t (by omega)]
      simp only at h2
      linarith
  have := main n le_rfl
  rw [this]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]


private abbrev Wt (κ : Type) (n L : ℕ) : Type := (κ × Fin (L + 1)) ⊕ (Fin n × Bool)

private abbrev Ct {n : ℕ} {κ : Type} (a : κ → Fin n → ℤ) (i : Fin n) : Type :=
  Option (Σ k : κ, Fin (a k i).natAbs)

private def Pn {κ : Type} {n : ℕ} (L : ℕ) (k : κ) (p : ℕ) : Wt κ n L :=
  Sum.inl (k, ⟨p % (L + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

private def bnd {κ : Type} [DecidableEq κ] {n : ℕ} (L : ℕ) (a : κ → Fin n → ℤ) (b : κ → ℤ) :
    Wt κ n L → Wt κ n L → Option ℤ
  | Sum.inl (k, p), Sum.inl (k', p') =>
      if k = k' ∧ p.val = 0 ∧ p'.val = off (a k) n then some (b k) else none
  | _, _ => none

private def srcf {κ : Type} {n : ℕ} (L : ℕ) (a : κ → Fin n → ℤ) (i : Fin n) :
    Ct a i → Wt κ n L
  | none => Sum.inr (i, false)
  | some ⟨k, r⟩ =>
      if 0 ≤ a k i then Pn L k (off (a k) i.val + r.val)
      else Pn L k (off (a k) i.val + r.val + 1)

private def dstf {κ : Type} {n : ℕ} (L : ℕ) (a : κ → Fin n → ℤ) (i : Fin n) :
    Ct a i → Wt κ n L
  | none => Sum.inr (i, true)
  | some ⟨k, r⟩ =>
      if 0 ≤ a k i then Pn L k (off (a k) i.val + r.val + 1)
      else Pn L k (off (a k) i.val + r.val)

private def wit {κ : Type} {n : ℕ} (L : ℕ) (a : κ → Fin n → ℤ) (z : Fin n → ℤ) :
    Wt κ n L → ℤ
  | Sum.inl (k, p) => Pf (a k) z p.val
  | Sum.inr (i, bb) => if bb then z i else 0

private theorem wit_Pn {κ : Type} {n : ℕ} (L : ℕ) (a : κ → Fin n → ℤ) (z : Fin n → ℤ) (k : κ)
    (p : ℕ) (hp : p ≤ L) : wit L a z (Pn L k p) = Pf (a k) z p := by
  simp only [wit, Pn]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem bnd_spec {κ : Type} [DecidableEq κ] {n : ℕ} (L : ℕ) (a : κ → Fin n → ℤ)
    (b : κ → ℤ) (u v : Wt κ n L) (c : ℤ) (h : bnd L a b u v = some c) :
    ∃ k, u = Pn L k 0 ∧ v = Pn L k (off (a k) n) ∧ c = b k := by
  rcases u with ⟨k, p⟩ | u <;> rcases v with ⟨k', p'⟩ | v
  · simp only [bnd] at h
    split_ifs at h with hc
    obtain ⟨hk, h0, h1⟩ := hc
    subst hk
    refine ⟨k, ?_, ?_, ?_⟩
    · have hp : p = ⟨0 % (L + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := Fin.ext (by simp [h0])
      rw [hp]; rfl
    · have hp : p' = ⟨off (a k) n % (L + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
        apply Fin.ext
        have := p'.isLt
        simp only
        rw [Nat.mod_eq_of_lt (by omega)]
        exact h1
      rw [hp]; rfl
    · exact (Option.some.inj h).symm
  · simp [bnd] at h
  · simp [bnd] at h
  · simp [bnd] at h

private theorem bnd_top {κ : Type} [DecidableEq κ] {n : ℕ} (L : ℕ) (a : κ → Fin n → ℤ)
    (b : κ → ℤ) (k : κ) (hL : off (a k) n ≤ L) :
    bnd L a b (Pn L k 0) (Pn L k (off (a k) n)) = some (b k) := by
  show (if k = k ∧ (0 % (L + 1)) = 0 ∧ (off (a k) n % (L + 1)) = off (a k) n
    then some (b k) else none) = some (b k)
  rw [if_pos ⟨rfl, Nat.zero_mod _, Nat.mod_eq_of_lt (by omega)⟩]

private theorem ineq_model {n : ℕ} (κ : Type) [Fintype κ] [DecidableEq κ]
    (a : κ → Fin n → ℤ) (b : κ → ℤ) :
    Model n (fun z => ∀ k, a k ⬝ᵥ z ≤ b k) := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ k, off (a k) n ≤ L :=
    ⟨∑ k, off (a k) n, fun k => Finset.single_le_sum (f := fun k => off (a k) n)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)⟩
  apply transport _ (Wt κ n L) (Ct a) (bnd L a b) (srcf L a) (dstf L a) (fun _ _ => 0)
  intro z
  constructor
  · intro hz
    refine ⟨wit L a z, ?_, ?_⟩
    · intro u v c hc
      obtain ⟨k, hu, hv, hcb⟩ := bnd_spec L a b u v c hc
      rw [hu, hv, hcb, wit_Pn L a z k _ (hL k), wit_Pn L a z k 0 (Nat.zero_le _), Pf_zero,
        Pf_top]
      have := hz k
      omega
    · intro i c
      rcases c with _ | ⟨k, r⟩
      · simp [srcf, dstf, wit]
      · have hr := r.isLt
        have hb : off (a k) i.val + (a k i).natAbs ≤ L :=
          le_trans (off_fin (a k) i i.isLt) (hL k)
        have e1 := wit_Pn L a z k (off (a k) i.val + r.val) (by omega)
        have e2 := wit_Pn L a z k (off (a k) i.val + r.val + 1) (by omega)
        have st := Pf_step (a k) z i r.val hr
        by_cases hs : 0 ≤ a k i
        · simp only [srcf, dstf, if_pos hs, e1, e2]
          rw [if_pos hs] at st
          omega
        · simp only [srcf, dstf, if_neg hs, e1, e2]
          rw [if_neg hs] at st
          omega
  · rintro ⟨H, hb, he⟩ k
    have h1 := hb _ _ _ (bnd_top L a b k (hL k))
    have h2 := walk_sum (a k) z (fun p => H (Pn L k p)) (by
      intro i r hr
      have := he i (some ⟨k, ⟨r, hr⟩⟩)
      by_cases hs : 0 ≤ a k i
      · simp only [srcf, dstf, if_pos hs] at this
        rw [if_pos hs]
        show H (Pn L k (off (a k) i.val + r + 1)) - H (Pn L k (off (a k) i.val + r)) = 1 * z i
        omega
      · simp only [srcf, dstf, if_neg hs] at this
        rw [if_neg hs]
        show H (Pn L k (off (a k) i.val + r + 1)) - H (Pn L k (off (a k) i.val + r)) = -1 * z i
        omega)
    omega

private theorem build {n : ℕ} (A U : Finset (Fin n → ℤ)) :
    ∃ accept, Model n accept ∧ (∀ x ∈ A, accept x) ∧ ∀ u ∈ U, accept u → D A u := by
  classical
  have hch : ∀ u : Fin n → ℤ, ∃ a : Fin n → ℤ, ∃ b : ℤ,
      (∀ x ∈ A, a ⬝ᵥ x ≤ b) ∧ (¬ D A u → b < a ⬝ᵥ u) := by
    intro u
    by_cases h : D A u
    · exact ⟨0, 0, fun x _ => by simp, fun h' => absurd h h'⟩
    · have h' := h
      unfold D at h'
      push_neg at h'
      obtain ⟨a, ha⟩ := h'
      exact ⟨a, a ⬝ᵥ u - 1, fun x hx => by have := ha x hx; omega, fun _ => by omega⟩
  choose a b hab using hch
  refine ⟨_, ineq_model (↥U) (fun k => a k.val) (fun k => b k.val), ?_, ?_⟩
  · intro x hx k
    exact (hab k.val).1 x hx
  · intro u hu hacc
    by_contra h
    have h1 := (hab u).2 h
    have h2 := hacc ⟨u, hu⟩
    simp only at h2
    omega

private theorem main {n : ℕ} {d : DecidableEq (Fin n → ℤ)} (U X Q : Finset (Fin n → ℤ))
    (hXU : X ⊆ U) (hQU : Q ⊆ U) (hconv : ∀ y ∈ U, Hull X y → y ∈ X) :
    (∀ accept, Model n accept → (∀ y ∈ Q, accept y ↔ y ∈ X) → ∀ y ∈ U, accept y ↔ y ∈ X) ↔
      ∀ y ∈ U, ((y ∈ X ∧ ¬ Hull (X.erase y) y) ∨
        (y ∈ U ∧ y ∉ X ∧ ∀ z ∈ U, Hull (insert y X) z → z ∈ X ∨ z = y)) → y ∈ Q := by
  simp only [hull_iff] at hconv ⊢
  constructor
  · intro hall y hyU hnec
    by_contra hyQ
    rcases hnec with ⟨hyX, hext⟩ | ⟨_, hyX, hmin⟩
    · obtain ⟨accept, hm, hA, hU⟩ := build (X.erase y) U
      have := hall accept hm (by
        intro q hq
        constructor
        · intro hacc
          exact hconv q (hQU hq) (D_mono (Finset.erase_subset _ _) (hU q (hQU hq) hacc))
        · intro hqX
          exact hA q (Finset.mem_erase.2 ⟨fun h => hyQ (h ▸ hq), hqX⟩)) y hyU
      exact hext (hU y hyU (this.2 hyX))
    · obtain ⟨accept, hm, hA, hU⟩ := build (insert y X) U
      have := hall accept hm (by
        intro q hq
        constructor
        · intro hacc
          rcases hmin q (hQU hq) (hU q (hQU hq) hacc) with h | h
          · exact h
          · exact absurd (h ▸ hq) hyQ
        · intro hqX
          exact hA q (Finset.mem_insert_of_mem hqX)) y hyU
      exact hyX (this.1 (hA y (Finset.mem_insert_self _ _)))
  · intro hnec accept hm hQ
    have hcl : ∀ (A : Finset (Fin n → ℤ)) (y : Fin n → ℤ), (∀ x ∈ A, accept x) → D A y →
        accept y := fun A y hA hy => closure hm A hA y (hull_iff.2 hy)
    have hpos : ∀ x ∈ X, accept x := by
      intro x hx
      obtain ⟨E, hE⟩ : ∃ E : Finset (Fin n → ℤ), ∀ e, e ∈ E ↔ e ∈ X ∧ ¬ D (X.erase e) e := by
        classical
        exact ⟨X.filter (fun y => ¬ D (X.erase y) y), fun e => Finset.mem_filter⟩
      have hEa : ∀ e ∈ E, accept e := by
        intro e he
        obtain ⟨heX, hne⟩ := (hE e).1 he
        exact (hQ e (hnec e (hXU heX) (Or.inl ⟨heX, hne⟩))).2 heX
      exact hcl E x hEa (ext_gen (d := d) _ X rfl E (fun y hy hny => (hE y).2 ⟨hy, hny⟩) x hx)
    have hneg : ∀ y ∈ U, accept y → y ∈ X := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨y0, hy0U, hy0a, hy0X⟩ := hcon
      obtain ⟨Nn, hNn⟩ : ∃ Nn : Finset (Fin n → ℤ), ∀ e, e ∈ Nn ↔ e ∈ U ∧ accept e ∧ e ∉ X := by
        classical
        exact ⟨U.filter (fun y => accept y ∧ y ∉ X), fun e => Finset.mem_filter⟩
      obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℤ) → Finset (Fin n → ℤ),
          ∀ y t, t ∈ F y ↔ t ∈ U ∧ D (insert y X) t := by
        classical
        exact ⟨fun y => U.filter (fun t => D (insert y X) t), fun y t => Finset.mem_filter⟩
      obtain ⟨y, hyN, hymin⟩ := Finset.exists_min_image Nn (fun y => (F y).card)
        ⟨y0, (hNn y0).2 ⟨hy0U, hy0a, hy0X⟩⟩
      obtain ⟨hyU, hya, hyX⟩ := (hNn y).1 hyN
      have hins : ∀ x ∈ insert y X, accept x := by
        intro x hx
        rcases Finset.mem_insert.1 hx with h | h
        · rw [h]; exact hya
        · exact hpos x h
      have hnecy : ∀ z ∈ U, D (insert y X) z → z ∈ X ∨ z = y := by
        intro z hzU hzD
        by_contra hno
        push_neg at hno
        obtain ⟨hzX, hzy⟩ := hno
        have hza : accept z := hcl _ z hins hzD
        have hzN : z ∈ Nn := (hNn z).2 ⟨hzU, hza, hzX⟩
        have hlt : (F z).card < (F y).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨y, (hF y y).2 ⟨hyU, D_self (Finset.mem_insert_self _ _)⟩, ?_⟩
            intro hy'
            have hyD := ((hF z y).1 hy').2
            exact hzX (hconv z hzU (D_AE (d := d) X y z (Ne.symm hzy) hzD hyD))
          · intro t ht
            obtain ⟨htU, htD⟩ := (hF z t).1 ht
            refine (hF y t).2 ⟨htU, D_trans (fun b hb => ?_) htD⟩
            rcases Finset.mem_insert.1 hb with h | h
            · rw [h]; exact hzD
            · exact D_self (Finset.mem_insert_of_mem h)
        exact absurd (hymin z hzN) (not_le.2 hlt)
      exact hyX ((hQ y (hnec y hyU (Or.inr ⟨hyU, hyX, hnecy⟩))).1 hya)
    intro y hyU
    exact ⟨hneg y hyU, hpos y⟩

end PEqualNP.Outside.L_lib_2376_aux

namespace PEqualNP.Outside.L_lib_2376_aux

theorem mainSibling : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ,
  let V := Fin n → ℤ
  let model := fun (accept : V → Prop) =>
    ∃ (m : Fin n → ℕ) (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
      (src dst : (i : Fin n) → Fin (m i) → Fin N) (shift : (i : Fin n) → Fin (m i) → ℤ),
      (∀ label, 0 < m label) ∧ ∀ z, accept z ↔ ∃ H : Fin N → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)
  let hull := fun (A : Finset V) (y : V) => ∃ w : V → ℚ,
    (∀ x ∈ A, 0 ≤ w x) ∧ (∑ x ∈ A, w x) = 1 ∧
    ∀ j, (y j : ℚ) = ∑ x ∈ A, w x * (x j : ℚ)
  ∀ (U X Q : Finset V), X ⊆ U → Q ⊆ U → X.Nonempty →
    (∀ y ∈ U, hull X y → y ∈ X) →
    let necessary := fun (y : V) =>
      (y ∈ X ∧ ¬ hull (X.erase y) y) ∨
      (y ∈ U ∧ y ∉ X ∧ ∀ z ∈ U, hull (insert y X) z → z ∈ X ∨ z = y)
    (∀ accept, model accept → (∀ y ∈ Q, accept y ↔ y ∈ X) →
        ∀ y ∈ U, accept y ↔ y ∈ X) ↔
      ∀ y ∈ U, necessary y → y ∈ Q) := by
  intro n V model hull U X Q hXU hQU _ hconv necessary
  exact PEqualNP.Outside.L_lib_2376_aux.main (d := fun a b => Classical.propDecidable (a = b))
    U X Q hXU hQU hconv

def CubeZ {n : ℕ} (z : Fin n → ℤ) : Prop := ∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1

def ctz {n : ℕ} (z : Fin n → ℤ) (v : ℤ) : ℕ := (Finset.univ.filter (fun i => z i = v)).card

def GoodZ {n : ℕ} (K : ℕ) (z : Fin n → ℤ) : Prop := ctz z 1 = ctz z (-1) ∧ ctz z 1 ≤ K

def HullZ {n : ℕ} (A : Finset (Fin n → ℤ)) (y : Fin n → ℤ) : Prop :=
  ∃ w : (Fin n → ℤ) → ℚ, (∀ x ∈ A, 0 ≤ w x) ∧ (∑ x ∈ A, w x) = 1 ∧
    ∀ j, (y j : ℚ) = ∑ x ∈ A, w x * (x j : ℚ)

theorem sum_sig {n : ℕ} (z : Fin n → ℤ) (hz : CubeZ z) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∑ j, ((σ : ℚ) * (z j : ℚ)) = (ctz z σ : ℚ) - (ctz z (-σ) : ℚ) := by
  have e : ∀ j, ((σ : ℚ) * (z j : ℚ)) =
      (if z j = σ then (1:ℚ) else 0) - (if z j = -σ then (1:ℚ) else 0) := by
    intro j
    rcases hσ with rfl | rfl <;> rcases hz j with h | h | h <;> rw [h] <;> norm_num
  simp_rw [e]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  rfl

theorem ct_mono {n : ℕ} (z x : Fin n → ℤ) (σ : ℤ) (h : ∀ j, z j = σ → x j = σ) :
    ctz z σ ≤ ctz x σ := by
  unfold ctz
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact h j hj

theorem hull_lin {n : ℕ} {A : Finset (Fin n → ℤ)} {z : Fin n → ℤ} {w : (Fin n → ℤ) → ℚ}
    (hrep : ∀ j, (z j : ℚ) = ∑ x ∈ A, w x * (x j : ℚ)) (c : Fin n → ℚ) :
    ∑ j, c j * (z j : ℚ) = ∑ x ∈ A, w x * ∑ j, c j * (x j : ℚ) := by
  simp_rw [hrep, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem hull_le {n : ℕ} {A : Finset (Fin n → ℤ)} {z : Fin n → ℤ} {w : (Fin n → ℤ) → ℚ}
    (hnn : ∀ x ∈ A, 0 ≤ w x) (hsum : (∑ x ∈ A, w x) = 1)
    (hrep : ∀ j, (z j : ℚ) = ∑ x ∈ A, w x * (x j : ℚ)) (c : Fin n → ℚ) (M : ℚ)
    (hM : ∀ x ∈ A, ∑ j, c j * (x j : ℚ) ≤ M) : ∑ j, c j * (z j : ℚ) ≤ M := by
  rw [hull_lin hrep c]
  calc ∑ x ∈ A, w x * ∑ j, c j * (x j : ℚ) ≤ ∑ x ∈ A, w x * M :=
        Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hM x hx) (hnn x hx))
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

theorem sat {ι : Type*} {A : Finset ι} {w : ι → ℚ} (hnn : ∀ x ∈ A, 0 ≤ w x)
    (hsum : (∑ x ∈ A, w x) = 1) (g : ι → ℚ) (hb : ∀ x ∈ A, g x ≤ 1)
    (hz : ∑ x ∈ A, w x * g x = 1) : ∀ x ∈ A, 0 < w x → g x = 1 := by
  have h0 : ∑ x ∈ A, w x * (1 - g x) = 0 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hsum, hz]; ring
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x hx => mul_nonneg (hnn x hx) (by linarith [hb x hx]))).mp h0
  intro x hx hpos
  rcases mul_eq_zero.mp (h1 x hx) with h | h
  · linarith
  · linarith

theorem retain {n : ℕ} {A : Finset (Fin n → ℤ)} {z : Fin n → ℤ} {w : (Fin n → ℤ) → ℚ}
    (hA : ∀ x ∈ A, CubeZ x) (hnn : ∀ x ∈ A, 0 ≤ w x) (hsum : (∑ x ∈ A, w x) = 1)
    (hrep : ∀ j, (z j : ℚ) = ∑ x ∈ A, w x * (x j : ℚ)) (j : Fin n) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (hzj : z j = σ) : ∀ x ∈ A, 0 < w x → x j = σ := by
  have hb : ∀ x ∈ A, (σ : ℚ) * (x j : ℚ) ≤ 1 := by
    intro x hx
    rcases hσ with rfl | rfl <;> rcases hA x hx j with h | h | h <;> rw [h] <;> norm_num
  have hz : ∑ x ∈ A, w x * ((σ : ℚ) * (x j : ℚ)) = 1 := by
    have e : ∑ x ∈ A, w x * ((σ : ℚ) * (x j : ℚ)) = (σ : ℚ) * ∑ x ∈ A, w x * (x j : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _; ring
    rw [e, ← hrep j, hzj]
    rcases hσ with rfl | rfl <;> norm_num
  intro x hx hpos
  have h1 := sat hnn hsum (fun x => (σ : ℚ) * (x j : ℚ)) hb hz x hx hpos
  rcases hσ with rfl | rfl <;> rcases hA x hx j with h | h | h <;> rw [h] at h1 <;>
    first | exact h | (exfalso; norm_num at h1)

theorem exists_pos {ι : Type*} {A : Finset ι} {w : ι → ℚ} (hnn : ∀ x ∈ A, 0 ≤ w x)
    (hsum : 0 < ∑ x ∈ A, w x) : ∃ x ∈ A, 0 < w x := by
  by_contra h
  have h0 : ∑ x ∈ A, w x = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    by_contra hne
    exact h ⟨x, hx, lt_of_le_of_ne (hnn x hx) (Ne.symm hne)⟩
  linarith

theorem hull_closed {n K : ℕ} (X : Finset (Fin n → ℤ))
    (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z)) (z : Fin n → ℤ) (hz : CubeZ z) (h : HullZ X z) :
    z ∈ X := by
  obtain ⟨w, hnn, hsum, hrep⟩ := h
  have hA : ∀ x ∈ X, CubeZ x := fun x hx => ((hX x).mp hx).1
  rw [hX]
  refine ⟨hz, ?_, ?_⟩
  · have h1 := hull_lin hrep (fun _ => (1:ℚ))
    have h2 : ∑ x ∈ X, w x * ∑ j, (1:ℚ) * (x j : ℚ) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hg := ((hX x).mp hx).2.1
      have := sum_sig x (hA x hx) 1 (Or.inl rfl)
      push_cast at this
      rw [this, hg]; ring
    rw [h2] at h1
    have h3 := sum_sig z hz 1 (Or.inl rfl)
    push_cast at h3
    rw [h1] at h3
    have h4 : (ctz z 1 : ℚ) = (ctz z (-1) : ℚ) := by linarith
    exact_mod_cast h4
  · obtain ⟨x, hx, hpos⟩ := exists_pos hnn (by rw [hsum]; norm_num)
    have hr := fun j (hj : z j = 1) => retain hA hnn hsum hrep j 1 (Or.inl rfl) hj x hx hpos
    exact le_trans (ct_mono z x 1 hr) ((hX x).mp hx).2.2

section ins

variable {n K : ℕ} [DecidableEq (Fin n → ℤ)]

theorem good_sig {X : Finset (Fin n → ℤ)} (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z))
    (x : Fin n → ℤ) (hx : x ∈ X) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ctz x σ = ctz x (-σ) ∧ ctz x σ ≤ K := by
  obtain ⟨-, h1, h2⟩ := (hX x).mp hx
  rcases hσ with rfl | rfl
  · exact ⟨h1, h2⟩
  · rw [neg_neg]; exact ⟨h1.symm, h1 ▸ h2⟩

theorem ins_cube {X : Finset (Fin n → ℤ)} (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z))
    {y : Fin n → ℤ} (hy : CubeZ y) : ∀ x ∈ insert y X, CubeZ x := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact hy
  · exact ((hX x).mp h).1

theorem ins_one {X : Finset (Fin n → ℤ)} {y z : Fin n → ℤ} (hyX : y ∉ X)
    {w : (Fin n → ℤ) → ℚ} (hnn : ∀ x ∈ insert y X, 0 ≤ w x)
    (hsum : (∑ x ∈ insert y X, w x) = 1)
    (hrep : ∀ j, (z j : ℚ) = ∑ x ∈ insert y X, w x * (x j : ℚ)) (h1 : w y = 1) : z = y := by
  rw [Finset.sum_insert hyX, h1] at hsum
  have h0 : ∑ x ∈ X, w x = 0 := by linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x hx => hnn x (Finset.mem_insert_of_mem hx))).mp h0
  funext j
  have hj := hrep j
  rw [Finset.sum_insert hyX, h1, Finset.sum_eq_zero (fun x hx => by rw [hz x hx, zero_mul])] at hj
  have : (z j : ℚ) = (y j : ℚ) := by linarith
  exact_mod_cast this

theorem ins_le_one {X : Finset (Fin n → ℤ)} {y : Fin n → ℤ} (hyX : y ∉ X)
    {w : (Fin n → ℤ) → ℚ} (hnn : ∀ x ∈ insert y X, 0 ≤ w x)
    (hsum : (∑ x ∈ insert y X, w x) = 1) : w y ≤ 1 ∧ ∑ x ∈ X, w x = 1 - w y := by
  rw [Finset.sum_insert hyX] at hsum
  have h0 : 0 ≤ ∑ x ∈ X, w x :=
    Finset.sum_nonneg (fun x hx => hnn x (Finset.mem_insert_of_mem hx))
  constructor <;> linarith

theorem ins_small {X : Finset (Fin n → ℤ)} (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z))
    {y z : Fin n → ℤ} (hy : CubeZ y) (hyX : y ∉ X)
    {w : (Fin n → ℤ) → ℚ} (hnn : ∀ x ∈ insert y X, 0 ≤ w x)
    (hsum : (∑ x ∈ insert y X, w x) = 1)
    (hrep : ∀ j, (z j : ℚ) = ∑ x ∈ insert y X, w x * (x j : ℚ)) (h1 : w y < 1)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : ctz z σ ≤ K := by
  obtain ⟨-, hs⟩ := ins_le_one hyX hnn hsum
  obtain ⟨x, hx, hpos⟩ := exists_pos (fun x hx => hnn x (Finset.mem_insert_of_mem hx))
    (by rw [hs]; linarith)
  have hr := fun j (hj : z j = σ) => retain (ins_cube hX hy) hnn hsum hrep j σ hσ hj x
    (Finset.mem_insert_of_mem hx) hpos
  exact le_trans (ct_mono z x σ hr) (good_sig hX x hx σ hσ).2

theorem ins_sum {X : Finset (Fin n → ℤ)} (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z))
    {y z : Fin n → ℤ} (hy : CubeZ y) (hz : CubeZ z) (hyX : y ∉ X)
    {w : (Fin n → ℤ) → ℚ}
    (hrep : ∀ j, (z j : ℚ) = ∑ x ∈ insert y X, w x * (x j : ℚ))
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    (ctz z σ : ℚ) - (ctz z (-σ) : ℚ) = w y * ((ctz y σ : ℚ) - (ctz y (-σ) : ℚ)) := by
  have h1 := hull_lin hrep (fun _ => (σ : ℚ))
  rw [sum_sig z hz σ hσ, Finset.sum_insert hyX, sum_sig y hy σ hσ] at h1
  have h2 : ∑ x ∈ X, w x * ∑ j, (σ : ℚ) * (x j : ℚ) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [sum_sig x ((hX x).mp hx).1 σ hσ, (good_sig hX x hx σ hσ).1]; ring
  rw [h2] at h1
  linarith

theorem bal_of_sum (z : Fin n → ℤ) (h : (ctz z 1 : ℚ) - (ctz z (-1) : ℚ) = 0) :
    ctz z 1 = ctz z (-1) := by
  have : (ctz z 1 : ℚ) = (ctz z (-1) : ℚ) := by linarith
  exact_mod_cast this

theorem nec_bal {X : Finset (Fin n → ℤ)} (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z))
    {y : Fin n → ℤ} (hy : CubeZ y) (hyX : y ∉ X) (hb : ctz y 1 = ctz y (-1)) :
    ∀ z, CubeZ z → HullZ (insert y X) z → z ∈ X ∨ z = y := by
  rintro z hz ⟨w, hnn, hsum, hrep⟩
  by_cases h1 : w y = 1
  · exact Or.inr (ins_one hyX hnn hsum hrep h1)
  · left
    have hlt : w y < 1 := lt_of_le_of_ne (ins_le_one hyX hnn hsum).1 h1
    have hs := ins_sum hX hy hz hyX hrep 1 (Or.inl rfl)
    rw [hb] at hs
    rw [hX]
    exact ⟨hz, bal_of_sum z (by rw [hs]; ring), ins_small hX hy hyX hnn hsum hrep hlt 1 (Or.inl rfl)⟩

theorem ctz_ret_lt (y z : Fin n → ℤ) (σ : ℤ) (h : ctz z σ < ctz y σ) :
    ∃ j, y j = σ ∧ z j ≠ σ := by
  by_contra hc
  have : ∀ j, y j = σ → z j = σ := by
    intro j hj
    by_contra hne
    exact hc ⟨j, hj, hne⟩
  have := ct_mono y z σ this
  omega

theorem int_ineq (s c d K : ℤ) (h : s * c ≤ (d - s) * (K - s)) (hs1 : 1 ≤ s) (hsd : s ≤ d - 1)
    (hc : 0 ≤ c) (hK : 1 ≤ K) : c ≤ (K - 1) * (d - 1) := by
  by_cases hk : K < s
  · have h1 : 0 < (d - s) * (s - K) := mul_pos (by linarith) (by linarith)
    have h2 : 0 ≤ s * c := mul_nonneg (by linarith) hc
    nlinarith
  · have h1 : (d - s) * (K - s) ≤ (d - 1) * (K - 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : 0 ≤ (s - 1) * c := mul_nonneg (by linarith) hc
    nlinarith

theorem no_mid {X : Finset (Fin n → ℤ)} (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z))
    (hK : 0 < K) {y z : Fin n → ℤ} (hy : CubeZ y) (hz : CubeZ z) (hyX : y ∉ X)
    {w : (Fin n → ℤ) → ℚ} (hnn : ∀ x ∈ insert y X, 0 ≤ w x)
    (hsum : (∑ x ∈ insert y X, w x) = 1)
    (hrep : ∀ j, (z j : ℚ) = ∑ x ∈ insert y X, w x * (x j : ℚ))
    (h0 : 0 < w y) (h1 : w y < 1) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hac : ctz y (-σ) < ctz y σ)
    (hreq : ctz y σ - ctz y (-σ) = 1 ∨
      (K - 1) * (ctz y σ - ctz y (-σ) - 1) < ctz y (-σ)) : False := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have hA := ins_cube hX hy (K := K)
  have ret : ∀ j τ, τ = 1 ∨ τ = -1 → z j = τ → y j = τ := fun j τ hτ hj =>
    retain hA hnn hsum hrep j τ hτ hj y (Finset.mem_insert_self y X) h0
  have hs := ins_sum hX hy hz hyX hrep σ hσ
  have hβ : ctz z (-σ) ≤ ctz y (-σ) := ct_mono z y (-σ) (fun j hj => ret j (-σ) hσ' hj)
  have hacq : (ctz y (-σ) : ℚ) < (ctz y σ : ℚ) := by exact_mod_cast hac
  have hαβ : ctz z (-σ) < ctz z σ := by
    have : (0:ℚ) < (ctz z σ : ℚ) - (ctz z (-σ) : ℚ) := by
      rw [hs]; exact mul_pos h0 (by linarith)
    have : (ctz z (-σ) : ℚ) < (ctz z σ : ℚ) := by linarith
    exact_mod_cast this
  have hsd : (ctz z σ : ℚ) - (ctz z (-σ) : ℚ) < (ctz y σ : ℚ) - (ctz y (-σ) : ℚ) := by
    rw [hs]
    have : w y * ((ctz y σ : ℚ) - (ctz y (-σ) : ℚ)) < 1 * ((ctz y σ : ℚ) - (ctz y (-σ) : ℚ)) :=
      mul_lt_mul_of_pos_right h1 (by linarith)
    linarith
  have hsdn : ctz z σ + ctz y (-σ) < ctz y σ + ctz z (-σ) := by
    have : (ctz z σ : ℚ) + (ctz y (-σ) : ℚ) < (ctz y σ : ℚ) + (ctz z (-σ) : ℚ) := by linarith
    exact_mod_cast this
  rcases hreq with hd1 | hbig
  · omega
  · have hαa : ctz z σ < ctz y σ := by omega
    obtain ⟨j0, hj0y, hj0z⟩ := ctz_ret_lt y z σ hαa
    have hz0 : z j0 = 0 := by
      rcases hσ with rfl | rfl <;> rcases hz j0 with h | h | h
      · have := ret j0 (-1) (Or.inr rfl) h; omega
      · exact h
      · exact absurd h hj0z
      · exact absurd h hj0z
      · exact h
      · have := ret j0 1 (Or.inl rfl) h; omega
    obtain ⟨hle1, hsX⟩ := ins_le_one hyX hnn hsum
    have hhalf : 2 * w y ≤ 1 := by
      have hj := hrep j0
      rw [Finset.sum_insert hyX, hz0, hj0y] at hj
      have hlow : -(1 - w y) ≤ ∑ x ∈ X, w x * ((σ : ℚ) * (x j0 : ℚ)) := by
        rw [← hsX, ← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum
        intro x hx
        have hw := hnn x (Finset.mem_insert_of_mem hx)
        have hb : (-1 : ℚ) ≤ (σ : ℚ) * (x j0 : ℚ) := by
          rcases hσ with rfl | rfl <;> rcases ((hX x).mp hx).1 j0 with h | h | h <;> rw [h] <;>
            norm_num
        nlinarith
      have e : ∑ x ∈ X, w x * ((σ : ℚ) * (x j0 : ℚ)) = (σ : ℚ) * ∑ x ∈ X, w x * (x j0 : ℚ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _; ring
      rw [e] at hlow
      have hσσ : (σ : ℚ) * (σ : ℚ) = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have : (σ : ℚ) * ∑ x ∈ X, w x * (x j0 : ℚ) = -(w y) := by
        have h5 : ∑ x ∈ X, w x * (x j0 : ℚ) = -(w y * (σ : ℚ)) := by
          push_cast at hj; linarith
        rw [h5]; nlinarith
      linarith
    let cf : Fin n → ℚ := fun j => if z j = σ ∨ (y j = -σ ∧ z j = 0) then (σ : ℚ) else 0
    have hσσ : (σ : ℚ) * (σ : ℚ) = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hσn : σ ≠ -σ := by rcases hσ with rfl | rfl <;> norm_num
    have phiz : ∑ j, cf j * (z j : ℚ) = (ctz z σ : ℚ) := by
      have e : ∀ j, cf j * (z j : ℚ) = if z j = σ then (1:ℚ) else 0 := by
        intro j
        simp only [cf]
        by_cases c1 : z j = σ
        · rw [if_pos (Or.inl c1), if_pos c1, c1]; exact hσσ
        · rw [if_neg c1]
          by_cases c2 : y j = -σ ∧ z j = 0
          · rw [if_pos (Or.inr c2), c2.2]; simp
          · rw [if_neg (fun h => h.elim c1 c2)]; simp
      simp_rw [e]
      rw [Finset.sum_boole]; rfl
    have split : ctz y (-σ) = ctz z (-σ) +
        (Finset.univ.filter (fun j => y j = -σ ∧ z j = 0)).card := by
      unfold ctz
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hj
          rcases hσ with rfl | rfl <;> rcases hz j with h | h | h
          · exact Or.inl h
          · exact Or.inr ⟨hj, h⟩
          · have := ret j 1 (Or.inl rfl) h; omega
          · have := ret j (-1) (Or.inr rfl) h; omega
          · exact Or.inr ⟨hj, h⟩
          · left; rw [h]; norm_num
        · rintro (h | h)
          · exact ret j (-σ) hσ' h
          · exact h.1
      · rw [Finset.disjoint_left]
        intro j h1' h2'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
        rw [h2'.2] at h1'
        exact hσne (by omega)
    have phiy : ∑ j, cf j * (y j : ℚ) =
        (ctz z σ : ℚ) - ((Finset.univ.filter (fun j => y j = -σ ∧ z j = 0)).card : ℚ) := by
      have e : ∀ j, cf j * (y j : ℚ) =
          (if z j = σ then (1:ℚ) else 0) - (if y j = -σ ∧ z j = 0 then (1:ℚ) else 0) := by
        intro j
        simp only [cf]
        by_cases c1 : z j = σ
        · have hyj := ret j σ hσ c1
          have c2 : ¬ (y j = -σ ∧ z j = 0) := fun h => hσne (by rw [← c1]; exact h.2)
          rw [if_pos (Or.inl c1), if_pos c1, if_neg c2, hyj]; linarith
        · by_cases c2 : y j = -σ ∧ z j = 0
          · rw [if_pos (Or.inr c2), if_neg c1, if_pos c2, c2.1]; push_cast; linarith
          · rw [if_neg (fun h => h.elim c1 c2), if_neg c1, if_neg c2]; simp
      simp_rw [e]
      rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]; rfl
    have phix : ∀ x ∈ X, ∑ j, cf j * (x j : ℚ) ≤ (K : ℚ) := by
      intro x hx
      have hxc := ((hX x).mp hx).1
      have e : ∀ j ∈ (Finset.univ : Finset (Fin n)), cf j * (x j : ℚ) ≤
          (if x j = σ then (1:ℚ) else 0) := by
        intro j _
        simp only [cf]
        by_cases c1 : z j = σ ∨ (y j = -σ ∧ z j = 0)
        · rw [if_pos c1]
          rcases hσ with rfl | rfl <;> rcases hxc j with h | h | h <;> rw [h] <;> norm_num
        · rw [if_neg c1]
          split_ifs <;> norm_num
      calc ∑ j, cf j * (x j : ℚ) ≤ ∑ j, (if x j = σ then (1:ℚ) else 0) := Finset.sum_le_sum e
        _ = (ctz x σ : ℚ) := by rw [Finset.sum_boole]; rfl
        _ ≤ (K : ℚ) := by exact_mod_cast (good_sig hX x hx σ hσ).2
    have hl := hull_lin hrep cf
    rw [Finset.sum_insert hyX, phiz, phiy] at hl
    have hub : ∑ x ∈ X, w x * ∑ j, cf j * (x j : ℚ) ≤ (1 - w y) * (K : ℚ) := by
      calc ∑ x ∈ X, w x * ∑ j, cf j * (x j : ℚ) ≤ ∑ x ∈ X, w x * (K : ℚ) :=
            Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (phix x hx)
              (hnn x (Finset.mem_insert_of_mem hx)))
        _ = (1 - w y) * (K : ℚ) := by rw [← Finset.sum_mul, hsX]
    have hJ : ((Finset.univ.filter (fun j => y j = -σ ∧ z j = 0)).card : ℚ) =
        (ctz y (-σ) : ℚ) - (ctz z (-σ) : ℚ) := by
      have : (ctz y (-σ) : ℚ) = (ctz z (-σ) : ℚ) +
          ((Finset.univ.filter (fun j => y j = -σ ∧ z j = 0)).card : ℚ) := by exact_mod_cast split
      linarith
    rw [hJ] at hl
    have key : (((ctz z σ : ℤ) - (ctz z (-σ) : ℤ)) * (ctz y (-σ) : ℤ) : ℤ) ≤
        (((ctz y σ : ℤ) - (ctz y (-σ) : ℤ)) - ((ctz z σ : ℤ) - (ctz z (-σ) : ℤ))) *
          ((K : ℤ) - ((ctz z σ : ℤ) - (ctz z (-σ) : ℤ))) := by
      have hq : (((ctz z σ : ℚ) - (ctz z (-σ) : ℚ)) * (ctz y (-σ) : ℚ)) ≤
          (((ctz y σ : ℚ) - (ctz y (-σ) : ℚ)) - ((ctz z σ : ℚ) - (ctz z (-σ) : ℚ))) *
            ((K : ℚ) - ((ctz z σ : ℚ) - (ctz z (-σ) : ℚ))) := by
        have hβ0 : (0:ℚ) ≤ (ctz z (-σ) : ℚ) := Nat.cast_nonneg _
        have hd0 : (0:ℚ) < (ctz y σ : ℚ) - (ctz y (-σ) : ℚ) := by linarith
        have h2s : 2 * ((ctz z σ : ℚ) - (ctz z (-σ) : ℚ)) ≤ (ctz y σ : ℚ) - (ctz y (-σ) : ℚ) := by
          rw [hs]; nlinarith
        have hmul : ((ctz y σ : ℚ) - (ctz y (-σ) : ℚ)) * (ctz z σ : ℚ) ≤
            ((ctz z σ : ℚ) - (ctz z (-σ) : ℚ)) *
              ((ctz z σ : ℚ) - ((ctz y (-σ) : ℚ) - (ctz z (-σ) : ℚ))) +
            (((ctz y σ : ℚ) - (ctz y (-σ) : ℚ)) - ((ctz z σ : ℚ) - (ctz z (-σ) : ℚ))) * (K : ℚ) := by
          have h7 : (ctz z σ : ℚ) ≤ w y * ((ctz z σ : ℚ) - ((ctz y (-σ) : ℚ) - (ctz z (-σ) : ℚ))) +
              (1 - w y) * (K : ℚ) := by linarith
          have h8 := mul_le_mul_of_nonneg_left h7 hd0.le
          rw [hs]
          nlinarith
        nlinarith [mul_nonneg hβ0 (sub_nonneg.mpr h2s)]
      exact_mod_cast hq
    have fin := int_ineq _ _ ((ctz y σ : ℤ) - (ctz y (-σ) : ℤ)) (K : ℤ) key (by omega) (by omega)
      (by omega) (by omega)
    have hbig' : ((K : ℤ) - 1) * ((ctz y σ : ℤ) - (ctz y (-σ) : ℤ) - 1) < (ctz y (-σ) : ℤ) := by
      have e1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
      have e2 : ((ctz y σ - ctz y (-σ) - 1 : ℕ) : ℤ) = (ctz y σ : ℤ) - (ctz y (-σ) : ℤ) - 1 := by
        omega
      rw [← e1, ← e2]
      exact_mod_cast hbig
    linarith

end ins

section ext

variable {n K : ℕ} [DecidableEq (Fin n → ℤ)]

theorem ctz_total (y : Fin n → ℤ) (hy : CubeZ y) : ctz y 1 + ctz y (-1) + ctz y 0 = n := by
  unfold ctz
  rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
  · have e : (Finset.univ.filter (fun i => y i = 1) ∪ Finset.univ.filter (fun i => y i = -1)) ∪
        Finset.univ.filter (fun i => y i = 0) = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hy j with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
    rw [e, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega

theorem ctz_update (y : Fin n → ℤ) (i : Fin n) (v v' : ℤ) (hi : y i ≠ v') :
    ctz (Function.update y i v) v' = ctz y v' + (if v = v' then 1 else 0) := by
  unfold ctz
  by_cases h : v = v'
  · rw [if_pos h]
    have e : Finset.univ.filter (fun k => Function.update y i v k = v') =
        insert i (Finset.univ.filter (fun k => y k = v')) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hk : k = i
      · subst hk; simp [h]
      · simp [Function.update_of_ne hk, hk]
    rw [e, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi
  · rw [if_neg h, Nat.add_zero]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hk : k = i
    · subst hk; simp [h, hi]
    · simp [Function.update_of_ne hk]

theorem extreme_of_full {X : Finset (Fin n → ℤ)} (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z))
    {y : Fin n → ℤ} (hyX : y ∈ X) (hK : ctz y 1 = K) : ¬ HullZ (X.erase y) y := by
  rintro ⟨w, hnn, hsum, hrep⟩
  have hy := ((hX y).mp hyX).1
  have hA : ∀ x ∈ X.erase y, CubeZ x := fun x hx => ((hX x).mp (Finset.mem_of_mem_erase hx)).1
  obtain ⟨x, hx, hpos⟩ := exists_pos hnn (by rw [hsum]; norm_num)
  have hxX := Finset.mem_of_mem_erase hx
  have hxc := hA x hx
  have ret : ∀ σ, σ = 1 ∨ σ = -1 → ∀ j, y j = σ → x j = σ := fun σ hσ j hj =>
    retain hA hnn hsum hrep j σ hσ hj x hx hpos
  have eqs : ∀ σ, σ = 1 ∨ σ = -1 → ∀ j, x j = σ → y j = σ := by
    intro σ hσ j hj
    have hle : ctz x σ ≤ ctz y σ := by
      have h1 := (good_sig hX x hxX σ hσ).2
      have h2 := (good_sig hX y hyX σ hσ)
      have h3 := (good_sig hX y hyX 1 (Or.inl rfl))
      rcases hσ with rfl | rfl
      · omega
      · have h4 := ((hX y).mp hyX).2.1; omega
    have hsub : Finset.univ.filter (fun k => y k = σ) ⊆ Finset.univ.filter (fun k => x k = σ) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ret σ hσ k hk
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    have hm : j ∈ Finset.univ.filter (fun k => x k = σ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
    rw [← heq] at hm
    simpa using hm
  have hxy : x = y := by
    funext j
    rcases hxc j with h | h | h
    · rw [h, eqs (-1) (Or.inr rfl) j h]
    · rcases hy j with g | g | g
      · have := ret (-1) (Or.inr rfl) j g; omega
      · rw [h, g]
      · have := ret 1 (Or.inl rfl) j g; omega
    · rw [h, eqs 1 (Or.inl rfl) j h]
  exact (Finset.mem_erase.mp hx).1 hxy

theorem not_extreme {X : Finset (Fin n → ℤ)} (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z))
    (h2K : 2 * K ≤ n) {y : Fin n → ℤ} (hyX : y ∈ X) (hK : ctz y 1 < K) :
    HullZ (X.erase y) y := by
  obtain ⟨hy, hg1, hg2⟩ := (hX y).mp hyX
  have ht := ctz_total y hy
  have h0 : 1 < (Finset.univ.filter (fun k => y k = 0)).card := by
    have : ctz y 0 = (Finset.univ.filter (fun k => y k = 0)).card := rfl
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  let x1 : Fin n → ℤ := Function.update (Function.update y i 1) j (-1)
  let x2 : Fin n → ℤ := Function.update (Function.update y i (-1)) j 1
  have x1i : x1 i = 1 := by simp [x1, Function.update_of_ne hij]
  have x1j : x1 j = -1 := by simp [x1]
  have x2i : x2 i = -1 := by simp [x2, Function.update_of_ne hij]
  have x2j : x2 j = 1 := by simp [x2]
  have x1k : ∀ k, k ≠ i → k ≠ j → x1 k = y k := by
    intro k h1 h2; simp [x1, Function.update_of_ne h1, Function.update_of_ne h2]
  have x2k : ∀ k, k ≠ i → k ≠ j → x2 k = y k := by
    intro k h1 h2; simp [x2, Function.update_of_ne h1, Function.update_of_ne h2]
  have c1 : CubeZ x1 := by
    intro k
    by_cases h1 : k = i
    · subst h1; rw [x1i]; omega
    · by_cases h2 : k = j
      · subst h2; rw [x1j]; omega
      · rw [x1k k h1 h2]; exact hy k
  have c2 : CubeZ x2 := by
    intro k
    by_cases h1 : k = i
    · subst h1; rw [x2i]; omega
    · by_cases h2 : k = j
      · subst h2; rw [x2j]; omega
      · rw [x2k k h1 h2]; exact hy k
  have mid1 : Function.update y i 1 j = 0 := by rw [Function.update_of_ne (Ne.symm hij)]; exact hj
  have mid2 : Function.update y i (-1) j = 0 := by
    rw [Function.update_of_ne (Ne.symm hij)]; exact hj
  have g1 : GoodZ K x1 := by
    have a1 : ctz x1 1 = ctz y 1 + 1 := by
      show ctz (Function.update (Function.update y i 1) j (-1)) 1 = _
      rw [ctz_update _ j (-1) 1 (by rw [mid1]; norm_num), ctz_update y i 1 1 (by rw [hi]; norm_num)]
      simp
    have a2 : ctz x1 (-1) = ctz y (-1) + 1 := by
      show ctz (Function.update (Function.update y i 1) j (-1)) (-1) = _
      rw [ctz_update _ j (-1) (-1) (by rw [mid1]; norm_num),
        ctz_update y i 1 (-1) (by rw [hi]; norm_num)]
      simp
    unfold GoodZ; omega
  have g2 : GoodZ K x2 := by
    have a1 : ctz x2 1 = ctz y 1 + 1 := by
      show ctz (Function.update (Function.update y i (-1)) j 1) 1 = _
      rw [ctz_update _ j 1 1 (by rw [mid2]; norm_num), ctz_update y i (-1) 1 (by rw [hi]; norm_num)]
      simp
    have a2 : ctz x2 (-1) = ctz y (-1) + 1 := by
      show ctz (Function.update (Function.update y i (-1)) j 1) (-1) = _
      rw [ctz_update _ j 1 (-1) (by rw [mid2]; norm_num),
        ctz_update y i (-1) (-1) (by rw [hi]; norm_num)]
      simp
    unfold GoodZ; omega
  have n1 : x1 ≠ y := fun h => by have := congrFun h i; rw [x1i, hi] at this; omega
  have n2 : x2 ≠ y := fun h => by have := congrFun h i; rw [x2i, hi] at this; omega
  have n12 : x1 ≠ x2 := fun h => by have := congrFun h i; rw [x1i, x2i] at this; omega
  have m1 : x1 ∈ X.erase y := Finset.mem_erase.mpr ⟨n1, (hX x1).mpr ⟨c1, g1⟩⟩
  have m2 : x2 ∈ X.erase y := Finset.mem_erase.mpr ⟨n2, (hX x2).mpr ⟨c2, g2⟩⟩
  refine ⟨fun v => if v = x1 then 1/2 else if v = x2 then 1/2 else 0, ?_, ?_, ?_⟩
  · intro v _
    simp only
    split_ifs <;> norm_num
  · rw [Finset.sum_eq_add x1 x2 n12]
    · simp only [if_true, if_neg (Ne.symm n12)]; norm_num
    · intro v _ hv
      simp only [if_neg hv.1, if_neg hv.2]
    · intro h; exact absurd m1 h
    · intro h; exact absurd m2 h
  · intro k
    rw [Finset.sum_eq_add x1 x2 n12]
    · simp only [if_true, if_neg (Ne.symm n12)]
      by_cases h1 : k = i
      · subst h1; rw [x1i, x2i, hi]; norm_num
      · by_cases h2 : k = j
        · subst h2; rw [x1j, x2j, hj]; norm_num
        · rw [x1k k h1 h2, x2k k h1 h2]; ring
    · intro v _ hv
      simp only [if_neg hv.1, if_neg hv.2, zero_mul]
    · intro h; exact absurd m1 h
    · intro h; exact absurd m2 h

end ext

theorem label_exists {n : ℕ} (K : ℕ) : ∀ (m : ℕ) (Pos Neg : Finset (Fin n)), Disjoint Pos Neg →
    Pos.card = Neg.card + (m+1) → Neg.card ≤ (K-1)*(m+1) →
    ∃ lab : Fin n → ℕ, (∀ j ∈ Pos ∪ Neg, lab j < m+1) ∧ ∀ i, i < m+1 →
      (Pos.filter (fun j => lab j = i)).card = (Neg.filter (fun j => lab j = i)).card + 1 ∧
      (Neg.filter (fun j => lab j = i)).card ≤ K-1 := by
  intro m
  induction m with
  | zero =>
    intro Pos Neg _ hc hn
    refine ⟨fun _ => 0, fun j _ => by simp, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Finset.filter_true]
    omega
  | succ m ih =>
    intro Pos Neg hdis hc hn
    obtain ⟨N', hN's, hN'c⟩ := Finset.exists_subset_card_eq (s := Neg) (n := min (K-1) Neg.card)
      (Nat.min_le_right _ _)
    obtain ⟨P', hP's, hP'c⟩ := Finset.exists_subset_card_eq (s := Pos)
      (n := min (K-1) Neg.card + 1) (by omega)
    have cP := Finset.card_sdiff_add_card_eq_card hP's
    have cN := Finset.card_sdiff_add_card_eq_card hN's
    have hdis' : Disjoint (Pos \ P') (Neg \ N') :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hdis)
    have e1 : (K-1)*(m+1+1) = (K-1)*(m+1) + (K-1) := by ring
    obtain ⟨lab', hl1, hl2⟩ := ih (Pos \ P') (Neg \ N') hdis' (by omega) (by omega)
    have hPN : ∀ j, j ∈ Pos → j ∉ Neg := fun j h1 h2 => Finset.disjoint_left.mp hdis h1 h2
    refine ⟨fun j => if j ∈ P' ∪ N' then m+1 else lab' j, ?_, ?_⟩
    · intro j hj
      simp only
      by_cases h : j ∈ P' ∪ N'
      · rw [if_pos h]; omega
      · rw [if_neg h]
        have : j ∈ (Pos \ P') ∪ (Neg \ N') := by
          simp only [Finset.mem_union, Finset.mem_sdiff] at hj h ⊢
          tauto
        have := hl1 j this
        omega
    · intro i hi
      by_cases him : i = m+1
      · subst him
        have eP : Pos.filter (fun j => (if j ∈ P' ∪ N' then m+1 else lab' j) = m+1) = P' := by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hjP, hl⟩
            by_cases h : j ∈ P' ∪ N'
            · rcases Finset.mem_union.mp h with h' | h'
              · exact h'
              · exact absurd (hN's h') (hPN j hjP)
            · rw [if_neg h] at hl
              have : j ∈ (Pos \ P') ∪ (Neg \ N') := by
                simp only [Finset.mem_union, Finset.mem_sdiff] at h ⊢
                tauto
              have := hl1 j this
              omega
          · intro h
            exact ⟨hP's h, by rw [if_pos (Finset.mem_union_left _ h)]⟩
        have eN : Neg.filter (fun j => (if j ∈ P' ∪ N' then m+1 else lab' j) = m+1) = N' := by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hjN, hl⟩
            by_cases h : j ∈ P' ∪ N'
            · rcases Finset.mem_union.mp h with h' | h'
              · exact absurd hjN (hPN j (hP's h'))
              · exact h'
            · rw [if_neg h] at hl
              have : j ∈ (Pos \ P') ∪ (Neg \ N') := by
                simp only [Finset.mem_union, Finset.mem_sdiff] at h ⊢
                tauto
              have := hl1 j this
              omega
          · intro h
            exact ⟨hN's h, by rw [if_pos (Finset.mem_union_right _ h)]⟩
        rw [eP, eN]
        omega
      · have eP : Pos.filter (fun j => (if j ∈ P' ∪ N' then m+1 else lab' j) = i) =
            (Pos \ P').filter (fun j => lab' j = i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hjP, hl⟩
            by_cases h : j ∈ P' ∪ N'
            · rw [if_pos h] at hl; omega
            · rw [if_neg h] at hl
              exact ⟨⟨hjP, fun h' => h (Finset.mem_union_left _ h')⟩, hl⟩
          · rintro ⟨⟨hjP, hjP'⟩, hl⟩
            have h : j ∉ P' ∪ N' := by
              intro h
              rcases Finset.mem_union.mp h with h' | h'
              · exact hjP' h'
              · exact hPN j hjP (hN's h')
            exact ⟨hjP, by rw [if_neg h]; exact hl⟩
        have eN : Neg.filter (fun j => (if j ∈ P' ∪ N' then m+1 else lab' j) = i) =
            (Neg \ N').filter (fun j => lab' j = i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hjN, hl⟩
            by_cases h : j ∈ P' ∪ N'
            · rw [if_pos h] at hl; omega
            · rw [if_neg h] at hl
              exact ⟨⟨hjN, fun h' => h (Finset.mem_union_right _ h')⟩, hl⟩
          · rintro ⟨⟨hjN, hjN'⟩, hl⟩
            have h : j ∉ P' ∪ N' := by
              intro h
              rcases Finset.mem_union.mp h with h' | h'
              · exact hPN j (hP's h') hjN
              · exact hjN' h'
            exact ⟨hjN, by rw [if_neg h]; exact hl⟩
        rw [eP, eN]
        exact hl2 i (by omega)

theorem good_of_sig {n K : ℕ} (x : Fin n → ℤ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (h1 : ctz x σ = ctz x (-σ)) (h2 : ctz x σ ≤ K) : GoodZ K x := by
  rcases hσ with rfl | rfl
  · exact ⟨h1, h2⟩
  · rw [neg_neg] at h1
    exact ⟨h1.symm, h1 ▸ h2⟩

section cons

variable {n K : ℕ} [DecidableEq (Fin n → ℤ)]

theorem not_nec {X : Finset (Fin n → ℤ)} (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z))
    (hK : 0 < K) {y : Fin n → ℤ} (hy : CubeZ y) (hyX : y ∉ X) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hd : ctz y (-σ) + 2 ≤ ctz y σ)
    (hsmall : ctz y (-σ) ≤ (K-1)*(ctz y σ - ctz y (-σ) - 1)) :
    ∃ z, CubeZ z ∧ HullZ (insert y X) z ∧ z ∉ X ∧ z ≠ y := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : σ ≠ -σ := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨m, hm⟩ : ∃ m, ctz y σ = ctz y (-σ) + (m + 2) := ⟨ctz y σ - ctz y (-σ) - 2, by omega⟩
  have hApos : (Finset.univ.filter (fun j => y j = σ)).Nonempty := by
    apply Finset.card_pos.mp
    have : ctz y σ = (Finset.univ.filter (fun j => y j = σ)).card := rfl
    omega
  obtain ⟨j0, hj0⟩ := hApos
  have hyj0 : y j0 = σ := (Finset.mem_filter.mp hj0).2
  have hPc : ((Finset.univ.filter (fun j => y j = σ)).erase j0).card =
      (Finset.univ.filter (fun j => y j = -σ)).card + (m+1) := by
    rw [Finset.card_erase_of_mem hj0]
    have h1 : ctz y σ = (Finset.univ.filter (fun j => y j = σ)).card := rfl
    have h2 : ctz y (-σ) = (Finset.univ.filter (fun j => y j = -σ)).card := rfl
    omega
  have hNc : (Finset.univ.filter (fun j => y j = -σ)).card ≤ (K-1)*(m+1) := by
    have h2 : ctz y (-σ) = (Finset.univ.filter (fun j => y j = -σ)).card := rfl
    have e : ctz y σ - ctz y (-σ) - 1 = m + 1 := by omega
    rw [e] at hsmall
    omega
  have hdis : Disjoint ((Finset.univ.filter (fun j => y j = σ)).erase j0)
      (Finset.univ.filter (fun j => y j = -σ)) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have h1' := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h1)).2
    have h2' := (Finset.mem_filter.mp h2).2
    exact hσn (h1'.symm.trans h2')
  obtain ⟨lab, hl1, hl2⟩ := label_exists K m _ _ hdis hPc hNc
  have memP : ∀ j, j ∈ (Finset.univ.filter (fun j => y j = σ)).erase j0 ↔ (y j = σ ∧ j ≠ j0) := by
    intro j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have memN : ∀ j, j ∈ Finset.univ.filter (fun j => y j = -σ) ↔ y j = -σ := by
    intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have labP : ∀ j, y j = σ → j ≠ j0 → lab j < m + 1 := fun j h1 h2 =>
    hl1 j (Finset.mem_union_left _ ((memP j).mpr ⟨h1, h2⟩))
  have labN : ∀ j, y j = -σ → lab j < m + 1 := fun j h1 =>
    hl1 j (Finset.mem_union_right _ ((memN j).mpr h1))
  let xf : ℕ → Fin n → ℤ := fun i j =>
    if j = j0 ∨ (y j = -σ ∧ lab j = i) then σ
    else if y j = σ ∧ j ≠ j0 ∧ lab j = i then -σ else 0
  have xf_val : ∀ i j, j ≠ j0 → xf i j = if lab j = i then -(y j) else 0 := by
    intro i j hj
    simp only [xf]
    by_cases hl : lab j = i
    · rw [if_pos hl]
      rcases hσ with rfl | rfl <;> rcases hy j with h | h | h <;> simp [h, hj, hl]
    · rw [if_neg hl]
      simp [hj, hl]
  have xf_j0 : ∀ i, xf i j0 = σ := by
    intro i; simp [xf]
  have xf_cube : ∀ i, CubeZ (xf i) := by
    intro i j
    by_cases hj : j = j0
    · rw [hj, xf_j0]; rcases hσ with rfl | rfl <;> omega
    · rw [xf_val i j hj]
      split_ifs
      · rcases hy j with h | h | h <;> omega
      · omega
  have xf_pos : ∀ i, ctz (xf i) σ =
      ((Finset.univ.filter (fun j => y j = -σ)).filter (fun j => lab j = i)).card + 1 := by
    intro i
    unfold ctz
    have e : Finset.univ.filter (fun j => xf i j = σ) =
        insert j0 ((Finset.univ.filter (fun j => y j = -σ)).filter (fun j => lab j = i)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hj : j = j0
      · simp [hj, xf_j0]
      · rw [xf_val i j hj]
        constructor
        · intro h
          right
          by_cases hl : lab j = i
          · rw [if_pos hl] at h
            exact ⟨by omega, hl⟩
          · rw [if_neg hl] at h; exact absurd h.symm hσ0
        · rintro (h | ⟨h1, h2⟩)
          · exact absurd h hj
          · rw [if_pos h2, h1]; ring
    rw [e, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    exact hσn (hyj0.symm.trans h.1)
  have xf_neg : ∀ i, ctz (xf i) (-σ) =
      (((Finset.univ.filter (fun j => y j = σ)).erase j0).filter (fun j => lab j = i)).card := by
    intro i
    unfold ctz
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [memP]
    by_cases hj : j = j0
    · simp [hj, xf_j0, hσn]
    · rw [xf_val i j hj]
      constructor
      · intro h
        by_cases hl : lab j = i
        · rw [if_pos hl] at h
          exact ⟨⟨by omega, hj⟩, hl⟩
        · rw [if_neg hl] at h; exact absurd (by omega : σ = 0) hσ0
      · rintro ⟨⟨h1, -⟩, h2⟩
        rw [if_pos h2, h1]
  have xf_X : ∀ i, i < m + 1 → xf i ∈ X := by
    intro i hi
    obtain ⟨h1, h2⟩ := hl2 i hi
    rw [hX]
    refine ⟨xf_cube i, good_of_sig (xf i) σ hσ ?_ ?_⟩
    · rw [xf_pos, xf_neg, h1]
    · rw [xf_pos]; omega
  have xf_inj : ∀ i, i < m + 1 → ∀ i', i' < m + 1 → xf i = xf i' → i = i' := by
    intro i hi i' hi' he
    by_contra hne
    obtain ⟨h1, -⟩ := hl2 i hi
    have hpos : 0 < (((Finset.univ.filter (fun j => y j = σ)).erase j0).filter
        (fun j => lab j = i)).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    obtain ⟨hjP, hjl⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjy, hjj⟩ := (memP j).mp hjP
    have a1 := xf_val i j hjj
    have a2 := xf_val i' j hjj
    rw [if_pos hjl] at a1
    rw [if_neg (fun h => hne (hjl.symm.trans h))] at a2
    have := congrFun he j
    rw [a1, a2, hjy] at this
    exact hσ0 (by omega)
  have xf_sum : ∀ j, y j + ∑ i ∈ Finset.range (m+1), xf i j =
      ((m:ℤ) + 2) * (if j = j0 then σ else 0) := by
    intro j
    by_cases hj : j = j0
    · rw [if_pos hj, hj, hyj0, Finset.sum_congr rfl (fun i _ => xf_j0 i)]
      simp; ring
    · rw [if_neg hj, Finset.sum_congr rfl (fun i _ => xf_val i j hj), Finset.sum_ite_eq]
      rcases hy j with h | h | h
      · rcases hσ with rfl | rfl
        · rw [if_pos (Finset.mem_range.mpr (labN j (by rw [h])))]; ring
        · rw [if_pos (Finset.mem_range.mpr (labP j h hj))]; ring
      · rw [h]; split_ifs <;> ring
      · rcases hσ with rfl | rfl
        · rw [if_pos (Finset.mem_range.mpr (labP j h hj))]; ring
        · rw [if_pos (Finset.mem_range.mpr (labN j (by rw [h]; norm_num)))]; ring
  let S : Finset (Fin n → ℤ) := (Finset.range (m+1)).image xf
  have hS : S ⊆ X := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact xf_X i (Finset.mem_range.mp hi)
  let w : (Fin n → ℤ) → ℚ := fun v => if v = y then 1/((m:ℚ)+2) else if v ∈ S then 1/((m:ℚ)+2) else 0
  have hmq : (0:ℚ) < (m:ℚ) + 2 := by positivity
  have wsum : ∀ g : (Fin n → ℤ) → ℚ, ∑ v ∈ insert y X, w v * g v =
      (1/((m:ℚ)+2)) * (g y + ∑ i ∈ Finset.range (m+1), g (xf i)) := by
    intro g
    rw [Finset.sum_insert hyX]
    have e1 : w y = 1/((m:ℚ)+2) := by simp [w]
    have e2 : ∑ v ∈ X, w v * g v = ∑ v ∈ X, (if v ∈ S then (1/((m:ℚ)+2)) * g v else 0) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hne : v ≠ y := fun h => hyX (h ▸ hv)
      simp only [w]
      rw [if_neg hne]
      split_ifs <;> ring
    rw [e1, e2, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS,
      Finset.sum_image (fun i hi i' hi' he =>
        xf_inj i (Finset.mem_range.mp hi) i' (Finset.mem_range.mp hi') he),
      ← Finset.mul_sum]
    ring
  refine ⟨fun j => if j = j0 then σ else 0, ?_, ⟨w, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    simp only
    split_ifs
    · rcases hσ with rfl | rfl <;> omega
    · omega
  · intro v _
    simp only [w]
    split_ifs <;> positivity
  · have := wsum (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    field_simp
    ring
  · intro j
    have h1 := wsum (fun v => (v j : ℚ))
    rw [h1]
    have h2 := xf_sum j
    have h3 : ((y j : ℚ) + ∑ i ∈ Finset.range (m+1), (xf i j : ℚ)) =
        ((m:ℚ) + 2) * (((if j = j0 then σ else 0 : ℤ)) : ℚ) := by
      exact_mod_cast h2
    rw [h3]
    field_simp
  · intro hz
    have hg := good_sig hX _ hz σ hσ
    have p1 : 0 < ctz (fun j => if j = j0 then σ else 0) σ := by
      unfold ctz
      apply Finset.card_pos.mpr
      exact ⟨j0, by simp⟩
    have p2 : ctz (fun j => if j = j0 then σ else 0) (-σ) = 0 := by
      unfold ctz
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ h
      simp only at h
      split_ifs at h
      · exact hσn h
      · exact hσ0 (by omega)
    omega
  · intro he
    have hpos : 0 < ((Finset.univ.filter (fun j => y j = σ)).erase j0).card := by omega
    obtain ⟨j1, hj1⟩ := Finset.card_pos.mp hpos
    obtain ⟨h1, h2⟩ := (memP j1).mp hj1
    have := congrFun he j1
    simp only [if_neg h2] at this
    exact hσ0 (by omega)

end cons

def ReqZ {n : ℕ} (K : ℕ) (y : Fin n → ℤ) : Prop :=
  (ctz y 1 = ctz y (-1) ∧ K ≤ ctz y 1) ∨
  (0 < max (ctz y 1) (ctz y (-1)) - min (ctz y 1) (ctz y (-1)) ∧
    (max (ctz y 1) (ctz y (-1)) - min (ctz y 1) (ctz y (-1)) = 1 ∨
      (K-1) * (max (ctz y 1) (ctz y (-1)) - min (ctz y 1) (ctz y (-1)) - 1) <
        min (ctz y 1) (ctz y (-1))))

section fin

variable {n K : ℕ} [DecidableEq (Fin n → ℤ)]

theorem unbal_iff {X : Finset (Fin n → ℤ)} (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z))
    (hK : 0 < K) {y : Fin n → ℤ} (hy : CubeZ y) (hyX : y ∉ X) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hac : ctz y (-σ) < ctz y σ) :
    (∀ z, CubeZ z → HullZ (insert y X) z → z ∈ X ∨ z = y) ↔
      (ctz y σ - ctz y (-σ) = 1 ∨ (K-1) * (ctz y σ - ctz y (-σ) - 1) < ctz y (-σ)) := by
  constructor
  · intro hN
    by_contra hreq
    rw [not_or] at hreq
    obtain ⟨z, hz, hH, hzX, hzy⟩ := not_nec hX hK hy hyX σ hσ (by omega) (by omega)
    rcases hN z hz hH with h | h
    · exact hzX h
    · exact hzy h
  · intro hreq z hz hH
    by_contra hc
    rw [not_or] at hc
    obtain ⟨w, hnn, hsum, hrep⟩ := hH
    have h1 : w y ≠ 1 := fun h => hc.2 (ins_one hyX hnn hsum hrep h)
    have hlt : w y < 1 := lt_of_le_of_ne (ins_le_one hyX hnn hsum).1 h1
    have h0 : 0 < w y := by
      rcases lt_or_eq_of_le (hnn y (Finset.mem_insert_self y X)) with h | h
      · exact h
      · exfalso
        apply hc.1
        have hs := ins_sum hX hy hz hyX hrep 1 (Or.inl rfl)
        rw [← h, zero_mul] at hs
        rw [hX]
        exact ⟨hz, bal_of_sum z hs, ins_small hX hy hyX hnn hsum hrep hlt 1 (Or.inl rfl)⟩
    exact no_mid hX hK hy hz hyX hnn hsum hrep h0 hlt σ hσ hac hreq

theorem nec_iff_req {X : Finset (Fin n → ℤ)} (hX : ∀ z, z ∈ X ↔ (CubeZ z ∧ GoodZ K z))
    (hK : 0 < K) (h2K : 2 * K ≤ n) (y : Fin n → ℤ) (hy : CubeZ y) :
    ((y ∈ X ∧ ¬ HullZ (X.erase y) y) ∨
      (CubeZ y ∧ y ∉ X ∧ ∀ z, CubeZ z → HullZ (insert y X) z → z ∈ X ∨ z = y)) ↔ ReqZ K y := by
  unfold ReqZ
  by_cases hyX : y ∈ X
  · obtain ⟨-, hg1, hg2⟩ := (hX y).mp hyX
    constructor
    · rintro (⟨-, hne⟩ | ⟨-, h, -⟩)
      · left
        refine ⟨hg1, ?_⟩
        by_contra hlt
        exact hne (not_extreme hX h2K hyX (by omega))
      · exact absurd hyX h
    · rintro (⟨-, hk⟩ | ⟨hd, -⟩)
      · exact Or.inl ⟨hyX, extreme_of_full hX hyX (by omega)⟩
      · omega
  · have hng : ¬ GoodZ K y := fun h => hyX ((hX y).mpr ⟨hy, h⟩)
    rcases lt_trichotomy (ctz y 1) (ctz y (-1)) with hlt | heq | hgt
    · have hac : ctz y (-(-1 : ℤ)) < ctz y (-1) := by rw [neg_neg]; exact hlt
      have key := unbal_iff hX hK hy hyX (-1) (Or.inr rfl) hac
      rw [neg_neg] at key
      rw [max_eq_right hlt.le, min_eq_left hlt.le]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, -, hN⟩)
        · exact absurd h hyX
        · right
          have := key.mp hN
          omega
      · rintro (⟨h, -⟩ | ⟨hd, hr⟩)
        · omega
        · right
          refine ⟨hy, hyX, key.mpr ?_⟩
          omega
    · constructor
      · intro _
        left
        refine ⟨heq, ?_⟩
        by_contra hk
        exact hng ⟨heq, by omega⟩
      · intro _
        exact Or.inr ⟨hy, hyX, nec_bal hX hy hyX heq⟩
    · have key := unbal_iff hX hK hy hyX 1 (Or.inl rfl) hgt
      rw [max_eq_left hgt.le, min_eq_right hgt.le]
      constructor
      · rintro (⟨h, -⟩ | ⟨-, -, hN⟩)
        · exact absurd h hyX
        · right
          have := key.mp hN
          omega
      · rintro (⟨h, -⟩ | ⟨hd, hr⟩)
        · omega
        · right
          refine ⟨hy, hyX, key.mpr ?_⟩
          omega

end fin

theorem ctz_inst {n : ℕ} (i : ∀ R : Prop, Decidable R) (z : Fin n → ℤ) (v : ℤ) :
    (@Finset.filter _ (fun k => z k = v) (fun _ => i _) Finset.univ).card = ctz z v := by
  unfold ctz; congr

theorem cube_iff {n : ℕ} (z : Fin n → ℤ) : (∀ i, (z i).natAbs ≤ 1) ↔ CubeZ z := by
  unfold CubeZ
  constructor
  · intro h i; have := h i; omega
  · intro h i; have := h i; omega

theorem zero_good {n K : ℕ} : CubeZ (0 : Fin n → ℤ) ∧ GoodZ K (0 : Fin n → ℤ) := by
  refine ⟨fun i => Or.inr (Or.inl rfl), ?_, ?_⟩
  · unfold ctz; simp
  · unfold ctz; simp

end PEqualNP.Outside.L_lib_2376_aux

open PEqualNP.Outside.L_lib_2376_aux in
theorem PEqualNP.Outside.L_lib_2376 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n K : ℕ, 0 < K → 2*K ≤ n →
  let V := Fin n → ℤ
  let model := fun (accept : V → Prop) =>
    ∃ (m : Fin n → ℕ) (N : ℕ) (bound : Fin N → Fin N → Option ℤ)
      (src dst : (i : Fin n) → Fin (m i) → Fin N) (shift : (i : Fin n) → Fin (m i) → ℤ),
      (∀ label, 0 < m label) ∧ ∀ z, accept z ↔ ∃ H : Fin N → ℤ,
        (∀ u v c, bound u v = some c → H v - H u ≤ c) ∧
        ∀ i j, z i = shift i j + H (dst i j) - H (src i j)
  let cube := fun (z : V) => ∀ i, (z i).natAbs ≤ 1
  let count := fun (z : V) (v : ℤ) => (Finset.univ.filter (fun i => z i = v)).card
  let good := fun (z : V) => count z 1 = count z (-1) ∧ count z 1 ≤ K
  let required := fun (z : V) =>
    let p := count z 1
    let q := count z (-1)
    let d := max p q - min p q
    (p = q ∧ K ≤ p) ∨ (0 < d ∧ (d = 1 ∨ (K-1)*(d-1) < min p q))
  ∀ Q : Finset V, (∀ u ∈ Q, cube u) →
    ((∀ accept, model accept → (∀ x ∈ Q, accept x ↔ good x) →
      ∀ y, cube y → (accept y ↔ good y)) ↔
      ∀ z, cube z → required z → z ∈ Q)) := by
  intro n K hK h2K V model cube count good required Q hQ
  have hcount : ∀ (z : V) (v : ℤ), count z v = ctz z v := fun z v => ctz_inst _ z v
  have hcube : ∀ z : V, cube z ↔ CubeZ z := fun z => cube_iff z
  have hgood : ∀ z : V, good z ↔ GoodZ K z := by
    intro z
    simp only [good, hcount]
    rfl
  have hreq : ∀ z : V, required z ↔ ReqZ K z := by
    intro z
    simp only [required, hcount]
    rfl
  let U : Finset V := Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ))
  have hU : ∀ z : V, z ∈ U ↔ CubeZ z := by
    intro z
    show z ∈ Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ)) ↔ _
    rw [Fintype.mem_piFinset]
    unfold CubeZ
    simp only [Finset.mem_insert, Finset.mem_singleton]
  let X : Finset V := @Finset.filter _ (fun z => GoodZ K z) (fun _ => Classical.propDecidable _) U
  have hX : ∀ z : V, z ∈ X ↔ (CubeZ z ∧ GoodZ K z) := by
    intro z
    show z ∈ @Finset.filter _ (fun z => GoodZ K z) (fun _ => Classical.propDecidable _) U ↔ _
    rw [@Finset.mem_filter _ (fun z => GoodZ K z) (fun _ => Classical.propDecidable _) U z, hU]
  have hQU : Q ⊆ U := fun z hz => (hU z).mpr ((hcube z).mp (hQ z hz))
  have hne : X.Nonempty := ⟨0, (hX 0).mpr zero_good⟩
  have h := mainSibling n U X Q
    (@Finset.filter_subset _ (fun z => GoodZ K z) (fun _ => Classical.propDecidable _) U) hQU hne
    (fun y hy hh => hull_closed X hX y ((hU y).mp hy) hh)
  have hnec := fun (y : V) (hy : CubeZ y) =>
    @nec_iff_req n K (fun a b => Classical.propDecidable (a = b)) X hX hK h2K y hy
  constructor
  · intro hall z hz hr
    have h1 := h.mp (fun accept hm hagree y hy => by
      have := hall accept hm (fun x hx => by
        rw [hagree x hx, hX, hgood]
        exact ⟨fun hh => hh.2, fun hh => ⟨(hcube x).mp (hQ x hx), hh⟩⟩) y ((hcube y).mpr ((hU y).mp hy))
      rw [this, hX, hgood]
      exact ⟨fun hh => ⟨(hU y).mp hy, hh⟩, fun hh => hh.2⟩)
    apply h1 z ((hU z).mpr ((hcube z).mp hz))
    rcases (hnec z ((hcube z).mp hz)).mpr ((hreq z).mp hr) with g1 | ⟨_, g2, g3⟩
    · exact Or.inl g1
    · exact Or.inr ⟨(hU z).mpr ((hcube z).mp hz), g2, fun z' hz' hh => g3 z' ((hU z').mp hz') hh⟩
  · intro hall accept hm hagree y hy
    have h1 := h.mpr (fun z hz hn => by
      apply hall z ((hcube z).mpr ((hU z).mp hz))
      rw [hreq]
      apply (hnec z ((hU z).mp hz)).mp
      rcases hn with g1 | ⟨_, g2, g3⟩
      · exact Or.inl g1
      · exact Or.inr ⟨(hU z).mp hz, g2, fun z' hz' hh => g3 z' ((hU z').mpr hz') hh⟩) accept hm
      (fun x hx => by
        rw [hagree x hx, hX, hgood]
        exact ⟨fun hh => ⟨(hcube x).mp (hQ x hx), hh⟩, fun hh => hh.2⟩) y ((hU y).mpr ((hcube y).mp hy))
    rw [h1, hX, hgood]
    exact ⟨fun hh => hh.2, fun hh => ⟨(hcube y).mp hy, hh⟩⟩
