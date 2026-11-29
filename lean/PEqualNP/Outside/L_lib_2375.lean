import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2375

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

end PEqualNP.Outside.L_lib_2375

theorem PEqualNP.Outside.L_lib_2375 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  exact PEqualNP.Outside.L_lib_2375.main (d := fun a b => Classical.propDecidable (a = b))
    U X Q hXU hQU hconv
