import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_498
theorem pa_unit (w : ℂ) (hw : ‖w‖ = 1) : w.re * w.re + w.im * w.im = 1 := by
  have := Complex.normSq_eq_norm_sq w
  rw [hw, Complex.normSq_apply] at this
  linarith
theorem pa_ns (w : ℂ) (hw : ‖w‖ = 1) (h : ‖w + 1‖ ≤ 1) : w.re ≤ -1 / 2 := by
  have hu := pa_unit w hw
  have e := Complex.normSq_eq_norm_sq (w + 1)
  have := norm_nonneg (w + 1)
  have e2 : Complex.normSq (w + 1) ≤ 1 := by rw [e]; nlinarith
  rw [Complex.normSq_apply] at e2
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im] at e2
  nlinarith
theorem pa_alg (z : ℂ) (hz : ‖z‖ = 1) (h2 : ‖z ^ 2 + 1‖ ≤ 1) (h3 : ‖z ^ 3 + 1‖ ≤ 1)
    (h4 : ‖z ^ 4 + 1‖ ≤ 1) : z ^ 2 - z + 1 = 0 := by
  have u1 := pa_unit z hz
  have u2 := pa_unit (z ^ 2) (by rw [norm_pow, hz, one_pow])
  have a2 := pa_ns (z ^ 2) (by rw [norm_pow, hz, one_pow]) h2
  have a3 := pa_ns (z ^ 3) (by rw [norm_pow, hz, one_pow]) h3
  have a4 := pa_ns ((z ^ 2) ^ 2) (by rw [norm_pow, norm_pow, hz, one_pow, one_pow])
    (by rw [← pow_mul]; exact h4)
  have r2 : (z ^ 2).re = 2 * z.re * z.re - 1 := by
    simp only [pow_two, Complex.mul_re]; linear_combination (-1 : ℝ) * u1
  have r2i : (z ^ 2).im = 2 * z.re * z.im := by
    simp only [pow_two, Complex.mul_im]; ring
  have r4 : ((z ^ 2) ^ 2).re = 2 * (z ^ 2).re * (z ^ 2).re - 1 := by
    rw [pow_two (z ^ 2), Complex.mul_re]; linear_combination (-1 : ℝ) * u2
  have r3 : (z ^ 3).re = 4 * z.re * z.re * z.re - 3 * z.re := by
    rw [pow_succ, Complex.mul_re, r2, r2i]; linear_combination (-2 * z.re) * u1
  rw [r4] at a4
  rw [r3] at a3
  have hu : (z ^ 2).re = -1 / 2 := by nlinarith
  rw [r2] at hu
  have hx : z.re = 1 / 2 := by
    have h0 : (z.re - 1 / 2) * (z.re + 1 / 2) = 0 := by linear_combination hu / 2
    rcases mul_eq_zero.mp h0 with h | h
    · linarith
    · have : z.re = -1 / 2 := by linarith
      rw [this] at a3
      norm_num at a3
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.zero_re, r2, hx]
    norm_num
  · simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.zero_im, r2i, hx]
    ring
def pa_G {n : ℕ} (s : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun c => s c.1 = c.2)
theorem pa_mem {n : ℕ} (s : Equiv.Perm (Fin n)) (i j : Fin n) : (i, j) ∈ pa_G s ↔ s i = j := by
  simp [pa_G]
theorem pa_c1 {n : ℕ} {d : DecidableEq (Fin n × Fin n)} (s : Equiv.Perm (Fin n)) :
    (pa_G 1 \ pa_G s).card = s.support.card := by
  have e : pa_G 1 \ pa_G s = s.support.image (fun i => (i, i)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, pa_mem, Finset.mem_image, Equiv.Perm.mem_support,
      Prod.mk.injEq, Equiv.Perm.coe_one, id]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨i, h, rfl, rfl⟩
    · rintro ⟨a, h, rfl, rfl⟩
      exact ⟨rfl, h⟩
  rw [e, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
theorem pa_c2 {n : ℕ} {d : DecidableEq (Fin n × Fin n)} (s : Equiv.Perm (Fin n)) :
    (pa_G s \ pa_G 1).card = s.support.card := by
  have e : pa_G s \ pa_G 1 = s.support.image (fun i => (i, s i)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, pa_mem, Finset.mem_image, Equiv.Perm.mem_support,
      Prod.mk.injEq, Equiv.Perm.coe_one, id]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨i, fun e => h e.symm, rfl, rfl⟩
    · rintro ⟨a, h, rfl, rfl⟩
      exact ⟨rfl, fun e => h e.symm⟩
  rw [e, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
theorem pa_o1 {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((A ∩ B) \ (A \ B)) ∪ ((A ∪ B) ∩ (A \ B)) = A := by
  ext c; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
theorem pa_o2 {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((A ∪ B) \ (A \ B)) ∪ ((A ∩ B) ∩ (A \ B)) = B := by
  ext c; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
theorem pa_o3 {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((B ∩ A) \ (A \ B)) ∪ ((B ∪ A) ∩ (A \ B)) = A := by
  ext c; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
theorem pa_o4 {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((B ∪ A) \ (A \ B)) ∪ ((B ∩ A) ∩ (A \ B)) = B := by
  ext c; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
theorem pa_o5 {α : Type*} [DecidableEq α] (X P : Finset α) :
    ((X ∩ X) \ P) ∪ ((X ∪ X) ∩ P) = X := by
  ext c; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
theorem pa_o6 {α : Type*} [DecidableEq α] (X P : Finset α) :
    ((X ∪ X) \ P) ∪ ((X ∩ X) ∩ P) = X := by
  ext c; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
theorem pa_pair {n : ℕ} {d : DecidableEq (Fin n × Fin n)} (z : ℂ)
    (h : ∀ (P : Finset (Fin n × Fin n)) (F : Finset (Finset (Fin n × Fin n))),
        (∀ X ∈ F, ∃ σ : Equiv.Perm (Fin n), ∀ i j, (i,j) ∈ X ↔ σ i = j) →
        (∀ X ∈ F, ∀ Y ∈ F, (X \ Y).card ≤ 4 ∧
          (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
          (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) →
        ‖F.sum (fun X => z^(X ∩ P).card)‖ ≤ 1)
    (s : Equiv.Perm (Fin n)) (h0 : 0 < s.support.card) (h4 : s.support.card ≤ 4) :
    ‖z ^ s.support.card + 1‖ ≤ 1 := by
  obtain rfl : d = instDecidableEqProd := Subsingleton.elim _ _
  have c1 := pa_c1 (d := instDecidableEqProd) s
  have c2 := pa_c2 (d := instDecidableEqProd) s
  have hne : pa_G 1 ≠ pa_G s := by
    intro e
    rw [e, Finset.sdiff_self, Finset.card_empty] at c1
    omega
  have key := h (pa_G 1 \ pa_G s) {pa_G 1, pa_G s} ?_ ?_
  · rw [Finset.sum_pair hne] at key
    have e1 : pa_G 1 ∩ (pa_G 1 \ pa_G s) = pa_G 1 \ pa_G s := by
      ext c; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
    have e2 : pa_G s ∩ (pa_G 1 \ pa_G s) = ∅ := by
      ext c; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]; tauto
    rw [e1, e2, Finset.card_empty, pow_zero, c1] at key
    exact key
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact ⟨1, pa_mem 1⟩
    · exact ⟨s, pa_mem s⟩
  · intro X hX Y hY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY ⊢
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact ⟨by simp, Or.inl (pa_o5 _ _), Or.inl (pa_o6 _ _)⟩
    · exact ⟨by omega, Or.inl (pa_o1 _ _), Or.inr (pa_o2 _ _)⟩
    · exact ⟨by omega, Or.inl (pa_o3 _ _), Or.inr (pa_o4 _ _)⟩
    · exact ⟨by simp, Or.inr (pa_o5 _ _), Or.inr (pa_o6 _ _)⟩
theorem partA :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat, 5 ≤ n →
  let V := Fin n
  let Cell := V × V
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
  ∀ z : ℂ, ‖z‖ = 1 →
    let cert := fun (b : Nat) =>
      ∀ (P : Finset Cell) (F : Finset (Finset Cell)),
        (∀ X ∈ F, legal X) →
        (∀ X ∈ F, ∀ Y ∈ F, (X \ Y).card ≤ b ∧
          (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
          (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) →
        ‖F.sum (fun X => z^(X ∩ P).card)‖ ≤ 1
    cert 4 → z^2-z+1=0 := by
  intro n hn V Cell legal z hz cert h4
  have q0 : 0 < n := by omega
  have q1 : 1 < n := by omega
  have q2 : 2 < n := by omega
  have q3 : 3 < n := by omega
  let a : Fin n := ⟨0, q0⟩
  let b : Fin n := ⟨1, q1⟩
  let c : Fin n := ⟨2, q2⟩
  let e : Fin n := ⟨3, q3⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have nd3 : [a, b, c].Nodup := by simp [a, b, c, Fin.ext_iff]
  have nd4 : [a, b, c, e].Nodup := by simp [a, b, c, e, Fin.ext_iff]
  have hce : c ≠ e := by simp [c, e, Fin.ext_iff]
  have k2 : (Equiv.swap a b).support.card = 2 := Equiv.Perm.card_support_swap hab
  have k3 : (Equiv.swap a b * Equiv.swap b c).support.card = 3 := by
    rw [Equiv.Perm.support_swap_mul_swap nd3]
    exact Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have k4 : (Equiv.swap a b * Equiv.swap c e).support.card = 4 := by
    rw [(Equiv.Perm.disjoint_swap_swap nd4).card_support_mul, Equiv.Perm.card_support_swap hab,
      Equiv.Perm.card_support_swap hce]
  have p2 := pa_pair z h4 (Equiv.swap a b) (by omega) (by omega)
  have p3 := pa_pair z h4 (Equiv.swap a b * Equiv.swap b c) (by omega) (by omega)
  have p4 := pa_pair z h4 (Equiv.swap a b * Equiv.swap c e) (by omega) (by omega)
  rw [k2] at p2
  rw [k3] at p3
  rw [k4] at p4
  exact pa_alg z hz p2 p3 p4
theorem pb_top {α : Type*} {dα : DecidableEq α} (F : Finset (Finset α)) (P : Finset α) (n : ℕ)
    (hc : ∀ X ∈ F, X.card = n)
    (hj : ∀ X ∈ F, ∀ Y ∈ F, (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F)
    (t : Finset α) (ht : t ∈ F) (hmin : ∀ X ∈ F, (t ∩ P).card ≤ (X ∩ P).card)
    (X : Finset α) (hX : X ∈ F) : t ∩ P ⊆ X ∧ X \ P ⊆ t := by
  have hJ := hj t ht X hX
  have h1 : (((t ∪ X) \ P) ∪ ((t ∩ X) ∩ P)) ∩ P = (t ∩ X) ∩ P := by
    ext c; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have h2 := hmin _ hJ
  rw [h1] at h2
  have h3 : (t ∩ X) ∩ P = t ∩ P := Finset.eq_of_subset_of_card_le (by
    intro c; simp only [Finset.mem_inter]; tauto) h2
  have h4 : t ∩ P ⊆ X := by
    intro c hc'; rw [← h3] at hc'; simp only [Finset.mem_inter] at hc'; exact hc'.1.2
  refine ⟨h4, ?_⟩
  have h5 : t ⊆ ((t ∪ X) \ P) ∪ ((t ∩ X) ∩ P) := by
    intro c hct
    by_cases hcP : c ∈ P
    · have := h4 (Finset.mem_inter.2 ⟨hct, hcP⟩)
      simp [hct, hcP, this]
    · simp [hct, hcP]
  have h6 := Finset.eq_of_subset_of_card_le h5 (by rw [hc _ hJ, hc _ ht])
  intro c hc'
  rw [h6]
  simp only [Finset.mem_sdiff] at hc'
  simp [hc'.1, hc'.2]
theorem pb_bot {α : Type*} {dα : DecidableEq α} (F : Finset (Finset α)) (P : Finset α) (n : ℕ)
    (hc : ∀ X ∈ F, X.card = n)
    (hm : ∀ X ∈ F, ∀ Y ∈ F, (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F)
    (b : Finset α) (hb : b ∈ F) (hmax : ∀ X ∈ F, (X ∩ P).card ≤ (b ∩ P).card)
    (X : Finset α) (hX : X ∈ F) : X ∩ P ⊆ b ∧ b \ P ⊆ X := by
  have hM := hm b hb X hX
  have h1 : (((b ∩ X) \ P) ∪ ((b ∪ X) ∩ P)) ∩ P = (b ∪ X) ∩ P := by
    ext c; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have h2 := hmax _ hM
  rw [h1] at h2
  have h3 : b ∩ P = (b ∪ X) ∩ P := Finset.eq_of_subset_of_card_le (by
    intro c; simp only [Finset.mem_inter, Finset.mem_union]; tauto) h2
  have h4 : X ∩ P ⊆ b := by
    intro c hc'
    have : c ∈ (b ∪ X) ∩ P := by
      simp only [Finset.mem_inter, Finset.mem_union] at hc' ⊢; tauto
    rw [← h3] at this; exact (Finset.mem_inter.1 this).1
  refine ⟨h4, ?_⟩
  have h5 : ((b ∩ X) \ P) ∪ ((b ∪ X) ∩ P) ⊆ b := by
    intro c hcM
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hcM
    rcases hcM with ⟨⟨h, _⟩, _⟩ | ⟨h | h, hP⟩
    · exact h
    · exact h
    · exact h4 (Finset.mem_inter.2 ⟨h, hP⟩)
  have h6 := Finset.eq_of_subset_of_card_le h5 (by rw [hc _ hM, hc _ hb])
  intro c hc'
  simp only [Finset.mem_sdiff] at hc'
  have : c ∈ ((b ∩ X) \ P) ∪ ((b ∪ X) ∩ P) := by rw [h6]; exact hc'.1
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at this
  tauto
theorem pb_inj {α : Type*} {dα : DecidableEq α} (P X Y : Finset α) (n : ℕ)
    (hX : X.card = n) (hY : Y.card = n) (hJ : (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)).card = n)
    (h : X ∩ P = Y ∩ P) : X = Y := by
  have e1 : (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) \ P = (X ∪ Y) \ P := by
    ext c; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
  have e2 : (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∩ P = X ∩ P := by
    ext c
    have := Finset.ext_iff.1 h c
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at this ⊢; tauto
  have cJ := Finset.card_sdiff_add_card_inter (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) P
  have cX := Finset.card_sdiff_add_card_inter X P
  have cY := Finset.card_sdiff_add_card_inter Y P
  rw [e1, e2, hJ] at cJ
  rw [hX] at cX
  rw [hY, ← h] at cY
  have s1 : X \ P ⊆ (X ∪ Y) \ P := by
    intro c; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have s2 : Y \ P ⊆ (X ∪ Y) \ P := by
    intro c; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hXP := Finset.eq_of_subset_of_card_le s1 (by omega)
  have hYP := Finset.eq_of_subset_of_card_le s2 (by omega)
  ext c
  by_cases hcP : c ∈ P
  · have := Finset.ext_iff.1 h c
    simp only [Finset.mem_inter, hcP, and_true] at this
    exact this
  · have h1 := Finset.ext_iff.1 hXP c
    have h2 := Finset.ext_iff.1 hYP c
    simp only [Finset.mem_sdiff, hcP, not_false_eq_true, and_true] at h1 h2
    exact h1.trans h2.symm
theorem pb_ne1 {n : ℕ} {dα : DecidableEq (Fin n × Fin n)} (X Y : Finset (Fin n × Fin n))
    (σ τ : Equiv.Perm (Fin n)) (hX : ∀ i j, (i, j) ∈ X ↔ σ i = j)
    (hY : ∀ i j, (i, j) ∈ Y ↔ τ i = j) : (X \ Y).card ≠ 1 := by
  intro h
  obtain ⟨⟨i, j⟩, hc⟩ := Finset.card_eq_one.1 h
  have hi : (i, j) ∈ X \ Y := by rw [hc]; exact Finset.mem_singleton_self _
  rw [Finset.mem_sdiff, hX, hY] at hi
  have hk : (σ.symm (τ i), τ i) ∈ X \ Y := by
    rw [Finset.mem_sdiff, hX, hY]
    refine ⟨by simp, ?_⟩
    intro h2
    have h3 := τ.injective h2
    have e : σ (σ.symm (τ i)) = τ i := by simp
    rw [h3] at e
    exact hi.2 (by rw [← e]; exact hi.1)
  rw [hc, Finset.mem_singleton] at hk
  exact hi.2 (congrArg Prod.snd hk)
theorem pb_card {n : ℕ} (X : Finset (Fin n × Fin n)) (σ : Equiv.Perm (Fin n))
    (hX : ∀ i j, (i, j) ∈ X ↔ σ i = j) : X.card = n := by
  have : X = Finset.univ.map ⟨fun i => (i, σ i), fun a b h => congrArg Prod.fst h⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, hX]
    constructor
    · rintro rfl; exact ⟨i, rfl⟩
    · rintro ⟨k, hk⟩
      have h1 : k = i := congrArg Prod.fst hk
      have h2 : σ k = j := congrArg Prod.snd hk
      subst h1
      exact h2
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
theorem pb_core {α : Type*} {dα : DecidableEq α} (F : Finset (Finset α)) (P : Finset α) (n : ℕ)
    (z : ℂ) (hz1 : ‖z‖ = 1) (hz : z^2 - z + 1 = 0)
    (hc : ∀ X ∈ F, X.card = n)
    (h1 : ∀ X ∈ F, ∀ Y ∈ F, (X \ Y).card ≠ 1)
    (h4 : ∀ X ∈ F, ∀ Y ∈ F, (X \ Y).card ≤ 4)
    (hm : ∀ X ∈ F, ∀ Y ∈ F, (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F)
    (hj : ∀ X ∈ F, ∀ Y ∈ F, (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) :
    ‖F.sum (fun X => z^(X ∩ P).card)‖ ≤ 1 := by
  rcases F.eq_empty_or_nonempty with hF | hF
  · simp [hF]
  obtain ⟨t, ht, htmin⟩ := Finset.exists_min_image F (fun X => (X ∩ P).card) hF
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image F (fun X => (X ∩ P).card) hF
  have HT := pb_top F P n hc hj t ht htmin
  have HB := pb_bot F P n hc hm b hb hbmax
  have fgen : ∀ X ∈ F, X ∩ P = (t ∩ P) ∪ (X \ t) := by
    intro X hX
    obtain ⟨a1, a2⟩ := HT X hX
    ext c
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hcX, hcP⟩
      by_cases hct : c ∈ t
      · exact Or.inl ⟨hct, hcP⟩
      · exact Or.inr ⟨hcX, hct⟩
    · rintro (⟨hct, hcP⟩ | ⟨hcX, hct⟩)
      · exact ⟨a1 (Finset.mem_inter.2 ⟨hct, hcP⟩), hcP⟩
      · refine ⟨hcX, ?_⟩
        by_contra hcP; exact hct (a2 (Finset.mem_sdiff.2 ⟨hcX, hcP⟩))
  have he : ∀ X ∈ F, (X ∩ P).card = (t ∩ P).card + (X \ t).card := by
    intro X hX
    rw [fgen X hX]
    apply Finset.card_union_of_disjoint
    rw [Finset.disjoint_left]
    intro c h1c h2c
    exact (Finset.mem_sdiff.1 h2c).2 (Finset.mem_inter.1 h1c).1
  have hd : ∀ X ∈ F, (b ∩ P).card = (X ∩ P).card + (b \ X).card := by
    intro X hX
    obtain ⟨a1, a2⟩ := HB X hX
    have e1 : (b ∩ P) ∩ X = X ∩ P := by
      ext c; constructor
      · intro h; simp only [Finset.mem_inter] at h ⊢; exact ⟨h.2, h.1.2⟩
      · intro h; have := a1 h; simp only [Finset.mem_inter] at h ⊢; exact ⟨⟨this, h.2⟩, h.1⟩
    have e2 : (b ∩ P) \ X = b \ X := by
      ext c; simp only [Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · intro h; exact ⟨h.1.1, h.2⟩
      · intro h; refine ⟨⟨h.1, ?_⟩, h.2⟩
        by_contra hcP; exact h.2 (a2 (Finset.mem_sdiff.2 ⟨h.1, hcP⟩))
    have := Finset.card_inter_add_card_sdiff (b ∩ P) X
    rw [e1, e2] at this; omega
  obtain ⟨r, hr⟩ : ∃ r, r = (b \ t).card := ⟨_, rfl⟩
  have hsum : ∀ X ∈ F, (X \ t).card + (b \ X).card = r := by
    intro X hX
    have := he X hX; have := hd X hX; have := he b hb; omega
  have hr4 : r ≤ 4 := hr ▸ h4 b hb t ht
  have hr1 : r ≠ 1 := hr ▸ h1 b hb t ht
  have het : ∀ X ∈ F, (X \ t).card = 0 → X = t := by
    intro X hX h0
    have hs : X ⊆ t := by
      intro c hcX; by_contra hct
      have : c ∈ X \ t := Finset.mem_sdiff.2 ⟨hcX, hct⟩
      rw [Finset.card_eq_zero.1 h0] at this; simp at this
    exact Finset.eq_of_subset_of_card_le hs (by rw [hc X hX, hc t ht])
  have hdb : ∀ X ∈ F, (b \ X).card = 0 → X = b := by
    intro X hX h0
    have hs : b ⊆ X := by
      intro c hcb; by_contra hcX
      have : c ∈ b \ X := Finset.mem_sdiff.2 ⟨hcb, hcX⟩
      rw [Finset.card_eq_zero.1 h0] at this; simp at this
    exact (Finset.eq_of_subset_of_card_le hs (by rw [hc X hX, hc b hb])).symm
  have htri : ∀ X ∈ F, X = t ∨ X = b ∨ (r = 4 ∧ (X \ t).card = 2) := by
    intro X hX
    have a := hsum X hX
    have b1 := h1 X hX t ht
    have b2 := h1 b hb X hX
    by_cases e0 : (X \ t).card = 0
    · exact Or.inl (het X hX e0)
    by_cases d0 : (b \ X).card = 0
    · exact Or.inr (Or.inl (hdb X hX d0))
    right; right; omega
  have hdisj : ∀ X ∈ F, ∀ Y ∈ F, (X \ t).card = 2 → (Y \ t).card = 2 → X ≠ Y →
      Disjoint (X \ t) (Y \ t) := by
    intro X hX Y hY hX2 hY2 hXY
    have hJ := hj X hX Y hY
    obtain ⟨x1, x2⟩ := HT X hX
    obtain ⟨y1, y2⟩ := HT Y hY
    have eJ : (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) \ t = (X \ t) ∩ (Y \ t) := by
      ext c
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨h | h, hct⟩
        · exfalso
          rcases h.1 with h' | h'
          · exact hct (x2 (Finset.mem_sdiff.2 ⟨h', h.2⟩))
          · exact hct (y2 (Finset.mem_sdiff.2 ⟨h', h.2⟩))
        · exact ⟨⟨h.1.1, hct⟩, ⟨h.1.2, hct⟩⟩
      · rintro ⟨⟨hcX, hct⟩, ⟨hcY, -⟩⟩
        have hcP : c ∈ P := by
          by_contra hcP; exact hct (x2 (Finset.mem_sdiff.2 ⟨hcX, hcP⟩))
        exact ⟨Or.inr ⟨⟨hcX, hcY⟩, hcP⟩, hct⟩
    have hJ1 := h1 _ hJ t ht
    rw [eJ] at hJ1
    have hle := Finset.card_le_card (Finset.inter_subset_left : (X \ t) ∩ (Y \ t) ⊆ X \ t)
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hpos : 0 < ((X \ t) ∩ (Y \ t)).card :=
      Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    have eX : (X \ t) ∩ (Y \ t) = X \ t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have eY : (X \ t) ∩ (Y \ t) = Y \ t :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    apply hXY
    apply pb_inj P X Y n (hc X hX) (hc Y hY) (hc _ hJ)
    rw [fgen X hX, fgen Y hY, ← eX, eY]
  have hS : F.sum (fun X => z^(X ∩ P).card) = z^(t ∩ P).card * F.sum (fun X => z^(X \ t).card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun X hX => ?_)
    rw [he X hX, pow_add]
  rw [hS, norm_mul, norm_pow, hz1, one_pow, one_mul]
  rw [← Finset.add_sum_erase F _ ht, Finset.sdiff_self, Finset.card_empty, pow_zero]
  by_cases r0 : r = 0
  · have hE : F.erase t = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro X hX
      rw [Finset.mem_erase] at hX
      rcases htri X hX.2 with h | h | h
      · exact hX.1 h
      · exact hX.1 (h.trans (het b hb (by rw [← hr]; exact r0)))
      · omega
    rw [hE]; simp
  have hbt : b ≠ t := by
    intro h; apply r0; rw [hr, h, Finset.sdiff_self, Finset.card_empty]
  have hbmem : b ∈ F.erase t := Finset.mem_erase.2 ⟨hbt, hb⟩
  have hG : ∀ X ∈ (F.erase t).erase b, r = 4 ∧ (X \ t).card = 2 := by
    intro X hX
    simp only [Finset.mem_erase] at hX
    rcases htri X hX.2.2 with h | h | h
    · exact absurd h hX.2.1
    · exact absurd h hX.1
    · exact h
  have hmemF : ∀ X ∈ (F.erase t).erase b, X ∈ F :=
    fun X hX => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX)
  have hGs : ((F.erase t).erase b).sum (fun X => z^(X \ t).card)
      = (((F.erase t).erase b).card : ℂ) * z^2 := by
    calc _ = ((F.erase t).erase b).sum (fun _ => z^2) :=
          Finset.sum_congr rfl (fun X hX => by rw [(hG X hX).2])
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hGc : r ≠ 4 → ((F.erase t).erase b).card = 0 := by
    intro h
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro X hX
    exact h (hG X hX).1
  have hG2 : ((F.erase t).erase b).card ≤ 2 := by
    rcases ((F.erase t).erase b).eq_empty_or_nonempty with hE | ⟨X0, hX0⟩
    · rw [hE]; simp
    have r4 : r = 4 := (hG X0 hX0).1
    have hpd : (((F.erase t).erase b : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint
        (fun X => X \ t) := by
      intro X hX Y hY hXY
      have hX' := Finset.mem_coe.1 hX
      have hY' := Finset.mem_coe.1 hY
      exact hdisj X (hmemF X hX') Y (hmemF Y hY') (hG X hX').2 (hG Y hY').2 hXY
    have hcu := Finset.card_biUnion hpd
    have hsub : ((F.erase t).erase b).biUnion (fun X => X \ t) ⊆ b \ t := by
      intro c hc'
      rw [Finset.mem_biUnion] at hc'
      obtain ⟨X, hX, hcX⟩ := hc'
      rw [Finset.mem_sdiff] at hcX ⊢
      refine ⟨?_, hcX.2⟩
      have hXF := hmemF X hX
      have hcP : c ∈ P := by
        by_contra hcP; exact hcX.2 ((HT X hXF).2 (Finset.mem_sdiff.2 ⟨hcX.1, hcP⟩))
      exact (HB X hXF).1 (Finset.mem_inter.2 ⟨hcX.1, hcP⟩)
    have hle := Finset.card_le_card hsub
    rw [hcu, Finset.sum_congr rfl (fun X hX => (hG X hX).2), Finset.sum_const,
      smul_eq_mul] at hle
    omega
  rw [← Finset.add_sum_erase (F.erase t) _ hbmem, hGs, ← hr]
  have z4 : z^4 = -z := by linear_combination (z^2 + z) * hz
  have : r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases this with h | h | h
  · rw [hGc (by omega), h]
    have e : (1 : ℂ) + (z^2 + ((0 : ℕ) : ℂ) * z^2) = z := by
      push_cast; linear_combination hz
    rw [e, hz1]
  · rw [hGc (by omega), h]
    have e : (1 : ℂ) + (z^3 + ((0 : ℕ) : ℂ) * z^2) = 0 := by
      push_cast; linear_combination (z + 1) * hz
    rw [e, norm_zero]; norm_num
  · rw [h]
    have hz2 : ‖z^2‖ = 1 := by rw [norm_pow, hz1, one_pow]
    obtain ⟨c, hcG⟩ : ∃ c, c = ((F.erase t).erase b).card := ⟨_, rfl⟩
    rw [← hcG]
    rw [← hcG] at hG2
    interval_cases c
    · have e : (1 : ℂ) + (z^4 + ((0 : ℕ) : ℂ) * z^2) = -(z^2) := by
        push_cast; linear_combination hz + z4
      rw [e, norm_neg, hz2]
    · have e : (1 : ℂ) + (z^4 + ((1 : ℕ) : ℂ) * z^2) = 0 := by
        push_cast; linear_combination hz + z4
      rw [e, norm_zero]; norm_num
    · have e : (1 : ℂ) + (z^4 + ((2 : ℕ) : ℂ) * z^2) = z^2 := by
        push_cast; linear_combination hz + z4
      rw [e, hz2]
theorem partB :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat, 5 ≤ n →
  let V := Fin n
  let Cell := V × V
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
  ∀ z : ℂ, ‖z‖ = 1 →
    let cert := fun (b : Nat) =>
      ∀ (P : Finset Cell) (F : Finset (Finset Cell)),
        (∀ X ∈ F, legal X) →
        (∀ X ∈ F, ∀ Y ∈ F, (X \ Y).card ≤ b ∧
          (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
          (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) →
        ‖F.sum (fun X => z^(X ∩ P).card)‖ ≤ 1
    z^2-z+1=0 → cert 4 := by
  intro n _ V Cell legal z hz1 cert hz P F hleg hF
  exact pb_core F P n z hz1 hz
    (fun X hX => by obtain ⟨σ, hσ⟩ := hleg X hX; exact pb_card X σ hσ)
    (fun X hX Y hY => by
      obtain ⟨σ, hσ⟩ := hleg X hX
      obtain ⟨τ, hτ⟩ := hleg Y hY
      exact pb_ne1 X Y σ τ hσ hτ)
    (fun X hX Y hY => (hF X hX Y hY).1) (fun X hX Y hY => (hF X hX Y hY).2.1)
    (fun X hX Y hY => (hF X hX Y hY).2.2)
def pc_G {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun c => σ c.1 = c.2)
theorem pc_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (i, j) ∈ pc_G σ ↔ σ i = j := by
  simp [pc_G]
theorem pc_card1 {n : ℕ} {inst : DecidableEq (Fin n × Fin n)} (σ : Equiv.Perm (Fin n)) :
    (pc_G 1 \ pc_G σ).card = σ.support.card := by
  have h : pc_G 1 \ pc_G σ = σ.support.image (fun i => (i, i)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_sdiff, pc_mem, Finset.mem_image, Equiv.Perm.mem_support,
      Equiv.Perm.coe_one, id_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      subst h1
      exact ⟨a, h2, rfl, rfl⟩
    · rintro ⟨i, h1, rfl, rfl⟩
      exact ⟨rfl, h1⟩
  rw [h, Finset.card_image_of_injective]
  intro x y hxy
  exact (Prod.mk.injEq _ _ _ _ ▸ hxy).1
theorem pc_card2 {n : ℕ} {inst : DecidableEq (Fin n × Fin n)} (σ : Equiv.Perm (Fin n)) :
    (pc_G σ \ pc_G 1).card = σ.support.card := by
  have h : pc_G σ \ pc_G 1 = σ.support.image (fun i => (i, σ i)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_sdiff, pc_mem, Finset.mem_image, Equiv.Perm.mem_support,
      Equiv.Perm.coe_one, id_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      subst h1
      exact ⟨a, Ne.symm h2, rfl, rfl⟩
    · rintro ⟨i, h1, rfl, rfl⟩
      exact ⟨rfl, Ne.symm h1⟩
  rw [h, Finset.card_image_of_injective]
  intro x y hxy
  exact (Prod.mk.injEq _ _ _ _ ▸ hxy).1
theorem pc_supp {n : ℕ} (L : ℕ) (h2 : 2 ≤ L) (hLn : L ≤ n) :
    (Fin.cycleRange (⟨L - 1, by omega⟩ : Fin n)).support.card = L := by
  have : NeZero n := ⟨by omega⟩
  have h0 : (⟨L - 1, by omega⟩ : Fin n) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  rw [← Equiv.Perm.sum_cycleType, Fin.cycleType_cycleRange h0]
  simp
  omega
theorem pc_s1 {α : Type} [DecidableEq α] (X Y : Finset α) :
    ((X ∩ Y) \ (X \ Y)) ∪ ((X ∪ Y) ∩ (X \ Y)) = X := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto
theorem pc_s2 {α : Type} [DecidableEq α] (X Y : Finset α) :
    ((X ∪ Y) \ (X \ Y)) ∪ ((X ∩ Y) ∩ (X \ Y)) = Y := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto
theorem pc_s3 {α : Type} [DecidableEq α] (X Y : Finset α) :
    ((Y ∩ X) \ (X \ Y)) ∪ ((Y ∪ X) ∩ (X \ Y)) = X := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto
theorem pc_s4 {α : Type} [DecidableEq α] (X Y : Finset α) :
    ((Y ∪ X) \ (X \ Y)) ∪ ((Y ∩ X) ∩ (X \ Y)) = Y := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto
theorem pc_s5 {α : Type} [DecidableEq α] (A P : Finset α) :
    ((A ∩ A) \ P) ∪ ((A ∪ A) ∩ P) = A := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto
theorem pc_s6 {α : Type} [DecidableEq α] (A P : Finset α) :
    ((A ∪ A) \ P) ∪ ((A ∩ A) ∩ P) = A := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto
theorem pc_s7 {α : Type} [DecidableEq α] (X Y : Finset α) :
    X ∩ (X \ Y) = X \ Y := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  tauto
theorem pc_s8 {α : Type} [DecidableEq α] (X Y : Finset α) :
    Y ∩ (X \ Y) = ∅ := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
  tauto
theorem pc_main {n : ℕ} {inst : DecidableEq (Fin n × Fin n)} (z : ℂ) (L : ℕ)
    (h2 : 2 ≤ L) (h5 : L ≤ 5) (hLn : L ≤ n)
    (h : ∀ (P : Finset (Fin n × Fin n)) (F : Finset (Finset (Fin n × Fin n))),
      (∀ X ∈ F, ∃ σ : Equiv.Perm (Fin n), ∀ i j, (i, j) ∈ X ↔ σ i = j) →
      (∀ X ∈ F, ∀ Y ∈ F, (X \ Y).card ≤ 5 ∧
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) →
      ‖F.sum (fun X => z ^ (X ∩ P).card)‖ ≤ 1) :
    ‖1 + z ^ L‖ ≤ 1 := by
  set σ := Fin.cycleRange (⟨L - 1, by omega⟩ : Fin n) with hσ
  have hs : σ.support.card = L := pc_supp L h2 hLn
  set X := pc_G (1 : Equiv.Perm (Fin n)) with hX
  set Y := pc_G σ with hY
  have c1 : (X \ Y).card = L := by rw [hX, hY, pc_card1, hs]
  have c2 : (Y \ X).card = L := by rw [hX, hY, pc_card2, hs]
  have hne : X ≠ Y := by
    intro e
    rw [e, Finset.sdiff_self, Finset.card_empty] at c1
    omega
  have key := h (X \ Y) {X, Y} ?_ ?_
  · rw [Finset.sum_pair hne, pc_s7, pc_s8, c1, Finset.card_empty, pow_zero, add_comm] at key
    exact key
  · intro A hA
    rw [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact ⟨1, pc_mem 1⟩
    · exact ⟨σ, pc_mem σ⟩
  · intro A hA B hB
    rw [Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · refine ⟨by simp, ?_, ?_⟩
      · rw [pc_s5]; simp
      · rw [pc_s6]; simp
    · refine ⟨by omega, ?_, ?_⟩
      · rw [pc_s1]; simp
      · rw [pc_s2]; simp
    · refine ⟨by omega, ?_, ?_⟩
      · rw [pc_s3]; simp
      · rw [pc_s4]; simp
    · refine ⟨by simp, ?_, ?_⟩
      · rw [pc_s5]; simp
      · rw [pc_s6]; simp
theorem pc_re (w : ℂ) (hw : ‖w‖ = 1) (h : ‖1 + w‖ ≤ 1) : w.re ≤ -1 / 2 := by
  have e1 : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have e2 : ‖1 + w‖ ^ 2 = (1 + w.re) * (1 + w.re) + w.im * w.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
  have h0 : 0 ≤ ‖1 + w‖ := norm_nonneg _
  have h3 : ‖1 + w‖ ^ 2 ≤ 1 := by nlinarith
  rw [hw] at e1
  nlinarith
theorem pc_exists (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ L : ℕ, 2 ≤ L ∧ L ≤ 5 ∧ 1 < ‖1 + z ^ L‖ := by
  by_contra hc
  simp only [not_exists, not_and, not_lt] at hc
  have hp : ∀ L : ℕ, ‖z ^ L‖ = 1 := fun L => by rw [norm_pow, hz, one_pow]
  have r2 := pc_re _ (hp 2) (hc 2 (by norm_num) (by norm_num))
  have r3 := pc_re _ (hp 3) (hc 3 (by norm_num) (by norm_num))
  have r4 := pc_re _ (hp 4) (hc 4 (by norm_num) (by norm_num))
  have r5 := pc_re _ (hp 5) (hc 5 (by norm_num) (by norm_num))
  have hab : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz]; norm_num
  set a := z.re with ha
  set b := z.im with hb
  have e2 : (z ^ 2).re = a ^ 2 - b ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re]; ring
  have e3 : (z ^ 3).re = a ^ 3 - 3 * a * b ^ 2 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
  have e4 : (z ^ 4).re = a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]; ring
  have e5 : (z ^ 5).re = a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    ring
  rw [e2] at r2
  rw [e3] at r3
  rw [e4] at r4
  rw [e5] at r5
  have hu4 : 2 * (a ^ 2 - b ^ 2) ^ 2 - 1 ≤ -1 / 2 := by
    have : a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4 = 2 * (a ^ 2 - b ^ 2) ^ 2 - (a * a + b * b) ^ 2 := by
      ring
    rw [this, hab] at r4
    linarith
  have hu : a ^ 2 - b ^ 2 = -1 / 2 := by nlinarith
  have ha2 : a ^ 2 = 1 / 4 := by nlinarith
  have hb2 : b ^ 2 = 3 / 4 := by nlinarith
  have hfac : (a - 1 / 2) * (a + 1 / 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h | h
  · have ha' : a = 1 / 2 := by linarith
    have hb4 : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [hb4, hb2, ha'] at r5
    norm_num at r5
  · have ha' : a = -1 / 2 := by linarith
    rw [hb2, ha'] at r3
    norm_num at r3
theorem partC :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat, 5 ≤ n →
  let V := Fin n
  let Cell := V × V
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
  ∀ z : ℂ, ‖z‖ = 1 →
    let cert := fun (b : Nat) =>
      ∀ (P : Finset Cell) (F : Finset (Finset Cell)),
        (∀ X ∈ F, legal X) →
        (∀ X ∈ F, ∀ Y ∈ F, (X \ Y).card ≤ b ∧
          (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
          (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) →
        ‖F.sum (fun X => z^(X ∩ P).card)‖ ≤ 1
    ¬ cert 5 := by
  intro n hn V Cell legal z hz cert hc
  obtain ⟨L, h2, h5, hL⟩ := pc_exists z hz
  have := pc_main z L h2 h5 (by omega) hc
  exact absurd this (not_le.mpr hL)
end PEqualNP.Outside.L_pcx_498
theorem PEqualNP.Outside.L_pcx_498 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : Nat, 5 ≤ n →
  let V := Fin n
  let Cell := V × V
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
  ∀ z : ℂ, ‖z‖ = 1 →
    let cert := fun (b : Nat) =>
      ∀ (P : Finset Cell) (F : Finset (Finset Cell)),
        (∀ X ∈ F, legal X) →
        (∀ X ∈ F, ∀ Y ∈ F, (X \ Y).card ≤ b ∧
          (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
          (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) →
        ‖F.sum (fun X => z^(X ∩ P).card)‖ ≤ 1
    (cert 4 ↔ z^2-z+1=0) ∧ ¬ cert 5 :=
  fun n hn z hz => ⟨⟨PEqualNP.Outside.L_pcx_498.partA n hn z hz, PEqualNP.Outside.L_pcx_498.partB n hn z hz⟩, PEqualNP.Outside.L_pcx_498.partC n hn z hz⟩
