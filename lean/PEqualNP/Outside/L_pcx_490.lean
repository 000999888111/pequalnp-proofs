import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_490
def pa_wt (x y : ℕ) : ℕ := if x + y = 1 then 1 else 2
def pa_W (n : ℕ) (κ : ℕ → Fin n → ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∏ t ∈ Finset.range (n/2),
    (if h : 2*t+1 < n then pa_wt (κ t (σ ⟨2*t, by omega⟩)) (κ t (σ ⟨2*t+1, h⟩)) else 1)
lemma pa_wt_self (x : ℕ) : pa_wt x x = 2 := by
  unfold pa_wt; split_ifs with h <;> omega
lemma pa_wt_add (x y : ℕ) : pa_wt x y + (if x + y = 1 then 1 else 0) = 2 := by
  unfold pa_wt; split_ifs <;> omega
lemma pa_ind (x y : ℕ) : (if x + y = 1 then 1 else 0 : ℕ) =
    (if x = 0 then 1 else 0) * (if y = 1 then 1 else 0) +
    (if x = 1 then 1 else 0) * (if y = 0 then 1 else 0) := by
  split_ifs <;> omega
lemma pa_X {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℕ) :
    ∃ A B : ℕ, A + B ≤ Fintype.card α ∧
      (∑ a, ∑ b ∈ Finset.univ.erase a, pa_wt (g a) (g b)) + 2 * Fintype.card α + 2*A*B
        = 2 * Fintype.card α * Fintype.card α := by
  refine ⟨∑ a, (if g a = 0 then 1 else 0), ∑ a, (if g a = 1 then 1 else 0), ?_, ?_⟩
  · calc _ = ∑ a, ((if g a = 0 then 1 else 0) + (if g a = 1 then 1 else 0)) := by
          rw [Finset.sum_add_distrib]
      _ ≤ ∑ _a : α, 1 := Finset.sum_le_sum (fun a _ => by split_ifs <;> omega)
      _ = _ := by simp
  · have h1 : ∀ a, ∑ b ∈ Finset.univ.erase a, pa_wt (g a) (g b) + 2 = ∑ b, pa_wt (g a) (g b) := by
      intro a; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), pa_wt_self]
    have h2 : ∀ a, ∑ b, pa_wt (g a) (g b) + ∑ b, (if g a + g b = 1 then 1 else 0)
        = 2 * Fintype.card α := by
      intro a; rw [← Finset.sum_add_distrib]; simp only [pa_wt_add]; simp [mul_comm]
    have h3 : ∑ a, ∑ b, (if g a + g b = 1 then 1 else 0 : ℕ) =
        2 * (∑ a, (if g a = 0 then 1 else 0)) * (∑ a, (if g a = 1 then 1 else 0)) := by
      simp_rw [pa_ind, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have e1 : (∑ a, ∑ b ∈ Finset.univ.erase a, pa_wt (g a) (g b)) + 2 * Fintype.card α
        = ∑ a, ∑ b, pa_wt (g a) (g b) := by
      rw [← Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_add_distrib]
      simp [mul_comm]
    have e2 : (∑ a, ∑ b, pa_wt (g a) (g b)) + ∑ a, ∑ b, (if g a + g b = 1 then 1 else 0 : ℕ)
        = 2 * Fintype.card α * Fintype.card α := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun a _ => h2 a)]
      simp [mul_comm]
    rw [e1, ← e2, h3]
lemma pa_arith (m q X K U : ℕ) (hq : 2*q ≤ m)
    (hX : ∃ A B, A + B ≤ m+2 ∧ X + 2*(m+2) + 2*A*B = 2*(m+2)*(m+2))
    (hT : X * K ≤ U * (q+1)) : (m+2)*(m+1)*K*6 ≤ U * 4 * (q+2) := by
  obtain ⟨A, B, hAB, hE⟩ := hX
  have h4 : 4*A*B ≤ (A+B)*(A+B) := by
    have := sq_nonneg ((A:ℤ) - (B:ℤ))
    have h : ((4*A*B : ℕ) : ℤ) ≤ ((A+B)*(A+B) : ℕ) := by push_cast; nlinarith
    exact_mod_cast h
  have h5 : (A+B)*(A+B) ≤ (m+2)*(m+2) := Nat.mul_le_mul hAB hAB
  have h2X : 3*(m+2)*(m+2) ≤ 2*X + 4*(m+2) := by nlinarith
  have key : 3*(q+1)*(m+1)*(m+2) ≤ 2*(q+2)*X := by
    nlinarith [Nat.mul_le_mul_left (q+2) h2X, Nat.mul_le_mul_left (m+2) (show q ≤ 3*m+1 by omega)]
  refine Nat.le_of_mul_le_mul_left (?_ : (q+1) * _ ≤ (q+1) * _) (by omega)
  calc (q+1)*((m+2)*(m+1)*K*6) = 2*K*(3*(q+1)*(m+1)*(m+2)) := by ring
    _ ≤ 2*K*(2*(q+2)*X) := Nat.mul_le_mul_left _ key
    _ = 4*(q+2)*(X*K) := by ring
    _ ≤ 4*(q+2)*(U*(q+1)) := Nat.mul_le_mul_left _ hT
    _ = (q+1)*(U*4*(q+2)) := by ring
lemma pa_shift {M : ℕ} (p : Fin (M+1)) (f : Fin (M+1) → ℕ) :
    ∑ p' : Fin M, f (Equiv.swap 0 p p'.succ) = ∑ b ∈ Finset.univ.erase p, f b := by
  have h1 : ∑ b, f b = f p + ∑ p' : Fin M, f (Equiv.swap 0 p p'.succ) := by
    rw [← Equiv.sum_comp (Equiv.swap 0 p) f, Fin.sum_univ_succ, Equiv.swap_apply_left]
  have h2 : ∑ b, f b = f p + ∑ b ∈ Finset.univ.erase p, f b :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
  omega
lemma pa_dec (m : ℕ) (κ : ℕ → Fin (m+2) → ℕ) (p : Fin (m+2)) (p' : Fin (m+1))
    (e : Equiv.Perm (Fin m)) :
    pa_W (m+2) κ (Equiv.Perm.decomposeFin.symm (p, Equiv.Perm.decomposeFin.symm (p', e))) =
      pa_wt (κ 0 p) (κ 0 (Equiv.swap 0 p p'.succ)) *
      pa_W m (fun t x => κ (t+1) (Equiv.swap 0 p (Equiv.swap 0 p' x.succ).succ)) e := by
  have hq : (m+2)/2 = m/2 + 1 := by omega
  unfold pa_W
  rw [hq, Finset.prod_range_succ', mul_comm]
  congr 1
  · simp only [show 2*0+1 < m+2 by omega, ↓reduceDIte]
    have e0 : (⟨2*0, by omega⟩ : Fin (m+2)) = 0 := Fin.ext (by simp)
    have e1 : (⟨2*0+1, by omega⟩ : Fin (m+2)) = (0 : Fin (m+1)).succ := Fin.ext (by simp)
    rw [e0, e1, Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.Perm.decomposeFin_symm_apply_zero]
  · refine Finset.prod_congr rfl (fun t ht => ?_)
    by_cases h : 2*t+1 < m
    · simp only [h, show 2*(t+1)+1 < m+2 by omega, ↓reduceDIte]
      have e0 : (⟨2*(t+1), by omega⟩ : Fin (m+2)) = (⟨2*t, by omega⟩ : Fin m).succ.succ :=
        Fin.ext (by simp; omega)
      have e1 : (⟨2*(t+1)+1, by omega⟩ : Fin (m+2)) = (⟨2*t+1, h⟩ : Fin m).succ.succ :=
        Fin.ext (by simp; omega)
      rw [e0, e1]
      simp only [Equiv.Perm.decomposeFin_symm_apply_succ]
    · simp only [h, show ¬ 2*(t+1)+1 < m+2 by omega, ↓reduceDIte]
theorem pa_core : ∀ n (κ : ℕ → Fin n → ℕ),
    n.factorial * 3^(n/2) * 2^(n/2) ≤ (∑ σ, pa_W n κ σ) * 4^(n/2) * (n/2+1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 => intro κ; simp [pa_W]
  | 1 => intro κ; simp [pa_W]
  | m+2 =>
    intro κ
    have hq : (m+2)/2 = m/2 + 1 := by omega
    have hsum : ∑ σ, pa_W (m+2) κ σ = ∑ p : Fin (m+2), ∑ p' : Fin (m+1),
        pa_wt (κ 0 p) (κ 0 (Equiv.swap 0 p p'.succ)) *
        ∑ e, pa_W m (fun t x => κ (t+1) (Equiv.swap 0 p (Equiv.swap 0 p' x.succ).succ)) e := by
      rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun p' _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => pa_dec m κ p p' e)
    have hX := pa_X (fun a : Fin (m+2) => κ 0 a)
    simp only [Fintype.card_fin] at hX
    rw [← Finset.sum_congr rfl (fun p _ => pa_shift p (fun b => pa_wt (κ 0 p) (κ 0 b)))] at hX
    rw [hsum, hq, Nat.factorial_succ, Nat.factorial_succ]
    have := pa_arith m (m/2) _ (m.factorial * 3^(m/2) * 2^(m/2))
      ((∑ p : Fin (m+2), ∑ p' : Fin (m+1),
        pa_wt (κ 0 p) (κ 0 (Equiv.swap 0 p p'.succ)) *
        ∑ e, pa_W m (fun t x => κ (t+1) (Equiv.swap 0 p (Equiv.swap 0 p' x.succ).succ)) e) * 4^(m/2))
      (by omega) hX ?_
    · calc (m + 1 + 1) * ((m + 1) * m.factorial) * 3 ^ (m / 2 + 1) * 2 ^ (m / 2 + 1)
          = (m+2)*(m+1)*(m.factorial * 3^(m/2) * 2^(m/2))*6 := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum (fun p _ => ?_)
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum (fun p' _ => ?_)
      have := ih m (by omega) (fun t x => κ (t+1) (Equiv.swap 0 p (Equiv.swap 0 p' x.succ).succ))
      calc _ ≤ pa_wt (κ 0 p) (κ 0 (Equiv.swap 0 p p'.succ)) *
            ((∑ e, pa_W m (fun t x => κ (t+1) (Equiv.swap 0 p (Equiv.swap 0 p' x.succ).succ)) e)
              * 4^(m/2) * (m/2+1)) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
def pa_cov {N : ℕ} (G : Finset (Fin N × Fin N)) (C : Finset (Fin N)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
def pa_opt {N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ) (C : Finset (Fin N)) : Prop :=
  pa_cov G C ∧ ∀ B : Finset (Fin N), pa_cov G B → C.sum w ≤ B.sum w
lemma pa_prop1 (c1 b1 s1 d1 c2 b2 s2 d2 : Prop) (h3 : ¬d1 → ¬d2 → (s1 ↔ ¬s2))
    (hC : c1 ∨ c2) (hB : b1 ∨ b2) (hD1 : d1 → (c1 ↔ b1)) (hD2 : d2 → (c2 ↔ b2)) :
    ((c1 ∧ b1) ∨ ((c1 ∨ b1) ∧ ¬s1)) ∨ ((c2 ∧ b2) ∨ ((c2 ∨ b2) ∧ ¬s2)) := by
  by_cases x1 : c1 ∧ b1
  · exact Or.inl (Or.inl x1)
  by_cases x2 : c2 ∧ b2
  · exact Or.inr (Or.inl x2)
  have y1 : c1 ∨ b1 := by
    by_contra h; exact x2 ⟨hC.resolve_left (fun h' => h (Or.inl h')), hB.resolve_left (fun h' => h (Or.inr h'))⟩
  have y2 : c2 ∨ b2 := by
    by_contra h; exact x1 ⟨hC.resolve_right (fun h' => h (Or.inl h')), hB.resolve_right (fun h' => h (Or.inr h'))⟩
  by_cases e1 : d1
  · exact absurd (by rcases y1 with h | h
                     · exact ⟨h, (hD1 e1).1 h⟩
                     · exact ⟨(hD1 e1).2 h, h⟩) x1
  by_cases e2 : d2
  · exact absurd (by rcases y2 with h | h
                     · exact ⟨h, (hD2 e2).1 h⟩
                     · exact ⟨(hD2 e2).2 h, h⟩) x2
  by_cases z : s1
  · exact Or.inr (Or.inr ⟨y2, (h3 e1 e2).1 z⟩)
  · exact Or.inl (Or.inr ⟨y1, z⟩)
lemma pa_prop2 (c1 b1 s1 d1 c2 b2 s2 d2 : Prop) (h3 : ¬d1 → ¬d2 → (s1 ↔ ¬s2))
    (hC : c1 ∨ c2) (hB : b1 ∨ b2) (hD1 : d1 → (c1 ↔ b1)) (hD2 : d2 → (c2 ↔ b2)) :
    ((c1 ∧ b1) ∨ ((c1 ∨ b1) ∧ s1)) ∨ ((c2 ∧ b2) ∨ ((c2 ∨ b2) ∧ s2)) := by
  have h3' : ¬d1 → ¬d2 → (¬s1 ↔ ¬¬s2) := fun a b => by rw [h3 a b]
  have := pa_prop1 c1 b1 (¬s1) d1 c2 b2 (¬s2) d2 h3' hC hB hD1 hD2
  simpa only [not_not] using this
lemma pa_meet {N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ) (D S C B : Finset (Fin N))
    (h3 : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hC : pa_opt G w C) (hB : pa_opt G w B) (hD : ∀ x ∈ D, x ∈ C ↔ x ∈ B) :
    pa_opt G w ((C ∩ B) ∪ ((C ∪ B) \ S)) := by
  have cov1 : pa_cov G ((C ∩ B) ∪ ((C ∪ B) \ S)) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact pa_prop1 _ _ _ _ _ _ _ _ (h3 e he) (hC.1 e he) (hB.1 e he) (hD e.1) (hD e.2)
  have cov2 : pa_cov G ((C ∩ B) ∪ ((C ∪ B) ∩ S)) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_inter]
    exact pa_prop2 _ _ _ _ _ _ _ _ (h3 e he) (hC.1 e he) (hB.1 e he) (hD e.1) (hD e.2)
  have hu : ((C ∩ B) ∪ ((C ∪ B) \ S)) ∪ ((C ∩ B) ∪ ((C ∪ B) ∩ S)) = C ∪ B := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ S <;> simp only [hx, not_true, not_false_eq_true, and_true, and_false,
      or_false] <;> tauto
  have hi : ((C ∩ B) ∪ ((C ∪ B) \ S)) ∩ ((C ∩ B) ∪ ((C ∪ B) ∩ S)) = C ∩ B := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hx : x ∈ S <;> simp only [hx, not_true, not_false_eq_true, and_true, and_false,
      or_false] <;> tauto
  have hs : ((C ∩ B) ∪ ((C ∪ B) \ S)).sum w + ((C ∩ B) ∪ ((C ∪ B) ∩ S)).sum w
      = C.sum w + B.sum w := by
    rw [← Finset.sum_union_inter, hu, hi, Finset.sum_union_inter]
  refine ⟨cov1, fun B' hB' => ?_⟩
  have := hC.2 _ cov1; have := hB.2 _ cov2; have := hC.2 B hB.1; have := hB.2 C hC.1
  have := hC.2 B' hB'
  omega
def pa_r0 {n : ℕ} (t : Fin (n/2)) : Fin n := ⟨2*t.val, by have := t.isLt; omega⟩
def pa_r1 {n : ℕ} (t : Fin (n/2)) : Fin n := ⟨2*t.val+1, by have := t.isLt; omega⟩
lemma pa_used {n N : ℕ} (p : Fin n × Fin n ↪ Fin N) (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n))
    (hr : ∀ i j, p (i,j) ∈ C ↔ σ i = j) (t : Fin (n/2)) (j : Fin n) :
    (∃ i : Fin n, i.val/2 = t.val ∧ p (i,j) ∈ C) ↔ (σ (pa_r0 t) = j ∨ σ (pa_r1 t) = j) := by
  simp only [hr]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i = pa_r0 t ∨ i = pa_r1 t := by
      unfold pa_r0 pa_r1; by_cases h : i.val % 2 = 0
      · left; ext; simp; omega
      · right; ext; simp; omega
    rcases this with h | h <;> simp [h]
  · rintro (h | h)
    · exact ⟨pa_r0 t, by simp [pa_r0], h⟩
    · exact ⟨pa_r1 t, by simp [pa_r1]; omega, h⟩
lemma pa_paired {n : ℕ} (i : Fin n) (hi : i.val < 2*(n/2)) :
    ∃ t : Fin (n/2), i = pa_r0 t ∨ i = pa_r1 t := by
  refine ⟨⟨i.val/2, by omega⟩, ?_⟩
  unfold pa_r0 pa_r1
  by_cases h : i.val % 2 = 0
  · left; ext; simp; omega
  · right; ext; simp; omega
def pa_code (x y : Bool) : ℕ := if x = true ∧ y = false then 0 else if x = false ∧ y = true then 1 else 2
def pa_kap {n N : ℕ} (p : Fin n × Fin n ↪ Fin N) (S : Finset (Fin N)) (t : ℕ) (a : Fin n) : ℕ :=
  if h : 2*t+1 < n then pa_code (decide (p (⟨2*t, by omega⟩, a) ∈ S)) (decide (p (⟨2*t+1, h⟩, a) ∈ S))
  else 2
lemma pa_kap_eq {n N : ℕ} (p : Fin n × Fin n ↪ Fin N) (S : Finset (Fin N)) (t : Fin (n/2)) (a : Fin n) :
    pa_kap p S t.val a = pa_code (decide (p (pa_r0 t, a) ∈ S)) (decide (p (pa_r1 t, a) ∈ S)) := by
  unfold pa_kap
  simp only [show 2*t.val+1 < n by have := t.isLt; omega, ↓reduceDIte]
  rfl
lemma pa_memM1 {N : ℕ} (C B S : Finset (Fin N)) (x : Fin N) (hc : x ∈ C) (hb : x ∉ B) :
    x ∈ (C ∩ B) ∪ ((C ∪ B) \ S) ↔ x ∉ S := by
  simp [hc, hb]
lemma pa_memM2 {N : ℕ} (C B S : Finset (Fin N)) (x : Fin N) (hc : x ∉ C) (hb : x ∈ B) :
    x ∈ (C ∩ B) ∪ ((C ∪ B) \ S) ↔ x ∉ S := by
  simp [hc, hb]
lemma pa_code_lem (s1 s2 s3 s4 : Prop) [Decidable s1] [Decidable s2] [Decidable s3] [Decidable s4]
    (X : Prop) (h1 : ¬s1 ↔ X) (h2 : ¬s2 ↔ ¬X) (h3 : ¬s3 ↔ ¬X) (h4 : ¬s4 ↔ X) :
    pa_code (decide s1) (decide s3) + pa_code (decide s2) (decide s4) = 1 := by
  by_cases hX : X
  · have a1 : ¬ s1 := h1.2 hX
    have a2 : s2 := by by_contra h; exact (h2.1 h) hX
    have a3 : s3 := by by_contra h; exact (h3.1 h) hX
    have a4 : ¬ s4 := h4.2 hX
    simp [pa_code, a1, a2, a3, a4]
  · have a1 : s1 := by by_contra h; exact hX (h1.1 h)
    have a2 : ¬ s2 := h2.2 hX
    have a3 : ¬ s3 := h3.2 hX
    have a4 : s4 := by by_contra h; exact hX (h4.1 h)
    simp [pa_code, a1, a2, a3, a4]
lemma pa_switch {n N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Fin n × Fin n ↪ Fin N) (D S : Finset (Fin N))
    (h3 : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (h4 : ∀ C, pa_opt G w C → ∃ σ : Equiv.Perm (Fin n), ∀ i j, p (i,j) ∈ C ↔ σ i = j)
    (h6 : ∀ C B, pa_opt G w C → pa_opt G w B → (∀ x ∈ D, x ∈ C ↔ x ∈ B) →
      ∀ (t : Fin (n/2)) (j : Fin n),
        (∃ i : Fin n, i.val/2 = t.val ∧ p (i,j) ∈ C) ↔ (∃ i : Fin n, i.val/2 = t.val ∧ p (i,j) ∈ B))
    (C B : Finset (Fin N)) (σ τ : Equiv.Perm (Fin n))
    (hC : pa_opt G w C) (hB : pa_opt G w B) (hD : ∀ x ∈ D, x ∈ C ↔ x ∈ B)
    (hσ : ∀ i j, p (i,j) ∈ C ↔ σ i = j) (hτ : ∀ i j, p (i,j) ∈ B ↔ τ i = j)
    (t : Fin (n/2)) (hne : σ (pa_r0 t) ≠ τ (pa_r0 t)) :
    pa_kap p S t.val (σ (pa_r0 t)) + pa_kap p S t.val (σ (pa_r1 t)) = 1 := by
  have hM := pa_meet G w D S C B h3 hC hB hD
  obtain ⟨ρ, hρ⟩ := h4 _ hM
  have hDM : ∀ x ∈ D, x ∈ C ↔ x ∈ (C ∩ B) ∪ ((C ∪ B) \ S) := by
    intro x hx; have := hD x hx
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have sCB : ∀ j, (σ (pa_r0 t) = j ∨ σ (pa_r1 t) = j) ↔ (τ (pa_r0 t) = j ∨ τ (pa_r1 t) = j) := by
    intro j; rw [← pa_used p C σ hσ, ← pa_used p B τ hτ]; exact h6 C B hC hB hD t j
  have sCM : ∀ j, (σ (pa_r0 t) = j ∨ σ (pa_r1 t) = j) ↔ (ρ (pa_r0 t) = j ∨ ρ (pa_r1 t) = j) := by
    intro j; rw [← pa_used p C σ hσ, ← pa_used p _ ρ hρ]; exact h6 _ _ hC hM hDM t j
  have h01 : pa_r0 t ≠ pa_r1 t := by unfold pa_r0 pa_r1; intro h; simp [Fin.ext_iff] at h
  have hab : σ (pa_r0 t) ≠ σ (pa_r1 t) := fun h => h01 (σ.injective h)
  have hτ01 : τ (pa_r0 t) ≠ τ (pa_r1 t) := fun h => h01 (τ.injective h)
  have hρ01 : ρ (pa_r0 t) ≠ ρ (pa_r1 t) := fun h => h01 (ρ.injective h)
  have t0 : τ (pa_r0 t) = σ (pa_r1 t) := by
    have := (sCB (τ (pa_r0 t))).2 (Or.inl rfl)
    rcases this with h | h
    · exact absurd h.symm (Ne.symm hne)
    · exact h.symm
  have t1 : τ (pa_r1 t) = σ (pa_r0 t) := by
    have := (sCB (τ (pa_r1 t))).2 (Or.inr rfl)
    rcases this with h | h
    · exact h.symm
    · exact absurd (t0.trans h) hτ01
  have ρ0 := (sCM (ρ (pa_r0 t))).2 (Or.inl rfl)
  have ρ1 := (sCM (ρ (pa_r1 t))).2 (Or.inr rfl)
  have X1 : ρ (pa_r0 t) = σ (pa_r1 t) ↔ ¬ ρ (pa_r0 t) = σ (pa_r0 t) := by
    constructor
    · intro h h'; exact hab (h'.symm.trans h)
    · intro h; rcases ρ0 with h' | h'
      · exact absurd h'.symm h
      · exact h'.symm
  have X2 : ρ (pa_r1 t) = σ (pa_r0 t) ↔ ¬ ρ (pa_r0 t) = σ (pa_r0 t) := by
    constructor
    · intro h h'; exact hρ01 (h'.trans h.symm)
    · intro h; rcases ρ1 with h' | h'
      · exact h'.symm
      · rcases ρ0 with h'' | h''
        · exact absurd h''.symm h
        · exact absurd (h''.symm.trans h') hρ01
  have X3 : ρ (pa_r1 t) = σ (pa_r1 t) ↔ ρ (pa_r0 t) = σ (pa_r0 t) := by
    constructor
    · intro h; rcases ρ0 with h' | h'
      · exact h'.symm
      · exact absurd (h'.symm.trans h.symm) hρ01
    · intro h; rcases ρ1 with h' | h'
      · exact absurd (h.trans h') hρ01
      · exact h'.symm
  have e1 := (pa_memM1 C B S _ ((hσ _ _).2 rfl)
    (fun h => hne ((hτ _ _).1 h).symm)).symm.trans (hρ (pa_r0 t) (σ (pa_r0 t)))
  have e2 := (pa_memM2 C B S _ (fun h => hab ((hσ _ _).1 h))
    ((hτ _ _).2 t0)).symm.trans (hρ (pa_r0 t) (σ (pa_r1 t)))
  have e3 := (pa_memM2 C B S _ (fun h => hab ((hσ _ _).1 h).symm)
    ((hτ _ _).2 t1)).symm.trans (hρ (pa_r1 t) (σ (pa_r0 t)))
  have e4 := (pa_memM1 C B S _ ((hσ _ _).2 rfl)
    (fun h => hab (t1.symm.trans ((hτ _ _).1 h)))).symm.trans (hρ (pa_r1 t) (σ (pa_r1 t)))
  rw [pa_kap_eq, pa_kap_eq]
  exact pa_code_lem _ _ _ _ _ e1 (e2.trans X1) (e3.trans X2) (e4.trans X3)
def pa_wf {n N : ℕ} (p : Fin n × Fin n ↪ Fin N) (S : Finset (Fin N)) (σ : Equiv.Perm (Fin n))
    (t : Fin (n/2)) : ℕ :=
  pa_wt (pa_kap p S t.val (σ (pa_r0 t))) (pa_kap p S t.val (σ (pa_r1 t)))
lemma pa_wt_comm (x y : ℕ) : pa_wt x y = pa_wt y x := by
  unfold pa_wt; rw [Nat.add_comm]
lemma pa_wt_12 (x y : ℕ) : pa_wt x y = 1 ∨ pa_wt x y = 2 := by
  unfold pa_wt; split_ifs <;> simp
lemma pa_inj {n N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Fin n × Fin n ↪ Fin N) (D S : Finset (Fin N))
    (h3 : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (h4 : ∀ C, pa_opt G w C → ∃ σ : Equiv.Perm (Fin n), ∀ i j, p (i,j) ∈ C ↔ σ i = j)
    (h6 : ∀ C B, pa_opt G w C → pa_opt G w B → (∀ x ∈ D, x ∈ C ↔ x ∈ B) →
      ∀ (t : Fin (n/2)) (j : Fin n),
        (∃ i : Fin n, i.val/2 = t.val ∧ p (i,j) ∈ C) ↔ (∃ i : Fin n, i.val/2 = t.val ∧ p (i,j) ∈ B))
    (Cf : Equiv.Perm (Fin n) → Finset (Fin N))
    (hCf : ∀ σ, pa_opt G w (Cf σ) ∧ ∀ i j, p (i,j) ∈ Cf σ ↔ σ i = j)
    (σ τ : Equiv.Perm (Fin n)) (z z' : Fin (n/2) → Bool)
    (hz : ∀ t, pa_wf p S σ t = 1 → z t = false) (hz' : ∀ t, pa_wf p S τ t = 1 → z' t = false)
    (htr : ∀ x ∈ D, x ∈ Cf σ ↔ x ∈ Cf τ)
    (hy : ∀ t, (if pa_wf p S σ t = 1 then decide (σ (pa_r0 t) < σ (pa_r1 t)) else z t) =
      (if pa_wf p S τ t = 1 then decide (τ (pa_r0 t) < τ (pa_r1 t)) else z' t)) :
    σ = τ ∧ z = z' := by
  have hP : ∀ t j, (σ (pa_r0 t) = j ∨ σ (pa_r1 t) = j) ↔ (τ (pa_r0 t) = j ∨ τ (pa_r1 t) = j) := by
    intro t j
    rw [← pa_used p _ σ (hCf σ).2, ← pa_used p _ τ (hCf τ).2]
    exact h6 _ _ (hCf σ).1 (hCf τ).1 htr t j
  have h01 : ∀ t : Fin (n/2), pa_r0 t ≠ pa_r1 t := by
    intro t; unfold pa_r0 pa_r1; intro h; simp [Fin.ext_iff] at h
  have hsw : ∀ t, (σ (pa_r0 t) = τ (pa_r0 t) ∧ σ (pa_r1 t) = τ (pa_r1 t)) ∨
      (σ (pa_r0 t) = τ (pa_r1 t) ∧ σ (pa_r1 t) = τ (pa_r0 t)) := by
    intro t
    have a := (hP t (σ (pa_r0 t))).1 (Or.inl rfl)
    have b := (hP t (σ (pa_r1 t))).1 (Or.inr rfl)
    rcases a with a | a <;> rcases b with b | b
    · exact absurd (σ.injective (a.symm.trans b)) (h01 t)
    · exact Or.inl ⟨a.symm, b.symm⟩
    · exact Or.inr ⟨a.symm, b.symm⟩
    · exact absurd (σ.injective (a.symm.trans b)) (h01 t)
  have hwf : ∀ t, pa_wf p S σ t = pa_wf p S τ t := by
    intro t; unfold pa_wf
    rcases hsw t with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b, pa_wt_comm]
  have hag : ∀ t, σ (pa_r0 t) = τ (pa_r0 t) ∧ σ (pa_r1 t) = τ (pa_r1 t) := by
    intro t
    rcases hsw t with h | ⟨a, b⟩
    · exact h
    exfalso
    have hne : σ (pa_r0 t) ≠ τ (pa_r0 t) := fun h => h01 t (τ.injective (h.symm.trans a))
    have hk := pa_switch G w p D S h3 h4 h6 _ _ σ τ (hCf σ).1 (hCf τ).1 htr (hCf σ).2 (hCf τ).2 t hne
    have e1 : pa_wf p S σ t = 1 := by unfold pa_wf pa_wt; simp [hk]
    have e2 : pa_wf p S τ t = 1 := (hwf t) ▸ e1
    have h2 := hy t
    simp only [e1, e2, ↓reduceIte] at h2
    rw [← a, ← b] at h2
    have hab : σ (pa_r0 t) ≠ σ (pa_r1 t) := fun h => h01 t (σ.injective h)
    simp only [decide_eq_decide] at h2
    rcases lt_or_gt_of_ne hab with h | h
    · exact absurd (h2.1 h) (lt_asymm h)
    · exact absurd (h2.2 h) (lt_asymm h)
  have hpair : ∀ i : Fin n, i.val < 2*(n/2) → σ i = τ i := by
    intro i hi
    obtain ⟨t, ht | ht⟩ := pa_paired i hi
    · rw [ht]; exact (hag t).1
    · rw [ht]; exact (hag t).2
  have hστ : σ = τ := by
    refine Equiv.ext (fun i => ?_)
    by_cases hi : i.val < 2*(n/2)
    · exact hpair i hi
    · by_contra hne
      obtain ⟨i', hi'⟩ : ∃ i', σ i' = τ i := ⟨σ.symm (τ i), σ.apply_symm_apply _⟩
      have hii : i' ≠ i := fun h => hne (by subst h; exact hi')
      have hlt : i'.val < 2*(n/2) := by
        have := i'.isLt; have := i.isLt
        have : i'.val ≠ i.val := fun h => hii (Fin.ext h)
        omega
      exact hii (τ.injective ((hpair i' hlt).symm.trans hi'))
  subst hστ
  refine ⟨rfl, funext (fun t => ?_)⟩
  have h2 := hy t
  by_cases h : pa_wf p S σ t = 1
  · rw [hz t h, hz' t h]
  · simp only [h, ↓reduceIte] at h2
    exact h2
lemma pa_upper {n N d : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Fin n × Fin n ↪ Fin N) (D S : Finset (Fin N)) (h1 : D.card ≤ d)
    (h3 : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (h4 : ∀ C, pa_opt G w C → ∃ σ : Equiv.Perm (Fin n), ∀ i j, p (i,j) ∈ C ↔ σ i = j)
    (h6 : ∀ C B, pa_opt G w C → pa_opt G w B → (∀ x ∈ D, x ∈ C ↔ x ∈ B) →
      ∀ (t : Fin (n/2)) (j : Fin n),
        (∃ i : Fin n, i.val/2 = t.val ∧ p (i,j) ∈ C) ↔ (∃ i : Fin n, i.val/2 = t.val ∧ p (i,j) ∈ B))
    (Cf : Equiv.Perm (Fin n) → Finset (Fin N))
    (hCf : ∀ σ, pa_opt G w (Cf σ) ∧ ∀ i j, p (i,j) ∈ Cf σ ↔ σ i = j) :
    ∑ σ, pa_W n (pa_kap p S) σ ≤ 2^d * 2^(n/2) := by
  have hW : ∀ σ, pa_W n (pa_kap p S) σ = ∏ t : Fin (n/2), pa_wf p S σ t := by
    intro σ; unfold pa_W
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    simp only [show 2*t.val+1 < n by have := t.isLt; omega, ↓reduceDIte]
    rfl
  let Z : Equiv.Perm (Fin n) → Finset (Fin (n/2) → Bool) := fun σ =>
    Fintype.piFinset (fun t => if pa_wf p S σ t = 1 then ({false} : Finset Bool) else Finset.univ)
  have hZ : ∀ σ, (Z σ).card = pa_W n (pa_kap p S) σ := by
    intro σ; rw [hW, Fintype.card_piFinset]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    by_cases h : pa_wf p S σ t = 1
    · simp only [h, ↓reduceIte, Finset.card_singleton]
    · simp only [h, ↓reduceIte, Finset.card_univ, Fintype.card_bool]
      have := pa_wt_12 (pa_kap p S t.val (σ (pa_r0 t))) (pa_kap p S t.val (σ (pa_r1 t)))
      unfold pa_wf at h ⊢
      omega
  have hsum : ∑ σ, pa_W n (pa_kap p S) σ = (Finset.univ.sigma Z).card := by
    rw [Finset.card_sigma]; exact Finset.sum_congr rfl (fun σ _ => (hZ σ).symm)
  rw [hsum]
  let F : (Σ _ : Equiv.Perm (Fin n), Fin (n/2) → Bool) → Finset (Fin N) × (Fin (n/2) → Bool) :=
    fun x => (Cf x.1 ∩ D, fun t => if pa_wf p S x.1 t = 1 then
      decide (x.1 (pa_r0 t) < x.1 (pa_r1 t)) else x.2 t)
  have hcard : (D.powerset ×ˢ (Finset.univ : Finset (Fin (n/2) → Bool))).card ≤ 2^d * 2^(n/2) := by
    rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h1)
  refine le_trans (Finset.card_le_card_of_injOn F ?_ ?_) hcard
  · intro x _
    simp only [F, Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_univ, and_true]
    exact Finset.inter_subset_right
  · rintro ⟨σ, z⟩ hσ ⟨τ, z'⟩ hτ hF
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, Z,
      Fintype.mem_piFinset] at hσ hτ
    simp only [F, Prod.mk.injEq] at hF
    have hz : ∀ t, pa_wf p S σ t = 1 → z t = false := by
      intro t ht; have := hσ t; simp only [ht, ↓reduceIte, Finset.mem_singleton] at this; exact this
    have hz' : ∀ t, pa_wf p S τ t = 1 → z' t = false := by
      intro t ht; have := hτ t; simp only [ht, ↓reduceIte, Finset.mem_singleton] at this; exact this
    have htr : ∀ x ∈ D, x ∈ Cf σ ↔ x ∈ Cf τ := by
      intro x hx
      have : x ∈ Cf σ ∩ D ↔ x ∈ Cf τ ∩ D := by rw [hF.1]
      simpa only [Finset.mem_inter, hx, and_true] using this
    obtain ⟨rfl, rfl⟩ := pa_inj G w p D S h3 h4 h6 Cf hCf σ τ z z' hz hz' htr
      (fun t => congrFun hF.2 t)
    rfl
theorem pa_main (n d N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Fin n × Fin n ↪ Fin N) (D S : Finset (Fin N)) (h1 : D.card ≤ d)
    (h3 : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (h4 : ∀ C, pa_opt G w C → ∃ σ : Equiv.Perm (Fin n), ∀ i j, p (i,j) ∈ C ↔ σ i = j)
    (h5 : ∀ σ : Equiv.Perm (Fin n), ∃ C, pa_opt G w C ∧ ∀ i j, p (i,j) ∈ C ↔ σ i = j)
    (h6 : ∀ C B, pa_opt G w C → pa_opt G w B → (∀ x ∈ D, x ∈ C ↔ x ∈ B) →
      ∀ (t : Fin (n/2)) (j : Fin n),
        (∃ i : Fin n, i.val/2 = t.val ∧ p (i,j) ∈ C) ↔ (∃ i : Fin n, i.val/2 = t.val ∧ p (i,j) ∈ B)) :
    n.factorial * 3^(n/2) ≤ (n/2+1) * 2^d * 4^(n/2) := by
  choose Cf hCf using h5
  have hc := pa_core n (pa_kap p S)
  have hu := pa_upper G w p D S h1 h3 h4 h6 Cf hCf
  have : n.factorial * 3^(n/2) * 2^(n/2) ≤ ((n/2+1) * 2^d * 4^(n/2)) * 2^(n/2) := by
    calc _ ≤ _ := hc
      _ ≤ (2^d * 2^(n/2)) * 4^(n/2) * (n/2+1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right this (by positivity)
theorem partA :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n d : Nat,
  let V := Fin n
  let q := n/2
  let k := n^2
  let host := fun (bounded : Bool) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : V × V ↪ Fin N) (D S : Finset (Fin N)),
      let opt := fun (C : Finset (Fin N)) =>
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        ∀ i j, p (i,j) ∈ C ↔ σ i = j
      let used := fun (C : Finset (Fin N)) (t : Fin q) (j : V) =>
        ∃ i : V, i.val / 2 = t.val ∧ p (i,j) ∈ C
      D.card ≤ d ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ C, opt C → ∃ σ, reads C σ) ∧
      (∀ σ, ∃! C, opt C ∧ reads C σ) ∧
      (∀ C B, opt C → opt B → C ∩ D = B ∩ D →
        ∀ t j, used C t j ↔ used B t j) ∧
      (bounded = true →
        N ≤ 5*d + 2*k + (2*k+1)*(2^(d/2) + 2^(d-d/2)) ∧
        ∀ v, 0 < w v ∧ w v ≤ 2*(N+1))
  (host false → n.factorial * 3^q ≤ (q+1)*2^d*4^q) := by
  intro n d V q k host hh
  obtain ⟨N, G, w, p, D, S, h1, h2, h3, h4, h5, h6, h7⟩ := hh
  exact pa_main n d N G w p D S h1 h3 h4 (fun σ => (h5 σ).exists)
    (fun C B hC hB hD t j => h6 C B hC hB (Finset.ext fun x => by
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨a, b⟩ => ⟨(hD x b).1 a, b⟩, fun ⟨a, b⟩ => ⟨(hD x b).2 a, b⟩⟩) t j)
open Finset Classical
noncomputable section
def pd_cov {α : Type*} (adj : α → α → Prop) (C : Finset α) : Prop :=
  ∀ u v, adj u v → u ∈ C ∨ v ∈ C
def pd_opt {α : Type*} (adj : α → α → Prop) (w : α → ℕ) (C : Finset α) : Prop :=
  pd_cov adj C ∧ ∀ B, pd_cov adj B → C.sum w ≤ B.sum w
def pd_hostα (n d : ℕ) (α : Type) [Fintype α] (adj : α → α → Prop) (w : α → ℕ)
    (p : Fin n × Fin n ↪ α) (D S : Finset α) : Prop :=
  D.card ≤ d ∧
  (∀ u v, adj u v → u ∉ D → v ∉ D → (u ∈ S ↔ v ∉ S)) ∧
  (∀ C, pd_opt adj w C → ∃ σ : Equiv.Perm (Fin n), ∀ i j, p (i,j) ∈ C ↔ σ i = j) ∧
  (∀ σ : Equiv.Perm (Fin n), ∃! C, pd_opt adj w C ∧ ∀ i j, p (i,j) ∈ C ↔ σ i = j) ∧
  (∀ C B, pd_opt adj w C → pd_opt adj w B → C ∩ D = B ∩ D →
     ∀ (t : Fin (n/2)) (j : Fin n),
       (∃ i : Fin n, i.val / 2 = t.val ∧ p (i,j) ∈ C) ↔ (∃ i : Fin n, i.val / 2 = t.val ∧ p (i,j) ∈ B)) ∧
  Fintype.card α ≤ 5*d + 2*n^2 + (2*n^2+1)*(2^(d/2) + 2^(d-d/2)) ∧
  ∀ v, 0 < w v ∧ w v ≤ 2*(Fintype.card α + 1)
abbrev pd_Cell (n : ℕ) := Fin n × Fin n
abbrev pd_H (m : ℕ) := Fin m → Bool
abbrev pd_L (d1 d2 : ℕ) := pd_H d1 × pd_H d2
abbrev pd_V (n d1 d2 : ℕ) :=
  ((Fin d1 ⊕ Fin d2) × Fin 5) ⊕ ((pd_H d1 ⊕ pd_H d2) ⊕
    ((pd_Cell n × Bool) ⊕ ((pd_Cell n × Bool × pd_H d1) ⊕ (pd_Cell n × Bool × pd_H d2))))
def pd_bit {n d1 d2 : ℕ} (b : Fin d1 ⊕ Fin d2) (r : Fin 5) : pd_V n d1 d2 := Sum.inl (b, r)
def pd_s {n d1 d2 : ℕ} (b : Fin d1 ⊕ Fin d2) (v : Bool) : pd_V n d1 d2 :=
  pd_bit b (if v then 3 else 2)
def pd_a {n d1 d2 : ℕ} (h : pd_H d1) : pd_V n d1 d2 := Sum.inr (Sum.inl (Sum.inl h))
def pd_bg {n d1 d2 : ℕ} (g : pd_H d2) : pd_V n d1 d2 := Sum.inr (Sum.inl (Sum.inr g))
def pd_y {n d1 d2 : ℕ} (c : pd_Cell n) : pd_V n d1 d2 := Sum.inr (Sum.inr (Sum.inl (c, false)))
def pd_yb {n d1 d2 : ℕ} (c : pd_Cell n) : pd_V n d1 d2 := Sum.inr (Sum.inr (Sum.inl (c, true)))
def pd_dI {n d1 d2 : ℕ} (c : pd_Cell n) (f : Bool) (h : pd_H d1) : pd_V n d1 d2 :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, f, h))))
def pd_dII {n d1 d2 : ℕ} (c : pd_Cell n) (f : Bool) (g : pd_H d2) : pd_V n d1 d2 :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, f, g))))
def pd_val {d1 d2 : ℕ} (L : pd_L d1 d2) : Fin d1 ⊕ Fin d2 → Bool := Sum.elim L.1 L.2
def pd_arc {n d1 d2 : ℕ} (typ : pd_Cell n → Bool) (hm : pd_Cell n → pd_Cell n → Prop)
    (Φ : pd_L d1 d2 → Finset (pd_Cell n)) (u v : pd_V n d1 d2) : Prop :=
  match u with
  | Sum.inl (b, r) => (r = 0 ∧ (v = pd_bit b 1 ∨ v = pd_bit b 2)) ∨ (r = 1 ∧ v = pd_bit b 3)
  | Sum.inr (Sum.inl (Sum.inl h)) => ∃ i, v = pd_s (Sum.inl i) (h i)
  | Sum.inr (Sum.inl (Sum.inr g)) => ∃ j, v = pd_s (Sum.inr j) (g j)
  | Sum.inr (Sum.inr (Sum.inl (c, f))) =>
      (f = false ∧ v = pd_yb c) ∨ (f = true ∧ ∃ c', hm c c' ∧ v = pd_yb c')
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, f, h)))) => typ c = true ∧
      ((∃ i, v = pd_s (Sum.inl i) (h i)) ∨ (∃ g, ¬ (c ∈ Φ (h, g) ↔ f = true) ∧ v = pd_bg g) ∨
        (f = true ∧ v = pd_yb c))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, f, g)))) => typ c = false ∧
      ((∃ j, v = pd_s (Sum.inr j) (g j)) ∨ (∃ h, ¬ (c ∈ Φ (h, g) ↔ f = true) ∧ v = pd_a h) ∨
        (f = true ∧ v = pd_yb c))
def pd_adj {n d1 d2 : ℕ} (typ : pd_Cell n → Bool) (hm : pd_Cell n → pd_Cell n → Prop)
    (Φ : pd_L d1 d2 → Finset (pd_Cell n)) (u v : pd_V n d1 d2) : Prop :=
  pd_arc typ hm Φ u v ∨ pd_arc typ hm Φ v u
def pd_w (n d1 d2 Δ : ℕ) (u : pd_V n d1 d2) : ℕ :=
  match u with
  | Sum.inl (_, r) => if r = 0 ∨ r = 1 then Δ + 1 else if r = 4 then 1 else Δ
  | Sum.inr (Sum.inl _) => 2*n*n + 1
  | Sum.inr (Sum.inr (Sum.inl (_, f))) => if f then 2 else 1
  | Sum.inr (Sum.inr (Sum.inr _)) => 2
def pd_int {n d1 d2 : ℕ} (typ : pd_Cell n → Bool) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (L : pd_L d1 d2) (Y : Finset (pd_Cell n)) (u : pd_V n d1 d2) : Prop :=
  match u with
  | Sum.inl (b, r) => (pd_val L b = true ∧ (r = 0 ∨ r = 3)) ∨ (pd_val L b = false ∧ (r = 1 ∨ r = 2))
  | Sum.inr (Sum.inl (Sum.inl h)) => h ≠ L.1
  | Sum.inr (Sum.inl (Sum.inr g)) => g ≠ L.2
  | Sum.inr (Sum.inr (Sum.inl (c, f))) => (f = false ∧ c ∈ Y) ∨ (f = true ∧ c ∉ Y)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, f, h)))) =>
      typ c = true ∧ ¬ (h = L.1 ∧ (f = true ↔ c ∈ Φ L))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, f, g)))) =>
      typ c = false ∧ ¬ (g = L.2 ∧ (f = true ↔ c ∈ Φ L))
def pd_C {n d1 d2 : ℕ} (typ : pd_Cell n → Bool) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (L : pd_L d1 d2) (Y : Finset (pd_Cell n)) : Finset (pd_V n d1 d2) :=
  univ.filter (pd_int typ Φ L Y)
def pd_isCell {n d1 d2 : ℕ} (u : pd_V n d1 d2) : Prop :=
  match u with
  | Sum.inr (Sum.inr (Sum.inl _)) => True
  | _ => False
def pd_Yof {n d1 d2 : ℕ} (B : Finset (pd_V n d1 d2)) : Finset (pd_Cell n) :=
  univ.filter (fun c => (pd_y c : pd_V n d1 d2) ∈ B)
def pd_Ybof {n d1 d2 : ℕ} (B : Finset (pd_V n d1 d2)) : Finset (pd_Cell n) :=
  univ.filter (fun c => (pd_yb c : pd_V n d1 d2) ∈ B)
def pd_lab {n d1 d2 : ℕ} (B : Finset (pd_V n d1 d2)) : pd_L d1 d2 :=
  (fun i => decide ((pd_s (Sum.inl i) true : pd_V n d1 d2) ∈ B),
   fun j => decide ((pd_s (Sum.inr j) true : pd_V n d1 d2) ∈ B))
def pd_ccov {n : ℕ} (hm : pd_Cell n → pd_Cell n → Prop) (Y Yb : Finset (pd_Cell n)) : Prop :=
  (∀ c, c ∈ Y ∨ c ∈ Yb) ∧ ∀ c c', hm c c' → c ∈ Yb ∨ c' ∈ Yb
def pd_side {n d1 d2 : ℕ} (typ : pd_Cell n → Bool) (u : pd_V n d1 d2) : Prop :=
  match u with
  | Sum.inl (Sum.inl _, r) => r = 2 ∨ r = 3
  | Sum.inl (Sum.inr _, r) => r = 1
  | Sum.inr (Sum.inl (Sum.inl _)) => False
  | Sum.inr (Sum.inl (Sum.inr _)) => True
  | Sum.inr (Sum.inr (Sum.inl (c, f))) => typ c = f
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => False
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => True
def pd_D (n d1 d2 : ℕ) : Finset (pd_V n d1 d2) := univ.image (fun b => pd_bit b 0)
def pd_yemb (n d1 d2 : ℕ) : Fin n × Fin n ↪ pd_V n d1 d2 :=
  ⟨fun c => pd_y c, fun c c' h => by simpa [pd_y] using h⟩
def pd_pr {n : ℕ} (i : Fin n) : Fin n := ⟨i.val / 2, lt_of_le_of_lt (Nat.div_le_self _ _) i.isLt⟩
def pd_mate {n : ℕ} (i i' : Fin n) : Prop := i'.val / 2 = i.val / 2 ∧ i' ≠ i
def pd_forced {n : ℕ} (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) : Finset (pd_Cell n) :=
  univ.filter (fun c => σ c.1 ≠ c.2 ∧
    ¬ ∃ i', pd_mate c.1 i' ∧ x (pd_pr c.1) (σ c.1) ≠ x (pd_pr c.1) (σ i') ∧ σ i' = c.2)
def pd_hm {n : ℕ} (x : Fin n → Fin n → Bool) (c c' : pd_Cell n) : Prop :=
  (c.1 = c'.1 ∧ (∃ i', pd_mate c.1 i') ∧ x (pd_pr c.1) c.2 = true ∧ x (pd_pr c.1) c'.2 = false) ∨
  (c.1.val % 2 = 0 ∧ c'.1.val = c.1.val + 1 ∧ c.2 = c'.2)
def pd_typ {n : ℕ} (x : Fin n → Fin n → Bool) (c : pd_Cell n) : Bool :=
  if c.1.val / 2 * 2 + 1 < n then (x (pd_pr c.1) c.2 != decide (c.1.val % 2 = 1)) else true
def pd_graph {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (pd_Cell n) :=
  univ.filter (fun c => σ c.1 = c.2)
def pd_canon {n : ℕ} (x : Fin n → Fin n → Bool) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun π => ∀ i i' : Fin n, i.val % 2 = 0 → pd_mate i i' →
    ¬ (x (pd_pr i) (π i) = false ∧ x (pd_pr i) (π i') = true))
def pd_Phi {n d1 d2 : ℕ} (x : Fin n → Fin n → Bool) (lab : Equiv.Perm (Fin n) → pd_L d1 d2)
    (L : pd_L d1 d2) : Finset (pd_Cell n) :=
  if h : ∃ σ, lab σ = L then pd_forced x (Classical.choose h) else univ
theorem pd_opt_exists {α : Type*} [Fintype α] (adj : α → α → Prop) (w : α → ℕ) :
    ∃ C, pd_opt adj w C := by
  obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset (Finset α)).filter (pd_cov adj)) (fun C => C.sum w)
    ⟨Finset.univ, by simp [pd_cov]⟩
  exact ⟨C, (Finset.mem_filter.1 hC).2, fun B hB => hmin B (by simp [hB])⟩
theorem pd_exchange' {α : Type*} [Fintype α] [DecidableEq α] (adj : α → α → Prop) (w : α → ℕ)
    (B R A : Finset α) (hB : pd_opt adj w B) (hR : R ⊆ B)
    (hcov : pd_cov adj ((B \ R) ∪ A)) : R.sum w ≤ A.sum w := by
  have h1 := hB.2 _ hcov
  have h2 : ((B \ R) ∪ A).sum w + ((B \ R) ∩ A).sum w = (B \ R).sum w + A.sum w :=
    Finset.sum_union_inter
  have h3 : (B \ R).sum w + R.sum w = B.sum w := Finset.sum_sdiff hR
  omega
theorem pd_exchange {α : Type*} [Fintype α] [DecidableEq α] (adj : α → α → Prop) (w : α → ℕ)
    (B R A : Finset α) (hB : pd_opt adj w B) (hR : R ⊆ B)
    (hN : ∀ u ∈ R, ∀ v, (adj u v ∨ adj v u) → v ∈ B \ R ∨ v ∈ A) : R.sum w ≤ A.sum w := by
  apply pd_exchange' adj w B R A hB hR
  intro u v huv
  rcases hB.1 u v huv with hu | hv
  · by_cases huR : u ∈ R
    · rcases hN u huR v (Or.inl huv) with h | h
      · exact Or.inr (mem_union_left _ h)
      · exact Or.inr (mem_union_right _ h)
    · exact Or.inl (mem_union_left _ (mem_sdiff.2 ⟨hu, huR⟩))
  · by_cases hvR : v ∈ R
    · rcases hN v hvR u (Or.inr huv) with h | h
      · exact Or.inl (mem_union_left _ h)
      · exact Or.inl (mem_union_right _ h)
    · exact Or.inr (mem_union_left _ (mem_sdiff.2 ⟨hv, hvR⟩))
theorem pd_g5_s_noout {n d1 d2 : ℕ} (typ : pd_Cell n → Bool) (hm : pd_Cell n → pd_Cell n → Prop)
    (Φ : pd_L d1 d2 → Finset (pd_Cell n)) (b : Fin d1 ⊕ Fin d2) (v : Bool) (u : pd_V n d1 d2) :
    ¬ pd_arc typ hm Φ (pd_s b v) u := by
  cases v <;> simp [pd_arc, pd_s, pd_bit]
def pd_g5_F1 (n d1 d2 : ℕ) (u : pd_V n d1 d2) : ℕ :=
  match u with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (Sum.inl _)) => 2*n*n + 1
  | Sum.inr (Sum.inl (Sum.inr _)) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 0
def pd_g5_F2 (n d1 d2 : ℕ) (u : pd_V n d1 d2) : ℕ :=
  match u with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (Sum.inl _)) => 0
  | Sum.inr (Sum.inl (Sum.inr _)) => 2*n*n + 1
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 2
theorem pd_g5_sumF1 (n d1 d2 : ℕ) :
    ∑ u : pd_V n d1 d2, pd_g5_F1 n d1 d2 u = (6*n*n+1) * 2^d1 := by
  simp only [Fintype.sum_sum_type, pd_g5_F1, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, pd_Cell, pd_H, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  ring
theorem pd_g5_sumF2 (n d1 d2 : ℕ) :
    ∑ u : pd_V n d1 d2, pd_g5_F2 n d1 d2 u = (6*n*n+1) * 2^d2 := by
  simp only [Fintype.sum_sum_type, pd_g5_F2, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, pd_Cell, pd_H, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  ring
theorem pd_g5_le1 {n d1 d2 : ℕ} (Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n)) (i : Fin d1)
    (v : Bool) (u : pd_V n d1 d2) (hA : pd_adj typ hm Φ (pd_s (Sum.inl i) v) u)
    (hB : ∀ b' r, u ≠ pd_bit b' r) : pd_w n d1 d2 Δ u ≤ pd_g5_F1 n d1 d2 u := by
  rcases hA with hA | hA
  · exact absurd hA (pd_g5_s_noout typ hm Φ _ v u)
  · rcases u with ⟨b', r⟩ | (h | g) | ⟨c, f⟩ | ⟨c, f, h⟩ | ⟨c, f, g⟩
    · exact (hB b' r rfl).elim
    · exact le_refl _
    · exfalso
      simp [pd_arc, pd_s, pd_bit] at hA
    · exfalso
      simp [pd_arc, pd_s, pd_bit, pd_yb] at hA
    · exact le_refl _
    · exfalso
      simp [pd_arc, pd_s, pd_bit, pd_a, pd_yb] at hA
theorem pd_g5_le2 {n d1 d2 : ℕ} (Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n)) (j : Fin d2)
    (v : Bool) (u : pd_V n d1 d2) (hA : pd_adj typ hm Φ (pd_s (Sum.inr j) v) u)
    (hB : ∀ b' r, u ≠ pd_bit b' r) : pd_w n d1 d2 Δ u ≤ pd_g5_F2 n d1 d2 u := by
  rcases hA with hA | hA
  · exact absurd hA (pd_g5_s_noout typ hm Φ _ v u)
  · rcases u with ⟨b', r⟩ | (h | g) | ⟨c, f⟩ | ⟨c, f, h⟩ | ⟨c, f, g⟩
    · exact (hB b' r rfl).elim
    · exfalso
      simp [pd_arc, pd_s, pd_bit] at hA
    · exact le_refl _
    · exfalso
      simp [pd_arc, pd_s, pd_bit, pd_yb] at hA
    · exfalso
      simp [pd_arc, pd_s, pd_bit, pd_bg, pd_yb] at hA
    · exact le_refl _
theorem pd_g5_arc_bip {n d1 d2 : ℕ} (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (hhm : ∀ c c', hm c c' → typ c ≠ typ c') (u v : pd_V n d1 d2)
    (huv : pd_arc typ hm Φ u v) (hu : u ∉ pd_D n d1 d2) :
    (pd_side typ u ↔ ¬ pd_side typ v) := by
  rcases u with ⟨b, r⟩ | (h | g) | ⟨c, f⟩ | ⟨c, f, h⟩ | ⟨c, f, g⟩
  · simp only [pd_arc] at huv
    rcases huv with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · simp [pd_D, pd_bit] at hu
    · rcases b with i | j <;> simp [pd_side, pd_bit]
  · simp only [pd_arc] at huv
    obtain ⟨i, rfl⟩ := huv
    cases h i <;> simp [pd_side, pd_s, pd_bit]
  · simp only [pd_arc] at huv
    obtain ⟨j, rfl⟩ := huv
    cases g j <;> simp [pd_side, pd_s, pd_bit]
  · simp only [pd_arc] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, c', hc', rfl⟩
    · cases hh : typ c <;> simp [pd_side, pd_yb, hh]
    · have hne := hhm c c' hc'
      cases h1 : typ c <;> cases h2 : typ c' <;> simp [pd_side, pd_yb, h1, h2] at hne ⊢
  · simp only [pd_arc] at huv
    rcases huv with ⟨htc, ⟨i, rfl⟩ | ⟨g, -, rfl⟩ | ⟨rfl, rfl⟩⟩
    · cases h i <;> simp [pd_side, pd_s, pd_bit]
    · simp [pd_side, pd_bg]
    · simp [pd_side, pd_yb, htc]
  · simp only [pd_arc] at huv
    rcases huv with ⟨htc, ⟨j, rfl⟩ | ⟨h, -, rfl⟩ | ⟨rfl, rfl⟩⟩
    · cases g j <;> simp [pd_side, pd_s, pd_bit]
    · simp [pd_side, pd_a]
    · simp [pd_side, pd_yb, htc]
theorem pd_g5_key (a b m X : ℕ) (hb : b ≤ 2*a) :
    (6*m+1)*b + 1 + 1 ≤ 2*(5*X + 2*m + (2*m+1)*(a+b) + 1) := by
  nlinarith [Nat.mul_le_mul_left (2*m+1) hb]
theorem pd_adj_symm {n d1 d2 : ℕ} (typ : pd_Cell n → Bool) (hm : pd_Cell n → pd_Cell n → Prop)
    (Φ : pd_L d1 d2 → Finset (pd_Cell n)) (u v : pd_V n d1 d2) :
    pd_adj typ hm Φ u v → pd_adj typ hm Φ v u := Or.symm
def pd_g1_bad {n : ℕ} (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∃ e o : Fin n, e.val % 2 = 0 ∧ e.val / 2 = i.val / 2 ∧ o.val = e.val + 1 ∧
    x (pd_pr i) (σ e) = false ∧ x (pd_pr i) (σ o) = true
def pd_g1_m {n : ℕ} (i : Fin n) : Fin n :=
  if h : (if i.val % 2 = 0 then i.val + 1 else i.val - 1) < n then
    ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, h⟩ else i
def pd_g1_f {n : ℕ} (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  if pd_g1_bad x σ i then pd_g1_m i else i
theorem pd_g1_mate_val {n : ℕ} {i i' : Fin n} (h : pd_mate i i') :
    i'.val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
  obtain ⟨h1, h2⟩ := h
  have h3 : i'.val ≠ i.val := fun h => h2 (Fin.ext h)
  split_ifs <;> omega
theorem pd_g1_bad_congr {n : ℕ} (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : j.val / 2 = i.val / 2) : pd_g1_bad x σ j ↔ pd_g1_bad x σ i := by
  have hp : pd_pr j = pd_pr i := Fin.ext h
  unfold pd_g1_bad
  rw [hp, h]
theorem pd_g1_bad_lt {n : ℕ} (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hb : pd_g1_bad x σ i) : (if i.val % 2 = 0 then i.val + 1 else i.val - 1) < n := by
  obtain ⟨e, o, he, heo, ho, -, -⟩ := hb
  have h1 := o.isLt
  have h2 := i.isLt
  split_ifs <;> omega
theorem pd_g1_f_bad {n : ℕ} (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hb : pd_g1_bad x σ i) :
    (pd_g1_f x σ i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
  unfold pd_g1_f pd_g1_m
  rw [ite_eq_left hb, dite_eq_left (pd_g1_bad_lt x σ hb)]
theorem pd_g1_f_good {n : ℕ} (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) {i : Fin n}
    (hb : ¬ pd_g1_bad x σ i) : pd_g1_f x σ i = i := by
  unfold pd_g1_f
  rw [ite_eq_right hb]
theorem pd_g1_f_div {n : ℕ} (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (pd_g1_f x σ i).val / 2 = i.val / 2 := by
  by_cases hb : pd_g1_bad x σ i
  · rw [pd_g1_f_bad x σ hb]
    split_ifs <;> omega
  · rw [pd_g1_f_good x σ hb]
theorem pd_g1_f_invol {n : ℕ} (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    Function.Involutive (pd_g1_f x σ) := by
  intro i
  by_cases hb : pd_g1_bad x σ i
  · have hb' : pd_g1_bad x σ (pd_g1_f x σ i) := (pd_g1_bad_congr x σ (pd_g1_f_div x σ i)).2 hb
    apply Fin.ext
    rw [pd_g1_f_bad x σ hb', pd_g1_f_bad x σ hb]
    split_ifs <;> omega
  · rw [pd_g1_f_good x σ hb, pd_g1_f_good x σ hb]
theorem pd_g1_bad_iff {n : ℕ} (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) {i i' : Fin n}
    (hi : i.val % 2 = 0) (hv : i'.val = i.val + 1) :
    pd_g1_bad x σ i ↔ (x (pd_pr i) (σ i) = false ∧ x (pd_pr i) (σ i') = true) := by
  constructor
  · rintro ⟨e, o, he, heo, ho, h1, h2⟩
    have h3 : e = i := Fin.ext (by omega)
    have h4 : o = i' := Fin.ext (by omega)
    rw [h3] at h1
    rw [h4] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨i, i', hi, rfl, hv, h1, h2⟩
theorem pd_g1_bad_diff {n : ℕ} (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hb : pd_g1_bad x σ i) (hm : pd_mate i j) : x (pd_pr i) (σ i) ≠ x (pd_pr i) (σ j) := by
  have hj := pd_g1_mate_val hm
  by_cases h : i.val % 2 = 0
  · rw [ite_eq_left h] at hj
    obtain ⟨h1, h2⟩ := (pd_g1_bad_iff x σ h hj).1 hb
    rw [h1, h2]
    decide
  · rw [ite_eq_right h] at hj
    have hj2 : j.val % 2 = 0 := by omega
    have hi2 : i.val = j.val + 1 := by omega
    have hb' : pd_g1_bad x σ j := (pd_g1_bad_congr x σ hm.1).2 hb
    obtain ⟨h1, h2⟩ := (pd_g1_bad_iff x σ hj2 hi2).1 hb'
    have hp : pd_pr j = pd_pr i := Fin.ext hm.1
    rw [hp] at h1 h2
    rw [h1, h2]
    decide
theorem pd_g1_ex_mate {n : ℕ} {r r' : Fin n} (hm : pd_mate r r') (P : Fin n → Prop) :
    (∃ i', pd_mate r i' ∧ P i') ↔ P r' := by
  constructor
  · rintro ⟨i', hi', hP⟩
    have h1 := pd_g1_mate_val hi'
    have h2 := pd_g1_mate_val hm
    have h3 : i' = r' := Fin.ext (by rw [h1, h2])
    rw [h3] at hP
    exact hP
  · intro h
    exact ⟨r', hm, h⟩
theorem pd_canon_exists (n : ℕ) (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    ∃ π ∈ pd_canon x, pd_forced x π = pd_forced x σ := by
  refine ⟨(Function.Involutive.toPerm (pd_g1_f x σ) (pd_g1_f_invol x σ)).trans σ, ?_, ?_⟩
  · simp only [pd_canon, mem_filter, mem_univ, true_and, Equiv.trans_apply,
      Function.Involutive.coe_toPerm]
    intro i i' hi hm
    have hv := pd_g1_mate_val hm
    rw [ite_eq_left hi] at hv
    by_cases hb : pd_g1_bad x σ i
    · have hb' : pd_g1_bad x σ i' := (pd_g1_bad_congr x σ hm.1).2 hb
      have h1 : pd_g1_f x σ i = i' := by
        apply Fin.ext
        rw [pd_g1_f_bad x σ hb, ite_eq_left hi, hv]
      have h2 : pd_g1_f x σ i' = i := by
        apply Fin.ext
        rw [pd_g1_f_bad x σ hb']
        split_ifs <;> omega
      rw [h1, h2]
      obtain ⟨-, h3⟩ := (pd_g1_bad_iff x σ hi hv).1 hb
      rw [h3]
      simp
    · have hb' : ¬ pd_g1_bad x σ i' := fun h => hb ((pd_g1_bad_congr x σ hm.1).1 h)
      rw [pd_g1_f_good x σ hb, pd_g1_f_good x σ hb']
      intro h
      exact hb ((pd_g1_bad_iff x σ hi hv).2 h)
  · ext ⟨r, col⟩
    simp only [pd_forced, mem_filter, mem_univ, true_and]
    simp only [Equiv.trans_apply, Function.Involutive.coe_toPerm]
    by_cases hb : pd_g1_bad x σ r
    · have hm : pd_mate r (pd_g1_f x σ r) := by
        have h1 := pd_g1_f_bad x σ hb
        unfold pd_mate
        refine ⟨?_, ?_⟩
        · rw [h1]
          split_ifs <;> omega
        · intro h
          have h2 := congrArg Fin.val h
          rw [h1] at h2
          split_ifs at h2 <;> omega
      have hfr' : pd_g1_f x σ (pd_g1_f x σ r) = r := pd_g1_f_invol x σ r
      have hdiff := pd_g1_bad_diff x σ hb hm
      simp only [pd_g1_ex_mate hm, hfr']
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 ⟨Ne.symm hdiff, h⟩, fun h => h1 h.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 ⟨hdiff, h⟩, fun h => h1 h.2⟩
    · have hfr : pd_g1_f x σ r = r := pd_g1_f_good x σ hb
      have hfm : ∀ i', pd_mate r i' → pd_g1_f x σ i' = i' := fun i' hi' =>
        pd_g1_f_good x σ (fun h => hb ((pd_g1_bad_congr x σ hi'.1).1 h))
      rw [hfr]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rintro ⟨i', hi', h3, h4⟩
        apply h2
        refine ⟨i', hi', ?_, ?_⟩
        · rw [hfm i' hi']
          exact h3
        · rw [hfm i' hi']
          exact h4
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rintro ⟨i', hi', h3, h4⟩
        apply h2
        rw [hfm i' hi'] at h3 h4
        exact ⟨i', hi', h3, h4⟩
theorem pd_g2_prod (M : ℕ) : ∀ (n q : ℕ), q ≤ n → ∀ (a : Fin n → ℕ), (∀ t, a t ≤ M) →
    (∀ t : Fin n, t.val < q → 4 * a t ≤ 3 * M) → 4^q * ∏ t, a t ≤ 3^q * M^n := by
  intro n
  induction n with
  | zero =>
    intro q hq a _ _
    have hq0 : q = 0 := by omega
    subst hq0
    simp
  | succ n ih =>
    intro q hq a h1 h2
    rw [Fin.prod_univ_succ, pow_succ M n]
    rcases q with _ | q
    · have hih := ih 0 (Nat.zero_le _) (fun t => a t.succ) (fun t => h1 _)
        (fun t ht => absurd ht (Nat.not_lt_zero _))
      simp only [pow_zero, one_mul] at hih ⊢
      calc a 0 * ∏ t : Fin n, a t.succ ≤ M * M^n := Nat.mul_le_mul (h1 0) hih
        _ = M^n * M := by ring
    · have hih := ih q (by omega) (fun t => a t.succ) (fun t => h1 _)
        (fun t ht => h2 t.succ (by simp only [Fin.val_succ]; omega))
      have h0 := h2 0 (by simp)
      calc 4^(q+1) * (a 0 * ∏ t : Fin n, a t.succ)
          = (4 * a 0) * (4^q * ∏ t : Fin n, a t.succ) := by ring
        _ ≤ (3 * M) * (3^q * M^n) := Nat.mul_le_mul h0 hih
        _ = 3^(q+1) * (M^n * M) := by ring
theorem pd_g2_flip {α : Type*} [Fintype α] [DecidableEq α] (a b : α) (hab : a ≠ b) :
    4 * (univ.filter (fun y : α → Bool => ¬ (y a = false ∧ y b = true))).card ≤
      3 * Fintype.card (α → Bool) := by
  have hGB := Finset.card_filter_add_card_filter_not (s := (univ : Finset (α → Bool)))
    (fun y : α → Bool => y a = false ∧ y b = true)
  rw [Finset.card_univ] at hGB
  have hfl : ∀ s y : α → Bool, (fun i => xor ((fun i => xor (y i) (s i)) i) (s i)) = y := by
    intro s y
    funext i
    show xor (xor (y i) (s i)) (s i) = y i
    cases y i <;> cases s i <;> rfl
  have hsub : univ.filter (fun y : α → Bool => ¬ (y a = false ∧ y b = true)) ⊆
      ((univ.filter (fun y : α → Bool => y a = false ∧ y b = true)).image
          (fun y i => xor (y i) (decide (i = a))) ∪
        (univ.filter (fun y : α → Bool => y a = false ∧ y b = true)).image
          (fun y i => xor (y i) (decide (i = b)))) ∪
        (univ.filter (fun y : α → Bool => y a = false ∧ y b = true)).image
          (fun y i => xor (y i) (decide (i = a) || decide (i = b))) := by
    intro y hy
    have hy2 := (mem_filter.1 hy).2
    cases hya : y a <;> cases hyb : y b
    · refine mem_union.2 (Or.inl (mem_union.2 (Or.inr (mem_image.2
        ⟨fun i => xor (y i) (decide (i = b)), ?_, hfl (fun i => decide (i = b)) y⟩))))
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp [hya, hyb, hab]
    · exact absurd ⟨hya, hyb⟩ hy2
    · refine mem_union.2 (Or.inr (mem_image.2
        ⟨fun i => xor (y i) (decide (i = a) || decide (i = b)), ?_,
          hfl (fun i => decide (i = a) || decide (i = b)) y⟩))
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp [hya, hyb, hab, Ne.symm hab]
    · refine mem_union.2 (Or.inl (mem_union.2 (Or.inl (mem_image.2
        ⟨fun i => xor (y i) (decide (i = a)), ?_, hfl (fun i => decide (i = a)) y⟩))))
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp [hya, hyb, Ne.symm hab]
  have hc := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le
    ((univ.filter (fun y : α → Bool => y a = false ∧ y b = true)).image
          (fun y i => xor (y i) (decide (i = a))) ∪
        (univ.filter (fun y : α → Bool => y a = false ∧ y b = true)).image
          (fun y i => xor (y i) (decide (i = b))))
    ((univ.filter (fun y : α → Bool => y a = false ∧ y b = true)).image
          (fun y i => xor (y i) (decide (i = a) || decide (i = b))))
  have hu2 := Finset.card_union_le
    ((univ.filter (fun y : α → Bool => y a = false ∧ y b = true)).image
          (fun y i => xor (y i) (decide (i = a))))
    ((univ.filter (fun y : α → Bool => y a = false ∧ y b = true)).image
          (fun y i => xor (y i) (decide (i = b))))
  have hi1 := Finset.card_image_le (s := univ.filter (fun y : α → Bool => y a = false ∧ y b = true))
    (f := fun y i => xor (y i) (decide (i = a)))
  have hi2 := Finset.card_image_le (s := univ.filter (fun y : α → Bool => y a = false ∧ y b = true))
    (f := fun y i => xor (y i) (decide (i = b)))
  have hi3 := Finset.card_image_le (s := univ.filter (fun y : α → Bool => y a = false ∧ y b = true))
    (f := fun y i => xor (y i) (decide (i = a) || decide (i = b)))
  omega
theorem pd_g2_main (n : ℕ) (P : (Fin n → Fin n → Bool) → Prop) [DecidablePred P]
    (S : Fin n → Finset (Fin n → Bool)) (hP : ∀ x, P x → ∀ t, x t ∈ S t)
    (h1 : ∀ t, (S t).card ≤ 2^n) (h2 : ∀ t : Fin n, t.val < n/2 → 4 * (S t).card ≤ 3 * 2^n) :
    4^(n/2) * (univ.filter P).card ≤ 3^(n/2) * (2^n)^n := by
  have hsub : univ.filter P ⊆ Fintype.piFinset S := by
    intro x hx
    rw [Fintype.mem_piFinset]
    exact hP x (mem_filter.1 hx).2
  calc 4^(n/2) * (univ.filter P).card ≤ 4^(n/2) * (Fintype.piFinset S).card :=
        Nat.mul_le_mul_left _ (card_le_card hsub)
    _ = 4^(n/2) * ∏ t, (S t).card := by rw [Fintype.card_piFinset]
    _ ≤ 3^(n/2) * (2^n)^n := pd_g2_prod (2^n) n (n/2) (Nat.div_le_self _ _) _ h1 h2
theorem pd_g2_key (n : ℕ) (π : Equiv.Perm (Fin n)) :
    4^(n/2) * (univ.filter (fun x : Fin n → Fin n → Bool => π ∈ pd_canon x)).card ≤
      3^(n/2) * (2^n)^n := by
  apply pd_g2_main n _ (fun t => univ.filter (fun y : Fin n → Bool =>
        ∀ i i' : Fin n, i.val % 2 = 0 → pd_mate i i' → pd_pr i = t →
          ¬ (y (π i) = false ∧ y (π i') = true)))
  · intro x hx t
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    intro i i' hi hm hpr
    have hx2 := (mem_filter.1 hx).2
    subst hpr
    exact hx2 i i' hi hm
  · intro t
    refine (card_filter_le _ _).trans ?_
    simp
  · intro t ht
    have hlt0 : 2 * t.val < n := by omega
    have hlt1 : 2 * t.val + 1 < n := by omega
    have hne : π ⟨2 * t.val, hlt0⟩ ≠ π ⟨2 * t.val + 1, hlt1⟩ := by
      intro h
      have h' := congrArg Fin.val (π.injective h)
      simp at h'
    have hS : univ.filter (fun y : Fin n → Bool =>
        ∀ i i' : Fin n, i.val % 2 = 0 → pd_mate i i' → pd_pr i = t →
          ¬ (y (π i) = false ∧ y (π i') = true)) ⊆
        univ.filter (fun y : Fin n → Bool =>
          ¬ (y (π ⟨2 * t.val, hlt0⟩) = false ∧ y (π ⟨2 * t.val + 1, hlt1⟩) = true)) := by
      intro y hy
      refine mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2 _ _ ?_ ?_ ?_⟩
      · show (2 * t.val) % 2 = 0
        omega
      · refine ⟨?_, ?_⟩
        · show (2 * t.val + 1) / 2 = (2 * t.val) / 2
          omega
        · intro h
          have h' := congrArg Fin.val h
          simp at h'
      · apply Fin.ext
        show (2 * t.val) / 2 = t.val
        omega
    calc 4 * (univ.filter (fun y : Fin n → Bool =>
        ∀ i i' : Fin n, i.val % 2 = 0 → pd_mate i i' → pd_pr i = t →
          ¬ (y (π i) = false ∧ y (π i') = true))).card ≤ 4 * (univ.filter (fun y : Fin n → Bool =>
          ¬ (y (π ⟨2 * t.val, hlt0⟩) = false ∧ y (π ⟨2 * t.val + 1, hlt1⟩) = true))).card :=
          Nat.mul_le_mul_left _ (card_le_card hS)
      _ ≤ 3 * Fintype.card (Fin n → Bool) := pd_g2_flip _ _ hne
      _ = 3 * 2^n := by simp
theorem pd_avg (n : ℕ) :
    ∃ x : Fin n → Fin n → Bool, 4^(n/2) * (pd_canon x).card ≤ n.factorial * 3^(n/2) := by
  have hdc : ∑ x : Fin n → Fin n → Bool, (pd_canon x).card =
      ∑ π : Equiv.Perm (Fin n), (univ.filter (fun x : Fin n → Fin n → Bool => π ∈ pd_canon x)).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset (Fin n → Fin n → Bool))) (t := (univ : Finset (Equiv.Perm (Fin n))))
      (r := fun x π => π ∈ pd_canon x)
    have hA : ∀ x : Fin n → Fin n → Bool,
        (univ : Finset (Equiv.Perm (Fin n))).bipartiteAbove (fun x π => π ∈ pd_canon x) x = pd_canon x := by
      intro x
      ext π
      simp [Finset.bipartiteAbove]
    simp only [hA] at h
    rw [h]
    rfl
  have hsum : ∑ x : Fin n → Fin n → Bool, 4^(n/2) * (pd_canon x).card ≤
      ∑ x : Fin n → Fin n → Bool, n.factorial * 3^(n/2) := by
    rw [← Finset.mul_sum, hdc, Finset.mul_sum]
    calc ∑ π : Equiv.Perm (Fin n), 4^(n/2) *
          (univ.filter (fun x : Fin n → Fin n → Bool => π ∈ pd_canon x)).card
        ≤ ∑ π : Equiv.Perm (Fin n), 3^(n/2) * (2^n)^n :=
          Finset.sum_le_sum (fun π _ => pd_g2_key n π)
      _ = ∑ x : Fin n → Fin n → Bool, n.factorial * 3^(n/2) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin]
        simp only [smul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        ring
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨x, hx⟩
theorem pd_g3_graph_card (n : ℕ) (σ : Equiv.Perm (Fin n)) : (pd_graph σ).card = n := by
  have hgi : pd_graph σ = (univ : Finset (Fin n)).image (fun i => (i, σ i)) := by
    ext ⟨a, b⟩
    simp [pd_graph]
  rw [hgi, card_image_of_injective]
  · simp
  · intro a b hab
    exact congrArg Prod.fst hab
theorem pd_g3_notforced (n : ℕ) (x : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n))
    (i j : Fin n) (h : (i, j) ∉ pd_forced x π) :
    π i = j ∨ ∃ i', pd_mate i i' ∧ x (pd_pr i) (π i) ≠ x (pd_pr i) (π i') ∧ π i' = j := by
  by_contra hno
  apply h
  rw [not_or] at hno
  exact mem_filter.2 ⟨mem_univ _, hno.1, hno.2⟩
theorem pd_g3_row (n : ℕ) (x : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n))
    (Y Yb : Finset (pd_Cell n)) (h : pd_ccov (pd_hm x) Y Yb) (hF : pd_forced x π ⊆ Yb)
    (i j j' : Fin n) (hc : (i, j) ∉ Yb) (hc' : (i, j') ∉ Yb) : j = j' := by
  have hx : ∀ i', pd_mate i i' → x (pd_pr i) j = x (pd_pr i) j' := by
    intro i' hm
    cases hxj : x (pd_pr i) j <;> cases hxj' : x (pd_pr i) j'
    · rfl
    · have hh : pd_hm x (i, j') (i, j) := Or.inl ⟨rfl, ⟨i', hm⟩, hxj', hxj⟩
      rcases h.2 (i, j') (i, j) hh with h1 | h1
      · exact absurd h1 hc'
      · exact absurd h1 hc
    · have hh : pd_hm x (i, j) (i, j') := Or.inl ⟨rfl, ⟨i', hm⟩, hxj, hxj'⟩
      rcases h.2 (i, j) (i, j') hh with h1 | h1
      · exact absurd h1 hc
      · exact absurd h1 hc'
    · rfl
  have n1 := pd_g3_notforced n x π i j (fun hh => hc (hF hh))
  have n2 := pd_g3_notforced n x π i j' (fun hh => hc' (hF hh))
  rcases n1 with e1 | ⟨i1, hm1, hx1, e1⟩ <;> rcases n2 with e2 | ⟨i2, hm2, hx2, e2⟩
  · exact e1.symm.trans e2
  · exact (hx2 (by rw [e1, e2]; exact hx i2 hm2)).elim
  · exact (hx1 (by rw [e1, e2]; exact (hx i1 hm1).symm)).elim
  · have h12 : i1 = i2 := by
      obtain ⟨a1, b1⟩ := hm1
      obtain ⟨a2, b2⟩ := hm2
      have b1' : i1.val ≠ i.val := fun hh => b1 (Fin.ext hh)
      have b2' : i2.val ≠ i.val := fun hh => b2 (Fin.ext hh)
      apply Fin.ext
      omega
    rw [← e1, ← e2, h12]
theorem pd_cell_int (n : ℕ) (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    pd_ccov (pd_hm x) (pd_graph σ) (univ \ pd_graph σ) ∧ pd_forced x σ ⊆ univ \ pd_graph σ ∧
    (pd_graph σ).card + 2 * (univ \ pd_graph σ).card = 2*n*n - n := by
  refine ⟨⟨fun c => ?_, fun c c' hcc => ?_⟩, fun c hc => ?_, ?_⟩
  · by_cases hc : c ∈ pd_graph σ
    · exact Or.inl hc
    · exact Or.inr (mem_sdiff.2 ⟨mem_univ _, hc⟩)
  · obtain ⟨a, b⟩ := c
    obtain ⟨a', b'⟩ := c'
    by_contra hcon
    rw [not_or, mem_sdiff, mem_sdiff] at hcon
    have h1 : σ a = b := by
      by_contra hh
      exact hcon.1 ⟨mem_univ _, fun hm => hh (mem_filter.1 hm).2⟩
    have h2 : σ a' = b' := by
      by_contra hh
      exact hcon.2 ⟨mem_univ _, fun hm => hh (mem_filter.1 hm).2⟩
    rcases hcc with ⟨he, -, hx1, hx2⟩ | ⟨-, he2, he3⟩
    · have he' : a = a' := he
      subst he'
      have hb : b = b' := h1.symm.trans h2
      subst hb
      have hx1' : x (pd_pr a) b = true := hx1
      have hx2' : x (pd_pr a) b = false := hx2
      rw [hx1'] at hx2'
      exact absurd hx2' (by decide)
    · have he3' : b = b' := he3
      have he2' : a'.val = a.val + 1 := he2
      have hae : a = a' := σ.injective (h1.trans (he3'.trans h2.symm))
      rw [hae] at he2'
      omega
  · exact mem_sdiff.2 ⟨mem_univ _, fun hm => (mem_filter.1 hc).2.1 (mem_filter.1 hm).2⟩
  · have hg := pd_g3_graph_card n σ
    have h2 : (univ \ pd_graph σ).card + (pd_graph σ).card = (univ : Finset (pd_Cell n)).card :=
      card_sdiff_add_card_eq_card (subset_univ _)
    have h3 : (univ : Finset (pd_Cell n)).card = n * n := by simp
    have h4 : 2*n*n = 2*(n*n) := by ring
    omega
theorem pd_used_forced (n : ℕ) (x : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (t : ℕ)
    (j : Fin n) :
    (∃ i : Fin n, i.val / 2 = t ∧ σ i = j) ↔ (∃ i : Fin n, i.val / 2 = t ∧ (i, j) ∉ pd_forced x σ) := by
  constructor
  · rintro ⟨i, hi, hσ⟩
    exact ⟨i, hi, fun hf => (mem_filter.1 hf).2.1 hσ⟩
  · rintro ⟨i, hi, hf⟩
    rcases pd_g3_notforced n x σ i j hf with hσ | ⟨i', ⟨hm1, -⟩, -, hi'⟩
    · exact ⟨i, hi, hσ⟩
    · exact ⟨i', hm1.trans hi, hi'⟩
theorem pd_hm_typ (n : ℕ) (x : Fin n → Fin n → Bool) (c c' : pd_Cell n) :
    pd_hm x c c' → pd_typ x c ≠ pd_typ x c' := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := c'
  rintro (⟨he, ⟨i', hm1, hm2⟩, hx1, hx2⟩ | ⟨he1, he2, he3⟩)
  · have he' : a = a' := he
    subst he'
    have hm1' : i'.val / 2 = a.val / 2 := hm1
    have hne : i'.val ≠ a.val := fun hh => hm2 (Fin.ext hh)
    have hlt : a.val / 2 * 2 + 1 < n := by
      have := i'.isLt
      have := a.isLt
      omega
    have hx1' : x (pd_pr a) b = true := hx1
    have hx2' : x (pd_pr a) b' = false := hx2
    have key : ∀ d : Bool, (true != d) ≠ (false != d) := by decide
    show (if a.val / 2 * 2 + 1 < n then (x (pd_pr a) b != decide (a.val % 2 = 1)) else true) ≠
      (if a.val / 2 * 2 + 1 < n then (x (pd_pr a) b' != decide (a.val % 2 = 1)) else true)
    rw [ite_eq_left hlt, ite_eq_left hlt, hx1', hx2']
    exact key _
  · have he1' : a.val % 2 = 0 := he1
    have he2' : a'.val = a.val + 1 := he2
    have he3' : b = b' := he3
    subst he3'
    have hlt : a.val / 2 * 2 + 1 < n := by
      have := a'.isLt
      omega
    have hlt' : a'.val / 2 * 2 + 1 < n := by
      have := a'.isLt
      omega
    have hpr : pd_pr a = pd_pr a' := Fin.ext (show a.val / 2 = a'.val / 2 by omega)
    have key : ∀ v : Bool, (v != false) ≠ (v != true) := by decide
    show (if a.val / 2 * 2 + 1 < n then (x (pd_pr a) b != decide (a.val % 2 = 1)) else true) ≠
      (if a'.val / 2 * 2 + 1 < n then (x (pd_pr a') b != decide (a'.val % 2 = 1)) else true)
    rw [ite_eq_left hlt, ite_eq_left hlt', hpr, decide_eq_false (show ¬ (a.val % 2 = 1) by omega),
      decide_eq_true (show a'.val % 2 = 1 by omega)]
    exact key _
theorem pd_cell_lb (n : ℕ) (x : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n))
    (Y Yb : Finset (pd_Cell n)) (h : pd_ccov (pd_hm x) Y Yb) (hF : pd_forced x π ⊆ Yb) :
    2*n*n - n ≤ Y.card + 2 * Yb.card := by
  have hU : (univ \ Yb).card ≤ (univ : Finset (Fin n)).card := by
    refine card_le_card_of_injOn (fun c : pd_Cell n => c.1) ?_ ?_
    · intro c _
      simp
    · intro c hc c' hc' hcc
      obtain ⟨a, b⟩ := c
      obtain ⟨a', b'⟩ := c'
      simp only [mem_coe, mem_sdiff, mem_univ, true_and] at hc hc'
      have hcc' : a = a' := hcc
      subst hcc'
      rw [pd_g3_row n x π Y Yb h hF a b b' hc hc']
  have hcov : Y ∪ Yb = univ := by
    apply eq_univ_of_forall
    intro c
    exact mem_union.2 (h.1 c)
  have h1 : (Y ∪ Yb).card ≤ Y.card + Yb.card := card_union_le _ _
  have h2 : (univ \ Yb).card + Yb.card = (univ : Finset (pd_Cell n)).card :=
    card_sdiff_add_card_eq_card (subset_univ _)
  have h3 : (univ : Finset (pd_Cell n)).card = n * n := by simp
  have h4 : (univ : Finset (Fin n)).card = n := by simp
  have h5 : 2*n*n = 2*(n*n) := by ring
  rw [hcov, h3] at h1
  rw [h3] at h2
  rw [h4] at hU
  omega
theorem pd_g4_mate_uniq {n : ℕ} {i a b : Fin n} (ha : pd_mate i a) (hb : pd_mate i b) :
    a = b := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have h1 : a.val ≠ i.val := fun e => ha2 (Fin.ext e)
  have h2 : b.val ≠ i.val := fun e => hb2 (Fin.ext e)
  apply Fin.ext
  omega
theorem pd_g4_mate_symm {n : ℕ} {i a : Fin n} (ha : pd_mate i a) : pd_mate a i :=
  ⟨ha.1.symm, fun e => ha.2 e.symm⟩
theorem pd_g4_bool {a b : Bool} (h : a ≠ b) :
    (a = true ∧ b = false) ∨ (a = false ∧ b = true) := by
  revert h
  cases a <;> cases b <;> decide
theorem pd_g4_nf {n : ℕ} (x : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : (i, j) ∉ pd_forced x π) :
    π i = j ∨ ∃ m, pd_mate i m ∧ x (pd_pr i) (π i) ≠ x (pd_pr i) (π m) ∧ π m = j := by
  by_cases hj : π i = j
  · exact Or.inl hj
  · right
    by_contra hc
    exact h (mem_filter.2 ⟨mem_univ _, hj, hc⟩)
theorem pd_g4_hm_row {n : ℕ} (x : Fin n → Fin n → Bool) (i m j j' : Fin n) (hm : pd_mate i m)
    (h1 : x (pd_pr i) j = true) (h2 : x (pd_pr i) j' = false) : pd_hm x (i, j) (i, j') :=
  Or.inl ⟨rfl, ⟨m, hm⟩, h1, h2⟩
theorem pd_g4_hm_col {n : ℕ} (x : Fin n → Fin n → Bool) (i i' j : Fin n) (h0 : i.val % 2 = 0)
    (h1 : i'.val = i.val + 1) : pd_hm x (i, j) (i', j) :=
  Or.inr ⟨h0, h1, rfl⟩
theorem pd_g4_ex {n : ℕ} (x : Fin n → Fin n → Bool) (τ : Fin n → Fin n) (i m j : Fin n)
    (hm : pd_mate i m) (hx : x (pd_pr i) (τ i) ≠ x (pd_pr i) (τ m)) :
    (∃ i', pd_mate i i' ∧ x (pd_pr i) (τ i) ≠ x (pd_pr i) (τ i') ∧ τ i' = j) ↔ τ m = j := by
  constructor
  · rintro ⟨i', hi', -, hj⟩
    rw [pd_g4_mate_uniq hm hi']
    exact hj
  · intro hj
    exact ⟨m, hm, hx, hj⟩
theorem pd_g4_row {n : ℕ} (x : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n))
    (Y Yb : Finset (pd_Cell n)) (h : pd_ccov (pd_hm x) Y Yb) (hF : pd_forced x π ⊆ Yb)
    (i j j' : Fin n) (hj : (i, j) ∉ Yb) (hj' : (i, j') ∉ Yb) : j = j' := by
  by_contra hne
  have key : (∃ m, pd_mate i m) ∧ x (pd_pr i) j ≠ x (pd_pr i) j' := by
    rcases pd_g4_nf x π i j (fun hh => hj (hF hh)) with h1 | ⟨m, hm, hx, hmj⟩ <;>
      rcases pd_g4_nf x π i j' (fun hh => hj' (hF hh)) with h2 | ⟨m', hm', hx', hmj'⟩
    · exact absurd (h1.symm.trans h2) hne
    · subst h1
      subst hmj'
      exact ⟨⟨m', hm'⟩, hx'⟩
    · subst hmj
      subst h2
      exact ⟨⟨m, hm⟩, Ne.symm hx⟩
    · have e := pd_g4_mate_uniq hm hm'
      subst e
      exact absurd (hmj.symm.trans hmj') hne
  obtain ⟨⟨m, hm⟩, hx⟩ := key
  rcases pd_g4_bool hx with ⟨hxj, hxj'⟩ | ⟨hxj, hxj'⟩
  · rcases h.2 _ _ (pd_g4_hm_row x i m j j' hm hxj hxj') with h3 | h3
    · exact hj h3
    · exact hj' h3
  · rcases h.2 _ _ (pd_g4_hm_row x i m j' j hm hxj' hxj) with h3 | h3
    · exact hj' h3
    · exact hj h3
theorem pd_g4_col {n : ℕ} (x : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n))
    (Y Yb : Finset (pd_Cell n)) (h : pd_ccov (pd_hm x) Y Yb) (hF : pd_forced x π ⊆ Yb)
    (i i' j : Fin n) (hj : (i, j) ∉ Yb) (hj' : (i', j) ∉ Yb) : i = i' := by
  have e1 : ∃ k : Fin n, k.val / 2 = i.val / 2 ∧ π k = j := by
    rcases pd_g4_nf x π i j (fun hh => hj (hF hh)) with h1 | ⟨m, hm, -, hmj⟩
    · exact ⟨i, rfl, h1⟩
    · exact ⟨m, hm.1, hmj⟩
  have e2 : ∃ k : Fin n, k.val / 2 = i'.val / 2 ∧ π k = j := by
    rcases pd_g4_nf x π i' j (fun hh => hj' (hF hh)) with h1 | ⟨m, hm, -, hmj⟩
    · exact ⟨i', rfl, h1⟩
    · exact ⟨m, hm.1, hmj⟩
  obtain ⟨k1, hk1, hpk1⟩ := e1
  obtain ⟨k2, hk2, hpk2⟩ := e2
  have hk : k1 = k2 := π.injective (hpk1.trans hpk2.symm)
  subst hk
  by_contra hne
  have hne' : i.val ≠ i'.val := fun e => hne (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · rcases h.2 _ _ (pd_g4_hm_col x i i' j (by omega) (by omega)) with h3 | h3
    · exact hj h3
    · exact hj' h3
  · rcases h.2 _ _ (pd_g4_hm_col x i' i j (by omega) (by omega)) with h3 | h3
    · exact hj' h3
    · exact hj h3
theorem pd_cell_eq (n : ℕ) (x : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n))
    (Y Yb : Finset (pd_Cell n)) (h : pd_ccov (pd_hm x) Y Yb) (hF : pd_forced x π ⊆ Yb)
    (heq : Y.card + 2 * Yb.card = 2*n*n - n) :
    ∃ σ, pd_forced x σ = pd_forced x π ∧ Y = pd_graph σ ∧ Yb = univ \ pd_graph σ := by
  obtain ⟨U, hU⟩ : ∃ U : Finset (pd_Cell n), U = univ \ Yb := ⟨_, rfl⟩
  have hmemU : ∀ c, c ∈ U ↔ c ∉ Yb := fun c => by
    rw [hU, mem_sdiff]
    exact ⟨fun hc => hc.2, fun hc => ⟨mem_univ c, hc⟩⟩
  have hinj : Set.InjOn Prod.fst (U : Set (pd_Cell n)) := by
    intro c hc c' hc' hcc
    have hc1 : c ∉ Yb := (hmemU c).1 (mem_coe.1 hc)
    have hc2 : c' ∉ Yb := (hmemU c').1 (mem_coe.1 hc')
    have e := pd_g4_row x π Y Yb h hF c.1 c.2 c'.2 hc1 (by rw [hcc]; exact hc2)
    exact Prod.ext hcc e
  have hUcard : U.card ≤ n := by
    have e : U.card ≤ (univ : Finset (Fin n)).card :=
      card_le_card_of_injOn Prod.fst (by intro c _; simp) hinj
    simpa using e
  have hYb : Yb.card + U.card = n * n := by
    have e := card_sdiff_add_card_eq_card (subset_univ Yb)
    rw [← hU] at e
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at e
    omega
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hsq : 2 * n * n = 2 * (n * n) := by ring
  have hUY : U ⊆ Y := fun c hc => (h.1 c).resolve_right ((hmemU c).1 hc)
  have hYU : Y ⊆ U := by
    intro c hc
    by_contra hcU
    have hsub : insert c U ⊆ Y := insert_subset hc hUY
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hcU] at hcard
    omega
  have hYeq : Y = U := Subset.antisymm hYU hUY
  have hUn : U.card = n := by
    rw [hYeq] at heq
    omega
  have himg : U.image Prod.fst = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, hUn, Fintype.card_fin]
  have hrow : ∀ i : Fin n, ∃ j, (i, j) ∉ Yb := by
    intro i
    have hi : i ∈ U.image Prod.fst := by rw [himg]; exact mem_univ i
    obtain ⟨c, hc, hci⟩ := mem_image.1 hi
    refine ⟨c.2, ?_⟩
    rw [← hci]
    exact (hmemU c).1 hc
  choose f hf using hrow
  have hfinj : Function.Injective f := by
    intro i i' hii
    exact pd_g4_col x π Y Yb h hF i i' (f i) (hf i) (by rw [hii]; exact hf i')
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i = f i :=
    ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun i => rfl⟩
  have hσU : ∀ i j, (i, j) ∉ Yb ↔ σ i = j := by
    intro i j
    constructor
    · intro hc
      rw [hσ]
      exact pd_g4_row x π Y Yb h hF i (f i) j (hf i) hc
    · intro e
      rw [← e, hσ]
      exact hf i
  have hnf : ∀ i, π i = σ i ∨
      ∃ m, pd_mate i m ∧ x (pd_pr i) (π i) ≠ x (pd_pr i) (π m) ∧ π m = σ i :=
    fun i => pd_g4_nf x π i (σ i) (fun hh => (hσU i (σ i)).2 rfl (hF hh))
  have hpair : ∀ i i', pd_mate i i' → σ i' = π i' ∨ σ i' = π i := by
    intro i i' hi'
    rcases hnf i' with h1 | ⟨m, hm, -, hmj⟩
    · exact Or.inl h1.symm
    · right
      rw [← hmj, pd_g4_mate_uniq hm (pd_g4_mate_symm hi')]
  have hstruct : ∀ i, (σ i = π i ∧ ∀ i', pd_mate i i' → σ i' = π i') ∨
      (∃ m, pd_mate i m ∧ σ i = π m ∧ σ m = π i ∧ x (pd_pr i) (π i) ≠ x (pd_pr i) (π m)) := by
    intro i
    rcases hnf i with h1 | ⟨m, hm, hx, hmj⟩
    · left
      refine ⟨h1.symm, fun i' hi' => ?_⟩
      rcases hpair i i' hi' with h2 | h2
      · exact h2
      · exact absurd (σ.injective (h2.trans h1)) hi'.2
    · right
      refine ⟨m, hm, hmj.symm, ?_, hx⟩
      rcases hpair i m hm with h2 | h2
      · exact absurd (σ.injective (h2.trans hmj)) hm.2
      · exact h2
  have hforced : pd_forced x σ = pd_forced x π := by
    ext ⟨i, j⟩
    simp only [pd_forced, mem_filter, mem_univ, true_and]
    rcases hstruct i with ⟨h1, h2⟩ | ⟨m, hm, h1, h2, hx⟩
    · rw [h1]
      constructor
      · rintro ⟨ha, hb⟩
        refine ⟨ha, ?_⟩
        rintro ⟨i', hi', hx', hj'⟩
        apply hb
        refine ⟨i', hi', ?_, ?_⟩
        · rw [h2 i' hi']
          exact hx'
        · rw [h2 i' hi']
          exact hj'
      · rintro ⟨ha, hb⟩
        refine ⟨ha, ?_⟩
        rintro ⟨i', hi', hx', hj'⟩
        apply hb
        refine ⟨i', hi', ?_, ?_⟩
        · rw [← h2 i' hi']
          exact hx'
        · rw [← h2 i' hi']
          exact hj'
    · have hxσ : x (pd_pr i) (σ i) ≠ x (pd_pr i) (σ m) := by
        rw [h1, h2]
        exact Ne.symm hx
      have e1 := pd_g4_ex x σ i m j hm hxσ
      have e2 := pd_g4_ex x π i m j hm hx
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨fun e => hb (e1.2 (h2.trans e)), fun hE => ha (h1.trans (e2.1 hE))⟩
      · rintro ⟨ha, hb⟩
        exact ⟨fun e => hb (e2.2 (h1.symm.trans e)), fun hE => ha (h2.symm.trans (e1.1 hE))⟩
  refine ⟨σ, hforced, ?_, ?_⟩
  · ext ⟨i, j⟩
    simp only [pd_graph, mem_filter, mem_univ, true_and]
    rw [hYeq]
    exact (hmemU (i, j)).trans (hσU i j)
  · ext ⟨i, j⟩
    simp only [pd_graph, mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · intro hc hn
      exact (hσU i j).2 hn hc
    · intro hn
      by_contra hc
      exact hn ((hσU i j).1 hc)
theorem pd_nbr_weight (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (hΔ : (6*n*n+1) * 2^d1 < Δ ∧ (6*n*n+1) * 2^d2 < Δ) (b : Fin d1 ⊕ Fin d2) (v : Bool) :
    (univ.filter (fun u : pd_V n d1 d2 =>
      pd_adj typ hm Φ (pd_s b v) u ∧ ∀ b' r, u ≠ pd_bit b' r)).sum (pd_w n d1 d2 Δ) < Δ := by
  rw [Finset.sum_filter]
  rcases b with i | j
  · calc _ ≤ ∑ u : pd_V n d1 d2, pd_g5_F1 n d1 d2 u := by
          apply Finset.sum_le_sum
          intro u _
          split_ifs with hP
          · exact pd_g5_le1 Δ typ hm Φ i v u hP.1 hP.2
          · exact Nat.zero_le _
      _ = (6*n*n+1) * 2^d1 := pd_g5_sumF1 n d1 d2
      _ < Δ := hΔ.1
  · calc _ ≤ ∑ u : pd_V n d1 d2, pd_g5_F2 n d1 d2 u := by
          apply Finset.sum_le_sum
          intro u _
          split_ifs with hP
          · exact pd_g5_le2 Δ typ hm Φ j v u hP.1 hP.2
          · exact Nat.zero_le _
      _ = (6*n*n+1) * 2^d2 := pd_g5_sumF2 n d1 d2
      _ < Δ := hΔ.2
theorem pd_g6_fin5 : ∀ r : Fin 5, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  decide
theorem pd_g6_s_eq {n d1 d2 : ℕ} (b b' : Fin d1 ⊕ Fin d2) (r : Fin 5) (v : Bool)
    (h : (pd_bit b r : pd_V n d1 d2) = pd_s b' v) : r = 2 ∨ r = 3 := by
  cases v
  · simp [pd_s, pd_bit] at h
    exact Or.inl h.2
  · simp [pd_s, pd_bit] at h
    exact Or.inr h.2
theorem pd_g6_nb2 {n d1 d2 : ℕ} (typ : pd_Cell n → Bool) (hm : pd_Cell n → pd_Cell n → Prop)
    (Φ : pd_L d1 d2 → Finset (pd_Cell n)) (b : Fin d1 ⊕ Fin d2) (r : Fin 5) (v : pd_V n d1 d2)
    (hv : ∀ b' r', v ≠ pd_bit b' r') (h : pd_arc typ hm Φ v (pd_bit b r)) : r = 2 ∨ r = 3 := by
  rcases v with ⟨b', r'⟩ | ((h' | g) | (⟨c, f⟩ | (⟨c, f, h'⟩ | ⟨c, f, g⟩)))
  · exact absurd rfl (hv b' r')
  · simp only [pd_arc] at h
    obtain ⟨i, hi⟩ := h
    exact pd_g6_s_eq _ _ _ _ hi
  · simp only [pd_arc] at h
    obtain ⟨j, hj⟩ := h
    exact pd_g6_s_eq _ _ _ _ hj
  · simp [pd_arc, pd_bit, pd_yb] at h
  · simp only [pd_arc] at h
    obtain ⟨-, ⟨i, hi⟩ | ⟨g, -, hg⟩ | ⟨-, hy⟩⟩ := h
    · exact pd_g6_s_eq _ _ _ _ hi
    · simp [pd_bit, pd_bg] at hg
    · simp [pd_bit, pd_yb] at hy
  · simp only [pd_arc] at h
    obtain ⟨-, ⟨j, hj⟩ | ⟨h'', -, hg⟩ | ⟨-, hy⟩⟩ := h
    · exact pd_g6_s_eq _ _ _ _ hj
    · simp [pd_bit, pd_a] at hg
    · simp [pd_bit, pd_yb] at hy
theorem pd_g6_nb {n d1 d2 : ℕ} (typ : pd_Cell n → Bool) (hm : pd_Cell n → pd_Cell n → Prop)
    (Φ : pd_L d1 d2 → Finset (pd_Cell n)) (b : Fin d1 ⊕ Fin d2) (r : Fin 5) (v : pd_V n d1 d2)
    (h : pd_adj typ hm Φ (pd_bit b r) v) :
    (r = 0 ∧ (v = pd_bit b 1 ∨ v = pd_bit b 2)) ∨ (r = 1 ∧ (v = pd_bit b 0 ∨ v = pd_bit b 3)) ∨
    (r = 2 ∧ v = pd_bit b 0) ∨ (r = 3 ∧ v = pd_bit b 1) ∨
    ((r = 2 ∨ r = 3) ∧ ∀ b' r', v ≠ pd_bit b' r') := by
  rcases h with h | h
  · simp only [pd_arc, pd_bit] at h
    rcases h with ⟨h0, h1 | h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨h0, Or.inl h1⟩
    · exact Or.inl ⟨h0, Or.inr h1⟩
    · exact Or.inr (Or.inl ⟨h0, Or.inr h1⟩)
  · by_cases hv : ∃ b' r', v = pd_bit b' r'
    · obtain ⟨b', r', rfl⟩ := hv
      simp only [pd_arc, pd_bit, Sum.inl.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · have hv' : ∀ b' r', v ≠ pd_bit b' r' := fun b' r' e => hv ⟨b', r', e⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pd_g6_nb2 typ hm Φ b r v hv' h, hv'⟩)))
theorem pd_g6_val {n d1 d2 : ℕ} (B : Finset (pd_V n d1 d2)) (b : Fin d1 ⊕ Fin d2) :
    pd_val (pd_lab B) b = true ↔ (pd_bit b 3 : pd_V n d1 d2) ∈ B := by
  cases b <;> simp [pd_val, pd_lab, pd_s]
theorem pd_opt_bits (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (hΔ : (6*n*n+1) * 2^d1 < Δ ∧ (6*n*n+1) * 2^d2 < Δ) (B : Finset (pd_V n d1 d2))
    (hB : pd_opt (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B) (b : Fin d1 ⊕ Fin d2) (r : Fin 5) :
    pd_bit b r ∈ B ↔ pd_int typ Φ (pd_lab B) ∅ (pd_bit b r) := by
  have hnb := pd_g6_nb typ hm Φ b
  have e01 : pd_adj typ hm Φ (pd_bit b 0) (pd_bit b 1) := Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
  have e02 : pd_adj typ hm Φ (pd_bit b 0) (pd_bit b 2) := Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)
  have e13 : pd_adj typ hm Φ (pd_bit b 1) (pd_bit b 3) := Or.inl (Or.inr ⟨rfl, rfl⟩)
  have c01 := hB.1 _ _ e01
  have c02 := hB.1 _ _ e02
  have c13 := hB.1 _ _ e13
  have w0 : pd_w n d1 d2 Δ (pd_bit b 0) = Δ + 1 := by simp [pd_w, pd_bit]
  have w1 : pd_w n d1 d2 Δ (pd_bit b 1) = Δ + 1 := by simp [pd_w, pd_bit]
  have w2 : pd_w n d1 d2 Δ (pd_bit b 2) = Δ := by simp [pd_w, pd_bit]
  have w3 : pd_w n d1 d2 Δ (pd_bit b 3) = Δ := by simp [pd_w, pd_bit]
  have w4 : pd_w n d1 d2 Δ (pd_bit b 4) = 1 := by simp [pd_w, pd_bit]
  have ne : ∀ r r' : Fin 5, r ≠ r' → (pd_bit b r : pd_V n d1 d2) ≠ pd_bit b r' := by
    intro r r' h e
    exact h (by simpa [pd_bit] using e)
  have ex : ∀ (x : pd_V n d1 d2) (A : Finset (pd_V n d1 d2)), x ∈ B →
      (∀ v, pd_adj typ hm Φ x v → (v ∈ B ∧ v ≠ x) ∨ v ∈ A) →
      pd_w n d1 d2 Δ x ≤ A.sum (pd_w n d1 d2 Δ) := by
    intro x A hx hN
    have h := pd_exchange (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B {x} A hB
      (singleton_subset_iff.2 hx) (by
        intro u hu v huv
        rw [mem_singleton] at hu
        subst hu
        rcases hN v (huv.elim id Or.symm) with h | h
        · exact Or.inl (mem_sdiff.2 ⟨h.1, fun h' => h.2 (mem_singleton.1 h')⟩)
        · exact Or.inr h)
    rwa [sum_singleton] at h
  have hpad : pd_bit b 4 ∉ B := by
    intro h4
    have h := ex _ ∅ h4 (fun v hv => by
      exfalso
      rcases hnb 4 v hv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -⟩ <;>
        exact absurd h (by decide))
    rw [w4, sum_empty] at h
    omega
  have hs : ¬ (pd_bit b 2 ∈ B ∧ pd_bit b 3 ∈ B) := by
    rintro ⟨h2, h3⟩
    by_cases h0 : pd_bit b 0 ∈ B
    · have hlt := pd_nbr_weight n d1 d2 Δ typ hm Φ hΔ b false
      have h := ex (pd_bit b 2) (univ.filter (fun u : pd_V n d1 d2 =>
          pd_adj typ hm Φ (pd_s b false) u ∧ ∀ b' r, u ≠ pd_bit b' r)) h2 (fun v hv => by
        rcases hnb 2 v hv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨-, hv'⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact Or.inl ⟨h0, ne 0 2 (by decide)⟩
        · exact absurd h (by decide)
        · exact Or.inr (mem_filter.2 ⟨mem_univ _, hv, hv'⟩))
      rw [w2] at h
      exact absurd (lt_of_le_of_lt h hlt) (lt_irrefl _)
    · have h1 : pd_bit b 1 ∈ B := c01.resolve_left h0
      have hlt := pd_nbr_weight n d1 d2 Δ typ hm Φ hΔ b true
      have h := ex (pd_bit b 3) (univ.filter (fun u : pd_V n d1 d2 =>
          pd_adj typ hm Φ (pd_s b true) u ∧ ∀ b' r, u ≠ pd_bit b' r)) h3 (fun v hv => by
        rcases hnb 3 v hv with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨-, hv'⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact Or.inl ⟨h1, ne 1 3 (by decide)⟩
        · exact Or.inr (mem_filter.2 ⟨mem_univ _, hv, hv'⟩))
      rw [w3] at h
      exact absurd (lt_of_le_of_lt h hlt) (lt_irrefl _)
  have hs' : pd_bit b 2 ∈ B ∨ pd_bit b 3 ∈ B := by
    by_contra hc
    obtain ⟨h2, h3⟩ := not_or.1 hc
    have h0 : pd_bit b 0 ∈ B := c02.resolve_right h2
    have h1 : pd_bit b 1 ∈ B := c13.resolve_right h3
    have h := ex (pd_bit b 0) {pd_bit b 2} h0 (fun v hv => by
      rcases hnb 0 v hv with ⟨-, rfl | rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -⟩
      · exact Or.inl ⟨h1, ne 1 0 (by decide)⟩
      · exact Or.inr (mem_singleton_self _)
      all_goals exact absurd h (by decide))
    rw [w0, sum_singleton, w2] at h
    omega
  have hval := pd_g6_val B b
  show _ ↔ (pd_val (pd_lab B) b = true ∧ (r = 0 ∨ r = 3)) ∨
    (pd_val (pd_lab B) b = false ∧ (r = 1 ∨ r = 2))
  by_cases h3 : pd_bit b 3 ∈ B
  · have h2 : pd_bit b 2 ∉ B := fun h2 => hs ⟨h2, h3⟩
    have h0 : pd_bit b 0 ∈ B := c02.resolve_right h2
    have h1 : pd_bit b 1 ∉ B := by
      intro h1
      have h := ex (pd_bit b 1) ∅ h1 (fun v hv => by
        rcases hnb 1 v hv with ⟨h, -⟩ | ⟨-, rfl | rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -⟩
        · exact absurd h (by decide)
        · exact Or.inl ⟨h0, ne 0 1 (by decide)⟩
        · exact Or.inl ⟨h3, ne 3 1 (by decide)⟩
        all_goals exact absurd h (by decide))
      rw [w1, sum_empty] at h
      omega
    rw [hval.2 h3]
    rcases pd_g6_fin5 r with rfl | rfl | rfl | rfl | rfl
    · exact iff_of_true h0 (by decide)
    · exact iff_of_false h1 (by decide)
    · exact iff_of_false h2 (by decide)
    · exact iff_of_true h3 (by decide)
    · exact iff_of_false hpad (by decide)
  · have h2 : pd_bit b 2 ∈ B := hs'.resolve_right h3
    have h1 : pd_bit b 1 ∈ B := c13.resolve_right h3
    have h0 : pd_bit b 0 ∉ B := by
      intro h0
      have h := ex (pd_bit b 0) ∅ h0 (fun v hv => by
        rcases hnb 0 v hv with ⟨-, rfl | rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -⟩
        · exact Or.inl ⟨h1, ne 1 0 (by decide)⟩
        · exact Or.inl ⟨h2, ne 2 0 (by decide)⟩
        all_goals exact absurd h (by decide))
      rw [w0, sum_empty] at h
      omega
    have hv : pd_val (pd_lab B) b = false := by
      cases e : pd_val (pd_lab B) b
      · rfl
      · exact absurd (hval.1 e) h3
    rw [hv]
    rcases pd_g6_fin5 r with rfl | rfl | rfl | rfl | rfl
    · exact iff_of_false h0 (by decide)
    · exact iff_of_true h1 (by decide)
    · exact iff_of_true h2 (by decide)
    · exact iff_of_false h3 (by decide)
    · exact iff_of_false hpad (by decide)
theorem pd_g7_smem (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (hΔ : (6*n*n+1) * 2^d1 < Δ ∧ (6*n*n+1) * 2^d2 < Δ) (B : Finset (pd_V n d1 d2))
    (hB : pd_opt (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B) (b : Fin d1 ⊕ Fin d2) (v : Bool) :
    (pd_s b v : pd_V n d1 d2) ∈ B ↔ pd_val (pd_lab B) b = v := by
  have h := pd_opt_bits n d1 d2 Δ typ hm Φ hΔ B hB b (if v then 3 else 2)
  rw [pd_s, h]
  cases v <;> simp [pd_int, pd_bit]
theorem pd_g7_wA (n d1 d2 Δ : ℕ) (F : pd_Cell n → pd_V n d1 d2)
    (hF : ∀ c, pd_w n d1 d2 Δ (F c) = 2) :
    ((univ : Finset (pd_Cell n)).image F).sum (pd_w n d1 d2 Δ) ≤ 2*n*n := by
  calc ((univ : Finset (pd_Cell n)).image F).sum (pd_w n d1 d2 Δ)
      ≤ ((univ : Finset (pd_Cell n)).image F).card • 2 := by
        apply sum_le_card_nsmul
        intro x hx
        obtain ⟨c, -, rfl⟩ := mem_image.1 hx
        rw [hF]
    _ ≤ (univ : Finset (pd_Cell n)).card * 2 := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul card_image_le (le_refl 2)
    _ = 2*n*n := by
        rw [card_univ, Fintype.card_prod, Fintype.card_fin]
        ring
theorem pd_g7_nbrA (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (h : pd_H d1) (v : pd_V n d1 d2)
    (hv : pd_adj typ hm Φ (pd_a h) v ∨ pd_adj typ hm Φ v (pd_a h)) :
    (∃ i, v = pd_s (Sum.inl i) (h i)) ∨
    (∃ c f g, v = pd_dII c f g ∧ typ c = false ∧ ¬ (c ∈ Φ (h, g) ↔ f = true)) := by
  have hv' : pd_arc typ hm Φ (pd_a h) v ∨ pd_arc typ hm Φ v (pd_a h) := by
    unfold pd_adj at hv
    tauto
  rcases hv' with h1 | h1
  · exact Or.inl h1
  · right
    rcases v with ⟨b, r⟩ | (h' | g') | ⟨c, f⟩ | ⟨c, f, h'⟩ | ⟨c, f, g⟩
    · simp [pd_arc, pd_a, pd_bit] at h1
    · simp [pd_arc, pd_a, pd_s, pd_bit] at h1
    · simp [pd_arc, pd_a, pd_s, pd_bit] at h1
    · simp [pd_arc, pd_a, pd_yb] at h1
    · simp [pd_arc, pd_a, pd_s, pd_bit, pd_bg, pd_yb] at h1
    · refine ⟨c, f, g, rfl, ?_⟩
      simp only [pd_arc] at h1
      obtain ⟨htc, hj | ⟨h', hh', he⟩ | ⟨-, he⟩⟩ := h1
      · obtain ⟨j, hj⟩ := hj
        simp [pd_a, pd_s, pd_bit] at hj
      · have e : h = h' := by simpa [pd_a] using he
        rw [e]
        exact ⟨htc, hh'⟩
      · simp [pd_a, pd_yb] at he
theorem pd_g7_nbrB (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (g : pd_H d2) (v : pd_V n d1 d2)
    (hv : pd_adj typ hm Φ (pd_bg g) v ∨ pd_adj typ hm Φ v (pd_bg g)) :
    (∃ j, v = pd_s (Sum.inr j) (g j)) ∨
    (∃ c f h, v = pd_dI c f h ∧ typ c = true ∧ ¬ (c ∈ Φ (h, g) ↔ f = true)) := by
  have hv' : pd_arc typ hm Φ (pd_bg g) v ∨ pd_arc typ hm Φ v (pd_bg g) := by
    unfold pd_adj at hv
    tauto
  rcases hv' with h1 | h1
  · exact Or.inl h1
  · right
    rcases v with ⟨b, r⟩ | (h' | g') | ⟨c, f⟩ | ⟨c, f, h⟩ | ⟨c, f, g'⟩
    · simp [pd_arc, pd_bg, pd_bit] at h1
    · simp [pd_arc, pd_bg, pd_s, pd_bit] at h1
    · simp [pd_arc, pd_bg, pd_s, pd_bit] at h1
    · simp [pd_arc, pd_bg, pd_yb] at h1
    · refine ⟨c, f, h, rfl, ?_⟩
      simp only [pd_arc] at h1
      obtain ⟨htc, hi | ⟨g', hg', he⟩ | ⟨-, he⟩⟩ := h1
      · obtain ⟨i, hi⟩ := hi
        simp [pd_bg, pd_s, pd_bit] at hi
      · have e : g = g' := by simpa [pd_bg] using he
        rw [e]
        exact ⟨htc, hg'⟩
      · simp [pd_bg, pd_yb] at he
    · simp [pd_arc, pd_bg, pd_s, pd_bit, pd_a, pd_yb] at h1
theorem pd_g7_coreA (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (B : Finset (pd_V n d1 d2))
    (hB : pd_opt (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B) (h0 : pd_H d1) (g0 : pd_H d2)
    (hh0 : ∀ i v, (pd_s (Sum.inl i) v : pd_V n d1 d2) ∈ B ↔ h0 i = v)
    (hg0 : ∀ j v, (pd_s (Sum.inr j) v : pd_V n d1 d2) ∈ B ↔ g0 j = v) (h : pd_H d1) :
    (pd_a h : pd_V n d1 d2) ∈ B ↔ h ≠ h0 := by
  have key : (pd_a h0 : pd_V n d1 d2) ∉ B := by
    intro ha
    have hN : ∀ u ∈ ({pd_a h0} : Finset (pd_V n d1 d2)), ∀ v,
        (pd_adj typ hm Φ u v ∨ pd_adj typ hm Φ v u) →
        v ∈ B \ {pd_a h0} ∨ v ∈ (univ : Finset (pd_Cell n)).image
          (fun c => (pd_dII c (!decide (c ∈ Φ (h0, g0))) g0 : pd_V n d1 d2)) := by
      intro u hu v hv
      rw [mem_singleton] at hu
      subst hu
      rcases pd_g7_nbrA n d1 d2 typ hm Φ h0 v hv with ⟨i, rfl⟩ | ⟨c, f, g, rfl, htc, hcf⟩
      · left
        refine mem_sdiff.2 ⟨(hh0 i (h0 i)).2 rfl, ?_⟩
        simp [pd_s, pd_bit, pd_a]
      · by_cases hg : g = g0
        · rw [hg] at hcf ⊢
          right
          refine mem_image.2 ⟨c, mem_univ _, ?_⟩
          have hf : f = !decide (c ∈ Φ (h0, g0)) := by
            by_cases hc : c ∈ Φ (h0, g0) <;> cases f <;> simp [hc] at hcf ⊢
          rw [hf]
        · left
          obtain ⟨j, hj⟩ := Function.ne_iff.1 hg
          have hadj : pd_adj typ hm Φ (pd_dII c f g) (pd_s (Sum.inr j) (g j)) :=
            Or.inl ⟨htc, Or.inl ⟨j, rfl⟩⟩
          rcases hB.1 _ _ hadj with h1 | h1
          · refine mem_sdiff.2 ⟨h1, ?_⟩
            simp [pd_dII, pd_a]
          · exact absurd ((hg0 j (g j)).1 h1) (fun e => hj e.symm)
    have hex := pd_exchange (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B {pd_a h0} _ hB
      (singleton_subset_iff.2 ha) hN
    rw [sum_singleton] at hex
    have hA := pd_g7_wA n d1 d2 Δ
      (fun c => (pd_dII c (!decide (c ∈ Φ (h0, g0))) g0 : pd_V n d1 d2)) (fun c => rfl)
    have h3 := le_trans hex hA
    have hw : pd_w n d1 d2 Δ (pd_a h0) = 2*n*n+1 := rfl
    omega
  constructor
  · intro ha heq
    rw [heq] at ha
    exact key ha
  · intro hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hadj : pd_adj typ hm Φ (pd_a h) (pd_s (Sum.inl i) (h i)) := Or.inl ⟨i, rfl⟩
    rcases hB.1 _ _ hadj with h1 | h1
    · exact h1
    · exact absurd ((hh0 i (h i)).1 h1) (fun e => hi e.symm)
theorem pd_g7_coreB (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (B : Finset (pd_V n d1 d2))
    (hB : pd_opt (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B) (h0 : pd_H d1) (g0 : pd_H d2)
    (hh0 : ∀ i v, (pd_s (Sum.inl i) v : pd_V n d1 d2) ∈ B ↔ h0 i = v)
    (hg0 : ∀ j v, (pd_s (Sum.inr j) v : pd_V n d1 d2) ∈ B ↔ g0 j = v) (g : pd_H d2) :
    (pd_bg g : pd_V n d1 d2) ∈ B ↔ g ≠ g0 := by
  have key : (pd_bg g0 : pd_V n d1 d2) ∉ B := by
    intro ha
    have hN : ∀ u ∈ ({pd_bg g0} : Finset (pd_V n d1 d2)), ∀ v,
        (pd_adj typ hm Φ u v ∨ pd_adj typ hm Φ v u) →
        v ∈ B \ {pd_bg g0} ∨ v ∈ (univ : Finset (pd_Cell n)).image
          (fun c => (pd_dI c (!decide (c ∈ Φ (h0, g0))) h0 : pd_V n d1 d2)) := by
      intro u hu v hv
      rw [mem_singleton] at hu
      subst hu
      rcases pd_g7_nbrB n d1 d2 typ hm Φ g0 v hv with ⟨j, rfl⟩ | ⟨c, f, h, rfl, htc, hcf⟩
      · left
        refine mem_sdiff.2 ⟨(hg0 j (g0 j)).2 rfl, ?_⟩
        simp [pd_s, pd_bit, pd_bg]
      · by_cases hh : h = h0
        · rw [hh] at hcf ⊢
          right
          refine mem_image.2 ⟨c, mem_univ _, ?_⟩
          have hf : f = !decide (c ∈ Φ (h0, g0)) := by
            by_cases hc : c ∈ Φ (h0, g0) <;> cases f <;> simp [hc] at hcf ⊢
          rw [hf]
        · left
          obtain ⟨i, hi⟩ := Function.ne_iff.1 hh
          have hadj : pd_adj typ hm Φ (pd_dI c f h) (pd_s (Sum.inl i) (h i)) :=
            Or.inl ⟨htc, Or.inl ⟨i, rfl⟩⟩
          rcases hB.1 _ _ hadj with h1 | h1
          · refine mem_sdiff.2 ⟨h1, ?_⟩
            simp [pd_dI, pd_bg]
          · exact absurd ((hh0 i (h i)).1 h1) (fun e => hi e.symm)
    have hex := pd_exchange (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B {pd_bg g0} _ hB
      (singleton_subset_iff.2 ha) hN
    rw [sum_singleton] at hex
    have hA := pd_g7_wA n d1 d2 Δ
      (fun c => (pd_dI c (!decide (c ∈ Φ (h0, g0))) h0 : pd_V n d1 d2)) (fun c => rfl)
    have h3 := le_trans hex hA
    have hw : pd_w n d1 d2 Δ (pd_bg g0) = 2*n*n+1 := rfl
    omega
  constructor
  · intro ha heq
    rw [heq] at ha
    exact key ha
  · intro hne
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have hadj : pd_adj typ hm Φ (pd_bg g) (pd_s (Sum.inr j) (g j)) := Or.inl ⟨j, rfl⟩
    rcases hB.1 _ _ hadj with h1 | h1
    · exact h1
    · exact absurd ((hg0 j (g j)).1 h1) (fun e => hj e.symm)
theorem pd_opt_onehot (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (hΔ : (6*n*n+1) * 2^d1 < Δ ∧ (6*n*n+1) * 2^d2 < Δ) (B : Finset (pd_V n d1 d2))
    (hB : pd_opt (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B) :
    (∀ h, (pd_a h : pd_V n d1 d2) ∈ B ↔ h ≠ (pd_lab B).1) ∧
    (∀ g, (pd_bg g : pd_V n d1 d2) ∈ B ↔ g ≠ (pd_lab B).2) := by
  have hh0 : ∀ i v, (pd_s (Sum.inl i) v : pd_V n d1 d2) ∈ B ↔ (pd_lab B).1 i = v :=
    fun i v => pd_g7_smem n d1 d2 Δ typ hm Φ hΔ B hB (Sum.inl i) v
  have hg0 : ∀ j v, (pd_s (Sum.inr j) v : pd_V n d1 d2) ∈ B ↔ (pd_lab B).2 j = v :=
    fun j v => pd_g7_smem n d1 d2 Δ typ hm Φ hΔ B hB (Sum.inr j) v
  exact ⟨pd_g7_coreA n d1 d2 Δ typ hm Φ B hB _ _ hh0 hg0,
    pd_g7_coreB n d1 d2 Δ typ hm Φ B hB _ _ hh0 hg0⟩
theorem pd_g8_sint (n d1 d2 : ℕ) (typ : pd_Cell n → Bool) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (L : pd_L d1 d2) (b : Fin d1 ⊕ Fin d2) (v : Bool) :
    pd_int typ Φ L ∅ (pd_s b v : pd_V n d1 d2) ↔ v = pd_val L b := by
  cases v <;> cases hv : pd_val L b <;> simp [pd_s, pd_bit, pd_int, hv]
theorem pd_g8_smem (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (hΔ : (6*n*n+1) * 2^d1 < Δ ∧ (6*n*n+1) * 2^d2 < Δ) (B : Finset (pd_V n d1 d2))
    (hB : pd_opt (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B) (b : Fin d1 ⊕ Fin d2) (v : Bool) :
    (pd_s b v : pd_V n d1 d2) ∈ B ↔ v = pd_val (pd_lab B) b :=
  (pd_opt_bits n d1 d2 Δ typ hm Φ hΔ B hB b (if v then 3 else 2)).trans
    (pd_g8_sint n d1 d2 typ Φ (pd_lab B) b v)
theorem pd_g8_noin_dI (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (c : pd_Cell n) (f : Bool) (h : pd_H d1) (v : pd_V n d1 d2) :
    ¬ pd_arc typ hm Φ v (pd_dI c f h) := by
  rcases v with ⟨b, r⟩ | (h' | g') | ⟨c', f'⟩ | ⟨c', f', h'⟩ | ⟨c', f', g'⟩ <;>
    simp [pd_arc, pd_dI, pd_bit, pd_s, pd_yb, pd_bg, pd_a]
theorem pd_g8_noin_dII (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (c : pd_Cell n) (f : Bool) (g : pd_H d2) (v : pd_V n d1 d2) :
    ¬ pd_arc typ hm Φ v (pd_dII c f g) := by
  rcases v with ⟨b, r⟩ | (h' | g') | ⟨c', f'⟩ | ⟨c', f', h'⟩ | ⟨c', f', g'⟩ <;>
    simp [pd_arc, pd_dII, pd_bit, pd_s, pd_yb, pd_bg, pd_a]
theorem pd_g8_noin_y (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (c : pd_Cell n) (v : pd_V n d1 d2) :
    ¬ pd_arc typ hm Φ v (pd_y c) := by
  rcases v with ⟨b, r⟩ | (h' | g') | ⟨c', f'⟩ | ⟨c', f', h'⟩ | ⟨c', f', g'⟩ <;>
    simp [pd_arc, pd_y, pd_bit, pd_s, pd_yb, pd_bg, pd_a]
theorem pd_g8_arc_dI (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (c : pd_Cell n) (f : Bool) (h : pd_H d1) (v : pd_V n d1 d2) :
    pd_arc typ hm Φ (pd_dI c f h) v ↔ (typ c = true ∧ ((∃ i, v = pd_s (Sum.inl i) (h i)) ∨
      (∃ g, ¬ (c ∈ Φ (h, g) ↔ f = true) ∧ v = pd_bg g) ∨ (f = true ∧ v = pd_yb c))) := Iff.rfl
theorem pd_g8_arc_dII (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (c : pd_Cell n) (f : Bool) (g : pd_H d2) (v : pd_V n d1 d2) :
    pd_arc typ hm Φ (pd_dII c f g) v ↔ (typ c = false ∧ ((∃ j, v = pd_s (Sum.inr j) (g j)) ∨
      (∃ h, ¬ (c ∈ Φ (h, g) ↔ f = true) ∧ v = pd_a h) ∨ (f = true ∧ v = pd_yb c))) := Iff.rfl
theorem pd_g8_nb_dI (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (c : pd_Cell n) (f : Bool) (h : pd_H d1) (v : pd_V n d1 d2)
    (hv : pd_adj typ hm Φ (pd_dI c f h) v ∨ pd_adj typ hm Φ v (pd_dI c f h)) :
    typ c = true ∧ ((∃ i, v = pd_s (Sum.inl i) (h i)) ∨
      (∃ g, ¬ (c ∈ Φ (h, g) ↔ f = true) ∧ v = pd_bg g) ∨ (f = true ∧ v = pd_yb c)) := by
  have hn := pd_g8_noin_dI n d1 d2 typ hm Φ c f h v
  have ha : pd_arc typ hm Φ (pd_dI c f h) v := by
    unfold pd_adj at hv
    rcases hv with (h1 | h1) | (h1 | h1)
    · exact h1
    · exact absurd h1 hn
    · exact absurd h1 hn
    · exact h1
  exact (pd_g8_arc_dI n d1 d2 typ hm Φ c f h v).1 ha
theorem pd_g8_nb_dII (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (c : pd_Cell n) (f : Bool) (g : pd_H d2) (v : pd_V n d1 d2)
    (hv : pd_adj typ hm Φ (pd_dII c f g) v ∨ pd_adj typ hm Φ v (pd_dII c f g)) :
    typ c = false ∧ ((∃ j, v = pd_s (Sum.inr j) (g j)) ∨
      (∃ h, ¬ (c ∈ Φ (h, g) ↔ f = true) ∧ v = pd_a h) ∨ (f = true ∧ v = pd_yb c)) := by
  have hn := pd_g8_noin_dII n d1 d2 typ hm Φ c f g v
  have ha : pd_arc typ hm Φ (pd_dII c f g) v := by
    unfold pd_adj at hv
    rcases hv with (h1 | h1) | (h1 | h1)
    · exact h1
    · exact absurd h1 hn
    · exact absurd h1 hn
    · exact h1
  exact (pd_g8_arc_dII n d1 d2 typ hm Φ c f g v).1 ha
theorem pd_g8_nb_y (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (c : pd_Cell n) (v : pd_V n d1 d2)
    (hv : pd_adj typ hm Φ (pd_y c) v ∨ pd_adj typ hm Φ v (pd_y c)) : v = pd_yb c := by
  have hn := pd_g8_noin_y n d1 d2 typ hm Φ c v
  have ha : pd_arc typ hm Φ (pd_y c) v := by
    unfold pd_adj at hv
    rcases hv with (h1 | h1) | (h1 | h1)
    · exact h1
    · exact absurd h1 hn
    · exact absurd h1 hn
    · exact h1
  simpa [pd_arc, pd_y] using ha
theorem pd_g8_yin (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (B : Finset (pd_V n d1 d2)) (hB : pd_opt (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B)
    (c : pd_Cell n) (hyb : (pd_yb c : pd_V n d1 d2) ∉ B) : (pd_y c : pd_V n d1 d2) ∈ B := by
  have harc : pd_adj typ hm Φ (pd_y c) (pd_yb c) := Or.inl (by simp [pd_arc, pd_y])
  rcases hB.1 _ _ harc with h1 | h1
  · exact h1
  · exact absurd h1 hyb
theorem pd_g8_dI (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (B : Finset (pd_V n d1 d2)) (hB : pd_opt (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B)
    (L1 : pd_H d1) (L2 : pd_H d2)
    (hs : ∀ i v, (pd_s (Sum.inl i) v : pd_V n d1 d2) ∈ B ↔ v = L1 i)
    (hg : ∀ g, (pd_bg g : pd_V n d1 d2) ∈ B ↔ g ≠ L2)
    (c : pd_Cell n) (f : Bool) (h : pd_H d1) :
    (pd_dI c f h : pd_V n d1 d2) ∈ B ↔
      (typ c = true ∧ ¬ (h = L1 ∧ (f = true ↔ c ∈ Φ (L1, L2)))) := by
  by_cases ht : typ c = true
  · by_cases hh : h = L1
    · by_cases hf : (f = true ↔ c ∈ Φ (L1, L2))
      · refine iff_of_false ?_ (fun h1 => h1.2 ⟨hh, hf⟩)
        intro hin
        by_cases hyb : f = true → (pd_yb c : pd_V n d1 d2) ∈ B
        · have key := pd_exchange (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B {pd_dI c f h} ∅ hB
            (singleton_subset_iff.2 hin) (by
              intro u hu v hv
              rw [mem_singleton] at hu
              subst hu
              left
              rw [mem_sdiff, mem_singleton]
              obtain ⟨-, ⟨i, rfl⟩ | ⟨g, hg', rfl⟩ | ⟨hf1, rfl⟩⟩ :=
                pd_g8_nb_dI n d1 d2 typ hm Φ c f h v hv
              · exact ⟨(hs i _).2 (congrFun hh i), by simp [pd_s, pd_bit, pd_dI]⟩
              · refine ⟨(hg g).2 ?_, by simp [pd_bg, pd_dI]⟩
                rintro rfl
                rw [hh] at hg'
                exact hg' hf.symm
              · exact ⟨hyb hf1, by simp [pd_yb, pd_dI]⟩)
          simp [pd_w, pd_dI] at key
        · have hf1 : f = true := by
            by_contra hc
            exact hyb (fun h1 => absurd h1 hc)
          have hyb' : (pd_yb c : pd_V n d1 d2) ∉ B := fun h1 => hyb (fun _ => h1)
          have hy := pd_g8_yin n d1 d2 Δ typ hm Φ B hB c hyb'
          have hR : ({pd_dI c f h, pd_y c} : Finset (pd_V n d1 d2)) ⊆ B := by
            intro x hx
            rw [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hin
            · exact hy
          have key := pd_exchange (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B {pd_dI c f h, pd_y c}
            {pd_yb c} hB hR (by
              intro u hu v hv
              rw [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl
              · obtain ⟨-, ⟨i, rfl⟩ | ⟨g, hg', rfl⟩ | ⟨-, rfl⟩⟩ :=
                  pd_g8_nb_dI n d1 d2 typ hm Φ c f h v hv
                · left
                  rw [mem_sdiff, mem_insert, mem_singleton]
                  exact ⟨(hs i _).2 (congrFun hh i), by simp [pd_s, pd_bit, pd_dI, pd_y]⟩
                · left
                  rw [mem_sdiff, mem_insert, mem_singleton]
                  refine ⟨(hg g).2 ?_, by simp [pd_bg, pd_dI, pd_y]⟩
                  rintro rfl
                  rw [hh] at hg'
                  exact hg' hf.symm
                · right
                  exact mem_singleton_self _
              · right
                rw [mem_singleton]
                exact pd_g8_nb_y n d1 d2 typ hm Φ c v hv)
          rw [sum_pair (by simp [pd_dI, pd_y]), sum_singleton] at key
          simp [pd_w, pd_dI, pd_y, pd_yb] at key
      · refine iff_of_true ?_ ⟨ht, fun h1 => hf h1.2⟩
        have harc : pd_adj typ hm Φ (pd_dI c f h) (pd_bg L2) :=
          Or.inl ((pd_g8_arc_dI n d1 d2 typ hm Φ c f h _).2
            ⟨ht, Or.inr (Or.inl ⟨L2, fun h2 => hf (by rw [hh] at h2; exact h2.symm), rfl⟩)⟩)
        rcases hB.1 _ _ harc with h1 | h1
        · exact h1
        · exact absurd rfl ((hg L2).1 h1)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hh
      refine iff_of_true ?_ ⟨ht, fun h1 => hh h1.1⟩
      have harc : pd_adj typ hm Φ (pd_dI c f h) (pd_s (Sum.inl i) (h i)) :=
        Or.inl ((pd_g8_arc_dI n d1 d2 typ hm Φ c f h _).2 ⟨ht, Or.inl ⟨i, rfl⟩⟩)
      rcases hB.1 _ _ harc with h1 | h1
      · exact h1
      · exact absurd ((hs i _).1 h1) hi
  · refine iff_of_false ?_ (fun h1 => ht h1.1)
    intro hin
    have key := pd_exchange (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B {pd_dI c f h} ∅ hB
      (singleton_subset_iff.2 hin) (by
        intro u hu v hv
        rw [mem_singleton] at hu
        subst hu
        exact absurd (pd_g8_nb_dI n d1 d2 typ hm Φ c f h v hv).1 ht)
    simp [pd_w, pd_dI] at key
theorem pd_g8_dII (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (B : Finset (pd_V n d1 d2)) (hB : pd_opt (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B)
    (L1 : pd_H d1) (L2 : pd_H d2)
    (hs : ∀ j v, (pd_s (Sum.inr j) v : pd_V n d1 d2) ∈ B ↔ v = L2 j)
    (ha : ∀ h, (pd_a h : pd_V n d1 d2) ∈ B ↔ h ≠ L1)
    (c : pd_Cell n) (f : Bool) (g : pd_H d2) :
    (pd_dII c f g : pd_V n d1 d2) ∈ B ↔
      (typ c = false ∧ ¬ (g = L2 ∧ (f = true ↔ c ∈ Φ (L1, L2)))) := by
  by_cases ht : typ c = false
  · by_cases hh : g = L2
    · by_cases hf : (f = true ↔ c ∈ Φ (L1, L2))
      · refine iff_of_false ?_ (fun h1 => h1.2 ⟨hh, hf⟩)
        intro hin
        by_cases hyb : f = true → (pd_yb c : pd_V n d1 d2) ∈ B
        · have key := pd_exchange (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B {pd_dII c f g} ∅ hB
            (singleton_subset_iff.2 hin) (by
              intro u hu v hv
              rw [mem_singleton] at hu
              subst hu
              left
              rw [mem_sdiff, mem_singleton]
              obtain ⟨-, ⟨j, rfl⟩ | ⟨h, hh', rfl⟩ | ⟨hf1, rfl⟩⟩ :=
                pd_g8_nb_dII n d1 d2 typ hm Φ c f g v hv
              · exact ⟨(hs j _).2 (congrFun hh j), by simp [pd_s, pd_bit, pd_dII]⟩
              · refine ⟨(ha h).2 ?_, by simp [pd_a, pd_dII]⟩
                rintro rfl
                rw [hh] at hh'
                exact hh' hf.symm
              · exact ⟨hyb hf1, by simp [pd_yb, pd_dII]⟩)
          simp [pd_w, pd_dII] at key
        · have hf1 : f = true := by
            by_contra hc
            exact hyb (fun h1 => absurd h1 hc)
          have hyb' : (pd_yb c : pd_V n d1 d2) ∉ B := fun h1 => hyb (fun _ => h1)
          have hy := pd_g8_yin n d1 d2 Δ typ hm Φ B hB c hyb'
          have hR : ({pd_dII c f g, pd_y c} : Finset (pd_V n d1 d2)) ⊆ B := by
            intro x hx
            rw [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hin
            · exact hy
          have key := pd_exchange (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B {pd_dII c f g, pd_y c}
            {pd_yb c} hB hR (by
              intro u hu v hv
              rw [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl
              · obtain ⟨-, ⟨j, rfl⟩ | ⟨h, hh', rfl⟩ | ⟨-, rfl⟩⟩ :=
                  pd_g8_nb_dII n d1 d2 typ hm Φ c f g v hv
                · left
                  rw [mem_sdiff, mem_insert, mem_singleton]
                  exact ⟨(hs j _).2 (congrFun hh j), by simp [pd_s, pd_bit, pd_dII, pd_y]⟩
                · left
                  rw [mem_sdiff, mem_insert, mem_singleton]
                  refine ⟨(ha h).2 ?_, by simp [pd_a, pd_dII, pd_y]⟩
                  rintro rfl
                  rw [hh] at hh'
                  exact hh' hf.symm
                · right
                  exact mem_singleton_self _
              · right
                rw [mem_singleton]
                exact pd_g8_nb_y n d1 d2 typ hm Φ c v hv)
          rw [sum_pair (by simp [pd_dII, pd_y]), sum_singleton] at key
          simp [pd_w, pd_dII, pd_y, pd_yb] at key
      · refine iff_of_true ?_ ⟨ht, fun h1 => hf h1.2⟩
        have harc : pd_adj typ hm Φ (pd_dII c f g) (pd_a L1) :=
          Or.inl ((pd_g8_arc_dII n d1 d2 typ hm Φ c f g _).2
            ⟨ht, Or.inr (Or.inl ⟨L1, fun h2 => hf (by rw [hh] at h2; exact h2.symm), rfl⟩)⟩)
        rcases hB.1 _ _ harc with h1 | h1
        · exact h1
        · exact absurd rfl ((ha L1).1 h1)
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hh
      refine iff_of_true ?_ ⟨ht, fun h1 => hh h1.1⟩
      have harc : pd_adj typ hm Φ (pd_dII c f g) (pd_s (Sum.inr j) (g j)) :=
        Or.inl ((pd_g8_arc_dII n d1 d2 typ hm Φ c f g _).2 ⟨ht, Or.inl ⟨j, rfl⟩⟩)
      rcases hB.1 _ _ harc with h1 | h1
      · exact h1
      · exact absurd ((hs j _).1 h1) hj
  · refine iff_of_false ?_ (fun h1 => ht h1.1)
    intro hin
    have key := pd_exchange (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B {pd_dII c f g} ∅ hB
      (singleton_subset_iff.2 hin) (by
        intro u hu v hv
        rw [mem_singleton] at hu
        subst hu
        exact absurd (pd_g8_nb_dII n d1 d2 typ hm Φ c f g v hv).1 ht)
    simp [pd_w, pd_dII] at key
theorem pd_opt_upper (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (hΔ : (6*n*n+1) * 2^d1 < Δ ∧ (6*n*n+1) * 2^d2 < Δ) (B : Finset (pd_V n d1 d2))
    (hB : pd_opt (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B) :
    ∀ u, ¬ pd_isCell u → (u ∈ B ↔ pd_int typ Φ (pd_lab B) ∅ u) := by
  obtain ⟨hA, hG⟩ := pd_opt_onehot n d1 d2 Δ typ hm Φ hΔ B hB
  have hs := pd_g8_smem n d1 d2 Δ typ hm Φ hΔ B hB
  intro u hu
  rcases u with ⟨b, r⟩ | (h | g) | ⟨c, f⟩ | ⟨c, f, h⟩ | ⟨c, f, g⟩
  · exact pd_opt_bits n d1 d2 Δ typ hm Φ hΔ B hB b r
  · exact hA h
  · exact hG g
  · exact (hu trivial).elim
  · exact pd_g8_dI n d1 d2 Δ typ hm Φ B hB (pd_lab B).1 (pd_lab B).2
      (fun i v => hs (Sum.inl i) v) hG c f h
  · exact pd_g8_dII n d1 d2 Δ typ hm Φ B hB (pd_lab B).1 (pd_lab B).2
      (fun j v => hs (Sum.inr j) v) hA c f g
def pd_g9_cs {n d1 d2 : ℕ} (Y Yb : Finset (pd_Cell n)) : Finset (pd_V n d1 d2) :=
  Y.image pd_y ∪ Yb.image pd_yb
theorem pd_g9_cs_y {n d1 d2 : ℕ} (Y Yb : Finset (pd_Cell n)) (c : pd_Cell n) :
    (pd_y c : pd_V n d1 d2) ∈ pd_g9_cs Y Yb ↔ c ∈ Y := by
  simp [pd_g9_cs, pd_y, pd_yb]
theorem pd_g9_cs_yb {n d1 d2 : ℕ} (Y Yb : Finset (pd_Cell n)) (c : pd_Cell n) :
    (pd_yb c : pd_V n d1 d2) ∈ pd_g9_cs Y Yb ↔ c ∈ Yb := by
  simp [pd_g9_cs, pd_y, pd_yb]
theorem pd_g9_cs_nc {n d1 d2 : ℕ} (Y Yb : Finset (pd_Cell n)) (u : pd_V n d1 d2)
    (hu : ¬ pd_isCell u) : u ∉ pd_g9_cs Y Yb := by
  rcases u with ⟨b, r⟩ | (h | g) | ⟨c, f⟩ | ⟨c, f, h⟩ | ⟨c, f, g⟩
  · simp [pd_g9_cs, pd_y, pd_yb]
  · simp [pd_g9_cs, pd_y, pd_yb]
  · simp [pd_g9_cs, pd_y, pd_yb]
  · exact absurd trivial hu
  · simp [pd_g9_cs, pd_y, pd_yb]
  · simp [pd_g9_cs, pd_y, pd_yb]
theorem pd_g9_cs_sum {n d1 d2 : ℕ} (Δ : ℕ) (Y Yb : Finset (pd_Cell n)) :
    (pd_g9_cs Y Yb : Finset (pd_V n d1 d2)).sum (pd_w n d1 d2 Δ) = Y.card + 2 * Yb.card := by
  have hd : Disjoint (Y.image (pd_y : pd_Cell n → pd_V n d1 d2)) (Yb.image pd_yb) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [mem_image] at hu hu'
    obtain ⟨c, -, rfl⟩ := hu
    obtain ⟨c', -, h⟩ := hu'
    simp [pd_y, pd_yb] at h
  have i1 : Set.InjOn (pd_y : pd_Cell n → pd_V n d1 d2) Y := by
    intro a _ b _ hab
    simpa [pd_y] using hab
  have i2 : Set.InjOn (pd_yb : pd_Cell n → pd_V n d1 d2) Yb := by
    intro a _ b _ hab
    simpa [pd_yb] using hab
  rw [pd_g9_cs, Finset.sum_union hd, Finset.sum_image i1, Finset.sum_image i2]
  simp [pd_w, pd_y, pd_yb]
  omega
theorem pd_g9_cov {n d1 d2 : ℕ} (typ : pd_Cell n → Bool) (hm : pd_Cell n → pd_Cell n → Prop)
    (Φ : pd_L d1 d2 → Finset (pd_Cell n)) (L : pd_L d1 d2) (B B' : Finset (pd_V n d1 d2))
    (hB : pd_cov (pd_adj typ hm Φ) B)
    (hup : ∀ u, ¬ pd_isCell u → (u ∈ B ↔ pd_int typ Φ L ∅ u))
    (Y Yb : Finset (pd_Cell n)) (hY : pd_ccov hm Y Yb) (hF : Φ L ⊆ Yb)
    (hnc : ∀ u, ¬ pd_isCell u → (u ∈ B' ↔ u ∈ B))
    (hy : ∀ c, (pd_y c : pd_V n d1 d2) ∈ B' ↔ c ∈ Y)
    (hyb : ∀ c, (pd_yb c : pd_V n d1 d2) ∈ B' ↔ c ∈ Yb) :
    pd_cov (pd_adj typ hm Φ) B' := by
  have hboth : ∀ u v, ¬ pd_isCell u → ¬ pd_isCell v → (u ∈ B ∨ v ∈ B) → u ∈ B' ∨ v ∈ B' := by
    intro u v hu hv h
    rw [hnc u hu, hnc v hv]
    exact h
  have key : ∀ u v, pd_arc typ hm Φ u v → u ∈ B' ∨ v ∈ B' := by
    intro u v huv
    have hBuv := hB u v (Or.inl huv)
    rcases u with ⟨b, r⟩ | (h1 | g1) | ⟨c, f⟩ | ⟨c, f, h1⟩ | ⟨c, f, g1⟩
    · simp only [pd_arc] at huv
      rcases huv with ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ <;>
        exact hboth _ _ (by exact fun h => h) (by exact fun h => h) hBuv
    · simp only [pd_arc] at huv
      obtain ⟨i, rfl⟩ := huv
      exact hboth _ _ (by exact fun h => h) (by exact fun h => h) hBuv
    · simp only [pd_arc] at huv
      obtain ⟨j, rfl⟩ := huv
      exact hboth _ _ (by exact fun h => h) (by exact fun h => h) hBuv
    · simp only [pd_arc] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, c', hc, rfl⟩
      · rcases hY.1 c with h | h
        · exact Or.inl ((hy c).2 h)
        · exact Or.inr ((hyb c).2 h)
      · rcases hY.2 c c' hc with h | h
        · exact Or.inl ((hyb c).2 h)
        · exact Or.inr ((hyb c').2 h)
    · simp only [pd_arc] at huv
      obtain ⟨ht, ⟨i, rfl⟩ | ⟨g, -, rfl⟩ | ⟨rfl, rfl⟩⟩ := huv
      · exact hboth _ _ (by exact fun h => h) (by exact fun h => h) hBuv
      · exact hboth _ _ (by exact fun h => h) (by exact fun h => h) hBuv
      · by_cases hd : (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, true, h1)))) : pd_V n d1 d2) ∈ B
        · exact Or.inl ((hnc _ (by exact fun h => h)).2 hd)
        · refine Or.inr ((hyb c).2 (hF ?_))
          by_contra hc
          exact hd ((hup _ (by exact fun h => h)).2 (by simp [pd_int, ht, hc]))
    · simp only [pd_arc] at huv
      obtain ⟨ht, ⟨j, rfl⟩ | ⟨h, -, rfl⟩ | ⟨rfl, rfl⟩⟩ := huv
      · exact hboth _ _ (by exact fun h => h) (by exact fun h => h) hBuv
      · exact hboth _ _ (by exact fun h => h) (by exact fun h => h) hBuv
      · by_cases hd : (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, true, g1)))) : pd_V n d1 d2) ∈ B
        · exact Or.inl ((hnc _ (by exact fun h => h)).2 hd)
        · refine Or.inr ((hyb c).2 (hF ?_))
          by_contra hc
          exact hd ((hup _ (by exact fun h => h)).2 (by simp [pd_int, ht, hc]))
  intro u v huv
  rcases huv with huv | huv
  · exact key u v huv
  · exact (key v u huv).symm
theorem pd_g9_split {n d1 d2 : ℕ} (f : pd_V n d1 d2 → ℕ) :
    ∑ u, f u = (∑ x : (Fin d1 ⊕ Fin d2) × Fin 5, f (Sum.inl x)) +
      (((∑ h : pd_H d1, f (Sum.inr (Sum.inl (Sum.inl h)))) +
        (∑ g : pd_H d2, f (Sum.inr (Sum.inl (Sum.inr g))))) +
       ((∑ x : pd_Cell n × Bool, f (Sum.inr (Sum.inr (Sum.inl x)))) +
        ((∑ x : pd_Cell n × Bool × pd_H d1, f (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) +
         (∑ x : pd_Cell n × Bool × pd_H d2, f (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))))))) := by
  simp only [Fintype.sum_sum_type]
theorem pd_g9_ne_card {α : Type*} [Fintype α] [DecidableEq α] (a : α) (p : α → Prop)
    {dp : DecidablePred p} (hp : ∀ x, p x ↔ x ≠ a) (k : ℕ) :
    (∑ x, if p x then k else 0) = (Fintype.card α - 1) * k := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_congr (fun x _ => hp x),
    Finset.filter_ne', Finset.card_erase_of_mem (mem_univ a), Finset.card_univ]
theorem pd_g9_bits (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (L : pd_L d1 d2) (B : Finset (pd_V n d1 d2))
    (hB : ∀ u, ¬ pd_isCell u → (u ∈ B ↔ pd_int typ Φ L ∅ u)) :
    (∑ x : (Fin d1 ⊕ Fin d2) × Fin 5,
      if (Sum.inl x : pd_V n d1 d2) ∈ B then pd_w n d1 d2 Δ (Sum.inl x) else 0) =
      Fintype.card (Fin d1 ⊕ Fin d2) * (2 * Δ + 1) := by
  rw [Fintype.sum_prod_type]
  have hb : ∀ b : Fin d1 ⊕ Fin d2, (∑ r : Fin 5, if (Sum.inl (b, r) : pd_V n d1 d2) ∈ B
      then pd_w n d1 d2 Δ (Sum.inl (b, r)) else 0) = 2 * Δ + 1 := by
    intro b
    have hm : ∀ r : Fin 5, (Sum.inl (b, r) : pd_V n d1 d2) ∈ B ↔
        pd_int typ Φ L ∅ (Sum.inl (b, r) : pd_V n d1 d2) :=
      fun r => hB (Sum.inl (b, r)) (fun h => h)
    simp only [hm]
    rw [Fin.sum_univ_five]
    cases hv : pd_val L b <;> simp [pd_int, pd_w, hv] <;> omega
  simp only [hb, Finset.sum_const, smul_eq_mul, Finset.card_univ]
theorem pd_g9_a (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (L : pd_L d1 d2) (B : Finset (pd_V n d1 d2))
    (hB : ∀ u, ¬ pd_isCell u → (u ∈ B ↔ pd_int typ Φ L ∅ u)) :
    (∑ h : pd_H d1, if (Sum.inr (Sum.inl (Sum.inl h)) : pd_V n d1 d2) ∈ B
      then pd_w n d1 d2 Δ (Sum.inr (Sum.inl (Sum.inl h))) else 0) =
      (Fintype.card (pd_H d1) - 1) * (2 * n * n + 1) := by
  simp only [pd_w]
  exact pd_g9_ne_card L.1 _ (fun h => hB (Sum.inr (Sum.inl (Sum.inl h))) (fun x => x)) _
theorem pd_g9_bg (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (L : pd_L d1 d2) (B : Finset (pd_V n d1 d2))
    (hB : ∀ u, ¬ pd_isCell u → (u ∈ B ↔ pd_int typ Φ L ∅ u)) :
    (∑ g : pd_H d2, if (Sum.inr (Sum.inl (Sum.inr g)) : pd_V n d1 d2) ∈ B
      then pd_w n d1 d2 Δ (Sum.inr (Sum.inl (Sum.inr g))) else 0) =
      (Fintype.card (pd_H d2) - 1) * (2 * n * n + 1) := by
  simp only [pd_w]
  exact pd_g9_ne_card L.2 _ (fun g => hB (Sum.inr (Sum.inl (Sum.inr g))) (fun x => x)) _
theorem pd_g9_cells (n d1 d2 Δ : ℕ) (B : Finset (pd_V n d1 d2)) :
    (∑ x : pd_Cell n × Bool, if (Sum.inr (Sum.inr (Sum.inl x)) : pd_V n d1 d2) ∈ B
      then pd_w n d1 d2 Δ (Sum.inr (Sum.inr (Sum.inl x))) else 0) =
      (pd_Yof B).card + 2 * (pd_Ybof B).card := by
  rw [Fintype.sum_prod_type, pd_Yof, pd_Ybof, Finset.card_filter, Finset.card_filter,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_bool]
  by_cases h1 : (pd_y c : pd_V n d1 d2) ∈ B <;> by_cases h2 : (pd_yb c : pd_V n d1 d2) ∈ B <;>
    simp only [pd_y, pd_yb] at h1 h2 <;> simp [h1, h2, pd_w, pd_y, pd_yb]
theorem pd_g9_dI (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (L : pd_L d1 d2) (B : Finset (pd_V n d1 d2))
    (hB : ∀ u, ¬ pd_isCell u → (u ∈ B ↔ pd_int typ Φ L ∅ u)) :
    (∑ x : pd_Cell n × Bool × pd_H d1,
      if (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) : pd_V n d1 d2) ∈ B
      then pd_w n d1 d2 Δ (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) else 0) =
      ∑ c : pd_Cell n, if typ c = true then (Fintype.card (Bool × pd_H d1) - 1) * 2 else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  simp only [pd_w]
  by_cases ht : typ c = true
  · simp only [ht, ↓reduceIte]
    apply pd_g9_ne_card (decide (c ∈ Φ L), L.1)
    rintro ⟨f, h⟩
    refine (hB (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, f, h))))) (fun x => x)).trans ?_
    show (typ c = true ∧ ¬ (h = L.1 ∧ (f = true ↔ c ∈ Φ L))) ↔ _
    cases f <;> by_cases hc : c ∈ Φ L <;> by_cases hh : h = L.1 <;> simp [ht, hc, hh]
  · simp only [ht]
    apply Finset.sum_eq_zero
    rintro ⟨f, h⟩ _
    have hn : (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, f, h)))) : pd_V n d1 d2) ∉ B := fun H =>
      ht (And.left ((hB (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, f, h))))) (fun x => x)).1 H))
    simp [hn]
theorem pd_g9_dII (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (L : pd_L d1 d2) (B : Finset (pd_V n d1 d2))
    (hB : ∀ u, ¬ pd_isCell u → (u ∈ B ↔ pd_int typ Φ L ∅ u)) :
    (∑ x : pd_Cell n × Bool × pd_H d2,
      if (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))) : pd_V n d1 d2) ∈ B
      then pd_w n d1 d2 Δ (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) else 0) =
      ∑ c : pd_Cell n, if typ c = false then (Fintype.card (Bool × pd_H d2) - 1) * 2 else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  simp only [pd_w]
  by_cases ht : typ c = false
  · simp only [ht, ↓reduceIte]
    apply pd_g9_ne_card (decide (c ∈ Φ L), L.2)
    rintro ⟨f, g⟩
    refine (hB (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, f, g))))) (fun x => x)).trans ?_
    show (typ c = false ∧ ¬ (g = L.2 ∧ (f = true ↔ c ∈ Φ L))) ↔ _
    cases f <;> by_cases hc : c ∈ Φ L <;> by_cases hg : g = L.2 <;> simp [ht, hc, hg]
  · simp only [ht]
    apply Finset.sum_eq_zero
    rintro ⟨f, g⟩ _
    have hn : (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, f, g)))) : pd_V n d1 d2) ∉ B := fun H =>
      ht (And.left ((hB (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, f, g))))) (fun x => x)).1 H))
    simp [hn]
theorem pd_opt_cells (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (hΔ : (6*n*n+1) * 2^d1 < Δ ∧ (6*n*n+1) * 2^d2 < Δ) (B : Finset (pd_V n d1 d2))
    (hB : pd_opt (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B) :
    pd_ccov hm (pd_Yof B) (pd_Ybof B) ∧ Φ (pd_lab B) ⊆ pd_Ybof B ∧
    ∀ Y Yb, pd_ccov hm Y Yb → Φ (pd_lab B) ⊆ Yb →
      (pd_Yof B).card + 2 * (pd_Ybof B).card ≤ Y.card + 2 * Yb.card := by
  have hup := pd_opt_upper n d1 d2 Δ typ hm Φ hΔ B hB
  have hcovB := hB.1
  have hyY : ∀ c, (pd_y c : pd_V n d1 d2) ∈ B ↔ c ∈ pd_Yof B := fun c => by simp [pd_Yof]
  have hybY : ∀ c, (pd_yb c : pd_V n d1 d2) ∈ B ↔ c ∈ pd_Ybof B := fun c => by simp [pd_Ybof]
  have hcc : pd_ccov hm (pd_Yof B) (pd_Ybof B) := by
    constructor
    · intro c
      rw [← hyY, ← hybY]
      exact hcovB (pd_y c) (pd_yb c) (Or.inl (Or.inl ⟨rfl, rfl⟩))
    · intro c c' hc
      rw [← hybY, ← hybY]
      exact hcovB (pd_yb c) (pd_yb c') (Or.inl (Or.inr ⟨rfl, c', hc, rfl⟩))
  have hdec : Φ (pd_lab B) ⊆ pd_Ybof B := by
    intro c hc
    rw [← hybY]
    cases ht : typ c
    · have hnot : (pd_dII c true (pd_lab B).2 : pd_V n d1 d2) ∉ B := by
        rw [hup (pd_dII c true (pd_lab B).2) (fun h => h)]
        simp [pd_int, pd_dII, hc]
      exact (hcovB (pd_dII c true (pd_lab B).2) (pd_yb c)
        (Or.inl ⟨ht, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)).resolve_left hnot
    · have hnot : (pd_dI c true (pd_lab B).1 : pd_V n d1 d2) ∉ B := by
        rw [hup (pd_dI c true (pd_lab B).1) (fun h => h)]
        simp [pd_int, pd_dI, hc]
      exact (hcovB (pd_dI c true (pd_lab B).1) (pd_yb c)
        (Or.inl ⟨ht, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)).resolve_left hnot
  refine ⟨hcc, hdec, ?_⟩
  intro Y Yb hY hYb
  have hR : (pd_g9_cs (pd_Yof B) (pd_Ybof B) : Finset (pd_V n d1 d2)) ⊆ B := by
    intro u hu
    simp only [pd_g9_cs, mem_union, mem_image] at hu
    rcases hu with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact (hyY c).2 hc
    · exact (hybY c).2 hc
  have hcov : pd_cov (pd_adj typ hm Φ)
      ((B \ pd_g9_cs (pd_Yof B) (pd_Ybof B)) ∪ pd_g9_cs Y Yb) := by
    apply pd_g9_cov typ hm Φ (pd_lab B) B _ hcovB hup Y Yb hY hYb
    · intro u hu
      have h1 := pd_g9_cs_nc (pd_Yof B) (pd_Ybof B) u hu
      have h2 := pd_g9_cs_nc Y Yb u hu
      simp only [mem_union, mem_sdiff]
      tauto
    · intro c
      simp only [mem_union, mem_sdiff, pd_g9_cs_y, hyY]
      tauto
    · intro c
      simp only [mem_union, mem_sdiff, pd_g9_cs_yb, hybY]
      tauto
  have hex := pd_exchange' (pd_adj typ hm Φ) (pd_w n d1 d2 Δ) B _ _ hB hR hcov
  rwa [pd_g9_cs_sum, pd_g9_cs_sum] at hex
theorem pd_C_cov (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (L : pd_L d1 d2) (Y : Finset (pd_Cell n)) (hY : pd_ccov hm Y (univ \ Y))
    (hF : Φ L ⊆ univ \ Y) : pd_cov (pd_adj typ hm Φ) (pd_C typ Φ L Y) := by
  have hmem : ∀ u, u ∈ pd_C typ Φ L Y ↔ pd_int typ Φ L Y u := fun u => by simp [pd_C]
  have hsL : ∀ i, pd_int typ Φ L Y (pd_s (Sum.inl i) (L.1 i)) := by
    intro i
    cases hv : L.1 i <;> simp [pd_int, pd_s, pd_bit, pd_val, hv]
  have hsR : ∀ j, pd_int typ Φ L Y (pd_s (Sum.inr j) (L.2 j)) := by
    intro j
    cases hv : L.2 j <;> simp [pd_int, pd_s, pd_bit, pd_val, hv]
  have key : ∀ u v, pd_arc typ hm Φ u v → pd_int typ Φ L Y u ∨ pd_int typ Φ L Y v := by
    intro u v huv
    rcases u with ⟨b, r⟩ | (h1 | g1) | ⟨c, f⟩ | ⟨c, f, h1⟩ | ⟨c, f, g1⟩
    · simp only [pd_arc] at huv
      rcases huv with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
        cases hv : pd_val L b <;> simp [pd_int, pd_bit, hv]
    · simp only [pd_arc] at huv
      obtain ⟨i, rfl⟩ := huv
      by_cases hh : h1 = L.1
      · subst hh
        exact Or.inr (hsL i)
      · exact Or.inl hh
    · simp only [pd_arc] at huv
      obtain ⟨j, rfl⟩ := huv
      by_cases hg : g1 = L.2
      · subst hg
        exact Or.inr (hsR j)
      · exact Or.inl hg
    · simp only [pd_arc] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, c', hc, rfl⟩
      · by_cases hc : c ∈ Y
        · exact Or.inl (Or.inl ⟨rfl, hc⟩)
        · exact Or.inr (Or.inr ⟨rfl, hc⟩)
      · have h2 := hY.2 c c' hc
        simp only [mem_sdiff, mem_univ, true_and] at h2
        rcases h2 with h2 | h2
        · exact Or.inl (Or.inr ⟨rfl, h2⟩)
        · exact Or.inr (Or.inr ⟨rfl, h2⟩)
    · simp only [pd_arc] at huv
      obtain ⟨ht, ⟨i, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨rfl, rfl⟩⟩ := huv
      · by_cases hh : h1 = L.1
        · subst hh
          exact Or.inr (hsL i)
        · exact Or.inl ⟨ht, fun h => hh h.1⟩
      · by_cases hd : pd_int typ Φ L Y (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, f, h1)))))
        · exact Or.inl hd
        · right
          intro hgL
          apply hd
          refine ⟨ht, ?_⟩
          rintro ⟨rfl, hf⟩
          subst hgL
          exact hg hf.symm
      · by_cases hd : pd_int typ Φ L Y (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, true, h1)))))
        · exact Or.inl hd
        · right
          have hc : c ∈ Φ L := by
            by_contra hc
            exact hd ⟨ht, fun h => hc (h.2.1 rfl)⟩
          have h2 := hF hc
          simp only [mem_sdiff, mem_univ, true_and] at h2
          exact Or.inr ⟨rfl, h2⟩
    · simp only [pd_arc] at huv
      obtain ⟨ht, ⟨j, rfl⟩ | ⟨h, hh, rfl⟩ | ⟨rfl, rfl⟩⟩ := huv
      · by_cases hg : g1 = L.2
        · subst hg
          exact Or.inr (hsR j)
        · exact Or.inl ⟨ht, fun h => hg h.1⟩
      · by_cases hd : pd_int typ Φ L Y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, f, g1)))))
        · exact Or.inl hd
        · right
          intro hhL
          apply hd
          refine ⟨ht, ?_⟩
          rintro ⟨rfl, hf⟩
          subst hhL
          exact hh hf.symm
      · by_cases hd : pd_int typ Φ L Y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (c, true, g1)))))
        · exact Or.inl hd
        · right
          have hc : c ∈ Φ L := by
            by_contra hc
            exact hd ⟨ht, fun h => hc (h.2.1 rfl)⟩
          have h2 := hF hc
          simp only [mem_sdiff, mem_univ, true_and] at h2
          exact Or.inr ⟨rfl, h2⟩
  intro u v huv
  simp only [hmem]
  rcases huv with huv | huv
  · exact key u v huv
  · exact (key v u huv).symm
theorem pd_C_facts (n d1 d2 : ℕ) (typ : pd_Cell n → Bool) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (L : pd_L d1 d2) (Y : Finset (pd_Cell n)) :
    pd_Yof (pd_C typ Φ L Y) = Y ∧ pd_Ybof (pd_C typ Φ L Y) = univ \ Y ∧
    (∀ u, ¬ pd_isCell u → (u ∈ pd_C typ Φ L Y ↔ pd_int typ Φ L ∅ u)) ∧
    pd_lab (pd_C typ Φ L Y) = L := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext c
    simp [pd_Yof, pd_C, pd_y, pd_int]
  · ext c
    simp [pd_Ybof, pd_C, pd_yb, pd_int]
  · intro u hu
    rcases u with ⟨b, r⟩ | (h | g) | ⟨c, f⟩ | ⟨c, f, h⟩ | ⟨c, f, g⟩
    · simp [pd_C, pd_int]
    · simp [pd_C, pd_int]
    · simp [pd_C, pd_int]
    · exact absurd trivial hu
    · simp [pd_C, pd_int]
    · simp [pd_C, pd_int]
  · refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · cases hv : L.1 i <;> simp [pd_lab, pd_C, pd_s, pd_bit, pd_int, pd_val, hv]
    · cases hv : L.2 j <;> simp [pd_lab, pd_C, pd_s, pd_bit, pd_int, pd_val, hv]
theorem pd_C_ext (n d1 d2 : ℕ) (typ : pd_Cell n → Bool) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (L : pd_L d1 d2) (Y : Finset (pd_Cell n)) (B : Finset (pd_V n d1 d2))
    (h : ∀ u, ¬ pd_isCell u → (u ∈ B ↔ pd_int typ Φ L ∅ u))
    (hY : pd_Yof B = Y) (hYb : pd_Ybof B = univ \ Y) : B = pd_C typ Φ L Y := by
  obtain ⟨f1, f2, f3, -⟩ := pd_C_facts n d1 d2 typ Φ L Y
  ext u
  by_cases hu : pd_isCell u
  · rcases u with ⟨b, r⟩ | (h1 | g1) | ⟨c, f⟩ | ⟨c, f, h1⟩ | ⟨c, f, g1⟩
    · exact False.elim hu
    · exact False.elim hu
    · exact False.elim hu
    · cases f
      · have e1 : c ∈ pd_Yof B ↔ c ∈ pd_Yof (pd_C typ Φ L Y) := by rw [hY, f1]
        simp only [pd_Yof, mem_filter, mem_univ, true_and] at e1
        exact e1
      · have e1 : c ∈ pd_Ybof B ↔ c ∈ pd_Ybof (pd_C typ Φ L Y) := by rw [hYb, f2]
        simp only [pd_Ybof, mem_filter, mem_univ, true_and] at e1
        exact e1
    · exact False.elim hu
    · exact False.elim hu
  · rw [h u hu, f3 u hu]
theorem pd_wsplit (n d1 d2 Δ : ℕ) (typ : pd_Cell n → Bool) (Φ : pd_L d1 d2 → Finset (pd_Cell n)) :
    ∃ W, ∀ (L : pd_L d1 d2) (B : Finset (pd_V n d1 d2)),
      (∀ u, ¬ pd_isCell u → (u ∈ B ↔ pd_int typ Φ L ∅ u)) →
      B.sum (pd_w n d1 d2 Δ) = W + (pd_Yof B).card + 2 * (pd_Ybof B).card := by
  refine ⟨Fintype.card (Fin d1 ⊕ Fin d2) * (2 * Δ + 1) +
    ((Fintype.card (pd_H d1) - 1) * (2 * n * n + 1) +
      (Fintype.card (pd_H d2) - 1) * (2 * n * n + 1)) +
    ((∑ c : pd_Cell n, if typ c = true then (Fintype.card (Bool × pd_H d1) - 1) * 2 else 0) +
     (∑ c : pd_Cell n, if typ c = false then (Fintype.card (Bool × pd_H d2) - 1) * 2 else 0)), ?_⟩
  intro L B hB
  have e0 : B.sum (pd_w n d1 d2 Δ) =
      ∑ u : pd_V n d1 d2, if u ∈ B then pd_w n d1 d2 Δ u else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e0, pd_g9_split, pd_g9_bits n d1 d2 Δ typ Φ L B hB, pd_g9_a n d1 d2 Δ typ Φ L B hB,
    pd_g9_bg n d1 d2 Δ typ Φ L B hB, pd_g9_cells n d1 d2 Δ B, pd_g9_dI n d1 d2 Δ typ Φ L B hB,
    pd_g9_dII n d1 d2 Δ typ Φ L B hB]
  omega
theorem pd_card (n d1 d2 : ℕ) :
    Fintype.card (pd_V n d1 d2) = 5*(d1+d2) + 2*n^2 + (2*n^2+1)*(2^d1 + 2^d2) := by
  simp only [pd_V, pd_Cell, pd_H, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  ring
theorem pd_bip (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (hhm : ∀ c c', hm c c' → typ c ≠ typ c') (u v : pd_V n d1 d2)
    (huv : pd_adj typ hm Φ u v) (hu : u ∉ pd_D n d1 d2) (hv : v ∉ pd_D n d1 d2) :
    (pd_side typ u ↔ ¬ pd_side typ v) := by
  rcases huv with h | h
  · exact pd_g5_arc_bip typ hm Φ hhm u v h hu
  · have e := pd_g5_arc_bip typ hm Φ hhm v u h hv
    exact ⟨fun a b => e.1 b a, fun a => Classical.byContradiction (fun b => a (e.2 b))⟩
theorem pd_irrefl (n d1 d2 : ℕ) (typ : pd_Cell n → Bool)
    (hm : pd_Cell n → pd_Cell n → Prop) (Φ : pd_L d1 d2 → Finset (pd_Cell n))
    (hhm : ∀ c c', hm c c' → typ c ≠ typ c') (u : pd_V n d1 d2) : ¬ pd_adj typ hm Φ u u := by
  intro huu
  have ha : pd_arc typ hm Φ u u := huu.elim id id
  rcases u with ⟨b, r⟩ | (h | g) | ⟨c, f⟩ | ⟨c, f, h⟩ | ⟨c, f, g⟩
  · simp only [pd_arc] at ha
    rcases ha with ⟨rfl, h1 | h1⟩ | ⟨rfl, h1⟩ <;> simp [pd_bit] at h1
  · simp [pd_arc, pd_s, pd_bit] at ha
  · simp [pd_arc, pd_s, pd_bit] at ha
  · simp only [pd_arc] at ha
    rcases ha with ⟨rfl, h1⟩ | ⟨rfl, c', hc', h1⟩
    · simp [pd_yb] at h1
    · simp only [pd_yb, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, -⟩ := h1
      exact hhm c c hc' rfl
  · simp [pd_arc, pd_s, pd_bit, pd_bg, pd_yb] at ha
  · simp [pd_arc, pd_s, pd_bit, pd_a, pd_yb] at ha
theorem pd_wbound (n d1 d2 Δ : ℕ) (h1 : 1 ≤ Δ)
    (h2 : Δ + 1 ≤ 2 * (Fintype.card (pd_V n d1 d2) + 1)) (u : pd_V n d1 d2) :
    0 < pd_w n d1 d2 Δ u ∧ pd_w n d1 d2 Δ u ≤ 2 * (Fintype.card (pd_V n d1 d2) + 1) := by
  have hk : 2*n*n + 1 ≤ 2 * (Fintype.card (pd_V n d1 d2) + 1) := by
    have e : 2*n*n = 2*n^2 := by ring
    rw [pd_card n d1 d2, e]
    omega
  rcases u with ⟨b, r⟩ | (h | g) | ⟨c, f⟩ | ⟨c, f, h⟩ | ⟨c, f, g⟩
  · refine ⟨?_, ?_⟩ <;> simp only [pd_w] <;> split_ifs <;> omega
  · exact ⟨Nat.succ_pos _, hk⟩
  · exact ⟨Nat.succ_pos _, hk⟩
  · refine ⟨?_, ?_⟩ <;> simp only [pd_w] <;> split_ifs <;> omega
  · refine ⟨?_, ?_⟩ <;> simp only [pd_w] <;> omega
  · refine ⟨?_, ?_⟩ <;> simp only [pd_w] <;> omega
theorem pd_arith (n d : ℕ) :
    ((6*n*n+1) * 2^(d/2) < (6*n*n+1) * 2^(d-d/2) + 1 ∧
      (6*n*n+1) * 2^(d-d/2) < (6*n*n+1) * 2^(d-d/2) + 1) ∧
    (6*n*n+1) * 2^(d-d/2) + 1 + 1 ≤
      2 * (5*(d/2 + (d-d/2)) + 2*n^2 + (2*n^2+1)*(2^(d/2) + 2^(d-d/2)) + 1) := by
  have e1 : d/2 ≤ d - d/2 := by omega
  have e2 : d - d/2 ≤ d/2 + 1 := by omega
  have ha : 2^(d/2) ≤ 2^(d-d/2) := Nat.pow_le_pow_right (by norm_num) e1
  have hb : 2^(d-d/2) ≤ 2 * 2^(d/2) := by
    calc 2^(d-d/2) ≤ 2^(d/2+1) := Nat.pow_le_pow_right (by norm_num) e2
      _ = 2 * 2^(d/2) := by ring
  refine ⟨⟨Nat.lt_succ_of_le (Nat.mul_le_mul_left (6*n*n+1) ha), Nat.lt_succ_self _⟩, ?_⟩
  have e : 6*n*n = 6*n^2 := by ring
  rw [e]
  exact pd_g5_key (2^(d/2)) (2^(d-d/2)) (n^2) (d/2 + (d-d/2)) hb
theorem pd_g10_mem_inter {β : Type} {dq : DecidableEq β} {a : β} {s t : Finset β} :
    a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := Finset.mem_inter
theorem pd_g10_key {α : Type} {N : ℕ} (adj : α → α → Prop) (hsymm : ∀ u v, adj u v → adj v u)
    (hirr : ∀ u, ¬ adj u u) (e : α ≃ Fin N) (G : Finset (Fin N × Fin N))
    (hG : ∀ x, x ∈ G ↔ x.1 < x.2 ∧ adj (e.symm x.1) (e.symm x.2)) (C : Finset (Fin N)) :
    (∀ x ∈ G, x.1 ∈ C ∨ x.2 ∈ C) ↔ pd_cov adj (C.map e.symm.toEmbedding) := by
  constructor
  · intro hC u v huv
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_symm]
    rcases lt_trichotomy (e u) (e v) with hlt | heq | hgt
    · exact hC (e u, e v) ((hG _).2 ⟨hlt, by simpa using huv⟩)
    · obtain rfl := e.injective heq
      exact absurd huv (hirr u)
    · exact (hC (e v, e u) ((hG _).2 ⟨hgt, by simpa using hsymm u v huv⟩)).symm
  · intro hC x hx
    have h2 := hC _ _ ((hG x).1 hx).2
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h2
    exact h2
theorem pd_transport (n d : ℕ) (α : Type) [Fintype α] (adj : α → α → Prop) (w : α → ℕ)
    (p : Fin n × Fin n ↪ α) (D S : Finset α) (hsymm : ∀ u v, adj u v → adj v u)
    (hirr : ∀ u, ¬ adj u u) (h : pd_hostα n d α adj w p D S) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Fin n × Fin n ↪ Fin N) (D S : Finset (Fin N)),
      let opt := fun (C : Finset (Fin N)) =>
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
        ∀ i j, p (i,j) ∈ C ↔ σ i = j
      let used := fun (C : Finset (Fin N)) (t : Fin (n/2)) (j : Fin n) =>
        ∃ i : Fin n, i.val / 2 = t.val ∧ p (i,j) ∈ C
      D.card ≤ d ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ C, opt C → ∃ σ, reads C σ) ∧
      (∀ σ, ∃! C, opt C ∧ reads C σ) ∧
      (∀ C B, opt C → opt B → C ∩ D = B ∩ D →
        ∀ t j, used C t j ↔ used B t j) ∧
      (true = true →
        N ≤ 5*d + 2*n^2 + (2*n^2+1)*(2^(d/2) + 2^(d-d/2)) ∧
        ∀ v, 0 < w v ∧ w v ≤ 2*(N+1)) := by
  obtain ⟨hD, hS, hread, huniq, hused, hcard, hw⟩ := h
  obtain ⟨e⟩ : Nonempty (α ≃ Fin (Fintype.card α)) := ⟨Fintype.equivFin α⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin (Fintype.card α) × Fin (Fintype.card α)),
      ∀ x, x ∈ G ↔ x.1 < x.2 ∧ adj (e.symm x.1) (e.symm x.2) :=
    ⟨univ.filter (fun x => x.1 < x.2 ∧ adj (e.symm x.1) (e.symm x.2)), fun x => by simp⟩
  have hkey := pd_g10_key adj hsymm hirr e G hG
  have hm1 : ∀ (C : Finset (Fin (Fintype.card α))) (a : α),
      a ∈ C.map e.symm.toEmbedding ↔ e a ∈ C := by
    intro C a
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
  have hm2 : ∀ (C : Finset α) (y : Fin (Fintype.card α)),
      y ∈ C.map e.toEmbedding ↔ e.symm y ∈ C := fun C y => Finset.mem_map_equiv
  have hback : ∀ C : Finset α, (C.map e.toEmbedding).map e.symm.toEmbedding = C := by
    intro C
    ext a
    rw [hm1, hm2, Equiv.symm_apply_apply]
  have hback' : ∀ C : Finset (Fin (Fintype.card α)),
      (C.map e.symm.toEmbedding).map e.toEmbedding = C := by
    intro C
    ext y
    rw [hm2, hm1, Equiv.apply_symm_apply]
  have hsum : ∀ C : Finset (Fin (Fintype.card α)),
      C.sum (fun v => w (e.symm v)) = (C.map e.symm.toEmbedding).sum w := fun C =>
    (Finset.sum_map C e.symm.toEmbedding w).symm
  have hopt : ∀ C : Finset (Fin (Fintype.card α)),
      ((∀ x ∈ G, x.1 ∈ C ∨ x.2 ∈ C) ∧ ∀ B : Finset (Fin (Fintype.card α)),
        (∀ x ∈ G, x.1 ∈ B ∨ x.2 ∈ B) →
          C.sum (fun v => w (e.symm v)) ≤ B.sum (fun v => w (e.symm v))) ↔
      pd_opt adj w (C.map e.symm.toEmbedding) := by
    intro C
    constructor
    · rintro ⟨hC, hmin⟩
      refine ⟨(hkey C).1 hC, fun B hB => ?_⟩
      have h3 := hmin (B.map e.toEmbedding) ((hkey _).2 (by rw [hback]; exact hB))
      rw [hsum, hsum, hback] at h3
      exact h3
    · rintro ⟨hC, hmin⟩
      refine ⟨(hkey C).2 hC, fun B hB => ?_⟩
      rw [hsum, hsum]
      exact hmin _ ((hkey B).1 hB)
  have hreads : ∀ (C : Finset (Fin (Fintype.card α))) (i j : Fin n),
      (p.trans e.toEmbedding) (i, j) ∈ C ↔ p (i, j) ∈ C.map e.symm.toEmbedding := by
    intro C i j
    rw [hm1]
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  refine ⟨Fintype.card α, G, fun v => w (e.symm v), p.trans e.toEmbedding, D.map e.toEmbedding,
    S.map e.toEmbedding, ?_⟩
  intro opt reads used
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map]
    exact hD
  · intro x hx
    exact ((hG x).1 hx).1
  · intro x hx h1 h2
    rw [hm2] at h1 h2
    rw [hm2, hm2]
    exact hS _ _ ((hG x).1 hx).2 h1 h2
  · intro C hC
    obtain ⟨σ, hσ⟩ := hread _ ((hopt C).1 hC)
    exact ⟨σ, fun i j => (hreads C i j).trans (hσ i j)⟩
  · intro σ
    obtain ⟨C, ⟨hCo, hCr⟩, hCu⟩ := huniq σ
    refine ⟨C.map e.toEmbedding, ⟨(hopt _).2 (by rw [hback]; exact hCo), fun i j => ?_⟩, ?_⟩
    · rw [hreads, hback]
      exact hCr i j
    · rintro B ⟨hBo, hBr⟩
      have h4 := hCu (B.map e.symm.toEmbedding)
        ⟨(hopt B).1 hBo, fun i j => (hreads B i j).symm.trans (hBr i j)⟩
      rw [← h4, hback']
  · intro C B hC hB hCB t j
    have h5 := hused _ _ ((hopt C).1 hC) ((hopt B).1 hB) (by
      ext a
      have h1 := Finset.ext_iff.1 hCB (e a)
      rw [pd_g10_mem_inter, pd_g10_mem_inter, hm2, Equiv.symm_apply_apply] at h1
      rw [pd_g10_mem_inter, pd_g10_mem_inter, hm1, hm1]
      exact h1) t j
    show (∃ i : Fin n, i.val / 2 = t.val ∧ (p.trans e.toEmbedding) (i, j) ∈ C) ↔
      (∃ i : Fin n, i.val / 2 = t.val ∧ (p.trans e.toEmbedding) (i, j) ∈ B)
    simp only [hreads]
    exact h5
  · intro _
    exact ⟨hcard, fun v => hw (e.symm v)⟩
theorem pd_assemble (n d1 d2 Δ : ℕ) (x : Fin n → Fin n → Bool)
    (lab : Equiv.Perm (Fin n) → pd_L d1 d2)
    (hlab : ∀ σ τ, lab σ = lab τ ↔ pd_forced x σ = pd_forced x τ)
    (hn : 1 ≤ n ∨ (d1 = 0 ∧ d2 = 0))
    (hΔ : (6*n*n+1) * 2^d1 < Δ ∧ (6*n*n+1) * 2^d2 < Δ) :
    (∀ B, pd_opt (pd_adj (pd_typ x) (pd_hm x) (pd_Phi x lab)) (pd_w n d1 d2 Δ) B →
        ∃ σ, B = pd_C (pd_typ x) (pd_Phi x lab) (lab σ) (pd_graph σ)) ∧
    (∀ σ, pd_opt (pd_adj (pd_typ x) (pd_hm x) (pd_Phi x lab)) (pd_w n d1 d2 Δ)
        (pd_C (pd_typ x) (pd_Phi x lab) (lab σ) (pd_graph σ))) := by
  have hPhi : ∀ σ, pd_Phi x lab (lab σ) = pd_forced x σ := by
    intro σ
    have h : ∃ τ, lab τ = lab σ := ⟨σ, rfl⟩
    simp only [pd_Phi, h, ↓reduceDIte]
    exact (hlab _ _).1 (Classical.choose_spec h)
  obtain ⟨W, hW⟩ := pd_wsplit n d1 d2 Δ (pd_typ x) (pd_Phi x lab)
  have hCw : ∀ σ, (pd_C (pd_typ x) (pd_Phi x lab) (lab σ) (pd_graph σ)).sum (pd_w n d1 d2 Δ)
      = W + (2*n*n - n) := by
    intro σ
    obtain ⟨f1, f2, f3, -⟩ := pd_C_facts n d1 d2 (pd_typ x) (pd_Phi x lab) (lab σ) (pd_graph σ)
    rw [hW _ _ f3, f1, f2, Nat.add_assoc, (pd_cell_int n x σ).2.2]
  have hCc : ∀ σ, pd_cov (pd_adj (pd_typ x) (pd_hm x) (pd_Phi x lab))
      (pd_C (pd_typ x) (pd_Phi x lab) (lab σ) (pd_graph σ)) := by
    intro σ
    obtain ⟨c1, c2, -⟩ := pd_cell_int n x σ
    exact pd_C_cov n d1 d2 (pd_typ x) (pd_hm x) (pd_Phi x lab) (lab σ) (pd_graph σ) c1
      (by rw [hPhi]; exact c2)
  have key : ∀ B, pd_opt (pd_adj (pd_typ x) (pd_hm x) (pd_Phi x lab)) (pd_w n d1 d2 Δ) B →
      ∃ σ, B = pd_C (pd_typ x) (pd_Phi x lab) (lab σ) (pd_graph σ) := by
    intro B hB
    have hup := pd_opt_upper n d1 d2 Δ (pd_typ x) (pd_hm x) (pd_Phi x lab) hΔ B hB
    obtain ⟨hcc, hF, hmin⟩ := pd_opt_cells n d1 d2 Δ (pd_typ x) (pd_hm x) (pd_Phi x lab) hΔ B hB
    have hv : ∃ σ, lab σ = pd_lab B := by
      by_contra hv
      have hΦ : pd_Phi x lab (pd_lab B) = univ := by simp only [pd_Phi, hv, ↓reduceDIte]
      rw [hΦ] at hF
      have hYb : pd_Ybof B = univ := eq_univ_of_forall (fun c => hF (mem_univ c))
      rcases hn with hn | ⟨h1, h2⟩
      · have e1 := hW _ B hup
        rw [hYb, card_univ, Fintype.card_prod, Fintype.card_fin] at e1
        have e2 := hB.2 _ (hCc 1)
        rw [hCw 1, e1] at e2
        have hnn : n ≤ n * n := Nat.le_mul_self n
        have h2n : 2*n*n = 2*(n*n) := by ring
        omega
      · exact hv ⟨1, Prod.ext (funext fun i => absurd i.isLt (by omega))
          (funext fun i => absurd i.isLt (by omega))⟩
    obtain ⟨σ0, hσ0⟩ := hv
    rw [← hσ0, hPhi] at hF hmin
    obtain ⟨c1, c2, c3⟩ := pd_cell_int n x σ0
    have hle := hmin _ _ c1 c2
    have hge := pd_cell_lb n x σ0 _ _ hcc hF
    obtain ⟨σ, hfs, hY, hYb⟩ := pd_cell_eq n x σ0 _ _ hcc hF (by omega)
    have hl : lab σ = pd_lab B := ((hlab σ σ0).2 hfs).trans hσ0
    exact ⟨σ, pd_C_ext n d1 d2 (pd_typ x) (pd_Phi x lab) (lab σ) (pd_graph σ) B
      (by rw [hl]; exact hup) hY hYb⟩
  refine ⟨key, fun σ => ⟨hCc σ, fun B' hB' => ?_⟩⟩
  obtain ⟨B0, hB0⟩ := pd_opt_exists (pd_adj (pd_typ x) (pd_hm x) (pd_Phi x lab)) (pd_w n d1 d2 Δ)
  obtain ⟨σ0, rfl⟩ := key B0 hB0
  rw [hCw σ, ← hCw σ0]
  exact hB0.2 B' hB'
theorem pd_host_of (n d d1 d2 Δ : ℕ) (x : Fin n → Fin n → Bool)
    (lab : Equiv.Perm (Fin n) → pd_L d1 d2)
    (hlab : ∀ σ τ, lab σ = lab τ ↔ pd_forced x σ = pd_forced x τ)
    (hn : 1 ≤ n ∨ (d1 = 0 ∧ d2 = 0))
    (hΔ : (6*n*n+1) * 2^d1 < Δ ∧ (6*n*n+1) * 2^d2 < Δ) (hΔ1 : 1 ≤ Δ) (hd : d1 + d2 ≤ d)
    (hcard : Fintype.card (pd_V n d1 d2) ≤ 5*d + 2*n^2 + (2*n^2+1)*(2^(d/2) + 2^(d-d/2)))
    (hw : Δ + 1 ≤ 2 * (Fintype.card (pd_V n d1 d2) + 1)) :
    pd_hostα n d (pd_V n d1 d2) (pd_adj (pd_typ x) (pd_hm x) (pd_Phi x lab)) (pd_w n d1 d2 Δ)
      (pd_yemb n d1 d2) (pd_D n d1 d2) (univ.filter (pd_side (pd_typ x))) := by
  obtain ⟨key, hall⟩ := pd_assemble n d1 d2 Δ x lab hlab hn hΔ
  have hreads : ∀ L (σ : Equiv.Perm (Fin n)) i j,
      (pd_yemb n d1 d2 (i,j)) ∈ pd_C (pd_typ x) (pd_Phi x lab) L (pd_graph σ) ↔ σ i = j := by
    intro L σ i j
    have h1 := (pd_C_facts n d1 d2 (pd_typ x) (pd_Phi x lab) L (pd_graph σ)).1
    have h2 : (i,j) ∈ pd_Yof (pd_C (pd_typ x) (pd_Phi x lab) L (pd_graph σ)) ↔
        (i,j) ∈ pd_graph σ := by rw [h1]
    rw [pd_Yof, mem_filter, pd_graph, mem_filter] at h2
    simp only [mem_univ, true_and] at h2
    exact h2
  refine ⟨?_, ?_, ?_, ?_, ?_, hcard, pd_wbound n d1 d2 Δ hΔ1 hw⟩
  · calc (pd_D n d1 d2).card ≤ (univ : Finset (Fin d1 ⊕ Fin d2)).card := card_image_le
      _ = d1 + d2 := by simp
      _ ≤ d := hd
  · intro u v huv hu hv
    simp only [mem_filter, mem_univ, true_and]
    exact pd_bip n d1 d2 (pd_typ x) (pd_hm x) (pd_Phi x lab) (pd_hm_typ n x) u v huv hu hv
  · intro C hC
    obtain ⟨σ, rfl⟩ := key C hC
    exact ⟨σ, hreads _ σ⟩
  · intro σ
    refine ⟨_, ⟨hall σ, hreads _ σ⟩, ?_⟩
    rintro C ⟨hC, hr⟩
    obtain ⟨τ, rfl⟩ := key C hC
    have : τ = σ := Equiv.ext fun i => ((hr i (τ i)).1 ((hreads _ τ i (τ i)).2 rfl)).symm
    rw [this]
  · intro C B hC hB hCD t j
    obtain ⟨σ, rfl⟩ := key C hC
    obtain ⟨τ, rfl⟩ := key B hB
    have hz : ∀ b, pd_val (lab σ) b = pd_val (lab τ) b := by
      intro b
      have hb : (pd_bit b 0 : pd_V n d1 d2) ∈ pd_D n d1 d2 := mem_image_of_mem _ (mem_univ b)
      have e := congrArg (fun s => pd_bit b 0 ∈ s) hCD
      simp only [mem_inter, hb, and_true] at e
      have hnc : ¬ pd_isCell (pd_bit b 0 : pd_V n d1 d2) := by simp [pd_isCell, pd_bit]
      rw [(pd_C_facts n d1 d2 (pd_typ x) (pd_Phi x lab) (lab σ) (pd_graph σ)).2.2.1 _ hnc,
        (pd_C_facts n d1 d2 (pd_typ x) (pd_Phi x lab) (lab τ) (pd_graph τ)).2.2.1 _ hnc] at e
      simp only [pd_bit, pd_int] at e
      cases h1 : pd_val (lab σ) b <;> cases h2 : pd_val (lab τ) b <;> simp_all
    have hl : lab σ = lab τ :=
      Prod.ext (funext fun i => hz (Sum.inl i)) (funext fun j => hz (Sum.inr j))
    have hf := (hlab σ τ).1 hl
    simp only [hreads]
    rw [pd_used_forced n x σ t.val j, pd_used_forced n x τ t.val j, hf]
theorem partB :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n d : Nat,
  let V := Fin n
  let q := n/2
  let k := n^2
  let host := fun (bounded : Bool) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : V × V ↪ Fin N) (D S : Finset (Fin N)),
      let opt := fun (C : Finset (Fin N)) =>
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        ∀ i j, p (i,j) ∈ C ↔ σ i = j
      let used := fun (C : Finset (Fin N)) (t : Fin q) (j : V) =>
        ∃ i : V, i.val / 2 = t.val ∧ p (i,j) ∈ C
      D.card ≤ d ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ C, opt C → ∃ σ, reads C σ) ∧
      (∀ σ, ∃! C, opt C ∧ reads C σ) ∧
      (∀ C B, opt C → opt B → C ∩ D = B ∩ D →
        ∀ t j, used C t j ↔ used B t j) ∧
      (bounded = true →
        N ≤ 5*d + 2*k + (2*k+1)*(2^(d/2) + 2^(d-d/2)) ∧
        ∀ v, 0 < w v ∧ w v ≤ 2*(N+1))
  (n.factorial * 3^q ≤ 2^d*4^q → host true) := by
  intro n d V q k host hyp
  by_cases hn0 : n = 0
  · have hP : ∀ σ τ : Equiv.Perm (Fin n), σ = τ :=
      fun σ τ => Equiv.ext fun i => absurd i.isLt (by omega)
    have hc := pd_card n 0 0
    have h1 : 1 ≤ 2^(d/2) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2^(d-d/2) := Nat.one_le_two_pow
    have hn2 : n^2 = 0 := by rw [hn0]; rfl
    have H := pd_host_of n d 0 0 2 (fun _ _ => true) (fun _ => default)
      (fun σ τ => ⟨fun _ => by rw [hP σ τ], fun _ => rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (by subst hn0; norm_num) (by norm_num) (by omega)
      (by rw [hc, hn2]; simp only [pow_zero]; omega) (by rw [hc]; omega)
    exact pd_transport n d _ _ _ _ _ _ (pd_adj_symm _ _ _)
      (pd_irrefl n 0 0 _ _ _ (pd_hm_typ n _)) H
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    obtain ⟨x, hx⟩ := pd_avg n
    have himg : (univ.image (pd_forced x)).card ≤ (pd_canon x).card := by
      calc (univ.image (pd_forced x)).card ≤ ((pd_canon x).image (pd_forced x)).card := by
            apply card_le_card
            intro F hF
            obtain ⟨σ, -, rfl⟩ := mem_image.1 hF
            obtain ⟨π, hπ, he⟩ := pd_canon_exists n x σ
            exact mem_image.2 ⟨π, hπ, he⟩
        _ ≤ _ := card_image_le
    have h2d : (univ.image (pd_forced x)).card ≤ 2^d := by
      have h4 : 0 < 4^(n/2) := by positivity
      have : 4^(n/2) * (univ.image (pd_forced x)).card ≤ 4^(n/2) * 2^d := by
        calc _ ≤ 4^(n/2) * (pd_canon x).card := Nat.mul_le_mul_left _ himg
          _ ≤ n.factorial * 3^(n/2) := hx
          _ ≤ 2^d * 4^(n/2) := hyp
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left this h4
    have hcL : Fintype.card (univ.image (pd_forced x)) ≤ Fintype.card (pd_L (d/2) (d - d/2)) := by
      rw [Fintype.card_coe]
      simp only [pd_L, pd_H, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      rw [← pow_add, show d/2 + (d - d/2) = d by omega]
      exact h2d
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcL
    let lab : Equiv.Perm (Fin n) → pd_L (d/2) (d - d/2) :=
      fun σ => e ⟨pd_forced x σ, mem_image_of_mem _ (mem_univ σ)⟩
    have hlab : ∀ σ τ, lab σ = lab τ ↔ pd_forced x σ = pd_forced x τ := fun σ τ =>
      ⟨fun h => congrArg Subtype.val (e.injective h), fun h => congrArg e (Subtype.ext h)⟩
    obtain ⟨hΔ, hw⟩ := pd_arith n d
    have hc := pd_card n (d/2) (d - d/2)
    have H := pd_host_of n d (d/2) (d - d/2) ((6*n*n+1)*2^(d-d/2)+1) x lab hlab (Or.inl hn) hΔ
      (by omega) (by omega)
      (by rw [hc, show d/2 + (d - d/2) = d by omega]) (by rw [hc]; exact hw)
    exact pd_transport n d _ _ _ _ _ _ (pd_adj_symm _ _ _)
      (pd_irrefl n _ _ _ _ _ (pd_hm_typ n x)) H
end
end PEqualNP.Outside.L_pcx_490
theorem PEqualNP.Outside.L_pcx_490 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n d : Nat,
  let V := Fin n
  let q := n/2
  let k := n^2
  let host := fun (bounded : Bool) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : V × V ↪ Fin N) (D S : Finset (Fin N)),
      let opt := fun (C : Finset (Fin N)) =>
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        ∀ i j, p (i,j) ∈ C ↔ σ i = j
      let used := fun (C : Finset (Fin N)) (t : Fin q) (j : V) =>
        ∃ i : V, i.val / 2 = t.val ∧ p (i,j) ∈ C
      D.card ≤ d ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ C, opt C → ∃ σ, reads C σ) ∧
      (∀ σ, ∃! C, opt C ∧ reads C σ) ∧
      (∀ C B, opt C → opt B → C ∩ D = B ∩ D →
        ∀ t j, used C t j ↔ used B t j) ∧
      (bounded = true →
        N ≤ 5*d + 2*k + (2*k+1)*(2^(d/2) + 2^(d-d/2)) ∧
        ∀ v, 0 < w v ∧ w v ≤ 2*(N+1))
  (host false → n.factorial * 3^q ≤ (q+1)*2^d*4^q) ∧
  (n.factorial * 3^q ≤ 2^d*4^q → host true) := by
  intro n d
  exact ⟨PEqualNP.Outside.L_pcx_490.partA n d, PEqualNP.Outside.L_pcx_490.partB n d⟩
