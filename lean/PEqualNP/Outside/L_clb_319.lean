import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_319_aux

namespace L319

open Finset

abbrev V (L k W : ℕ) := (Fin L × Fin k) ⊕ Fin W

variable {L k W : ℕ}

def sameB : V L k W → V L k W → Bool
  | .inl p, .inl q => decide (p.1 = q.1)
  | _, _ => false

def pj (j : ℕ) : ℕ := if j % 2 = 0 then j + 1 else j - 1

def part : V L k W → V L k W
  | .inl (b, j) => if h : pj j.val < k then .inl (b, ⟨pj j.val, h⟩) else .inl (b, j)
  | .inr t => .inr t

def cov (m : Fin L → ℕ) : V L k W → Bool
  | .inl (b, j) => decide (j.val / 2 < m b)
  | .inr _ => false

def rho (m : Fin L → ℕ) (p q : V L k W) : Bool := cov m p && decide (q = part p)

def IsAut (σ : Equiv.Perm (V L k W)) : Prop := ∀ p q, sameB (σ p) (σ q) = sameB p q

def autOf (π : Equiv.Perm (Fin L)) (τ : Fin L → Equiv.Perm (Fin k)) : Equiv.Perm (V L k W) :=
  Equiv.sumCongr (Equiv.prodShear π τ) (Equiv.refl _)

theorem autOf_inl (π : Equiv.Perm (Fin L)) (τ : Fin L → Equiv.Perm (Fin k)) (b : Fin L) (j : Fin k) :
    (autOf (W := W) π τ) (.inl (b, j)) = .inl (π b, τ b j) := rfl

theorem autOf_inr (π : Equiv.Perm (Fin L)) (τ : Fin L → Equiv.Perm (Fin k)) (t : Fin W) :
    (autOf (W := W) π τ) (.inr t) = .inr t := rfl

theorem autOf_isAut (π : Equiv.Perm (Fin L)) (τ : Fin L → Equiv.Perm (Fin k)) :
    IsAut (autOf (W := W) π τ) := by
  intro p q
  rcases p with ⟨b, j⟩ | t <;> rcases q with ⟨b', j'⟩ | t' <;>
    simp [autOf_inl, autOf_inr, sameB]

theorem exists_perm_map {α : Type*} [DecidableEq α] :
    ∀ (l l' : List α), l.Nodup → l'.Nodup → l.length = l'.length →
      ∃ τ : Equiv.Perm α, l.map τ = l'
  | [], [], _, _, _ => ⟨1, rfl⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l, a' :: l', hn, hn', h => by
    simp only [List.nodup_cons] at hn hn'
    obtain ⟨τ, hτ⟩ := exists_perm_map l l' hn.2 hn'.2 (by simpa using h)
    refine ⟨Equiv.swap (τ a) a' * τ, ?_⟩
    have hta : τ a ∉ l' := by
      rw [← hτ]; simp only [List.mem_map, not_exists, not_and]
      intro x hx hxa; exact hn.1 (τ.injective hxa ▸ hx)
    simp only [List.map_cons, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
      List.cons.injEq, true_and]
    rw [← hτ]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply]
    apply Equiv.swap_apply_of_ne_of_ne
    · intro hc; exact hn.1 (τ.injective hc ▸ hx)
    · intro hc; exact hn'.1 (by rw [← hτ, ← hc]; exact List.mem_map_of_mem hx)

theorem pj_lt {j m : ℕ} (hj : j / 2 < m) (hm : 2 * m ≤ k) : pj j < k := by
  unfold pj; split_ifs <;> omega

theorem part_inl {b : Fin L} {j : Fin k} (h : pj j.val < k) :
    part (W := W) (.inl (b, j)) = .inl (b, ⟨pj j.val, h⟩) := by
  simp [part, h]

def ι (b : Bool) : ℤ := if b then 1 else 0

def rr (w : Fin 6 → V L k W) : ℕ :=
  (if sameB (w 0) (w 1) then 0 else 1) + (if sameB (w 1) (w 2) then 0 else 1) +
  (if sameB (w 0) (w 2) then 0 else 1) + (if sameB (w 0) (w 3) then 0 else 1) +
  (if sameB (w 1) (w 4) then 0 else 1) + (if sameB (w 2) (w 5) then 0 else 1)

def hh (f : ℕ → ℤ) (w : Fin 6 → V L k W) : ℤ := if Function.Injective w then f (rr w) else 0

theorem hh_aut (f : ℕ → ℤ) {σ : Equiv.Perm (V L k W)} (hσ : IsAut σ) (w : Fin 6 → V L k W) :
    hh f (σ ∘ w) = hh f w := by
  have h1 : Function.Injective (σ ∘ w) ↔ Function.Injective w :=
    Function.Injective.of_comp_iff σ.injective w
  have hσ' : ∀ p q, sameB (σ p) (σ q) = sameB p q := hσ
  have h2 : rr (σ ∘ w) = rr w := by simp only [rr, Function.comp_apply, hσ']
  unfold hh; rw [h2]; by_cases h : Function.Injective w
  · rw [if_pos h, if_pos (h1.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (h1.mp h'))]

theorem sum_reindex (σ : Equiv.Perm (V L k W)) (G : (Fin 6 → V L k W) → ℤ) :
    ∑ w, G (σ ∘ w) = ∑ w, G w :=
  Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) σ) _ _ (fun _ => rfl)

theorem hh_noninj (f : ℕ → ℤ) {w : Fin 6 → V L k W} {i j : Fin 6} (hij : i ≠ j) (h : w i = w j) :
    hh f w = 0 := by
  unfold hh; rw [if_neg]; intro hi; exact hij (hi h)

def Wf1 (f : ℕ → ℤ) (a b : Fin 6) (P : V L k W) : ℤ :=
  ∑ w, hh f w * (ι (decide (w a = P)) * ι (decide (w b = part P)))

def T1 (f : ℕ → ℤ) (m : Fin L → ℕ) (a b : Fin 6) : ℤ :=
  ∑ w : Fin 6 → V L k W, hh f w * ι (rho m (w a) (w b))

theorem T1_eq (f : ℕ → ℤ) (m : Fin L → ℕ) (a b : Fin 6) :
    T1 (k := k) (W := W) f m a b = ∑ P : V L k W, ι (cov m P) * Wf1 f a b P := by
  unfold T1 Wf1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (w a)]
  · simp [ι, rho]; split_ifs <;> simp_all
  · intro P _ hP; simp [ι, Ne.symm hP]
  · simp

theorem Wf1_aut (f : ℕ → ℤ) (a b : Fin 6) {σ : Equiv.Perm (V L k W)} (hσ : IsAut σ)
    (P : V L k W) (hp : σ (part P) = part (σ P)) : Wf1 f a b (σ P) = Wf1 f a b P := by
  unfold Wf1
  rw [← sum_reindex σ]
  apply Finset.sum_congr rfl
  intro w _
  rw [hh_aut f hσ, ← hp]
  simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]

def good (P : V L k W) : Prop := ∃ b j, pj (j : Fin k).val < k ∧ P = .inl (b, j)

theorem pj_ne (j : ℕ) : pj j ≠ j := by unfold pj; split_ifs <;> omega
theorem pj_pj {j : ℕ} : pj (pj j) = j := by unfold pj; split_ifs <;> omega
theorem pj_div (j : ℕ) : pj j / 2 = j / 2 := by unfold pj; split_ifs <;> omega

theorem trans1 {P P' : V L k W} (hP : good P) (hP' : good P') :
    ∃ σ : Equiv.Perm (V L k W), IsAut σ ∧ σ P = P' ∧ σ (part P) = part P' := by
  obtain ⟨b, j, hj, rfl⟩ := hP
  obtain ⟨b', j', hj', rfl⟩ := hP'
  obtain ⟨τ, hτ⟩ := exists_perm_map [j, ⟨pj j.val, hj⟩] [j', ⟨pj j'.val, hj'⟩]
    (by simp [Fin.ext_iff, Ne.symm (pj_ne j.val)]) (by simp [Fin.ext_iff, Ne.symm (pj_ne j'.val)]) rfl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hτ
  refine ⟨autOf (Equiv.swap b b') (fun c => if c = b then τ else 1), autOf_isAut _ _, ?_, ?_⟩
  · rw [autOf_inl]; simp [hτ.1]
  · rw [part_inl hj, part_inl hj', autOf_inl]; simp [hτ.2]

theorem const_sum {α : Type*} [DecidableEq α] (s t : Finset α) (g : α → ℤ)
    (hc : ∀ x ∈ s ∪ t, ∀ y ∈ s ∪ t, g x = g y) (hcard : s.card = t.card) :
    ∑ x ∈ s, g x = ∑ x ∈ t, g x := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp at hcard; rw [Finset.card_eq_zero.mp hcard.symm]
  · have hs : ∑ x ∈ s, g x = ∑ x ∈ s, g x0 :=
      Finset.sum_congr rfl (fun x hx => hc x (by simp [hx]) x0 (by simp [hx0]))
    have ht : ∑ x ∈ t, g x = ∑ x ∈ t, g x0 :=
      Finset.sum_congr rfl (fun x hx => hc x (by simp [hx]) x0 (by simp [hx0]))
    rw [hs, ht]; simp [hcard]

theorem cov_good {m : Fin L → ℕ} (hm : ∀ b, 2 * m b ≤ k) {P : V L k W} (h : cov m P = true) :
    good P := by
  rcases P with ⟨b, j⟩ | t
  · simp [cov] at h; exact ⟨b, j, pj_lt h (hm b), rfl⟩
  · simp [cov] at h

theorem count_fin (k c : ℕ) (h : 2 * c ≤ k) :
    ∑ j : Fin k, ι (decide (j.val / 2 < c)) = 2 * (c : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ι (decide (j / 2 < c))) k]
  have : (Finset.range k).filter (fun j => j / 2 < c) = Finset.range (2 * c) := by
    ext j; simp; omega
  simp only [ι, decide_eq_true_eq]
  rw [Finset.sum_boole, this]; simp

theorem count_cov (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) :
    ∑ P : V L k W, ι (cov m P) = 2 * ∑ b, (m b : ℤ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [cov, count_fin k _ (hm _)]
  simp [ι, Finset.mul_sum]

theorem sum_filter_ι {α : Type*} [Fintype α] (p : α → Bool) (g : α → ℤ) :
    ∑ x, ι (p x) * g x = ∑ x ∈ Finset.univ.filter (fun x => p x = true), g x := by
  rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro x _; simp [ι]

theorem card_filter_ι {α : Type*} [Fintype α] (p : α → Bool) :
    ((Finset.univ.filter (fun x => p x = true)).card : ℤ) = ∑ x, ι (p x) := by
  rw [Finset.card_filter]; push_cast; simp [ι]

theorem T1_same (f : ℕ → ℤ) (my mn : Fin L → ℕ) (hy : ∀ b, 2 * my b ≤ k) (hn : ∀ b, 2 * mn b ≤ k)
    (hs : ∑ b, (my b : ℤ) = ∑ b, (mn b : ℤ)) (a b : Fin 6) :
    T1 (k := k) (W := W) f my a b = T1 (k := k) (W := W) f mn a b := by
  rw [T1_eq, T1_eq, sum_filter_ι, sum_filter_ι]
  apply const_sum
  · intro x hx y hy'
    have gx : good x := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with h | h; exacts [cov_good hy h, cov_good hn h]
    have gy : good y := by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hy'
      rcases hy' with h | h; exacts [cov_good hy h, cov_good hn h]
    obtain ⟨σ, hσ, h1, h2⟩ := trans1 gx gy
    rw [← h1]; exact (Wf1_aut f a b hσ x (by rw [h1, h2])).symm
  · have e1 := card_filter_ι (cov (k := k) (W := W) my)
    have e2 := card_filter_ι (cov (k := k) (W := W) mn)
    rw [count_cov my hy] at e1; rw [count_cov mn hn] at e2
    exact_mod_cast (e1.trans (by rw [hs])).trans e2.symm

theorem part_part (P : V L k W) : part (part P) = P := by
  rcases P with ⟨b, j⟩ | t
  · by_cases h : pj j.val < k
    · rw [part_inl h]; have h2 : pj (pj j.val) < k := by rw [pj_pj]; exact j.isLt
      rw [part_inl h2]; simp [pj_pj]
    · simp [part, h]
  · rfl

theorem cov_part {m : Fin L → ℕ} (hm : ∀ b, 2 * m b ≤ k) {P : V L k W} (h : cov m P = true) :
    cov m (part P) = true ∧ sameB P (part P) = true ∧ part P ≠ P := by
  rcases P with ⟨b, j⟩ | t
  · simp [cov] at h
    rw [part_inl (pj_lt h (hm b))]
    simp [cov, sameB, pj_div, h, Fin.ext_iff, pj_ne]
  · simp [cov] at h

theorem sum_cov_same (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) (b : Fin L) (j : Fin k) :
    ∑ R : V L k W, ι (cov m R) * ι (sameB (.inl (b, j)) R) = 2 * (m b : ℤ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [cov, sameB, ι]
  simp only [Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single b]
  · have := count_fin k (m b) (hm b); simp only [ι] at this; simp at this; simpa using this
  · intro b' _ hb; simp [Ne.symm hb]
  · simp

theorem sum_cov_blk (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) (g : Fin L → ℤ) (G : V L k W → ℤ)
    (hG : ∀ b j, G (.inl (b, j)) = g b) :
    ∑ P : V L k W, ι (cov m P) * G P = ∑ b, 2 * (m b : ℤ) * g b := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [cov, hG, ι, Bool.false_eq_true, if_false, zero_mul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl; intro b _
  rw [← Finset.sum_mul]; congr 1
  have := count_fin k (m b) (hm b); simp only [ι] at this; exact this

def Wf2 (f : ℕ → ℤ) (a b c d : Fin 6) (P R : V L k W) : ℤ :=
  ∑ w, hh f w * (ι (decide (w a = P)) * ι (decide (w b = part P)) *
    (ι (decide (w c = R)) * ι (decide (w d = part R))))

def T2 (f : ℕ → ℤ) (m : Fin L → ℕ) (a b c d : Fin 6) : ℤ :=
  ∑ w : Fin 6 → V L k W, hh f w * (ι (rho m (w a) (w b)) * ι (rho m (w c) (w d)))

theorem T2_eq (f : ℕ → ℤ) (m : Fin L → ℕ) (a b c d : Fin 6) :
    T2 (k := k) (W := W) f m a b c d =
      ∑ PR : V L k W × V L k W, ι (cov m PR.1) * ι (cov m PR.2) * Wf2 f a b c d PR.1 PR.2 := by
  unfold T2 Wf2
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (w a, w c)]
  · simp only [ι, rho, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h1 : cov m (w a) = true <;> by_cases h2 : w b = part (w a) <;>
      by_cases h3 : cov m (w c) = true <;> by_cases h4 : w d = part (w c) <;> simp [h1, h2, h3, h4]
  · intro PR _ hP
    have : w a ≠ PR.1 ∨ w c ≠ PR.2 := by
      by_contra hc; push Not at hc; exact hP (Prod.ext hc.1.symm hc.2.symm)
    rcases this with h | h <;> simp [ι, h]
  · simp

theorem Wf2_aut (f : ℕ → ℤ) (a b c d : Fin 6) {σ : Equiv.Perm (V L k W)} (hσ : IsAut σ)
    (P R : V L k W) (hp : σ (part P) = part (σ P)) (hr : σ (part R) = part (σ R)) :
    Wf2 f a b c d (σ P) (σ R) = Wf2 f a b c d P R := by
  unfold Wf2
  rw [← sum_reindex σ]
  apply Finset.sum_congr rfl
  intro w _
  rw [hh_aut f hσ, ← hp, ← hr]
  simp only [Function.comp_apply, EmbeddingLike.apply_eq_iff_eq]

theorem Wf2_zero (f : ℕ → ℤ) {a b c d : Fin 6} (hac : a ≠ c) (hbc : b ≠ c)
    (P R : V L k W) (h : R = P ∨ R = part P) : Wf2 f a b c d P R = 0 := by
  unfold Wf2
  apply Finset.sum_eq_zero
  intro w _
  by_cases h1 : w a = P <;> by_cases h2 : w b = part P <;> by_cases h3 : w c = R <;>
    simp only [ι, h1, h2, h3, decide_true, decide_false, if_true, if_false, Bool.false_eq_true,
      mul_zero, zero_mul, mul_one]
  rcases h with rfl | rfl
  · rw [hh_noninj f hac (h1.trans h3.symm)]; simp
  · rw [hh_noninj f hbc (h2.trans h3.symm)]; simp

theorem nodup4 (j l : ℕ) (h1 : l ≠ j) (h2 : l ≠ pj j) :
    [j, pj j, l, pj l].Nodup := by
  have a1 := pj_ne j; have a2 := pj_ne l
  have a3 : pj l ≠ j := fun h => h2 (by rw [← h, pj_pj])
  have a4 : pj l ≠ pj j := fun h => h1 (by rw [← pj_pj (j := l), h, pj_pj])
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or,
    List.nodup_nil, and_true, or_false]
  exact ⟨⟨Ne.symm a1, Ne.symm h1, Ne.symm a3⟩, ⟨Ne.symm h2, Ne.symm a4⟩, Ne.symm a2, not_false⟩

theorem trans2same {P R P' R' : V L k W} (gP : good P) (gR : good R) (gP' : good P') (gR' : good R')
    (s : sameB P R = true) (n1 : R ≠ P) (n2 : R ≠ part P)
    (s' : sameB P' R' = true) (n1' : R' ≠ P') (n2' : R' ≠ part P') :
    ∃ σ : Equiv.Perm (V L k W), IsAut σ ∧ σ P = P' ∧ σ (part P) = part P' ∧
      σ R = R' ∧ σ (part R) = part R' := by
  obtain ⟨b, j, hj, rfl⟩ := gP; obtain ⟨b2, l, hl, rfl⟩ := gR
  obtain ⟨b', j', hj', rfl⟩ := gP'; obtain ⟨b2', l', hl', rfl⟩ := gR'
  simp only [sameB, decide_eq_true_eq] at s s'
  subst s; subst s'
  rw [part_inl hj] at n2 ⊢; rw [part_inl hj'] at n2' ⊢; rw [part_inl hl, part_inl hl']
  have m1 : l.val ≠ j.val := fun h => n1 (by simp [Fin.ext_iff, h])
  have m2 : l.val ≠ pj j.val := fun h => n2 (by simp [Fin.ext_iff, h])
  have m1' : l'.val ≠ j'.val := fun h => n1' (by simp [Fin.ext_iff, h])
  have m2' : l'.val ≠ pj j'.val := fun h => n2' (by simp [Fin.ext_iff, h])
  have nd : [j, (⟨pj j.val, hj⟩ : Fin k), l, ⟨pj l.val, hl⟩].Nodup := by
    have := nodup4 j.val l.val m1 m2
    rw [show [j.val, pj j.val, l.val, pj l.val] = [j, (⟨pj j.val, hj⟩ : Fin k), l, ⟨pj l.val, hl⟩].map
      Fin.val from rfl] at this
    exact List.Nodup.of_map _ this
  have nd' : [j', (⟨pj j'.val, hj'⟩ : Fin k), l', ⟨pj l'.val, hl'⟩].Nodup := by
    have := nodup4 j'.val l'.val m1' m2'
    rw [show [j'.val, pj j'.val, l'.val, pj l'.val] = [j', (⟨pj j'.val, hj'⟩ : Fin k), l',
      ⟨pj l'.val, hl'⟩].map Fin.val from rfl] at this
    exact List.Nodup.of_map _ this
  obtain ⟨τ, hτ⟩ := exists_perm_map _ _ nd nd' rfl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hτ
  refine ⟨autOf (Equiv.swap b b') (fun c => if c = b then τ else 1), autOf_isAut _ _, ?_, ?_, ?_, ?_⟩ <;>
    rw [autOf_inl] <;> simp [hτ]

theorem trans2diff {P R P' R' : V L k W} (gP : good P) (gR : good R) (gP' : good P') (gR' : good R')
    (s : sameB P R = false) (s' : sameB P' R' = false) :
    ∃ σ : Equiv.Perm (V L k W), IsAut σ ∧ σ P = P' ∧ σ (part P) = part P' ∧
      σ R = R' ∧ σ (part R) = part R' := by
  obtain ⟨b, j, hj, rfl⟩ := gP; obtain ⟨b2, l, hl, rfl⟩ := gR
  obtain ⟨b', j', hj', rfl⟩ := gP'; obtain ⟨b2', l', hl', rfl⟩ := gR'
  simp only [sameB, decide_eq_false_iff_not] at s s'
  rw [part_inl hj, part_inl hj', part_inl hl, part_inl hl']
  obtain ⟨π, hπ⟩ := exists_perm_map [b, b2] [b', b2'] (by simp [s]) (by simp [s']) rfl
  obtain ⟨τ1, h1⟩ := exists_perm_map [j, ⟨pj j.val, hj⟩] [j', ⟨pj j'.val, hj'⟩]
    (by simp [Fin.ext_iff, Ne.symm (pj_ne j.val)]) (by simp [Fin.ext_iff, Ne.symm (pj_ne j'.val)]) rfl
  obtain ⟨τ2, h2⟩ := exists_perm_map [l, ⟨pj l.val, hl⟩] [l', ⟨pj l'.val, hl'⟩]
    (by simp [Fin.ext_iff, Ne.symm (pj_ne l.val)]) (by simp [Fin.ext_iff, Ne.symm (pj_ne l'.val)]) rfl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hπ h1 h2
  refine ⟨autOf π (fun c => if c = b then τ1 else if c = b2 then τ2 else 1), autOf_isAut _ _,
    ?_, ?_, ?_, ?_⟩ <;> rw [autOf_inl] <;> simp [hπ, h1, h2, Ne.symm s]

theorem ι_and (a b : Bool) : ι (a && b) = ι a * ι b := by cases a <;> cases b <;> simp [ι]
theorem ι_not (a : Bool) : ι (!a) = 1 - ι a := by cases a <;> simp [ι]

def av (P R : V L k W) : Bool := decide (R ≠ P) && decide (R ≠ part P)

theorem av_symm (P R : V L k W) : av P R = av R P := by
  unfold av
  have : (R ≠ part P) ↔ (P ≠ part R) := by
    constructor
    · intro h h2; apply h; rw [h2, part_part]
    · intro h h2; apply h; rw [h2, part_part]
  by_cases h1 : R = P
  · subst h1; simp
  · simp [h1, Ne.symm h1, this]

theorem sum_av (F : V L k W → ℤ) (P : V L k W) (hP : part P ≠ P) :
    ∑ R, F R * ι (av P R) = ∑ R, F R - F P - F (part P) := by
  have : ∀ R, F R * ι (av P R) = F R - F R * ι (decide (R = P)) - F R * ι (decide (R = part P)) := by
    intro R; unfold av; by_cases h1 : R = P
    · subst h1; simp [ι, Ne.symm hP]
    · by_cases h2 : R = part P
      · subst h2; simp [ι, hP]
      · simp [ι, h1, h2]
  simp only [this, Finset.sum_sub_distrib]
  congr 2 <;> simp [ι]

theorem sum_av2 (F : V L k W → ℤ) (P Q : V L k W) (hP : part P ≠ P) (hQ : part Q ≠ Q)
    (hPQ : av P Q = true) :
    ∑ R, F R * (ι (av P R) * ι (av Q R)) = ∑ R, F R - F P - F (part P) - F Q - F (part Q) := by
  have hq1 : Q ≠ P := by unfold av at hPQ; simp at hPQ; exact hPQ.1
  have hq2 : Q ≠ part P := by unfold av at hPQ; simp at hPQ; exact hPQ.2
  have hq3 : part Q ≠ P := fun h => hq2 (by rw [← h, part_part])
  have hq4 : part Q ≠ part P := fun h => hq1 (by rw [← part_part Q, h, part_part])
  have : ∀ R, F R * (ι (av P R) * ι (av Q R)) = F R - F R * ι (decide (R = P)) -
      F R * ι (decide (R = part P)) - F R * ι (decide (R = Q)) - F R * ι (decide (R = part Q)) := by
    intro R; unfold av
    by_cases h1 : R = P
    · subst h1; simp [ι, Ne.symm hP, Ne.symm hq1, Ne.symm hq3]
    · by_cases h2 : R = part P
      · subst h2; simp [ι, hP, Ne.symm hq2, Ne.symm hq4]
      · by_cases h3 : R = Q
        · subst h3; simp [ι, h1, h2, Ne.symm hQ]
        · by_cases h4 : R = part Q
          · subst h4; simp [ι, h1, h2, h3, hQ]
          · simp [ι, h1, h2, h3, h4]
  simp only [this, Finset.sum_sub_distrib]
  congr 4 <;> simp [ι]

theorem sameB_inl_cov {m : Fin L → ℕ} {P R : V L k W} (hP : cov m P = true) (hs : sameB P R = true) :
    ∃ b j, P = .inl (b, j) ∧ ∃ j', R = .inl (b, j') := by
  rcases P with ⟨b, j⟩ | t
  · rcases R with ⟨b', j'⟩ | t'
    · simp [sameB] at hs; subst hs; exact ⟨b, j, rfl, j', rfl⟩
    · simp [sameB] at hs
  · simp [cov] at hP

theorem sameB_refl_cov {m : Fin L → ℕ} {P : V L k W} (hP : cov m P = true) : sameB P P = true := by
  rcases P with ⟨b, j⟩ | t
  · simp [sameB]
  · simp [cov] at hP

theorem sameB_symm (P R : V L k W) : sameB P R = sameB R P := by
  rcases P with ⟨b, j⟩ | t <;> rcases R with ⟨b', j'⟩ | t' <;> simp [sameB, eq_comm]

theorem sameB_trans {P Q R : V L k W} (h1 : sameB P Q = true) (h2 : sameB Q R = true) :
    sameB P R = true := by
  rcases P with ⟨b, j⟩ | t <;> rcases Q with ⟨b', j'⟩ | t' <;> rcases R with ⟨b'', j''⟩ | t'' <;>
    simp_all [sameB]

def mb (m : Fin L → ℕ) : V L k W → ℤ
  | .inl (b, _) => m b
  | .inr _ => 0

theorem sum_cov_same' (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) {P : V L k W} (hP : cov m P = true) :
    ∑ R : V L k W, ι (cov m R) * ι (sameB P R) = 2 * mb m P := by
  rcases P with ⟨b, j⟩ | t
  · exact sum_cov_same m hm b j
  · simp [cov] at hP

theorem part_ne_cov {m : Fin L → ℕ} (hm : ∀ b, 2 * m b ≤ k) {P : V L k W} (hP : cov m P = true) :
    part P ≠ P := (cov_part hm hP).2.2

def ps (m : Fin L → ℕ) (PR : V L k W × V L k W) : Bool :=
  cov m PR.1 && cov m PR.2 && sameB PR.1 PR.2 && av PR.1 PR.2
def pd (m : Fin L → ℕ) (PR : V L k W × V L k W) : Bool :=
  cov m PR.1 && cov m PR.2 && !sameB PR.1 PR.2

theorem T2_split (f : ℕ → ℤ) (m : Fin L → ℕ) {a b c d : Fin 6} (hac : a ≠ c) (hbc : b ≠ c) :
    T2 (k := k) (W := W) f m a b c d = ∑ PR : V L k W × V L k W, ι (ps m PR) * Wf2 f a b c d PR.1 PR.2 +
      ∑ PR : V L k W × V L k W, ι (pd m PR) * Wf2 f a b c d PR.1 PR.2 := by
  rw [T2_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨P, R⟩ _
  simp only [ps, pd]
  by_cases hs : sameB P R = true
  · by_cases ha : av P R = true
    · by_cases c1 : cov m P = true <;> by_cases c2 : cov m R = true <;> simp [hs, ha, c1, c2, ι]
    · have : R = P ∨ R = part P := by
        unfold av at ha; simp at ha; by_cases h : R = P
        · exact Or.inl h
        · exact Or.inr (ha h)
      rw [Wf2_zero f hac hbc P R this]; simp
  · simp at hs
    by_cases c1 : cov m P = true <;> by_cases c2 : cov m R = true <;> simp [hs, c1, c2, ι]

theorem card_ps (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) :
    ∑ PR : V L k W × V L k W, ι (ps m PR) = ∑ b, 2 * (m b : ℤ) * (2 * m b - 2) := by
  rw [Fintype.sum_prod_type]
  have : ∀ P : V L k W, ∑ R, ι (ps m (P, R)) = ι (cov m P) * (2 * mb m P - 2) := by
    intro P
    by_cases hP : cov m P = true
    · simp only [ps, ι_and, hP]
      have := sum_av (fun R => ι (cov m R) * ι (sameB P R)) P (part_ne_cov hm hP)
      rw [show ∑ R, ι true * ι (cov m R) * ι (sameB P R) * ι (av P R) =
        ∑ R, ι (cov m R) * ι (sameB P R) * ι (av P R) by simp [ι]]
      rw [this, sum_cov_same' m hm hP, sameB_refl_cov hP, (cov_part hm hP).1, (cov_part hm hP).2.1, hP]
      simp [ι]; ring
    · simp at hP; simp [ps, hP, ι]
  simp only [this]
  apply sum_cov_blk m hm
  intro b j; simp [mb]

theorem card_pd (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) :
    ∑ PR : V L k W × V L k W, ι (pd m PR) =
      ∑ b, 2 * (m b : ℤ) * (2 * (∑ c, (m c : ℤ)) - 2 * m b) := by
  rw [Fintype.sum_prod_type]
  have : ∀ P : V L k W, ∑ R, ι (pd m (P, R)) =
      ι (cov m P) * (2 * (∑ c, (m c : ℤ)) - 2 * mb m P) := by
    intro P
    by_cases hP : cov m P = true
    · simp only [pd, ι_and, ι_not, hP, mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [show ∑ R, ι true * ι (cov m R) = ∑ R : V L k W, ι (cov m R) by simp [ι],
        show ∑ R, ι true * ι (cov m R) * ι (sameB P R) = ∑ R, ι (cov m R) * ι (sameB P R) by simp [ι],
        count_cov m hm, sum_cov_same' m hm hP]
      simp [ι]
    · simp at hP; simp [pd, hP, ι]
  simp only [this]
  apply sum_cov_blk m hm
  intro b j; simp [mb]

theorem good_of_ps {m : Fin L → ℕ} (hm : ∀ b, 2 * m b ≤ k) {PR : V L k W × V L k W}
    (h : ps m PR = true) : good PR.1 ∧ good PR.2 ∧ sameB PR.1 PR.2 = true ∧ PR.2 ≠ PR.1 ∧
      PR.2 ≠ part PR.1 := by
  simp only [ps, av, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨cov_good hm h.1.1.1, cov_good hm h.1.1.2, h.1.2, h.2.1, h.2.2⟩

theorem good_of_pd {m : Fin L → ℕ} (hm : ∀ b, 2 * m b ≤ k) {PR : V L k W × V L k W}
    (h : pd m PR = true) : good PR.1 ∧ good PR.2 ∧ sameB PR.1 PR.2 = false := by
  simp only [pd, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨cov_good hm h.1.1, cov_good hm h.1.2, h.2⟩

theorem T2_same (f : ℕ → ℤ) (my mn : Fin L → ℕ) (hy : ∀ b, 2 * my b ≤ k) (hn : ∀ b, 2 * mn b ≤ k)
    (hs1 : ∑ b, (my b : ℤ) = ∑ b, (mn b : ℤ)) (hs2 : ∑ b, (my b : ℤ) ^ 2 = ∑ b, (mn b : ℤ) ^ 2)
    {a b c d : Fin 6} (hac : a ≠ c) (hbc : b ≠ c) :
    T2 (k := k) (W := W) f my a b c d = T2 (k := k) (W := W) f mn a b c d := by
  rw [T2_split f my hac hbc, T2_split f mn hac hbc]
  congr 1
  · rw [sum_filter_ι, sum_filter_ι]
    apply const_sum
    · intro x hx y hy'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy'
      have gx : good x.1 ∧ good x.2 ∧ sameB x.1 x.2 = true ∧ x.2 ≠ x.1 ∧ x.2 ≠ part x.1 := by
        rcases hx with h | h; exacts [good_of_ps hy h, good_of_ps hn h]
      have gy : good y.1 ∧ good y.2 ∧ sameB y.1 y.2 = true ∧ y.2 ≠ y.1 ∧ y.2 ≠ part y.1 := by
        rcases hy' with h | h; exacts [good_of_ps hy h, good_of_ps hn h]
      obtain ⟨σ, hσ, e1, e2, e3, e4⟩ := trans2same gx.1 gx.2.1 gy.1 gy.2.1 gx.2.2.1 gx.2.2.2.1
        gx.2.2.2.2 gy.2.2.1 gy.2.2.2.1 gy.2.2.2.2
      rw [← e1, ← e3]; exact (Wf2_aut f a b c d hσ x.1 x.2 (by rw [e1, e2]) (by rw [e3, e4])).symm
    · have e1 := card_filter_ι (ps (k := k) (W := W) my)
      have e2 := card_filter_ι (ps (k := k) (W := W) mn)
      rw [card_ps my hy] at e1; rw [card_ps mn hn] at e2
      have : ∑ b, 2 * (my b : ℤ) * (2 * my b - 2) = ∑ b, 2 * (mn b : ℤ) * (2 * mn b - 2) := by
        have h : ∀ m : Fin L → ℕ, ∑ b, 2 * (m b : ℤ) * (2 * m b - 2) =
            4 * ∑ b, (m b : ℤ) ^ 2 - 4 * ∑ b, (m b : ℤ) := by
          intro m; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro b _; ring
        rw [h, h, hs1, hs2]
      exact_mod_cast (e1.trans this).trans e2.symm
  · rw [sum_filter_ι, sum_filter_ι]
    apply const_sum
    · intro x hx y hy'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy'
      have gx : good x.1 ∧ good x.2 ∧ sameB x.1 x.2 = false := by
        rcases hx with h | h; exacts [good_of_pd hy h, good_of_pd hn h]
      have gy : good y.1 ∧ good y.2 ∧ sameB y.1 y.2 = false := by
        rcases hy' with h | h; exacts [good_of_pd hy h, good_of_pd hn h]
      obtain ⟨σ, hσ, e1, e2, e3, e4⟩ := trans2diff gx.1 gx.2.1 gy.1 gy.2.1 gx.2.2 gy.2.2
      rw [← e1, ← e3]; exact (Wf2_aut f a b c d hσ x.1 x.2 (by rw [e1, e2]) (by rw [e3, e4])).symm
    · have e1 := card_filter_ι (pd (k := k) (W := W) my)
      have e2 := card_filter_ι (pd (k := k) (W := W) mn)
      rw [card_pd my hy] at e1; rw [card_pd mn hn] at e2
      have : ∑ b, 2 * (my b : ℤ) * (2 * (∑ c, (my c : ℤ)) - 2 * my b) =
          ∑ b, 2 * (mn b : ℤ) * (2 * (∑ c, (mn c : ℤ)) - 2 * mn b) := by
        have h : ∀ m : Fin L → ℕ, ∑ b, 2 * (m b : ℤ) * (2 * (∑ c, (m c : ℤ)) - 2 * m b) =
            4 * (∑ b, (m b : ℤ)) ^ 2 - 4 * ∑ b, (m b : ℤ) ^ 2 := by
          intro m
          have e : ∀ b, 2 * (m b : ℤ) * (2 * (∑ c, (m c : ℤ)) - 2 * m b) =
              (4 * ∑ c, (m c : ℤ)) * m b - 4 * (m b : ℤ) ^ 2 := fun b => by ring
          simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
        rw [h, h, hs1, hs2]
      exact_mod_cast (e1.trans this).trans e2.symm

def vec (x y z : V L k W) : Fin 6 → V L k W := ![x, y, z, part x, part y, part z]

def T3 (f : ℕ → ℤ) (m : Fin L → ℕ) : ℤ :=
  ∑ w : Fin 6 → V L k W, hh f w * (ι (rho m (w 0) (w 3)) * ι (rho m (w 1) (w 4)) * ι (rho m (w 2) (w 5)))

theorem vec_eq_iff (w : Fin 6 → V L k W) (x y z : V L k W) :
    w = vec x y z ↔ w 0 = x ∧ w 1 = y ∧ w 2 = z ∧ w 3 = part x ∧ w 4 = part y ∧ w 5 = part z := by
  constructor
  · rintro rfl; simp [vec]
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩; funext i; fin_cases i <;> simp [vec, *]

theorem T3_eq (f : ℕ → ℤ) (m : Fin L → ℕ) :
    T3 (k := k) (W := W) f m = ∑ t : V L k W × V L k W × V L k W,
      ι (cov m t.1) * ι (cov m t.2.1) * ι (cov m t.2.2) * hh f (vec t.1 t.2.1 t.2.2) := by
  unfold T3
  have : ∀ w : Fin 6 → V L k W, hh f w * (ι (rho m (w 0) (w 3)) * ι (rho m (w 1) (w 4)) *
      ι (rho m (w 2) (w 5))) = ∑ t : V L k W × V L k W × V L k W, ι (decide (w = vec t.1 t.2.1 t.2.2)) *
        (ι (cov m t.1) * ι (cov m t.2.1) * ι (cov m t.2.2) * hh f (vec t.1 t.2.1 t.2.2)) := by
    intro w
    rw [Finset.sum_eq_single (w 0, w 1, w 2)]
    · simp only [rho, ι_and, vec_eq_iff]
      by_cases h3 : w 3 = part (w 0) <;> by_cases h4 : w 4 = part (w 1) <;>
        by_cases h5 : w 5 = part (w 2) <;> simp [h3, h4, h5, ι]
      have : w = vec (w 0) (w 1) (w 2) := (vec_eq_iff _ _ _ _).mpr ⟨rfl, rfl, rfl, h3, h4, h5⟩
      rw [← this]
    · rintro ⟨x, y, z⟩ _ hne
      have : ¬ (w = vec x y z) := by
        rw [vec_eq_iff]; rintro ⟨h0, h1, h2, -⟩; exact hne (by rw [h0, h1, h2])
      simp [this, ι]
    · simp
  simp only [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_eq_single (vec t.1 t.2.1 t.2.2)]
  · simp [ι]
  · intro w _ hw; simp [hw, ι]
  · simp

theorem inj_vec {x y z : V L k W} (px : part x ≠ x) (py : part y ≠ y) (pz : part z ≠ z) :
    Function.Injective (vec x y z) ↔ (av x y = true ∧ av x z = true ∧ av y z = true) := by
  have pinj : ∀ a b : V L k W, part a = part b → a = b := fun a b h => by
    rw [← part_part a, h, part_part]
  have pflip : ∀ a b : V L k W, a = part b → b = part a := fun a b h => by rw [h, part_part]
  constructor
  · intro hi
    refine ⟨?_, ?_, ?_⟩ <;> simp only [av, Bool.and_eq_true, decide_eq_true_eq] <;> refine ⟨?_, ?_⟩
    · intro h; have := hi (show vec x y z 1 = vec x y z 0 by simp [vec, h]); simp at this
    · intro h; have := hi (show vec x y z 1 = vec x y z 3 by simp [vec, h]); simp at this
    · intro h; have := hi (show vec x y z 2 = vec x y z 0 by simp [vec, h]); simp at this
    · intro h; have := hi (show vec x y z 2 = vec x y z 3 by simp [vec, h]); simp at this
    · intro h; have := hi (show vec x y z 2 = vec x y z 1 by simp [vec, h]); simp at this
    · intro h; have := hi (show vec x y z 2 = vec x y z 4 by simp [vec, h]); simp at this
  · rintro ⟨h1, h2, h3⟩
    simp only [av, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
    have d01 : x ≠ y := Ne.symm h1.1
    have d02 : x ≠ z := Ne.symm h2.1
    have d12 : y ≠ z := Ne.symm h3.1
    have d03 : x ≠ part x := Ne.symm px
    have d14 : y ≠ part y := Ne.symm py
    have d25 : z ≠ part z := Ne.symm pz
    have d13 : y ≠ part x := h1.2
    have d23 : z ≠ part x := h2.2
    have d24 : z ≠ part y := h3.2
    have d04 : x ≠ part y := fun h => d13 (pflip _ _ h)
    have d05 : x ≠ part z := fun h => d23 (pflip _ _ h)
    have d15 : y ≠ part z := fun h => d24 (pflip _ _ h)
    have d34 : part x ≠ part y := fun h => d01 (pinj _ _ h)
    have d35 : part x ≠ part z := fun h => d02 (pinj _ _ h)
    have d45 : part y ≠ part z := fun h => d12 (pinj _ _ h)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [vec] at hij ⊢ <;>
      first
      | exact absurd hij (by assumption)
      | exact absurd hij.symm (by assumption)

theorem f_decomp (f : ℕ → ℤ) (e1 e2 e3 : Bool) (t12 : e1 = true → e3 = true → e2 = true)
    (t13 : e1 = true → e2 = true → e3 = true) (t23 : e2 = true → e3 = true → e1 = true) :
    f ((if e1 = true then 0 else 1) + (if e2 = true then 0 else 1) + (if e3 = true then 0 else 1)) =
      f 3 + (f 2 - f 3) * (ι e1 + ι e2 + ι e3) + (f 0 - 3 * f 2 + 2 * f 3) * (ι e1 * ι e3) := by
  cases e1 <;> cases e2 <;> cases e3 <;> simp_all [ι] <;> ring

def Ac (m : Fin L → ℕ) (x y z : V L k W) : ℤ :=
  ι (cov m x) * ι (cov m y) * ι (cov m z) * (ι (av x y) * ι (av x z) * ι (av y z))

theorem hh_vec (f : ℕ → ℤ) (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) (x y z : V L k W) :
    ι (cov m x) * ι (cov m y) * ι (cov m z) * hh f (vec x y z) =
      Ac m x y z * (f 3 + (f 2 - f 3) * (ι (sameB x y) + ι (sameB y z) + ι (sameB x z)) +
        (f 0 - 3 * f 2 + 2 * f 3) * (ι (sameB x y) * ι (sameB x z))) := by
  unfold Ac
  by_cases cx : cov m x = true
  · by_cases cy : cov m y = true
    · by_cases cz : cov m z = true
      · obtain ⟨_, sx, px⟩ := cov_part hm cx
        obtain ⟨_, sy, py⟩ := cov_part hm cy
        obtain ⟨_, sz, pz⟩ := cov_part hm cz
        have hr : rr (vec x y z) = (if sameB x y = true then 0 else 1) +
            (if sameB y z = true then 0 else 1) + (if sameB x z = true then 0 else 1) := by
          simp [rr, vec, sx, sy, sz]
          by_cases e1 : sameB x y = true <;> by_cases e2 : sameB y z = true <;>
            by_cases e3 : sameB x z = true <;> simp [e1, e2, e3]
        have fd := f_decomp f (sameB x y) (sameB y z) (sameB x z)
          (fun h1 h3 => by rw [sameB_symm] at h1; exact sameB_trans h1 h3)
          (fun h1 h2 => sameB_trans h1 h2)
          (fun h2 h3 => sameB_trans h3 (by rw [sameB_symm]; exact h2))
        unfold hh
        rw [hr, fd]
        by_cases hi : Function.Injective (vec x y z)
        · have := (inj_vec px py pz).mp hi
          simp [hi, cx, cy, cz, this.1, this.2.1, this.2.2, ι]
        · have : ¬ (av x y = true ∧ av x z = true ∧ av y z = true) := fun h => hi ((inj_vec px py pz).mpr h)
          simp only [hi, if_false, cx, cy, cz, ι, if_true, mul_zero]
          by_cases a1 : av x y = true <;> by_cases a2 : av x z = true <;> by_cases a3 : av y z = true <;>
            simp_all
      · simp at cz; simp [cz, ι]
    · simp at cy; simp [cy, ι]
  · simp at cx; simp [cx, ι]

theorem Ac_rot (m : Fin L → ℕ) (x y z : V L k W) : Ac m z x y = Ac m x y z := by
  unfold Ac; rw [av_symm z x, av_symm z y]; ring
theorem Ac_swap (m : Fin L → ℕ) (x y z : V L k W) : Ac m x z y = Ac m x y z := by
  unfold Ac; rw [av_symm z y]; ring

def rotE : (V L k W × V L k W × V L k W) ≃ (V L k W × V L k W × V L k W) :=
  ⟨fun t => (t.2.2, t.1, t.2.1), fun t => (t.2.1, t.2.2, t.1), fun _ => rfl, fun _ => rfl⟩
def swpE : (V L k W × V L k W × V L k W) ≃ (V L k W × V L k W × V L k W) :=
  ⟨fun t => (t.1, t.2.2, t.2.1), fun t => (t.1, t.2.2, t.2.1), fun _ => rfl, fun _ => rfl⟩

theorem N2_eq (m : Fin L → ℕ) :
    ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 * ι (sameB t.2.1 t.2.2) =
      ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 * ι (sameB t.1 t.2.1) := by
  rw [← Equiv.sum_comp rotE]
  apply Finset.sum_congr rfl; intro t _
  simp only [rotE, Equiv.coe_fn_mk]; rw [Ac_rot]

theorem N3_eq (m : Fin L → ℕ) :
    ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 * ι (sameB t.1 t.2.2) =
      ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 * ι (sameB t.1 t.2.1) := by
  rw [← Equiv.sum_comp swpE]
  apply Finset.sum_congr rfl; intro t _
  simp only [swpE, Equiv.coe_fn_mk]; rw [Ac_swap]

theorem T3_split (f : ℕ → ℤ) (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) :
    T3 (k := k) (W := W) f m =
      f 3 * ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 +
      (f 2 - f 3) * (3 * ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 * ι (sameB t.1 t.2.1)) +
      (f 0 - 3 * f 2 + 2 * f 3) * ∑ t : V L k W × V L k W × V L k W,
        Ac m t.1 t.2.1 t.2.2 * (ι (sameB t.1 t.2.1) * ι (sameB t.1 t.2.2)) := by
  rw [T3_eq]
  simp only [hh_vec f m hm]
  have e3 : (3 : ℤ) * ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 * ι (sameB t.1 t.2.1) =
      ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 * ι (sameB t.1 t.2.1) +
      ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 * ι (sameB t.2.1 t.2.2) +
      ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 * ι (sameB t.1 t.2.2) := by
    rw [N2_eq, N3_eq]; ring
  rw [e3]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t _; ring

theorem sum_triple (G : V L k W → V L k W → V L k W → ℤ) :
    ∑ t : V L k W × V L k W × V L k W, G t.1 t.2.1 t.2.2 = ∑ x, ∑ y, ∑ z, G x y z := by
  rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro x _; rw [Fintype.sum_prod_type]

theorem inner_z (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) (x y : V L k W) (F : V L k W → ℤ)
    (hF : cov m x = true → cov m y = true → av x y = true →
      ∑ z, F z * (ι (av x z) * ι (av y z)) = ∑ z, F z - 4)
    (hFc : ∀ z, F z = ι (cov m z) * F z) :
    ∑ z, Ac m x y z * F z = ι (cov m x) * ι (cov m y) * ι (av x y) * (∑ z, F z - 4) := by
  have : ∀ z, Ac m x y z * F z = (ι (cov m x) * ι (cov m y) * ι (av x y)) *
      (F z * (ι (av x z) * ι (av y z))) := by
    intro z; unfold Ac; conv_rhs => rw [hFc z]
    ring
  simp only [this, ← Finset.mul_sum]
  by_cases cx : cov m x = true
  · by_cases cy : cov m y = true
    · by_cases a : av x y = true
      · rw [hF cx cy a]
      · simp at a; simp [a, ι]
    · simp at cy; simp [cy, ι]
  · simp at cx; simp [cx, ι]

theorem inner_y (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) (x : V L k W) (F : V L k W → ℤ)
    (hF : cov m x = true → F x = 1 ∧ F (part x) = 1) :
    ∑ y, ι (cov m x) * ι (cov m y) * ι (av x y) * F y =
      ι (cov m x) * (∑ y, ι (cov m y) * F y - 2) := by
  by_cases cx : cov m x = true
  · have h := sum_av (fun y => ι (cov m y) * F y) x (part_ne_cov hm cx)
    have hc := (cov_part hm cx).1
    obtain ⟨h1, h2⟩ := hF cx
    have e : ∀ y, ι (cov m x) * ι (cov m y) * ι (av x y) * F y = ι (cov m y) * F y * ι (av x y) := by
      intro y; rw [cx]; simp [ι]
    simp only [e]; rw [h, cx, hc, h1, h2]; simp [ι]; ring
  · simp at cx; simp [cx, ι]

theorem N0_val (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) :
    ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 =
      2 * (∑ b, (m b : ℤ)) * (2 * (∑ b, (m b : ℤ)) - 2) * (2 * (∑ b, (m b : ℤ)) - 4) := by
  rw [sum_triple]
  have hz : ∀ x y : V L k W, ∑ z, Ac m x y z = ι (cov m x) * ι (cov m y) * ι (av x y) *
      (2 * (∑ b, (m b : ℤ)) - 4) := by
    intro x y
    have := inner_z m hm x y (fun z => ι (cov m z)) (by
      intro cx cy a
      rw [sum_av2 _ x y (part_ne_cov hm cx) (part_ne_cov hm cy) a]
      rw [cx, cy, (cov_part hm cx).1, (cov_part hm cy).1]; simp [ι]; ring)
      (fun z => by simp [ι])
    rw [show ∑ z, Ac m x y z = ∑ z, Ac m x y z * ι (cov m z) by
      apply Finset.sum_congr rfl; intro z _; unfold Ac; cases cov m z <;> simp [ι], this, count_cov m hm]
  simp only [hz]
  have hy : ∀ x : V L k W, ∑ y, ι (cov m x) * ι (cov m y) * ι (av x y) * (2 * (∑ b, (m b : ℤ)) - 4) =
      ι (cov m x) * ((2 * (∑ b, (m b : ℤ)) - 2) * (2 * (∑ b, (m b : ℤ)) - 4)) := by
    intro x
    rw [← Finset.sum_mul]
    have := inner_y m hm x (fun _ => 1) (fun _ => ⟨rfl, rfl⟩)
    simp only [mul_one] at this; rw [this, count_cov m hm]; ring
  simp only [hy, ← Finset.sum_mul, count_cov m hm]; ring

theorem N1_val (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) :
    ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 * ι (sameB t.1 t.2.1) =
      ∑ b, 2 * (m b : ℤ) * ((2 * m b - 2) * (2 * (∑ c, (m c : ℤ)) - 4)) := by
  rw [sum_triple (fun x y z => Ac m x y z * ι (sameB x y))]
  have hz : ∀ x y : V L k W, ∑ z, Ac m x y z * ι (sameB x y) = ι (cov m x) * ι (cov m y) * ι (av x y) *
      ι (sameB x y) * (2 * (∑ b, (m b : ℤ)) - 4) := by
    intro x y
    have := inner_z m hm x y (fun z => ι (cov m z)) (by
      intro cx cy a
      rw [sum_av2 _ x y (part_ne_cov hm cx) (part_ne_cov hm cy) a]
      rw [cx, cy, (cov_part hm cx).1, (cov_part hm cy).1]; simp [ι]; ring)
      (fun z => by simp [ι])
    rw [← Finset.sum_mul, show ∑ z, Ac m x y z = ∑ z, Ac m x y z * ι (cov m z) by
      apply Finset.sum_congr rfl; intro z _; unfold Ac; cases cov m z <;> simp [ι], this, count_cov m hm]
    ring
  simp only [hz]
  have hy : ∀ x : V L k W, ∑ y, ι (cov m x) * ι (cov m y) * ι (av x y) * ι (sameB x y) *
      (2 * (∑ b, (m b : ℤ)) - 4) = ι (cov m x) * ((2 * mb m x - 2) * (2 * (∑ b, (m b : ℤ)) - 4)) := by
    intro x
    rw [← Finset.sum_mul]
    have := inner_y m hm x (fun y => ι (sameB x y)) (fun cx => by
      simp [ι, sameB_refl_cov cx, (cov_part hm cx).2.1])
    rw [this]
    by_cases cx : cov m x = true
    · rw [sum_cov_same' m hm cx]; ring
    · simp at cx; simp [cx, ι]
  simp only [hy]
  apply sum_cov_blk m hm; intro b j; simp [mb]

theorem N13_val (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) :
    ∑ t : V L k W × V L k W × V L k W, Ac m t.1 t.2.1 t.2.2 * (ι (sameB t.1 t.2.1) * ι (sameB t.1 t.2.2)) =
      ∑ b, 2 * (m b : ℤ) * ((2 * m b - 2) * (2 * m b - 4)) := by
  rw [sum_triple (fun x y z => Ac m x y z * (ι (sameB x y) * ι (sameB x z)))]
  have hz : ∀ x y : V L k W, ∑ z, Ac m x y z * (ι (sameB x y) * ι (sameB x z)) =
      ι (cov m x) * ι (cov m y) * ι (av x y) * ι (sameB x y) * (2 * mb m x - 4) := by
    intro x y
    by_cases sxy : sameB x y = true
    · have := inner_z m hm x y (fun z => ι (cov m z) * ι (sameB x z)) (by
        intro cx cy a
        rw [sum_av2 _ x y (part_ne_cov hm cx) (part_ne_cov hm cy) a]
        have s1 := sameB_refl_cov cx
        have s2 := (cov_part hm cx).2.1
        have s3 : sameB x (part y) = true := sameB_trans sxy (cov_part hm cy).2.1
        rw [cx, cy, (cov_part hm cx).1, (cov_part hm cy).1, s1, s2, s3, sxy]; simp [ι]; ring)
        (fun z => by cases cov m z <;> simp [ι])
      rw [show ∑ z, Ac m x y z * (ι (sameB x y) * ι (sameB x z)) =
          ∑ z, Ac m x y z * (ι (cov m z) * ι (sameB x z)) by
        apply Finset.sum_congr rfl; intro z _; unfold Ac; rw [sxy]; cases cov m z <;> simp [ι], this]
      by_cases cx : cov m x = true
      · rw [sum_cov_same' m hm cx, sxy]; simp [ι]
      · simp at cx; simp [cx, ι]
    · simp at sxy; simp [sxy, ι]
  simp only [hz]
  have hy : ∀ x : V L k W, ∑ y, ι (cov m x) * ι (cov m y) * ι (av x y) * ι (sameB x y) *
      (2 * mb m x - 4) = ι (cov m x) * ((2 * mb m x - 2) * (2 * mb m x - 4)) := by
    intro x
    rw [← Finset.sum_mul]
    have := inner_y m hm x (fun y => ι (sameB x y)) (fun cx => by
      simp [ι, sameB_refl_cov cx, (cov_part hm cx).2.1])
    rw [this]
    by_cases cx : cov m x = true
    · rw [sum_cov_same' m hm cx]; ring
    · simp at cx; simp [cx, ι]
  simp only [hy]
  apply sum_cov_blk m hm; intro b j; simp [mb]

def IOb (m : Fin L → ℕ) (w : Fin 6 → V L k W) : Bool :=
  !(rho m (w 0) (w 1) || rho m (w 1) (w 2) || rho m (w 0) (w 2) || rho m (w 0) (w 3) ||
    rho m (w 1) (w 4) || rho m (w 2) (w 5))

theorem io_expand (b0 b1 b2 b3 b4 b5 : Bool)
    (c01 : (b0 && b1) = false) (c02 : (b0 && b2) = false) (c03 : (b0 && b3) = false)
    (c04 : (b0 && b4) = false) (c12 : (b1 && b2) = false) (c14 : (b1 && b4) = false)
    (c15 : (b1 && b5) = false) (c23 : (b2 && b3) = false) (c25 : (b2 && b5) = false) :
    ι (!(b0 || b1 || b2 || b3 || b4 || b5)) =
      1 - (ι b0 + ι b1 + ι b2 + ι b3 + ι b4 + ι b5) +
      (ι b0 * ι b5 + ι b1 * ι b3 + ι b2 * ι b4 + ι b3 * ι b4 + ι b3 * ι b5 + ι b4 * ι b5) -
      ι b3 * ι b4 * ι b5 := by
  revert c01 c02 c03 c04 c12 c14 c15 c23 c25
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem rho_match {m : Fin L → ℕ} (hm : ∀ b, 2 * m b ≤ k) {p q p' q' : V L k W}
    (h : rho m p q = true) (h' : rho m p' q' = true) :
    (p' = p → q' = q) ∧ (p' = q → q' = p) ∧ (q' = p → p' = q) ∧ (q' = q → p' = p) := by
  simp only [rho, Bool.and_eq_true, decide_eq_true_eq] at h h'
  obtain ⟨-, rfl⟩ := h; obtain ⟨-, rfl⟩ := h'
  refine ⟨fun e => by rw [e], fun e => by rw [e, part_part], fun e => ?_, fun e => ?_⟩
  · rw [← part_part p', e]
  · rw [← part_part p', e, part_part]

theorem adj_false {m : Fin L → ℕ} (hm : ∀ b, 2 * m b ≤ k) {w : Fin 6 → V L k W}
    (hw : Function.Injective w) {i j i' j' : Fin 6}
    (hshare : (i' = i ∧ j' ≠ j) ∨ (i' = j ∧ j' ≠ i) ∨ (j' = i ∧ i' ≠ j) ∨ (j' = j ∧ i' ≠ i)) :
    (rho m (w i) (w j) && rho m (w i') (w j')) = false := by
  by_contra hc
  simp only [Bool.not_eq_false, Bool.and_eq_true] at hc
  obtain ⟨a1, a2, a3, a4⟩ := rho_match hm hc.1 hc.2
  rcases hshare with ⟨e, n⟩ | ⟨e, n⟩ | ⟨e, n⟩ | ⟨e, n⟩
  · exact n (hw (a1 (by rw [e])))
  · exact n (hw (a2 (by rw [e])))
  · exact n (hw (a3 (by rw [e])))
  · exact n (hw (a4 (by rw [e])))

theorem hh_io (f : ℕ → ℤ) (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) (w : Fin 6 → V L k W) :
    hh f w * ι (IOb m w) = hh f w - (hh f w * ι (rho m (w 0) (w 1)) + hh f w * ι (rho m (w 1) (w 2)) +
      hh f w * ι (rho m (w 0) (w 2)) + hh f w * ι (rho m (w 0) (w 3)) + hh f w * ι (rho m (w 1) (w 4)) +
      hh f w * ι (rho m (w 2) (w 5))) +
      (hh f w * (ι (rho m (w 0) (w 1)) * ι (rho m (w 2) (w 5))) +
       hh f w * (ι (rho m (w 1) (w 2)) * ι (rho m (w 0) (w 3))) +
       hh f w * (ι (rho m (w 0) (w 2)) * ι (rho m (w 1) (w 4))) +
       hh f w * (ι (rho m (w 0) (w 3)) * ι (rho m (w 1) (w 4))) +
       hh f w * (ι (rho m (w 0) (w 3)) * ι (rho m (w 2) (w 5))) +
       hh f w * (ι (rho m (w 1) (w 4)) * ι (rho m (w 2) (w 5)))) -
      hh f w * (ι (rho m (w 0) (w 3)) * ι (rho m (w 1) (w 4)) * ι (rho m (w 2) (w 5))) := by
  by_cases hw : Function.Injective w
  · unfold IOb
    rw [io_expand _ _ _ _ _ _
      (adj_false hm hw (by decide)) (adj_false hm hw (by decide)) (adj_false hm hw (by decide))
      (adj_false hm hw (by decide)) (adj_false hm hw (by decide)) (adj_false hm hw (by decide))
      (adj_false hm hw (by decide)) (adj_false hm hw (by decide)) (adj_false hm hw (by decide))]
    ring
  · have : hh f w = 0 := by unfold hh; simp [hw]
    rw [this]; ring

def SS (f : ℕ → ℤ) (m : Fin L → ℕ) : ℤ := ∑ w : Fin 6 → V L k W, hh f w * ι (IOb m w)

theorem SS_eq (f : ℕ → ℤ) (m : Fin L → ℕ) (hm : ∀ b, 2 * m b ≤ k) :
    SS (k := k) (W := W) f m = ∑ w : Fin 6 → V L k W, hh f w -
      (T1 (k := k) (W := W) f m 0 1 + T1 (k := k) (W := W) f m 1 2 + T1 (k := k) (W := W) f m 0 2 +
       T1 (k := k) (W := W) f m 0 3 + T1 (k := k) (W := W) f m 1 4 + T1 (k := k) (W := W) f m 2 5) +
      (T2 (k := k) (W := W) f m 0 1 2 5 + T2 (k := k) (W := W) f m 1 2 0 3 +
       T2 (k := k) (W := W) f m 0 2 1 4 + T2 (k := k) (W := W) f m 0 3 1 4 +
       T2 (k := k) (W := W) f m 0 3 2 5 + T2 (k := k) (W := W) f m 1 4 2 5) -
      T3 (k := k) (W := W) f m := by
  unfold SS T1 T2 T3
  simp only [hh_io f m hm, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem core (f : ℕ → ℤ) (my mn : Fin L → ℕ) (hy : ∀ b, 2 * my b ≤ k) (hn : ∀ b, 2 * mn b ≤ k)
    (hs1 : ∑ b, (my b : ℤ) = ∑ b, (mn b : ℤ)) (hs2 : ∑ b, (my b : ℤ) ^ 2 = ∑ b, (mn b : ℤ) ^ 2)
    (hs3 : ∑ b, (my b : ℤ) * (my b - 1) * (my b - 2) + 12 = ∑ b, (mn b : ℤ) * (mn b - 1) * (mn b - 2)) :
    SS (k := k) (W := W) f my - SS (k := k) (W := W) f mn = 96 * f 0 - 288 * f 2 + 192 * f 3 := by
  rw [SS_eq f my hy, SS_eq f mn hn]
  rw [T1_same f my mn hy hn hs1 0 1, T1_same f my mn hy hn hs1 1 2, T1_same f my mn hy hn hs1 0 2,
    T1_same f my mn hy hn hs1 0 3, T1_same f my mn hy hn hs1 1 4, T1_same f my mn hy hn hs1 2 5]
  rw [T2_same f my mn hy hn hs1 hs2 (a := 0) (b := 1) (c := 2) (d := 5) (by decide) (by decide),
    T2_same f my mn hy hn hs1 hs2 (a := 1) (b := 2) (c := 0) (d := 3) (by decide) (by decide),
    T2_same f my mn hy hn hs1 hs2 (a := 0) (b := 2) (c := 1) (d := 4) (by decide) (by decide),
    T2_same f my mn hy hn hs1 hs2 (a := 0) (b := 3) (c := 1) (d := 4) (by decide) (by decide),
    T2_same f my mn hy hn hs1 hs2 (a := 0) (b := 3) (c := 2) (d := 5) (by decide) (by decide),
    T2_same f my mn hy hn hs1 hs2 (a := 1) (b := 4) (c := 2) (d := 5) (by decide) (by decide)]
  rw [T3_split f my hy, T3_split f mn hn, N0_val my hy, N0_val mn hn, N1_val my hy, N1_val mn hn,
    N13_val my hy, N13_val mn hn]
  have h1 : ∀ m : Fin L → ℕ, ∑ b, 2 * (m b : ℤ) * ((2 * m b - 2) * (2 * (∑ c, (m c : ℤ)) - 4)) =
      (2 * (∑ c, (m c : ℤ)) - 4) * (4 * ∑ b, (m b : ℤ) ^ 2 - 4 * ∑ b, (m b : ℤ)) := by
    intro m
    have e : ∀ b, 2 * (m b : ℤ) * ((2 * m b - 2) * (2 * (∑ c, (m c : ℤ)) - 4)) =
        ((2 * (∑ c, (m c : ℤ)) - 4) * 4) * (m b : ℤ) ^ 2 - ((2 * (∑ c, (m c : ℤ)) - 4) * 4) * (m b : ℤ) :=
      fun b => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have h2 : ∀ m : Fin L → ℕ, ∑ b, 2 * (m b : ℤ) * ((2 * m b - 2) * (2 * m b - 4)) =
      8 * ∑ b, (m b : ℤ) * (m b - 1) * (m b - 2) := by
    intro m; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
  rw [h1, h1, h2, h2, hs1, hs2, ← hs3]
  ring

end L319

namespace L319P

open Finset

theorem count_sub {α : Type*} [DecidableEq α] :
    ∀ (B : List α), B.Nodup → ∀ (R : Finset α), (∀ e ∈ R, e ∈ B) → ∀ s : ℕ,
    ((B.sublists').filter (fun T => T.length == s && decide (∀ e ∈ R, e ∈ T))).length =
      if R.card ≤ s then (B.length - R.card).choose (s - R.card) else 0
  | [], _, R, hR, s => by
    have : R = ∅ := by
      ext e; simp only [Finset.notMem_empty, iff_false]; intro he; simpa using hR e he
    subst this
    rcases s with _ | s <;> simp
  | a :: B, hB, R, hR, s => by
    have ha : a ∉ B := (List.nodup_cons.mp hB).1
    have hB' : B.Nodup := (List.nodup_cons.mp hB).2
    rw [List.sublists'_cons, List.filter_append, List.length_append, List.filter_map,
      List.length_map]
    have cardle : ∀ R' : Finset α, (∀ e ∈ R', e ∈ B) → R'.card ≤ B.length := by
      intro R' h
      calc R'.card ≤ B.toFinset.card := Finset.card_le_card (fun e he => by simpa using h e he)
        _ ≤ B.length := List.toFinset_card_le B
    by_cases haR : a ∈ R
    · have p1 : (B.sublists'.filter (fun T => T.length == s && decide (∀ e ∈ R, e ∈ T))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro T hT
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and]
        intro _ hall
        exact ha ((List.mem_sublists'.mp hT).subset (hall a haR))
      rw [p1, zero_add]
      have hR' : ∀ e ∈ R.erase a, e ∈ B := by
        intro e he
        have := hR e (Finset.mem_of_mem_erase he)
        rcases List.mem_cons.mp this with h | h
        · exact absurd h (Finset.ne_of_mem_erase he)
        · exact h
      have hcard : R.card = (R.erase a).card + 1 := (Finset.card_erase_add_one haR).symm
      rcases s with _ | s
      · have : List.filter ((fun T => T.length == 0 && decide (∀ e ∈ R, e ∈ T)) ∘ List.cons a)
            B.sublists' = [] := List.filter_eq_nil_iff.mpr (by intro T _; simp)
        rw [this]; simp [hcard]
      · have eq : List.filter ((fun T => T.length == s + 1 && decide (∀ e ∈ R, e ∈ T)) ∘ List.cons a)
            B.sublists' = List.filter (fun T => T.length == s && decide (∀ e ∈ R.erase a, e ∈ T))
            B.sublists' := by
          apply List.filter_congr
          intro T _
          simp only [Function.comp_apply, List.length_cons, List.mem_cons]
          have : (T.length + 1 == s + 1) = (T.length == s) := by simp
          rw [this]
          congr 1
          simp only [decide_eq_decide]
          constructor
          · intro h e he
            rcases h e (Finset.mem_of_mem_erase he) with h | h
            · exact absurd h (Finset.ne_of_mem_erase he)
            · exact h
          · intro h e he
            by_cases hea : e = a
            · exact Or.inl hea
            · exact Or.inr (h e (Finset.mem_erase.mpr ⟨hea, he⟩))
        rw [eq, count_sub B hB' (R.erase a) hR' s, hcard]
        simp only [List.length_cons, Nat.add_le_add_iff_right]
        split_ifs <;> simp [Nat.add_sub_add_right]
    · have hR' : ∀ e ∈ R, e ∈ B := by
        intro e he
        rcases List.mem_cons.mp (hR e he) with h | h
        · exact absurd (h ▸ he) haR
        · exact h
      have c1 := count_sub B hB' R hR' s
      rw [c1]
      have hc := cardle R hR'
      rcases s with _ | s
      · have : List.filter ((fun T => T.length == 0 && decide (∀ e ∈ R, e ∈ T)) ∘ List.cons a)
            B.sublists' = [] := List.filter_eq_nil_iff.mpr (by intro T _; simp)
        rw [this]; simp
      · have eq : List.filter ((fun T => T.length == s + 1 && decide (∀ e ∈ R, e ∈ T)) ∘ List.cons a)
            B.sublists' = List.filter (fun T => T.length == s && decide (∀ e ∈ R, e ∈ T))
            B.sublists' := by
          apply List.filter_congr
          intro T _
          simp only [Function.comp_apply, List.length_cons, List.mem_cons]
          have : (T.length + 1 == s + 1) = (T.length == s) := by simp
          rw [this]
          congr 1
          simp only [decide_eq_decide]
          constructor
          · intro h e he
            rcases h e he with h | h
            · exact absurd (h ▸ he) haR
            · exact h
          · intro h e he; exact Or.inr (h e he)
        rw [eq, count_sub B hB' R hR' s]
        simp only [List.length_cons]
        by_cases h1 : R.card ≤ s
        · rw [if_pos (by omega), if_pos h1, if_pos (by omega)]
          rw [show B.length + 1 - R.card = (B.length - R.card) + 1 by omega,
            show s + 1 - R.card = (s - R.card) + 1 by omega, Nat.choose_succ_succ]
          ring
        · by_cases h2 : R.card = s + 1
          · rw [if_pos (by omega), if_neg h1, if_pos (by omega), h2]; simp
          · rw [if_neg (by omega), if_neg h1, if_neg (by omega)]

end L319P

namespace L319S

def pairsL (v : ℕ) : List (ℕ × ℕ) :=
  (List.range v).flatMap (fun i => ((List.range v).filter (fun j => i < j)).map (fun j => (i,j)))
def internalB (L k : ℕ) (e : ℕ × ℕ) : Bool := e.2 < L*k && e.1/k == e.2/k
def bgL (v L k : ℕ) : List (ℕ × ℕ) := (pairsL v).filter (fun e => !internalB L k e)
def subsetsL (es : List (ℕ × ℕ)) : List (List (ℕ × ℕ)) :=
  es.foldr (fun e acc => acc ++ acc.map (fun rest => e :: rest)) [[]]
def slicesL (v L k s : ℕ) := (subsetsL (bgL v L k)).filter (fun a => a.length == s)
def fixedC (v L k s j : ℕ) : ℕ := ((subsetsL ((bgL v L k).drop j)).filter (fun a => a.length + j == s)).length
def tuplesL (v : ℕ) : List (List ℕ) := (List.range 6).foldr
    (fun _ acc => (List.range v).flatMap (fun i => acc.map (fun rest => i :: rest))) [[]]
def presentB (L k : ℕ) (marks : List ℕ) (sampled : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  let x := min i j
  let y := max i j
  if internalB L k (x,y) then
    !(y == x+1 && (x % k) % 2 == 0 && (x % k)/2 < marks.getD (x/k) 0)
  else sampled.contains (x,y)
def motifB (L k : ℕ) (marks : List ℕ) (sampled : List (ℕ × ℕ)) (u : List ℕ) : Bool :=
  let x := u.getD 0 0
  let y := u.getD 1 0
  let z := u.getD 2 0
  u.eraseDups.length == 6 && x < y && y < z &&
  presentB L k marks sampled x y && presentB L k marks sampled y z && presentB L k marks sampled x z &&
  presentB L k marks sampled x (u.getD 3 0) && presentB L k marks sampled y (u.getD 4 0) &&
  presentB L k marks sampled z (u.getD 5 0)
def totalC (v L k s : ℕ) (marks : List ℕ) : ℕ :=
  ((slicesL v L k s).map (fun sampled => ((tuplesL v).filter (motifB L k marks sampled)).length)).sum

open Finset

theorem subsetsL_eq (es : List (ℕ × ℕ)) : subsetsL es = es.sublists' := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [subsetsL, List.foldr_cons] at ih ⊢; rw [ih, List.sublists'_cons]

theorem len_filter_eq {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map (fun a => if p a then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih] <;> omega

theorem list_sum_swap {α β : Type*} (l1 : List α) (l2 : List β) (g : α → β → ℕ) :
    (l1.map (fun a => (l2.map (g a)).sum)).sum = (l2.map (fun b => (l1.map (fun a => g a b)).sum)).sum := by
  induction l1 with
  | nil => simp
  | cons a l1 ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

theorem list_range_sum (v : ℕ) (f : ℕ → ℕ) : ((List.range v).map f).sum = ∑ i : Fin v, f i := by
  rw [Fin.sum_univ_eq_sum_range f v]
  induction v with
  | zero => rfl
  | succ v ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sum_flatMap' {α β : Type*} (l : List α) (g : α → List β) (G : β → ℕ) :
    ((l.flatMap g).map G).sum = (l.map (fun i => ((g i).map G).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

def stepL (v : ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  (List.range v).flatMap (fun i => acc.map (fun rest => i :: rest))

def tupR (v : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => stepL v (tupR v n)

theorem tuplesL_eq (v : ℕ) : tuplesL v = tupR v 6 := rfl

theorem sum_tupR (v : ℕ) : ∀ (n : ℕ) (G : List ℕ → ℕ),
    ((tupR v n).map G).sum = ∑ w : Fin n → Fin v, G (List.ofFn (fun i => (w i : ℕ)))
  | 0, G => by simp [tupR]
  | n + 1, G => by
    simp only [tupR, stepL, sum_flatMap', List.map_map]
    have : ∀ i, ((tupR v n).map (G ∘ fun rest => i :: rest)).sum =
        ∑ w : Fin n → Fin v, G (i :: List.ofFn (fun j => (w j : ℕ))) := fun i => sum_tupR v n _
    simp only [this]
    rw [list_range_sum v (fun i => ∑ w : Fin n → Fin v, G (i :: List.ofFn (fun j => (w j : ℕ))))]
    rw [← Fintype.sum_prod_type', ← (Fin.consEquiv (fun _ : Fin (n+1) => Fin v)).sum_comp]
    apply Fintype.sum_congr; rintro ⟨i, w⟩
    simp [Fin.consEquiv, List.ofFn_succ]

theorem pairsL_nodup (v : ℕ) : (pairsL v).Nodup := by
  unfold pairsL
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · exact (List.nodup_range.filter _).map (fun a b h => by simpa using h)
  · refine List.pairwise_lt_range.imp ?_
    intro a b hab e h1 h2
    simp only [List.mem_map, List.mem_filter] at h1 h2
    obtain ⟨j, -, rfl⟩ := h1; obtain ⟨j', -, h⟩ := h2
    simp only [Prod.mk.injEq] at h; omega

theorem mem_pairsL (v : ℕ) (e : ℕ × ℕ) : e ∈ pairsL v ↔ e.1 < v ∧ e.2 < v ∧ e.1 < e.2 := by
  rcases e with ⟨a, b⟩
  simp only [pairsL, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩; exact ⟨hi, hj, hij⟩
  · rintro ⟨ha, hb, hab⟩; exact ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩

theorem bgL_nodup (v L k : ℕ) : (bgL v L k).Nodup := (pairsL_nodup v).filter _

theorem eraseDups_len : ∀ (n : ℕ) (l : List ℕ), l.length = n →
    l.eraseDups.length ≤ l.length ∧ (l.eraseDups.length = l.length ↔ l.Nodup)
  | _, [], _ => by simp
  | n, a :: as, h => by
    rw [List.eraseDups_cons]
    have hlt : (as.filter (fun b => !b == a)).length < n := by
      have := List.length_filter_le (fun b => !b == a) as; simp at h; omega
    obtain ⟨ih1, ih2⟩ := eraseDups_len _ (as.filter (fun b => !b == a)) rfl
    have hf := List.length_filter_le (fun b => !b == a) as
    simp only [List.length_cons]
    refine ⟨by omega, ?_⟩
    constructor
    · intro he
      have h1 : (as.filter (fun b => !b == a)).length = as.length := by omega
      have h2 : as.filter (fun b => !b == a) = as := List.filter_eq_self.mpr (by
        intro b hb
        have := (List.length_filter_eq_length_iff).mp h1 b hb
        exact this)
      have h3 := ih2.mp (by omega)
      rw [h2] at h3
      have ha : a ∉ as := by
        intro hm
        have hm' : a ∈ as.filter (fun b => !b == a) := by rw [h2]; exact hm
        have := (List.mem_filter.mp hm').2
        simp at this
      exact List.nodup_cons.mpr ⟨ha, h3⟩
    · intro hn
      have ha := (List.nodup_cons.mp hn).1
      have h2 : as.filter (fun b => !b == a) = as := List.filter_eq_self.mpr (by
        intro b hb; simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
        intro hba; exact ha (hba ▸ hb))
      have e := ih2.mpr (by rw [h2]; exact (List.nodup_cons.mp hn).2)
      rw [e, h2]

theorem eraseDups_six (x : Fin 6 → ℕ) :
    ((List.ofFn x).eraseDups.length == 6) = decide (Function.Injective x) := by
  have := (eraseDups_len 6 (List.ofFn x) (by simp)).2
  simp only [List.length_ofFn] at this
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
  rw [this, List.nodup_ofFn]

def intN (L k i j : ℕ) : Bool := internalB L k (min i j, max i j)
def remN (k : ℕ) (marks : List ℕ) (i j : ℕ) : Bool :=
  (max i j == min i j + 1 && (min i j % k) % 2 == 0 && (min i j % k) / 2 < marks.getD (min i j / k) 0)
def rhoN (L k : ℕ) (marks : List ℕ) (i j : ℕ) : Bool := intN L k i j && remN k marks i j

theorem present_split (L k : ℕ) (marks : List ℕ) (T : List (ℕ × ℕ)) (i j : ℕ) :
    presentB L k marks T i j = ((!rhoN L k marks i j) && (intN L k i j || T.contains (min i j, max i j))) := by
  unfold presentB rhoN intN remN
  cases h : internalB L k (min i j, max i j) <;> simp [h]

def edgesN (x : Fin 6 → ℕ) : List (ℕ × ℕ) :=
  [(min (x 0) (x 1), max (x 0) (x 1)), (min (x 1) (x 2), max (x 1) (x 2)),
   (min (x 0) (x 2), max (x 0) (x 2)), (min (x 0) (x 3), max (x 0) (x 3)),
   (min (x 1) (x 4), max (x 1) (x 4)), (min (x 2) (x 5), max (x 2) (x 5))]

def IOn (L k : ℕ) (marks : List ℕ) (x : Fin 6 → ℕ) : Bool :=
  !(rhoN L k marks (x 0) (x 1) || rhoN L k marks (x 1) (x 2) || rhoN L k marks (x 0) (x 2) ||
    rhoN L k marks (x 0) (x 3) || rhoN L k marks (x 1) (x 4) || rhoN L k marks (x 2) (x 5))

def Rset (L k : ℕ) (x : Fin 6 → ℕ) : Finset (ℕ × ℕ) :=
  ((edgesN x).filter (fun e => !internalB L k e)).toFinset

def rN (L k : ℕ) (x : Fin 6 → ℕ) : ℕ :=
  (if intN L k (x 0) (x 1) then 0 else 1) + (if intN L k (x 1) (x 2) then 0 else 1) +
  (if intN L k (x 0) (x 2) then 0 else 1) + (if intN L k (x 0) (x 3) then 0 else 1) +
  (if intN L k (x 1) (x 4) then 0 else 1) + (if intN L k (x 2) (x 5) then 0 else 1)

theorem motif_iff (L k : ℕ) (marks : List ℕ) (T : List (ℕ × ℕ)) (x : Fin 6 → ℕ) :
    motifB L k marks T (List.ofFn x) = true ↔
      (Function.Injective x ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ IOn L k marks x = true) ∧
      (∀ e ∈ Rset L k x, e ∈ T) := by
  unfold motifB
  simp only [eraseDups_six]
  have g : ∀ i : Fin 6, (List.ofFn x).getD i 0 = x i := by
    intro i; fin_cases i <;> rfl
  simp only [show (List.ofFn x).getD 0 0 = x 0 from g 0, show (List.ofFn x).getD 1 0 = x 1 from g 1,
    show (List.ofFn x).getD 2 0 = x 2 from g 2, show (List.ofFn x).getD 3 0 = x 3 from g 3,
    show (List.ofFn x).getD 4 0 = x 4 from g 4, show (List.ofFn x).getD 5 0 = x 5 from g 5,
    present_split, IOn, Rset, edgesN, intN]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.or_eq_true, List.contains_iff_mem, List.mem_toFinset, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, Bool.not_eq_eq_eq_not, Bool.not_true, forall_eq_or_imp, forall_eq,
    and_imp]
  simp only [Bool.eq_false_iff, ne_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hi, h01⟩, h12⟩, r1, o1⟩, r2, o2⟩, r3, o3⟩, r4, o4⟩, r5, o5⟩, r6, o6⟩
    exact ⟨⟨hi, h01, h12, ⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩⟩, o1.resolve_left, o2.resolve_left,
      o3.resolve_left, o4.resolve_left, o5.resolve_left, o6.resolve_left⟩
  · rintro ⟨⟨hi, h01, h12, ⟨⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩⟩, m1, m2, m3, m4, m5, m6⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hi, h01⟩, h12⟩, r1, or_iff_not_imp_left.mpr m1⟩, r2, or_iff_not_imp_left.mpr m2⟩,
      r3, or_iff_not_imp_left.mpr m3⟩, r4, or_iff_not_imp_left.mpr m4⟩, r5, or_iff_not_imp_left.mpr m5⟩,
      r6, or_iff_not_imp_left.mpr m6⟩

theorem edges_nodup (x : Fin 6 → ℕ) (hx : Function.Injective x) : (edgesN x).Nodup := by
  have d : ∀ i j : Fin 6, i ≠ j → x i ≠ x j := fun i j h e => h (hx e)
  have d01 := d 0 1 (by decide); have d02 := d 0 2 (by decide); have d03 := d 0 3 (by decide)
  have d04 := d 0 4 (by decide); have d05 := d 0 5 (by decide); have d12 := d 1 2 (by decide)
  have d13 := d 1 3 (by decide); have d14 := d 1 4 (by decide); have d15 := d 1 5 (by decide)
  have d23 := d 2 3 (by decide); have d24 := d 2 4 (by decide); have d25 := d 2 5 (by decide)
  have d34 := d 3 4 (by decide); have d35 := d 3 5 (by decide); have d45 := d 4 5 (by decide)
  simp only [edgesN, List.nodup_cons, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
    List.nodup_nil, and_true, not_or]
  and_intros <;> first | omega | trivial

def cfN (B s r : ℕ) : ℕ := if r ≤ s then (B - r).choose (s - r) else 0

theorem per_w (v L k s : ℕ) (marks : List ℕ) (w : Fin 6 → Fin v) :
    ((slicesL v L k s).filter (fun T => motifB L k marks T (List.ofFn (fun i => (w i : ℕ))))).length =
      if (Function.Injective (fun i => (w i : ℕ)) ∧ (w 0 : ℕ) < w 1 ∧ (w 1 : ℕ) < w 2 ∧
        IOn L k marks (fun i => (w i : ℕ)) = true)
      then cfN (bgL v L k).length s (rN L k (fun i => (w i : ℕ))) else 0 := by
  set x : Fin 6 → ℕ := fun i => (w i : ℕ) with hxdef
  unfold slicesL
  rw [subsetsL_eq, List.filter_filter]
  split_ifs with hA
  · rw [List.filter_congr (q := fun T => T.length == s && decide (∀ e ∈ Rset L k x, e ∈ T))]
    · rw [L319P.count_sub _ (bgL_nodup v L k) (Rset L k x) ?_ s]
      · have hc : (Rset L k x).card = rN L k x := by
          unfold Rset
          rw [List.toFinset_card_of_nodup ((edges_nodup x hA.1).filter _), len_filter_eq]
          simp only [edgesN, rN, intN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have e : ∀ b : Bool, (if (!b) = true then 1 else 0 : ℕ) = if b = true then 0 else 1 := by decide
          simp only [e]; ring_nf; try rfl
        rw [hc]; rfl
      · intro e he
        simp only [Rset, List.mem_toFinset, List.mem_filter, Bool.not_eq_true'] at he
        obtain ⟨he, hint⟩ := he
        simp only [bgL, List.mem_filter, mem_pairsL, Bool.not_eq_true']
        refine ⟨?_, hint⟩
        have d : ∀ i j : Fin 6, i ≠ j → x i ≠ x j := fun i j h e => h (hA.1 e)
        have lt : ∀ i, x i < v := fun i => (w i).isLt
        simp only [edgesN, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;>
          (have := d _ _ (by decide : (0 : Fin 6) ≠ 1); have := lt 0; have := lt 1; have := lt 2;
           have := lt 3; have := lt 4; have := lt 5; have := d _ _ (by decide : (1 : Fin 6) ≠ 2);
           have := d _ _ (by decide : (0 : Fin 6) ≠ 2); have := d _ _ (by decide : (0 : Fin 6) ≠ 3);
           have := d _ _ (by decide : (1 : Fin 6) ≠ 4); have := d _ _ (by decide : (2 : Fin 6) ≠ 5);
           omega)
    · intro T _
      have := motif_iff L k marks T x
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rw [this]; tauto
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro T _
    have := motif_iff L k marks T x
    simp only [Bool.and_eq_true, not_and]
    intro h; exact absurd (this.mp h).1 hA

theorem totalC_eq (v L k s : ℕ) (marks : List ℕ) :
    totalC v L k s marks = ∑ w : Fin 6 → Fin v,
      if (Function.Injective (fun i => (w i : ℕ)) ∧ (w 0 : ℕ) < w 1 ∧ (w 1 : ℕ) < w 2 ∧
        IOn L k marks (fun i => (w i : ℕ)) = true)
      then cfN (bgL v L k).length s (rN L k (fun i => (w i : ℕ))) else 0 := by
  unfold totalC
  simp only [len_filter_eq]
  rw [list_sum_swap, tuplesL_eq, sum_tupR]
  apply Finset.sum_congr rfl
  intro w _
  rw [← per_w, len_filter_eq]

open L319

theorem sum_comp_perm6 {v : ℕ} (ρ : Equiv.Perm (Fin 6)) (G : (Fin 6 → Fin v) → ℤ) :
    ∑ w, G (w ∘ ρ) = ∑ w, G w :=
  Fintype.sum_equiv (Equiv.arrowCongr ρ.symm (Equiv.refl _)) _ _
    (fun _ => rfl)

def p01 : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 3 4
def p12 : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 4 5

abbrev ordP {v : ℕ} (w : Fin 6 → Fin v) : Prop := (w 0 : ℕ) < w 1 ∧ (w 1 : ℕ) < w 2

theorem six_trick {v : ℕ} (Q : (Fin 6 → Fin v) → ℤ) (h01 : ∀ w, Q (w ∘ p01) = Q w)
    (h12 : ∀ w, Q (w ∘ p12) = Q w)
    (hd : ∀ w, Q w ≠ 0 → (w 0 : ℕ) ≠ w 1 ∧ (w 1 : ℕ) ≠ w 2 ∧ (w 0 : ℕ) ≠ w 2) :
    6 * ∑ w, (if ordP w then Q w else 0) = ∑ w, Q w := by
  have c2 : ∀ w, Q (w ∘ ⇑(p01 * p12)) = Q w := fun w => by
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h12, h01]
  have c3 : ∀ w, Q (w ∘ ⇑(p12 * p01)) = Q w := fun w => by
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h01, h12]
  have c4 : ∀ w, Q (w ∘ ⇑(p01 * p12 * p01)) = Q w := fun w => by
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, h01, c2]
  have red : ∀ (ρ : Equiv.Perm (Fin 6)), (∀ w, Q (w ∘ ρ) = Q w) →
      ∑ w, (if ordP (w ∘ ρ) then Q w else 0) = ∑ w, (if ordP w then Q w else 0) := by
    intro ρ hρ
    rw [← sum_comp_perm6 ρ (fun w => if ordP w then Q w else 0)]
    apply Finset.sum_congr rfl; intro w _; simp only [hρ]
  have pt : ∀ w, Q w = (if ordP w then Q w else 0) + (if ordP (w ∘ p01) then Q w else 0) +
      (if ordP (w ∘ p12) then Q w else 0) + (if ordP (w ∘ ⇑(p01 * p12)) then Q w else 0) +
      (if ordP (w ∘ ⇑(p12 * p01)) then Q w else 0) + (if ordP (w ∘ ⇑(p01 * p12 * p01)) then Q w else 0) := by
    intro w
    by_cases hq : Q w = 0
    · simp [hq]
    · obtain ⟨d1, d2, d3⟩ := hd w hq
      have a1 : p01 0 = 1 ∧ p01 1 = 0 ∧ p01 2 = 2 := by decide
      have a2 : p12 0 = 0 ∧ p12 1 = 2 ∧ p12 2 = 1 := by decide
      have a3 : (p01 * p12) 0 = 1 ∧ (p01 * p12) 1 = 2 ∧ (p01 * p12) 2 = 0 := by decide
      have a4 : (p12 * p01) 0 = 2 ∧ (p12 * p01) 1 = 0 ∧ (p12 * p01) 2 = 1 := by decide
      have a5 : (p01 * p12 * p01) 0 = 2 ∧ (p01 * p12 * p01) 1 = 1 ∧ (p01 * p12 * p01) 2 = 0 := by decide
      simp only [ordP, Function.comp_apply, a1.1, a1.2.1, a1.2.2, a2.1, a2.2.1, a2.2.2, a3.1, a3.2.1,
        a3.2.2, a4.1, a4.2.1, a4.2.2, a5.1, a5.2.1, a5.2.2]
      split_ifs <;> omega
  calc 6 * ∑ w, (if ordP w then Q w else 0)
      = ∑ w, (if ordP w then Q w else 0) + ∑ w, (if ordP (w ∘ p01) then Q w else 0) +
        ∑ w, (if ordP (w ∘ p12) then Q w else 0) + ∑ w, (if ordP (w ∘ ⇑(p01 * p12)) then Q w else 0) +
        ∑ w, (if ordP (w ∘ ⇑(p12 * p01)) then Q w else 0) +
        ∑ w, (if ordP (w ∘ ⇑(p01 * p12 * p01)) then Q w else 0) := by
          rw [red p01 h01, red p12 h12, red _ c2, red _ c3, red _ c4]; ring
    _ = ∑ w, Q w := by
          simp only [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun w _ => (pt w).symm)

def Eqv (L k v : ℕ) (h : L * k ≤ v) : V L k (v - L * k) ≃ Fin v :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by omega)))

theorem Eqv_inl {L k v : ℕ} (h : L * k ≤ v) (b : Fin L) (j : Fin k) :
    ((Eqv L k v h (.inl (b, j)) : Fin v) : ℕ) = j + k * b := by
  simp [Eqv, finProdFinEquiv]

theorem Eqv_inr {L k v : ℕ} (h : L * k ≤ v) (t : Fin (v - L * k)) :
    ((Eqv L k v h (.inr t) : Fin v) : ℕ) = L * k + t := by
  simp [Eqv]

theorem blk_div {k : ℕ} (hk : 0 < k) (j : Fin k) (b : ℕ) : ((j : ℕ) + k * b) / k = b := by
  rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt j.isLt, zero_add]

theorem blk_mod {k : ℕ} (j : ℕ) (hj : j < k) (b : ℕ) : (j + k * b) % k = j := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

theorem blk_lt {L k : ℕ} (j : Fin k) (b : Fin L) : (j : ℕ) + k * b < L * k := by
  calc (j : ℕ) + k * b < k + k * b := by have := j.isLt; omega
    _ = k * (b + 1) := by ring
    _ ≤ k * L := Nat.mul_le_mul_left _ b.isLt
    _ = L * k := mul_comm _ _

theorem intN_E {L k v : ℕ} (hk : 0 < k) (h : L * k ≤ v) (p q : V L k (v - L * k)) :
    intN L k (Eqv L k v h p : ℕ) (Eqv L k v h q : ℕ) = sameB p q := by
  rcases p with ⟨b, j⟩ | t <;> rcases q with ⟨b', j'⟩ | t'
  · rw [Eqv_inl, Eqv_inl]
    have hx := blk_lt j b; have hy := blk_lt j' b'
    simp only [intN, internalB, sameB]
    rcases le_total ((j : ℕ) + k * b) (j' + k * b') with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, blk_div hk, blk_div hk]
      rw [Bool.eq_iff_iff]; simp [hy, Fin.ext_iff]
    · rw [min_eq_right hle, max_eq_left hle, blk_div hk, blk_div hk]
      rw [Bool.eq_iff_iff]; simp [hx, Fin.ext_iff]; omega
  · rw [Eqv_inl, Eqv_inr]
    have hx := blk_lt j b
    simp only [intN, internalB, sameB]
    rw [max_eq_right (by omega)]; simp
  · rw [Eqv_inr, Eqv_inl]
    have hx := blk_lt j' b'
    simp only [intN, internalB, sameB]
    rw [max_eq_left (by omega)]; simp
  · rw [Eqv_inr, Eqv_inr]
    simp only [intN, internalB, sameB]
    have : ¬ max (L * k + (t : ℕ)) (L * k + t') < L * k := by omega
    simp [this]

theorem rho_sameB {L k W : ℕ} {m : Fin L → ℕ} (hm : ∀ b, 2 * m b ≤ k) {p q : V L k W}
    (h : rho m p q = true) : sameB p q = true := by
  simp only [rho, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc, rfl⟩ := h
  exact (cov_part hm hc).2.1

theorem rhoN_E {L k v : ℕ} (hk : 0 < k) (h : L * k ≤ v) (marks : List ℕ)
    (hm : ∀ b : Fin L, 2 * marks.getD b 0 ≤ k) (p q : V L k (v - L * k)) :
    rhoN L k marks (Eqv L k v h p : ℕ) (Eqv L k v h q : ℕ) = rho (fun b => marks.getD b 0) p q := by
  unfold rhoN
  rw [intN_E hk h]
  have hfalse : sameB p q = false → rho (fun b => marks.getD b 0) p q = false := by
    intro hs; cases hr : rho (fun b => marks.getD (↑b) 0) p q
    · rfl
    · have := rho_sameB (m := fun b => marks.getD (↑b) 0) hm hr; rw [hs] at this; exact absurd this (by simp)
  cases hs : sameB p q
  · rw [Bool.false_and, hfalse hs]
  · rw [Bool.true_and]
    rcases p with ⟨b, j⟩ | t <;> rcases q with ⟨b', j'⟩ | t' <;> simp [sameB] at hs
    subst hs
    rw [Eqv_inl, Eqv_inl]
    have hmb := hm b
    have hj := j.isLt; have hj' := j'.isLt
    have emin : min ((j : ℕ) + k * b) (j' + k * b) = min (j : ℕ) j' + k * b := by omega
    have emax : max ((j : ℕ) + k * b) (j' + k * b) = max (j : ℕ) j' + k * b := by omega
    have hmin : min (j : ℕ) j' < k := by omega
    unfold remN
    rw [emin, emax, blk_mod _ hmin, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hmin, zero_add]
    simp only [rho, cov]
    by_cases hp : pj (j : ℕ) < k
    · rw [part_inl hp]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Sum.inl.injEq, Prod.mk.injEq,
        true_and, Fin.ext_iff]
      unfold pj at hp ⊢
      split_ifs at hp ⊢ <;> omega
    · simp only [part, hp, dif_neg, not_false_eq_true]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Sum.inl.injEq, Prod.mk.injEq,
        true_and, Fin.ext_iff]
      unfold pj at hp
      split_ifs at hp <;> omega

theorem transfer {L k v : ℕ} (hk : 0 < k) (h : L * k ≤ v) (marks : List ℕ)
    (hm : ∀ b : Fin L, 2 * marks.getD b 0 ≤ k) (F : ℕ → ℤ) :
    ∑ w : Fin 6 → Fin v, (if Function.Injective (fun i => (w i : ℕ)) ∧
        IOn L k marks (fun i => (w i : ℕ)) = true then F (rN L k (fun i => (w i : ℕ))) else 0) =
      SS (L := L) (k := k) (W := v - L * k) F (fun b : Fin L => marks.getD b 0) := by
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin 6)) (Eqv L k v h))]
  unfold SS
  apply Finset.sum_congr rfl
  intro w _
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.refl_symm, id]
  have hinj : Function.Injective (fun i => ((Eqv L k v h (w i) : Fin v) : ℕ)) ↔ Function.Injective w := by
    constructor
    · intro hi a b hab; exact hi (by simp only [hab])
    · intro hi a b hab
      exact hi ((Eqv L k v h).injective (Fin.ext hab))
  have hio : IOn L k marks (fun i => ((Eqv L k v h (w i) : Fin v) : ℕ)) = IOb (fun b => marks.getD b 0) w := by
    unfold IOn IOb; simp only [rhoN_E hk h marks hm]
  have hr : rN L k (fun i => ((Eqv L k v h (w i) : Fin v) : ℕ)) = rr w := by
    unfold rN rr; simp only [intN_E hk h]
  rw [hio, hr]
  unfold hh
  by_cases hw : Function.Injective w
  · have := hinj.mpr hw
    by_cases hb : IOb (fun b => marks.getD b 0) w = true
    · simp [hw, this, hb, ι]
    · simp at hb; simp [hw, this, hb, ι]
  · have : ¬ Function.Injective (fun i => ((Eqv L k v h (w i) : Fin v) : ℕ)) := fun h' => hw (hinj.mp h')
    simp [hw, this]

theorem rhoN_symm (L k : ℕ) (marks : List ℕ) (i j : ℕ) : rhoN L k marks i j = rhoN L k marks j i := by
  simp only [rhoN, intN, remN, min_comm i j, max_comm i j]
theorem intN_symm (L k i j : ℕ) : intN L k i j = intN L k j i := by
  simp only [intN, min_comm i j, max_comm i j]

theorem p01_vals : p01 0 = 1 ∧ p01 1 = 0 ∧ p01 2 = 2 ∧ p01 3 = 4 ∧ p01 4 = 3 ∧ p01 5 = 5 := by decide
theorem p12_vals : p12 0 = 0 ∧ p12 1 = 2 ∧ p12 2 = 1 ∧ p12 3 = 3 ∧ p12 4 = 5 ∧ p12 5 = 4 := by decide

theorem bool6 (a b c d e f : Bool) :
    (!(a || c || b || e || d || f)) = !(a || b || c || d || e || f) ∧
    (!(c || b || a || d || f || e)) = !(a || b || c || d || e || f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem IOn_p01 (L k : ℕ) (marks : List ℕ) (x : Fin 6 → ℕ) :
    IOn L k marks (fun i => x (p01 i)) = IOn L k marks x := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := p01_vals
  simp only [IOn, a0, a1, a2, a3, a4, a5]
  rw [rhoN_symm L k marks (x 1) (x 0)]
  exact (bool6 _ _ _ _ _ _).1

theorem IOn_p12 (L k : ℕ) (marks : List ℕ) (x : Fin 6 → ℕ) :
    IOn L k marks (fun i => x (p12 i)) = IOn L k marks x := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := p12_vals
  simp only [IOn, a0, a1, a2, a3, a4, a5]
  rw [rhoN_symm L k marks (x 2) (x 1)]
  exact (bool6 _ _ _ _ _ _).2

theorem rN_p01 (L k : ℕ) (x : Fin 6 → ℕ) : rN L k (fun i => x (p01 i)) = rN L k x := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := p01_vals
  simp only [rN, a0, a1, a2, a3, a4, a5]
  rw [intN_symm L k (x 1) (x 0)]; ring

theorem rN_p12 (L k : ℕ) (x : Fin 6 → ℕ) : rN L k (fun i => x (p12 i)) = rN L k x := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := p12_vals
  simp only [rN, a0, a1, a2, a3, a4, a5]
  rw [intN_symm L k (x 2) (x 1)]; ring

theorem key6 {v L k s : ℕ} (hk : 0 < k) (h : L * k ≤ v) (marks : List ℕ)
    (hm : ∀ b : Fin L, 2 * marks.getD b 0 ≤ k) :
    6 * (totalC v L k s marks : ℤ) = SS (L := L) (k := k) (W := v - L * k)
      (fun r => (cfN (bgL v L k).length s r : ℤ)) (fun b : Fin L => marks.getD b 0) := by
  rw [totalC_eq, ← transfer hk h marks hm]
  push_cast
  let Q : (Fin 6 → Fin v) → ℤ := fun w => if Function.Injective (fun i => (w i : ℕ)) ∧
      IOn L k marks (fun i => (w i : ℕ)) = true then (cfN (bgL v L k).length s (rN L k (fun i => (w i : ℕ))) : ℤ)
      else 0
  have e : ∀ w : Fin 6 → Fin v, (if Function.Injective (fun i => (w i : ℕ)) ∧ (w 0 : ℕ) < w 1 ∧
      (w 1 : ℕ) < w 2 ∧ IOn L k marks (fun i => (w i : ℕ)) = true then
      (cfN (bgL v L k).length s (rN L k (fun i => (w i : ℕ))) : ℤ) else 0) = if ordP w then Q w else 0 := by
    intro w
    simp only [Q, ordP]
    by_cases h1 : Function.Injective (fun i => (w i : ℕ)) <;>
    by_cases h2 : (w 0 : ℕ) < w 1 <;> by_cases h3 : (w 1 : ℕ) < w 2 <;>
    by_cases h4 : IOn L k marks (fun i => (w i : ℕ)) = true <;> simp [h1, h2, h3, h4]
  simp only [e]
  apply six_trick Q
  · intro w
    simp only [Q, Function.comp_apply]
    have hi : Function.Injective (fun i => ((w (p01 i)) : ℕ)) ↔ Function.Injective (fun i => (w i : ℕ)) :=
      Equiv.injective_comp p01 (fun i => (w i : ℕ))
    rw [IOn_p01 L k marks (fun i => (w i : ℕ)), rN_p01 L k (fun i => (w i : ℕ))]
    simp only [hi]
  · intro w
    simp only [Q, Function.comp_apply]
    have hi : Function.Injective (fun i => ((w (p12 i)) : ℕ)) ↔ Function.Injective (fun i => (w i : ℕ)) :=
      Equiv.injective_comp p12 (fun i => (w i : ℕ))
    rw [IOn_p12 L k marks (fun i => (w i : ℕ)), rN_p12 L k (fun i => (w i : ℕ))]
    simp only [hi]
  · intro w hq
    simp only [Q] at hq
    split_ifs at hq with hA
    · have hi := hA.1
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · exact absurd (hi e) (by decide)
      · exact absurd (hi e) (by decide)
      · exact absurd (hi e) (by decide)
    · exact absurd rfl hq

theorem sum_getD (l : List ℕ) (L : ℕ) (hl : l.length = L) (g : ℕ → ℤ) :
    ∑ b : Fin L, g (l.getD b 0) = (l.map g).sum := by
  subst hl; rw [← Fin.sum_univ_fun_getElem]
  apply Finset.sum_congr rfl; intro i _; simp [List.getD_eq_getElem?_getD]

theorem pair_cast (m : ℕ) : (m : ℤ) ^ 2 = 2 * ((m * (m - 1) / 2 : ℕ) : ℤ) + m := by
  obtain ⟨c, hc⟩ := (Nat.even_mul_pred_self m).two_dvd
  rw [hc, Nat.mul_div_cancel_left c (by norm_num)]
  have hcast : ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) ^ 2 - m := by
    rcases m with _ | m
    · simp
    · simp only [show m + 1 - 1 = m by omega]; push_cast; ring
  rw [hc] at hcast; push_cast at hcast; linarith

theorem trip_cast (m : ℕ) : (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) = 6 * ((m * (m - 1) * (m - 2) / 6 : ℕ) : ℤ) := by
  have hd : m.descFactorial 3 = m * (m - 1) * (m - 2) := by
    simp [Nat.descFactorial]; ring
  have h6 : 6 ∣ m * (m - 1) * (m - 2) := hd ▸ Nat.factorial_dvd_descFactorial m 3
  obtain ⟨c, hc⟩ := h6
  rw [hc, Nat.mul_div_cancel_left c (by norm_num)]
  have hcast : ((m * (m - 1) * (m - 2) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
    rcases m with _ | _ | m
    · simp
    · simp
    · simp only [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega]; push_cast; ring
  rw [hc] at hcast; push_cast at hcast; linarith

theorem fixedC_eq (v L k s j : ℕ) (hj : j ≤ (bgL v L k).length) :
    fixedC v L k s j = cfN (bgL v L k).length s j := by
  unfold fixedC cfN
  rw [subsetsL_eq]
  split_ifs with hjs
  · have := L319P.count_sub ((bgL v L k).drop j) ((bgL_nodup v L k).sublist (List.drop_sublist _ _))
      ∅ (by simp) (s - j)
    simp only [Finset.card_empty, zero_le, if_true, Nat.sub_zero, List.length_drop] at this
    rw [← this]
    congr 1
    apply List.filter_congr
    intro T _
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, decide_true, Bool.and_true]
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro T _; simp only [beq_iff_eq]; omega

theorem slices_len (v L k s : ℕ) : (slicesL v L k s).length = cfN (bgL v L k).length s 0 := by
  have := fixedC_eq v L k s 0 (Nat.zero_le _)
  unfold fixedC at this
  unfold slicesL
  rw [← this]
  simp

theorem list_sq (l : List ℕ) : (l.map (fun m : ℕ => (m : ℤ) ^ 2)).sum =
    2 * (((l.map (fun m => m * (m - 1) / 2)).sum : ℕ) : ℤ) + ((l.sum : ℕ) : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add]; rw [ih, pair_cast a]; ring

theorem list_cube (l : List ℕ) : (l.map (fun m : ℕ => (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2))).sum =
    6 * (((l.map (fun m => m * (m - 1) * (m - 2) / 6)).sum : ℕ) : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add]; rw [ih, trip_cast a]; ring

theorem list_lin (l : List ℕ) : (l.map (fun m : ℕ => (m : ℤ))).sum = ((l.sum : ℕ) : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add]; rw [ih]

end L319S

end PEqualNP.Outside.L_clb_319_aux

open PEqualNP.Outside.L_clb_319_aux.L319 PEqualNP.Outside.L_clb_319_aux.L319S in
theorem PEqualNP.Outside.L_clb_319 : (
  ∀ (v k s : Nat) (yes no : List Nat),
    0 < k → yes.length = no.length → yes.length * k ≤ v →
    (∀ m ∈ yes ++ no, 2*m ≤ k) →
    let pairsIn := fun m : Nat => m*(m-1)/2
    let triplesIn := fun m : Nat => m*(m-1)*(m-2)/6
    yes.sum = no.sum →
    (yes.map pairsIn).sum = (no.map pairsIn).sum →
    (yes.map triplesIn).sum + 2 = (no.map triplesIn).sum →
    let vertices := List.range v
    let pairs := vertices.flatMap (fun i => (vertices.filter (fun j => i < j)).map (fun j => (i,j)))
    let internal := fun (e : Nat × Nat) => e.2 < yes.length*k && e.1/k == e.2/k
    let background := pairs.filter (fun e => !internal e)
    3 ≤ background.length → s ≤ background.length →
    let subsets := fun (es : List (Nat × Nat)) =>
      es.foldr (fun e acc => acc ++ acc.map (fun rest => e :: rest)) [[]]
    let slices := (subsets background).filter (fun a => a.length == s)
    let fixedCount := fun j => ((subsets (background.drop j)).filter (fun a => a.length+j == s)).length
    let tuples := (List.range 6).foldr
      (fun _ acc => vertices.flatMap (fun i => acc.map (fun rest => i :: rest))) [[]]
    let totalCopies := fun (marks : List Nat) => (slices.map (fun sampled =>
      let present := fun (i j : Nat) =>
        let x := min i j
        let y := max i j
        if internal (x,y) then
          !(y == x+1 && (x % k) % 2 == 0 && (x % k)/2 < marks.getD (x/k) 0)
        else sampled.contains (x,y)
      (tuples.filter (fun u =>
        let x := u.getD 0 0
        let y := u.getD 1 0
        let z := u.getD 2 0
        u.eraseDups.length == 6 && x < y && y < z &&
        present x y && present y z && present x z &&
        present x (u.getD 3 0) && present y (u.getD 4 0) && present z (u.getD 5 0))).length)).sum
    (totalCopies yes : Int) - (totalCopies no : Int) =
      16 * ((slices.length : Int) - 3*(fixedCount 2 : Int) + 2*(fixedCount 3 : Int))
  ) := by
  intro v k s yes no hk hlen hvk hm pairsIn triplesIn hsum hpair htrip vertices pairs internal background
    hB3 hsB subsets slices fixedCount tuples totalCopies
  change 3 ≤ (bgL v yes.length k).length at hB3
  change (yes.map (fun m => m * (m - 1) / 2)).sum = (no.map (fun m => m * (m - 1) / 2)).sum at hpair
  change (yes.map (fun m => m * (m - 1) * (m - 2) / 6)).sum + 2 =
    (no.map (fun m => m * (m - 1) * (m - 2) / 6)).sum at htrip
  change ((totalC v yes.length k s yes : ℕ) : ℤ) - (totalC v yes.length k s no : ℕ) =
    16 * (((slicesL v yes.length k s).length : ℤ) - 3 * (fixedC v yes.length k s 2 : ℤ) +
      2 * (fixedC v yes.length k s 3 : ℤ))
  have hmY : ∀ b : Fin yes.length, 2 * yes.getD b 0 ≤ k := by
    intro b; apply hm; rw [List.getD_eq_getElem _ _ b.isLt]
    exact List.mem_append_left _ (List.getElem_mem _)
  have hmN : ∀ b : Fin yes.length, 2 * no.getD b 0 ≤ k := by
    intro b
    have hb : (b : ℕ) < no.length := hlen ▸ b.isLt
    apply hm; rw [List.getD_eq_getElem _ _ hb]
    exact List.mem_append_right _ (List.getElem_mem _)
  have kY := key6 (s := s) hk hvk yes hmY
  have kN := key6 (s := s) hk hvk no hmN
  have hs1 : ∑ b : Fin yes.length, ((yes.getD b 0 : ℕ) : ℤ) = ∑ b : Fin yes.length, ((no.getD b 0 : ℕ) : ℤ) := by
    rw [sum_getD yes _ rfl (fun m => (m : ℤ)), sum_getD no _ hlen.symm (fun m => (m : ℤ)),
      list_lin, list_lin, hsum]
  have hs2 : ∑ b : Fin yes.length, ((yes.getD b 0 : ℕ) : ℤ) ^ 2 =
      ∑ b : Fin yes.length, ((no.getD b 0 : ℕ) : ℤ) ^ 2 := by
    rw [sum_getD yes _ rfl (fun m => (m : ℤ) ^ 2), sum_getD no _ hlen.symm (fun m => (m : ℤ) ^ 2),
      list_sq, list_sq, hsum, hpair]
  have hs3 : ∑ b : Fin yes.length, ((yes.getD b 0 : ℕ) : ℤ) * (((yes.getD b 0 : ℕ) : ℤ) - 1) *
        (((yes.getD b 0 : ℕ) : ℤ) - 2) + 12 =
      ∑ b : Fin yes.length, ((no.getD b 0 : ℕ) : ℤ) * (((no.getD b 0 : ℕ) : ℤ) - 1) *
        (((no.getD b 0 : ℕ) : ℤ) - 2) := by
    rw [sum_getD yes _ rfl (fun m => (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2)),
      sum_getD no _ hlen.symm (fun m => (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2)),
      list_cube, list_cube, ← htrip]
    push_cast; ring
  have hc := core (k := k) (W := v - yes.length * k) (fun r => (cfN (bgL v yes.length k).length s r : ℤ))
    (fun b : Fin yes.length => yes.getD b 0) (fun b : Fin yes.length => no.getD b 0) hmY hmN hs1 hs2 hs3
  rw [slices_len, fixedC_eq _ _ _ _ 2 (by omega), fixedC_eq _ _ _ _ 3 (by omega)]
  linarith
