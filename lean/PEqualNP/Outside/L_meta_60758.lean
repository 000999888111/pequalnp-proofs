import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60758

open Finset

def KF (n : ℕ) (L : List (Finset (Fin n) → Bool)) (T : Finset (Finset (Fin n) → Bool))
    (X : Finset (Finset (Fin n))) (p : ℕ) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ T, ∃ j < L.length+C.size,
        ∀ x ∈ X, (C.wires (L.map (fun g => g x))).getD j false = f x

theorem KF_congr {n p : ℕ} {L L' : List (Finset (Fin n) → Bool)} {T T' : Finset (Finset (Fin n) → Bool)}
    {X X' : Finset (Finset (Fin n))} (h1 : L = L') (h2 : T = T') (h3 : X = X') :
    KF n L T X p ↔ KF n L' T' X' p := by subst h1 h2 h3; exact Iff.rfl

theorem ar1a (k x y u : ℕ) (hk : 2 ≤ k) (h1 : x + y = k) (h2 : u + y = 2 + k) (hy : y = 2) :
    min x (2*k+1 - u) + 1 = k - 1 := by omega
theorem ar1b (k x y u : ℕ) (hk : 2 ≤ k) (h1 : x + y = k) (h2 : u + y = 2 + k) (hy : y ≠ 2) (hy2 : y ≤ 2) :
    min x (2*k+1 - u) = k - 1 := by omega
theorem ar2 (k s : ℕ) (h : s ≤ 2 + k) : k - 1 ≤ 2*k+1 - s := by omega
theorem ar4 (k : ℕ) (hk : 2 ≤ k) : k ≠ 0 := by omega
theorem ar3 (n : ℕ) (h : 2 ≤ n) : n - 1 - 1 = n - 2 := by omega


theorem arC (k : ℕ) (hk : 2 ≤ k) :
    (2*k+1)*(2*k+1)*((k*(k-1) + (k-2)*(k+1))*((2*k-1)*(2*k-1))) ≤ (2*k+1)^6 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have a1 : m + 2 - 1 = m + 1 := by omega
  have a2 : m + 2 - 2 = m := by omega
  have a3 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  rw [a1, a2, a3]
  have b1 : (m + 2) * (m + 1) + m * (m + 2 + 1) ≤ (2 * (m + 2) + 1) * (2 * (m + 2) + 1) := by nlinarith
  have b2 : (2 * m + 3) * (2 * m + 3) ≤ (2 * (m + 2) + 1) * (2 * (m + 2) + 1) := by nlinarith
  calc (2 * (m + 2) + 1) * (2 * (m + 2) + 1) * (((m + 2) * (m + 1) + m * (m + 2 + 1)) * ((2 * m + 3) * (2 * m + 3)))
      ≤ (2 * (m + 2) + 1) * (2 * (m + 2) + 1) * (((2 * (m + 2) + 1) * (2 * (m + 2) + 1)) * ((2 * (m + 2) + 1) * (2 * (m + 2) + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul b1 b2)
    _ = (2 * (m + 2) + 1)^6 := by ring

theorem arT (k n c : ℕ) (hk : 2 ≤ k) (hc : c ≤ (2*k+1)^6) (hP : (2*k+1)^7 ≤ 2^(n-1)) :
    2 ≤ n ∧ c + 1 ≤ (2*k+1)^7 ∧ c + 1 ≤ 2^(n-2) ∧ c + 1 ≤ 2^(n-1) := by
  have hK : 5 ≤ 2*k+1 := by omega
  have h6 : 1 ≤ (2*k+1)^6 := Nat.one_le_pow _ _ (by omega)
  have h7 : (2*k+1)^7 = (2*k+1)^6 * (2*k+1) := pow_succ _ _
  have hn : 2 ≤ n := by
    by_contra hn
    have : n - 1 = 0 := by omega
    rw [this, pow_zero] at hP
    nlinarith
  have e : 2^(n-1) = 2^(n-2) * 2 := by
    rw [← pow_succ]; congr 1; omega
  refine ⟨hn, by nlinarith, by nlinarith, by nlinarith⟩

theorem arD (k Tc N A Cc q lam X e s esb : ℕ) (hk : 2 ≤ k) (hT : Tc = 1 + N*((A+Cc)*(q*(q-1))))
    (hX : X = A*(q*(q-1))) (hl : lam < X) (hN : 1 ≤ N) (hs : s ≤ 1) (he : e ≤ 1)
    (hsum : esb + (e + (s*X + (N-s)*lam)) = (k-1)*Tc) :
    ((k-1)*Tc - (N*lam + (X - lam)) ≤ esb) ↔ (s = 1 → e = 0) := by
  have h1 : N * X ≤ N*((A+Cc)*(q*(q-1))) := by rw [hX]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right A Cc))
  have h2 : Tc ≤ (k-1)*Tc := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : N * lam ≤ N * X := Nat.mul_le_mul_left _ hl.le
  have h4 : lam ≤ N * lam := Nat.le_mul_of_pos_left _ hN
  have h5 : X ≤ N * X := Nat.le_mul_of_pos_left _ hN
  have h6 : N * lam + X ≤ N * X + lam := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have : M * lam ≤ M * X := Nat.mul_le_mul_left _ hl.le
    nlinarith
  interval_cases s
  · simp only [zero_mul, Nat.sub_zero, zero_add] at hsum
    generalize (k-1)*Tc = P3 at *
    generalize N*lam = P1 at *
    generalize N*X = P2 at *
    generalize N * ((A + Cc) * (q * (q - 1))) = P4 at *
    omega
  · simp only [one_mul] at hsum
    have h7 : (N - 1) * lam + lam = N * lam := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      simp; ring
    generalize (k-1)*Tc = P3 at *
    generalize (N-1)*lam = P0 at *
    generalize N*lam = P1 at *
    generalize N*X = P2 at *
    generalize N * ((A + Cc) * (q * (q - 1))) = P4 at *
    omega
theorem ar5 (k : ℕ) (hk : 2 ≤ k) : 2*k+1 = (2*k-1) + 2 := by omega
theorem ar6 (k : ℕ) (hk : 2 ≤ k) : k - 2 ≤ 2*k-1 := by omega
theorem ar7 (k : ℕ) (hk : 2 ≤ k) : k ≤ 2*k-1 := by omega
theorem ar8 (k : ℕ) (hk : 2 ≤ k) : (k*(k-1)) * ((k-2)*((2*k-1)-1)) < (k*(k-1)) * ((2*k-1)*((2*k-1)-1)) := by
  apply Nat.mul_lt_mul_of_pos_left
  · apply Nat.mul_lt_mul_of_pos_right
    · omega
    · omega
  · have : 1 ≤ k - 1 := by omega
    have : 2 ≤ k := hk
    exact Nat.mul_pos (by omega) (by omega)
theorem pair_inj {K : ℕ} (a b c d : Fin K) (h1 : a < b) (h2 : c < d) (h : ∀ y, y = a ∨ y = b ↔ y = c ∨ y = d) :
    (a, b) = (c, d) := by
  have ha := (h a).mp (Or.inl rfl)
  have hb := (h b).mp (Or.inr rfl)
  have hc := (h c).mpr (Or.inl rfl)
  have hd := (h d).mpr (Or.inr rfl)
  have e1 : a ≤ c := by rcases hc with hc | hc <;> rw [hc]; exact h1.le
  have e2 : c ≤ a := by rcases ha with ha | ha <;> rw [ha]; exact h2.le
  have e3 : b ≤ d := by rcases hb with hb | hb <;> rw [hb]; exact h2.le
  have e4 : d ≤ b := by rcases hd with hd | hd <;> rw [hd]; exact h1.le
  rw [le_antisymm e1 e2, le_antisymm e3 e4]

theorem chooseK (M : ℕ) (hM : 1 ≤ M) : ∃ k : ℕ, 2 ≤ k ∧ 2*k+1 ≤ 8*(M+1) ∧ (2*k-1).Prime ∧ M < k := by
  obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2*M) (by omega)
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  refine ⟨(q+1)/2, by omega, by omega, ?_, by omega⟩
  have : 2 * ((q+1)/2) - 1 = q := by omega
  rw [this]; exact hq

section Clq
variable {v : ℕ} (D : Finset (Finset (Fin v))) (k : ℕ)

def Sset : Finset (Finset (Fin v) × Finset (Fin v)) := D.biUnion (fun U => U.powerset.image (fun Y => (U, Y)))

theorem mem_Sset (x : Finset (Fin v) × Finset (Fin v)) : x ∈ Sset D ↔ x.1 ∈ D ∧ x.2 ⊆ x.1 := by
  simp only [Sset, mem_biUnion, mem_image, mem_powerset]
  constructor
  · rintro ⟨U, hU, Y, hY, rfl⟩; exact ⟨hU, hY⟩
  · intro h; exact ⟨x.1, h.1, x.2, h.2, rfl⟩

theorem card_Sset : (Sset D).card = ∑ U ∈ D, 2^U.card := by
  rw [Sset, card_biUnion]
  · apply sum_congr rfl; intro U _
    rw [card_image_of_injective _ (fun Y Y' h => (Prod.mk.inj h).2), card_powerset]
  · intro U _ U' _ hUU
    rw [Function.onFun, disjoint_left]
    intro x h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, he⟩ := h2
    exact hUU (Prod.mk.inj he).1.symm

variable (hm : (Sset D).card < k)
include hm

noncomputable def labS (x : Finset (Fin v) × Finset (Fin v)) : Fin (2*k+1) :=
  if h : x ∈ Sset D then ⟨((Sset D).equivFin ⟨x, h⟩).val, by have := ((Sset D).equivFin ⟨x, h⟩).2; omega⟩
  else ⟨0, by omega⟩

noncomputable def dec (j : Fin (2*k+1)) : Finset (Fin v) × Finset (Fin v) :=
  if h : j.val < (Sset D).card then ((Sset D).equivFin.symm ⟨j.val, h⟩).val else (∅, ∅)

theorem labS_spec (x) (hx : x ∈ Sset D) : (labS D k hm x).val < (Sset D).card ∧ dec D k (labS D k hm x) = x := by
  have h1 : (labS D k hm x).val < (Sset D).card := by
    simp only [labS, dif_pos hx]; exact ((Sset D).equivFin ⟨x, hx⟩).2
  refine ⟨h1, ?_⟩
  simp only [dec, dif_pos h1]
  simp only [labS, dif_pos hx]
  simp

theorem dec_spec (j : Fin (2*k+1)) (hj : j.val < (Sset D).card) : dec D k j ∈ Sset D ∧ labS D k hm (dec D k j) = j := by
  have h1 : dec D k j ∈ Sset D := by
    simp only [dec, dif_pos hj]; exact Subtype.property _
  refine ⟨h1, ?_⟩
  apply Fin.ext
  simp only [labS, dif_pos h1]
  simp only [dec, dif_pos hj]
  simp


end Clq


theorem chooseK' (M : ℕ) : ∃ k : ℕ, 2 ≤ k ∧ 2*k+1 ≤ 8*(M+1) ∧ (2*k-1).Prime ∧ M < k := by
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h; exact ⟨2, le_refl _, by norm_num, by norm_num, by norm_num⟩
  · exact chooseK M h

theorem rowE (n : ℕ) (b : Fin n) : Nonempty (Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) := by
  classical
  refine ⟨(Fintype.equivOfCardEq ?_)⟩
  rw [Fintype.card_fin, Fintype.card_subtype]
  have : (univ.filter (fun x : Finset (Fin n) => b ∉ x)) = (univ.erase b).powerset := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_powerset]
    constructor
    · intro h i hi; exact mem_erase.mpr ⟨fun e => h (e ▸ hi), mem_univ _⟩
    · intro h hb; exact (notMem_erase b univ) (h hb)
  rw [this, card_powerset, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem bigN (K : ℕ) : K^7 ≤ 2^((K^7+1)-1) := by
  rw [Nat.add_sub_cancel]; exact (Nat.lt_two_pow_self).le

theorem interA {α : Type} {d : DecidableEq α} (U V : Finset α)
    (h : ∀ x ∈ U, ∀ y ∈ U, x ∈ V → y ∈ V → x = y) : (U ∩ V).card ≤ 1 :=
  Finset.card_le_one.mpr (fun x hx y hy => h x (Finset.mem_inter.mp hx).1 y
      (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2)

theorem interB {α : Type} {d : DecidableEq α} (U V : Finset α) (h : (U ∩ V).card ≤ 1) :
    ∀ x ∈ U, ∀ y ∈ U, x ∈ V → y ∈ V → x = y := by
  intro x hx y hy hxV hyV
  exact Finset.card_le_one.mp h x (Finset.mem_inter.mpr ⟨hx, hxV⟩) y (Finset.mem_inter.mpr ⟨hy, hyV⟩)

theorem clique2 (v : ℕ) (D : Finset (Finset (Fin v))) (hcov : ∀ i : Fin v, ∃ U ∈ D, i ∈ U) (k : ℕ)
    (hk2 : 2 ≤ k) (hk : ∑ U ∈ D, 2^U.card < k) :
    ∃ (N2 : Finset (Fin (2*k+1) × Fin (2*k+1))) (enc : (Fin v → Bool) ↪ Finset (Fin (2*k+1)))
      (lab : Finset (Fin v) × Finset (Fin v) → Fin (2*k+1)),
      (∀ p ∈ N2, p.1 < p.2) ∧ N2.Nonempty ∧
      (∀ B : Finset (Fin (2*k+1)), (B.card = k ∧ ∀ p ∈ N2, ¬ (p.1 ∈ B ∧ p.2 ∈ B)) ↔ ∃ s, enc s = B) ∧
      (∀ U ∈ D, ∀ Y ⊆ U, ∀ s : Fin v → Bool, lab (U, Y) ∈ enc s ↔ ∀ i ∈ U, s i = decide (i ∈ Y)) := by
  classical
  have hm : (Sset D).card < k := by rw [card_Sset]; exact hk
  have hmM : (Sset D).card = ∑ U ∈ D, 2^U.card := card_Sset D
  set m := (Sset D).card with hmdef
  have hDk : D.card ≤ m := by
    rw [hmM, card_eq_sum_ones]; exact sum_le_sum (fun U _ => Nat.one_le_two_pow)
  let lab := labS D k hm
  let scope : Fin (2*k+1) → Finset (Fin v) := fun j => (dec D k j).1
  let word : Fin (2*k+1) → Fin v → Bool := fun j i => decide (i ∈ (dec D k j).2)
  have hlt1 : ∀ x ∈ range m, x < 2*k+1 := by intro x hx; simp at hx; omega
  let live : Finset (Fin (2*k+1)) := (range m).attachFin hlt1
  have hPadlt : ∀ x ∈ Ico m (m + (k - D.card)), x < 2*k+1 := by intro x hx; simp at hx; omega
  let Pad : Finset (Fin (2*k+1)) := (Ico m (m + (k - D.card))).attachFin hPadlt
  let loc : (Fin v → Bool) → Finset (Fin v) → Finset (Fin v) × Finset (Fin v) :=
    fun s U => (U, U.filter (fun i => s i = true))
  let enc0 : (Fin v → Bool) → Finset (Fin (2*k+1)) := fun s => D.image (fun U => lab (loc s U)) ∪ Pad
  have hloc : ∀ s U, U ∈ D → loc s U ∈ Sset D := fun s U hU => (mem_Sset D _).mpr ⟨hU, filter_subset _ _⟩
  have hPad : ∀ j, j ∈ Pad ↔ m ≤ j.val ∧ j.val < m + (k - D.card) := by
    intro j; simp only [Pad, mem_attachFin, mem_Ico]
  have hlive : ∀ j, j ∈ live ↔ j.val < m := by
    intro j; simp only [live, mem_attachFin, mem_range]
  have himg : ∀ s j, j ∈ D.image (fun U => lab (loc s U)) → j.val < m ∧ ∃ U ∈ D, dec D k j = loc s U ∧ j = lab (loc s U) := by
    intro s j hj
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hj
    have := labS_spec D k hm _ (hloc s U hU)
    exact ⟨this.1, U, hU, this.2, rfl⟩
  have hmemlive : ∀ j, j.val < m → ∀ s, j ∈ enc0 s ↔ ∀ i ∈ scope j, s i = word j i := by
    intro j hj s
    obtain ⟨hdS, hld⟩ := dec_spec D k hm j hj
    rw [mem_Sset] at hdS
    simp only [enc0, mem_union]
    constructor
    · rintro (h | hp)
      · obtain ⟨_, U, hU, he, _⟩ := himg s j h
        intro i hi
        simp only [scope, word, he, loc] at hi ⊢
        simp [hi]
      · exfalso; rw [hPad] at hp; omega
    · intro h
      left
      refine mem_image.mpr ⟨scope j, hdS.1, ?_⟩
      rw [show loc s (scope j) = dec D k j from ?_]
      · exact hld
      ext i
      · rfl
      · simp only [loc, scope, mem_filter]
        constructor
        · rintro ⟨hi, hs⟩
          have := h i hi; rw [hs] at this
          simp only [word] at this
          exact of_decide_eq_true this.symm
        · intro hi
          refine ⟨hdS.2 hi, ?_⟩
          rw [h i (hdS.2 hi)]
          simp only [word]
          exact decide_eq_true hi
  have hlvlb : ∀ s j, j.val < m → j ∈ enc0 s → j = lab (loc s (scope j)) := by
    intro s j hj hmem
    simp only [enc0, mem_union] at hmem
    rcases hmem with h | hp
    · obtain ⟨_, U, _, he, hj'⟩ := himg s j h
      have : scope j = U := by simp only [scope, he, loc]
      rw [this]; exact hj'
    · exfalso; rw [hPad] at hp; omega
  have hcard : ∀ s, (enc0 s).card = k := by
    intro s
    rw [card_union_of_disjoint, card_image_of_injOn, card_attachFin, Nat.card_Ico]
    · omega
    · intro U hU U' hU' he
      have h1 := (labS_spec D k hm _ (hloc s U hU)).2
      have h2 := (labS_spec D k hm _ (hloc s U' hU')).2
      have : loc s U = loc s U' := by
        rw [← h1, ← h2]; exact congrArg (dec D k) he
      exact (Prod.mk.inj this).1
    · rw [disjoint_left]
      intro j hj hp
      have := (himg s j hj).1
      rw [hPad] at hp; omega
  have hinj : Function.Injective enc0 := by
    intro s s' he
    funext i
    obtain ⟨U, hU, hiU⟩ := hcov i
    have hl := labS_spec D k hm _ (hloc s U hU)
    have hmem : lab (loc s U) ∈ enc0 s := mem_union_left _ (mem_image_of_mem _ hU)
    rw [he] at hmem
    have := (hmemlive _ hl.1 s').mp hmem i (by simp only [scope, hl.2, loc]; exact hiU)
    rw [this]
    simp only [word, hl.2, loc, mem_filter]
    cases hs : s i <;> simp [hs, hiU]
  let nadj : Fin (2*k+1) → Fin (2*k+1) → Prop := fun a b =>
    m + (k - D.card) ≤ a.val ∨ m + (k - D.card) ≤ b.val ∨
      (a.val < m ∧ b.val < m ∧ (scope a = scope b ∨ ∃ i ∈ scope a, i ∈ scope b ∧ word a i ≠ word b i))
  have hsymm : ∀ a b, nadj a b → nadj b a := by
    intro a b h
    rcases h with h | h | ⟨h1, h2, h3 | ⟨i, hi, hi', hw⟩⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inl h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inr ⟨i, hi', hi, Ne.symm hw⟩⟩)
  let N2 : Finset (Fin (2*k+1) × Fin (2*k+1)) := univ.filter (fun p => p.1 < p.2 ∧ nadj p.1 p.2)
  have hpair : ∀ B : Finset (Fin (2*k+1)), (∀ p ∈ N2, ¬ (p.1 ∈ B ∧ p.2 ∈ B)) →
      ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ nadj a b := by
    intro B hB a ha b hb hab hn
    rcases lt_or_gt_of_ne hab with h | h
    · exact hB (a, b) (mem_filter.mpr ⟨mem_univ _, h, hn⟩) ⟨ha, hb⟩
    · exact hB (b, a) (mem_filter.mpr ⟨mem_univ _, h, hsymm _ _ hn⟩) ⟨hb, ha⟩
  have fwd : ∀ B : Finset (Fin (2*k+1)), B.card = k → (∀ p ∈ N2, ¬ (p.1 ∈ B ∧ p.2 ∈ B)) → ∃ s, enc0 s = B := by
    intro B hB hno
    have hp := hpair B hno
    have hnoiso : ∀ x ∈ B, x.val < m + (k - D.card) := by
      intro x hx
      by_contra hc
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by rw [hB]; omega : 1 < B.card) x
      exact hp x hx y hy (Ne.symm hyx) (Or.inl (by omega))
    let BL := B.filter (fun j => j.val < m)
    let BP := B.filter (fun j => ¬ j.val < m)
    have hBc : BL.card + BP.card = B.card := Finset.card_filter_add_card_filter_not _
    have hBP : BP ⊆ Pad := by
      intro j hj; rw [mem_filter] at hj; rw [hPad]; exact ⟨by omega, hnoiso j hj.1⟩
    have hBPc : BP.card ≤ k - D.card := by
      have := card_le_card hBP; rw [card_attachFin, Nat.card_Ico] at this; omega
    have hsc_inj : ∀ a ∈ BL, ∀ b ∈ BL, scope a = scope b → a = b := by
      intro a ha b hb he
      by_contra hab
      rw [mem_filter] at ha hb
      exact hp a ha.1 b hb.1 hab (Or.inr (Or.inr ⟨ha.2, hb.2, Or.inl he⟩))
    have hsc_D : ∀ a ∈ BL, scope a ∈ D := by
      intro a ha; rw [mem_filter] at ha
      exact ((mem_Sset D _).mp (dec_spec D k hm a ha.2).1).1
    have hBLc : BL.card ≤ D.card := Finset.card_le_card_of_injOn scope (fun a ha => hsc_D a ha)
      (fun a ha b hb he => hsc_inj a ha b hb he)
    have hBLe : BL.card = D.card := by omega
    have hBPe : BP = Pad := by
      apply Finset.eq_of_subset_of_card_le hBP
      rw [card_attachFin, Nat.card_Ico]; omega
    have hsurj : ∀ U ∈ D, ∃ j ∈ BL, scope j = U := by
      intro U hU
      obtain ⟨j, hj, he⟩ := Finset.surj_on_of_inj_on_of_card_le (fun a _ => scope a) (fun a ha => hsc_D a ha)
        (fun a b ha hb he => hsc_inj a ha b hb he) (by omega) U hU
      exact ⟨j, hj, he.symm⟩
    let s : Fin v → Bool := fun i => decide (∃ j ∈ BL, i ∈ scope j ∧ word j i = true)
    have hcons : ∀ j ∈ BL, ∀ i ∈ scope j, s i = word j i := by
      intro j hj i hi
      cases hw : word j i
      · simp only [s, decide_eq_false_iff_not, not_exists, not_and]
        intro j' hj' hi' hw'
        have hjj : j ≠ j' := by rintro rfl; rw [hw] at hw'; exact Bool.false_ne_true hw'
        rw [mem_filter] at hj hj'
        exact hp j hj.1 j' hj'.1 hjj (Or.inr (Or.inr ⟨hj.2, hj'.2, Or.inr ⟨i, hi, hi', by rw [hw, hw']; exact Bool.false_ne_true⟩⟩))
      · simp only [s, decide_eq_true_eq]; exact ⟨j, hj, hi, hw⟩
    refine ⟨s, ?_⟩
    ext x
    constructor
    · intro hx
      by_cases hxl : x.val < m
      · have hx' := (hmemlive x hxl s).mp hx
        obtain ⟨j, hj, hjs⟩ := hsurj (scope x) ((mem_Sset D _).mp (dec_spec D k hm x hxl).1).1
        have hjm := (mem_filter.mp hj).2
        have hje : j ∈ enc0 s := (hmemlive j hjm s).mpr (hcons j hj)
        have e1 := hlvlb s x hxl hx
        have e2 := hlvlb s j hjm hje
        rw [hjs] at e2
        rw [e1, ← e2]; exact (mem_filter.mp hj).1
      · simp only [enc0, mem_union] at hx
        rcases hx with h | h
        · exact absurd (himg s x h).1 hxl
        · rw [← hBPe] at h; exact (mem_filter.mp h).1
    · intro hx
      by_cases hxl : x.val < m
      · exact (hmemlive x hxl s).mpr (hcons x (mem_filter.mpr ⟨hx, hxl⟩))
      · have : x ∈ BP := mem_filter.mpr ⟨hx, hxl⟩
        rw [hBPe] at this
        exact mem_union_right _ this
  refine ⟨N2, ⟨enc0, hinj⟩, lab, ?_, ?_, ?_, ?_⟩
  · intro p hp; exact (mem_filter.mp hp).2.1
  · have h0 : (0 : ℕ) < 2*k+1 := by omega
    have h1 : 2*k < 2*k+1 := by omega
    refine ⟨(⟨0, h0⟩, ⟨2*k, h1⟩), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · show (0 : ℕ) < 2*k; omega
    · exact Or.inr (Or.inl (by show m + (k - D.card) ≤ 2*k; omega))
  · intro B
    constructor
    · rintro ⟨hB, hno⟩
      exact fwd B hB hno
    · rintro ⟨s, rfl⟩
      refine ⟨hcard s, ?_⟩
      rintro p hp ⟨h1, h2⟩
      have hp' := (mem_filter.mp hp).2
      have hv : ∀ j ∈ enc0 s, j.val < m + (k - D.card) := by
        intro j hj
        simp only [enc0, mem_union] at hj
        rcases hj with h | h
        · have := (himg s j h).1; omega
        · rw [hPad] at h; omega
      rcases hp'.2 with h | h | ⟨hl1, hl2, h3 | ⟨i, hi, hi', hw⟩⟩
      · have := hv _ h1; omega
      · have := hv _ h2; omega
      · have e1 := hlvlb s _ hl1 h1
        have e2 := hlvlb s _ hl2 h2
        rw [h3] at e1
        exact (ne_of_lt hp'.1) (e1.trans e2.symm)
      · have c1 := (hmemlive _ hl1 s).mp h1 i hi
        have c2 := (hmemlive _ hl2 s).mp h2 i hi'
        exact hw (c1.symm.trans c2)
  · intro U hU Y hY s
    have hl := labS_spec D k hm (U, Y) ((mem_Sset D _).mpr ⟨hU, hY⟩)
    refine (hmemlive _ hl.1 s).trans ?_
    show (∀ i ∈ (dec D k (labS D k hm (U, Y))).1, s i = decide (i ∈ (dec D k (labS D k hm (U, Y))).2)) ↔ _
    rw [hl.2]

theorem upperB (v : ℕ) (E : Finset (Finset (Fin v))) (hE : ∀ e ∈ E, e.card = 2) (A : Finset (Finset (Fin v)))
    (hA1 : ∀ U ∈ A, U.card = 3 ∧ U.powersetCard 2 ⊆ E)
    (hA2 : ∀ U ∈ A, ∀ V ∈ A, U ≠ V → ∀ x ∈ U, ∀ y ∈ U, x ∈ V → y ∈ V → x = y)
    (k : ℕ) (hk2 : 2 ≤ k) (hk : 4 * (E.card - A.card) + 2 * v < k) :
    ∃ (N2 : Finset (Fin (2*k+1) × Fin (2*k+1))) (enc : (Fin v → Bool) ↪ Finset (Fin (2*k+1)))
      (live : Finset (Fin (2*k+1))),
      (∀ p ∈ N2, p.1 < p.2) ∧ N2.Nonempty ∧
      (∀ B : Finset (Fin (2*k+1)), (B.card = k ∧ ∀ p ∈ N2, ¬ (p.1 ∈ B ∧ p.2 ∈ B)) ↔ ∃ s, enc s = B) ∧
      live.card ≤ 4 * (E.card - A.card) ∧
      ∀ X ∈ E, ∀ pat : Fin v → Bool, ∃ bad ⊆ live, bad.card ≤ 2 ∧
        ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad := by
  classical
  let cov : Finset (Finset (Fin v)) := A.biUnion (fun U => U.powersetCard 2)
  have hcovE : cov ⊆ E := by
    intro X hX; obtain ⟨U, hU, hXU⟩ := mem_biUnion.mp hX; exact (hA1 U hU).2 hXU
  have hcovc : cov.card = A.card * 3 := by
    rw [card_biUnion]
    · exact sum_const_nat (fun U hU => by rw [card_powersetCard, (hA1 U hU).1]; rfl)
    · intro U hU V hV hUV
      rw [Function.onFun, disjoint_left]
      intro X hXU hXV
      rw [mem_powersetCard] at hXU hXV
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hXU.2
      exact hxy (hA2 U hU V hV hUV x (hXU.1 (mem_insert_self _ _)) y (hXU.1 (by simp))
        (hXV.1 (mem_insert_self _ _)) (hXV.1 (by simp)))
  let Eu := E \ cov
  have hEuc : Eu.card = E.card - A.card * 3 := by rw [card_sdiff_of_subset hcovE, hcovc]
  have h3A : A.card * 3 ≤ E.card := by rw [← hcovc]; exact card_le_card hcovE
  let iso : Finset (Fin v) := univ.filter (fun i => ∀ e ∈ E, i ∉ e)
  let Si : Finset (Finset (Fin v)) := iso.image (fun i => {i})
  let Dp := A ∪ Eu
  let D := Dp ∪ Si
  have hAEu : Disjoint A Eu := by
    rw [disjoint_left]; intro U hU hU'
    have h1 := (hA1 U hU).1; have h2 := hE U (mem_sdiff.mp hU').1; omega
  have hDpSi : Disjoint Dp Si := by
    rw [disjoint_left]; intro U hU hU'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hU'
    rcases mem_union.mp hU with h | h
    · have := (hA1 _ h).1; rw [card_singleton] at this; omega
    · have := hE _ (mem_sdiff.mp h).1; rw [card_singleton] at this; omega
  have hsumDp : ∑ U ∈ Dp, 2^U.card = 4 * (E.card - A.card) := by
    rw [sum_union hAEu, sum_const_nat (m := 8) (fun U hU => by simp [(hA1 U hU).1]),
      sum_const_nat (m := 4) (fun U hU => by simp [hE U (mem_sdiff.mp hU).1]), hEuc]
    omega
  have hsumSi : ∑ U ∈ Si, 2^U.card ≤ 2 * v := by
    rw [sum_image (fun i _ j _ h => singleton_injective h)]
    simp only [card_singleton, pow_one, sum_const, smul_eq_mul]
    have : iso.card ≤ v := by have := card_le_univ iso; rwa [Fintype.card_fin] at this
    omega
  have hsumD : ∑ U ∈ D, 2^U.card < k := by
    rw [sum_union hDpSi, hsumDp]; omega
  have hcov : ∀ i : Fin v, ∃ U ∈ D, i ∈ U := by
    intro i
    by_cases hi : ∀ e ∈ E, i ∉ e
    · exact ⟨{i}, mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩),
        mem_singleton_self i⟩
    · obtain ⟨e, he, hie⟩ : ∃ e ∈ E, i ∈ e := by
        by_contra hc; exact hi (fun e he hie => hc ⟨e, he, hie⟩)
      by_cases hec : e ∈ cov
      · obtain ⟨U, hU, hXU⟩ := mem_biUnion.mp hec
        exact ⟨U, mem_union_left _ (mem_union_left _ hU), (mem_powersetCard.mp hXU).1 hie⟩
      · exact ⟨e, mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨he, hec⟩)), hie⟩
  obtain ⟨N2, enc, lab, hN, hNe, hcl, hlab⟩ := clique2 v D hcov k hk2 hsumD
  refine ⟨N2, enc, (Sset Dp).image lab, hN, hNe, hcl, ?_, ?_⟩
  · calc ((Sset Dp).image lab).card ≤ (Sset Dp).card := card_image_le
      _ = 4 * (E.card - A.card) := by rw [card_Sset, hsumDp]
  · intro X hX pat
    obtain ⟨U, hUDp, hXU, hUc⟩ : ∃ U ∈ Dp, X ⊆ U ∧ U.card ≤ 3 := by
      by_cases hXc : X ∈ cov
      · obtain ⟨U, hU, hXU⟩ := mem_biUnion.mp hXc
        exact ⟨U, mem_union_left _ hU, (mem_powersetCard.mp hXU).1, (hA1 U hU).1.le⟩
      · exact ⟨X, mem_union_right _ (mem_sdiff.mpr ⟨hX, hXc⟩), subset_refl _, by rw [hE X hX]; omega⟩
    have hUD : U ∈ D := mem_union_left _ hUDp
    let Ys := U.powerset.filter (fun Y => ∀ i ∈ X, (i ∈ Y ↔ pat i = true))
    refine ⟨Ys.image (fun Y => lab (U, Y)), ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hj
      exact mem_image.mpr ⟨(U, Y), (mem_Sset Dp _).mpr ⟨hUDp, mem_powerset.mp (mem_filter.mp hY).1⟩, rfl⟩
    · refine card_image_le.trans ?_
      have h1 : Ys.card ≤ (U \ X).powerset.card := by
        apply card_le_card_of_injOn (fun Y => Y \ X)
        · intro Y hY
          exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hY).1) (subset_refl _))
        · intro Y hY Y' hY' he
          have hY1 := (mem_filter.mp hY).2
          have hY2 := (mem_filter.mp hY').2
          ext i
          by_cases hi : i ∈ X
          · rw [hY1 i hi, hY2 i hi]
          · have := congrArg (fun Z => i ∈ Z) he
            simp only [mem_sdiff, hi, not_false_eq_true, and_true, eq_iff_iff] at this
            exact this
      rw [card_powerset, card_sdiff_of_subset hXU, hE X hX] at h1
      calc Ys.card ≤ 2^(U.card - 2) := h1
        _ ≤ 2^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 := by norm_num
    · intro s
      constructor
      · intro hs hdisj
        apply disjoint_left.mp hdisj ((hlab U hUD (U.filter (fun i => s i = true)) (filter_subset _ _) s).mpr ?_)
        · refine mem_image.mpr ⟨U.filter (fun i => s i = true), mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩, rfl⟩
          intro i hi; simp only [mem_filter, hXU hi, true_and]; rw [hs i hi]
        · intro i hi; simp only [mem_filter, hi, true_and]; cases s i <;> simp
      · intro hnd i hi
        obtain ⟨j, hj1, hj2⟩ := not_disjoint_iff.mp hnd
        obtain ⟨Y, hY, rfl⟩ := mem_image.mp hj2
        have h1 := (hlab U hUD Y (mem_powerset.mp (mem_filter.mp hY).1) s).mp hj1 i (hXU hi)
        have h2 := (mem_filter.mp hY).2 i hi
        rw [h1]
        cases hp : pat i <;> simp_all


theorem pc2card {α : Type} [DecidableEq α] (V : Finset α) (hV : V.card = 3) : (V.powersetCard 2).card = 3 := by
  rw [card_powersetCard, hV]; rfl

theorem sumErase {α : Type} [DecidableEq α] (c : Finset α → ℕ) (t : ℕ) (V : Finset α) (hV : V.card = 3)
    (H1 : ∀ X ∈ V.powersetCard 2, 2 * c X ≤ t) (X : Finset α) (hX : X ∈ V.powersetCard 2) :
    ∑ Y ∈ (V.powersetCard 2).erase X, c Y ≤ t := by
  have h2 : ((V.powersetCard 2).erase X).card = 2 := by rw [card_erase_of_mem hX, pc2card V hV]
  have : 2 * ∑ Y ∈ (V.powersetCard 2).erase X, c Y ≤ 2 * t := by
    rw [mul_sum]
    calc ∑ Y ∈ (V.powersetCard 2).erase X, 2 * c Y ≤ ∑ Y ∈ (V.powersetCard 2).erase X, t :=
          sum_le_sum (fun Y hY => H1 Y (mem_of_mem_erase hY))
      _ = 2 * t := by rw [sum_const, h2, smul_eq_mul]
  omega

def dfn {α : Type} (c : Finset α → Finset α → ℕ) (t : Finset α → ℕ) (V : Finset α) : ℤ :=
  (∑ X ∈ V.powersetCard 2, (c V X : ℤ)) - t V

theorem pcl {α : Type} [DecidableEq α] (c : Finset α → Finset α → ℕ) (t : Finset α → ℕ)
    (H1 : ∀ V : Finset α, V.card = 3 → ∀ X ∈ V.powersetCard 2, 2 * c V X ≤ t V)
    (H2 : ∀ V : Finset α, V.card = 3 → t V ≤ 7 → ∀ X ∈ V.powersetCard 2, 1 ≤ c V X →
      ∑ Y ∈ (V.powersetCard 2).erase X, c V Y + 1 ≤ t V) :
    ∀ 𝒯 : Finset (Finset α), (∀ V ∈ 𝒯, V.card = 3) →
    (∀ X : Finset α, X.card = 2 → ∑ V ∈ 𝒯.filter (fun V => X ⊆ V), c V X ≤ 4) →
    ∃ A ⊆ 𝒯, (∀ U ∈ A, ∀ V ∈ A, U ≠ V → (U ∩ V).card ≤ 1) ∧
      (∀ V ∈ A, 0 < dfn c t V) ∧ ∑ V ∈ 𝒯, dfn c t V ≤ 4 * A.card := by
  intro 𝒯
  induction 𝒯 using Finset.strongInduction with
  | H 𝒯 ih =>
  intro h𝒯 H3
  have hF1 : ∀ V, V.card = 3 → ∀ X ∈ V.powersetCard 2, dfn c t V ≤ c V X := by
    intro V hV X hX
    have h := sumErase (c V) (t V) V hV (H1 V hV) X hX
    have e := add_sum_erase (V.powersetCard 2) (fun Y => (c V Y : ℤ)) hX
    have h' : (∑ Y ∈ (V.powersetCard 2).erase X, (c V Y : ℤ)) ≤ t V := by exact_mod_cast h
    unfold dfn; linarith
  have hF2 : ∀ V, V.card = 3 → t V ≤ 7 → ∀ X ∈ V.powersetCard 2, 0 < dfn c t V → dfn c t V ≤ c V X - 1 := by
    intro V hV h7 X hX hpos
    have h1 : 1 ≤ c V X := by have := hF1 V hV X hX; omega
    have h := H2 V hV h7 X hX h1
    have e := add_sum_erase (V.powersetCard 2) (fun Y => (c V Y : ℤ)) hX
    have h' : (∑ Y ∈ (V.powersetCard 2).erase X, (c V Y : ℤ)) + 1 ≤ t V := by exact_mod_cast h
    unfold dfn; linarith
  by_cases hpos : ∃ V ∈ 𝒯, 0 < dfn c t V
  swap
  · refine ⟨∅, empty_subset _, by simp, by simp, ?_⟩
    simp only [card_empty, Nat.cast_zero, mul_zero]
    apply sum_nonpos
    intro V hV; by_contra h; exact hpos ⟨V, hV, by omega⟩
  obtain ⟨V, hV𝒯, hVpos, hVcase⟩ : ∃ V ∈ 𝒯, 0 < dfn c t V ∧ (8 ≤ t V ∨ ∀ W ∈ 𝒯, 0 < dfn c t W → t W ≤ 7) := by
    by_cases hfull : ∃ V ∈ 𝒯, 0 < dfn c t V ∧ 8 ≤ t V
    · obtain ⟨V, hV, h1, h2⟩ := hfull; exact ⟨V, hV, h1, Or.inl h2⟩
    · obtain ⟨V, hV, h1⟩ := hpos
      refine ⟨V, hV, h1, Or.inr ?_⟩
      intro W hW hWp; by_contra h; exact hfull ⟨W, hW, hWp, by omega⟩
  have hV3 := h𝒯 V hV𝒯
  have hVV : (V ∩ V).card = 3 := by rw [inter_self, hV3]
  have hsub : 𝒯.filter (fun W => ¬ 2 ≤ (V ∩ W).card) ⊂ 𝒯 := by
    refine ⟨filter_subset _ _, fun h => ?_⟩
    have := (mem_filter.mp (h hV𝒯)).2
    omega
  obtain ⟨A', hA'sub, hA'pw, hA'pos, hA'sum⟩ := ih _ hsub (fun W hW => h𝒯 W (mem_filter.mp hW).1)
    (fun X hX => le_trans (sum_le_sum_of_subset (filter_subset_filter _ (filter_subset _ _))) (H3 X hX))
  have hVA' : V ∉ A' := fun h => by
    have := (mem_filter.mp (hA'sub h)).2; omega
  let N := 𝒯.filter (fun W => 2 ≤ (V ∩ W).card)
  have hVN : V ∈ N := mem_filter.mpr ⟨hV𝒯, by omega⟩
  let g : Finset α → ℤ := fun W => max (dfn c t W) 0
  have hg0 : ∀ W, 0 ≤ g W := fun W => le_max_right _ _
  have hX4 : ∀ X ∈ V.powersetCard 2, ∑ W ∈ (𝒯.filter (fun W => X ⊆ W)).erase V, (c W X : ℤ) ≤ 4 - c V X := by
    intro X hX
    have hmem : V ∈ 𝒯.filter (fun W => X ⊆ W) := mem_filter.mpr ⟨hV𝒯, (mem_powersetCard.mp hX).1⟩
    have e := add_sum_erase (𝒯.filter (fun W => X ⊆ W)) (fun W => (c W X : ℤ)) hmem
    have h := H3 X (mem_powersetCard.mp hX).2
    have h' : (∑ W ∈ 𝒯.filter (fun W => X ⊆ W), (c W X : ℤ)) ≤ 4 := by exact_mod_cast h
    linarith
  have hcover : ∑ W ∈ N.erase V, g W ≤
      ∑ X ∈ V.powersetCard 2, ∑ W ∈ (𝒯.filter (fun W => X ⊆ W)).erase V, g W := by
    calc ∑ W ∈ N.erase V, g W ≤ ∑ X ∈ V.powersetCard 2, ∑ W ∈ (N.erase V).filter (fun W => X ⊆ W), g W := by
          simp only [sum_filter]
          rw [sum_comm]
          apply sum_le_sum
          intro W hW
          obtain ⟨X0, hX0, hX0W⟩ : ∃ X0 ∈ V.powersetCard 2, X0 ⊆ W := by
            have h2 : 2 ≤ (V ∩ W).card := (mem_filter.mp (mem_of_mem_erase hW)).2
            obtain ⟨X0, hX0s, hX0c⟩ := exists_subset_card_eq h2
            exact ⟨X0, mem_powersetCard.mpr ⟨hX0s.trans inter_subset_left, hX0c⟩, hX0s.trans inter_subset_right⟩
          calc g W = if X0 ⊆ W then g W else 0 := by rw [if_pos hX0W]
            _ ≤ ∑ X ∈ V.powersetCard 2, if X ⊆ W then g W else 0 :=
              single_le_sum (f := fun X => if X ⊆ W then g W else 0)
                (fun X _ => by split_ifs; exact hg0 W; exact le_refl _) hX0
      _ ≤ ∑ X ∈ V.powersetCard 2, ∑ W ∈ (𝒯.filter (fun W => X ⊆ W)).erase V, g W := by
          apply sum_le_sum; intro X _
          apply sum_le_sum_of_subset_of_nonneg
          · intro W hW
            rw [mem_filter] at hW
            exact mem_erase.mpr ⟨(mem_erase.mp hW.1).1, mem_filter.mpr ⟨(mem_filter.mp (mem_of_mem_erase hW.1)).1, hW.2⟩⟩
          · intro W _ _; exact hg0 W
  have hsplit : ∑ W ∈ N, dfn c t W ≤ dfn c t V + ∑ W ∈ N.erase V, g W := by
    rw [← add_sum_erase N _ hVN]
    have : ∑ W ∈ N.erase V, dfn c t W ≤ ∑ W ∈ N.erase V, g W := sum_le_sum (fun W _ => le_max_left _ _)
    linarith
  have hpc := pc2card V hV3
  have hkey : ∑ W ∈ N, dfn c t W ≤ 4 := by
    rcases hVcase with hfull | hnf
    · have hb : ∀ X ∈ V.powersetCard 2, ∑ W ∈ (𝒯.filter (fun W => X ⊆ W)).erase V, g W ≤ 4 - c V X := by
        intro X hX
        refine le_trans (sum_le_sum (fun W hW => ?_)) (hX4 X hX)
        have hW' := mem_of_mem_erase hW
        have hW3 := h𝒯 W (mem_filter.mp hW').1
        have hXW : X ∈ W.powersetCard 2 :=
          mem_powersetCard.mpr ⟨(mem_filter.mp hW').2, (mem_powersetCard.mp hX).2⟩
        exact max_le (hF1 W hW3 X hXW) (Nat.cast_nonneg _)
      have hs := sum_le_sum hb
      have e : ∑ X ∈ V.powersetCard 2, ((4:ℤ) - c V X) = 12 - ∑ X ∈ V.powersetCard 2, (c V X : ℤ) := by
        rw [sum_sub_distrib, sum_const, hpc]; norm_num
      have ht : (8:ℤ) ≤ t V := by exact_mod_cast hfull
      unfold dfn at hsplit ⊢
      linarith
    · have hV7 : t V ≤ 7 := hnf V hV𝒯 hVpos
      have hb : ∀ X ∈ V.powersetCard 2, ∑ W ∈ (𝒯.filter (fun W => X ⊆ W)).erase V, g W ≤ 3 - c V X := by
        intro X hX
        have hcV : 2 * c V X ≤ t V := H1 V hV3 X hX
        have hcV3 : c V X ≤ 3 := by omega
        have hcV' : (c V X : ℤ) ≤ 3 := by exact_mod_cast hcV3
        have hgW : ∀ W ∈ (𝒯.filter (fun W => X ⊆ W)).erase V, g W ≤ c W X := by
          intro W hW
          have hW' := mem_of_mem_erase hW
          have hW3 := h𝒯 W (mem_filter.mp hW').1
          have hXW : X ∈ W.powersetCard 2 :=
            mem_powersetCard.mpr ⟨(mem_filter.mp hW').2, (mem_powersetCard.mp hX).2⟩
          exact max_le (hF1 W hW3 X hXW) (Nat.cast_nonneg _)
        by_cases hS : ∃ W ∈ (𝒯.filter (fun W => X ⊆ W)).erase V, 0 < dfn c t W
        · obtain ⟨W0, hW0, hW0p⟩ := hS
          have hW0' := mem_of_mem_erase hW0
          have hW03 := h𝒯 W0 (mem_filter.mp hW0').1
          have hXW0 : X ∈ W0.powersetCard 2 :=
            mem_powersetCard.mpr ⟨(mem_filter.mp hW0').2, (mem_powersetCard.mp hX).2⟩
          have hg0' : g W0 ≤ c W0 X - 1 := by
            have := hF2 W0 hW03 (hnf W0 (mem_filter.mp hW0').1 hW0p) X hXW0 hW0p
            exact max_le this (by have := hF1 W0 hW03 X hXW0; linarith)
          rw [← add_sum_erase _ g hW0]
          have h1 : ∑ W ∈ ((𝒯.filter (fun W => X ⊆ W)).erase V).erase W0, g W ≤
              ∑ W ∈ ((𝒯.filter (fun W => X ⊆ W)).erase V).erase W0, (c W X : ℤ) :=
            sum_le_sum (fun W hW => hgW W (mem_of_mem_erase hW))
          have e := add_sum_erase _ (fun W => (c W X : ℤ)) hW0
          have := hX4 X hX
          linarith
        · have : ∑ W ∈ (𝒯.filter (fun W => X ⊆ W)).erase V, g W = 0 := by
            apply sum_eq_zero
            intro W hW
            have : ¬ 0 < dfn c t W := fun h => hS ⟨W, hW, h⟩
            exact max_eq_right (by omega)
          rw [this]; linarith
      have hs := sum_le_sum hb
      have e : ∑ X ∈ V.powersetCard 2, ((3:ℤ) - c V X) = 9 - ∑ X ∈ V.powersetCard 2, (c V X : ℤ) := by
        rw [sum_sub_distrib, sum_const, hpc]; norm_num
      have hc2 : ∀ X ∈ V.powersetCard 2, 2 ≤ c V X := by
        intro X hX
        have := hF2 V hV3 hV7 X hX hVpos
        have : (2:ℤ) ≤ c V X := by linarith
        exact_mod_cast this
      obtain ⟨X0, hX0⟩ : (V.powersetCard 2).Nonempty := by rw [← card_pos, hpc]; norm_num
      have hX01 : 1 ≤ c V X0 := le_trans (by norm_num) (hc2 X0 hX0)
      have h2 := H2 V hV3 hV7 X0 hX0 hX01
      have h4 : 4 ≤ ∑ Y ∈ (V.powersetCard 2).erase X0, c V Y := by
        have hc : ((V.powersetCard 2).erase X0).card = 2 := by rw [card_erase_of_mem hX0, hpc]
        calc 4 = ∑ Y ∈ (V.powersetCard 2).erase X0, 2 := by rw [sum_const, hc]; rfl
          _ ≤ _ := sum_le_sum (fun Y hY => hc2 Y (mem_of_mem_erase hY))
      have ht : (5:ℤ) ≤ t V := by exact_mod_cast (by omega : 5 ≤ t V)
      unfold dfn at hsplit ⊢
      linarith
  refine ⟨insert V A', insert_subset hV𝒯 (hA'sub.trans (filter_subset _ _)), ?_, ?_, ?_⟩
  · intro U hU W hW hUW
    rcases mem_insert.mp hU with rfl | hU' <;> rcases mem_insert.mp hW with rfl | hW'
    · exact absurd rfl hUW
    · have := (mem_filter.mp (hA'sub hW')).2; omega
    · have := (mem_filter.mp (hA'sub hU')).2; rw [inter_comm]; omega
    · exact hA'pw U hU' W hW' hUW
  · intro W hW
    rcases mem_insert.mp hW with rfl | hW'
    · exact hVpos
    · exact hA'pos W hW'
  · rw [card_insert_of_notMem hVA', ← sum_filter_add_sum_filter_not 𝒯 (fun W => 2 ≤ (V ∩ W).card)]
    push_cast
    linarith


theorem two_mem {β : Type} [DecidableEq β] (s : Finset β) (h : s.card ≤ 2) (a b : β) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : ∀ x ∈ s, x = a ∨ x = b := by
  intro x hx
  by_contra hc
  rw [not_or] at hc
  have h3 : ({a, b, x} : Finset β).card = 3 :=
    card_eq_three.mpr ⟨a, b, x, hab, Ne.symm hc.1, Ne.symm hc.2, rfl⟩
  have hsub : ({a, b, x} : Finset β) ⊆ s := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with h | h | h <;> rw [h] <;> assumption
  have := card_le_card hsub
  omega

theorem typeC {v K : ℕ} (E : Finset (Finset (Fin v))) (hE : ∀ e ∈ E, e.card = 2)
    (enc : (Fin v → Bool) → Finset (Fin K)) (Bd : Finset (Fin v) × Finset (Fin v) → Finset (Fin K))
    (Q2 : ∀ d ∈ Sset E, (Bd d).card ≤ 2)
    (Q3 : ∀ d ∈ Sset E, ∀ s, (∀ i ∈ d.1, s i = decide (i ∈ d.2)) ↔ ∃ l ∈ Bd d, l ∈ enc s)
    (d : Finset (Fin v) × Finset (Fin v)) (hd : d ∈ Sset E)
    (hC : ∀ l ∈ Bd d, ∃ d' ∈ Sset E, l ∈ Bd d' ∧ d'.1 ≠ d.1) :
    ∃ c : Fin v, c ∉ d.1 ∧ 2 ≤ (Bd d).card ∧ ∀ l ∈ Bd d, ∃ β : Bool, ∀ s,
      l ∈ enc s ↔ ((∀ i ∈ d.1, s i = decide (i ∈ d.2)) ∧ s c = β) := by
  classical
  have hd1 : d.1 ∈ E := ((mem_Sset E d).mp hd).1
  have hout : ∀ l ∈ Bd d, ∃ a : Fin v, a ∉ d.1 ∧ ∃ β : Bool, ∀ s, l ∈ enc s → s a = β := by
    intro l hl
    obtain ⟨d', hd', hl', hne⟩ := hC l hl
    have hd'1 : d'.1 ∈ E := ((mem_Sset E d').mp hd').1
    have hns : ¬ d'.1 ⊆ d.1 := fun h => hne (eq_of_subset_of_card_le h (by rw [hE _ hd1, hE _ hd'1]))
    obtain ⟨a, ha, ha'⟩ := not_subset.mp hns
    refine ⟨a, ha', decide (a ∈ d'.2), fun s hs => ?_⟩
    exact ((Q3 d' hd' s).mpr ⟨l, hl', hs⟩) a ha
  have hag0 : ∀ i ∈ d.1, (fun i => decide (i ∈ d.2)) i = decide (i ∈ d.2) := fun i _ => rfl
  obtain ⟨l1, hl1, hl1s⟩ := (Q3 d hd _).mp hag0
  obtain ⟨a1, ha1, β1, hβ1⟩ := hout l1 hl1
  have hagp1 : ∀ i ∈ d.1, Function.update (fun i => decide (i ∈ d.2)) a1 (!β1) i = decide (i ∈ d.2) := by
    intro i hi
    have : i ≠ a1 := fun h => ha1 (h ▸ hi)
    rw [Function.update_of_ne this]
  obtain ⟨l2, hl2, hl2p⟩ := (Q3 d hd _).mp hagp1
  have hp1a : Function.update (fun i => decide (i ∈ d.2)) a1 (!β1) a1 = !β1 := Function.update_self _ _ _
  have hl12 : l1 ≠ l2 := by
    intro h
    rw [← h] at hl2p
    have := hβ1 _ hl2p
    rw [hp1a] at this
    cases β1 <;> simp at this
  obtain ⟨a2, ha2, β2, hβ2⟩ := hout l2 hl2
  have hboth := two_mem (Bd d) (Q2 d hd) l1 l2 hl1 hl2 hl12
  have ha12 : a2 = a1 := by
    by_contra hne
    have hagp2 : ∀ i ∈ d.1, Function.update (Function.update (fun i => decide (i ∈ d.2)) a1 (!β1)) a2 (!β2) i
        = decide (i ∈ d.2) := by
      intro i hi
      have : i ≠ a2 := fun h => ha2 (h ▸ hi)
      rw [Function.update_of_ne this]; exact hagp1 i hi
    obtain ⟨l, hl, hlp⟩ := (Q3 d hd _).mp hagp2
    rcases hboth l hl with h | h
    · rw [h] at hlp
      have := hβ1 _ hlp
      rw [Function.update_of_ne (Ne.symm hne), hp1a] at this
      cases β1 <;> simp at this
    · rw [h] at hlp
      have := hβ2 _ hlp
      rw [Function.update_self] at this
      cases β2 <;> simp at this
  have hβ2' : ∀ s, l2 ∈ enc s → s a1 = β2 := fun s hs => ha12 ▸ hβ2 s hs
  have hβ21 : β2 = !β1 := by have := hβ2' _ hl2p; rw [hp1a] at this; exact this.symm
  have P1 : ∀ s, l1 ∈ enc s ↔ ((∀ i ∈ d.1, s i = decide (i ∈ d.2)) ∧ s a1 = β1) := by
    intro s
    refine ⟨fun hs => ⟨(Q3 d hd s).mpr ⟨l1, hl1, hs⟩, hβ1 s hs⟩, fun ⟨hag, hsa⟩ => ?_⟩
    obtain ⟨l', hl', hl's⟩ := (Q3 d hd s).mp hag
    rcases hboth l' hl' with h | h
    · rw [h] at hl's; exact hl's
    · rw [h] at hl's
      have := hβ2' s hl's; rw [hsa, hβ21] at this; cases β1 <;> simp at this
  have P2 : ∀ s, l2 ∈ enc s ↔ ((∀ i ∈ d.1, s i = decide (i ∈ d.2)) ∧ s a1 = β2) := by
    intro s
    refine ⟨fun hs => ⟨(Q3 d hd s).mpr ⟨l2, hl2, hs⟩, hβ2' s hs⟩, fun ⟨hag, hsa⟩ => ?_⟩
    obtain ⟨l', hl', hl's⟩ := (Q3 d hd s).mp hag
    rcases hboth l' hl' with h | h
    · rw [h] at hl's
      have := hβ1 s hl's; rw [hsa, hβ21] at this; cases β1 <;> simp at this
    · rw [h] at hl's; exact hl's
  refine ⟨a1, ha1, ?_, ?_⟩
  · have hsub : ({l1, l2} : Finset (Fin K)) ⊆ Bd d := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with h | h <;> rw [h] <;> assumption
    have h2 := card_le_card hsub
    rwa [card_pair hl12] at h2
  · intro l hl
    rcases hboth l hl with h | h
    · exact ⟨β1, by rw [h]; exact P1⟩
    · exact ⟨β2, by rw [h]; exact P2⟩


theorem lowerC (v : ℕ) (E : Finset (Finset (Fin v))) (hE : ∀ e ∈ E, e.card = 2) (K : ℕ)
    (enc : (Fin v → Bool) → Finset (Fin K)) (live : Finset (Fin K))
    (Bd : Finset (Fin v) × Finset (Fin v) → Finset (Fin K))
    (Q1 : ∀ d ∈ Sset E, Bd d ⊆ live)
    (Q2 : ∀ d ∈ Sset E, (Bd d).card ≤ 2)
    (Q3 : ∀ d ∈ Sset E, ∀ s, (∀ i ∈ d.1, s i = decide (i ∈ d.2)) ↔ ∃ l ∈ Bd d, l ∈ enc s)
    (Q4 : ∀ d ∈ Sset E, ∀ l ∈ Bd d, ∃ s, l ∈ enc s) :
    ∃ A : Finset (Finset (Fin v)), (∀ U ∈ A, U.card = 3 ∧ U.powersetCard 2 ⊆ E) ∧
      (∀ U ∈ A, ∀ V ∈ A, U ≠ V → (U ∩ V).card ≤ 1) ∧
      4 * E.card ≤ live.card + 4 * A.card := by
  classical
  rcases E.eq_empty_or_nonempty with hE0 | ⟨e0, he0⟩
  · exact ⟨∅, by simp, by simp, by simp [hE0]⟩
  obtain ⟨i0, -⟩ : e0.Nonempty := card_pos.mp (by rw [hE e0 he0]; norm_num)
  have hS0 : (e0, ∅) ∈ Sset E := (mem_Sset E _).mpr ⟨he0, empty_subset _⟩
  obtain ⟨l0, -, -⟩ := (Q3 _ hS0 (fun _ => false)).mp (by intro i _; simp)
  have PU : ∀ d ∈ Sset E, ∀ d' ∈ Sset E, d.1 = d'.1 → ∀ l ∈ Bd d, l ∈ Bd d' → d = d' := by
    intro d hd d' hd' h1 l hl hl'
    obtain ⟨s, hs⟩ := Q4 d hd l hl
    have a1 := (Q3 d hd s).mpr ⟨l, hl, hs⟩
    have a2 := (Q3 d' hd' s).mpr ⟨l, hl', hs⟩
    have s1 := ((mem_Sset E d).mp hd).2
    have s2 := ((mem_Sset E d').mp hd').2
    refine Prod.ext h1 ?_
    ext i
    by_cases hi : i ∈ d.1
    · have e1 := a1 i hi
      have e2 := a2 i (by rw [← h1]; exact hi)
      rw [e1] at e2
      simpa using e2
    · constructor
      · intro h; exact absurd (s1 h) hi
      · intro h; exact absurd (by rw [h1]; exact s2 h) hi
  have hd1E : ∀ d ∈ Sset E, d.1 ∈ E := fun d hd => ((mem_Sset E d).mp hd).1
  let isE : Finset (Fin v) × Finset (Fin v) → Prop := fun d => ∃ l ∈ Bd d, ∀ d' ∈ Sset E, l ∈ Bd d' → d'.1 = d.1
  let DE := (Sset E).filter isE
  let DC := (Sset E).filter (fun d => ¬ isE d)
  have hDCS : ∀ d ∈ DC, d ∈ Sset E := fun d hd => (mem_filter.mp hd).1
  have hCs : ∀ d, ∃ c : Fin v, d ∈ DC → c ∉ d.1 ∧ 2 ≤ (Bd d).card ∧ ∀ l ∈ Bd d, ∃ β : Bool, ∀ s,
      l ∈ enc s ↔ ((∀ i ∈ d.1, s i = decide (i ∈ d.2)) ∧ s c = β) := by
    intro d
    by_cases hd : d ∈ DC
    · have hd' := mem_filter.mp hd
      obtain ⟨c, hc⟩ := typeC E hE enc Bd Q2 Q3 d hd'.1 (by
        intro l hl
        by_contra hc
        apply hd'.2
        refine ⟨l, hl, fun d' hd'' hl' => ?_⟩
        by_contra hne
        exact hc ⟨d', hd'', hl', hne⟩)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨i0, fun h => absurd h hd⟩
  choose cc hcc using hCs
  let Vf : Finset (Fin v) × Finset (Fin v) → Finset (Fin v) := fun d => insert (cc d) d.1
  let 𝒯 : Finset (Finset (Fin v)) := (univ : Finset (Fin v)).powersetCard 3
  let U : Finset (Fin v) → Finset (Finset (Fin v) × Finset (Fin v)) := fun V => DC.filter (fun d => Vf d = V)
  let T : Finset (Fin v) → Finset (Fin K) := fun V => (U V).biUnion Bd
  let c : Finset (Fin v) → Finset (Fin v) → ℕ := fun V X => ((U V).filter (fun d => d.1 = X)).card
  let t : Finset (Fin v) → ℕ := fun V => (T V).card
  have hVf3 : ∀ d ∈ DC, (Vf d).card = 3 := by
    intro d hd
    show (insert (cc d) d.1).card = 3
    rw [card_insert_of_notMem (hcc d hd).1, hE _ (hd1E d (hDCS d hd))]
  have hVfT : ∀ d ∈ DC, Vf d ∈ 𝒯 := fun d hd => mem_powersetCard.mpr ⟨subset_univ _, hVf3 d hd⟩
  have hd1V : ∀ d ∈ DC, d.1 ∈ (Vf d).powersetCard 2 := fun d hd =>
    mem_powersetCard.mpr ⟨subset_insert _ _, hE _ (hd1E d (hDCS d hd))⟩
  have hcons : ∀ d ∈ DC, ∀ d' ∈ DC, ∀ l ∈ Bd d, l ∈ Bd d' → Vf d' ⊆ Vf d := by
    intro d hd d' hd' l hl hl' i hi
    by_contra hni
    obtain ⟨β, hβ⟩ := (hcc d hd).2.2 l hl
    obtain ⟨β', hβ'⟩ := (hcc d' hd').2.2 l hl'
    obtain ⟨s, hs⟩ := Q4 d (hDCS d hd) l hl
    have hi1 : i ∉ d.1 := fun h => hni (mem_insert_of_mem h)
    have hi2 : i ≠ cc d := fun h => hni (by rw [h]; exact mem_insert_self _ _)
    have hs' : l ∈ enc (Function.update s i (!s i)) := by
      rw [hβ]
      obtain ⟨h1, h2⟩ := (hβ s).mp hs
      refine ⟨fun j hj => ?_, ?_⟩
      · have : j ≠ i := fun h => hi1 (h ▸ hj)
        rw [Function.update_of_ne this]; exact h1 j hj
      · rw [Function.update_of_ne (Ne.symm hi2)]; exact h2
    obtain ⟨g1, g2⟩ := (hβ' s).mp hs
    obtain ⟨g1', g2'⟩ := (hβ' _).mp hs'
    have hsi : Function.update s i (!s i) i = !s i := Function.update_self _ _ _
    rcases mem_insert.mp hi with h | h
    · rw [h] at hsi g2'
      rw [g2', g2] at hsi
      cases β' <;> simp at hsi
    · have e1 := g1 i h
      have e2 := g1' i h
      rw [e2, ← e1] at hsi
      simp at hsi
  have hVeq : ∀ d ∈ DC, ∀ d' ∈ DC, ∀ l ∈ Bd d, l ∈ Bd d' → Vf d = Vf d' := fun d hd d' hd' l hl hl' =>
    Subset.antisymm (hcons d' hd' d hd l hl' hl) (hcons d hd d' hd' l hl hl')
  have hdisj : ∀ d ∈ Sset E, ∀ d' ∈ Sset E, d.1 = d'.1 → d ≠ d' → Disjoint (Bd d) (Bd d') := by
    intro d hd d' hd' h1 hne
    rw [disjoint_left]; intro l hl hl'; exact hne (PU d hd d' hd' h1 l hl hl')
  have hfib : ∀ V X, 2 * c V X ≤ (((U V).filter (fun d => d.1 = X)).biUnion Bd).card := by
    intro V X
    rw [card_biUnion]
    · calc 2 * c V X = ∑ d ∈ (U V).filter (fun d => d.1 = X), 2 := by
            rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum (fun d hd => (hcc d (mem_filter.mp (mem_filter.mp hd).1).1).2.1)
    · intro d hd d' hd' hne
      exact hdisj d (hDCS d (mem_filter.mp (mem_filter.mp hd).1).1) d'
        (hDCS d' (mem_filter.mp (mem_filter.mp hd').1).1)
        ((mem_filter.mp hd).2.trans (mem_filter.mp hd').2.symm) hne
  have hfibT : ∀ V X, ((U V).filter (fun d => d.1 = X)).biUnion Bd ⊆ T V := by
    intro V X; exact biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _)
  have H1 : ∀ V : Finset (Fin v), V.card = 3 → ∀ X ∈ V.powersetCard 2, 2 * c V X ≤ t V := by
    intro V _ X _
    exact (hfib V X).trans (card_le_card (hfibT V X))
  have H3 : ∀ X : Finset (Fin v), X.card = 2 → ∑ V ∈ 𝒯.filter (fun V => X ⊆ V), c V X ≤ 4 := by
    intro X hX
    have e : ∑ V ∈ 𝒯.filter (fun V => X ⊆ V), c V X =
        ((𝒯.filter (fun V => X ⊆ V)).biUnion (fun V => (U V).filter (fun d => d.1 = X))).card := by
      rw [card_biUnion]
      intro V _ V' _ hne
      rw [Function.onFun, disjoint_left]
      intro d hd hd'
      exact hne ((mem_filter.mp (mem_filter.mp hd).1).2.symm.trans (mem_filter.mp (mem_filter.mp hd').1).2)
    rw [e]
    calc _ ≤ ((Sset E).filter (fun d => d.1 = X)).card := by
          apply card_le_card
          intro d hd
          obtain ⟨V, _, hdV⟩ := mem_biUnion.mp hd
          exact mem_filter.mpr ⟨hDCS d (mem_filter.mp (mem_filter.mp hdV).1).1, (mem_filter.mp hdV).2⟩
      _ ≤ (X.powerset.image (fun Y => (X, Y))).card := by
          apply card_le_card
          intro d hd
          rw [mem_filter] at hd
          refine mem_image.mpr ⟨d.2, mem_powerset.mpr ?_, ?_⟩
          · rw [← hd.2]; exact ((mem_Sset E d).mp hd.1).2
          · rw [← hd.2]
      _ ≤ X.powerset.card := card_image_le
      _ = 4 := by rw [card_powerset, hX]; rfl
  have H2 : ∀ V : Finset (Fin v), V.card = 3 → t V ≤ 7 → ∀ X ∈ V.powersetCard 2, 1 ≤ c V X →
      ∑ Y ∈ (V.powersetCard 2).erase X, c V Y + 1 ≤ t V := by
    intro V hV h7 X hX h1
    by_contra hcon
    have hge : t V ≤ ∑ Y ∈ (V.powersetCard 2).erase X, c V Y := by omega
    have hpc := pc2card V hV
    have hE2 : ((V.powersetCard 2).erase X).card = 2 := by rw [card_erase_of_mem hX, hpc]
    have hcY : ∀ Y ∈ (V.powersetCard 2).erase X, t V ≤ 2 * c V Y := by
      intro Y hY
      have e := add_sum_erase _ (fun Y => c V Y) hY
      have hc1 : (((V.powersetCard 2).erase X).erase Y).card = 1 := by rw [card_erase_of_mem hY, hE2]
      obtain ⟨Z, hZ⟩ := card_eq_one.mp hc1
      have hZm : Z ∈ V.powersetCard 2 := by
        have : Z ∈ ((V.powersetCard 2).erase X).erase Y := by rw [hZ]; exact mem_singleton_self Z
        exact mem_of_mem_erase (mem_of_mem_erase this)
      rw [hZ, sum_singleton] at e
      have := H1 V hV Z hZm
      have := H1 V hV Y (mem_of_mem_erase hY)
      omega
    have hcovY : ∀ Y ∈ (V.powersetCard 2).erase X, ∀ l ∈ T V, ∃ d ∈ U V, d.1 = Y ∧ l ∈ Bd d := by
      intro Y hY l hl
      have heq : ((U V).filter (fun d => d.1 = Y)).biUnion Bd = T V :=
        eq_of_subset_of_card_le (hfibT V Y) (by have h1 := hfib V Y; have h2 := hcY Y hY; show t V ≤ _; omega)
      rw [← heq] at hl
      obtain ⟨d, hd, hld⟩ := mem_biUnion.mp hl
      exact ⟨d, (mem_filter.mp hd).1, (mem_filter.mp hd).2, hld⟩
    obtain ⟨d0, hd0⟩ : ((U V).filter (fun d => d.1 = X)).Nonempty := card_pos.mp (by show 0 < c V X; omega)
    have hd0U := (mem_filter.mp hd0).1
    have hd0X : d0.1 = X := (mem_filter.mp hd0).2
    have hd0C := (mem_filter.mp hd0U).1
    have hd0V : Vf d0 = V := (mem_filter.mp hd0U).2
    have hd0S := hDCS d0 hd0C
    have hx : cc d0 ∉ X := hd0X ▸ (hcc d0 hd0C).1
    have hVx : V = insert (cc d0) X := by rw [← hd0V, ← hd0X]
    have hR0 : ∀ β, ∃ l ∈ T V, l ∈ enc (Function.update (fun i => decide (i ∈ d0.2)) (cc d0) β) := by
      intro β
      have hag : ∀ i ∈ d0.1, Function.update (fun i => decide (i ∈ d0.2)) (cc d0) β i = decide (i ∈ d0.2) := by
        intro i hi
        have : i ≠ cc d0 := fun h => hx (by rw [← h, ← hd0X]; exact hi)
        rw [Function.update_of_ne this]
      obtain ⟨l, hl, hls⟩ := (Q3 d0 hd0S _).mp hag
      exact ⟨l, mem_biUnion.mpr ⟨d0, hd0U, hl⟩, hls⟩
    have hRw : ∀ w ∈ X, ∀ (p : Fin v → Bool) (β : Bool), (∃ l ∈ T V, l ∈ enc p) →
        ∃ l ∈ T V, l ∈ enc (Function.update p w β) := by
      intro w hw p β ⟨l, hl, hlp⟩
      have hwV : w ∈ V := by rw [hVx]; exact mem_insert_of_mem hw
      have hY : V.erase w ∈ (V.powersetCard 2).erase X := by
        refine mem_erase.mpr ⟨fun h => ?_, mem_powersetCard.mpr ⟨erase_subset _ _, ?_⟩⟩
        · have : w ∈ V.erase w := by rw [h]; exact hw
          exact (notMem_erase w V) this
        · rw [card_erase_of_mem hwV, hV]
      obtain ⟨d, hdU, hd1, hld⟩ := hcovY _ hY l hl
      have hdS := hDCS d (mem_filter.mp hdU).1
      have hag := (Q3 d hdS p).mpr ⟨l, hld, hlp⟩
      have hag' : ∀ i ∈ d.1, Function.update p w β i = decide (i ∈ d.2) := by
        intro i hi
        have : i ≠ w := by intro h; rw [hd1, h] at hi; exact (notMem_erase w V) hi
        rw [Function.update_of_ne this]; exact hag i hi
      obtain ⟨l', hl', hl'p⟩ := (Q3 d hdS _).mp hag'
      exact ⟨l', mem_biUnion.mpr ⟨d, hdU, hl'⟩, hl'p⟩
    obtain ⟨a, b, hab, hXab⟩ := card_eq_two.mp (mem_powersetCard.mp hX).2
    have ha : a ∈ X := by rw [hXab]; simp
    have hb : b ∈ X := by rw [hXab]; simp
    have hxa : cc d0 ≠ a := fun h => hx (by rw [h]; exact ha)
    have hxb : cc d0 ≠ b := fun h => hx (by rw [h]; exact hb)
    have hpS : ∀ S : Finset (Fin v), ∃ l ∈ T V, l ∈ enc (fun i => if i ∈ V then decide (i ∈ S) else decide (i ∈ d0.2)) := by
      intro S
      have e : (fun i => if i ∈ V then decide (i ∈ S) else decide (i ∈ d0.2)) =
          Function.update (Function.update (Function.update (fun i => decide (i ∈ d0.2)) (cc d0)
            (decide (cc d0 ∈ S))) a (decide (a ∈ S))) b (decide (b ∈ S)) := by
        funext i
        simp only [Function.update_apply]
        by_cases hib : i = b
        · rw [hib]; simp [hVx, hXab]
        · by_cases hia : i = a
          · rw [hia]; simp [hVx, hXab, hab]
          · by_cases hix : i = cc d0
            · rw [hix]; simp [hVx, hxa, hxb]
            · have : i ∉ V := by rw [hVx, hXab]; simp [hia, hib, hix]
              simp [this, hia, hib, hix]
      rw [e]
      exact hRw b hb _ _ (hRw a ha _ _ (hR0 _))
    choose lab hlab hlabe using hpS
    have hinj : Set.InjOn lab (V.powerset : Set (Finset (Fin v))) := by
      intro S hS S' hS' he
      have hS1 := mem_powerset.mp hS
      have hS2 := mem_powerset.mp hS'
      obtain ⟨d, hdU, hld⟩ := mem_biUnion.mp (hlab S)
      have hdC := (mem_filter.mp hdU).1
      have hdV : Vf d = V := (mem_filter.mp hdU).2
      obtain ⟨β, hβ⟩ := (hcc d hdC).2.2 _ hld
      have h1 := (hβ _).mp (hlabe S)
      have h2 := (hβ _).mp (by rw [he]; exact hlabe S')
      ext i
      by_cases hiV : i ∈ V
      · have hiV' : i ∈ insert (cc d) d.1 := by rw [← hdV] at hiV; exact hiV
        have key : (if i ∈ V then decide (i ∈ S) else decide (i ∈ d0.2)) =
            (if i ∈ V then decide (i ∈ S') else decide (i ∈ d0.2)) := by
          rcases mem_insert.mp hiV' with h | h
          · rw [h]; exact h1.2.trans h2.2.symm
          · exact (h1.1 i h).trans (h2.1 i h).symm
        rw [if_pos hiV, if_pos hiV] at key
        simpa using key
      · exact ⟨fun h => absurd (hS1 h) hiV, fun h => absurd (hS2 h) hiV⟩
    have h8 := card_le_card_of_injOn lab (fun S _ => hlab S) hinj
    rw [card_powerset, hV] at h8
    have : 8 ≤ t V := h8
    omega
  have hEs : ∀ d, ∃ l : Fin K, d ∈ DE → l ∈ Bd d ∧ ∀ d' ∈ Sset E, l ∈ Bd d' → d'.1 = d.1 := by
    intro d
    by_cases hd : d ∈ DE
    · obtain ⟨l, hl, hp⟩ := (mem_filter.mp hd).2
      exact ⟨l, fun _ => ⟨hl, hp⟩⟩
    · exact ⟨l0, fun h => absurd h hd⟩
  choose lE hlE using hEs
  let Pr := live.filter (fun l => ∃ X, ∀ d ∈ Sset E, l ∈ Bd d → d.1 = X)
  have hDEPr : DE.card ≤ Pr.card := by
    apply card_le_card_of_injOn lE
    · intro d hd
      obtain ⟨hl, hp⟩ := hlE d hd
      exact mem_filter.mpr ⟨Q1 d (mem_filter.mp hd).1 hl, d.1, hp⟩
    · intro d hd d' hd' he
      obtain ⟨hl, hp⟩ := hlE d hd
      obtain ⟨hl', _⟩ := hlE d' hd'
      have hdS := (mem_filter.mp hd).1
      have hdS' := (mem_filter.mp hd').1
      rw [← he] at hl'
      exact PU d hdS d' hdS' (hp d' hdS' hl').symm (lE d) hl hl'
  have hPrT : Disjoint Pr (𝒯.biUnion T) := by
    rw [disjoint_left]
    intro l hl hlT
    obtain ⟨X, hX⟩ := (mem_filter.mp hl).2
    obtain ⟨V, _, hlV⟩ := mem_biUnion.mp hlT
    obtain ⟨d, hdU, hld⟩ := mem_biUnion.mp hlV
    have hdC := (mem_filter.mp hdU).1
    apply (mem_filter.mp hdC).2
    exact ⟨l, hld, fun d' hd' hl' => (hX d' hd' hl').trans (hX d (hDCS d hdC) hld).symm⟩
  have hTdisj : (𝒯 : Set (Finset (Fin v))).PairwiseDisjoint T := by
    intro V _ V' _ hne
    rw [Function.onFun, disjoint_left]
    intro l hl hl'
    obtain ⟨d, hdU, hld⟩ := mem_biUnion.mp hl
    obtain ⟨d', hdU', hld'⟩ := mem_biUnion.mp hl'
    apply hne
    rw [← (mem_filter.mp hdU).2, ← (mem_filter.mp hdU').2]
    exact hVeq d (mem_filter.mp hdU).1 d' (mem_filter.mp hdU').1 l hld hld'
  have hcost : Pr.card + ∑ V ∈ 𝒯, t V ≤ live.card := by
    have e : (Pr ∪ 𝒯.biUnion T).card = Pr.card + ∑ V ∈ 𝒯, t V := by
      rw [card_union_of_disjoint hPrT, card_biUnion hTdisj]
    rw [← e]
    apply card_le_card
    intro l hl
    rcases mem_union.mp hl with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨V, _, hlV⟩ := mem_biUnion.mp h
      obtain ⟨d, hdU, hld⟩ := mem_biUnion.mp hlV
      exact Q1 d (hDCS d (mem_filter.mp hdU).1) hld
  have hDC : DC.card = ∑ V ∈ 𝒯, ∑ X ∈ V.powersetCard 2, c V X := by
    rw [card_eq_sum_card_fiberwise (f := Vf) (t := 𝒯) hVfT]
    apply sum_congr rfl
    intro V _
    exact card_eq_sum_card_fiberwise (f := fun d : Finset (Fin v) × Finset (Fin v) => d.1) (t := V.powersetCard 2) (fun d hd => by
      have hdV : Vf d = V := (mem_filter.mp hd).2
      rw [← hdV]; exact hd1V d (mem_filter.mp hd).1)
  have hcnt : DE.card + DC.card = (Sset E).card := card_filter_add_card_filter_not _
  have h4E : (Sset E).card = 4 * E.card := by
    rw [card_Sset, sum_const_nat (m := 4) (fun U hU => by rw [hE U hU]; rfl)]; ring
  obtain ⟨A, hA𝒯, hApw, hApos, hAsum⟩ := pcl c t H1 H2 𝒯 (fun V hV => (mem_powersetCard.mp hV).2) H3
  refine ⟨A, fun V hV => ⟨(mem_powersetCard.mp (hA𝒯 hV)).2, ?_⟩, hApw, ?_⟩
  · intro X hX
    have hV3 := (mem_powersetCard.mp (hA𝒯 hV)).2
    have hpos := hApos V hV
    have h1 : 1 ≤ c V X := by
      by_contra h0
      have h0' : (c V X : ℤ) = 0 := by exact_mod_cast (by omega : c V X = 0)
      have hs := sumErase (c V) (t V) V hV3 (H1 V hV3) X hX
      have e := add_sum_erase (V.powersetCard 2) (fun Y => (c V Y : ℤ)) hX
      unfold dfn at hpos
      have : (∑ Y ∈ (V.powersetCard 2).erase X, (c V Y : ℤ)) ≤ t V := by exact_mod_cast hs
      linarith
    obtain ⟨d, hd⟩ := card_pos.mp h1
    have := (mem_filter.mp hd).2
    rw [← this]
    exact hd1E d (hDCS d (mem_filter.mp (mem_filter.mp hd).1).1)
  · have hnat : 4 * E.card + ∑ V ∈ 𝒯, t V ≤ live.card + ∑ V ∈ 𝒯, ∑ X ∈ V.powersetCard 2, c V X := by
      omega
    have hint : ((4 * E.card + ∑ V ∈ 𝒯, t V : ℕ) : ℤ) ≤
        ((live.card + ∑ V ∈ 𝒯, ∑ X ∈ V.powersetCard 2, c V X : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hint
    unfold dfn at hAsum
    rw [sum_sub_distrib] at hAsum
    have : (4 * E.card : ℤ) ≤ live.card + 4 * A.card := by linarith
    exact_mod_cast this

theorem lowerB (v : ℕ) (E : Finset (Finset (Fin v))) (hE : ∀ e ∈ E, e.card = 2) (K : ℕ)
    (enc : (Fin v → Bool) → Finset (Fin K)) (live : Finset (Fin K))
    (hbad : ∀ X ∈ E, ∀ pat : Fin v → Bool, ∃ bad ⊆ live, bad.card ≤ 2 ∧
      ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad) :
    ∃ A : Finset (Finset (Fin v)), (∀ U ∈ A, U.card = 3 ∧ U.powersetCard 2 ⊆ E) ∧
      (∀ U ∈ A, ∀ V ∈ A, U ≠ V → ∀ x ∈ U, ∀ y ∈ U, x ∈ V → y ∈ V → x = y) ∧
      4 * E.card ≤ live.card + 4 * A.card := by
  classical
  have hb : ∀ d : Finset (Fin v) × Finset (Fin v), ∃ bad : Finset (Fin K), d ∈ Sset E →
      bad ⊆ live ∧ bad.card ≤ 2 ∧ ∀ s : Fin v → Bool,
        (∀ i ∈ d.1, s i = decide (i ∈ d.2)) ↔ ¬ Disjoint (enc s) bad := by
    intro d
    by_cases hd : d ∈ Sset E
    · obtain ⟨bad, h1, h2, h3⟩ := hbad d.1 ((mem_Sset E d).mp hd).1 (fun i => decide (i ∈ d.2))
      exact ⟨bad, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hd⟩
  choose B hB using hb
  obtain ⟨A, h1, h2, h3⟩ := lowerC v E hE K enc live (fun d => (B d).filter (fun l => ∃ s, l ∈ enc s))
    (fun d hd => (filter_subset _ _).trans (hB d hd).1)
    (fun d hd => (card_le_card (filter_subset _ _)).trans (hB d hd).2.1)
    (fun d hd s => by
      rw [(hB d hd).2.2 s, not_disjoint_iff]
      constructor
      · rintro ⟨l, hl1, hl2⟩; exact ⟨l, mem_filter.mpr ⟨hl2, s, hl1⟩, hl1⟩
      · rintro ⟨l, hl, hls⟩; exact ⟨l, hls, (mem_filter.mp hl).1⟩)
    (fun d hd l hl => (mem_filter.mp hl).2)
  exact ⟨A, h1, fun U hU V hV hUV => interB U V (h2 U hU V hV hUV), h3⟩

section Aff
variable {q : ℕ} [hq : Fact q.Prime] [hz : NeZero q]

def Gam (q : ℕ) [NeZero q] : Finset (ZMod q × ZMod q) := univ.filter (fun g => g.1 ≠ 0)

def act (g : ZMod q × ZMod q) (u : ZMod q) : ZMod q := g.1 * u + g.2

theorem act_inj (g : ZMod q × ZMod q) (hg : g ∈ Gam q) : Function.Injective (act g) := by
  intro u u' h
  simp only [Gam, mem_filter, mem_univ, true_and] at hg
  simp only [act, add_left_inj] at h
  exact mul_left_cancel₀ hg h

theorem cnt1 (u x : ZMod q) : ((Gam q).filter (fun g => act g u = x)).card = q - 1 := by
  have h1 : ((univ : Finset (ZMod q)).filter (fun a => a ≠ 0)).card = q - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
  rw [← h1]
  apply Finset.card_nbij' (fun g => g.1) (fun a => (a, x - a * u))
  · intro g hg
    rw [Finset.mem_coe] at hg ⊢
    simp only [Gam, mem_filter, mem_univ, true_and] at hg ⊢
    exact hg.1
  · intro a ha
    rw [Finset.mem_coe] at ha ⊢
    simp only [Gam, mem_filter, mem_univ, true_and] at ha ⊢
    simp only [act]
    exact ⟨ha, by ring⟩
  · intro g hg
    rw [Finset.mem_coe] at hg
    simp only [Gam, mem_filter, mem_univ, true_and] at hg
    have := hg.2; simp only [act] at this
    ext
    · rfl
    · simp only; rw [← this]; ring
  · intro a _; rfl

theorem cnt2 (u u' x y : ZMod q) (hu : u ≠ u') (hxy : x ≠ y) :
    ((Gam q).filter (fun g => act g u = x ∧ act g u' = y)).card = 1 := by
  rw [Finset.card_eq_one]
  have hd : u - u' ≠ 0 := sub_ne_zero.mpr hu
  have hd' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  refine ⟨((x - y) / (u - u'), x - (x - y) / (u - u') * u), ?_⟩
  ext g
  simp only [Gam, mem_filter, mem_univ, true_and, mem_singleton]
  simp only [act]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have e : g.1 = (x - y) / (u - u') := by
      rw [eq_div_iff hd]; rw [← h1, ← h2]; ring
    ext
    · exact e
    · simp only; rw [← e, ← h1]; ring
  · rintro rfl
    simp only
    refine ⟨div_ne_zero hd' hd, by ring, ?_⟩
    field_simp
    ring

theorem cnt3 (R : Finset (ZMod q)) (x : ZMod q) :
    ((Gam q).filter (fun g => x ∈ R.image (act g))).card = R.card * (q - 1) := by
  have : (Gam q).filter (fun g => x ∈ R.image (act g)) = R.biUnion (fun u => (Gam q).filter (fun g => act g u = x)) := by
    ext g; simp only [mem_filter, mem_image, mem_biUnion]
    constructor
    · rintro ⟨hg, u, hu, he⟩; exact ⟨u, hu, hg, he⟩
    · rintro ⟨u, hu, hg, he⟩; exact ⟨hg, u, hu, he⟩
  rw [this, Finset.card_biUnion]
  · simp [cnt1]
  · intro u _ u' _ huu
    rw [Function.onFun, Finset.disjoint_left]
    intro g h1 h2
    simp only [mem_filter] at h1 h2
    exact huu (act_inj g h1.1 (h1.2.trans h2.2.symm))

theorem cnt4 (R : Finset (ZMod q)) (x y : ZMod q) (hxy : x ≠ y) :
    ((Gam q).filter (fun g => x ∈ R.image (act g) ∧ y ∈ R.image (act g))).card = R.card * R.card - R.card := by
  have : (Gam q).filter (fun g => x ∈ R.image (act g) ∧ y ∈ R.image (act g)) =
      R.offDiag.biUnion (fun p => (Gam q).filter (fun g => act g p.1 = x ∧ act g p.2 = y)) := by
    ext g; simp only [mem_filter, mem_image, mem_biUnion, mem_offDiag]
    constructor
    · rintro ⟨hg, ⟨u, hu, he⟩, ⟨u', hu', he'⟩⟩
      refine ⟨(u, u'), ⟨hu, hu', ?_⟩, hg, he, he'⟩
      intro e2; simp only at e2; subst e2; exact hxy (he.symm.trans he')
    · rintro ⟨⟨u, u'⟩, ⟨hu, hu', _⟩, hg, he, he'⟩; exact ⟨hg, ⟨u, hu, he⟩, ⟨u', hu', he'⟩⟩
  rw [this, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun p hp => cnt2 p.1 p.2 x y (mem_offDiag.mp hp).2.2 hxy)]
    simp [Finset.offDiag_card]
  · intro p _ p' _ hpp
    rw [Function.onFun, Finset.disjoint_left]
    intro g h1 h2
    simp only [mem_filter] at h1 h2
    apply hpp
    ext
    · exact act_inj g h1.1 (h1.2.1.trans h2.2.1.symm)
    · exact act_inj g h1.1 (h1.2.2.trans h2.2.2.symm)

theorem cardGam : (Gam q).card = q * (q - 1) := by
  have : Gam q = (univ.filter (fun a : ZMod q => a ≠ 0)) ×ˢ (univ : Finset (ZMod q)) := by
    ext g; simp [Gam]
  rw [this, Finset.card_product, Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
  ring

end Aff

section Gad
variable {q : ℕ} [hq : Fact q.Prime] [hz : NeZero q]

def embZ {K : ℕ} (s : Finset (Fin K)) (h : s.card = q) (u : ZMod q) : Fin K :=
  s.orderEmbOfFin h ⟨u.val, ZMod.val_lt u⟩

theorem embZ_inj {K : ℕ} (s : Finset (Fin K)) (h : s.card = q) : Function.Injective (embZ s h) := by
  intro u u' e
  simp only [embZ] at e
  have := (s.orderEmbOfFin h).injective e
  simp only [Fin.mk.injEq] at this
  exact ZMod.val_injective q this

theorem embZ_mem {K : ℕ} (s : Finset (Fin K)) (h : s.card = q) (u : ZMod q) : embZ s h u ∈ s := by
  simp only [embZ]; exact Finset.orderEmbOfFin_mem s h _

theorem embZ_surj {K : ℕ} (s : Finset (Fin K)) (h : s.card = q) (x : Fin K) (hx : x ∈ s) :
    ∃ u, embZ s h u = x := by
  have hr : x ∈ Set.range (s.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, hi⟩ := hr
  refine ⟨(i.val : ZMod q), ?_⟩
  simp only [embZ]
  rw [← hi]
  congr 1
  ext
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]

theorem mem_img {K : ℕ} (s : Finset (Fin K)) (h : s.card = q) (R : Finset (ZMod q)) (g : ZMod q × ZMod q) (u : ZMod q) :
    embZ s h u ∈ (R.image (act g)).image (embZ s h) ↔ u ∈ R.image (act g) := by
  constructor
  · intro hm; simp only [mem_image] at hm ⊢
    obtain ⟨v, ⟨w, hw, rfl⟩, he⟩ := hm
    exact ⟨w, hw, embZ_inj s h he⟩
  · intro hm; exact Finset.mem_image_of_mem _ hm

theorem img_sub {K : ℕ} (s : Finset (Fin K)) (h : s.card = q) (R : Finset (ZMod q)) (g : ZMod q × ZMod q) :
    (R.image (act g)).image (embZ s h) ⊆ s := by
  intro x hx; simp only [mem_image] at hx; obtain ⟨_, _, rfl⟩ := hx; exact embZ_mem s h _

def gs {K A C : ℕ} (s : Finset (Fin K)) (h : s.card = q) (P0 : Finset (Fin K)) (R0 R1 : Finset (ZMod q))
    (t : Fin A ⊕ Fin C) (g : ZMod q × ZMod q) : Finset (Fin K) :=
  match t with
  | Sum.inl _ => P0 ∪ (R0.image (act g)).image (embZ s h)
  | Sum.inr _ => (R1.image (act g)).image (embZ s h)

theorem c1both {K : ℕ} (s : Finset (Fin K)) (h : s.card = q) (P0 : Finset (Fin K)) (R0 : Finset (ZMod q))
    (H : Finset (Fin K)) (hH : H ⊆ P0) :
    ((Gam q).filter (fun g => H ⊆ P0 ∪ (R0.image (act g)).image (embZ s h))).card = q * (q - 1) := by
  rw [← cardGam]; congr 1; apply Finset.filter_true_of_mem; intro g _; exact hH.trans Finset.subset_union_left

theorem c0none {K : ℕ} (s : Finset (Fin K)) (h : s.card = q) (R : Finset (ZMod q)) (x : Fin K) (hx : x ∉ s)
    (H : Finset (Fin K)) (hH : x ∈ H) :
    ((Gam q).filter (fun g => H ⊆ (R.image (act g)).image (embZ s h))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g _ hs
  exact hx (img_sub s h R g (hs hH))

theorem gcount {K A C k : ℕ} (P0 : Finset (Fin K)) (hP : P0.card = 2) (h : (univ \ P0).card = q)
    (R0 R1 : Finset (ZMod q)) (h0 : R0.card = k - 2) (h1 : R1.card = k)
    (hid : A * ((k-2)*(k-2)-(k-2)) + C * (k*k-k) = A * ((k-2)*(q-1)))
    (H : Finset (Fin K)) (hH : H.card = 2) :
    ∑ t : Fin A ⊕ Fin C, ((Gam q).filter (fun g => H ⊆ gs (univ \ P0) h P0 R0 R1 t g)).card =
      if H = P0 then A * (q * (q - 1)) else A * ((k-2)*(q-1)) := by
  rw [Fintype.sum_sum_type]
  have eL : ∀ a : Fin A, ((Gam q).filter (fun g => H ⊆ gs (univ \ P0) h P0 R0 R1 (Sum.inl a : Fin A ⊕ Fin C) g)).card =
      ((Gam q).filter (fun g => H ⊆ P0 ∪ (R0.image (act g)).image (embZ (univ \ P0) h))).card := fun a => rfl
  have eR : ∀ a : Fin C, ((Gam q).filter (fun g => H ⊆ gs (univ \ P0) h P0 R0 R1 (Sum.inr a : Fin A ⊕ Fin C) g)).card =
      ((Gam q).filter (fun g => H ⊆ (R1.image (act g)).image (embZ (univ \ P0) h))).card := fun a => rfl
  rw [Finset.sum_congr rfl (fun a _ => eL a), Finset.sum_congr rfl (fun a _ => eR a)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hH
  have hsub : ∀ S : Finset (Fin K), ({x, y} : Finset (Fin K)) ⊆ S ↔ x ∈ S ∧ y ∈ S := by
    intro S; rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have hs : ∀ z, z ∉ P0 → z ∈ univ \ P0 := fun z hz => by simp [hz]
  by_cases hx : x ∈ P0 <;> by_cases hy : y ∈ P0
  · have he : ({x, y} : Finset (Fin K)) = P0 :=
      Finset.eq_of_subset_of_card_le ((hsub P0).mpr ⟨hx, hy⟩) (by rw [hP, hH])
    rw [if_pos he, c1both _ h P0 R0 _ ((hsub P0).mpr ⟨hx, hy⟩),
      c0none _ h R1 x (by simp [hx]) _ (by simp)]
    ring
  · have hne : ({x, y} : Finset (Fin K)) ≠ P0 := fun he => hy (he ▸ by simp)
    rw [if_neg hne, c0none _ h R1 x (by simp [hx]) _ (by simp)]
    obtain ⟨uy, rfl⟩ := embZ_surj _ h y (hs y hy)
    have : (Gam q).filter (fun g => ({x, embZ (univ \ P0) h uy} : Finset (Fin K)) ⊆ P0 ∪ (R0.image (act g)).image (embZ (univ \ P0) h)) =
        (Gam q).filter (fun g => uy ∈ R0.image (act g)) := by
      apply Finset.filter_congr; intro g _
      rw [hsub, Finset.mem_union, Finset.mem_union, mem_img]
      simp [hx, hy]
    rw [this, cnt3, h0]; ring
  · have hne : ({x, y} : Finset (Fin K)) ≠ P0 := fun he => hx (he ▸ by simp)
    rw [if_neg hne, c0none _ h R1 y (by simp [hy]) _ (by simp)]
    obtain ⟨ux, rfl⟩ := embZ_surj _ h x (hs x hx)
    have : (Gam q).filter (fun g => ({embZ (univ \ P0) h ux, y} : Finset (Fin K)) ⊆ P0 ∪ (R0.image (act g)).image (embZ (univ \ P0) h)) =
        (Gam q).filter (fun g => ux ∈ R0.image (act g)) := by
      apply Finset.filter_congr; intro g _
      rw [hsub, Finset.mem_union, Finset.mem_union, mem_img]
      simp [hx, hy]
    rw [this, cnt3, h0]; ring
  · have hne : ({x, y} : Finset (Fin K)) ≠ P0 := fun he => hx (he ▸ by simp)
    rw [if_neg hne]
    obtain ⟨ux, rfl⟩ := embZ_surj _ h x (hs x hx)
    obtain ⟨uy, rfl⟩ := embZ_surj _ h y (hs y hy)
    have hu : ux ≠ uy := fun e => hxy (by rw [e])
    have e1 : (Gam q).filter (fun g => ({embZ (univ \ P0) h ux, embZ (univ \ P0) h uy} : Finset (Fin K)) ⊆ P0 ∪ (R0.image (act g)).image (embZ (univ \ P0) h)) =
        (Gam q).filter (fun g => ux ∈ R0.image (act g) ∧ uy ∈ R0.image (act g)) := by
      apply Finset.filter_congr; intro g _
      rw [hsub, Finset.mem_union, Finset.mem_union, mem_img, mem_img]
      simp [hx, hy]
    have e2 : (Gam q).filter (fun g => ({embZ (univ \ P0) h ux, embZ (univ \ P0) h uy} : Finset (Fin K)) ⊆ (R1.image (act g)).image (embZ (univ \ P0) h)) =
        (Gam q).filter (fun g => ux ∈ R1.image (act g) ∧ uy ∈ R1.image (act g)) := by
      apply Finset.filter_congr; intro g _
      rw [hsub, mem_img, mem_img]
    rw [e1, e2, cnt4 R0 ux uy hu, cnt4 R1 ux uy hu, h0, h1]
    exact hid

theorem idk (k : ℕ) (hk : 2 ≤ k) :
    (k*(k-1)) * ((k-2)*(k-2)-(k-2)) + ((k-2)*(k+1)) * (k*k-k) = (k*(k-1)) * ((k-2)*((2*k-1)-1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have a1 : m + 2 - 1 = m + 1 := by omega
  have a2 : m + 2 - 2 = m := by omega
  have a3 : 2 * (m + 2) - 1 - 1 = 2 * m + 2 := by omega
  have a4 : (m + 2) * (m + 2) - (m + 2) = (m + 2) * (m + 1) := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
  rw [a1, a2, a3, a4]
  rcases m with _ | l
  · simp
  · have a5 : (l + 1) * (l + 1) - (l + 1) = (l + 1) * l := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
    rw [a5]; ring

def gset {K A C : ℕ} (R0 R1 : Finset (ZMod q)) (x : (Fin K × Fin K) × ((Fin A ⊕ Fin C) × (ZMod q × ZMod q))) :
    Finset (Fin K) :=
  if h : (univ \ ({x.1.1, x.1.2} : Finset (Fin K))).card = q then
    gs (univ \ ({x.1.1, x.1.2} : Finset (Fin K))) h {x.1.1, x.1.2} R0 R1 x.2.1 x.2.2 else ∅

theorem pcard {K : ℕ} (hK : K = q + 2) (a b : Fin K) (hab : a ≠ b) :
    (univ \ ({a, b} : Finset (Fin K))).card = q := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hab, hK]; rfl

theorem mcount {K A C k : ℕ} (hK : K = q + 2) (N2 : Finset (Fin K × Fin K)) (hN : ∀ p ∈ N2, p.1 ≠ p.2)
    (R0 R1 : Finset (ZMod q)) (h0 : R0.card = k - 2) (h1 : R1.card = k)
    (hid : A * ((k-2)*(k-2)-(k-2)) + C * (k*k-k) = A * ((k-2)*(q-1)))
    (H : Finset (Fin K)) (hH : H.card = 2) :
    ((N2 ×ˢ ((univ : Finset (Fin A ⊕ Fin C)) ×ˢ Gam q)).filter (fun x => H ⊆ gset R0 R1 x)).card =
      ∑ p ∈ N2, (if H = {p.1, p.2} then A * (q * (q - 1)) else A * ((k-2)*(q-1))) := by
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  have hc := pcard hK p.1 p.2 (hN p hp)
  rw [← gcount (C := C) {p.1, p.2} (Finset.card_pair (hN p hp)) hc R0 R1 h0 h1 hid H hH]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro g _
  simp only [gset, dif_pos hc]

theorem gs_card {K A C k : ℕ} (P0 : Finset (Fin K)) (hP : P0.card = 2) (h : (univ \ P0).card = q)
    (R0 R1 : Finset (ZMod q)) (h0 : R0.card = k - 2) (h1 : R1.card = k) (hk : 2 ≤ k)
    (t : Fin A ⊕ Fin C) (g : ZMod q × ZMod q) (hg : g ∈ Gam q) : (gs (univ \ P0) h P0 R0 R1 t g).card = k := by
  have ci : ∀ R : Finset (ZMod q), ((R.image (act g)).image (embZ (univ \ P0) h)).card = R.card := by
    intro R
    rw [Finset.card_image_of_injective _ (embZ_inj _ h), Finset.card_image_of_injective _ (act_inj g hg)]
  rcases t with a | a
  · change (P0 ∪ (R0.image (act g)).image (embZ (univ \ P0) h)).card = k
    rw [Finset.card_union_of_disjoint, ci, hP, h0]
    · omega
    · rw [Finset.disjoint_right]
      intro x hx hx0
      have := img_sub _ h R0 g hx
      simp [hx0] at this
  · change ((R1.image (act g)).image (embZ (univ \ P0) h)).card = k
    rw [ci, h1]

theorem gset_card {K A C k : ℕ} (hK : K = q + 2) (R0 R1 : Finset (ZMod q)) (h0 : R0.card = k - 2) (h1 : R1.card = k)
    (hk : 2 ≤ k) (x : (Fin K × Fin K) × ((Fin A ⊕ Fin C) × (ZMod q × ZMod q))) (hx : x.1.1 ≠ x.1.2)
    (hg : x.2.2 ∈ Gam q) : (gset R0 R1 x).card = k := by
  have hc := pcard hK x.1.1 x.1.2 hx
  simp only [gset, dif_pos hc]
  exact gs_card _ (Finset.card_pair hx) hc R0 R1 h0 h1 hk _ _ hg

end Gad
section
variable [dc : ∀ Q : Prop, Decidable Q]

def KP (n : ℕ) (A : Finset (Finset (Fin n))) : Prop := ∀ (S : Finset (Fin n)) (p : Nat),
    let L := (({fun _ => false,fun _ => true} ∪ Finset.univ.image (fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)) : Finset (Finset (Fin n) → Bool)) ∪ S.image (fun (i : Fin n) (x : Finset (Fin n)) => !(decide (i ∈ x)))).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ (Finset.univ.image (fun (i : Fin n) (x : Finset (Fin n)) => !(decide (i ∈ x)))), ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p

def es (n : ℕ) (w : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ∑ u ∈ univ.filter (fun u : Finset (Fin n) => i ∉ u), min (w u) (w (insert i u))

def VP (n : ℕ) (d : ℕ) (w : Finset (Fin n) → ℕ) : Prop :=
  ∀ lost : Finset (Fin n) → Nat, (∑ x, lost x) < d → KP n (Finset.univ.filter (fun x => lost x < w x))

theorem es_eq (n : ℕ) (w : Finset (Fin n) → ℕ) (j : Fin n) : es n w j =
    ∑ x ∈ univ.filter (fun x => 0 < w x ∧ j ∉ x ∧ 0 < w (insert j x)), min (w x) (w (insert j x)) := by
  unfold es
  symm
  apply Finset.sum_subset
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2.1
  · intro x hx hn
    simp only [mem_filter, mem_univ, true_and, not_and, not_lt] at hx hn
    by_cases h1 : w x = 0
    · simp [h1]
    · have := hn (Nat.pos_of_ne_zero h1) hx; simp [Nat.le_zero.mp this]

theorem gap (n : ℕ) (w : Finset (Fin n) → ℕ) (i : Fin n) (A : Finset (Finset (Fin n)))
    (hA : ∀ x, w x ≠ 0 → x ∈ A) (Q : Finset (Fin n) → Prop) {_ : DecidablePred Q}
    (hQ : ∀ u, i ∉ u → Q u ∨ Q (insert i u)) : es n w i ≤ ∑ x ∈ A.filter Q, w x := by
  classical
  unfold es
  let φ := fun u : Finset (Fin n) => if Q u then u else insert i u
  have h1 : ∀ u ∈ univ.filter (fun u : Finset (Fin n) => i ∉ u), min (w u) (w (insert i u)) ≤ w (φ u) := by
    intro u hu
    simp only [φ]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine (Finset.sum_le_sum h1).trans ?_
  have hinj : Set.InjOn φ (univ.filter (fun u : Finset (Fin n) => i ∉ u) : Set (Finset (Fin n))) := by
    intro u hu u' hu' he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hu'
    have k1 : (φ u).erase i = u := by
      simp only [φ]; split_ifs
      · exact Finset.erase_eq_of_notMem hu
      · exact Finset.erase_insert hu
    have k2 : (φ u').erase i = u' := by
      simp only [φ]; split_ifs
      · exact Finset.erase_eq_of_notMem hu'
      · exact Finset.erase_insert hu'
    rw [← k1, ← k2, he]
  rw [← Finset.sum_image hinj]
  apply Finset.sum_le_sum_of_ne_zero
  intro x hx hw
  simp only [mem_image, mem_filter, mem_univ, true_and] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  simp only [mem_filter]
  refine ⟨hA _ hw, ?_⟩
  simp only [φ]
  split_ifs with hq
  · exact hq
  · exact (hQ u hu).resolve_left hq

theorem sumL (n : ℕ) (w : Finset (Fin n) → ℕ) (j : Fin n) {A : Finset (Finset (Fin n))} (hA : ∀ x, x ∈ A ↔ 0 < w x)
    {B : Finset (Fin n)} (hB : ∀ i, i ∈ B ↔ i = j) {U : Finset (Fin n) → Finset (Fin n)} (hU : ∀ x, U x = insert j x)
    {P : Finset (Fin n) → Prop} {_ : DecidablePred P}
    (hP : ∀ x, P x ↔ Disjoint x B ∧ U x ∈ A) :
    ∑ x ∈ A.filter P, min (w x) (w (U x)) = es n w j := by
  have hB' : B = {j} := by ext i; simp [hB]
  subst hB'
  rw [es_eq]
  refine Finset.sum_congr ?_ ?_
  · ext x
    simp only [mem_filter, mem_univ, true_and, hP, hA, Finset.disjoint_singleton_right, hU]
  · intro x _; simp only [hU]

theorem bq (a b : Bool) : a = b ↔ (a = true ↔ b = true) := Bool.eq_iff_iff

theorem valid_iff (n d : ℕ) (w : Finset (Fin n) → ℕ) : VP n d w ↔ ∀ i, d ≤ es n w i := by
  rcases d with _ | d
  · exact ⟨fun _ _ => Nat.zero_le _, fun _ lost h => absurd h (Nat.not_lt_zero _)⟩
  have hc := PEqualNP.GraphSampleDistance.criterion n n ∅ id Function.surjective_id (by simp) (by simp)
    (univ.filter (fun u => 0 < w u)) w d (by simp)
  simp only [Finset.image_empty, Finset.union_empty, Finset.card_empty] at hc
  have hA : ∀ x, w x ≠ 0 → x ∈ univ.filter (fun u => 0 < w u) := by
    intro x hx; simp only [mem_filter, mem_univ, true_and]; exact Nat.pos_of_ne_zero hx
  refine Iff.trans ?_ (hc.trans ?_)
  · constructor
    · intro h lost hl S p
      have hs : (∑ x, (fun x => if 0 < w x then lost x else 0) x) < d + 1 := by
        rw [← Finset.sum_filter]; exact Nat.lt_succ_of_le hl
      have := h _ hs S p
      dsimp only at this
      change KF n _ _ _ p ↔ _ at this
      change KF n _ _ _ p ↔ _
      refine (KF_congr ?_ ?_ ?_).trans (this.trans ?_)
      · congr 1; ext g
        constructor <;> intro hg <;> simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, or_assoc] at hg ⊢ <;>
          rcases hg with h|h|⟨a,h⟩|⟨a,ha,h⟩ <;> subst h <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | (refine Or.inr (Or.inr (Or.inl ⟨a, funext fun u => (bq _ _).mpr ?_⟩)); simp; done) | (refine Or.inr (Or.inr (Or.inr ⟨a, ha, funext fun u => (bq _ _).mpr ?_⟩)); simp; done)
      · ext g; simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨f, ⟨i, rfl⟩, rfl⟩; exact ⟨i, funext fun u => (bq _ _).mpr (by simp)⟩
        · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, funext fun u => (bq _ _).mpr (by simp)⟩
      · ext u; by_cases hu : 0 < w u <;> simp [hu]
      · simp
    · intro h lost hs S p
      have hl : (univ.filter (fun u => 0 < w u)).sum lost ≤ d :=
        Nat.le_of_lt_succ (lt_of_le_of_lt (Finset.sum_le_sum_of_subset (f := lost) (Finset.subset_univ _)) hs)
      have := h lost hl S p
      dsimp only
      change KF n _ _ _ p ↔ _ at this
      change KF n _ _ _ p ↔ _
      refine (KF_congr ?_ ?_ ?_).trans (this.trans ?_)
      · congr 1; ext g
        constructor <;> intro hg <;> simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, or_assoc] at hg ⊢ <;>
          rcases hg with h|h|⟨a,h⟩|⟨a,ha,h⟩ <;> subst h <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | (refine Or.inr (Or.inr (Or.inl ⟨a, funext fun u => (bq _ _).mpr ?_⟩)); simp; done) | (refine Or.inr (Or.inr (Or.inr ⟨a, ha, funext fun u => (bq _ _).mpr ?_⟩)); simp; done)
      · ext g; simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, funext fun u => (bq _ _).mpr (by simp)⟩
        · rintro ⟨f, ⟨i, rfl⟩, rfl⟩; exact ⟨i, funext fun u => (bq _ _).mpr (by simp)⟩
      · ext u; simp only [mem_filter, mem_univ, true_and]; constructor
        · intro h; exact ⟨lt_of_le_of_lt (Nat.zero_le _) h, h⟩
        · intro h; exact h.2
      · simp
  · constructor
    · rintro ⟨h1, -, -⟩ j
      have := h1 j
      rw [sumL n w j (hA := ?_) (hB := ?_) (hU := ?_) (hP := fun x => Iff.rfl)] at this
      · exact Nat.succ_le_of_lt this
      · intro x; simp
      · intro i; simp
      · intro x; ext i; simp [or_comm]
    · intro h
      have hA' : ∀ x, w x ≠ 0 → x ∈ univ.filter (fun u => 0 < w u) := hA
      refine ⟨fun j => ?_, ?_, ?_⟩
      · rw [sumL n w j (hA := ?_) (hB := ?_) (hU := ?_) (hP := fun x => Iff.rfl)]
        · exact lt_of_lt_of_le (Nat.lt_succ_self d) (h j)
        · intro x; simp
        · intro i; simp
        · intro x; ext i; simp [or_comm]
      · intro f hf g hg hfg
        simp only [mem_image, mem_univ, true_and] at hf hg
        obtain ⟨i, rfl⟩ := hf
        obtain ⟨i', rfl⟩ := hg
        have hii : i ≠ i' := by rintro rfl; exact hfg rfl
        refine lt_of_lt_of_le (Nat.lt_succ_self d) ((h i).trans (gap n w i _ hA' _ ?_))
        intro u hu
        by_cases h' : i' ∈ u
        · left; simp [hu, h']
        · right; simp [h', Ne.symm hii]
      · intro f hf g hg
        simp only [mem_image, mem_univ, true_and] at hf
        obtain ⟨i, rfl⟩ := hf
        refine lt_of_lt_of_le (Nat.lt_succ_self d) ((h i).trans (gap n w i _ hA' _ ?_))
        intro u hu
        simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and, or_assoc] at hg
        rcases hg with rfl|rfl|⟨i', rfl⟩
        · left; simp [hu]
        · right; simp
        · by_cases hi : i' = i
          · subst hi; left; simp
          · by_cases h' : i' ∈ u
            · right; simp [h', hu, hi]
            · left; simp [h', hu]

theorem esb (n k : ℕ) (hn : 2 ≤ n) (b : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (col : Fin (2^(n-1)) → Finset (Fin (2*k+1))) (hcol : ∀ j, col j = ∅ ∨ (col j).card = k) (hk : 2 ≤ k)
    (H : Finset (Fin (2*k+1))) (hH : H.card = 2) (C : Fin (2*k+1) → Finset (Fin (2^(n-1))))
    (hC : ∀ i j, j ∈ C i ↔ i ∈ col j) :
    let lo := fun j => (row j).val
    let hi := fun j => insert b (lo j)
    let block := fun c : Finset (Fin (2^(n-1))) => c.image lo ∪ (univ \ c).image hi
    let w := fun x : Finset (Fin n) => (univ.filter (fun i => i ∉ H ∧ x ∈ block (C i))).card
    es n w b + (univ.filter (fun j => col j ≠ ∅ ∧ H ⊆ col j)).card = (k-1) * (univ.filter (fun j => col j ≠ ∅)).card ∧
      ∀ i, i ≠ b → (k-1) * 2^(n-2) ≤ es n w i := by
  intro lo hi block w
  have lo_inj : Function.Injective lo := fun j j' h => row.injective (Subtype.ext h)
  have hb_lo : ∀ j, b ∉ lo j := fun j => (row j).2
  have hi_inj : Function.Injective hi := by
    intro j j' h
    apply lo_inj
    have := congrArg (fun s => Finset.erase s b) h
    simp only [hi, Finset.erase_insert (hb_lo _)] at this
    exact this
  have hlo : ∀ j c, lo j ∈ block c ↔ j ∈ c := by
    intro j c
    simp only [block, mem_union, mem_image]
    constructor
    · rintro (⟨j', hj', he⟩ | ⟨j', _, he⟩)
      · rw [← lo_inj he]; exact hj'
      · exact absurd (he ▸ Finset.mem_insert_self b _) (hb_lo j)
    · intro h; exact Or.inl ⟨j, h, rfl⟩
  have hhi : ∀ j c, hi j ∈ block c ↔ j ∉ c := by
    intro j c
    simp only [block, mem_union, mem_image, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro (⟨j', _, he⟩ | ⟨j', hj', he⟩)
      · exact absurd (he ▸ Finset.mem_insert_self b _) (hb_lo j')
      · rw [← hi_inj he]; exact hj'
    · intro h; exact Or.inr ⟨j, h, rfl⟩
  have wlo : ∀ j, w (lo j) = (col j \ H).card := by
    intro j; simp only [w, hlo, hC]; congr 1; ext i; simp [and_comm]
  have whi : ∀ j, w (hi j) = (univ \ (H ∪ col j)).card := by
    intro j; simp only [w, hhi, hC]; congr 1; ext i; simp
  have hdom : univ.filter (fun u : Finset (Fin n) => b ∉ u) = univ.image lo := by
    ext u; simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h; exact ⟨row.symm ⟨u, h⟩, by simp [lo]⟩
    · rintro ⟨j, rfl⟩; exact hb_lo j
  have hKc : ∀ j, (univ \ (H ∪ col j)).card = 2*k+1 - (H ∪ col j).card := by
    intro j; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · unfold es
    rw [hdom, Finset.sum_image (fun x _ y _ h => lo_inj h)]
    have : ∀ j, min (w (lo j)) (w (insert b (lo j))) + (if col j ≠ ∅ ∧ H ⊆ col j then 1 else 0) =
        (k-1) * (if col j ≠ ∅ then 1 else 0) := by
      intro j
      change min (w (lo j)) (w (hi j)) + _ = _
      rw [wlo, whi, hKc]
      rcases hcol j with h0 | hc
      · rw [h0]; simp
      · have hne : col j ≠ ∅ := by
          intro h; rw [h, Finset.card_empty] at hc; exact ar4 k hk hc.symm
        have e1 := Finset.card_sdiff_add_card_inter (col j) H
        have e2 := Finset.card_union_add_card_inter H (col j)
        have e3 : (col j ∩ H) = (H ∩ col j) := Finset.inter_comm _ _
        rw [e3, hc] at e1
        rw [hH, hc] at e2
        have hy : (H ∩ col j).card ≤ 2 := by
          have := Finset.card_le_card (Finset.inter_subset_left (s₁ := H) (s₂ := col j)); rw [hH] at this; exact this
        rw [if_pos hne, mul_one]
        by_cases hs : H ⊆ col j
        · rw [if_pos ⟨hne, hs⟩]
          have : H ∩ col j = H := Finset.inter_eq_left.mpr hs
          exact ar1a k _ _ _ hk e1 e2 (by rw [this]; exact hH)
        · rw [if_neg (fun h => hs h.2), add_zero]
          have hy2 : (H ∩ col j).card ≠ 2 := by
            intro h2
            apply hs
            have := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := H) (s₂ := col j)) (by rw [h2, hH])
            rw [← this]; exact Finset.inter_subset_right
          exact ar1b k _ _ _ hk e1 e2 hy2 hy
    rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => this j)
  · intro i hi'
    have hwb : ∀ u : Finset (Fin n), b ∈ u → k - 1 ≤ w u := by
      intro u hu
      have hu' : u = hi (row.symm ⟨u.erase b, Finset.notMem_erase b u⟩) := by
        simp [hi, lo, Finset.insert_erase hu]
      rw [hu', whi, hKc]
      apply ar2
      have := Finset.card_union_le H (col (row.symm ⟨u.erase b, Finset.notMem_erase b u⟩))
      rcases hcol (row.symm ⟨u.erase b, Finset.notMem_erase b u⟩) with h0 | hc
      · rw [h0] at this ⊢; simp at this ⊢; rw [hH]; exact Nat.le_add_right 2 k
      · rw [hc, hH] at this; exact this
    let R := (univ.erase i).erase b
    have hR : R.card = n - 2 := by
      simp only [R]
      rw [Finset.card_erase_of_mem (by simp [Ne.symm hi']), Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
        Fintype.card_fin, ar3 n hn]
    have hsub : R.powerset.image (insert b) ⊆ univ.filter (fun u => i ∉ u ∧ b ∈ u) := by
      intro u hu
      simp only [mem_image, mem_powerset, R] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      simp only [mem_filter, mem_univ, true_and, mem_insert, true_or, and_true]
      intro h
      rcases h with h | h
      · exact hi' h
      · have := hv h; simp at this
    have hcard : 2^(n-2) ≤ (univ.filter (fun u : Finset (Fin n) => i ∉ u ∧ b ∈ u)).card := by
      refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
      rw [Finset.card_image_of_injOn, Finset.card_powerset, hR]
      intro v hv v' hv' h
      simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset, R] at hv hv'
      have hb1 : b ∉ v := fun h => by have := hv h; simp at this
      have hb2 : b ∉ v' := fun h => by have := hv' h; simp at this
      have := congrArg (fun s => Finset.erase s b) h
      simp only [Finset.erase_insert hb1, Finset.erase_insert hb2] at this
      exact this
    unfold es
    calc (k-1) * 2^(n-2) ≤ (k-1) * (univ.filter (fun u : Finset (Fin n) => i ∉ u ∧ b ∈ u)).card :=
          Nat.mul_le_mul_left _ hcard
      _ = ∑ u ∈ univ.filter (fun u : Finset (Fin n) => i ∉ u ∧ b ∈ u), (k-1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ univ.filter (fun u : Finset (Fin n) => i ∉ u ∧ b ∈ u), min (w u) (w (insert i u)) := by
          apply Finset.sum_le_sum
          intro u hu
          simp only [mem_filter, mem_univ, true_and] at hu
          exact le_min (hwb u hu.2) (hwb _ (Finset.mem_insert_of_mem hu.2))
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset
          intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hu.1

theorem esb' (n k : ℕ) (hn : 2 ≤ n) (b : Fin n) (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x})
    (col : Fin (2^(n-1)) → Finset (Fin (2*k+1))) (hcol : ∀ j, col j = ∅ ∨ (col j).card = k) (hk : 2 ≤ k)
    (H : Finset (Fin (2*k+1))) (hH : H.card = 2) (C : Fin (2*k+1) → Finset (Fin (2^(n-1))))
    (hC : ∀ i j, j ∈ C i ↔ i ∈ col j) (w : Finset (Fin n) → ℕ)
    (hw : ∀ x, w x = (univ.filter (fun i => i ∉ H ∧ x ∈ ((C i).image (fun j => (row j).val) ∪
      (univ \ C i).image (fun j => insert b (row j).val)))).card) :
    es n w b + (univ.filter (fun j => col j ≠ ∅ ∧ H ⊆ col j)).card = (k-1) * (univ.filter (fun j => col j ≠ ∅)).card ∧
      ∀ i, i ≠ b → (k-1) * 2^(n-2) ≤ es n w i := by
  have := esb n k hn b row col hcol hk H hH C hC
  have hw' : w = fun x => (univ.filter (fun i => i ∉ H ∧ x ∈ ((C i).image (fun j => (row j).val) ∪
      (univ \ C i).image (fun j => insert b (row j).val)))).card := funext hw
  subst hw'
  exact this

theorem phys (n k : ℕ) (hk : 2 ≤ k) (hqp : (2*k-1).Prime) (N2 : Finset (Fin (2*k+1) × Fin (2*k+1)))
    (hN : ∀ p ∈ N2, p.1 < p.2) (hNe : N2.Nonempty) (b : Fin n)
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) (hP : (2*k+1)^7 ≤ 2^(n-1)) :
    ∃ (T : Finset (Fin (2^(n-1)))) (z : Fin (2^(n-1))) (F : Fin (2^(n-1)) → Finset (Fin (2*k+1))) (d : ℕ),
      (T.card ≤ (2*k+1)^7 ∧ z ∈ T ∧ F z = ∅ ∧ (∀ j ∈ T, j ≠ z → (F j).card = k) ∧ ∀ j, j ∉ T → F j = ∅) ∧
      ∀ B : Finset (Fin (2*k+1)), (B.card = k ∧ ∀ H : Finset (Fin (2*k+1)), H.card = 2 →
        VP n d (fun x => (univ.filter (fun i : Fin (2*k+1) => i ∉ H ∧ x ∈
          ((univ.filter (fun j : Fin (2^(n-1)) => if j = z then i ∈ B else i ∈ F j)).image (fun j => (row j).val) ∪
           (univ \ (univ.filter (fun j : Fin (2^(n-1)) => if j = z then i ∈ B else i ∈ F j))).image
            (fun j => insert b (row j).val)))).card))
        ↔ (B.card = k ∧ ∀ p ∈ N2, ¬ ({p.1, p.2} ⊆ B)) := by
  have hqK : 2*k+1 = (2*k-1) + 2 := ar5 k hk
  haveI : Fact (2*k-1).Prime := ⟨hqp⟩
  haveI : NeZero (2*k-1) := ⟨hqp.ne_zero⟩
  have hR : ∀ m, m ≤ 2*k-1 → ((range m).image (fun m : ℕ => (m : ZMod (2*k-1)))).card = m := by
    intro m hm
    rw [card_image_of_injOn, card_range]
    intro a ha a' ha' e
    simp only [coe_range, Set.mem_Iio] at ha ha'
    have := (ZMod.natCast_eq_natCast_iff' a a' (2*k-1)).mp e
    rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le ha hm), Nat.mod_eq_of_lt (lt_of_lt_of_le ha' hm)] at this
  have h0 := hR (k-2) (ar6 k hk)
  have h1 := hR k (ar7 k hk)
  have hid := idk k hk
  have hcI : Fintype.card ((Fin (2*k+1) × Fin (2*k+1)) × ((Fin (k*(k-1)) ⊕ Fin ((k-2)*(k+1))) × (ZMod (2*k-1) × ZMod (2*k-1))))
      ≤ (2*k+1)^6 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, ZMod.card]
    exact arC k hk
  obtain ⟨hn, hT7, hT2, hT1⟩ := arT k n _ hk hcI hP
  let Ix := (Fin (2*k+1) × Fin (2*k+1)) × ((Fin (k*(k-1)) ⊕ Fin ((k-2)*(k+1))) × (ZMod (2*k-1) × ZMod (2*k-1)))
  let I0 : Finset Ix := N2 ×ˢ ((univ : Finset (Fin (k*(k-1)) ⊕ Fin ((k-2)*(k+1)))) ×ˢ Gam (2*k-1))
  let ι : Ix → Fin (2^(n-1)) := fun x => ⟨(Fintype.equivFin Ix x).val + 1,
    lt_of_lt_of_le (Nat.succ_lt_succ (Fintype.equivFin Ix x).2) hT1⟩
  have ι_inj : Function.Injective ι := by
    intro x y h
    apply (Fintype.equivFin Ix).injective
    apply Fin.ext
    have := congrArg Fin.val h
    simp only [ι, add_left_inj] at this
    exact this
  let z : Fin (2^(n-1)) := ⟨0, lt_of_lt_of_le (Nat.succ_pos _) hT1⟩
  have hz : ∀ x, ι x ≠ z := by
    intro x h; have := congrArg Fin.val h; simp [ι, z] at this
  let gz := fun x : Ix => gset (K := 2*k+1) (A := k*(k-1)) (C := (k-2)*(k+1))
    ((range (k-2)).image (fun m : ℕ => (m : ZMod (2*k-1)))) ((range k).image (fun m : ℕ => (m : ZMod (2*k-1)))) x
  let F : Fin (2^(n-1)) → Finset (Fin (2*k+1)) := fun j => if h : ∃ x ∈ I0, ι x = j then gz h.choose else ∅
  have hF : ∀ x ∈ I0, F (ι x) = gz x := by
    intro x hx
    have h : ∃ y ∈ I0, ι y = ι x := ⟨x, hx, rfl⟩
    simp only [F, dif_pos h]
    rw [ι_inj h.choose_spec.2]
  have hF0 : ∀ j, (¬ ∃ x ∈ I0, ι x = j) → F j = ∅ := by
    intro j h; simp only [F, dif_neg h]
  let T := insert z (I0.image ι)
  have hzT : z ∉ I0.image ι := by
    intro h; simp only [mem_image] at h; obtain ⟨x, _, hx⟩ := h; exact hz x hx
  have hTc : T.card = I0.card + 1 := by
    rw [card_insert_of_notMem hzT, card_image_of_injective _ ι_inj]
  have hI0 : I0.card ≤ Fintype.card Ix := card_le_univ _
  have hgz : ∀ x ∈ I0, (gz x).card = k := by
    intro x hx
    have hx1 := (Finset.mem_product.mp hx).1
    have hx2 := (Finset.mem_product.mp (Finset.mem_product.mp hx).2).2
    exact gset_card hqK _ _ h0 h1 hk x (ne_of_lt (hN _ hx1)) hx2
  have hFT : ∀ j, j ∉ T → F j = ∅ := by
    intro j hj; apply hF0; rintro ⟨x, hx, rfl⟩; exact hj (mem_insert_of_mem (mem_image_of_mem _ hx))
  have hFz : F z = ∅ := hF0 z (fun ⟨x, _, h⟩ => hz x h)
  let lam := (k*(k-1)) * ((k-2)*((2*k-1)-1))
  let X := (k*(k-1)) * ((2*k-1)*((2*k-1)-1))
  have hFk : ∀ j ∈ T, j ≠ z → (F j).card = k := by
    intro j hj hjz
    rcases mem_insert.mp hj with h | h
    · exact absurd h hjz
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      rw [hF x hx]; exact hgz x hx
  have hlX : lam < X := ar8 k hk
  have hTn : T.card ≤ 2^(n-2) := by rw [hTc]; exact le_trans (Nat.succ_le_succ hI0) hT2
  refine ⟨T, z, F, (k-1)*T.card - (N2.card*lam + (X - lam)), ⟨?_, mem_insert_self _ _, hFz, hFk, hFT⟩, ?_⟩
  · rw [hTc]; exact le_trans (Nat.succ_le_succ hI0) hT7
  · intro B
    by_cases hB : B.card = k
    swap
    · constructor <;> rintro ⟨h, _⟩ <;> exact absurd h hB
    have key : ∀ H : Finset (Fin (2*k+1)), H.card = 2 →
        (VP n ((k-1)*T.card - (N2.card*lam + (X - lam))) (fun x => (univ.filter (fun i : Fin (2*k+1) => i ∉ H ∧ x ∈
          ((univ.filter (fun j : Fin (2^(n-1)) => if j = z then i ∈ B else i ∈ F j)).image (fun j => (row j).val) ∪
           (univ \ (univ.filter (fun j : Fin (2^(n-1)) => if j = z then i ∈ B else i ∈ F j))).image
            (fun j => insert b (row j).val)))).card) ↔ ∀ p ∈ N2, ({p.1, p.2} : Finset (Fin (2*k+1))) = H → ¬ H ⊆ B) := by
      intro H hH
      rw [valid_iff]
      let col : Fin (2^(n-1)) → Finset (Fin (2*k+1)) := fun j => if j = z then B else F j
      have hC : ∀ i j, j ∈ univ.filter (fun j : Fin (2^(n-1)) => if j = z then i ∈ B else i ∈ F j) ↔ i ∈ col j := by
        intro i j; simp only [mem_filter, mem_univ, true_and, col]; split_ifs <;> rfl
      have hcol : ∀ j, col j = ∅ ∨ (col j).card = k := by
        intro j; simp only [col]; split_ifs with hj
        · exact Or.inr hB
        · by_cases hjT : j ∈ T
          · exact Or.inr (hFk j hjT hj)
          · exact Or.inl (hFT j hjT)
      obtain ⟨e1, e2⟩ := esb' n k hn b row col hcol hk H hH _ hC _ (fun x => rfl)
      have hf2' : ∀ j, col j ≠ ∅ ↔ j ∈ T := by
        intro j
        simp only [col]
        by_cases hj : j = z
        · rw [if_pos hj, hj]
          refine ⟨fun _ => mem_insert_self _ _, fun _ h => ?_⟩
          rw [h, card_empty] at hB; exact ar4 k hk hB.symm
        · rw [if_neg hj]
          constructor
          · intro h; by_contra hjT; exact h (hFT j hjT)
          · intro hjT h; have := hFk j hjT hj; rw [h, card_empty] at this; exact ar4 k hk this.symm
      have hf2 : (univ.filter (fun j => col j ≠ ∅)).card = T.card := by
        congr 1; ext j; simp only [mem_filter, mem_univ, true_and, hf2']
      have hf1 : (univ.filter (fun j => col j ≠ ∅ ∧ H ⊆ col j)).card =
          (if H ⊆ B then 1 else 0) + (I0.filter (fun x => H ⊆ gz x)).card := by
        have e : univ.filter (fun j => col j ≠ ∅ ∧ H ⊆ col j) = T.filter (fun j => H ⊆ col j) := by
          ext j; simp only [mem_filter, mem_univ, true_and, hf2']
        rw [e, Finset.filter_insert, Finset.filter_image]
        have e3 : I0.filter (fun x => H ⊆ col (ι x)) = I0.filter (fun x => H ⊆ gz x) := by
          apply Finset.filter_congr
          intro x hx
          simp only [col, if_neg (hz x), hF x hx]
        rw [e3]
        have hzc : col z = B := by simp only [col, if_pos rfl]
        rw [hzc]
        by_cases hHB : H ⊆ B
        · rw [if_pos hHB, if_pos hHB, card_insert_of_notMem, card_image_of_injective _ ι_inj, add_comm]
          intro hm; obtain ⟨x, _, hx⟩ := mem_image.mp hm; exact hz x hx
        · rw [if_neg hHB, if_neg hHB, card_image_of_injective _ ι_inj, zero_add]
      have hm := mcount (K := 2*k+1) (A := k*(k-1)) (C := (k-2)*(k+1)) hqK N2 (fun p hp => ne_of_lt (hN p hp))
        _ _ h0 h1 hid H hH
      have hsplit : (∑ p ∈ N2, (if H = {p.1, p.2} then k*(k-1) * ((2*k-1) * ((2*k-1) - 1)) else k*(k-1) * ((k-2)*((2*k-1)-1)))) =
          (N2.filter (fun p => H = {p.1, p.2})).card * X + (N2.card - (N2.filter (fun p => H = {p.1, p.2})).card) * lam := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        congr 2
        have := Finset.card_filter_add_card_filter_not (s := N2) (fun p => H = {p.1, p.2})
        convert (Nat.sub_eq_of_eq_add' this.symm).symm
      have hs1 : (N2.filter (fun p => H = {p.1, p.2})).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro p hp p' hp'
        simp only [mem_filter] at hp hp'
        have e : ({p.1, p.2} : Finset (Fin (2*k+1))) = {p'.1, p'.2} := hp.2.symm.trans hp'.2
        have em : ∀ y, y = p.1 ∨ y = p.2 ↔ y = p'.1 ∨ y = p'.2 := by
          intro y
          have := congrArg (fun s => y ∈ s) e
          simp only [mem_insert, mem_singleton, eq_iff_iff] at this
          exact this
        exact pair_inj _ _ _ _ (hN p hp.1) (hN p' hp'.1) em
      have hm' : (I0.filter (fun x => H ⊆ gz x)).card = ∑ p ∈ N2, (if H = {p.1, p.2} then k*(k-1) * ((2*k-1) * ((2*k-1) - 1)) else k*(k-1) * ((k-2)*((2*k-1)-1))) := by
        convert hm
      have hsum := e1
      rw [hf1, hm', hsplit, hf2] at hsum
      have he : (if H ⊆ B then 1 else 0) ≤ 1 := by split_ifs <;> simp
      have hd := arD k T.card N2.card (k*(k-1)) ((k-2)*(k+1)) (2*k-1) lam X _ _ _ hk
        (by rw [hTc, add_comm]; congr 1; rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, cardGam])
        rfl hlX (Finset.card_pos.mpr hNe) hs1 he hsum
      have hle : (k-1)*T.card - (N2.card*lam + (X - lam)) ≤ (k-1) * 2^(n-2) :=
        le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ hTn)
      constructor
      · intro hall p hp hpH hsub
        have h1' := hd.mp (hall b)
        have hs : (N2.filter (fun p => H = {p.1, p.2})).card = 1 :=
          le_antisymm hs1 (Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hpH.symm⟩⟩)
        have := h1' hs
        rw [if_pos hsub] at this
        exact absurd this one_ne_zero
      · intro hno i
        by_cases hi : i = b
        · rw [hi]
          apply hd.mpr
          intro hs
          obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_of_lt_of_le zero_lt_one (le_of_eq hs.symm))
          simp only [mem_filter] at hp
          rw [if_neg (hno p hp.1 hp.2.symm)]
        · exact le_trans hle (e2 i hi)
    constructor
    · rintro ⟨-, hv⟩
      refine ⟨hB, fun p hp hsub => ?_⟩
      have hc2 : ({p.1, p.2} : Finset (Fin (2*k+1))).card = 2 := card_pair (ne_of_lt (hN p hp))
      exact (key _ hc2).mp (hv _ hc2) p hp rfl hsub
    · rintro ⟨-, hno⟩
      refine ⟨hB, fun H hH => (key H hH).mpr ?_⟩
      intro p hp he hsub
      exact hno p hp (he ▸ hsub)

end

end PEqualNP.Outside.L_meta_60758

theorem PEqualNP.Outside.L_meta_60758 : ∀ v : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let I := Fin v
  ∀ E : Finset (Finset I), (∀ e ∈ E, e.card = 2) →
  let packing := fun A : Finset (Finset I) =>
    (∀ U ∈ A, U.card = 3 ∧ U.powersetCard 2 ⊆ E) ∧
      ∀ U ∈ A, ∀ V ∈ A, U ≠ V → (U ∩ V).card ≤ 1
  let realizes := fun (m : Nat) => (
    ∃ k : Nat, 2 ≤ k ∧ 2*k+1 ≤ 8*(m+2*v+1) ∧ ∀ n : Nat,
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
  let K := 2*k+1
  let physical := fun (z : Fin P) (F : Fin P → Finset (Fin K))
      (d : Nat) (B : Finset (Fin K)) =>
    B.card = k ∧ ∀ H : Finset (Fin K), H.card = 2 →
      let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P =>
        if j = z then i ∈ B else i ∈ F j)
      valid d (fun x => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card)
  let uniform := fun (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K)) =>
    T.card ≤ K^7 ∧ z ∈ T ∧ F z = ∅ ∧ (∀ j ∈ T, j ≠ z → (F j).card = k) ∧
      ∀ j : Fin P, j ∉ T → F j = ∅
  K^7 ≤ P →
    ∃ (T : Finset (Fin P)) (z : Fin P) (F : Fin P → Finset (Fin K))
      (d : Nat) (enc : (I → Bool) ↪ Finset (Fin K)) (live : Finset (Fin K)),
      uniform T z F ∧ live.card ≤ m ∧ (∀ B, physical z F d B ↔ ∃ s, enc s = B) ∧
      ∀ X ∈ E, ∀ pat : I → Bool, ∃ bad ⊆ live, bad.card ≤ 2 ∧
        ∀ s : I → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad)
  ∀ m : Nat, realizes m ↔ ∃ A : Finset (Finset I), packing A ∧ 4*(E.card-A.card) ≤ m := by
  intro v I E hE packing realizes m
  constructor
  · rintro ⟨k, hk2, hk8, hall⟩
    have hn := PEqualNP.Outside.L_meta_60758.bigN (2*k+1)
    obtain ⟨row⟩ := PEqualNP.Outside.L_meta_60758.rowE ((2*k+1)^7+1) ⟨0, by omega⟩
    obtain ⟨T, z, F, d, enc, live, hunif, hlive, hph, hbad⟩ := hall ((2*k+1)^7+1) ⟨0, by omega⟩ row hn
    obtain ⟨A, hA1, hA2, hA3⟩ := PEqualNP.Outside.L_meta_60758.lowerB v E hE (2*k+1) enc live hbad
    refine ⟨A, ⟨hA1, ?_⟩, by omega⟩
    intro U hU V hV hUV
    exact PEqualNP.Outside.L_meta_60758.interA U V (hA2 U hU V hV hUV)
  · rintro ⟨A, ⟨hA1, hA2⟩, hAm⟩
    have hA2' : ∀ U ∈ A, ∀ V ∈ A, U ≠ V → ∀ x ∈ U, ∀ y ∈ U, x ∈ V → y ∈ V → x = y := by
      intro U hU V hV hUV
      exact PEqualNP.Outside.L_meta_60758.interB U V (hA2 U hU V hV hUV)
    obtain ⟨k, hk2, hk8, hkp, hMk⟩ := PEqualNP.Outside.L_meta_60758.chooseK' (m + 2*v)
    refine ⟨k, hk2, hk8, ?_⟩
    intro n W bit neg raw need keeps valid b P row lo hi block K physical uniform hP
    obtain ⟨N2, enc, live, hN, hNe, hcl, hlive, hbad⟩ :=
      PEqualNP.Outside.L_meta_60758.upperB v E hE A hA1 hA2' k hk2 (by omega)
    obtain ⟨T, z, F, d, hunif, hph⟩ := PEqualNP.Outside.L_meta_60758.phys (dc := Classical.propDecidable)
      n k hk2 hkp N2 hN hNe b row hP
    refine ⟨T, z, F, d, enc, live, hunif, by omega, ?_, hbad⟩
    intro B
    refine (hph B).trans ?_
    refine Iff.trans ?_ (hcl B)
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
