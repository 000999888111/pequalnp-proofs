import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60511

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

theorem clique (v r : ℕ) (hr : 2 ≤ r) (hrv : r ≤ v) (D : Finset (Finset (Fin v)))
    (hD1 : ∀ U ∈ D, U.card = r ∨ U.card = r+1)
    (hD2 : ∀ X ∈ (univ : Finset (Fin v)).powersetCard r, ∃ U ∈ D, X ⊆ U) (k : ℕ)
    (hk : ∑ U ∈ D, 2^U.card < k) :
    ∃ (N2 : Finset (Fin (2*k+1) × Fin (2*k+1))) (enc : (Fin v → Bool) ↪ Finset (Fin (2*k+1)))
      (live : Finset (Fin (2*k+1))) (scope : Fin (2*k+1) → Finset (Fin v)) (word : Fin (2*k+1) → Fin v → Bool),
      (∀ p ∈ N2, p.1 < p.2) ∧ N2.Nonempty ∧
      (∀ B : Finset (Fin (2*k+1)), (B.card = k ∧ ∀ p ∈ N2, ¬ (p.1 ∈ B ∧ p.2 ∈ B)) ↔ ∃ s, enc s = B) ∧
      live.card = ∑ U ∈ D, 2^U.card ∧
      (∀ j ∈ live, scope j ∈ D ∧ ∀ s : Fin v → Bool, j ∈ enc s ↔ ∀ i ∈ scope j, s i = word j i) ∧
      (∀ U ∈ D, ∀ a : Fin v → Bool, ∃! j : Fin (2*k+1), j ∈ live ∧ scope j = U ∧ ∀ i ∈ U, word j i = a i) ∧
      ∀ X ∈ (univ : Finset (Fin v)).powersetCard r, ∀ U ∈ D, X ⊆ U → ∀ pat : Fin v → Bool,
        ∃ bad ⊆ live, bad.card = 2^(U.card-r) ∧ (∀ j ∈ bad, scope j = U) ∧
          ∀ s : Fin v → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad := by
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
  have hcov : ∀ i : Fin v, ∃ U ∈ D, i ∈ U := by
    intro i
    obtain ⟨X, hX1, hX2⟩ := Finset.exists_superset_card_eq (s := ({i} : Finset (Fin v))) (n := r)
      (by rw [card_singleton]; omega) (by rw [Fintype.card_fin]; exact hrv)
    obtain ⟨U, hU, hXU⟩ := hD2 X (mem_powersetCard.mpr ⟨subset_univ _, hX2⟩)
    exact ⟨U, hU, hXU (hX1 (mem_singleton_self i))⟩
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
  have hDne : D.Nonempty := by
    obtain ⟨X, hX⟩ : ((univ : Finset (Fin v)).powersetCard r).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by rw [card_univ, Fintype.card_fin]; exact hrv)
    obtain ⟨U, hU, _⟩ := hD2 X hX
    exact ⟨U, hU⟩
  have hD1' : 1 ≤ D.card := Finset.card_pos.mpr hDne
  have fwd : ∀ B : Finset (Fin (2*k+1)), B.card = k → (∀ p ∈ N2, ¬ (p.1 ∈ B ∧ p.2 ∈ B)) → ∃ s, enc0 s = B := by
    intro B hB hno
    have hp := hpair B hno
    have hnoiso : ∀ x ∈ B, x.val < m + (k - D.card) := by
      intro x hx
      by_contra hc
      obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < B.card) x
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
  refine ⟨N2, ⟨enc0, hinj⟩, live, scope, word, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; exact (mem_filter.mp hp).2.1
  · obtain ⟨U, hU⟩ := hDne
    have hUne : U.Nonempty := by
      rw [← Finset.card_pos]; rcases hD1 U hU with h | h <;> omega
    have ha := labS_spec D k hm (U, ∅) ((mem_Sset D _).mpr ⟨hU, empty_subset _⟩)
    have hb := labS_spec D k hm (U, U) ((mem_Sset D _).mpr ⟨hU, subset_refl _⟩)
    have hab : lab (U, ∅) ≠ lab (U, U) := by
      intro h
      have := congrArg (dec D k) h
      rw [ha.2, hb.2] at this
      exact hUne.ne_empty (Prod.mk.inj this).2.symm
    have hn : nadj (lab (U, ∅)) (lab (U, U)) :=
      Or.inr (Or.inr ⟨ha.1, hb.1, Or.inl (by simp only [scope]; rw [ha.2, hb.2])⟩)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(lab (U, ∅), lab (U, U)), mem_filter.mpr ⟨mem_univ _, h, hn⟩⟩
    · exact ⟨(lab (U, U), lab (U, ∅)), mem_filter.mpr ⟨mem_univ _, h, hsymm _ _ hn⟩⟩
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
  · rw [card_attachFin, card_range, hmM]
  · intro j hj
    rw [hlive] at hj
    exact ⟨((mem_Sset D _).mp (dec_spec D k hm j hj).1).1, hmemlive j hj⟩
  · intro U hU a
    have hl : (lab (loc a U)).val < m ∧ dec D k (lab (loc a U)) = loc a U := labS_spec D k hm _ (hloc a U hU)
    refine ⟨lab (loc a U), ⟨(hlive _).mpr hl.1, by simp only [scope]; rw [hl.2], ?_⟩, ?_⟩
    · intro i hi; simp only [word]; rw [hl.2]; simp only [loc, mem_filter]; cases ha : a i <;> simp [ha, hi]
    · rintro j ⟨hj, hsc, hw⟩
      rw [hlive] at hj
      obtain ⟨hdS, hld⟩ := dec_spec D k hm j hj
      rw [mem_Sset] at hdS
      rw [← hld]
      congr 1
      refine Prod.ext hsc ?_
      ext i
      simp only [loc, mem_filter]
      constructor
      · intro hi
        have hiU : i ∈ U := hsc ▸ hdS.2 hi
        refine ⟨hiU, ?_⟩
        have := hw i hiU
        simp only [word] at this
        rw [← this]; exact decide_eq_true hi
      · rintro ⟨hiU, ha⟩
        have := hw i hiU
        simp only [word] at this
        rw [ha] at this
        exact of_decide_eq_true this
  · intro X hX U hU hXU pat
    have hXc : X.card = r := (mem_powersetCard.mp hX).2
    let Ys := U.powerset.filter (fun Y => ∀ i ∈ X, (i ∈ Y ↔ pat i = true))
    have hYS : ∀ Y ∈ Ys, (U, Y) ∈ Sset D := fun Y hY =>
      (mem_Sset D _).mpr ⟨hU, mem_powerset.mp (mem_filter.mp hY).1⟩
    refine ⟨Ys.image (fun Y => lab (U, Y)), ?_, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hj
      rw [hlive]; exact (labS_spec D k hm _ (hYS Y hY)).1
    · rw [card_image_of_injOn]
      · have : Ys.card = (U \ X).powerset.card := by
          apply Finset.card_nbij' (fun Y => Y \ X) (fun Z => Z ∪ X.filter (fun i => pat i = true))
          · intro Y hY
            rw [mem_coe] at hY ⊢
            rw [mem_powerset]
            exact sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hY).1) (subset_refl _)
          · intro Z hZ
            rw [mem_coe, mem_powerset] at hZ
            rw [mem_coe, mem_filter, mem_powerset]
            refine ⟨union_subset (hZ.trans sdiff_subset) ((filter_subset _ _).trans hXU), ?_⟩
            intro i hi
            simp only [mem_union, mem_filter]
            constructor
            · rintro (h | h)
              · exact absurd hi (mem_sdiff.mp (hZ h)).2
              · exact h.2
            · intro h; exact Or.inr ⟨hi, h⟩
          · intro Y hY
            rw [mem_coe, mem_filter] at hY
            ext i
            simp only [mem_union, mem_sdiff, mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨hi, h⟩)
              · exact h
              · exact (hY.2 i hi).mpr h
            · intro h
              by_cases hi : i ∈ X
              · exact Or.inr ⟨hi, (hY.2 i hi).mp h⟩
              · exact Or.inl ⟨h, hi⟩
          · intro Z hZ
            rw [mem_coe, mem_powerset] at hZ
            ext i
            simp only [mem_union, mem_sdiff, mem_filter]
            constructor
            · rintro ⟨h | ⟨hi, _⟩, hn⟩
              · exact h
              · exact absurd hi hn
            · intro h; exact ⟨Or.inl h, (mem_sdiff.mp (hZ h)).2⟩
        rw [this, card_powerset, card_sdiff_of_subset hXU, hXc]
      · intro Y hY Y' hY' he
        have h1 := (labS_spec D k hm _ (hYS Y hY)).2
        have h2 := (labS_spec D k hm _ (hYS Y' hY')).2
        have : (U, Y) = (U, Y') := by rw [← h1, ← h2]; exact congrArg (dec D k) he
        exact (Prod.mk.inj this).2
    · intro j hj
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hj
      simp only [scope]; rw [(labS_spec D k hm _ (hYS Y hY)).2]
    · intro s
      constructor
      · intro hs hdisj
        apply disjoint_left.mp hdisj (mem_union_left _ (mem_image_of_mem _ hU))
        refine mem_image.mpr ⟨U.filter (fun i => s i = true), mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩, rfl⟩
        intro i hi; simp only [mem_filter]; rw [hs i hi]; simp [hXU hi]
      · intro hnd i hi
        obtain ⟨j, hj1, hj2⟩ := not_disjoint_iff.mp hnd
        obtain ⟨Y, hY, rfl⟩ := mem_image.mp hj2
        have hl := labS_spec D k hm _ (hYS Y hY)
        have := (hmemlive _ hl.1 s).mp hj1 i (by simp only [scope]; rw [hl.2]; exact hXU hi)
        simp only [word] at this
        rw [hl.2] at this
        rw [this]
        have h2 := (mem_filter.mp hY).2 i hi
        cases hp : pat i <;> simp_all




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
end PEqualNP.Outside.L_meta_60511

theorem PEqualNP.Outside.L_meta_60511 : ∀ v r : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  2 ≤ r → r ≤ v →
  let I := Fin v
  let layer := (Finset.univ : Finset I).powersetCard r
  ∀ D : Finset (Finset I), (∀ U ∈ D, U.card = r ∨ U.card = r+1) →
    (∀ X ∈ layer, ∃ U ∈ D, X ⊆ U) →
    let M := ∑ U ∈ D, 2^U.card
    ∃ k : Nat, 2 ≤ k ∧ 2*k+1 ≤ 8*(M+1) ∧ ∀ n : Nat,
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
  let valid := fun (demand : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < demand →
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
      (d : Nat) (enc : (I → Bool) ↪ Finset (Fin K)) (live : Finset (Fin K))
      (scope : Fin K → Finset I) (word : Fin K → I → Bool),
      uniform T z F ∧ live.card = M ∧ (∀ B, physical z F d B ↔ ∃ s, enc s = B) ∧
      (∀ j ∈ live, scope j ∈ D ∧ ∀ s : I → Bool,
        j ∈ enc s ↔ ∀ i ∈ scope j, s i = word j i) ∧
      (∀ U ∈ D, ∀ a : I → Bool, ∃! j : Fin K,
        j ∈ live ∧ scope j = U ∧ ∀ i ∈ U, word j i = a i) ∧
      ∀ X ∈ layer, ∀ U ∈ D, X ⊆ U → ∀ pat : I → Bool,
        ∃ bad ⊆ live, bad.card = 2^(U.card-r) ∧ (∀ j ∈ bad, scope j = U) ∧
          ∀ s : I → Bool, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad := by
  intro v r hr hrv I layer D hD1 hD2 M
  have hDne : D.Nonempty := by
    obtain ⟨X, hX⟩ : (layer).Nonempty := Finset.powersetCard_nonempty.mpr (by show r ≤ Fintype.card (Fin v); rw [Fintype.card_fin]; exact hrv)
    obtain ⟨U, hU, _⟩ := hD2 X hX
    exact ⟨U, hU⟩
  have hM : 1 ≤ M := by
    obtain ⟨U, hU⟩ := hDne
    exact le_trans (Nat.one_le_two_pow) (Finset.single_le_sum (f := fun U : Finset I => 2^U.card) (fun _ _ => Nat.zero_le _) hU)
  obtain ⟨k, hk2, hk8, hkp, hMk⟩ := PEqualNP.Outside.L_meta_60511.chooseK M hM
  refine ⟨k, hk2, hk8, ?_⟩
  intro n W bit neg raw need keeps valid b P row lo hi block K physical uniform hP
  obtain ⟨N2, enc, live, scope, word, hN, hNe, hcl, hlive, hl2, hl3, hl4⟩ :=
    PEqualNP.Outside.L_meta_60511.clique v r hr hrv D hD1 hD2 k hMk
  obtain ⟨T, z, F, d, hunif, hph⟩ := PEqualNP.Outside.L_meta_60511.phys (dc := Classical.propDecidable) n k hk2 hkp N2 hN hNe b row hP
  refine ⟨T, z, F, d, enc, live, scope, word, hunif, hlive, ?_, hl2, hl3, hl4⟩
  intro B
  refine (hph B).trans ?_
  refine Iff.trans ?_ (hcl B)
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
