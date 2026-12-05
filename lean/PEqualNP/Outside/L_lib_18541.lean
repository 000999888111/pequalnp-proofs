import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_18541 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = adj w v) →
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  ∀ u v : Fin n, adj u v = true →
    let Sc1 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum (fun w => u1 (c w));
    let Sc2 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum (fun w => u2 (c w));
    let Qc1 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum
      (fun w => u1 (c w) * u1 (c w) - 3 * u2 (c w) * u2 (c w));
    let Qc2 : ℤ := (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)).sum
      (fun w => 2 * u1 (c w) * u2 (c w));
    let C1 : ℤ := Sc1 * Sc1 - 3 * Sc2 * Sc2 - Qc1;
    let C2 : ℤ := 2 * Sc1 * Sc2 - Qc2;
    C1 = 2 * ((k : ℤ) - 1) * ((k : ℤ) * u1 (c u) - 2 * u1 (c v)) ∧
    C2 = -(2 * ((k : ℤ) - 1)) * ((k : ℤ) * u2 (c u) - 2 * u2 (c v)) ∧
    u1 (c u) * C1 - 3 * u2 (c u) * C2 = 8 * ((k : ℤ) - 1) * ((k : ℤ) + 1)) := by
  intro u1 u2 n k adj c hsym hproper heq u v huv Sc1 Sc2 Qc1 Qc2 C1 C2
  have hne : c u ≠ c v := hproper u v huv
  set S : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => adj u w = true ∧ w ≠ v)
  set T : ZMod 3 → Finset (Fin n) := fun a => Finset.univ.filter (fun w : Fin n => adj u w = true ∧ c w = a)
  have hT : ∀ a : ZMod 3, S.filter (fun w => c w = a) = (T a).erase v := by
    intro a
    ext w
    simp only [S, T, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, h1, h3⟩
    · rintro ⟨h2, h1, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩
  have hk1 : 1 ≤ k := by
    have hv : v ∈ T (c v) := by simp [T, huv]
    have hk : (T (c v)).card = k := heq u (c v) (Ne.symm hne)
    have hpos : 1 ≤ (T (c v)).card := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hcard : ∀ a : ZMod 3, (S.filter (fun w => c w = a)).card =
      if a = c u then 0 else if a = c v then k - 1 else k := by
    intro a
    rw [hT a]
    by_cases h1 : a = c u
    · rw [if_pos h1]
      have hempty : T (c u) = ∅ := by
        ext w
        constructor
        · intro hw
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact absurd hw.2 (hproper u w hw.1).symm
        · intro hw
          simp at hw
      rw [h1, hempty, Finset.erase_empty, Finset.card_empty]
    · rw [if_neg h1]
      by_cases h2 : a = c v
      · rw [if_pos h2, h2]
        have hv : v ∈ T (c v) := by simp [T, huv]
        have hk : (T (c v)).card = k := heq u (c v) (Ne.symm hne)
        rw [Finset.card_erase_of_mem hv, hk]
      · rw [if_neg h2]
        have hk : (T a).card = k := heq u a h1
        have hv : v ∉ T a := by
          intro hw
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          exact h2 hw.2.symm
        have herase : (T a).erase v = T a := by
          ext w
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨_, hw⟩
            exact hw
          · intro hw
            refine ⟨?_, hw⟩
            intro h
            exact hv (h ▸ hw)
        rw [herase, hk]
  have hZ : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by
    intro z
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    have hmem : z ∈ (Finset.univ : Finset (ZMod 3)) := Finset.mem_univ z
    rw [huniv] at hmem
    simpa using hmem
  have hthird : ∀ (x y : ZMod 3), x ≠ y → -(x + y) ≠ x ∧ -(x + y) ≠ y := by
    intro x y hxy
    rcases hZ x with rfl | rfl | rfl <;> rcases hZ y with rfl | rfl | rfl
    all_goals (try exact absurd rfl hxy)
    all_goals decide
  have hthird' : ∀ (x y z : ZMod 3), x ≠ y → z ≠ x → z ≠ y → z = -(x + y) := by
    intro x y z hxy hzx hzy
    rcases hZ x with rfl | rfl | rfl <;> rcases hZ y with rfl | rfl | rfl <;> rcases hZ z with rfl | rfl | rfl
    all_goals (try exact absurd rfl hxy)
    all_goals (try exact absurd rfl hzx)
    all_goals (try exact absurd rfl hzy)
    all_goals decide
  obtain ⟨a3, ha3u, ha3v, ha3w⟩ : ∃ a3 : ZMod 3, a3 ≠ c u ∧ a3 ≠ c v ∧
      ∀ w ∈ S, c w = c v ∨ c w = a3 := by
    refine ⟨-(c u + c v), (hthird (c u) (c v) hne).1, (hthird (c u) (c v) hne).2, ?_⟩
    intro w hw
    have hw' : adj u w = true ∧ w ≠ v := by simpa [S] using hw
    have h1 : c w ≠ c u := (hproper u w hw'.1).symm
    by_cases h2 : c w = c v
    · exact Or.inl h2
    · exact Or.inr (hthird' (c u) (c v) (c w) hne h1 h2)
  have hkey : ∀ (g : ZMod 3 → ℤ), S.sum (fun w => g (c w)) =
      ((k : ℤ) - 1) * g (c v) + (k : ℤ) * g a3 := by
    intro g
    have hunion : S = S.filter (fun w => c w = c v) ∪ S.filter (fun w => c w = a3) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw
        rcases ha3w w hw with h | h
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩)
        · exact hw
        · exact hw
    have hdisj : Disjoint (S.filter (fun w => c w = c v)) (S.filter (fun w => c w = a3)) := by
      rw [Finset.disjoint_filter]
      intro w _ h1 h2
      exact ha3v (h2.symm.trans h1)
    have hconst : ∀ (a : ZMod 3), (S.filter (fun w => c w = a)).sum (fun w => g (c w)) =
        ((S.filter (fun w => c w = a)).card : ℤ) * g a := by
      intro a
      have hcong : (S.filter (fun w => c w = a)).sum (fun w => g (c w)) =
          ∑ _ ∈ S.filter (fun w => c w = a), g a := by
        apply Finset.sum_congr rfl
        intro w hw
        simp only [Finset.mem_filter] at hw
        rw [hw.2]
      rw [hcong, Finset.sum_const, nsmul_eq_mul]
    rw [hunion, Finset.sum_union hdisj, hconst, hconst, hcard, hcard]
    rw [if_neg (Ne.symm hne), if_pos rfl, if_neg ha3u, if_neg ha3v]
    have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    rw [hcast]
  have hSc1 : Sc1 = ((k : ℤ) - 1) * u1 (c v) + (k : ℤ) * u1 a3 := hkey u1
  have hSc2 : Sc2 = ((k : ℤ) - 1) * u2 (c v) + (k : ℤ) * u2 a3 := hkey u2
  have hQc1 : Qc1 = ((k : ℤ) - 1) * (u1 (c v) * u1 (c v) - 3 * u2 (c v) * u2 (c v)) +
      (k : ℤ) * (u1 a3 * u1 a3 - 3 * u2 a3 * u2 a3) :=
    hkey (fun a => u1 a * u1 a - 3 * u2 a * u2 a)
  have hQc2 : Qc2 = ((k : ℤ) - 1) * (2 * u1 (c v) * u2 (c v)) + (k : ℤ) * (2 * u1 a3 * u2 a3) :=
    hkey (fun a => 2 * u1 a * u2 a)
  dsimp only [C1, C2]
  rw [hSc1, hSc2, hQc1, hQc2]
  have hid : ∀ (x y z : ZMod 3), x ≠ y → z ≠ x → z ≠ y →
      ((↑k - 1) * u1 y + ↑k * u1 z) * ((↑k - 1) * u1 y + ↑k * u1 z) -
        3 * ((↑k - 1) * u2 y + ↑k * u2 z) * ((↑k - 1) * u2 y + ↑k * u2 z) -
        ((↑k - 1) * (u1 y * u1 y - 3 * u2 y * u2 y) + ↑k * (u1 z * u1 z - 3 * u2 z * u2 z)) =
      2 * (↑k - 1) * (↑k * u1 x - 2 * u1 y) ∧
      2 * ((↑k - 1) * u1 y + ↑k * u1 z) * ((↑k - 1) * u2 y + ↑k * u2 z) -
        ((↑k - 1) * (2 * u1 y * u2 y) + ↑k * (2 * u1 z * u2 z)) =
      -(2 * (↑k - 1)) * (↑k * u2 x - 2 * u2 y) ∧
      u1 x * (((↑k - 1) * u1 y + ↑k * u1 z) * ((↑k - 1) * u1 y + ↑k * u1 z) -
        3 * ((↑k - 1) * u2 y + ↑k * u2 z) * ((↑k - 1) * u2 y + ↑k * u2 z) -
        ((↑k - 1) * (u1 y * u1 y - 3 * u2 y * u2 y) + ↑k * (u1 z * u1 z - 3 * u2 z * u2 z))) -
      3 * u2 x * (2 * ((↑k - 1) * u1 y + ↑k * u1 z) * ((↑k - 1) * u2 y + ↑k * u2 z) -
        ((↑k - 1) * (2 * u1 y * u2 y) + ↑k * (2 * u1 z * u2 z))) =
      8 * (↑k - 1) * (↑k + 1) := by
    intro x y z hxy hzx hzy
    have hu1 : u1 0 = 2 ∧ u1 1 = -1 ∧ u1 2 = -1 := by decide
    have hu2 : u2 0 = 0 ∧ u2 1 = 1 ∧ u2 2 = -1 := by decide
    rcases hZ x with rfl | rfl | rfl <;> rcases hZ y with rfl | rfl | rfl <;> rcases hZ z with rfl | rfl | rfl
    all_goals (try exact absurd rfl hxy)
    all_goals (try exact absurd rfl hzx)
    all_goals (try exact absurd rfl hzy)
    all_goals (simp only [hu1.1, hu1.2.1, hu1.2.2, hu2.1, hu2.2.1, hu2.2.2])
    all_goals (refine ⟨?_, ?_, ?_⟩)
    all_goals ring
  exact hid (c u) (c v) a3 hne ha3u ha3v
