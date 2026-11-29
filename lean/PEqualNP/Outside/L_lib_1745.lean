import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_1745
theorem p1_nofix {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (x : Fin n) : σ x ≠ x := by
  intro hx
  have hfix : ∀ j : ℕ, (σ^[j]) x = x := fun j => Function.iterate_fixed hx j
  have hy : ∃ y : Fin n, y ≠ x := by
    by_cases h0 : x = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [h0]
      intro h1
      have := congrArg Fin.val h1
      simp at this
    · exact ⟨⟨0, by omega⟩, fun h1 => h0 h1.symm⟩
  obtain ⟨y, hy⟩ := hy
  obtain ⟨j, hj⟩ := hc x y
  rw [hfix j] at hj
  exact hy hj.symm
theorem p1_good {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i, π i = i ∨ π i = σ i) : (∀ i, π i = i) ∨ (∀ i, π i = σ i) := by
  by_cases hex : ∃ i, π i = σ i
  · right
    obtain ⟨i, hi⟩ := hex
    have hstep : ∀ x, π x = σ x → π (σ x) = σ (σ x) := by
      intro x hx
      rcases hπ (σ x) with h1 | h1
      · exfalso
        have h2 : π x = π (σ x) := by rw [hx, h1]
        exact p1_nofix σ hn hc x (π.injective h2).symm
      · exact h1
    have hall : ∀ j : ℕ, π ((σ^[j]) i) = σ ((σ^[j]) i) := by
      intro j
      induction j with
      | zero => simpa using hi
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hstep _ ih
    intro y
    obtain ⟨j, hj⟩ := hc i y
    rw [← hj]
    exact hall j
  · left
    intro i
    rcases hπ i with h1 | h1
    · exact h1
    · exact absurd ⟨i, h1⟩ hex
theorem p1_par2 {n : ℕ} (a b : Fin n) (hab : a ≠ b) (D : Finset (Fin n)) :
    (({a, b} : Finset (Fin n)) ∩ D).card % 2 = 1 ↔ ¬(a ∈ D ↔ b ∈ D) := by
  by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
  · rw [Finset.insert_inter_of_mem ha, Finset.singleton_inter_of_mem hb, Finset.card_pair hab]
    simp [ha, hb]
  · rw [Finset.insert_inter_of_mem ha, Finset.singleton_inter_of_notMem hb]
    simp [ha, hb]
  · rw [Finset.insert_inter_of_notMem ha, Finset.singleton_inter_of_mem hb]
    simp [ha, hb]
  · rw [Finset.insert_inter_of_notMem ha, Finset.singleton_inter_of_notMem hb]
    simp [ha, hb]
theorem p1_neq_mod (x y : ℕ) (X Y : Prop) (hx : x % 2 = 1 ↔ X) (hy : y % 2 = 1 ↔ Y) :
    (x % 2 ≠ y % 2 ↔ ¬(X ↔ Y)) := by
  rw [← hx, ← hy]
  rcases Nat.mod_two_eq_zero_or_one x with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one y with h2 | h2 <;> simp [h1, h2]
theorem p1_pairpar {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b)
    (D : Finset (Fin n)) :
    ((({a, b} : Finset (Fin n)) ∩ D).card % 2 ≠ (({σ a, σ b} : Finset (Fin n)) ∩ D).card % 2) ↔
      ¬((¬(a ∈ D ↔ σ a ∈ D)) ↔ (¬(b ∈ D ↔ σ b ∈ D))) := by
  have hab' : σ a ≠ σ b := fun h1 => hab (σ.injective h1)
  rw [p1_neq_mod _ _ _ _ (p1_par2 a b hab D) (p1_par2 (σ a) (σ b) hab' D)]
  by_cases h1 : a ∈ D <;> by_cases h2 : b ∈ D <;> by_cases h3 : σ a ∈ D <;>
    by_cases h4 : σ b ∈ D <;> simp [h1, h2, h3, h4]
theorem p1_even {n : ℕ} (σ : Equiv.Perm (Fin n)) (D : Finset (Fin n)) :
    (Finset.univ.filter (fun x => ¬(x ∈ D ↔ σ x ∈ D))).card % 2 = 0 := by
  have h1 : ∀ x : Fin n, (if ¬(x ∈ D ↔ σ x ∈ D) then (1:ℕ) else 0) +
      2 * (if (x ∈ D ∧ σ x ∈ D) then (1:ℕ) else 0) =
      (if x ∈ D then (1:ℕ) else 0) + (if σ x ∈ D then (1:ℕ) else 0) := by
    intro x
    by_cases h1 : x ∈ D <;> by_cases h2 : σ x ∈ D <;> simp [h1, h2]
  have h2 : ∑ x : Fin n, ((if ¬(x ∈ D ↔ σ x ∈ D) then (1:ℕ) else 0) +
      2 * (if (x ∈ D ∧ σ x ∈ D) then (1:ℕ) else 0)) =
      ∑ x : Fin n, ((if x ∈ D then (1:ℕ) else 0) + (if σ x ∈ D then (1:ℕ) else 0)) :=
    Finset.sum_congr rfl (fun x _ => h1 x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have h3 : ∑ x : Fin n, (if σ x ∈ D then (1:ℕ) else 0) =
      ∑ x : Fin n, (if x ∈ D then (1:ℕ) else 0) :=
    Equiv.sum_comp σ (fun x => if x ∈ D then (1:ℕ) else 0)
  have h4 : (Finset.univ.filter (fun x => ¬(x ∈ D ↔ σ x ∈ D))).card =
      ∑ x : Fin n, (if ¬(x ∈ D ↔ σ x ∈ D) then (1:ℕ) else 0) := Finset.card_filter _ _
  omega
abbrev p1_R {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Prop) : Prop :=
  ∃ D : Finset (Fin n), ∀ x, (¬(x ∈ D ↔ σ x ∈ D) ↔ f x)
theorem p1_R_congr {n : ℕ} (σ : Equiv.Perm (Fin n)) (f g : Fin n → Prop) (hf : p1_R σ f)
    (hfg : ∀ x, f x ↔ g x) : p1_R σ g := by
  obtain ⟨D, hD⟩ := hf
  exact ⟨D, fun x => (hD x).trans (hfg x)⟩
theorem p1_R_xor {n : ℕ} (σ : Equiv.Perm (Fin n)) (f g : Fin n → Prop) (hf : p1_R σ f)
    (hg : p1_R σ g) : p1_R σ (fun x => ¬(f x ↔ g x)) := by
  obtain ⟨D1, h1⟩ := hf
  obtain ⟨D2, h2⟩ := hg
  refine ⟨Finset.univ.filter (fun x => ¬(x ∈ D1 ↔ x ∈ D2)), fun x => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← h1 x, ← h2 x]
  by_cases a1 : x ∈ D1 <;> by_cases a2 : x ∈ D2 <;> by_cases a3 : σ x ∈ D1 <;>
    by_cases a4 : σ x ∈ D2 <;> simp [a1, a2, a3, a4]
theorem p1_R_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Prop) (hf : ∀ x, ¬ f x) :
    p1_R σ f :=
  ⟨∅, fun x => by simp [hf x]⟩
theorem p1_R_step {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Fin n) :
    p1_R σ (fun x => ¬(x = σ y ↔ x = y)) := by
  refine ⟨{σ y}, fun x => ?_⟩
  simp only [Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq]
theorem p1_taut3 (A Y S : Prop) : (¬(¬(A ↔ Y) ↔ ¬(S ↔ Y)) ↔ ¬(A ↔ S)) := by
  by_cases a1 : A <;> by_cases a2 : Y <;> by_cases a3 : S <;> simp [a1, a2, a3]
theorem p1_R_iter {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    ∀ m : ℕ, p1_R σ (fun x => ¬(x = a ↔ x = (σ^[m]) a)) := by
  intro m
  induction m with
  | zero => exact p1_R_zero σ _ (fun x => by simp)
  | succ k ih =>
    refine p1_R_congr σ _ _ (p1_R_xor σ _ _ ih (p1_R_step σ ((σ^[k]) a))) (fun x => ?_)
    rw [Function.iterate_succ_apply']
    exact p1_taut3 _ _ _
theorem p1_R_pair {n : ℕ} (σ : Equiv.Perm (Fin n)) (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (a b : Fin n) : p1_R σ (fun x => ¬(x = a ↔ x = b)) := by
  obtain ⟨m, hm⟩ := hc a b
  have h1 := p1_R_iter σ a m
  rw [hm] at h1
  exact h1
theorem p1_R_even {n : ℕ} (σ : Equiv.Perm (Fin n)) (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (x0 : Fin n) : ∀ s : Finset (Fin n), (s.card % 2 = 0 → p1_R σ (fun x => x ∈ s)) ∧
      (s.card % 2 = 1 → p1_R σ (fun x => ¬(x ∈ s ↔ x = x0))) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => p1_R_zero σ _ (fun x => by simp), fun h1 => by simp at h1⟩
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha]
    have hax : ∀ x, x = a → x ∉ s := fun x hx => hx ▸ ha
    constructor
    · intro h2
      have h1 : s.card % 2 = 1 := by omega
      refine p1_R_congr σ _ _ (p1_R_xor σ _ _ (ih.2 h1) (p1_R_pair σ hc a x0)) (fun x => ?_)
      have h3 := hax x
      rw [Finset.mem_insert]
      by_cases a1 : x = a <;> by_cases a2 : x ∈ s <;> by_cases a3 : x = x0 <;>
        simp_all
    · intro h2
      have h1 : s.card % 2 = 0 := by omega
      refine p1_R_congr σ _ _ (p1_R_xor σ _ _ (ih.1 h1) (p1_R_pair σ hc a x0)) (fun x => ?_)
      have h3 := hax x
      rw [Finset.mem_insert]
      by_cases a1 : x = a <;> by_cases a2 : x ∈ s <;> by_cases a3 : x = x0 <;>
        simp_all
theorem p1_col {n : ℕ} (σ : Equiv.Perm (Fin n)) (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (x0 : Fin n) (C : Finset (Fin n)) (hC : C.card % 2 = 0) :
    ∃ D : Finset (Fin n), ∀ x, (¬(x ∈ D ↔ σ x ∈ D) ↔ x ∈ C) :=
  (p1_R_even σ hc x0 C).1 hC
theorem p1_ne_pair {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (x y : Fin n) (hxy : x ≠ y) :
    ({x, y} : Finset (Fin n)) ≠ {σ x, σ y} := by
  intro heq
  have hx : σ x ∈ ({x, y} : Finset (Fin n)) := by rw [heq]; simp
  have hy : σ y ∈ ({x, y} : Finset (Fin n)) := by rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have nx := p1_nofix σ hn hc x
  have ny := p1_nofix σ hn hc y
  have hsx : σ x = y := by tauto
  have hsy : σ y = x := by tauto
  have horb : ∀ j : ℕ, (σ^[j]) x = x ∨ (σ^[j]) x = y := by
    intro j
    induction j with
    | zero => left; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h1 | h1
      · right; rw [h1, hsx]
      · left; rw [h1, hsy]
  have hcard : ({x, y} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_pair hxy, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨j, hj⟩ := hc x z
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases horb j with h1 | h1
  · rw [hj] at h1; exact hz (Or.inl h1)
  · rw [hj] at h1; exact hz (Or.inr h1)
theorem p1_reduce {n h : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (P : Fin h → Finset (Fin n))
    (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)) (hU : U.card = 2)
    (hπ : ∀ i, π i = i ∨ π i = σ i) (hρ : ∀ i, ρ i = i ∨ ρ i = σ i)
    (hST : U.image (fun i => π i) ≠ U.image (fun i => ρ i)) :
    ∃ a b : Fin n, a ≠ b ∧ (Finset.univ.filter (fun j =>
        (U.image (fun i => π i) ∩ P j).card % 2 ≠ (U.image (fun i => ρ i) ∩ P j).card % 2)) =
      Finset.univ.filter (fun j => ¬((¬(a ∈ P j ↔ σ a ∈ P j)) ↔ (¬(b ∈ P j ↔ σ b ∈ P j)))) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hU
  refine ⟨a, b, hab, ?_⟩
  have hid : ∀ τ : Equiv.Perm (Fin n), (∀ i, τ i = i) →
      ({a, b} : Finset (Fin n)).image (fun i => τ i) = {a, b} := by
    intro τ hτ; simp [hτ]
  have hsg : ∀ τ : Equiv.Perm (Fin n), (∀ i, τ i = σ i) →
      ({a, b} : Finset (Fin n)).image (fun i => τ i) = {σ a, σ b} := by
    intro τ hτ; simp [hτ]
  rcases p1_good σ hn hc π hπ with h1 | h1 <;> rcases p1_good σ hn hc ρ hρ with h2 | h2
  · exact (hST (by rw [hid π h1, hid ρ h2])).elim
  · rw [hid π h1, hsg ρ h2]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact p1_pairpar σ a b hab (P j)
  · rw [hsg π h1, hid ρ h2]
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ne_comm]
    exact p1_pairpar σ a b hab (P j)
  · exact (hST (by rw [hsg π h1, hsg ρ h2])).elim
theorem p1_core (n h : ℕ) (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (r : ℕ) :
    (∃ P : Fin h → Finset (Fin n), ∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), U.card = 2 →
      (∀ i, π i = i ∨ π i = σ i) → (∀ i, ρ i = i ∨ ρ i = σ i) →
      U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
      r ≤ (Finset.univ.filter (fun j =>
        (U.image (fun i => π i) ∩ P j).card % 2 ≠ (U.image (fun i => ρ i) ∩ P j).card % 2)).card) ↔
    ∃ A : Fin n → Finset (Fin h),
      (∀ j : Fin h, (Finset.univ.filter (fun x => j ∈ A x)).card % 2 = 0) ∧
      ∀ x y : Fin n, x ≠ y → r ≤ ((A x \ A y) ∪ (A y \ A x)).card := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨fun x => Finset.univ.filter (fun j => ¬(x ∈ P j ↔ σ x ∈ P j)), fun j => ?_,
      fun x y hxy => ?_⟩
    · refine (congrArg (fun s : Finset (Fin n) => s.card % 2) ?_).trans (p1_even σ (P j))
      ext x
      simp
    · have h2 : ({x, y} : Finset (Fin n)).image (fun i => (1 : Equiv.Perm (Fin n)) i) = {x, y} := by
        simp
      have h3 : ({x, y} : Finset (Fin n)).image (fun i => σ i) = {σ x, σ y} := by simp
      have h1 := hP {x, y} 1 σ (Finset.card_pair hxy) (fun i => Or.inl rfl) (fun i => Or.inr rfl)
        (by rw [h2, h3]; exact p1_ne_pair σ hn hc x y hxy)
      rw [h2, h3] at h1
      convert h1 using 2
      ext j
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [p1_pairpar σ x y hxy (P j)]
      tauto
  · rintro ⟨A, hA, hd⟩
    have hx0 : 0 < n := by omega
    choose D hD using fun j => p1_col σ hc ⟨0, hx0⟩ (Finset.univ.filter (fun x => j ∈ A x)) (hA j)
    refine ⟨D, fun U π ρ hU hπ hρ hST => ?_⟩
    obtain ⟨a, b, hab, he⟩ := p1_reduce σ hn hc D U π ρ hU hπ hρ hST
    rw [he]
    convert hd a b hab using 2
    ext j
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hD j a, hD j b]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
theorem part1 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let ColSet := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let works := fun (P : Fin h → ColSet) (r : Nat) =>
    ∀ (U : ColSet) (π ρ : Equiv.Perm (Fin n)), U.card = 2 → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      S ≠ T → r ≤ (Finset.univ.filter (fun j =>
        (S ∩ P j).card % 2 ≠ (T ∩ P j).card % 2)).card
  let cost := fun (P : Fin h → ColSet) => ∑ j, (P j).card
  (∀ r : Nat, (∃ P, works P r) ↔ ∃ A : Fin n → Finset (Fin h),
    (∀ j : Fin h, (Finset.univ.filter (fun x => j ∈ A x)).card % 2 = 0) ∧
    ∀ x y : Fin n, x ≠ y → r ≤ ((A x \ A y) ∪ (A y \ A x)).card) := by
  intro n h σ hn hc
  dsimp only
  intro r
  convert p1_core n h σ hn hc r
theorem p2_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (S : Set (Fin n)) (hS : ∀ x ∈ S, σ x ∈ S) (y : Fin n) (hy : y ∈ S) (z : Fin n) : z ∈ S := by
  obtain ⟨k, rfl⟩ := hc y z
  induction k with
  | zero => simpa using hy
  | succ k ih => rw [Function.iterate_succ_apply']; exact hS _ ih
theorem p2_nofix {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (y : Fin n) : σ y ≠ y := by
  intro hy
  have hS : ∀ x ∈ ({y} : Set (Fin n)), σ x ∈ ({y} : Set (Fin n)) := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx ⊢
    rw [hx, hy]
  have h0 := p2_inv σ hc {y} hS y rfl ⟨0, by omega⟩
  have h1 := p2_inv σ hc {y} hS y rfl ⟨1, by omega⟩
  rw [Set.mem_singleton_iff] at h0 h1
  have := h0.trans h1.symm
  simp [Fin.ext_iff] at this
theorem p2_good {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ i, π i = i ∨ π i = σ i) :
    (∀ i, π i = i) ∨ (∀ i, π i = σ i) := by
  by_cases h : ∀ i, π i = i
  · exact Or.inl h
  · right
    simp only [not_forall] at h
    obtain ⟨i0, hi0⟩ := h
    have hi0' : π i0 = σ i0 := (hπ i0).resolve_left hi0
    intro z
    refine p2_inv σ hc {x | π x = σ x} ?_ i0 hi0' z
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rcases hπ (σ x) with h1 | h1
    · exfalso
      have : π (σ x) = π x := by rw [h1, hx]
      exact p2_nofix σ hn hc x (π.injective this)
    · exact h1
theorem p2_pair_ne {n : ℕ} {dE : DecidableEq (Fin n)} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (a b : Fin n) (hab : a ≠ b) :
    ({a, b} : Finset (Fin n)) ≠ {σ a, σ b} := by
  intro heq
  have ha : σ a ∈ ({a, b} : Finset (Fin n)) := by rw [heq]; simp
  have hb : σ b ∈ ({a, b} : Finset (Fin n)) := by rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  have hna := p2_nofix σ (by omega) hc a
  have hnb := p2_nofix σ (by omega) hc b
  have h1 : σ a = b := ha.resolve_left hna
  have h2 : σ b = a := hb.resolve_right hnb
  have hall : ∀ z, z ∈ ({a, b} : Set (Fin n)) := by
    refine p2_inv σ hc {a, b} ?_ a (by simp)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl
    · right; exact h1
    · left; exact h2
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := by
    intro z _
    have := hall z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact this
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at h3
  have h4 := Finset.card_le_two (a := a) (b := b)
  omega
theorem p2_par {α : Type*} {dE : DecidableEq α} (a b : α) (hab : a ≠ b) (Q : Finset α) :
    (({a, b} : Finset α) ∩ Q).card % 2 = 0 ↔ (a ∈ Q ↔ b ∈ Q) := by
  by_cases ha : a ∈ Q <;> by_cases hb : b ∈ Q
  · rw [Finset.insert_inter_of_mem ha, Finset.singleton_inter_of_mem hb, Finset.card_pair hab]
    simp [ha, hb]
  · rw [Finset.insert_inter_of_mem ha, Finset.singleton_inter_of_notMem hb]
    simp [ha, hb]
  · rw [Finset.insert_inter_of_notMem ha, Finset.singleton_inter_of_mem hb]
    simp [ha, hb]
  · rw [Finset.insert_inter_of_notMem ha, Finset.singleton_inter_of_notMem hb]
    simp [ha, hb]
theorem p2_mod2 (x y : ℕ) : x % 2 = y % 2 ↔ (x % 2 = 0 ↔ y % 2 = 0) := by
  constructor
  · intro e; rw [e]
  · intro e
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp_all
theorem p2_pardiff {α : Type*} {dE : DecidableEq α} (a b c d : α) (hab : a ≠ b) (hcd : c ≠ d)
    (Q : Finset α) :
    (({a, b} : Finset α) ∩ Q).card % 2 ≠ (({c, d} : Finset α) ∩ Q).card % 2 ↔
      ¬((a ∈ Q ↔ c ∈ Q) ↔ (b ∈ Q ↔ d ∈ Q)) := by
  rw [Ne, p2_mod2, p2_par a b hab, p2_par c d hcd]
  tauto
theorem p2_img {α : Type*} {dE : DecidableEq α} (f : α → α) (a b : α) :
    Finset.image f ({a, b} : Finset α) = {f a, f b} := by
  rw [Finset.image_insert, Finset.image_singleton]
theorem p2_works_iff {n h : ℕ} {dE : DecidableEq (Fin n)} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (P : Fin h → Finset (Fin n))
    {dF : ∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), DecidablePred (fun j : Fin h =>
      (Finset.image (fun i => π i) U ∩ P j).card % 2 ≠ (Finset.image (fun i => ρ i) U ∩ P j).card % 2)} :
    (∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), U.card = 2 →
      (∀ i, π i = i ∨ π i = σ i) → (∀ i, ρ i = i ∨ ρ i = σ i) →
      Finset.image (fun i => π i) U ≠ Finset.image (fun i => ρ i) U →
      1 ≤ (@Finset.filter (Fin h) (fun j =>
        (Finset.image (fun i => π i) U ∩ P j).card % 2 ≠ (Finset.image (fun i => ρ i) U ∩ P j).card % 2)
        (dF U π ρ) Finset.univ).card) ↔
    (∀ a b : Fin n, a ≠ b → ∃ j, ¬((a ∈ P j ↔ σ a ∈ P j) ↔ (b ∈ P j ↔ σ b ∈ P j))) := by
  have hsab : ∀ a b : Fin n, a ≠ b → σ a ≠ σ b := fun a b hab e => hab (σ.injective e)
  constructor
  · intro hP a b hab
    have hne : Finset.image (fun i => (1 : Equiv.Perm (Fin n)) i) {a, b} ≠
        Finset.image (fun i => σ i) {a, b} := by
      rw [p2_img, p2_img]
      simpa using p2_pair_ne σ hn hc a b hab
    have h1 := hP {a, b} 1 σ (Finset.card_pair hab) (fun i => Or.inl rfl) (fun i => Or.inr rfl) hne
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h1
    refine ⟨j, ?_⟩
    have hj2 := (Finset.mem_filter.mp hj).2
    rw [p2_img, p2_img] at hj2
    simp only [Equiv.Perm.coe_one, id_eq] at hj2
    exact (p2_pardiff a b (σ a) (σ b) hab (hsab a b hab) (P j)).mp hj2
  · intro key U π ρ hU hπ hρ hST
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hU
    have hπ' := p2_good σ (by omega) hc π hπ
    have hρ' := p2_good σ (by omega) hc ρ hρ
    obtain ⟨j, hj⟩ := key a b hab
    have hd := (p2_pardiff (dE := dE) a b (σ a) (σ b) hab (hsab a b hab) (P j)).mpr hj
    refine Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [p2_img, p2_img] at hST ⊢
    rcases hπ' with h1 | h1 <;> rcases hρ' with h2 | h2 <;>
      simp only [h1, h2] at hST ⊢
    · exact absurd rfl hST
    · exact hd
    · exact Ne.symm hd
    · exact absurd rfl hST
theorem p2_xor_card {α : Type*} (s : Finset α) (p r : α → Prop) {dp : DecidablePred p}
    {dr : DecidablePred r} {d1 : DecidablePred (fun x => ¬(p x ↔ r x))}
    {d2 : DecidablePred (fun x => p x ∧ r x)} :
    (s.filter (fun x => ¬(p x ↔ r x))).card + 2 * (s.filter (fun x => p x ∧ r x)).card =
      (s.filter p).card + (s.filter r).card := by
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : p x <;> by_cases hr : r x <;> simp [hp, hr]
theorem p2_col_even {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (Q : Finset α) :
    (Finset.univ.filter (fun x => ¬(x ∈ Q ↔ σ x ∈ Q))).card % 2 = 0 := by
  have e1 : (Finset.univ.filter (fun x => ¬(x ∈ Q ↔ σ x ∈ Q))).card +
      2 * (Finset.univ.filter (fun x => x ∈ Q ∧ σ x ∈ Q)).card =
      (Finset.univ.filter (fun x => x ∈ Q)).card + (Finset.univ.filter (fun x => σ x ∈ Q)).card :=
    p2_xor_card _ _ _
  have e2 : (Finset.univ.filter (fun x => σ x ∈ Q)).card =
      (Finset.univ.filter (fun x => x ∈ Q)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp σ (fun y => if y ∈ Q then 1 else 0)
  omega
theorem p2_even_all {h : ℕ} (j j' : Fin h) (hjj : j ≠ j') :
    (Finset.univ.filter (fun s : Finset (Fin h) => j ∈ s)).card % 2 = 0 := by
  have e1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun s : Finset (Fin h) => j ∈ s)) (fun s => j' ∈ s)
  have e2 : ((Finset.univ.filter (fun s : Finset (Fin h) => j ∈ s)).filter (fun s => j' ∈ s)).card =
      ((Finset.univ.filter (fun s : Finset (Fin h) => j ∈ s)).filter (fun s => ¬ j' ∈ s)).card := by
    apply Finset.card_nbij' (fun s => s.erase j') (fun s => insert j' s)
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hs
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hjj, hs.1.2⟩⟩, Finset.notMem_erase j' s⟩
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hs
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, Finset.mem_insert_of_mem hs.1.2⟩, Finset.mem_insert_self j' s⟩
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter] at hs
      exact Finset.insert_erase hs.2
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter] at hs
      exact Finset.erase_insert hs.2
  omega
theorem p2_two_missing {n h : ℕ} (hn : 3 ≤ n) (B : Fin n → Finset (Fin h))
    (hB : Function.Injective B)
    (hcol : ∀ j, (Finset.univ.filter (fun x => j ∈ B x)).card % 2 = 0) (heq : n + 2 = 2^h) :
    False := by
  have hh : 2 ≤ h := by
    by_contra hlt
    have : 2^h ≤ 2^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hIc : (Finset.univ.image B).card = n := by
    rw [Finset.card_image_of_injective _ hB, Finset.card_univ, Fintype.card_fin]
  have hJc : ((Finset.univ : Finset (Finset (Fin h))) \ Finset.univ.image B).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image B))
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    omega
  obtain ⟨C, D, hCD, hJeq⟩ := Finset.card_eq_two.mp hJc
  have : ∃ j, ¬ (j ∈ C ↔ j ∈ D) := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hCD (Finset.ext hne)
  obtain ⟨j, hj⟩ := this
  obtain ⟨j', hj'⟩ : ∃ j' : Fin h, j ≠ j' := by
    by_cases h0 : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  have htot := p2_even_all j j' hj'
  have hsplit : (Finset.univ.filter (fun s : Finset (Fin h) => j ∈ s)).card =
      ((Finset.univ.image B).filter (fun s => j ∈ s)).card +
      (((Finset.univ : Finset (Finset (Fin h))) \ Finset.univ.image B).filter (fun s => j ∈ s)).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff),
      ← Finset.filter_union, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hIf : ((Finset.univ.image B).filter (fun s => j ∈ s)).card =
      (Finset.univ.filter (fun x => j ∈ B x)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hB]
  have hJf : (((Finset.univ : Finset (Finset (Fin h))) \ Finset.univ.image B).filter
      (fun s => j ∈ s)).card = 1 := by
    rw [hJeq, Finset.filter_insert, Finset.filter_singleton]
    by_cases hC : j ∈ C
    · have hD : j ∉ D := fun hD => hj ⟨fun _ => hD, fun _ => hC⟩
      simp [hC, hD]
    · have hD : j ∈ D := by tauto
      simp [hC, hD]
  have := hcol j
  omega
theorem p2_fwd {n h : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n) (P : Fin h → Finset (Fin n))
    (key : ∀ a b : Fin n, a ≠ b → ∃ j, ¬((a ∈ P j ↔ σ a ∈ P j) ↔ (b ∈ P j ↔ σ b ∈ P j))) :
    n ≤ 2^h ∧ n + 2 ≠ 2^h := by
  let B : Fin n → Finset (Fin h) := fun x => Finset.univ.filter (fun j => ¬(x ∈ P j ↔ σ x ∈ P j))
  have hB : Function.Injective B := by
    intro a b hab
    by_contra hne
    obtain ⟨j, hj⟩ := key a b hne
    have : j ∈ B a ↔ j ∈ B b := by rw [hab]
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at this
    tauto
  have hcol : ∀ j, (Finset.univ.filter (fun x => j ∈ B x)).card % 2 = 0 := by
    intro j
    have := p2_col_even σ (P j)
    convert this using 3
    ext x
    simp [B]
  constructor
  · have := Fintype.card_le_of_injective B hB
    simpa [Fintype.card_finset] using this
  · intro heq
    exact p2_two_missing hn B hB hcol heq
theorem p2_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) :
    ∃ pos : Fin n → ℕ, (∀ x, pos x < n) ∧ Function.Injective pos ∧
      ∀ x, pos (σ x) = (pos x + 1) % n := by
  have x0 : Fin n := ⟨0, hn⟩
  have hper : Function.IsPeriodicPt σ (orderOf σ) x0 := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
    rfl
  have hm0 : 0 < Function.minimalPeriod σ x0 := hper.minimalPeriod_pos (orderOf_pos σ)
  choose f hf using hc x0
  obtain ⟨pos, hpos1, hpos2⟩ : ∃ pos : Fin n → ℕ, (∀ y, σ^[pos y] x0 = y) ∧
      (∀ y, pos y < Function.minimalPeriod σ x0) :=
    ⟨fun y => f y % Function.minimalPeriod σ x0,
      fun y => by rw [Function.iterate_mod_minimalPeriod_eq]; exact hf y,
      fun y => Nat.mod_lt _ hm0⟩
  have hinj : Function.Injective pos := by
    intro a b hab
    rw [← hpos1 a, ← hpos1 b, hab]
  have hmn : Function.minimalPeriod σ x0 = n := by
    apply le_antisymm
    · have := Fintype.card_le_of_injective
        (fun k : Fin (Function.minimalPeriod σ x0) => σ^[k.val] x0) (by
          intro k1 k2 hk
          exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := x0)
            k1.isLt k2.isLt hk))
      simpa using this
    · have := Fintype.card_le_of_injective
        (fun y : Fin n => (⟨pos y, hpos2 y⟩ : Fin (Function.minimalPeriod σ x0))) (by
          intro a b hab
          exact hinj (congrArg Fin.val hab))
      simpa using this
  refine ⟨pos, fun x => hmn ▸ hpos2 x, hinj, fun x => ?_⟩
  have h1 : σ^[(pos x + 1) % Function.minimalPeriod σ x0] x0 = σ x := by
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply', hpos1]
  have h2 : σ^[pos (σ x)] x0 = σ x := hpos1 (σ x)
  have := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑σ) (x := x0) (hpos2 (σ x))
    (Nat.mod_lt _ hm0) (h2.trans h1.symm)
  rw [this, hmn]
def p2_G (m : ℕ) : ℕ := if m % 4 = 0 then 0 else if m % 4 = 1 then m - 1 else if m % 4 = 2 then 1 else m
theorem p2_xe (a : ℕ) (ha : a % 2 = 0) : a ^^^ 1 = a + 1 := by
  have h1 : (a ^^^ 1) / 2 = a / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : (a ^^^ 1) % 2 = 1 := by rw [Nat.xor_mod_two_eq_one]; simp [ha]
  omega
theorem p2_xo (a : ℕ) (ha : a % 2 = 1) : a ^^^ 1 = a - 1 := by
  have h1 : (a ^^^ 1) / 2 = a / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : ¬ (a ^^^ 1) % 2 = 1 := by rw [Nat.xor_mod_two_eq_one]; simp [ha]
  omega
theorem p2_G_le (m : ℕ) : p2_G m ≤ m := by
  unfold p2_G
  split_ifs <;> omega
theorem p2_G_three (m : ℕ) (hm : m % 4 = 3) : p2_G m = m := by
  unfold p2_G
  simp [hm]
theorem p2_G_xor (m : ℕ) : p2_G m ^^^ p2_G (m + 1) = m := by
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h
  · have h' : (m + 1) % 4 = 1 := by omega
    unfold p2_G
    simp [h, h']
  · have h' : (m + 1) % 4 = 2 := by omega
    unfold p2_G
    simp [h, h']
    rw [p2_xe (m - 1) (by omega)]
    omega
  · have h' : (m + 1) % 4 = 3 := by omega
    unfold p2_G
    simp [h, h']
    rw [Nat.xor_comm, p2_xo (m + 1) (by omega)]
    omega
  · have h' : (m + 1) % 4 = 0 := by omega
    unfold p2_G
    simp [h, h']
theorem p2_G0 : p2_G 0 = 0 := by decide
theorem p2_G4 : p2_G 4 = 0 := by decide
theorem p2_G12 : p2_G 12 = 0 := by decide
theorem p2_num (n h : ℕ) (hn : 3 ≤ n) (h1 : n ≤ 2^h) (h2 : n + 2 ≠ 2^h) :
    ∃ g F : ℕ → ℕ, (∀ k < n, g k < 2^h) ∧ (∀ k < n, g k ^^^ g ((k+1) % n) = F k) ∧
      (∀ k < n, ∀ k' < n, F k = F k' → k = k') := by
  have hh : 2 ≤ h := by
    by_contra hlt
    have : 2^h ≤ 2^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h4 : 2^h % 4 = 0 := by
    obtain ⟨t, rfl⟩ : ∃ t, h = t + 2 := ⟨h - 2, by omega⟩
    rw [pow_add]
    norm_num
  have hpos : 0 < 2^h := Nat.two_pow_pos h
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with r | r | r | r
  · refine ⟨p2_G, fun k => k, ?_, ?_, ?_⟩
    · intro k hk
      have := p2_G_le k
      omega
    · intro k hk
      by_cases hk1 : k + 1 < n
      · rw [Nat.mod_eq_of_lt hk1]
        exact p2_G_xor k
      · have e : k + 1 = n := by omega
        rw [e, Nat.mod_self, p2_G_three k (by omega), p2_G0, Nat.xor_zero]
    · intro k _ k' _ e
      exact e
  · refine ⟨fun k => if k = 0 then 0 else p2_G (k + 3),
      fun k => if k = 0 then 0 else k + 3, ?_, ?_, ?_⟩
    · intro k hk
      dsimp only
      split_ifs
      · exact hpos
      · have := p2_G_le (k + 3)
        omega
    · intro k hk
      dsimp only
      by_cases hk0 : k = 0
      · subst hk0
        rw [Nat.mod_eq_of_lt (by omega)]
        simp [p2_G4]
      · by_cases hk1 : k + 1 < n
        · rw [Nat.mod_eq_of_lt hk1]
          simp only [hk0, ↓reduceIte, Nat.add_one_ne_zero]
          have := p2_G_xor (k + 3)
          rw [show k + 3 + 1 = k + 1 + 3 by omega] at this
          exact this
        · have e : k + 1 = n := by omega
          rw [e, Nat.mod_self]
          simp only [hk0, ↓reduceIte]
          rw [p2_G_three (k + 3) (by omega), Nat.xor_zero]
    · intro k hk k' hk' e
      dsimp only at e
      split_ifs at e <;> omega
  · refine ⟨fun k => if k = 0 then 0 else if k = 1 then 0 else if k = 2 then 1 else
        if k = 3 then 5 else if k = 4 then 3 else if k = 5 then 11 else p2_G (k + 6),
      fun k => if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 4 else
        if k = 3 then 6 else if k = 4 then 8 else if k = 5 then 11 else k + 6, ?_, ?_, ?_⟩
    · intro k hk
      dsimp only
      have := p2_G_le (k + 6)
      split_ifs <;> omega
    · intro k hk
      dsimp only
      by_cases hk5 : k < 5
      · rw [Nat.mod_eq_of_lt (by omega)]
        interval_cases k <;> decide
      · by_cases hk6 : k = 5
        · subst hk6
          by_cases hn6 : n = 6
          · subst hn6
            decide
          · rw [Nat.mod_eq_of_lt (by omega)]
            simp only [↓reduceIte]
            norm_num [p2_G12]
        · by_cases hk1 : k + 1 < n
          · rw [Nat.mod_eq_of_lt hk1]
            have := p2_G_xor (k + 6)
            rw [show k + 6 + 1 = k + 1 + 6 by omega] at this
            simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
              show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega,
              show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega, show k + 1 ≠ 2 by omega,
              show k + 1 ≠ 3 by omega, show k + 1 ≠ 4 by omega, show k + 1 ≠ 5 by omega,
              ↓reduceIte]
            exact this
          · have e : k + 1 = n := by omega
            rw [e, Nat.mod_self]
            simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
              show k ≠ 3 by omega, show k ≠ 4 by omega, show k ≠ 5 by omega, ↓reduceIte]
            rw [p2_G_three (k + 6) (by omega), Nat.xor_zero]
    · intro k hk k' hk' e
      dsimp only at e
      split_ifs at e <;> omega
  · refine ⟨fun k => p2_G (k + 1), fun k => k + 1, ?_, ?_, ?_⟩
    · intro k hk
      dsimp only
      have := p2_G_le (k + 1)
      omega
    · intro k hk
      dsimp only
      by_cases hk1 : k + 1 < n
      · rw [Nat.mod_eq_of_lt hk1]
        exact p2_G_xor (k + 1)
      · have e : k + 1 = n := by omega
        have e1 : p2_G (0 + 1) = 0 := by decide
        rw [e, Nat.mod_self, p2_G_three n r, e1, Nat.xor_zero]
    · intro k _ k' _ e
      dsimp only at e
      omega
theorem p2_bits {h : ℕ} (u u' v v' : ℕ) (hu : u < 2^h) (hu' : u' < 2^h) (hv : v < 2^h)
    (hv' : v' < 2^h)
    (H : ∀ j : Fin h, ((u.testBit j = true ↔ u'.testBit j = true) ↔
      (v.testBit j = true ↔ v'.testBit j = true))) : u ^^^ u' = v ^^^ v' := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor]
  by_cases hi : i < h
  · have := H ⟨i, hi⟩
    simp only at this
    revert this
    generalize u.testBit i = x1
    generalize u'.testBit i = x2
    generalize v.testBit i = x3
    generalize v'.testBit i = x4
    cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> simp
  · have hle : 2^h ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega : u < 2^i), Nat.testBit_eq_false_of_lt (by omega : u' < 2^i),
      Nat.testBit_eq_false_of_lt (by omega : v < 2^i), Nat.testBit_eq_false_of_lt (by omega : v' < 2^i)]
theorem p2_bwd {n h : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (h1 : n ≤ 2^h) (h2 : n + 2 ≠ 2^h) :
    ∃ P : Fin h → Finset (Fin n), ∀ a b : Fin n, a ≠ b →
      ∃ j, ¬((a ∈ P j ↔ σ a ∈ P j) ↔ (b ∈ P j ↔ σ b ∈ P j)) := by
  obtain ⟨pos, hpos, hinj, hσ⟩ := p2_pos σ (by omega) hc
  obtain ⟨g, F, hg, hgF, hF⟩ := p2_num n h hn h1 h2
  refine ⟨fun j => Finset.univ.filter (fun x => (g (pos x)).testBit j.val = true), ?_⟩
  intro a b hab
  by_contra hcon
  simp only [not_exists, not_not, Finset.mem_filter, Finset.mem_univ, true_and] at hcon
  have e : F (pos a) = F (pos b) := by
    rw [← hgF _ (hpos a), ← hgF _ (hpos b)]
    apply p2_bits _ _ _ _ (hg _ (hpos a)) (hg _ (Nat.mod_lt _ (by omega))) (hg _ (hpos b))
      (hg _ (Nat.mod_lt _ (by omega)))
    intro j
    have := hcon j
    rw [hσ a, hσ b] at this
    exact this
  exact hab (hinj (hF _ (hpos a) _ (hpos b) e))
theorem part2 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let ColSet := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let works := fun (P : Fin h → ColSet) (r : Nat) =>
    ∀ (U : ColSet) (π ρ : Equiv.Perm (Fin n)), U.card = 2 → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      S ≠ T → r ≤ (Finset.univ.filter (fun j =>
        (S ∩ P j).card % 2 ≠ (T ∩ P j).card % 2)).card
  let cost := fun (P : Fin h → ColSet) => ∑ j, (P j).card
  ((∃ P, works P 1) ↔ n ≤ 2^h ∧ n+2 ≠ 2^h) := by
  intro n h σ hn hc
  dsimp only
  constructor
  · rintro ⟨P, hP⟩
    exact p2_fwd σ hn P ((p2_works_iff σ hn hc P).mp hP)
  · rintro ⟨h1, h2⟩
    obtain ⟨P, hP⟩ := p2_bwd σ hn hc h1 h2
    exact ⟨P, (p2_works_iff σ hn hc P).mpr hP⟩
theorem p3_nofix {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (x : Fin n) : σ x ≠ x := by
  intro hx
  obtain ⟨j0, hj0⟩ := hc x ⟨0, by omega⟩
  obtain ⟨j1, hj1⟩ := hc x ⟨1, by omega⟩
  rw [Function.iterate_fixed hx] at hj0 hj1
  have h01 := hj0.symm.trans hj1
  simp [Fin.ext_iff] at h01
theorem p3_no2 {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (x : Fin n) : σ (σ x) ≠ x := by
  intro hx
  have key : ∀ j : ℕ, (σ^[j]) x = x ∨ (σ^[j]) x = σ x := by
    intro j
    induction j with
    | zero => left; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | e
      · right; rw [e]
      · left; rw [e, hx]
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {x, σ x} := by
    intro y _
    obtain ⟨j, hj⟩ := hc x y
    rcases key j with e | e
    · rw [← hj, e]; simp
    · rw [← hj, e]; simp
  have c1 := Finset.card_le_card hsub
  have c2 := Finset.card_insert_le x ({σ x} : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fin] at c1
  rw [Finset.card_singleton] at c2
  omega
theorem p3_card {α : Type*} (X Q : Finset α) (a b : α) (hab : a ≠ b)
    (hX : ∀ x, x ∈ X ↔ (x = a ∨ x = b) ∧ x ∈ Q) :
    (a ∉ Q ∧ b ∉ Q ∧ X.card = 0) ∨ (a ∈ Q ∧ b ∉ Q ∧ X.card = 1) ∨
    (a ∉ Q ∧ b ∈ Q ∧ X.card = 1) ∨ (a ∈ Q ∧ b ∈ Q ∧ X.card = 2) := by
  classical
  by_cases ha : a ∈ Q <;> by_cases hb : b ∈ Q
  · have e : X = {a, b} := by
      ext x
      rw [hX, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hh; exact hh.1
      · intro hh
        rcases hh with e | e
        · exact ⟨Or.inl e, by rw [e]; exact ha⟩
        · exact ⟨Or.inr e, by rw [e]; exact hb⟩
    right; right; right; exact ⟨ha, hb, by rw [e]; exact Finset.card_pair hab⟩
  · have e : X = {a} := by
      ext x
      rw [hX, Finset.mem_singleton]
      constructor
      · intro hh
        rcases hh with ⟨e | e, hq⟩
        · exact e
        · rw [e] at hq; exact absurd hq hb
      · intro e; exact ⟨Or.inl e, by rw [e]; exact ha⟩
    right; left; exact ⟨ha, hb, by rw [e]; exact Finset.card_singleton a⟩
  · have e : X = {b} := by
      ext x
      rw [hX, Finset.mem_singleton]
      constructor
      · intro hh
        rcases hh with ⟨e | e, hq⟩
        · rw [e] at hq; exact absurd hq ha
        · exact e
      · intro e; exact ⟨Or.inr e, by rw [e]; exact hb⟩
    right; right; left; exact ⟨ha, hb, by rw [e]; exact Finset.card_singleton b⟩
  · have e : X = ∅ := by
      ext x
      rw [hX]
      simp only [Finset.notMem_empty, iff_false]
      intro hh
      rcases hh with ⟨e | e, hq⟩
      · rw [e] at hq; exact ha hq
      · rw [e] at hq; exact hb hq
    left; exact ⟨ha, hb, by rw [e]; exact Finset.card_empty⟩
theorem p3_par {α : Type*} (X Y Q : Finset α) (a b c d : α) (hab : a ≠ b) (hcd : c ≠ d)
    (hX : ∀ x, x ∈ X ↔ (x = a ∨ x = b) ∧ x ∈ Q)
    (hY : ∀ x, x ∈ Y ↔ (x = c ∨ x = d) ∧ x ∈ Q)
    (h : (a ∈ Q ↔ c ∈ Q) ↔ (b ∈ Q ↔ d ∈ Q)) : X.card % 2 = Y.card % 2 := by
  have k1 := p3_card X Q a b hab hX
  have k2 := p3_card Y Q c d hcd hY
  clear hX hY
  rcases k1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  rcases k2 with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩ <;>
  simp_all
theorem p3_memS {α : Type*} {d : DecidableEq α} (U Q : Finset α) (f : α → α) (a b c e : α)
    (hU : ∀ x, x ∈ U ↔ x = a ∨ x = b) (hc : f a = c) (he : f b = e) (x : α) :
    x ∈ U.image f ∩ Q ↔ (x = c ∨ x = e) ∧ x ∈ Q := by
  rw [Finset.mem_inter, Finset.mem_image]
  constructor
  · intro hh
    obtain ⟨⟨y, hy, hyx⟩, hq⟩ := hh
    refine ⟨?_, hq⟩
    rcases (hU y).mp hy with e1 | e1
    · left; rw [← hyx, e1, hc]
    · right; rw [← hyx, e1, he]
  · intro hh
    obtain ⟨e1 | e1, hq⟩ := hh
    · exact ⟨⟨a, (hU a).mpr (Or.inl rfl), by rw [hc, e1]⟩, hq⟩
    · exact ⟨⟨b, (hU b).mpr (Or.inr rfl), by rw [he, e1]⟩, hq⟩
theorem p3_ne {n : ℕ} {d : DecidableEq (Fin n)} (σ : Equiv.Perm (Fin n)) (hfix : ∀ x, σ x ≠ x)
    (h2 : ∀ x, σ (σ x) ≠ x) (U : Finset (Fin n)) (a b : Fin n)
    (hU : ∀ x, x ∈ U ↔ x = a ∨ x = b) :
    U.image (fun i => (1 : Equiv.Perm (Fin n)) i) ≠ U.image (fun i => σ i) := by
  intro heq
  have m1 : σ a ∈ U.image (fun i => σ i) := Finset.mem_image.mpr ⟨a, (hU a).mpr (Or.inl rfl), rfl⟩
  have m2 : a ∈ U.image (fun i => (1 : Equiv.Perm (Fin n)) i) :=
    Finset.mem_image.mpr ⟨a, (hU a).mpr (Or.inl rfl), Equiv.Perm.one_apply a⟩
  rw [← heq] at m1
  rw [heq] at m2
  obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp m1
  obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp m2
  have hx'' : x = σ a := hx'
  have hy'' : σ y = a := hy'
  have hb : σ a = b := by
    rcases (hU x).mp hx with e | e
    · exact absurd (hx''.symm.trans e) (hfix a)
    · exact hx''.symm.trans e
  rcases (hU y).mp hy with e | e
  · rw [e] at hy''; exact hfix a hy''
  · rw [e, ← hb] at hy''; exact h2 a hy''
theorem p3_mf {α : Type*} {p : α → Prop} {dp : DecidablePred p} {s : Finset α} {a : α}
    (h : a ∈ s.filter p) : p a :=
  (Finset.mem_filter.mp h).2
theorem p3_arith (n N Z D Z' c : ℕ) (h1 : Z + N = n) (h2 : D + Z' = Z) (h3 : D ≤ 1)
    (h4 : Z' + Z' ≤ N) (h5 : N ≤ c) : (2 * n) / 3 ≤ c := by
  omega
theorem p3_arith2 (n c k : ℕ) (h1 : 2 * c = n) (h2 : c ≤ k + k) : n ≤ 4 * k := by
  omega
theorem part3 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let ColSet := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let works := fun (P : Fin h → ColSet) (r : Nat) =>
    ∀ (U : ColSet) (π ρ : Equiv.Perm (Fin n)), U.card = 2 → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      S ≠ T → r ≤ (Finset.univ.filter (fun j =>
        (S ∩ P j).card % 2 ≠ (T ∩ P j).card % 2)).card
  let cost := fun (P : Fin h → ColSet) => ∑ j, (P j).card
  (∀ P, works P 1 → (2*n)/3 ≤ cost P ∧ (n = 2^h → h*n ≤ 4*cost P)) := by
  intro n h σ hn hc
  dsimp only
  intro P hP
  have hfix := p3_nofix σ hn hc
  have h2 := p3_no2 σ hn hc
  have sep : ∀ a b : Fin n, a ≠ b →
      ∃ j, ¬ ((a ∈ P j ↔ σ a ∈ P j) ↔ (b ∈ P j ↔ σ b ∈ P j)) := by
    intro a b hab
    have hUm : ∀ x, x ∈ ({a, b} : Finset (Fin n)) ↔ x = a ∨ x = b := by
      intro x
      rw [Finset.mem_insert, Finset.mem_singleton]
    have hU : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
    have hne := hP {a, b} 1 σ hU (fun i => Or.inl (Equiv.Perm.one_apply i)) (fun i => Or.inr rfl)
      (p3_ne σ hfix h2 {a, b} a b hUm)
    obtain ⟨j, hj⟩ := Finset.one_le_card.mp hne
    refine ⟨j, fun hiff => p3_mf hj ?_⟩
    refine p3_par _ _ (P j) a b (σ a) (σ b) hab (σ.injective.ne hab) ?_ ?_ hiff
    · exact p3_memS _ _ (fun i => (1 : Equiv.Perm (Fin n)) i) a b a b hUm
        (Equiv.Perm.one_apply a) (Equiv.Perm.one_apply b)
    · exact p3_memS _ _ (fun i => σ i) a b (σ a) (σ b) hUm rfl rfl
  classical
  have hgap : ∀ x, (∀ j, x ∉ P j) → (∀ j, σ (σ x) ∉ P j) → False := by
    intro x h0 h2'
    obtain ⟨j, hj⟩ := sep x (σ x) (fun e => hfix x e.symm)
    apply hj
    simp [h0 j, h2' j]
  refine ⟨?_, ?_⟩
  · let Z := Finset.univ.filter (fun x : Fin n => ∀ j, x ∉ P j)
    let N := Finset.univ.filter (fun x : Fin n => ¬ ∀ j, x ∉ P j)
    let D := Z.filter (fun x : Fin n => ∀ j, σ x ∉ P j)
    let Z' := Z.filter (fun x : Fin n => ¬ ∀ j, σ x ∉ P j)
    have hZN : Z.card + N.card = n := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun x : Fin n => ∀ j, x ∉ P j)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hDZ : D.card + Z'.card = Z.card :=
      Finset.card_filter_add_card_filter_not (s := Z) (fun x : Fin n => ∀ j, σ x ∉ P j)
    have hD : D.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have ha0 := (Finset.mem_filter.mp ha'.1).2
      have hb0 := (Finset.mem_filter.mp hb'.1).2
      by_contra hab
      obtain ⟨j, hj⟩ := sep a b hab
      apply hj
      simp [ha0 j, ha'.2 j, hb0 j, hb'.2 j]
    have hZ'N : Z'.card + Z'.card ≤ N.card := by
      have i1 : (Z'.image σ).card = Z'.card := Finset.card_image_of_injective _ σ.injective
      have i2 : (Z'.image (fun x => σ (σ x))).card = Z'.card :=
        Finset.card_image_of_injective _ (σ.injective.comp σ.injective)
      have hdisj : Disjoint (Z'.image σ) (Z'.image (fun x => σ (σ x))) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy1
        obtain ⟨x', hx', hxy'⟩ := Finset.mem_image.mp hy2
        have e : x = σ x' := σ.injective (hxy.trans hxy'.symm)
        have hx0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hx'1 := (Finset.mem_filter.mp hx').2
        apply hx'1
        rw [← e]
        exact hx0
      have hsub : Z'.image σ ∪ Z'.image (fun x => σ (σ x)) ⊆ N := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy1
          have hx1 := (Finset.mem_filter.mp hx).2
          rw [← hxy]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩
        · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy2
          have hx0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          rw [← hxy]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hh => hgap x hx0 hh⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, i1, i2] at this
      exact this
    have hNc : N.card ≤ ∑ j, (P j).card := by
      have hsub : N ⊆ Finset.univ.biUnion P := by
        intro x hx
        have hx1 := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_biUnion]
        by_contra hh
        apply hx1
        intro j hj
        exact hh ⟨j, Finset.mem_univ _, hj⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact p3_arith n N.card Z.card D.card Z'.card _ hZN hDZ hD hZ'N hNc
  · intro hn2
    let B : Fin n → Finset (Fin h) := fun x => Finset.univ.filter (fun j => ¬ (x ∈ P j ↔ σ x ∈ P j))
    have hBm : ∀ x j, j ∈ B x ↔ ¬ (x ∈ P j ↔ σ x ∈ P j) := by
      intro x j
      simp [B]
    have hBinj : Function.Injective B := by
      intro a b hab
      by_contra hne
      obtain ⟨j, hj⟩ := sep a b hne
      have := Finset.ext_iff.mp hab j
      rw [hBm, hBm] at this
      exact hj (not_iff_not.mp this)
    have hBbij : Function.Bijective B := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hBinj, ?_⟩
      rw [Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]
      exact hn2
    have hcol : ∀ j : Fin h, n ≤ 4 * (P j).card := by
      intro j
      let C := Finset.univ.filter (fun x : Fin n => ¬ (x ∈ P j ↔ σ x ∈ P j))
      have e3 : (Finset.univ.filter (fun x : Fin n => σ x ∈ P j)).card = (P j).card := by
        apply Finset.card_nbij' (fun x => σ x) (fun y => σ.symm y)
        · intro x hx
          have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          exact Finset.mem_coe.mpr hx'
        · intro y hy
          have hy' := Finset.mem_coe.mp hy
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [Equiv.apply_symm_apply]
          exact hy'
        · intro x _
          exact Equiv.symm_apply_apply σ x
        · intro y _
          exact Equiv.apply_symm_apply σ y
      have hC1 : C.card ≤ (P j).card + (P j).card := by
        have hsub : C ⊆ P j ∪ Finset.univ.filter (fun x : Fin n => σ x ∈ P j) := by
          intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_union, Finset.mem_filter]
          by_cases hh : x ∈ P j
          · exact Or.inl hh
          · right
            refine ⟨Finset.mem_univ _, ?_⟩
            by_contra hh2
            exact hx' ⟨fun h3 => absurd h3 hh, fun h3 => absurd h3 hh2⟩
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [e3] at this
        exact this
      have e4 : C.card = (Finset.univ.filter (fun s : Finset (Fin h) => j ∈ s)).card := by
        apply Finset.card_bij (fun x _ => B x)
        · intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact (hBm x j).mpr (Finset.mem_filter.mp hx).2
        · intro a _ b _ hab
          exact hBinj hab
        · intro s hs
          obtain ⟨x, hx⟩ := hBbij.2 s
          refine ⟨x, ?_, hx⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hBm, hx]
          exact (Finset.mem_filter.mp hs).2
      have e5 : (Finset.univ.filter (fun s : Finset (Fin h) => j ∈ s)).card =
          (Finset.univ.filter (fun s : Finset (Fin h) => ¬ j ∈ s)).card := by
        apply Finset.card_nbij' (fun s => s.erase j) (fun s => insert j s)
        · intro s _
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j s⟩)
        · intro s _
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j s⟩)
        · intro s hs
          exact Finset.insert_erase (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
        · intro s hs
          exact Finset.erase_insert (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      have e6 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin h))))
        (fun s : Finset (Fin h) => j ∈ s)
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at e6
      have e7 : 2 * C.card = n := by omega
      exact p3_arith2 n C.card (P j).card e7 hC1
    calc h * n = ∑ j : Fin h, n := by simp
      _ ≤ ∑ j : Fin h, 4 * (P j).card := Finset.sum_le_sum (fun j _ => hcol j)
      _ = 4 * ∑ j, (P j).card := by rw [Finset.mul_sum]
def p4_pos (n j : ℕ) : ℕ := if j = 2 * (n / 3) then 3 * (n / 3) + 1 else 3 * (j / 2) + j % 2
theorem p4_pos_surj (n k : ℕ) (hk : k < n) (h2 : k % 3 ≠ 2) (h3 : k ≠ 3 * (n / 3)) :
    ∃ j, j < 2 * n / 3 ∧ p4_pos n j = k := by
  by_cases hlt : k < 3 * (n / 3)
  · refine ⟨2 * (k / 3) + k % 3, by omega, ?_⟩
    unfold p4_pos
    split_ifs with hj <;> omega
  · refine ⟨2 * (n / 3), by omega, ?_⟩
    unfold p4_pos
    split_ifs with hj <;> omega
theorem p4_arith1 (n k : ℕ) (hn : 3 ≤ n) (hk : k < n) (hm : k % 3 = 2 ∨ k = 3 * (n / 3)) :
    (k + 1 + 1 < n ∧ (k + 1 + 1) % 3 ≠ 2 ∧ k + 1 + 1 ≠ 3 * (n / 3)) ∨
    (k + 1 + 1 = (k + 2 - n) + n ∧ k + 2 - n < n ∧ (k + 2 - n) % 3 ≠ 2 ∧
      k + 2 - n ≠ 3 * (n / 3)) := by
  omega
theorem p4_arith2 (n k : ℕ) (hm : k % 3 = 2 ∨ k = 3 * (n / 3))
    (hk1 : k + 1 < n) (hm' : (k + 1) % 3 = 2 ∨ k + 1 = 3 * (n / 3)) : k = 3 * (n / 3) - 1 := by
  omega
def p4_e {n : ℕ} (σ : Equiv.Perm (Fin n)) (x₀ : Fin n) (k : ℕ) : Fin n := (σ^[k]) x₀
theorem p4_cycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (x₀ : Fin n)
    (hc : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) :
    (∀ m, p4_e σ x₀ (m + n) = p4_e σ x₀ m) ∧ (∀ y, ∃ k < n, p4_e σ x₀ k = y) ∧
    (∀ a b, a < n → b < n → p4_e σ x₀ a = p4_e σ x₀ b → a = b) := by
  have hper : x₀ ∈ Function.periodicPts σ := σ.injective.mem_periodicPts x₀
  have hp : 0 < Function.minimalPeriod σ x₀ := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hsurj : ∀ y, ∃ k < Function.minimalPeriod σ x₀, (σ^[k]) x₀ = y := by
    intro y
    obtain ⟨j, hj⟩ := hc x₀ y
    exact ⟨j % Function.minimalPeriod σ x₀, Nat.mod_lt _ hp,
      by rw [Function.iterate_mod_minimalPeriod_eq]; exact hj⟩
  have hinj : ∀ a b, a < Function.minimalPeriod σ x₀ → b < Function.minimalPeriod σ x₀ →
      (σ^[a]) x₀ = (σ^[b]) x₀ → a = b :=
    fun a b ha hb hab => (Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := x₀)) ha hb hab
  have hpn : Function.minimalPeriod σ x₀ = n := by
    apply le_antisymm
    · have := Fintype.card_le_of_injective
        (fun k : Fin (Function.minimalPeriod σ x₀) => (σ^[k.1]) x₀)
        (fun a b hab => Fin.ext (hinj a.1 b.1 a.2 b.2 hab))
      simpa using this
    · have := Fintype.card_le_of_surjective
        (fun k : Fin (Function.minimalPeriod σ x₀) => (σ^[k.1]) x₀)
        (fun y => by obtain ⟨k, hk, hk'⟩ := hsurj y; exact ⟨⟨k, hk⟩, hk'⟩)
      simpa using this
  have hfix : (σ^[n]) x₀ = x₀ := by
    have := Function.iterate_minimalPeriod (f := σ) (x := x₀)
    rw [hpn] at this
    exact this
  rw [hpn] at hsurj hinj
  refine ⟨fun m => ?_, hsurj, hinj⟩
  show (σ^[m + n]) x₀ = (σ^[m]) x₀
  rw [Function.iterate_add_apply, hfix]
theorem p4_nf {α : Type*} (f : α → α) (e : ℕ → α) (n : ℕ) (hn : 3 ≤ n)
    (E0 : ∀ k, f (e k) = e (k + 1)) (E1 : ∀ m, e (m + n) = e m) (E2 : ∀ y, ∃ k < n, e k = y)
    (E3 : ∀ a b, a < n → b < n → e a = e b → a = b) :
    (∀ y, f y ≠ y) ∧ (∀ y, f (f y) ≠ y) := by
  constructor
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := E2 y
    rw [E0] at hy
    by_cases hk1 : k + 1 < n
    · have := E3 _ _ hk1 hk hy
      omega
    · have h0 : k + 1 = 0 + n := by omega
      rw [h0, E1] at hy
      have := E3 _ _ (by omega) hk hy
      omega
  · intro y hy
    obtain ⟨k, hk, rfl⟩ := E2 y
    rw [E0, E0] at hy
    by_cases hk1 : k + 1 + 1 < n
    · have := E3 _ _ hk1 hk hy
      omega
    · have h0 : k + 1 + 1 = (k + 2 - n) + n := by omega
      rw [h0, E1] at hy
      have := E3 _ _ (by omega) hk hy
      omega
theorem p4_c1 {α : Type*} (f : α → α) (e : ℕ → α) (n : ℕ) (hn : 3 ≤ n)
    (E0 : ∀ k, f (e k) = e (k + 1)) (E1 : ∀ m, e (m + n) = e m) (E2 : ∀ y, ∃ k < n, e k = y)
    (mk : α → Prop) (F1 : ∀ k, k < n → k % 3 ≠ 2 → k ≠ 3 * (n / 3) → mk (e k))
    (x : α) (hx : ¬ mk x) (hfx : ¬ mk (f (f x))) : False := by
  obtain ⟨k, hk, rfl⟩ := E2 x
  rw [E0, E0] at hfx
  have hm : k % 3 = 2 ∨ k = 3 * (n / 3) := by
    by_cases h1 : k % 3 = 2
    · exact Or.inl h1
    · by_cases h2 : k = 3 * (n / 3)
      · exact Or.inr h2
      · exact absurd (F1 k hk h1 h2) hx
  rcases p4_arith1 n k hn hk hm with ⟨h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · exact hfx (F1 _ h1 h2 h3)
  · rw [h0, E1] at hfx
    exact hfx (F1 _ h1 h2 h3)
theorem p4_c2 {α : Type*} (f : α → α) (e : ℕ → α) (n : ℕ) (hn : 3 ≤ n)
    (E0 : ∀ k, f (e k) = e (k + 1)) (E1 : ∀ m, e (m + n) = e m) (E2 : ∀ y, ∃ k < n, e k = y)
    (mk : α → Prop) (F1 : ∀ k, k < n → k % 3 ≠ 2 → k ≠ 3 * (n / 3) → mk (e k))
    (a b : α) (ha : ¬ mk a) (hfa : ¬ mk (f a)) (hb : ¬ mk b) (hfb : ¬ mk (f b)) : a = b := by
  have key : ∀ x, ¬ mk x → ¬ mk (f x) → e (3 * (n / 3) - 1) = x := by
    intro x hx hfx
    obtain ⟨k, hk, rfl⟩ := E2 x
    rw [E0] at hfx
    have hm : k % 3 = 2 ∨ k = 3 * (n / 3) := by
      by_cases h1 : k % 3 = 2
      · exact Or.inl h1
      · by_cases h2 : k = 3 * (n / 3)
        · exact Or.inr h2
        · exact absurd (F1 k hk h1 h2) hx
    by_cases hk1 : k + 1 < n
    · have hm' : (k + 1) % 3 = 2 ∨ k + 1 = 3 * (n / 3) := by
        by_cases h1 : (k + 1) % 3 = 2
        · exact Or.inl h1
        · by_cases h2 : k + 1 = 3 * (n / 3)
          · exact Or.inr h2
          · exact absurd (F1 _ hk1 h1 h2) hfx
      exact congrArg e (p4_arith2 n k hm hk1 hm').symm
    · have h0 : k + 1 = 0 + n := by omega
      rw [h0, E1] at hfx
      exact absurd (F1 0 (by omega) (by omega) (by omega)) hfx
  exact (key a ha hfa).symm.trans (key b hb hfb)
theorem p4_lemB {α : Type*} (f : α → α) (mk : α → Prop)
    (nf1 : ∀ y, f y ≠ y) (nf2 : ∀ y, f (f y) ≠ y)
    (c1 : ∀ x, ¬ mk x → ¬ mk (f (f x)) → False)
    (c2 : ∀ a b, ¬ mk a → ¬ mk (f a) → ¬ mk b → ¬ mk (f b) → a = b)
    (a b : α) (hab : a ≠ b) :
    ∃ y, mk y ∧ ¬ ((y = a ∨ y = b) ↔ (y = f a ∨ y = f b)) := by
  by_contra hcon
  have H : ∀ y, mk y → ((y = a ∨ y = b) ↔ (y = f a ∨ y = f b)) := fun y hy => by
    by_contra h'
    exact hcon ⟨y, hy, h'⟩
  by_cases h1 : f a = b
  · subst h1
    apply c1 a
    · intro hm
      rcases (H a hm).mp (Or.inl rfl) with h | h
      · exact nf1 a h.symm
      · exact nf2 a h.symm
    · intro hm
      rcases (H _ hm).mpr (Or.inr rfl) with h | h
      · exact nf2 a h
      · exact nf1 (f a) h
  · by_cases h2 : f b = a
    · subst h2
      apply c1 b
      · intro hm
        rcases (H b hm).mp (Or.inr rfl) with h | h
        · exact nf2 b h.symm
        · exact nf1 b h.symm
      · intro hm
        rcases (H _ hm).mpr (Or.inl rfl) with h | h
        · exact nf1 (f b) h
        · exact nf2 b h
    · apply hab
      apply c2 a b
      · intro hm
        rcases (H a hm).mp (Or.inl rfl) with h | h
        · exact nf1 a h.symm
        · exact h2 h.symm
      · intro hm
        rcases (H _ hm).mpr (Or.inl rfl) with h | h
        · exact nf1 a h
        · exact h1 h
      · intro hm
        rcases (H b hm).mp (Or.inr rfl) with h | h
        · exact h1 h.symm
        · exact nf1 b h.symm
      · intro hm
        rcases (H _ hm).mpr (Or.inr rfl) with h | h
        · exact h2 h
        · exact nf1 b h
theorem p4_good {n : ℕ} (σ : Equiv.Perm (Fin n)) (hc : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (nf1 : ∀ y, σ y ≠ y) (π : Equiv.Perm (Fin n)) (hπ : ∀ i, π i = i ∨ π i = σ i) :
    (∀ i, π i = i) ∨ (∀ i, π i = σ i) := by
  by_cases hall : ∀ i, π i = i
  · exact Or.inl hall
  · right
    obtain ⟨i, hi⟩ := not_forall.mp hall
    have hi' : π i = σ i := (hπ i).resolve_left hi
    have step : ∀ z, π z = σ z → π (σ z) = σ (σ z) := by
      intro z hz
      rcases hπ (σ z) with h1 | h1
      · exact absurd (π.injective (h1.trans hz.symm)) (nf1 z)
      · exact h1
    intro y
    obtain ⟨j, rfl⟩ := hc i y
    induction j with
    | zero => exact hi'
    | succ j ih => rw [Function.iterate_succ_apply']; exact step _ ih
theorem p4_par {α : Type*} {dE : DecidableEq α} (S T : Finset α) (y : α)
    (h : ¬ (y ∈ S ↔ y ∈ T)) : (S ∩ {y}).card % 2 ≠ (T ∩ {y}).card % 2 := by
  by_cases hS : y ∈ S
  · have hT : y ∉ T := fun hT => h ⟨fun _ => hT, fun _ => hS⟩
    rw [Finset.inter_singleton_of_mem hS, Finset.inter_singleton_of_notMem hT]
    simp
  · have hT : y ∈ T := by
      by_contra hT
      exact h ⟨fun hS' => absurd hS' hS, fun hT' => absurd hT' hT⟩
    rw [Finset.inter_singleton_of_mem hT, Finset.inter_singleton_of_notMem hS]
    simp
theorem p4_mem_f {α : Type*} {dE : DecidableEq α} (a b : α) (g f : α → α)
    (hg : ∀ i, g i = f i) (y : α) :
    y ∈ ({a, b} : Finset α).image g ↔ (y = f a ∨ y = f b) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl (hg _)
    · rw [Finset.mem_singleton.mp hx]; exact Or.inr (hg b)
  · rintro (rfl | rfl)
    · exact ⟨a, Finset.mem_insert_self a {b}, hg a⟩
    · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hg b⟩
theorem p4_one_le {α : Type*} [Fintype α] {p : α → Prop} {dp : DecidablePred p} (a : α)
    (ha : p a) : 1 ≤ (Finset.univ.filter p).card :=
  Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
abbrev p4_mk {n : ℕ} (h : ℕ) (σ : Equiv.Perm (Fin n)) (x₀ : Fin n) (y : Fin n) : Prop :=
  ∃ j : Fin h, (j : ℕ) < 2 * n / 3 ∧ p4_e σ x₀ (p4_pos n j) = y
theorem p4_F1 {n h : ℕ} (σ : Equiv.Perm (Fin n)) (x₀ : Fin n) (hh : 2 * n / 3 ≤ h) (k : ℕ)
    (hk : k < n) (h2 : k % 3 ≠ 2) (h3 : k ≠ 3 * (n / 3)) : p4_mk h σ x₀ (p4_e σ x₀ k) := by
  obtain ⟨j, hj, hpj⟩ := p4_pos_surj n k hk h2 h3
  exact ⟨⟨j, by omega⟩, hj, congrArg (p4_e σ x₀) hpj⟩
def p4_P {n : ℕ} (h : ℕ) (σ : Equiv.Perm (Fin n)) (x₀ : Fin n) (j : Fin h) : Finset (Fin n) :=
  if (j : ℕ) < 2 * n / 3 then {p4_e σ x₀ (p4_pos n j)} else ∅
theorem p4_P_eq {n h : ℕ} {σ : Equiv.Perm (Fin n)} {x₀ : Fin n} {j : Fin h}
    (hj : (j : ℕ) < 2 * n / 3) : p4_P h σ x₀ j = {p4_e σ x₀ (p4_pos n j)} := by
  simp only [p4_P, hj, ↓reduceIte]
theorem p4_cost_P {n h : ℕ} (σ : Equiv.Perm (Fin n)) (x₀ : Fin n) (hh : 2 * n / 3 ≤ h) :
    ∑ j, (p4_P h σ x₀ j).card = 2 * n / 3 := by
  have : ∀ j : Fin h, (p4_P h σ x₀ j).card = if (j : ℕ) < 2 * n / 3 then 1 else 0 := by
    intro j
    unfold p4_P
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.card_filter, Fin.card_filter_val_lt]
  omega
theorem p4_construct (n h : ℕ) (σ : Equiv.Perm (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) (hh : 2 * n / 3 ≤ h) :
    ∃ P : Fin h → Finset (Fin n),
      (∀ {_dE : DecidableEq (Fin n)} (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), U.card = 2 →
        (∀ i, π i = i ∨ π i = σ i) → (∀ i, ρ i = i ∨ ρ i = σ i) →
        U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
        ∃ j, (U.image (fun i => π i) ∩ P j).card % 2 ≠
          (U.image (fun i => ρ i) ∩ P j).card % 2) ∧
      ∑ j, (P j).card = 2 * n / 3 := by
  have x₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨E1, E2, E3⟩ := p4_cycle σ x₀ hc
  have E0 : ∀ k, σ (p4_e σ x₀ k) = p4_e σ x₀ (k + 1) :=
    fun k => (Function.iterate_succ_apply' σ k x₀).symm
  obtain ⟨nf1, nf2⟩ := p4_nf σ (p4_e σ x₀) n hn E0 E1 E2 E3
  have c1 := p4_c1 σ (p4_e σ x₀) n hn E0 E1 E2 (p4_mk h σ x₀) (p4_F1 σ x₀ hh)
  have c2 := p4_c2 σ (p4_e σ x₀) n hn E0 E1 E2 (p4_mk h σ x₀) (p4_F1 σ x₀ hh)
  refine ⟨p4_P h σ x₀, ?_, p4_cost_P σ x₀ hh⟩
  intro _dE U π ρ hU hπ hρ hST
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hU
  obtain ⟨y, ⟨j, hj, rfl⟩, hy⟩ := p4_lemB σ (p4_mk h σ x₀) nf1 nf2 c1 c2 a b hab
  refine ⟨j, ?_⟩
  rw [p4_P_eq hj]
  apply p4_par
  rcases p4_good σ hc nf1 π hπ with hπ' | hπ' <;> rcases p4_good σ hc nf1 ρ hρ with hρ' | hρ'
  · exact absurd (Finset.ext fun z => (p4_mem_f a b _ id hπ' z).trans
      (p4_mem_f a b _ id hρ' z).symm) hST
  · exact fun hiff => hy ((p4_mem_f a b _ id hπ' _).symm.trans
      (hiff.trans (p4_mem_f a b _ σ hρ' _)))
  · exact fun hiff => hy ((p4_mem_f a b _ id hρ' _).symm.trans
      (hiff.symm.trans (p4_mem_f a b _ σ hπ' _)))
  · exact absurd (Finset.ext fun z => (p4_mem_f a b _ σ hπ' z).trans
      (p4_mem_f a b _ σ hρ' z).symm) hST
theorem part4 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let ColSet := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let works := fun (P : Fin h → ColSet) (r : Nat) =>
    ∀ (U : ColSet) (π ρ : Equiv.Perm (Fin n)), U.card = 2 → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      S ≠ T → r ≤ (Finset.univ.filter (fun j =>
        (S ∩ P j).card % 2 ≠ (T ∩ P j).card % 2)).card
  let cost := fun (P : Fin h → ColSet) => ∑ j, (P j).card
  ((2*n)/3 ≤ h → ∃ P, works P 1 ∧ cost P = (2*n)/3) := by
  intro n h σ hn hc ColSet good works cost hh
  obtain ⟨P, hP1, hP2⟩ := p4_construct n h σ hn hc hh
  refine ⟨P, ?_, hP2⟩
  intro U π ρ hU hπ hρ S T hST
  obtain ⟨j, hj⟩ := hP1 U π ρ hU hπ hρ hST
  exact p4_one_le j hj
theorem p5_pos (n : ℕ) (σ : Equiv.Perm (Fin n)) (hn : 0 < n)
    (hc : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) :
    ∃ pos : Fin n ≃ Fin n, ∀ x, (pos (σ x)).val = ((pos x).val + 1) % n := by
  have hper : (⟨0, hn⟩ : Fin n) ∈ Function.periodicPts σ := by
    refine Function.mk_mem_periodicPts (orderOf_pos σ) ?_
    show (⇑σ)^[orderOf σ] ⟨0, hn⟩ = ⟨0, hn⟩
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hp0 : 0 < Function.minimalPeriod σ ⟨0, hn⟩ :=
    Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := ⟨0, hn⟩)
  have hpn : Function.minimalPeriod σ ⟨0, hn⟩ = n := by
    apply le_antisymm
    · have := Fintype.card_le_of_injective
        (fun k : Fin (Function.minimalPeriod σ ⟨0, hn⟩) => (σ^[k.val]) ⟨0, hn⟩)
        (fun a b hab => Fin.ext (hinj (Set.mem_Iio.mpr a.isLt) (Set.mem_Iio.mpr b.isLt) hab))
      simpa using this
    · have := Fintype.card_le_of_surjective
        (fun k : Fin (Function.minimalPeriod σ ⟨0, hn⟩) => (σ^[k.val]) ⟨0, hn⟩)
        (fun y => by
          obtain ⟨j, hj⟩ := hc ⟨0, hn⟩ y
          exact ⟨⟨j % Function.minimalPeriod σ ⟨0, hn⟩, Nat.mod_lt _ hp0⟩,
            (Function.iterate_mod_minimalPeriod_eq (f := σ) (x := ⟨0, hn⟩) (n := j)).trans hj⟩)
      simpa using this
  have he : Function.Injective (fun k : Fin n => (σ^[k.val]) ⟨0, hn⟩) := by
    intro a b hab
    apply Fin.ext
    exact hinj (Set.mem_Iio.mpr (by rw [hpn]; exact a.isLt))
      (Set.mem_Iio.mpr (by rw [hpn]; exact b.isLt)) hab
  let E := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp he)
  refine ⟨E.symm, fun x => ?_⟩
  have hx : E (E.symm x) = x := E.apply_symm_apply x
  have key : σ x = E ⟨((E.symm x).val + 1) % n, Nat.mod_lt _ hn⟩ := by
    have h1 := Function.iterate_mod_minimalPeriod_eq (f := σ) (x := ⟨0, hn⟩)
      (n := (E.symm x).val + 1)
    rw [hpn] at h1
    show σ x = (σ^[((E.symm x).val + 1) % n]) ⟨0, hn⟩
    rw [h1, Function.iterate_succ_apply']
    congr 1
    exact hx.symm
  rw [key, E.symm_apply_apply]
theorem p5_good (n : ℕ) (σ : Equiv.Perm (Fin n)) (hn : 2 ≤ n)
    (hc : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) (π : Equiv.Perm (Fin n))
    (hπ : ∀ i, π i = i ∨ π i = σ i) : (∀ i, π i = i) ∨ (∀ i, π i = σ i) := by
  have hfp : ∀ y, σ y ≠ y := by
    intro y hy
    obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) y
    obtain ⟨j, hj⟩ := hc y z
    rw [Function.iterate_fixed hy j] at hj
    exact hz hj.symm
  by_cases h1 : ∀ i, π i = i
  · exact Or.inl h1
  · right
    obtain ⟨i, hi⟩ : ∃ i, π i ≠ i := by
      by_contra hne
      exact h1 (fun i => by
        by_contra h
        exact hne ⟨i, h⟩)
    have hi' : π i = σ i := (hπ i).resolve_left hi
    have key : ∀ s : ℕ, π ((σ^[s]) i) = σ ((σ^[s]) i) := by
      intro s
      induction s with
      | zero => exact hi'
      | succ s ih =>
        rcases hπ ((σ^[s+1]) i) with h | h
        · exfalso
          have h2 : π ((σ^[s+1]) i) = π ((σ^[s]) i) := by
            rw [h, ih, Function.iterate_succ_apply']
          have h3 := π.injective h2
          rw [Function.iterate_succ_apply'] at h3
          exact hfp _ h3
        · exact h
    intro x
    obtain ⟨s, hs⟩ := hc i x
    rw [← hs]
    exact key s
def p5_Q (t : ℕ) (E : Fin (2^t) ≃ Finset (Fin t)) (q : ℕ) : Finset (Fin (t+2)) :=
  if hq : q < 2^t then (E ⟨q, hq⟩).map (Fin.addNatEmb 2) else ∅
def p5_A {t : ℕ} (Q : ℕ → Finset (Fin (t+2))) (k : ℕ) : Finset (Fin (t+2)) :=
  if k % 4 = 1 then Q (k / 4) else if k % 4 = 2 then {0}
  else if k % 4 = 3 then insert 1 (Q (k / 4)) else ∅
def p5_P {n t : ℕ} (pos : Fin n ≃ Fin n) (Q : ℕ → Finset (Fin (t+2))) (j : Fin (t+2)) :
    Finset (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => j ∈ p5_A Q k.val)).map pos.symm.toEmbedding
def p5_Bm {t : ℕ} (Q : ℕ → Finset (Fin (t+2))) (k : ℕ) (j : Fin (t+2)) : Prop :=
  (j = 0 ∧ (k % 4 = 1 ∨ k % 4 = 2)) ∨ (j = 1 ∧ (k % 4 = 2 ∨ k % 4 = 3)) ∨ j ∈ Q (k / 4)
theorem p5_Q2 (t : ℕ) (E : Fin (2^t) ≃ Finset (Fin t)) :
    ∀ q (j : Fin (t+2)), j ∈ p5_Q t E q → 2 ≤ (j : ℕ) := by
  intro q j hj
  unfold p5_Q at hj
  split_ifs at hj with hq
  · rw [Finset.mem_map] at hj
    obtain ⟨i, _, rfl⟩ := hj
    simp
  · simp at hj
theorem p5_Qinj (t : ℕ) (E : Fin (2^t) ≃ Finset (Fin t)) :
    ∀ q q', q < 2^t → q' < 2^t → p5_Q t E q = p5_Q t E q' → q = q' := by
  intro q q' hq hq' h
  simp only [p5_Q, hq, hq', dite_true] at h
  have := E.injective (Finset.map_injective _ h)
  exact congrArg Fin.val this
theorem p5_n01 {t : ℕ} (Q : ℕ → Finset (Fin (t+2)))
    (hQ2 : ∀ q (j : Fin (t+2)), j ∈ Q q → 2 ≤ (j : ℕ)) (q : ℕ) :
    (0 : Fin (t+2)) ∉ Q q ∧ (1 : Fin (t+2)) ∉ Q q := by
  constructor
  · intro h
    have := hQ2 _ _ h
    simp at this
  · intro h
    have := hQ2 _ _ h
    simp at this
theorem p5_A_r0 {t : ℕ} (Q : ℕ → Finset (Fin (t+2))) (k : ℕ) (h : k % 4 = 0) :
    p5_A Q k = ∅ := by
  simp [p5_A, h]
theorem p5_A_r1 {t : ℕ} (Q : ℕ → Finset (Fin (t+2))) (k : ℕ) (h : k % 4 = 1) :
    p5_A Q k = Q (k / 4) := by
  simp [p5_A, h]
theorem p5_A_r2 {t : ℕ} (Q : ℕ → Finset (Fin (t+2))) (k : ℕ) (h : k % 4 = 2) :
    p5_A Q k = {0} := by
  simp [p5_A, h]
theorem p5_A_r3 {t : ℕ} (Q : ℕ → Finset (Fin (t+2))) (k : ℕ) (h : k % 4 = 3) :
    p5_A Q k = insert 1 (Q (k / 4)) := by
  simp [p5_A, h]
theorem p5_mem_P {n t : ℕ} (pos : Fin n ≃ Fin n) (Q : ℕ → Finset (Fin (t+2))) (j : Fin (t+2))
    (x : Fin n) : x ∈ p5_P pos Q j ↔ j ∈ p5_A Q (pos x).val := by
  simp [p5_P, Finset.mem_map_equiv]
theorem p5_xor {t : ℕ} (Q : ℕ → Finset (Fin (t+2)))
    (hQ2 : ∀ q (j : Fin (t+2)), j ∈ Q q → 2 ≤ (j : ℕ))
    (m k : ℕ) (hk : k < 4 * m) (j : Fin (t+2)) :
    (j ∈ p5_A Q k ↔ j ∈ p5_A Q ((k + 1) % (4 * m))) ↔ ¬ p5_Bm Q k j := by
  have hza : j ∈ Q (k / 4) → j ≠ 0 := fun h e => by
    have := hQ2 _ _ h
    rw [e] at this
    simp at this
  have hoa : j ∈ Q (k / 4) → j ≠ 1 := fun h e => by
    have := hQ2 _ _ h
    rw [e] at this
    simp at this
  have hzo : j = 0 → j ≠ 1 := fun e e' => zero_ne_one (e.symm.trans e')
  have hmod : (k + 1) % (4 * m) % 4 = (k + 1) % 4 := Nat.mod_mod_of_dvd _ (Dvd.intro m rfl)
  unfold p5_Bm
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with hr | hr | hr | hr
  · rw [p5_A_r0 Q k hr, p5_A_r1 Q ((k + 1) % (4 * m)) (by rw [hmod]; omega),
      Nat.mod_eq_of_lt (show k + 1 < 4 * m by omega), show (k + 1) / 4 = k / 4 by omega, hr]
    simp
  · rw [p5_A_r1 Q k hr, p5_A_r2 Q ((k + 1) % (4 * m)) (by rw [hmod]; omega), hr]
    simp
    tauto
  · rw [p5_A_r2 Q k hr, p5_A_r3 Q ((k + 1) % (4 * m)) (by rw [hmod]; omega),
      Nat.mod_eq_of_lt (show k + 1 < 4 * m by omega), show (k + 1) / 4 = k / 4 by omega, hr]
    simp
    tauto
  · rw [p5_A_r3 Q k hr, p5_A_r0 Q ((k + 1) % (4 * m)) (by rw [hmod]; omega), hr]
    simp
theorem p5_Binj {t : ℕ} (Q : ℕ → Finset (Fin (t+2)))
    (hQ2 : ∀ q (j : Fin (t+2)), j ∈ Q q → 2 ≤ (j : ℕ)) (m : ℕ)
    (hQinj : ∀ q q', q < m → q' < m → Q q = Q q' → q = q') (k k' : ℕ) (hk : k < 4 * m)
    (hk' : k' < 4 * m) (H : ∀ j, p5_Bm Q k j ↔ p5_Bm Q k' j) : k = k' := by
  have z1 : (0 : Fin (t+2)) ≠ 1 := zero_ne_one
  have H0 := H 0
  have H1 := H 1
  simp [p5_Bm, (p5_n01 Q hQ2 (k / 4)).1, (p5_n01 Q hQ2 (k' / 4)).1,
    (p5_n01 Q hQ2 (k / 4)).2, (p5_n01 Q hQ2 (k' / 4)).2, z1, z1.symm] at H0 H1
  have hr : k % 4 = k' % 4 := by omega
  have hQ : Q (k / 4) = Q (k' / 4) := by
    ext j
    by_cases hj : 2 ≤ (j : ℕ)
    · have a0 : j ≠ 0 := fun e => by
        rw [e] at hj
        simp at hj
      have a1 : j ≠ 1 := fun e => by
        rw [e] at hj
        simp at hj
      have := H j
      simpa [p5_Bm, a0, a1] using this
    · constructor <;> intro hm <;> exact absurd (hQ2 _ _ hm) hj
  have hq := hQinj _ _ (by omega) (by omega) hQ
  omega
theorem p5_hB {n t : ℕ} (σ : Equiv.Perm (Fin n)) (pos : Fin n ≃ Fin n) (hn : n = 4 * 2^t)
    (hpos : ∀ x, (pos (σ x)).val = ((pos x).val + 1) % n) (Q : ℕ → Finset (Fin (t+2)))
    (hQ2 : ∀ q (j : Fin (t+2)), j ∈ Q q → 2 ≤ (j : ℕ))
    (hQinj : ∀ q q', q < 2^t → q' < 2^t → Q q = Q q' → q = q') :
    ∀ a b : Fin n, a ≠ b → ∃ j, ¬ (((a ∈ p5_P pos Q j) ↔ (σ a ∈ p5_P pos Q j)) ↔
      ((b ∈ p5_P pos Q j) ↔ (σ b ∈ p5_P pos Q j))) := by
  subst hn
  intro a b hab
  by_contra H
  have H' : ∀ j, p5_Bm Q (pos a).val j ↔ p5_Bm Q (pos b).val j := by
    intro j
    have hj : ((a ∈ p5_P pos Q j) ↔ (σ a ∈ p5_P pos Q j)) ↔
        ((b ∈ p5_P pos Q j) ↔ (σ b ∈ p5_P pos Q j)) := by
      by_contra hj
      exact H ⟨j, hj⟩
    simp only [p5_mem_P, hpos] at hj
    rw [p5_xor Q hQ2 (2^t) _ (pos a).isLt j, p5_xor Q hQ2 (2^t) _ (pos b).isLt j] at hj
    exact not_iff_not.mp hj
  have := p5_Binj Q hQ2 (2^t) hQinj _ _ (pos a).isLt (pos b).isLt H'
  exact hab (pos.injective (Fin.ext this))
theorem p5_ne_mod (x y : ℕ) : x % 2 ≠ y % 2 ↔ ¬ (x % 2 = 1 ↔ y % 2 = 1) := by
  omega
theorem p5_par {α : Type*} {d : DecidableEq α} (a b : α) (hab : a ≠ b) (X : Finset α) :
    (({a, b} : Finset α) ∩ X).card % 2 = 1 ↔ ¬ (a ∈ X ↔ b ∈ X) := by
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
  · rw [Finset.insert_inter_of_mem ha, Finset.singleton_inter_of_mem hb, Finset.card_pair hab]
    simp [ha, hb]
  · rw [Finset.insert_inter_of_mem ha, Finset.singleton_inter_of_notMem hb]
    simp [ha, hb]
  · rw [Finset.insert_inter_of_notMem ha, Finset.singleton_inter_of_mem hb]
    simp [ha, hb]
  · rw [Finset.insert_inter_of_notMem ha, Finset.singleton_inter_of_notMem hb]
    simp [ha, hb]
theorem p5_works {n h : ℕ} {inst : ∀ p : Prop, Decidable p} (σ : Equiv.Perm (Fin n))
    (hgood : ∀ π : Equiv.Perm (Fin n), (∀ i, π i = i ∨ π i = σ i) →
      (∀ i, π i = i) ∨ (∀ i, π i = σ i))
    (P : Fin h → Finset (Fin n))
    (hB : ∀ a b : Fin n, a ≠ b → ∃ j, ¬ (((a ∈ P j) ↔ (σ a ∈ P j)) ↔
      ((b ∈ P j) ↔ (σ b ∈ P j)))) :
    ∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), U.card = 2 →
      (∀ i, π i = i ∨ π i = σ i) → (∀ i, ρ i = i ∨ ρ i = σ i) →
      U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
      1 ≤ (Finset.univ.filter (fun j => (U.image (fun i => π i) ∩ P j).card % 2 ≠
        (U.image (fun i => ρ i) ∩ P j).card % 2)).card := by
  intro U π ρ hU hπ hρ hST
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hU
  have hσab : σ a ≠ σ b := fun e => hab (σ.injective e)
  obtain ⟨j, hj⟩ := hB a b hab
  have hpar : (({a, b} : Finset (Fin n)) ∩ P j).card % 2 ≠
      (({σ a, σ b} : Finset (Fin n)) ∩ P j).card % 2 := by
    rw [p5_ne_mod, p5_par a b hab, p5_par (σ a) (σ b) hσab]
    tauto
  have himg : ∀ τ : Equiv.Perm (Fin n), (∀ i, τ i = i ∨ τ i = σ i) →
      Finset.image (fun i => τ i) {a, b} = {a, b} ∨
        Finset.image (fun i => τ i) {a, b} = {σ a, σ b} := by
    intro τ hτ
    rcases hgood τ hτ with h | h
    · left
      simp only [Finset.image_insert, Finset.image_singleton, h]
    · right
      simp only [Finset.image_insert, Finset.image_singleton, h]
  rcases himg π hπ with h1 | h1 <;> rcases himg ρ hρ with h2 | h2 <;> rw [h1, h2] at hST ⊢
  · exact absurd rfl hST
  · exact Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩⟩
  · exact Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar.symm⟩⟩
  · exact absurd rfl hST
theorem p5_sum4 (f : ℕ → ℕ) (m : ℕ) : ∑ k ∈ Finset.range (4 * m), f k =
    ∑ q ∈ Finset.range m, (f (4 * q) + f (4 * q + 1) + f (4 * q + 2) + f (4 * q + 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 4 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ _ m]
    simp [Finset.sum_range_succ, add_assoc]
theorem p5_dc {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (A : β → Finset α) :
    ∑ j : α, (Finset.univ.filter (fun k : β => j ∈ A k)).card = ∑ k : β, (A k).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp
theorem p5_sumQ (t : ℕ) (E : Fin (2^t) ≃ Finset (Fin t)) :
    ∑ q ∈ Finset.range (2^t), (p5_Q t E q).card = ∑ S : Finset (Fin t), S.card := by
  rw [← Fin.sum_univ_eq_sum_range (fun q => (p5_Q t E q).card)]
  exact Fintype.sum_equiv E _ _ (fun q => by simp [p5_Q, q.isLt])
theorem p5_sumS (t : ℕ) : 2 * ∑ S : Finset (Fin t), S.card = t * 2^t := by
  have hc : ∑ S : Finset (Fin t), Sᶜ.card = ∑ S : Finset (Fin t), S.card :=
    Fintype.sum_bijective compl compl_involutive.bijective _ _ (fun S => rfl)
  rw [two_mul]
  nth_rewrite 2 [← hc]
  rw [← Finset.sum_add_distrib]
  simp only [Finset.card_add_card_compl, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    Fintype.card_finset, smul_eq_mul]
  ring
theorem p5_cost (t n : ℕ) (hn : n = 4 * 2^t) (pos : Fin n ≃ Fin n)
    (E : Fin (2^t) ≃ Finset (Fin t)) :
    4 * ∑ j : Fin (t+2), (p5_P pos (p5_Q t E) j).card = (t + 2) * n := by
  have h1 : ∀ j, (p5_P pos (p5_Q t E) j).card =
      (Finset.univ.filter (fun k : Fin n => j ∈ p5_A (p5_Q t E) k.val)).card :=
    fun j => Finset.card_map _
  simp only [h1]
  rw [p5_dc (fun k : Fin n => p5_A (p5_Q t E) k.val),
    Fin.sum_univ_eq_sum_range (fun k => (p5_A (p5_Q t E) k).card) n, hn, p5_sum4]
  have h3 : ∀ q, (p5_A (p5_Q t E) (4 * q)).card + (p5_A (p5_Q t E) (4 * q + 1)).card +
      (p5_A (p5_Q t E) (4 * q + 2)).card + (p5_A (p5_Q t E) (4 * q + 3)).card =
      2 + 2 * (p5_Q t E q).card := by
    intro q
    rw [p5_A_r0 _ (4 * q) (by omega), p5_A_r1 _ (4 * q + 1) (by omega),
      p5_A_r2 _ (4 * q + 2) (by omega), p5_A_r3 _ (4 * q + 3) (by omega),
      show (4 * q + 1) / 4 = q by omega, show (4 * q + 3) / 4 = q by omega,
      Finset.card_insert_of_notMem (p5_n01 _ (p5_Q2 t E) q).2]
    simp only [Finset.card_empty, Finset.card_singleton]
    ring
  rw [Finset.sum_congr rfl (fun q _ => h3 q), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, smul_eq_mul, p5_sumQ]
  have h5 := p5_sumS t
  calc 4 * (2 ^ t * 2 + 2 * ∑ S : Finset (Fin t), S.card)
      = 8 * 2 ^ t + 4 * (2 * ∑ S : Finset (Fin t), S.card) := by ring
    _ = 8 * 2 ^ t + 4 * (t * 2 ^ t) := by rw [h5]
    _ = (t + 2) * (4 * 2 ^ t) := by ring
theorem part5 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let ColSet := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let works := fun (P : Fin h → ColSet) (r : Nat) =>
    ∀ (U : ColSet) (π ρ : Equiv.Perm (Fin n)), U.card = 2 → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      S ≠ T → r ≤ (Finset.univ.filter (fun j =>
        (S ∩ P j).card % 2 ≠ (T ∩ P j).card % 2)).card
  let cost := fun (P : Fin h → ColSet) => ∑ j, (P j).card
  (n = 2^h → ∃ P, works P 1 ∧ 4*cost P = h*n) := by
  intro n h σ hn hc
  dsimp only
  intro hnh
  have h2 : 2 ≤ h := by
    by_contra hlt
    have : h = 0 ∨ h = 1 := by omega
    rcases this with rfl | rfl <;> simp at hnh <;> omega
  obtain ⟨t, rfl⟩ : ∃ t, h = t + 2 := ⟨h - 2, by omega⟩
  have hn4 : n = 4 * 2 ^ t := by
    rw [hnh]
    ring
  obtain ⟨pos, hpos⟩ := p5_pos n σ (by omega) hc
  obtain ⟨E⟩ : Nonempty (Fin (2^t) ≃ Finset (Fin t)) := ⟨Fintype.equivOfCardEq (by simp)⟩
  refine ⟨p5_P pos (p5_Q t E), ?_, p5_cost t n hn4 pos E⟩
  exact p5_works σ (p5_good n σ (by omega) hc) _
    (p5_hB σ pos hn4 hpos (p5_Q t E) (p5_Q2 t E) (p5_Qinj t E))
end PEqualNP.Outside.L_lib_1745
theorem PEqualNP.Outside.L_lib_1745 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n h : Nat) (σ : Equiv.Perm (Fin n)), 3 ≤ n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let ColSet := Finset (Fin n)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let works := fun (P : Fin h → ColSet) (r : Nat) =>
    ∀ (U : ColSet) (π ρ : Equiv.Perm (Fin n)), U.card = 2 → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      S ≠ T → r ≤ (Finset.univ.filter (fun j =>
        (S ∩ P j).card % 2 ≠ (T ∩ P j).card % 2)).card
  let cost := fun (P : Fin h → ColSet) => ∑ j, (P j).card
  (∀ r : Nat, (∃ P, works P r) ↔ ∃ A : Fin n → Finset (Fin h),
    (∀ j : Fin h, (Finset.univ.filter (fun x => j ∈ A x)).card % 2 = 0) ∧
    ∀ x y : Fin n, x ≠ y → r ≤ ((A x \ A y) ∪ (A y \ A x)).card) ∧
  ((∃ P, works P 1) ↔ n ≤ 2^h ∧ n+2 ≠ 2^h) ∧
  (∀ P, works P 1 → (2*n)/3 ≤ cost P ∧ (n = 2^h → h*n ≤ 4*cost P)) ∧
  ((2*n)/3 ≤ h → ∃ P, works P 1 ∧ cost P = (2*n)/3) ∧
  (n = 2^h → ∃ P, works P 1 ∧ 4*cost P = h*n) := by
  intro n h σ hn hc
  exact ⟨PEqualNP.Outside.L_lib_1745.part1 n h σ hn hc, PEqualNP.Outside.L_lib_1745.part2 n h σ hn hc, PEqualNP.Outside.L_lib_1745.part3 n h σ hn hc, PEqualNP.Outside.L_lib_1745.part4 n h σ hn hc, PEqualNP.Outside.L_lib_1745.part5 n h σ hn hc⟩
