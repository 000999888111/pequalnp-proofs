import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7320

open Finset

theorem exists_lt_of_ne_one {n : ℕ} (τ : Equiv.Perm (Fin n)) (h : τ ≠ 1) :
    ∃ k : Fin n, k < τ k := by
  by_contra hc
  simp only [not_exists, not_lt] at hc
  apply h
  have hsum : ∑ k : Fin n, ((τ k : Fin n) : ℕ) = ∑ k : Fin n, (k : ℕ) :=
    Equiv.sum_comp τ (fun k => (k : ℕ))
  have hle : ∀ k ∈ (univ : Finset (Fin n)), ((τ k : Fin n) : ℕ) ≤ (k : ℕ) :=
    fun k _ => Fin.le_def.mp (hc k)
  have h2 := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  ext k
  simpa using h2 k (mem_univ k)

theorem backward {n : ℕ} (A : Fin n → Fin n → ℕ)
    (p q : Equiv.Perm (Fin n)) (hd : ∀ i, A (p i) (q i) = 1)
    (hz : ∀ i j : Fin n, i < j → A (p i) (q j) = 0) :
    (univ.sum (fun σ : Equiv.Perm (Fin n) => univ.prod (fun i : Fin n => A i (σ i)))) = 1 := by
  have h1 : (univ.sum (fun σ : Equiv.Perm (Fin n) => univ.prod (fun i : Fin n => A i (σ i)))) =
      univ.sum (fun τ : Equiv.Perm (Fin n) => univ.prod (fun k : Fin n => A (p k) (q (τ k)))) := by
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun τ => q * τ * p⁻¹
        invFun := fun σ => q⁻¹ * σ * p
        left_inv := fun τ => by simp [mul_assoc]
        right_inv := fun σ => by simp [mul_assoc] }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [← Equiv.prod_comp p]
    simp [e, Equiv.Perm.mul_apply]
  rw [h1, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp [hd]
  · intro τ _ hτ
    obtain ⟨k, hk⟩ := exists_lt_of_ne_one τ hτ
    exact Finset.prod_eq_zero (mem_univ k) (hz k (τ k) hk)
  · intro h; exact absurd (mem_univ _) h

theorem acyclic {n : ℕ} (E : Fin n → Fin n → Prop) (hirr : ∀ i j, E i j → i ≠ j)
    (huniq : ∀ g : Equiv.Perm (Fin n), (∀ y, g y = y ∨ E y (g y)) → g = 1) (x0 : Fin n) :
    ¬ Relation.TransGen E x0 x0 := by
  classical
  intro hx0
  have step : ∀ y, Relation.TransGen E y y → ∃ z, E y z ∧ Relation.TransGen E z z := by
    intro y hy
    obtain ⟨z, hyz, hzy⟩ := Relation.TransGen.head'_iff.mp hy
    exact ⟨z, hyz, Relation.TransGen.tail' hzy hyz⟩
  let f : Fin n → Fin n := fun y =>
    if h : Relation.TransGen E y y then Classical.choose (step y h) else y
  have hf : ∀ y, Relation.TransGen E y y → E y (f y) ∧ Relation.TransGen E (f y) (f y) := by
    intro y hy
    simp only [f, hy, dite_true]
    exact Classical.choose_spec (step y hy)
  have hit : ∀ m, Relation.TransGen E (f^[m] x0) (f^[m] x0) := by
    intro m
    induction m with
    | zero => simpa using hx0
    | succ m ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).2
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => f^[m] x0)
  obtain ⟨a, b, hab, habeq⟩ : ∃ a b, a < b ∧ f^[a] x0 = f^[b] x0 := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  obtain ⟨x, hxdef⟩ : ∃ x, x = f^[a] x0 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = b - a := ⟨_, rfl⟩
  have hper : f^[k] x = x := by
    rw [hxdef, ← Function.iterate_add_apply, show k + a = b by omega]; exact habeq.symm
  have horb : ∀ m, Relation.TransGen E (f^[m] x) (f^[m] x) := by
    intro m; rw [hxdef, ← Function.iterate_add_apply]; exact hit _
  have hperO : ∀ m, f^[k] (f^[m] x) = f^[m] x := by
    intro m
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  let O : Fin n → Prop := fun y => ∃ m, f^[m] x = y
  let g : Fin n → Fin n := fun y => if O y then f y else y
  have hginj : Function.Injective g := by
    intro y z hyz
    by_cases hy : O y <;> by_cases hz : O z
    · simp only [g, hy, hz, ite_true] at hyz
      obtain ⟨m1, rfl⟩ := hy
      obtain ⟨m2, rfl⟩ := hz
      have e1 := hperO m1
      have e2 := hperO m2
      rw [hk', Function.iterate_succ_apply] at e1 e2
      rw [← e1, ← e2, hyz]
    · simp only [g, hy, hz, ite_true, ite_false] at hyz
      exfalso; apply hz
      obtain ⟨m1, rfl⟩ := hy
      exact ⟨m1 + 1, by rw [Function.iterate_succ_apply']; exact hyz⟩
    · simp only [g, hy, hz, ite_true, ite_false] at hyz
      exfalso; apply hy
      obtain ⟨m2, rfl⟩ := hz
      exact ⟨m2 + 1, by rw [Function.iterate_succ_apply']; exact hyz.symm⟩
    · simpa [g, hy, hz] using hyz
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hσ : σ = 1 := huniq σ (by
    intro y
    by_cases hy : O y
    · right
      show E y (g y)
      simp only [g, hy, ite_true]
      obtain ⟨m, rfl⟩ := hy
      exact (hf _ (horb m)).1
    · left
      show g y = y
      simp only [g, hy, ite_false])
  have hx : σ x = x := by rw [hσ]; rfl
  have hx' : g x = x := hx
  have hgx : g x = f x := by
    simp only [g]
    exact ite_eq_left_iff.mpr (fun h0 => absurd ⟨0, rfl⟩ h0)
  have hE := (hf x (horb 0)).1
  exact hirr _ _ hE (by rw [← hgx, hx'])

theorem forward {n : ℕ} (A : Fin n → Fin n → ℕ) (hA : ∀ i j, A i j ≤ 1)
    (hs : (univ.sum (fun σ : Equiv.Perm (Fin n) => univ.prod (fun i : Fin n => A i (σ i)))) = 1) :
    ∃ (p q : Equiv.Perm (Fin n)), (∀ i, A (p i) (q i) = 1) ∧
      (∀ i j : Fin n, i < j → A (p i) (q j) = 0) := by
  classical
  have hprod : ∀ τ : Equiv.Perm (Fin n), (∀ i, A i (τ i) = 1) →
      univ.prod (fun i => A i (τ i)) = 1 := by
    intro τ hτ; simp [hτ]
  obtain ⟨σ0, -, hσ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hs]; exact one_ne_zero)
  have hσ0' : ∀ i, A i (σ0 i) = 1 := by
    intro i
    have h0 : A i (σ0 i) ≠ 0 := fun h0 => hσ0 (Finset.prod_eq_zero (mem_univ i) h0)
    have := hA i (σ0 i); omega
  have huniq : ∀ τ : Equiv.Perm (Fin n), (∀ i, A i (τ i) = 1) → τ = σ0 := by
    intro τ hτ
    by_contra hne
    have h2 : 2 ≤ univ.sum (fun σ : Equiv.Perm (Fin n) => univ.prod (fun i : Fin n => A i (σ i))) := by
      calc 2 = ({τ, σ0} : Finset _).sum
              (fun σ : Equiv.Perm (Fin n) => univ.prod (fun i : Fin n => A i (σ i))) := by
            rw [Finset.sum_pair hne, hprod τ hτ, hprod σ0 hσ0']
        _ ≤ _ := Finset.sum_le_sum_of_subset (subset_univ _)
    omega
  let E : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ A i (σ0 j) = 1
  have hacyc : ∀ x, ¬ Relation.TransGen E x x := acyclic E (fun i j h => h.1) (by
    intro g hg
    have h1 : σ0 * g = σ0 := huniq _ (by
      intro y
      rcases hg y with h | h
      · simp [Equiv.Perm.mul_apply, h, hσ0']
      · exact h.2)
    have := congrArg (fun t => σ0⁻¹ * t) h1
    simpa [← mul_assoc] using this)
  let h : Fin n → ℕ := fun x => (univ.filter (fun y => Relation.TransGen E x y)).card
  have hdec : ∀ x y, E x y → h y < h x := by
    intro x y hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨y, Finset.mem_filter.mpr ⟨mem_univ _, Relation.TransGen.single hxy⟩,
        fun hm => hacyc y (Finset.mem_filter.mp hm).2⟩
    · intro z hz
      exact Finset.mem_filter.mpr ⟨mem_univ _,
        Relation.TransGen.head hxy (Finset.mem_filter.mp hz).2⟩
  let lt' : Fin n → Fin n → Prop := fun y x => h y < h x ∨ (h y = h x ∧ y.val < x.val)
  let pos : Fin n → ℕ := fun x => (univ.filter (fun y => lt' y x)).card
  have hmono : ∀ x y, lt' y x → pos y < pos x := by
    intro x y hyx
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨y, Finset.mem_filter.mpr ⟨mem_univ _, hyx⟩, fun hm => ?_⟩
      have h3 := (Finset.mem_filter.mp hm).2
      simp only [lt'] at h3
      omega
    · intro z hz
      have h3 := (Finset.mem_filter.mp hz).2
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [lt'] at h3 hyx ⊢
      omega
  have hlt : ∀ x, pos x < n := by
    intro x
    calc pos x < (univ : Finset (Fin n)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          refine ⟨x, mem_univ x, fun hm => ?_⟩
          have h3 := (Finset.mem_filter.mp hm).2
          simp only [lt'] at h3
          omega
      _ = n := by simp
  let P : Fin n → Fin n := fun x => ⟨pos x, hlt x⟩
  have hPinj : Function.Injective P := by
    intro x y hxy
    have hxy' : pos x = pos y := congrArg Fin.val hxy
    by_contra hne
    have hv : x.val ≠ y.val := fun h' => hne (Fin.ext h')
    rcases lt_trichotomy (h x) (h y) with h1 | h1 | h1
    · have := hmono y x (Or.inl h1); omega
    · rcases Nat.lt_or_gt_of_ne hv with h2 | h2
      · have := hmono y x (Or.inr ⟨h1, h2⟩); omega
      · have := hmono x y (Or.inr ⟨h1.symm, h2⟩); omega
    · have := hmono x y (Or.inl h1); omega
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective P (Finite.injective_iff_bijective.mp hPinj)
  refine ⟨e.symm, σ0 * e.symm, ?_, ?_⟩
  · intro i; simp [Equiv.Perm.mul_apply, hσ0']
  · intro i j hij
    have hle := hA (e.symm i) (σ0 (e.symm j))
    show A (e.symm i) (σ0 (e.symm j)) = 0
    by_contra hne
    have h1 : A (e.symm i) (σ0 (e.symm j)) = 1 := by omega
    have hE : E (e.symm i) (e.symm j) :=
      ⟨fun h' => (ne_of_lt hij) (e.symm.injective h'), h1⟩
    have h2 := hmono (e.symm i) (e.symm j) (Or.inl (hdec _ _ hE))
    have hi : pos (e.symm i) = i.val := congrArg Fin.val (e.apply_symm_apply i)
    have hj : pos (e.symm j) = j.val := congrArg Fin.val (e.apply_symm_apply j)
    rw [hi, hj] at h2
    have := Fin.lt_def.mp hij
    omega

end PEqualNP.Outside.L_lib_7320

theorem PEqualNP.Outside.L_lib_7320 :
    ∀ (n : ℕ) (A : Fin n → Fin n → ℕ),
      (∀ i j, A i j ≤ 1) →
      ((Finset.univ.sum (fun σ : Equiv.Perm (Fin n) => Finset.univ.prod (fun i : Fin n => A i (σ i))) = 1) ↔
        ∃ (p q : Equiv.Perm (Fin n)),
          (∀ i : Fin n, A (p i) (q i) = 1) ∧
          (∀ i j : Fin n, i < j → A (p i) (q j) = 0)) := by
  intro n A hA
  exact ⟨PEqualNP.Outside.L_lib_7320.forward A hA,
    fun ⟨p, q, hd, hz⟩ => PEqualNP.Outside.L_lib_7320.backward A p q hd hz⟩
