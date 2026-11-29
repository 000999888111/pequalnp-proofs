import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1704

theorem w_expand {p : Nat} (a b : Fin p → ℚ) :
    ∏ c, (a c - b c) = ∑ S : Finset (Fin p), (∏ c ∈ S, a c) * ∏ c ∈ Finset.univ \ S, (-b c) := by
  have h1 : ∏ c, (a c - b c) = ∏ c, (a c + (-b c)) := by
    simp only [sub_eq_add_neg]
  rw [h1, Finset.prod_add, Finset.powerset_univ]

theorem w_bound (p h : Nat) (a b : Fin h → Fin p → ℚ)
    (hd : ∀ i c, a i c ≠ b i c)
    (ht : ∀ i j, i < j → ∃ c, a i c = b j c) : h ≤ 2 ^ p := by
  let coef : Fin h → (Finset (Fin p) → ℚ) := fun i S => ∏ c ∈ S, a i c
  let ev : Fin h → Finset (Fin p) → ℚ := fun j S => ∏ c ∈ Finset.univ \ S, (-b j c)
  have hM : ∀ i j, ∏ c, (a i c - b j c) = ∑ S, coef i S * ev j S :=
    fun i j => w_expand (a i) (b j)
  have hdiag : ∀ i, ∏ c, (a i c - b i c) ≠ 0 := by
    intro i
    rw [Finset.prod_ne_zero_iff]
    intro c _
    exact sub_ne_zero.mpr (hd i c)
  have hlow : ∀ i j, i < j → ∏ c, (a i c - b j c) = 0 := by
    intro i j hij
    obtain ⟨c, hc⟩ := ht i j hij
    exact Finset.prod_eq_zero (Finset.mem_univ c) (sub_eq_zero.mpr hc)
  have hli : LinearIndependent ℚ coef := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∀ S, ∑ i, g i * coef i S = 0 := by
      intro S
      have := congrFun hg S
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hrow : ∀ j, ∑ i, g i * ∏ c, (a i c - b j c) = 0 := by
      intro j
      calc ∑ i, g i * ∏ c, (a i c - b j c) = ∑ i, ∑ S, g i * (coef i S * ev j S) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hM, Finset.mul_sum]
        _ = ∑ S, ∑ i, g i * (coef i S * ev j S) := Finset.sum_comm
        _ = ∑ S, (∑ i, g i * coef i S) * ev j S := by
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            ring
        _ = 0 := by simp [h1]
    by_contra hne
    obtain ⟨i, hi⟩ := not_forall.mp hne
    have hs : (Finset.univ.filter (fun i => g i ≠ 0)).Nonempty := ⟨i, by simp [hi]⟩
    obtain ⟨i0, hmem, hmax⟩ : ∃ i0 ∈ Finset.univ.filter (fun i => g i ≠ 0),
        ∀ k ∈ Finset.univ.filter (fun i => g i ≠ 0), k ≤ i0 :=
      ⟨_, Finset.max'_mem _ hs, fun k hk => Finset.le_max' _ k hk⟩
    have hgi0 : g i0 ≠ 0 := (Finset.mem_filter.mp hmem).2
    have habove : ∀ k, i0 < k → g k = 0 := by
      intro k hk
      by_contra hgk
      have hk' : k ∈ Finset.univ.filter (fun i => g i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgk⟩
      exact absurd (hmax k hk') (not_le.mpr hk)
    have hsum := hrow i0
    rw [Finset.sum_eq_single i0] at hsum
    · exact hgi0 ((mul_eq_zero.mp hsum).resolve_right (hdiag i0))
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · rw [hlow k i0 hlt, mul_zero]
      · rw [habove k hgt, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ i0) hn
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_fin] at hcard
  exact hcard

theorem partA (p : Nat) :
  ∀ (n m h : Nat) (A : Fin n → Fin m → Bool)
    (L : Fin p → Fin n → Nat) (R : Fin p → Fin m → Nat),
    (∀ x y, A x y = true ↔ ∃ c, L c x = R c y) →
    ∀ (u : Fin h → Fin n) (v : Fin h → Fin m),
      (∀ i, A (u i) (v i) = false) →
      (∀ i j, i < j → A (u i) (v j) = true) → h ≤ 2^p := by
  intro n m h A L R hA u v hd ht
  refine w_bound p h (fun i c => (L c (u i) : ℚ)) (fun j c => (R c (v j) : ℚ)) ?_ ?_
  · intro i c heq
    have heq' : (L c (u i) : ℚ) = (R c (v i) : ℚ) := heq
    have h1 : L c (u i) = R c (v i) := by exact_mod_cast heq'
    have h2 : A (u i) (v i) = true := (hA _ _).mpr ⟨c, h1⟩
    rw [hd i] at h2
    exact Bool.false_ne_true h2
  · intro i j hij
    obtain ⟨c, hc⟩ := (hA _ _).mp (ht i j hij)
    refine ⟨c, ?_⟩
    show (L c (u i) : ℚ) = (R c (v j) : ℚ)
    rw [hc]

theorem partB (p : Nat) :
  ∃ L R : Fin p → Fin (2^p) → Nat,
    ∀ i j, i ≠ j ↔ ∃ c, L c i = R c j := by
  refine ⟨fun c i => ((finFunctionFinEquiv.symm i) c).val,
    fun c j => 1 - ((finFunctionFinEquiv.symm j) c).val, ?_⟩
  intro i j
  constructor
  · intro hij
    have hne : finFunctionFinEquiv.symm i ≠ finFunctionFinEquiv.symm j :=
      fun e => hij (finFunctionFinEquiv.symm.injective e)
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
    refine ⟨c, ?_⟩
    have h1 := ((finFunctionFinEquiv.symm i) c).isLt
    have h2 := ((finFunctionFinEquiv.symm j) c).isLt
    have h3 : ((finFunctionFinEquiv.symm i) c).val ≠ ((finFunctionFinEquiv.symm j) c).val :=
      fun e => hc (Fin.ext e)
    show ((finFunctionFinEquiv.symm i) c).val = 1 - ((finFunctionFinEquiv.symm j) c).val
    omega
  · rintro ⟨c, hc⟩ rfl
    have h1 := ((finFunctionFinEquiv.symm i) c).isLt
    have hc' : ((finFunctionFinEquiv.symm i) c).val = 1 - ((finFunctionFinEquiv.symm i) c).val := hc
    omega

end PEqualNP.Outside.L_lib_1704

theorem PEqualNP.Outside.L_lib_1704 :
∀ p : Nat,
  (∀ (n m h : Nat) (A : Fin n → Fin m → Bool)
    (L : Fin p → Fin n → Nat) (R : Fin p → Fin m → Nat),
    (∀ x y, A x y = true ↔ ∃ c, L c x = R c y) →
    ∀ (u : Fin h → Fin n) (v : Fin h → Fin m),
      (∀ i, A (u i) (v i) = false) →
      (∀ i j, i < j → A (u i) (v j) = true) → h ≤ 2^p) ∧
  (∃ L R : Fin p → Fin (2^p) → Nat,
    ∀ i j, i ≠ j ↔ ∃ c, L c i = R c j) :=
  fun p => ⟨PEqualNP.Outside.L_lib_1704.partA p, PEqualNP.Outside.L_lib_1704.partB p⟩
