import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2021_aux

def code (q : Nat) (a b x y : Fin q) (j : Fin (4*q)) : Bool :=
  decide (j.val = a.val ∨ j.val = q+b.val ∨ j.val = 2*q+x.val ∨ j.val = 3*q+y.val)

def sample (q : Nat) (D : Finset (Fin q)) (truth : Bool) (u : Fin (4*q) → Bool) : Prop :=
  ∃ a b x y : Fin q, u = code q a b x y ∧
    ((x.val = 1 ∧ y ∈ D) ∨ (a.val = 1 ∧ (y ∈ D ∨ x ∈ D))) ∧
    decide (y.val = (a.val*x.val+b.val) % q) = truth

def Goal2 (q : Nat) (D : Finset (Fin (q+2))) (S : Finset (Fin (4*(q+2)))) : Prop :=
  ∃ z : Fin 5 → (Fin (4*(q+2)) → Bool), (∀ i, sample (q+2) D true (z i)) ∧
    ∀ i k, i ≠ k → sample (q+2) D false (fun j => if j ∈ S then z i j else z k j)

theorem one_val (q : Nat) : (1 : Fin (q+2)).val = 1 := by simp

theorem bridge (q : Nat) (a b x y : Fin (q+2)) :
    y.val = (a.val*x.val+b.val) % (q+2) ↔ y = a*x+b := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_mul, Nat.mod_add_mod]

theorem ne_in {N : Nat} {S : Finset (Fin N)} {j p : Fin N} (hj : j ∈ S) (hp : p ∉ S) : j.val ≠ p.val :=
  fun h => hp (by rwa [← Fin.ext h])

theorem ne_out {N : Nat} {S : Finset (Fin N)} {j p : Fin N} (hj : j ∉ S) (hp : p ∈ S) : j.val ≠ p.val :=
  fun h => hj (by rwa [Fin.ext h])

theorem lt0 : (0 : Nat) < 4 := by norm_num
theorem lt1 : (1 : Nat) < 4 := by norm_num
theorem lt2 : (2 : Nat) < 4 := by norm_num
theorem lt3 : (3 : Nat) < 4 := by norm_num

def pos (q t : Nat) (ht : t < 4) (l : Fin (q+2)) : Fin (4*(q+2)) :=
  ⟨t*(q+2) + l.val, by
    have := l.isLt
    have : t*(q+2) ≤ 3*(q+2) := Nat.mul_le_mul_right _ (by omega)
    omega⟩

def labels (q : Nat) (S : Finset (Fin (4*(q+2)))) (t : Nat) (ht : t < 4) : Finset (Fin (q+2)) :=
  (Finset.univ : Finset (Fin (q+2))).filter (fun l => pos q t ht l ∈ S)

theorem mem_labels (q : Nat) (S : Finset (Fin (4*(q+2)))) (t : Nat) (ht : t < 4) (l : Fin (q+2)) :
    l ∈ labels q S t ht ↔ pos q t ht l ∈ S := by
  simp [labels]

theorem fiber_le (q : Nat) (S : Finset (Fin (4*(q+2)))) (t : Nat) (ht : t < 4) :
    (S.filter (fun j => j.val / (q+2) = t)).card ≤ (labels q S t ht).card := by
  apply Finset.card_le_card_of_injOn (fun j => (⟨j.val % (q+2), Nat.mod_lt _ (by omega)⟩ : Fin (q+2)))
  · intro j hj
    have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
    apply Finset.mem_coe.mpr
    apply (mem_labels q S t ht _).mpr
    have e : pos q t ht ⟨j.val % (q+2), Nat.mod_lt _ (by omega)⟩ = j := by
      apply Fin.ext
      show t*(q+2) + j.val % (q+2) = j.val
      rw [← hj'.2]
      exact Nat.div_add_mod' _ _
    rw [e]
    exact hj'.1
  · intro j1 hj1 j2 hj2 h
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj1)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj2)).2
    have hm : j1.val % (q+2) = j2.val % (q+2) := congrArg Fin.val h
    apply Fin.ext
    rw [← Nat.div_add_mod' j1.val (q+2), ← Nat.div_add_mod' j2.val (q+2), h1, h2, hm]

theorem labels_le (q : Nat) (S : Finset (Fin (4*(q+2)))) (t : Nat) (ht : t < 4) :
    (labels q S t ht).card ≤ (S.filter (fun j => j.val / (q+2) = t)).card := by
  apply Finset.card_le_card_of_injOn (pos q t ht)
  · intro l hl
    have hl' : pos q t ht l ∈ S := (mem_labels q S t ht l).mp (Finset.mem_coe.mp hl)
    apply Finset.mem_coe.mpr
    refine Finset.mem_filter.mpr ⟨hl', ?_⟩
    show (t*(q+2) + l.val) / (q+2) = t
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt l.isLt, Nat.add_zero]
  · intro l1 _ l2 _ h
    have h' : t*(q+2) + l1.val = t*(q+2) + l2.val := congrArg Fin.val h
    apply Fin.ext
    omega

theorem card_split (q : Nat) (S : Finset (Fin (4*(q+2)))) :
    S.card = (labels q S 0 lt0).card + (labels q S 1 lt1).card + (labels q S 2 lt2).card +
      (labels q S 3 lt3).card := by
  have h := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.range 4)
    (f := fun j : Fin (4*(q+2)) => j.val / (q+2))
    (by
      intro j _
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr j.isLt)))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add] at h
  have a0 := fiber_le q S 0 lt0
  have b0 := labels_le q S 0 lt0
  have a1 := fiber_le q S 1 lt1
  have b1 := labels_le q S 1 lt1
  have a2 := fiber_le q S 2 lt2
  have b2 := labels_le q S 2 lt2
  have a3 := fiber_le q S 3 lt3
  have b3 := labels_le q S 3 lt3
  omega

theorem enum {N : Nat} (L : Finset (Fin N)) (h : 5 ≤ L.card) :
    ∃ ℓ : Fin 5 → Fin N, Function.Injective ℓ ∧ ∀ i, ℓ i ∈ L := by
  obtain ⟨L', hsub, hc⟩ := Finset.exists_subset_card_eq h
  exact ⟨fun i => L'.orderEmbOfFin hc i, (L'.orderEmbOfFin hc).injective,
    fun i => hsub (L'.orderEmbOfFin_mem hc i)⟩

theorem shift {N : Nat} (ℓ : Fin 5 → Fin N) (Bad : Finset (Fin N)) (hB : Bad.card ≤ 16)
    (g : Fin N → Fin N → Fin N) (hg : ∀ l, Function.Injective (g l)) (D : Finset (Fin N))
    (hD : D.card = 81) : ∃ s ∈ D, ∀ i, g (ℓ i) s ∉ Bad := by
  have hT := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin 5))
    (fun i => (Finset.univ : Finset (Fin N)).filter (fun s => g (ℓ i) s ∈ Bad)) 16
    (by
      intro i _
      refine le_trans (Finset.card_le_card_of_injOn (g (ℓ i)) ?_ ?_) hB
      · intro s hs
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      · intro a _ b _ h
        exact hg _ h)
  simp only [Finset.card_univ, Fintype.card_fin] at hT
  obtain ⟨s, hs, hsT⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (Finset.univ : Finset (Fin 5)).biUnion
      (fun i => (Finset.univ : Finset (Fin N)).filter (fun s => g (ℓ i) s ∈ Bad))) (t := D) (by omega)
  refine ⟨s, hs, fun i hi => hsT ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

theorem scenA (q : Nat) (D : Finset (Fin (q+2))) (hD : D.card = 81) (S : Finset (Fin (4*(q+2))))
    (h5 : 5 ≤ (labels q S 0 lt0).card) (h16 : (labels q S 1 lt1).card ≤ 16) : Goal2 q D S := by
  letI : CommRing (Fin (q+2)) := Fin.instCommRing (q+2)
  obtain ⟨ℓ, hinj, hmem⟩ := enum _ h5
  obtain ⟨s, hsD, hs⟩ := shift ℓ _ h16 (fun l s => s - l) (fun l => sub_left_injective) D hD
  have hA : ∀ i, pos q 0 lt0 (ℓ i) ∈ S := fun i => (mem_labels q S 0 lt0 _).mp (hmem i)
  have hB : ∀ i, pos q 1 lt1 (s - ℓ i) ∉ S := fun i h => hs i ((mem_labels q S 1 lt1 _).mpr h)
  refine ⟨fun i => code (q+2) (ℓ i) (s - ℓ i) 1 s, fun i => ?_, fun i k hik => ?_⟩
  · exact ⟨(ℓ i), (s - ℓ i), 1, s, rfl, Or.inl ⟨one_val q, hsD⟩, decide_eq_true ((bridge q _ _ _ _).mpr (by ring))⟩
  · refine ⟨(ℓ i), (s - ℓ k), 1, s, ?_, Or.inl ⟨one_val q, hsD⟩, decide_eq_false (fun h => hik (hinj ?_))⟩
    · funext j
      beta_reduce
      by_cases hj : j ∈ S
      · have e1 : j.val ≠ 1*(q+2) + (s - ℓ i).val := ne_in hj (hB i)
        have e2 : j.val ≠ 1*(q+2) + (s - ℓ k).val := ne_in hj (hB k)
        rw [if_pos hj]
        simp only [code]
        exact decide_eq_decide.mpr (by omega)
      · have e1 : j.val ≠ 0*(q+2) + (ℓ i).val := ne_out hj (hA i)
        have e2 : j.val ≠ 0*(q+2) + (ℓ k).val := ne_out hj (hA k)
        rw [if_neg hj]
        simp only [code]
        exact decide_eq_decide.mpr (by omega)
    · have h' := (bridge q _ _ _ _).mp h
      first | linear_combination h' | linear_combination -h'

theorem scenB (q : Nat) (D : Finset (Fin (q+2))) (hD : D.card = 81) (S : Finset (Fin (4*(q+2))))
    (h5 : 5 ≤ (labels q S 1 lt1).card) (h16 : (labels q S 3 lt3).card ≤ 16) : Goal2 q D S := by
  letI : CommRing (Fin (q+2)) := Fin.instCommRing (q+2)
  obtain ⟨ℓ, hinj, hmem⟩ := enum _ h5
  obtain ⟨s, hsD, hs⟩ := shift ℓ _ h16 (fun l s => s + l) (fun l => add_left_injective l) D hD
  have hA : ∀ i, pos q 1 lt1 (ℓ i) ∈ S := fun i => (mem_labels q S 1 lt1 _).mp (hmem i)
  have hB : ∀ i, pos q 3 lt3 (s + ℓ i) ∉ S := fun i h => hs i ((mem_labels q S 3 lt3 _).mpr h)
  refine ⟨fun i => code (q+2) 1 (ℓ i) s (s + ℓ i), fun i => ?_, fun i k hik => ?_⟩
  · exact ⟨1, (ℓ i), s, (s + ℓ i), rfl, Or.inr ⟨one_val q, Or.inr hsD⟩, decide_eq_true ((bridge q _ _ _ _).mpr (by ring))⟩
  · refine ⟨1, (ℓ i), s, (s + ℓ k), ?_, Or.inr ⟨one_val q, Or.inr hsD⟩, decide_eq_false (fun h => hik (hinj ?_))⟩
    · funext j
      beta_reduce
      by_cases hj : j ∈ S
      · have e1 : j.val ≠ 3*(q+2) + (s + ℓ i).val := ne_in hj (hB i)
        have e2 : j.val ≠ 3*(q+2) + (s + ℓ k).val := ne_in hj (hB k)
        rw [if_pos hj]
        simp only [code]
        exact decide_eq_decide.mpr (by omega)
      · have e1 : j.val ≠ 1*(q+2) + (ℓ i).val := ne_out hj (hA i)
        have e2 : j.val ≠ 1*(q+2) + (ℓ k).val := ne_out hj (hA k)
        rw [if_neg hj]
        simp only [code]
        exact decide_eq_decide.mpr (by omega)
    · have h' := (bridge q _ _ _ _).mp h
      first | linear_combination h' | linear_combination -h'

theorem scenX (q : Nat) (D : Finset (Fin (q+2))) (hD : D.card = 81) (S : Finset (Fin (4*(q+2))))
    (h5 : 5 ≤ (labels q S 2 lt2).card) (h16 : (labels q S 1 lt1).card ≤ 16) : Goal2 q D S := by
  letI : CommRing (Fin (q+2)) := Fin.instCommRing (q+2)
  obtain ⟨ℓ, hinj, hmem⟩ := enum _ h5
  obtain ⟨s, hsD, hs⟩ := shift ℓ _ h16 (fun l s => s - l) (fun l => sub_left_injective) D hD
  have hA : ∀ i, pos q 2 lt2 (ℓ i) ∈ S := fun i => (mem_labels q S 2 lt2 _).mp (hmem i)
  have hB : ∀ i, pos q 1 lt1 (s - ℓ i) ∉ S := fun i h => hs i ((mem_labels q S 1 lt1 _).mpr h)
  refine ⟨fun i => code (q+2) 1 (s - ℓ i) (ℓ i) s, fun i => ?_, fun i k hik => ?_⟩
  · exact ⟨1, (s - ℓ i), (ℓ i), s, rfl, Or.inr ⟨one_val q, Or.inl hsD⟩, decide_eq_true ((bridge q _ _ _ _).mpr (by ring))⟩
  · refine ⟨1, (s - ℓ k), (ℓ i), s, ?_, Or.inr ⟨one_val q, Or.inl hsD⟩, decide_eq_false (fun h => hik (hinj ?_))⟩
    · funext j
      beta_reduce
      by_cases hj : j ∈ S
      · have e1 : j.val ≠ 1*(q+2) + (s - ℓ i).val := ne_in hj (hB i)
        have e2 : j.val ≠ 1*(q+2) + (s - ℓ k).val := ne_in hj (hB k)
        rw [if_pos hj]
        simp only [code]
        exact decide_eq_decide.mpr (by omega)
      · have e1 : j.val ≠ 2*(q+2) + (ℓ i).val := ne_out hj (hA i)
        have e2 : j.val ≠ 2*(q+2) + (ℓ k).val := ne_out hj (hA k)
        rw [if_neg hj]
        simp only [code]
        exact decide_eq_decide.mpr (by omega)
    · have h' := (bridge q _ _ _ _).mp h
      first | linear_combination h' | linear_combination -h'

theorem scenY (q : Nat) (D : Finset (Fin (q+2))) (hD : D.card = 81) (S : Finset (Fin (4*(q+2))))
    (h5 : 5 ≤ (labels q S 3 lt3).card) (h16 : (labels q S 1 lt1).card ≤ 16) : Goal2 q D S := by
  letI : CommRing (Fin (q+2)) := Fin.instCommRing (q+2)
  obtain ⟨ℓ, hinj, hmem⟩ := enum _ h5
  obtain ⟨s, hsD, hs⟩ := shift ℓ _ h16 (fun l s => l - s) (fun l => sub_right_injective) D hD
  have hA : ∀ i, pos q 3 lt3 (ℓ i) ∈ S := fun i => (mem_labels q S 3 lt3 _).mp (hmem i)
  have hB : ∀ i, pos q 1 lt1 (ℓ i - s) ∉ S := fun i h => hs i ((mem_labels q S 1 lt1 _).mpr h)
  refine ⟨fun i => code (q+2) 1 (ℓ i - s) s (ℓ i), fun i => ?_, fun i k hik => ?_⟩
  · exact ⟨1, (ℓ i - s), s, (ℓ i), rfl, Or.inr ⟨one_val q, Or.inr hsD⟩, decide_eq_true ((bridge q _ _ _ _).mpr (by ring))⟩
  · refine ⟨1, (ℓ k - s), s, (ℓ i), ?_, Or.inr ⟨one_val q, Or.inr hsD⟩, decide_eq_false (fun h => hik (hinj ?_))⟩
    · funext j
      beta_reduce
      by_cases hj : j ∈ S
      · have e1 : j.val ≠ 1*(q+2) + (ℓ i - s).val := ne_in hj (hB i)
        have e2 : j.val ≠ 1*(q+2) + (ℓ k - s).val := ne_in hj (hB k)
        rw [if_pos hj]
        simp only [code]
        exact decide_eq_decide.mpr (by omega)
      · have e1 : j.val ≠ 3*(q+2) + (ℓ i).val := ne_out hj (hA i)
        have e2 : j.val ≠ 3*(q+2) + (ℓ k).val := ne_out hj (hA k)
        rw [if_neg hj]
        simp only [code]
        exact decide_eq_decide.mpr (by omega)
    · have h' := (bridge q _ _ _ _).mp h
      first | linear_combination h' | linear_combination -h'

theorem part2 (q : Nat) (D : Finset (Fin (q+2))) (hD : D.card = 81) (S : Finset (Fin (4*(q+2))))
    (h1 : 17 ≤ S.card) (h2 : S.card ≤ 32) : Goal2 q D S := by
  have hs := card_split q S
  by_cases c1 : 5 ≤ (labels q S 1 lt1).card ∧ (labels q S 3 lt3).card ≤ 16
  · exact scenB q D hD S c1.1 c1.2
  by_cases c0 : 5 ≤ (labels q S 0 lt0).card ∧ (labels q S 1 lt1).card ≤ 16
  · exact scenA q D hD S c0.1 c0.2
  by_cases c2 : 5 ≤ (labels q S 2 lt2).card ∧ (labels q S 1 lt1).card ≤ 16
  · exact scenX q D hD S c2.1 c2.2
  have c3 : 5 ≤ (labels q S 3 lt3).card ∧ (labels q S 1 lt1).card ≤ 16 := by omega
  exact scenY q D hD S c3.1 c3.2

theorem p1bank (q : Nat) (D : Finset (Fin (q+2))) (hD : D.card = 81) (t : Nat) (ht : t < 4)
    (l1 l2 : Fin (q+2)) (hne : l1 ≠ l2) :
    ∃ u v, sample (q+2) D true u ∧ sample (q+2) D false v ∧
      ∀ j : Fin (4*(q+2)), j.val ≠ t*(q+2) + l1.val → j.val ≠ t*(q+2) + l2.val → u j = v j := by
  letI : CommRing (Fin (q+2)) := Fin.instCommRing (q+2)
  obtain ⟨s, hsD⟩ : D.Nonempty := Finset.card_pos.mp (by omega)
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
  · refine ⟨code (q+2) l1 (s - l1) 1 s, code (q+2) l2 (s - l1) 1 s, ⟨l1, (s - l1), 1, s, rfl, Or.inl ⟨one_val q, hsD⟩, decide_eq_true ((bridge q _ _ _ _).mpr (by ring))⟩, ⟨l2, (s - l1), 1, s, rfl, Or.inl ⟨one_val q, hsD⟩, decide_eq_false (fun h => hne ?_)⟩, fun j e1 e2 => ?_⟩
    · have h' := (bridge q _ _ _ _).mp h
      first | linear_combination h' | linear_combination -h'
    · simp only [code]
      exact decide_eq_decide.mpr (by omega)
  · refine ⟨code (q+2) 1 l1 s (s + l1), code (q+2) 1 l2 s (s + l1), ⟨1, l1, s, (s + l1), rfl, Or.inr ⟨one_val q, Or.inr hsD⟩, decide_eq_true ((bridge q _ _ _ _).mpr (by ring))⟩, ⟨1, l2, s, (s + l1), rfl, Or.inr ⟨one_val q, Or.inr hsD⟩, decide_eq_false (fun h => hne ?_)⟩, fun j e1 e2 => ?_⟩
    · have h' := (bridge q _ _ _ _).mp h
      first | linear_combination h' | linear_combination -h'
    · simp only [code]
      exact decide_eq_decide.mpr (by omega)
  · refine ⟨code (q+2) 1 (s - l1) l1 s, code (q+2) 1 (s - l1) l2 s, ⟨1, (s - l1), l1, s, rfl, Or.inr ⟨one_val q, Or.inl hsD⟩, decide_eq_true ((bridge q _ _ _ _).mpr (by ring))⟩, ⟨1, (s - l1), l2, s, rfl, Or.inr ⟨one_val q, Or.inl hsD⟩, decide_eq_false (fun h => hne ?_)⟩, fun j e1 e2 => ?_⟩
    · have h' := (bridge q _ _ _ _).mp h
      first | linear_combination h' | linear_combination -h'
    · simp only [code]
      exact decide_eq_decide.mpr (by omega)
  · refine ⟨code (q+2) 1 (l1 - s) s l1, code (q+2) 1 (l1 - s) s l2, ⟨1, (l1 - s), s, l1, rfl, Or.inr ⟨one_val q, Or.inr hsD⟩, decide_eq_true ((bridge q _ _ _ _).mpr (by ring))⟩, ⟨1, (l1 - s), s, l2, rfl, Or.inr ⟨one_val q, Or.inr hsD⟩, decide_eq_false (fun h => hne ?_)⟩, fun j e1 e2 => ?_⟩
    · have h' := (bridge q _ _ _ _).mp h
      first | linear_combination h' | linear_combination -h'
    · simp only [code]
      exact decide_eq_decide.mpr (by omega)

theorem part1 (q : Nat) (D : Finset (Fin (q+2))) (hD : D.card = 81) (R : Finset (Fin (4*(q+2))))
    (hR : ∀ u, sample (q+2) D true u → ∀ v, sample (q+2) D false v → ∃ j ∈ R, u j ≠ v j) :
    4*(q+2) ≤ R.card + 4 := by
  by_contra hlt
  have hc : Rᶜ.card = 4*(q+2) - R.card := by rw [Finset.card_compl, Fintype.card_fin]
  obtain ⟨j1, hj1, j2, hj2, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Rᶜ) (t := Finset.range 4) (f := fun j : Fin (4*(q+2)) => j.val / (q+2))
    (by rw [Finset.card_range]; omega)
    (by
      intro j _
      rw [Finset.mem_coe, Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr j.isLt)
  have hlt4 : j1.val / (q+2) < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr j1.isLt
  have d1 := Nat.div_add_mod' j1.val (q+2)
  have d2 := Nat.div_add_mod' j2.val (q+2)
  have heq' : j1.val / (q+2) = j2.val / (q+2) := heq
  rw [← heq'] at d2
  obtain ⟨u, v, hu, hv, huv⟩ := p1bank q D hD (j1.val / (q+2)) hlt4
    ⟨j1.val % (q+2), Nat.mod_lt _ (by omega)⟩ ⟨j2.val % (q+2), Nat.mod_lt _ (by omega)⟩
    (by
      intro h
      apply hne
      apply Fin.ext
      have h' : j1.val % (q+2) = j2.val % (q+2) := congrArg Fin.val h
      omega)
  obtain ⟨j, hjR, hj⟩ := hR u hu v hv
  apply hj
  apply huv
  · intro h
    dsimp only at h
    apply Finset.mem_compl.mp hj1
    have : j = j1 := Fin.ext (by omega)
    rw [← this]
    exact hjR
  · intro h
    dsimp only at h
    apply Finset.mem_compl.mp hj2
    have : j = j2 := Fin.ext (by omega)
    rw [← this]
    exact hjR

end PEqualNP.Outside.L_lib_2021_aux

theorem PEqualNP.Outside.L_lib_2021 : (∀ (q : Nat) (D : Finset (Fin q)), D.card = 81 →
  let code := fun (a b x y : Fin q) (j : Fin (4*q)) =>
    decide (j.val = a.val ∨ j.val = q+b.val ∨ j.val = 2*q+x.val ∨ j.val = 3*q+y.val)
  let sample := fun (truth : Bool) (u : Fin (4*q) → Bool) =>
    ∃ a b x y : Fin q, u = code a b x y ∧
      ((x.val = 1 ∧ y ∈ D) ∨ (a.val = 1 ∧ (y ∈ D ∨ x ∈ D))) ∧
      decide (y.val = (a.val*x.val+b.val) % q) = truth
  (∀ R : Finset (Fin (4*q)),
    (∀ u, sample true u → ∀ v, sample false v → ∃ j ∈ R, u j ≠ v j) →
    4*q ≤ R.card+4) ∧
  ∀ S : Finset (Fin (4*q)), 17 ≤ S.card → S.card ≤ 32 →
    ∃ z : Fin 5 → (Fin (4*q) → Bool),
      (∀ i, sample true (z i)) ∧ ∀ i k, i ≠ k →
        sample false (fun j => if j ∈ S then z i j else z k j)) := by
  intro q D hD
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 2 :=
    ⟨q - 2, by have := Finset.card_le_univ D; rw [Fintype.card_fin] at this; omega⟩
  exact ⟨fun R hR => PEqualNP.Outside.L_lib_2021_aux.part1 q D hD R hR,
    fun S h1 h2 => PEqualNP.Outside.L_lib_2021_aux.part2 q D hD S h1 h2⟩
