import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2762_aux

def Closed {n : ℕ} (E : Finset (Fin n × Fin n)) (X : Finset (Fin n)) : Prop :=
  ∀ i ∈ X, ∀ j : Fin n, (i, j) ∈ E → j ∈ X

def costF {n : ℕ} (E : Finset (Fin n × Fin n)) (X : Finset (Fin n)) : ℕ :=
  X.card + (Finset.univ.filter (fun i : Fin n => i ∉ X ∨ ∃ j : Fin n, (i, j) ∈ E ∧ j ∉ X)).card

def Ordered {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ rank : Fin n ≃ Fin n, ∀ i j : Fin n, (i, j) ∈ E → rank i < rank j

def ChainF {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∃ X : Fin (n+1) → Finset (Fin n),
    (∀ r, (X r).card = r.val ∧ costF E (X r) = n) ∧ (∀ r s, r ≤ s → X r ⊆ X s)

def grp {n : ℕ} (i : Fin n) : ℕ := i.val % 2

def wallF {n : ℕ} (a : Bool) (i j : Fin n) : Prop := i ≠ j ∧ (a = true → grp i = grp j)

def menuF (n : ℕ) (E : Finset (Fin n × Fin n)) (a : Bool) (i j : Fin n) (d : ℤ) : Prop :=
  |d| ≤ ((2*n : ℕ) : ℤ) ∧ (if a = true then d % 2 = 0 else ((i, j) ∈ E → 0 < d))

def linkF (n : ℕ) (E : Finset (Fin n × Fin n)) (i j : Fin n) : Prop :=
  ∃ a : Bool, wallF a i j ∧ ∀ x y : ℤ, menuF n E a i j x → menuF n E a i j y → x % 2 = y % 2

def stp (u v : Fin 3) : ℤ := if (u.val + 1) % 3 = v.val then 1 else -1

def bitF {n : ℕ} (b : Fin 2 → Bool) (i : Fin n) : ℤ :=
  if b ⟨grp i, Nat.mod_lt _ (Nat.zero_lt_succ 1)⟩ = true then 1 else 0

def FeasF (n : ℕ) (E : Finset (Fin n × Fin n)) (b : Fin 2 → Bool) : Prop :=
  ∃ (h : Fin n → ℤ) (f : Fin n → ℕ → Fin 3) (mid : Bool → Fin n → Fin n → Fin 3),
    (∀ i, f i 0 = 0 ∧ f i (12*n) = 0 ∧
      (∀ t < 12*n, f i t ≠ f i (t+1)) ∧
      (∑ t ∈ Finset.range (12*n), stp (f i t) (f i (t+1))) = 6 * h i ∧
      h i % 2 = bitF b i) ∧
    ∀ a i j, wallF a i j → mid a i j ≠ f i (12*n) ∧ mid a i j ≠ f j (12*n) ∧
      menuF n E a i j (h j - h i)

end PEqualNP.Outside.L_lib_2762_aux

namespace PEqualNP.Outside.L_lib_2762_aux

theorem g1_key {n : ℕ} (E : Finset (Fin n × Fin n)) (X : Finset (Fin n)) :
    costF E X = n + (X.filter (fun i => ∃ j : Fin n, (i, j) ∈ E ∧ j ∉ X)).card := by
  classical
  unfold costF
  have h : (Finset.univ.filter (fun i : Fin n => i ∉ X ∨ ∃ j : Fin n, (i, j) ∈ E ∧ j ∉ X))
      = Xᶜ ∪ X.filter (fun i => ∃ j : Fin n, (i, j) ∈ E ∧ j ∉ X) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]
    tauto
  have hd : Disjoint Xᶜ (X.filter (fun i => ∃ j : Fin n, (i, j) ∈ E ∧ j ∉ X)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mp hi').1
  rw [h, Finset.card_union_of_disjoint hd, Finset.card_compl, Fintype.card_fin]
  have hle : X.card ≤ n := by
    have := Finset.card_le_univ X
    rwa [Fintype.card_fin] at this
  omega

theorem g1_le {n : ℕ} (E : Finset (Fin n × Fin n)) (X : Finset (Fin n)) : n ≤ costF E X := by
  rw [g1_key]
  omega

theorem g1_eq {n : ℕ} (E : Finset (Fin n × Fin n)) (X : Finset (Fin n)) : costF E X = n ↔ Closed E X := by
  rw [g1_key]
  constructor
  · intro h
    have h0 : (X.filter (fun i => ∃ j : Fin n, (i, j) ∈ E ∧ j ∉ X)).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    intro i hi j hij
    by_contra hj
    exact h0 hi ⟨j, hij, hj⟩
  · intro h
    have h0 : (X.filter (fun i => ∃ j : Fin n, (i, j) ∈ E ∧ j ∉ X)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro i hi ⟨j, hij, hj⟩
      exact hj (h i hi j hij)
    omega

end PEqualNP.Outside.L_lib_2762_aux

namespace PEqualNP.Outside.L_lib_2762_aux

theorem g2_link {n : ℕ} (hn : 1 ≤ n) (E : Finset (Fin n × Fin n)) (i j : Fin n) :
    linkF n E i j ↔ (i ≠ j ∧ grp i = grp j) := by
  constructor
  · rintro ⟨a, ⟨hne, hg⟩, hpar⟩
    cases a with
    | true => exact ⟨hne, hg rfl⟩
    | false =>
      exfalso
      have hb : ((2 : ℤ)) ≤ ((2*n : ℕ) : ℤ) := by push_cast; omega
      have h1 : menuF n E false i j 1 := by
        refine ⟨?_, ?_⟩
        · rw [abs_one]; omega
        · simp
      have h2 : menuF n E false i j 2 := by
        refine ⟨?_, ?_⟩
        · rw [abs_two]; exact hb
        · simp
      have := hpar 1 2 h1 h2
      norm_num at this
  · rintro ⟨hne, hg⟩
    refine ⟨true, ⟨hne, fun _ => hg⟩, ?_⟩
    rintro x y ⟨_, hx⟩ ⟨_, hy⟩
    simp only [ite_true] at hx hy
    rw [hx, hy]

theorem g2_rtg {n : ℕ} (hn : 1 ≤ n) (E : Finset (Fin n × Fin n)) (i j : Fin n) :
    Relation.ReflTransGen (linkF n E) i j ↔ grp i = grp j := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans ((g2_link hn E _ _).mp hbc).2
  · intro hg
    by_cases hij : i = j
    · subst hij; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ((g2_link hn E i j).mpr ⟨hij, hg⟩)

end PEqualNP.Outside.L_lib_2762_aux

namespace PEqualNP.Outside.L_lib_2762_aux

def g3_r {n : ℕ} (key : Fin n → ℤ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => key k < key i)).card

theorem g3_r_lt_n {n : ℕ} (key : Fin n → ℤ) (i : Fin n) : g3_r key i < n := by
  unfold g3_r
  have h : (Finset.univ.filter (fun k : Fin n => key k < key i)) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.mpr ⟨i, Finset.mem_univ _, ?_⟩
    simp
  have := Finset.card_lt_card h
  simpa using this

theorem g3_r_mono {n : ℕ} (key : Fin n → ℤ) (i j : Fin n) (h : key i < key j) :
    g3_r key i < g3_r key j := by
  unfold g3_r
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact lt_trans hk h
  · simp [h]
  · simp

theorem g3_r_inj {n : ℕ} (key : Fin n → ℤ) (hk : Function.Injective key) :
    Function.Injective (g3_r key) := by
  intro i j hij
  by_contra hne
  have hk' : key i ≠ key j := fun h => hne (hk h)
  rcases lt_or_gt_of_ne hk' with h | h
  · have := g3_r_mono key i j h; omega
  · have := g3_r_mono key j i h; omega

theorem g3_of_pot {n : ℕ} (E : Finset (Fin n × Fin n)) (g : Fin n → ℤ)
    (hg : ∀ i j : Fin n, (i, j) ∈ E → g i < g j) : Ordered E := by
  let key : Fin n → ℤ := fun i => g i * (n : ℤ) + (i.val : ℤ)
  have hkey_mono : ∀ i j : Fin n, g i < g j → key i < key j := by
    intro i j h
    have hi : (i.val : ℤ) < n := by exact_mod_cast i.isLt
    have hj : (0 : ℤ) ≤ j.val := by positivity
    have h1 : g i + 1 ≤ g j := h
    have hn : (0 : ℤ) ≤ n := by positivity
    have : (g i + 1) * (n : ℤ) ≤ g j * n := mul_le_mul_of_nonneg_right h1 hn
    simp only [key]
    nlinarith
  have hkey_inj : Function.Injective key := by
    intro i j hij
    rcases lt_trichotomy (g i) (g j) with h | h | h
    · exact absurd hij (ne_of_lt (hkey_mono i j h))
    · simp only [key, h] at hij
      exact Fin.ext (by exact_mod_cast (add_left_cancel hij))
    · exact absurd hij (ne_of_gt (hkey_mono j i h))
  let f : Fin n → Fin n := fun i => ⟨g3_r key i, g3_r_lt_n key i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply g3_r_inj key hkey_inj
    simpa [f] using congrArg Fin.val hij
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  refine ⟨Equiv.ofBijective f hf_bij, ?_⟩
  intro i j hij
  show f i < f j
  simp only [f, Fin.mk_lt_mk]
  exact g3_r_mono key i j (hkey_mono i j (hg i j hij))

end PEqualNP.Outside.L_lib_2762_aux

namespace PEqualNP.Outside.L_lib_2762_aux

def g6_g (u t : ℕ) : ℕ := if t ≤ u then t else u + (t - u) % 2

theorem g6_step (u t : ℕ) : g6_g u (t+1) = g6_g u t + 1 ∨ g6_g u t = g6_g u (t+1) + 1 := by
  unfold g6_g
  split_ifs <;> omega

def g6_r (a : ℕ) : Fin 3 := ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩

theorem g6_stp (a b : ℕ) (h : b = a + 1 ∨ a = b + 1) :
    g6_r a ≠ g6_r b ∧ stp (g6_r a) (g6_r b) = (b : ℤ) - a := by
  unfold stp g6_r
  refine ⟨?_, ?_⟩
  · intro he
    rw [Fin.ext_iff] at he
    simp only at he
    omega
  · simp only
    rcases h with h | h
    · subst h
      split_ifs with hc
      · push_cast; ring
      · omega
    · subst h
      split_ifs with hc
      · omega
      · push_cast; ring

theorem g6_walk (L : ℕ) (H : ℤ) (h0 : 0 ≤ H) (hL : 6 * H ≤ (L : ℤ)) (hev : L % 2 = 0) :
    ∃ f : ℕ → Fin 3, f 0 = 0 ∧ f L = 0 ∧ (∀ t < L, f t ≠ f (t+1)) ∧
      (∑ t ∈ Finset.range L, stp (f t) (f (t+1))) = 6 * H := by
  set u := 6 * H.toNat with hu
  have hHu : (u : ℤ) = 6 * H := by
    rw [hu]; push_cast; rw [Int.toNat_of_nonneg h0]
  have huL : u ≤ L := by omega
  have hgL : g6_g u L = u := by
    unfold g6_g
    split_ifs <;> omega
  have hg0 : g6_g u 0 = 0 := by
    unfold g6_g; simp
  refine ⟨fun t => g6_r (g6_g u t), ?_, ?_, ?_, ?_⟩
  · simp only [hg0, g6_r]; rfl
  · simp only [hgL, g6_r]
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  · intro t _
    exact (g6_stp _ _ (g6_step u t)).1
  · have hs : ∀ t, stp (g6_r (g6_g u t)) (g6_r (g6_g u (t+1)))
        = ((g6_g u (t+1) : ℕ) : ℤ) - ((g6_g u t : ℕ) : ℤ) := fun t =>
      (g6_stp _ _ (g6_step u t)).2
    simp only [hs]
    rw [Finset.sum_range_sub (fun t => ((g6_g u t : ℕ) : ℤ)) L]
    rw [hgL, hg0, ← hHu]
    simp

end PEqualNP.Outside.L_lib_2762_aux

namespace PEqualNP.Outside.L_lib_2762_aux

theorem g4_card_ge {n : ℕ} (r : ℕ) (hr : r ≤ n) :
    (Finset.univ.filter (fun k : Fin n => n - r ≤ k.val)).card = r := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun k : Fin n => n - r ≤ k.val)
  have h2 : (Finset.univ.filter (fun k : Fin n => ¬ (n - r ≤ k.val))).card = n - r := by
    have : (Finset.univ.filter (fun k : Fin n => ¬ (n - r ≤ k.val))) =
        (Finset.univ.filter (fun k : Fin n => (k : ℕ) < n - r)) := by
      ext k; simp; omega
    rw [this, Fin.card_filter_val_lt]; omega
  rw [h2, Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem g4_step {n : ℕ} (X : Fin (n+1) → Finset (Fin n))
    (hX : ∀ r : Fin (n+1), (X r).card = r.val) (hmono : ∀ r s, r ≤ s → X r ⊆ X s)
    (m : ℕ) (hm0 : 0 < m) (hm : m < n + 1) (i j : Fin n)
    (hi : i ∈ X ⟨m, hm⟩) (hi' : i ∉ X ⟨m - 1, by omega⟩) (hj : j ∈ X ⟨m, hm⟩) (hji : j ≠ i) :
    j ∈ X ⟨m - 1, by omega⟩ := by
  classical
  have hsub : X ⟨m - 1, by omega⟩ ⊆ X ⟨m, hm⟩ := hmono _ _ (by rw [Fin.mk_le_mk]; omega)
  have hc : (X ⟨m, hm⟩ \ X ⟨m - 1, by omega⟩).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hX, hX]; simp only; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  by_contra hj'
  have h1 : i ∈ X ⟨m, hm⟩ \ X ⟨m - 1, by omega⟩ := Finset.mem_sdiff.mpr ⟨hi, hi'⟩
  have h2 : j ∈ X ⟨m, hm⟩ \ X ⟨m - 1, by omega⟩ := Finset.mem_sdiff.mpr ⟨hj, hj'⟩
  rw [ha, Finset.mem_singleton] at h1 h2
  exact hji (h2.trans h1.symm)

theorem g4_mp {n : ℕ} (E : Finset (Fin n × Fin n)) (hE : ∀ i : Fin n, (i, i) ∉ E) :
    ChainF E → Ordered E := by
  classical
  rintro ⟨X, hX, hmono⟩
  have hcl : ∀ r, Closed E (X r) := fun r => (g1_eq E (X r)).mp (hX r).2
  have hlast : X (Fin.last n) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [(hX _).1, Fin.val_last, Fintype.card_fin]
  have hex : ∀ i : Fin n, ∃ r : ℕ, ∃ h : r < n+1, i ∈ X ⟨r, h⟩ := fun i =>
    ⟨n, Nat.lt_succ_self n, by
      have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) = Fin.last n := rfl
      rw [this, hlast]; exact Finset.mem_univ _⟩
  refine g3_of_pot E (fun i => -((Nat.find (hex i) : ℕ) : ℤ)) ?_
  intro i j hij
  simp only [neg_lt_neg_iff, Nat.cast_lt]
  obtain ⟨hlt, hi⟩ := Nat.find_spec (hex i)
  have hmin : ∀ r < Nat.find (hex i), ¬ ∃ h : r < n+1, i ∈ X ⟨r, h⟩ :=
    fun r hr => Nat.find_min (hex i) hr
  generalize Nat.find (hex i) = m at hlt hi hmin ⊢
  obtain rfl | hm0 : m = 0 ∨ 0 < m := by omega
  · exfalso
    have h0 := (hX ⟨0, hlt⟩).1
    rw [Finset.card_eq_zero] at h0
    rw [h0] at hi
    exact Finset.notMem_empty _ hi
  have hi' : i ∉ X ⟨m - 1, by omega⟩ := fun h => hmin (m - 1) (by omega) ⟨_, h⟩
  have hj : j ∈ X ⟨m, hlt⟩ := hcl ⟨m, hlt⟩ i hi j hij
  have hji : j ≠ i := fun h => by subst h; exact hE _ hij
  have hj' := g4_step X (fun r => (hX r).1) hmono m hm0 hlt i j hi hi' hj hji
  have := Nat.find_min' (hex j) ⟨_, hj'⟩
  omega

theorem g4_mpr {n : ℕ} (E : Finset (Fin n × Fin n)) :
    Ordered E → ChainF E := by
  classical
  rintro ⟨rank, hrank⟩
  refine ⟨fun r => Finset.univ.filter (fun i => n - r.val ≤ (rank i).val),
    fun r => ⟨?_, ?_⟩, ?_⟩
  · have hc := g4_card_ge (n := n) r.val (by have := r.isLt; omega)
    rw [← hc]
    exact Finset.card_equiv rank (fun i => by simp)
  · rw [g1_eq]
    intro i hi j hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := hrank i j hij
    rw [Fin.lt_def] at this
    omega
  · intro r s hrs i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [Fin.le_def] at hrs
    omega

theorem g4_chain {n : ℕ} (E : Finset (Fin n × Fin n)) (hE : ∀ i : Fin n, (i, i) ∉ E) :
    ChainF E ↔ Ordered E :=
  ⟨g4_mp E hE, g4_mpr E⟩

end PEqualNP.Outside.L_lib_2762_aux

namespace PEqualNP.Outside.L_lib_2762_aux

theorem g5_bit_bounds (b : Fin 2 → Bool) {n : ℕ} (i : Fin n) : 0 ≤ bitF b i ∧ bitF b i ≤ 1 := by
  unfold bitF
  split <;> omega

theorem g5_bit_eq (b : Fin 2 → Bool) {n : ℕ} (i j : Fin n) (h : grp i = grp j) :
    bitF b i = bitF b j := by
  unfold bitF
  have e : (⟨grp i, Nat.mod_lt _ (Nat.zero_lt_succ 1)⟩ : Fin 2) =
      ⟨grp j, Nat.mod_lt _ (Nat.zero_lt_succ 1)⟩ := Fin.ext h
  rw [e]

theorem g5_feas {n : ℕ} (hn : 4 ≤ n) (E : Finset (Fin n × Fin n)) (hE : ∀ i : Fin n, (i, i) ∉ E)
    (b : Fin 2 → Bool) : FeasF n E b ↔ Ordered E := by
  constructor
  · rintro ⟨h, f, mid, _hf, hw⟩
    apply g3_of_pot E h
    intro i j hij
    have hne : i ≠ j := by
      rintro rfl
      exact hE i hij
    have hm := (hw false i j ⟨hne, by simp⟩).2.2
    have h2 : (i, j) ∈ E → 0 < h j - h i := by simpa using hm.2
    linarith [h2 hij]
  · rintro ⟨rank, hrank⟩
    let H : Fin n → ℤ := fun i => 2 * ((rank i).val : ℤ) + bitF b i
    have hHdef : ∀ i, H i = 2 * ((rank i).val : ℤ) + bitF b i := fun _ => rfl
    have hr : ∀ i, (rank i).val < n := fun i => (rank i).isLt
    have hH0 : ∀ i, 0 ≤ H i := by
      intro i
      rw [hHdef]
      have := g5_bit_bounds b i
      omega
    have hHle : ∀ i, H i ≤ 2 * (n : ℤ) - 1 := by
      intro i
      rw [hHdef]
      have := g5_bit_bounds b i
      have := hr i
      omega
    have hwalk : ∀ i, ∃ g : ℕ → Fin 3, g 0 = 0 ∧ g (12*n) = 0 ∧ (∀ t < 12*n, g t ≠ g (t+1)) ∧
        (∑ t ∈ Finset.range (12*n), stp (g t) (g (t+1))) = 6 * H i := by
      intro i
      apply g6_walk (12*n) (H i) (hH0 i)
      · have := hHle i
        push_cast
        omega
      · omega
    choose f hf0 hfL hfne hfsum using hwalk
    refine ⟨H, f, fun _ _ _ => 1, fun i => ⟨hf0 i, hfL i, hfne i, hfsum i, ?_⟩, ?_⟩
    · rw [hHdef]
      have := g5_bit_bounds b i
      omega
    · intro a i j hw
      refine ⟨by rw [hfL]; exact (by decide : (1 : Fin 3) ≠ 0), by rw [hfL]; exact (by decide : (1 : Fin 3) ≠ 0), ?_⟩
      have bi := g5_bit_bounds b i
      have bj := g5_bit_bounds b j
      have ri := hr i
      have rj := hr j
      unfold menuF
      refine ⟨?_, ?_⟩
      · rw [abs_le, hHdef, hHdef]
        push_cast
        constructor <;> omega
      · cases a
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro hij
          have hlt := hrank i j hij
          rw [Fin.lt_def] at hlt
          rw [hHdef, hHdef]
          omega
        · simp only [↓reduceIte]
          have hg := hw.2 rfl
          have he := g5_bit_eq b i j hg
          rw [hHdef, hHdef, he]
          omega

end PEqualNP.Outside.L_lib_2762_aux

open PEqualNP.Outside.L_lib_2762_aux in
theorem PEqualNP.Outside.L_lib_2762 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n : ℕ, 4 ≤ n →
  let V := Fin n
  ∀ E : Finset (V × V), (∀ i : V, (i,i) ∉ E) →
    let group := fun i : V => i.val % 2
    let cost := fun X : Finset V => X.card +
      (Finset.univ.filter (fun i : V => i ∉ X ∨ ∃ j : V, (i,j) ∈ E ∧ j ∉ X)).card
    let chain := ∃ X : Fin (n+1) → Finset V,
      (∀ r, (X r).card = r.val ∧ cost (X r) = n) ∧ (∀ r s, r ≤ s → X r ⊆ X s)
    let wall := fun (a : Bool) (i j : V) => i ≠ j ∧ (a = true → group i = group j)
    let menu := fun (a : Bool) (i j : V) (d : ℤ) =>
      |d| ≤ (2*n : ℕ) ∧ (if a then d % 2 = 0 else (i,j) ∈ E → 0 < d)
    let link := fun i j : V => ∃ a : Bool, wall a i j ∧
      ∀ x y : ℤ, menu a i j x → menu a i j y → x % 2 = y % 2
    let feasible := fun (b : Fin 2 → Bool) =>
      ∃ (h : V → ℤ) (f : V → ℕ → Fin 3) (mid : Bool → V → V → Fin 3),
        (∀ i, f i 0 = 0 ∧ f i (12*n) = 0 ∧
          (∀ t < 12*n, f i t ≠ f i (t+1)) ∧
          (∑ t ∈ Finset.range (12*n),
            if ((f i t).val+1) % 3 = (f i (t+1)).val then (1 : ℤ) else -1) = 6*h i ∧
          h i % 2 = (if b ⟨group i, Nat.mod_lt _ (Nat.zero_lt_succ 1)⟩ then 1 else 0)) ∧
        ∀ a i j, wall a i j → mid a i j ≠ f i (12*n) ∧ mid a i j ≠ f j (12*n) ∧
          menu a i j (h j - h i)
    let ordered := ∃ rank : V ≃ V, ∀ i j : V, (i,j) ∈ E → rank i < rank j
    (∀ i j, Relation.ReflTransGen link i j ↔ group i = group j) ∧
      (∀ X, n ≤ cost X) ∧ (chain ↔ ordered) ∧ ∀ b, feasible b ↔ ordered) := by
  intro n hn V E hE group cost chain wall menu link feasible ordered
  have hcost : ∀ X, cost X = costF E X := by
    intro X
    simp only [cost, costF]
    congr 1
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  have hmenu : ∀ a i j d, menu a i j d ↔ menuF n E a i j d := by
    intro a i j d
    cases a <;> simp [menu, menuF]
  have hlink : link = linkF n E := by
    funext i j
    apply propext
    simp only [link, linkF, hmenu]
    rfl
  have hord : ordered ↔ Ordered E := Iff.rfl
  have hchain : chain ↔ ChainF E := by
    simp only [chain, ChainF, hcost]
    exact Iff.rfl
  have hfeas : ∀ b, feasible b ↔ FeasF n E b := by
    intro b
    have hstp : ∀ u v : Fin 3, @ite ℤ ((u.val + 1) % 3 = v.val) (Classical.propDecidable _) 1 (-1) = stp u v := by
      intro u v
      unfold stp
      congr
    have hbit : ∀ i : Fin n, @ite ℤ (b ⟨group i, Nat.mod_lt _ (Nat.zero_lt_succ 1)⟩ = true)
        (Classical.propDecidable _) 1 0 = bitF b i := by
      intro i
      unfold bitF
      congr
    simp only [feasible, FeasF, hstp, hbit, hmenu]
    exact Iff.rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hlink]
    exact g2_rtg (by omega) E i j
  · intro X
    rw [hcost]
    exact g1_le E X
  · rw [hchain, hord]
    exact g4_chain E hE
  · intro b
    rw [hfeas b, hord]
    exact g5_feas hn E hE b

