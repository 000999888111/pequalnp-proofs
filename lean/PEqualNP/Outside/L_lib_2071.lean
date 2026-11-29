import Mathlib

namespace PEqualNP.Outside.L_lib_2071

def Th (e z q k : Nat) : Nat :=
  if k = 1 then e+z+1-q else min (z+1) (e+z+1-q/k)

def En (m e z q : Nat) (r : Fin m → Nat) : Prop :=
  ∀ l v : Fin m → Nat, (∀ i, l i + 2*v i ≤ r i) →
    Finset.univ.sum l ≤ z → Finset.univ.sum v ≤ e →
    Finset.sum (Finset.univ.filter (fun i => r i - l i - 2*v i ≤ e - Finset.univ.sum v))
      (fun i => 2*(e - Finset.univ.sum v) + (z - Finset.univ.sum l) + 1 - (r i - l i - 2*v i)) ≤ q

def Cond (m e z q : Nat) (r : Fin m → Nat) : Prop :=
  (∀ i, e ≤ r i) ∧ ∀ S : Finset (Fin m), S.Nonempty → Th e z q S.card ≤ S.sum (fun i => r i - e)

lemma sum_single_if {m : Nat} (i : Fin m) (a : Nat) :
    Finset.univ.sum (fun j : Fin m => if j = i then a else 0) = a := by
  rw [Finset.sum_ite_eq' Finset.univ i (fun _ => a)]
  simp

lemma low (m e z q : Nat) (r : Fin m → Nat) (hq : q ≤ e+z+1) (h : En m e z q r) (i : Fin m) :
    e ≤ r i := by
  by_contra hc
  have h1 := h (fun _ => 0) (fun _ => 0) (by intro j; simp) (by simp) (by simp)
  simp only [Finset.sum_const_zero, Nat.sub_zero, mul_zero] at h1
  have h2 : i ∈ Finset.univ.filter (fun j => r j ≤ e) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h3 := Finset.single_le_sum (f := fun j => 2*e + z + 1 - r j) (fun _ _ => Nat.zero_le _) h2
  omega

lemma nec (m e z q : Nat) (r : Fin m → Nat) (hq : q ≤ e+z+1) (h : En m e z q r) :
    Cond m e z q r := by
  have hlow := low m e z q r hq h
  refine ⟨hlow, ?_⟩
  intro S hS
  by_contra hc
  rw [not_le] at hc
  have hk : 0 < S.card := Finset.card_pos.mpr hS
  unfold Th at hc
  split_ifs at hc with h1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_singleton] at hc
    have hri := hlow i
    obtain ⟨x, hx⟩ : ∃ x, x = r i - e := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, a = min x e := ⟨_, rfl⟩
    have h2 := h (fun j => if j = i then x - a else 0) (fun j => if j = i then a else 0)
      (by
        intro j
        by_cases hj : j = i
        · subst hj; simp only [if_true]; omega
        · simp [hj])
      (by rw [sum_single_if]; omega) (by rw [sum_single_if]; omega)
    simp only [sum_single_if] at h2
    have h3 : i ∈ Finset.univ.filter (fun j => r j - (if j = i then x - a else 0)
        - 2*(if j = i then a else 0) ≤ e - a) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_true]; omega
    have h4 := Finset.single_le_sum
      (f := fun j => 2*(e - a) + (z - (x - a)) + 1 - (r j - (if j = i then x - a else 0)
        - 2*(if j = i then a else 0))) (fun _ _ => Nat.zero_le _) h3
    have h5 := le_trans h4 h2
    simp only [if_true] at h5
    omega
  · obtain ⟨X, hX⟩ : ∃ X, X = S.sum (fun i => r i - e) := ⟨_, rfl⟩
    rw [← hX] at hc
    have hXz : X ≤ z := by omega
    have hXq : q / S.card < e+z+1-X := by omega
    have hsl : Finset.univ.sum (fun j : Fin m => if j ∈ S then r j - e else 0) = X := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, hX]
    have h2 := h (fun j => if j ∈ S then r j - e else 0) (fun _ => 0)
      (by
        intro j
        simp only [mul_zero, add_zero]
        split_ifs <;> omega)
      (by rw [hsl]; exact hXz) (by simp)
    simp only [hsl, Finset.sum_const_zero, Nat.sub_zero, mul_zero] at h2
    have h3 : S ⊆ Finset.univ.filter (fun j => r j - (if j ∈ S then r j - e else 0) ≤ e) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_pos hj]; omega
    have h4 := Finset.sum_le_sum_of_subset
      (f := fun j => 2*e + (z - X) + 1 - (r j - (if j ∈ S then r j - e else 0))) h3
    have h5 : S.sum (fun j => 2*e + (z - X) + 1 - (r j - (if j ∈ S then r j - e else 0)))
        = S.card * (e+z+1-X) := by
      rw [show S.card * (e+z+1-X) = S.sum (fun _ => e+z+1-X) by rw [Finset.sum_const, smul_eq_mul]]
      apply Finset.sum_congr rfl
      intro j hj
      have := hlow j
      rw [if_pos hj]; omega
    have h6 := le_trans (h5 ▸ h4) h2
    have h7 : e+z+1-X ≤ q / S.card := by
      rw [Nat.le_div_iff_mul_le hk, mul_comm]; exact h6
    omega

lemma suf (m e z q : Nat) (r : Fin m → Nat) (h : Cond m e z q r) : En m e z q r := by
  intro l v hlv hl hv
  obtain ⟨hlow, hS⟩ := h
  obtain ⟨V, hV⟩ : ∃ V, V = Finset.univ.sum v := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Finset.univ.sum l := ⟨_, rfl⟩
  rw [← hV, ← hL]
  rw [← hV] at hv
  rw [← hL] at hl
  obtain ⟨S, hSdef⟩ : ∃ S, S = Finset.univ.filter (fun i => r i - l i - 2*v i ≤ e - V) := ⟨_, rfl⟩
  rw [← hSdef]
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  have hk : 0 < S.card := Finset.card_pos.mpr hne
  have hT := hS S hne
  obtain ⟨X, hX⟩ : ∃ X, X = S.sum (fun i => r i - e) := ⟨_, rfl⟩
  rw [← hX] at hT
  have hmem : ∀ i ∈ S, (r i - e) + V ≤ l i + 2 * v i := by
    intro i hi
    rw [hSdef, Finset.mem_filter] at hi
    have := hlv i
    have := hlow i
    omega
  have hW : X + S.card * V ≤ L + 2*V := by
    have h1 := Finset.sum_le_sum hmem
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      ← hX, ← Finset.mul_sum] at h1
    have h2 : ∑ i ∈ S, l i ≤ L := hL ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have h3 : ∑ i ∈ S, v i ≤ V := hV ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    omega
  have htot : S.sum (fun i => 2*(e - V) + (z - L) + 1 - (r i - l i - 2*v i))
      + X + S.card * (2*V + L) ≤ S.card * (e+z+1) + (L + 2*V) := by
    have h1 : ∀ i ∈ S, (2*(e - V) + (z - L) + 1 - (r i - l i - 2*v i)) + (r i - e) + (2*V+L)
        ≤ (e+z+1) + (l i + 2 * v i) := by
      intro i hi
      rw [hSdef, Finset.mem_filter] at hi
      have := hlv i
      have := hlow i
      omega
    have h2 := Finset.sum_le_sum h1
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h2
    have h3 : ∑ i ∈ S, l i ≤ L := hL ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have h4 : ∑ i ∈ S, v i ≤ V := hV ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    rw [← hX] at h2
    simp only [mul_add, mul_one] at h2 ⊢
    omega
  obtain ⟨A, hA⟩ : ∃ A, A = S.sum (fun i => 2*(e - V) + (z - L) + 1 - (r i - l i - 2*v i)) :=
    ⟨_, rfl⟩
  rw [← hA] at htot ⊢
  unfold Th at hT
  split_ifs at hT with h1
  · rw [h1] at htot
    omega
  · have h2 : 2 ≤ S.card := by omega
    have h3 : 2 * V ≤ S.card * V := Nat.mul_le_mul_right V h2
    have hXL : X ≤ L := by omega
    have hXq : e+z+1-q/S.card ≤ X := by omega
    have hXW : X ≤ 2*V+L := by omega
    have h4 : e+z+1 ≤ X + q / S.card := by omega
    have h5 : S.card * (e+z+1) ≤ S.card * X + q := by
      have h6 := Nat.mul_le_mul_left S.card h4
      rw [mul_add S.card X] at h6
      have h7 := Nat.mul_div_le q S.card
      omega
    obtain ⟨j, hj⟩ : ∃ j, S.card = j + 1 := ⟨S.card - 1, by omega⟩
    have h8 : j * X ≤ j * (2*V+L) := Nat.mul_le_mul_left j hXW
    rw [hj] at htot h5
    simp only [add_mul, one_mul] at htot h5
    omega

def Dm (m e z q : Nat) : Nat :=
  (Finset.Icc 1 m).sup (fun k => Th e z q k + (m-k)*((Th e z q k+k-1)/k))

lemma ceil_mul (T k : Nat) (hk : 0 < k) : T ≤ k * ((T+k-1)/k) := by
  have h1 := Nat.div_add_mod (T+k-1) k
  have h2 := Nat.mod_lt (T+k-1) hk
  omega

lemma ceil_le (T k M : Nat) (hk : 0 < k) (h : T ≤ k * M) : (T+k-1)/k ≤ M := by
  have : (T+k-1)/k < M+1 := by
    rw [Nat.div_lt_iff_lt_mul hk, add_mul, one_mul, mul_comm]
    omega
  omega

lemma ceil_lt (T k : Nat) (hk : 0 < k) (hT : 0 < T) : k * ((T+k-1)/k) < T + k := by
  have h1 := Nat.div_add_mod (T+k-1) k
  omega

lemma lower_sum (m e z q : Nat) (x : Fin m → Nat)
    (h : ∀ S : Finset (Fin m), S.Nonempty → Th e z q S.card ≤ S.sum x) :
    Dm m e z q ≤ Finset.univ.sum x := by
  apply Finset.sup_le
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hne : (Finset.powersetCard k (Finset.univ : Finset (Fin m))).Nonempty := by
    apply Finset.powersetCard_nonempty.mpr
    simp [hk.2]
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ (fun S => S.sum x) hne
  rw [Finset.mem_powersetCard] at hS
  have hScard := hS.2
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S x hSne
  have hout : ∀ b ∈ Finset.univ \ S, x a ≤ x b := by
    intro b hb
    rw [Finset.mem_sdiff] at hb
    have hbS : b ∉ S.erase a := fun h' => hb.2 (Finset.mem_of_mem_erase h')
    have hmem : insert b (S.erase a) ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)) := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hbS, Finset.card_erase_of_mem ha]
      omega
    have h1 := hmin _ hmem
    rw [Finset.sum_insert hbS] at h1
    have h2 : x a + ∑ i ∈ S.erase a, x i = ∑ i ∈ S, x i := Finset.add_sum_erase S x ha
    change ∑ i ∈ S, x i ≤ x b + ∑ i ∈ S.erase a, x i at h1
    omega
  have hT : Th e z q S.card ≤ ∑ i ∈ S, x i := h S hSne
  rw [hScard] at hT
  have hup : ∑ i ∈ S, x i ≤ k * x a := by
    have := Finset.sum_le_card_nsmul S x (x a) hmax
    rwa [smul_eq_mul, hScard] at this
  have hc := ceil_le (Th e z q k) k (x a) (by omega) (le_trans hT hup)
  have hrest : (m - k) * x a ≤ ∑ i ∈ Finset.univ \ S, x i := by
    have := Finset.card_nsmul_le_sum (Finset.univ \ S) x (x a) hout
    rwa [smul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin, hScard] at this
  have hsplit : ∑ i ∈ Finset.univ \ S, x i + ∑ i ∈ S, x i = ∑ i, x i :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have h3 := Nat.mul_le_mul_left (m-k) hc
  change Th e z q k + (m-k)*((Th e z q k+k-1)/k) ≤ ∑ i, x i
  omega

def bal (m p : Nat) (i : Fin m) : Nat := p/m + (if i.val < p % m then 1 else 0)

lemma card_lt (m b : Nat) (hb : b ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.val < b)).card = b := by
  have : (Finset.univ.filter (fun i : Fin m => i.val < b)).card = (Finset.range b).card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      simpa using hi
    · intro i _ j _ h
      exact Fin.ext h
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨⟨j, by omega⟩, by simpa using hj, rfl⟩
  simpa using this

lemma bal_sum_set (m p : Nat) (S : Finset (Fin m)) :
    S.sum (bal m p) = S.card * (p/m) + (S.filter (fun i => i.val < p % m)).card := by
  unfold bal
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_filter]

lemma bal_total (m p : Nat) (hm : 0 < m) : Finset.univ.sum (bal m p) = p := by
  rw [bal_sum_set, card_lt m (p % m) (le_of_lt (Nat.mod_lt _ hm)), Finset.card_univ,
    Fintype.card_fin]
  exact Nat.div_add_mod p m

lemma bal_shift (m e n : Nat) (hm : 0 < m) (i : Fin m) : bal m (m*e+n) i = e + bal m n i := by
  unfold bal
  rw [Nat.mul_add_div hm, Nat.mul_add_mod]
  omega

lemma bal_cond (m e z q n : Nat) (hm : 0 < m) (hn : Dm m e z q ≤ n)
    (S : Finset (Fin m)) (hS : S.Nonempty) : Th e z q S.card ≤ S.sum (bal m n) := by
  have hk : 0 < S.card := Finset.card_pos.mpr hS
  have hkm : S.card ≤ m := by
    simpa using Finset.card_le_univ S
  have h1 : Th e z q S.card + (m - S.card)*((Th e z q S.card + S.card - 1)/S.card) ≤ n := by
    refine le_trans ?_ hn
    exact Finset.le_sup (f := fun k => Th e z q k + (m-k)*((Th e z q k+k-1)/k))
      (Finset.mem_Icc.mpr ⟨hk, hkm⟩)
  rw [bal_sum_set]
  have hb : n % m < m := Nat.mod_lt _ hm
  have hcount : S.card + n % m ≤ (S.filter (fun i => i.val < n % m)).card + m := by
    have h2 := Finset.card_filter_add_card_filter_not (s := S) (fun i : Fin m => i.val < n % m)
    have h3 : (S.filter (fun i => ¬ i.val < n % m)).card ≤
        (Finset.univ.filter (fun i : Fin m => ¬ i.val < n % m)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
    have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i : Fin m => i.val < n % m)
    rw [card_lt m (n % m) (le_of_lt hb), Finset.card_univ, Fintype.card_fin] at h4
    omega
  have hdm := Nat.div_add_mod n m
  obtain ⟨T, hT⟩ : ∃ T, T = Th e z q S.card := ⟨_, rfl⟩
  rw [← hT] at h1 ⊢
  rcases Nat.eq_zero_or_pos T with h0 | hTpos
  · omega
  have hc1 := ceil_mul T S.card hk
  have hc2 := ceil_lt T S.card hk hTpos
  obtain ⟨c, hc⟩ : ∃ c, c = (T + S.card - 1)/S.card := ⟨_, rfl⟩
  rw [← hc] at h1 hc1 hc2
  obtain ⟨a, ha⟩ : ∃ a, a = n/m := ⟨_, rfl⟩
  rw [← ha] at hdm ⊢
  obtain ⟨d, hd⟩ : ∃ d, m = S.card + d := ⟨m - S.card, by omega⟩
  have hd' : m - S.card = d := by omega
  rw [hd'] at h1
  by_cases hac : c ≤ a
  · have := Nat.mul_le_mul_left S.card hac
    omega
  have hmc : m * c = S.card * c + d * c := by rw [← add_mul, ← hd]
  have hac' : a + 1 = c := by
    by_contra hne
    have h5 : a + 2 ≤ c := by omega
    have h6 := Nat.mul_le_mul_left m h5
    rw [mul_add] at h6
    omega
  have h7 : m * c = m * a + m := by rw [← hac', mul_add, mul_one]
  have h8 : S.card * c = S.card * a + S.card := by rw [← hac', mul_add, mul_one]
  omega

lemma bal_good (m e z q p : Nat) (hm : 0 < m) (hp : m*e + Dm m e z q ≤ p) :
    Finset.univ.sum (bal m p) = p ∧ Cond m e z q (bal m p) := by
  refine ⟨bal_total m p hm, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, p = m*e + n := ⟨p - m*e, by omega⟩
  have hDn : Dm m e z q ≤ n := by omega
  refine ⟨?_, ?_⟩
  · intro i
    rw [hn, bal_shift m e n hm]
    omega
  · intro S hS
    have : S.sum (fun i => bal m p i - e) = S.sum (bal m n) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hn, bal_shift m e n hm]
      omega
    rw [this]
    exact bal_cond m e z q n hm hDn S hS

lemma sum_excess (m e : Nat) (r : Fin m → Nat) (h : ∀ i, e ≤ r i) :
    Finset.univ.sum r = m*e + Finset.univ.sum (fun i => r i - e) := by
  have h1 : Finset.univ.sum r = Finset.univ.sum (fun i => e + (r i - e)) :=
    Finset.sum_congr rfl (fun i _ => by have := h i; omega)
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

lemma cond_lower (m e z q : Nat) (r : Fin m → Nat) (h : Cond m e z q r) :
    m*e + Dm m e z q ≤ Finset.univ.sum r := by
  rw [sum_excess m e r h.1]
  exact Nat.add_le_add_left (lower_sum m e z q _ h.2) _

lemma Dm_small (m e z q : Nat) (hm : 0 < m) (hq : q ≤ e) : Dm m e z q = m * (e+z+1-q) := by
  have hT1 : Th e z q 1 = e+z+1-q := by simp [Th]
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hTk : Th e z q k ≤ e+z+1-q := by
      unfold Th
      split_ifs
      · exact le_refl _
      · omega
    have h1 : e+z+1-q ≤ k * (e+z+1-q) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 := ceil_le (Th e z q k) k (e+z+1-q) (by omega) (le_trans hTk h1)
    have h3 := ceil_mul (Th e z q k) k (by omega)
    obtain ⟨d, hd⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
    have hd' : m - k = d := by omega
    rw [hd', hd, add_mul]
    exact Nat.add_le_add (le_trans h3 (Nat.mul_le_mul_left k h2)) (Nat.mul_le_mul_left d h2)
  · have h1 : Th e z q 1 + (m-1)*((Th e z q 1+1-1)/1) ≤ Dm m e z q :=
      Finset.le_sup (f := fun k => Th e z q k + (m-k)*((Th e z q k+k-1)/k))
        (Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩)
    rw [Nat.div_one, Nat.add_sub_cancel, hT1] at h1
    obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    have hd' : m - 1 = d := by omega
    rw [hd'] at h1
    have h2 : m * (e+z+1-q) = d * (e+z+1-q) + (e+z+1-q) := by
      conv_lhs => rw [hd]
      rw [add_mul, one_mul]
    omega

end PEqualNP.Outside.L_lib_2071

theorem PEqualNP.Outside.L_lib_2071 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m e z q : Nat, 0 < m → q ≤ e+z+1 →
let I := Fin m
let enough := fun (r : I → Nat) (budget : Nat) =>
  ∀ l v : I → Nat, (∀ i, l i + 2*v i ≤ r i) →
  Finset.univ.sum l ≤ z → Finset.univ.sum v ≤ e →
  let E := e-Finset.univ.sum v
  let Z := z-Finset.univ.sum l
  let gap := fun i => r i-l i-2*v i
  Finset.univ.sum (fun i : I => if gap i ≤ E then 2*E+Z+1-gap i else 0) ≤ budget
let threshold := fun k : Nat =>
  if k = 1 then e+z+1-q else min (z+1) (e+z+1-q/k)
let P := m*e+(Finset.Icc 1 m).sup (fun k =>
  let T := threshold k
  T+(m-k)*((T+k-1)/k))
let balanced := fun (p : Nat) (i : I) => p/m+(if i.val < p % m then 1 else 0)
(∀ p : Nat, ((∃ r : I → Nat, Finset.univ.sum r = p ∧ enough r q) ↔ P ≤ p) ∧
  (P ≤ p → Finset.univ.sum (balanced p) = p ∧ enough (balanced p) q)) ∧
(q ≤ e → P = m*(2*e+z+1-q) ∧
  ∀ r : I → Nat, Finset.univ.sum r = P → enough r q → ∀ i, r i = 2*e+z+1-q) := by
  intro m e z q hm hq I enough threshold P balanced
  have hen : ∀ r : Fin m → Nat, enough r q ↔ PEqualNP.Outside.L_lib_2071.En m e z q r := by
    intro r
    apply forall_congr'
    intro l
    apply forall_congr'
    intro v
    refine imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr Iff.rfl ?_))
    dsimp only
    rw [Finset.sum_filter]
    apply iff_of_eq
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  have hth : threshold = PEqualNP.Outside.L_lib_2071.Th e z q := by
    funext k
    simp only [threshold, PEqualNP.Outside.L_lib_2071.Th]
    split_ifs <;> rfl
  have hP : P = m*e + PEqualNP.Outside.L_lib_2071.Dm m e z q := by
    simp only [P, hth]
    rfl
  have hbal : ∀ p, balanced p = PEqualNP.Outside.L_lib_2071.bal m p := by
    intro p
    funext i
    simp only [balanced, PEqualNP.Outside.L_lib_2071.bal]
    split_ifs <;> rfl
  have hgood : ∀ p, P ≤ p → Finset.univ.sum (balanced p) = p ∧ enough (balanced p) q := by
    intro p hp
    rw [hP] at hp
    have h := PEqualNP.Outside.L_lib_2071.bal_good m e z q p hm hp
    rw [hen, hbal]
    exact ⟨h.1, PEqualNP.Outside.L_lib_2071.suf m e z q _ h.2⟩
  refine ⟨fun p => ⟨⟨?_, fun hp => ⟨balanced p, hgood p hp⟩⟩, hgood p⟩, ?_⟩
  · rintro ⟨r, hr, h⟩
    have hc := PEqualNP.Outside.L_lib_2071.nec m e z q r hq ((hen r).mp h)
    have := PEqualNP.Outside.L_lib_2071.cond_lower m e z q r hc
    rw [hP, ← hr]
    exact this
  · intro hqe
    have hD := PEqualNP.Outside.L_lib_2071.Dm_small m e z q hm hqe
    have hval : e + (e+z+1-q) = 2*e+z+1-q := by omega
    have hPv : P = m*(2*e+z+1-q) := by
      rw [hP, hD, ← mul_add, hval]
    refine ⟨hPv, ?_⟩
    intro r hr h i
    have hc := PEqualNP.Outside.L_lib_2071.nec m e z q r hq ((hen r).mp h)
    have hge : ∀ j ∈ (Finset.univ : Finset (Fin m)), 2*e+z+1-q ≤ r j := by
      intro j _
      have h1 := hc.2 {j} (Finset.singleton_nonempty j)
      rw [Finset.card_singleton, Finset.sum_singleton] at h1
      have h2 : PEqualNP.Outside.L_lib_2071.Th e z q 1 = e+z+1-q := by
        simp [PEqualNP.Outside.L_lib_2071.Th]
      have h3 := hc.1 j
      omega
    have hsum : Finset.univ.sum (fun _ : Fin m => 2*e+z+1-q) = Finset.univ.sum r := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← hPv]
      exact hr.symm
    exact ((Finset.sum_eq_sum_iff_of_le hge).mp hsum i (Finset.mem_univ i)).symm
