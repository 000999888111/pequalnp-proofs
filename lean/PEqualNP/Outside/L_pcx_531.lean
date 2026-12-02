import Mathlib

namespace PEqualNP.Outside.L_pcx_531
open Finset

def PM {n : ℕ} (A : Finset (Fin n × Fin n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ A

lemma exists_perm_of_regular {n r : ℕ} (D : Finset (Fin n × Fin n)) (hr : 0 < r)
    (h : ∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ D := by
  classical
  let t : Fin n → Finset (Fin n) := fun i => (D.filter (fun u => u.1 = i)).image Prod.snd
  have hall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
    intro s
    have h1 : (D.filter (fun u => u.1 ∈ s)).card = r * s.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := s)]
      · rw [Finset.sum_congr rfl (g := fun _ => r)]
        · simp [mul_comm]
        · intro i hi
          rw [Finset.filter_filter]
          rw [← (h i).1]
          congr 1
          apply Finset.filter_congr
          intro x _
          constructor
          · exact fun h => h.2
          · intro h2; exact ⟨h2 ▸ hi, h2⟩
      · intro x hx; exact (Finset.mem_filter.mp hx).2
    have h2 : (D.filter (fun u => u.2 ∈ s.biUnion t)).card = r * (s.biUnion t).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := s.biUnion t)]
      · rw [Finset.sum_congr rfl (g := fun _ => r)]
        · simp [mul_comm]
        · intro i hi
          rw [Finset.filter_filter]
          rw [← (h i).2]
          congr 1
          apply Finset.filter_congr
          intro x _
          constructor
          · exact fun h => h.2
          · intro h2; exact ⟨h2 ▸ hi, h2⟩
      · intro x hx; exact (Finset.mem_filter.mp hx).2
    have h3 : D.filter (fun u => u.1 ∈ s) ⊆ D.filter (fun u => u.2 ∈ s.biUnion t) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨hu.1, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨u.1, hu.2, ?_⟩
      simp only [t, Finset.mem_image, Finset.mem_filter]
      exact ⟨u, ⟨hu.1, rfl⟩, rfl⟩
    have := Finset.card_le_card h3
    rw [h1, h2] at this
    exact Nat.le_of_mul_le_mul_left this hr
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hb : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  refine ⟨Equiv.ofBijective f hb, fun i => ?_⟩
  have := hmem i
  simp only [t, Finset.mem_image, Finset.mem_filter] at this
  obtain ⟨u, ⟨hu, h1⟩, h2⟩ := this
  have : u = (i, f i) := Prod.ext h1 h2
  simpa [this] using hu


lemma decomp {n : ℕ} : ∀ (r : ℕ) (D : Finset (Fin n × Fin n)),
    (∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r) →
    ∃ σ : Fin r → Equiv.Perm (Fin n), (∀ k i, (i, σ k i) ∈ D) ∧
      (∀ k k' i, σ k i = σ k' i → k = k') ∧ (∀ e ∈ D, ∃ k, e.2 = σ k e.1) := by
  classical
  intro r
  induction r with
  | zero =>
    intro D h
    refine ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, ?_⟩
    intro e he
    exfalso
    have h1 := (h e.1).1
    have : e ∈ D.filter (fun u => u.1 = e.1) := by simp [he]
    have := Finset.card_pos.mpr ⟨e, this⟩
    omega
  | succ r ih =>
    intro D h
    obtain ⟨p, hp⟩ := exists_perm_of_regular D (Nat.succ_pos r) h
    let D' := D.filter (fun e => e.2 ≠ p e.1)
    have hD' : ∀ i : Fin n, (D'.filter (fun u => u.1 = i)).card = r ∧
        (D'.filter (fun u => u.2 = i)).card = r := by
      intro i
      constructor
      · have : D'.filter (fun u => u.1 = i) = (D.filter (fun u => u.1 = i)).erase (i, p i) := by
          ext u
          simp only [D', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨?_, h1, h3⟩
            intro heq; apply h2; rw [heq]
          · rintro ⟨h1, h2, h3⟩
            refine ⟨⟨h2, ?_⟩, h3⟩
            intro heq; apply h1; apply Prod.ext
            · exact h3
            · rw [heq, h3]
        rw [this, Finset.card_erase_of_mem (by simp [hp i]), (h i).1]; rfl
      · have : D'.filter (fun u => u.2 = i) = (D.filter (fun u => u.2 = i)).erase (p.symm i, i) := by
          ext u
          simp only [D', Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨?_, h1, h3⟩
            intro heq; apply h2; subst heq; simp
          · rintro ⟨h1, h2, h3⟩
            refine ⟨⟨h2, ?_⟩, h3⟩
            intro heq; apply h1; apply Prod.ext
            · show u.1 = p.symm i
              rw [Equiv.eq_symm_apply, ← heq, h3]
            · exact h3
        rw [this, Finset.card_erase_of_mem (by simpa using hp (p.symm i)), (h i).2]; rfl
    obtain ⟨σ, hσ1, hσ2, hσ3⟩ := ih D' hD'
    refine ⟨Fin.cons p σ, ?_, ?_, ?_⟩
    · intro k i
      refine Fin.cases ?_ (fun k' => ?_) k
      · simpa using hp i
      · simpa using (Finset.mem_filter.mp (hσ1 k' i)).1
    · intro k k' i hk
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ k' with rfl | ⟨j', rfl⟩
      · rfl
      · simp at hk
        exact absurd hk.symm (Finset.mem_filter.mp (hσ1 j' i)).2
      · simp at hk
        exact absurd hk (Finset.mem_filter.mp (hσ1 j i)).2
      · simp at hk
        rw [hσ2 j j' i hk]
    · intro e he
      by_cases hc : e.2 = p e.1
      · exact ⟨0, by simpa using hc⟩
      · obtain ⟨k, hk⟩ := hσ3 e (Finset.mem_filter.mpr ⟨he, hc⟩)
        exact ⟨k.succ, by simpa using hk⟩

def Q {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => (e.1 ∈ T ∧ e.2 = σ e.1) ∨ (e.1 ∉ T ∧ σ.symm e.2 ∉ T))

lemma mem_Q {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (e : Fin n × Fin n) :
    e ∈ Q σ T ↔ (e.1 ∈ T ∧ e.2 = σ e.1) ∨ (e.1 ∉ T ∧ σ.symm e.2 ∉ T) := by
  simp [Q]

lemma Q1 {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) : PM (Q σ T) := by
  refine ⟨σ, fun i => ?_⟩
  rw [mem_Q]
  by_cases hi : i ∈ T
  · exact Or.inl ⟨hi, rfl⟩
  · exact Or.inr ⟨hi, by simpa using hi⟩

lemma Q2 {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (i : Fin n) (hi : i ∈ T) :
    ¬ PM (Q σ T \ {(i, σ i)}) := by
  rintro ⟨p, hp⟩
  have h := hp i
  rw [Finset.mem_sdiff, mem_Q] at h
  rcases h with ⟨h1 | h1, h2⟩
  · apply h2
    simpa using h1.2
  · exact h1.1 hi

lemma Q3 {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (i x : Fin n) (hi : i ∉ T)
    (hx : x ∉ T) (hxi : x ≠ i) : PM (Q σ T \ {(i, σ i)}) := by
  refine ⟨σ * Equiv.swap i x, fun j => ?_⟩
  rw [Finset.mem_sdiff, mem_Q]
  have hsw : Equiv.swap i x j ∉ T ∨ j ∈ T := by
    by_cases hj : j ∈ T
    · exact Or.inr hj
    · left
      by_cases h1 : j = i
      · subst h1; simpa using hx
      · by_cases h2 : j = x
        · subst h2; simpa using hi
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hj
  refine ⟨?_, ?_⟩
  · by_cases hj : j ∈ T
    · left
      have h1 : j ≠ i := fun h => hi (h ▸ hj)
      have h2 : j ≠ x := fun h => hx (h ▸ hj)
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hj]
    · right
      refine ⟨hj, ?_⟩
      simpa using hsw.resolve_right hj
  · intro hh
    simp only [Finset.mem_singleton, Prod.mk.injEq] at hh
    obtain ⟨h1, h2⟩ := hh
    subst h1
    simp at h2
    exact hxi h2

lemma Q5 {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) (e : Fin n × Fin n)
    (he : e ∉ Q σ T) : PM (Q σ T \ {e}) := by
  have : Q σ T \ {e} = Q σ T := by
    ext u; simp only [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, fun h' => he (h' ▸ h)⟩
  rw [this]; exact Q1 σ T

lemma two_zero {n : ℕ} (h4 : 4 ≤ n) (b : ℕ) :
    ∃ u v : Fin n, u ≠ v ∧ ¬ (u.val + 1).testBit b ∧ ¬ (v.val + 1).testBit b := by
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b
    · exact ⟨⟨1, by omega⟩, ⟨3, by omega⟩, by simp [Fin.ext_iff], (by show ¬ (1 + 1 : ℕ).testBit 0 = true; decide), (by show ¬ (3 + 1 : ℕ).testBit 0 = true; decide)⟩
    · exact ⟨⟨0, by omega⟩, ⟨3, by omega⟩, by simp [Fin.ext_iff], (by show ¬ (0 + 1 : ℕ).testBit 1 = true; decide), (by show ¬ (3 + 1 : ℕ).testBit 1 = true; decide)⟩
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩
    · have : (0 + 1 : ℕ) < 2 ^ b := by
        calc (0 + 1 : ℕ) < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
      simpa using Nat.testBit_lt_two_pow this
    · have : (1 + 1 : ℕ) < 2 ^ b := by
        calc (1 + 1 : ℕ) < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
      simpa using Nat.testBit_lt_two_pow this

def sg {n r : ℕ} (hr : 0 < r) (σ : Fin r → Equiv.Perm (Fin n)) (k : ℕ) : Equiv.Perm (Fin n) :=
  σ ⟨min k (r - 1), by omega⟩

lemma sg_of_lt {n r : ℕ} (hr : 0 < r) (σ : Fin r → Equiv.Perm (Fin n)) (k : ℕ) (hk : k < r) :
    sg hr σ k = σ ⟨k, hk⟩ := by
  unfold sg
  congr 1
  apply Fin.ext
  simp only
  omega

def Tb (n b : ℕ) : Finset (Fin n) := Finset.univ.filter (fun a => (a.val + 1).testBit b)

noncomputable def kstar (r : ℕ) (h : List Bool) : ℕ := by
  classical
  exact if hk : ∃ j, j < r - 1 ∧ h.getD j true = false then Nat.find hk else r - 1

noncomputable def askU {n r : ℕ} (hr : 0 < r) (σ : Fin r → Equiv.Perm (Fin n)) (L : ℕ)
    (i : ℕ) (h : List Bool) : Finset (Fin n × Fin n) :=
  if i < r - 1 then Q (sg hr σ i) Finset.univ
  else if i < r - 1 + (L + 1) then Q (sg hr σ (kstar r h)) (Tb n (i - (r - 1)))
  else ∅

def Rep {n r : ℕ} (hr : 0 < r) (σ : Fin r → Equiv.Perm (Fin n)) (X : Finset (Fin n × Fin n))
    (k c : ℕ) : Prop :=
  (c = 0 ∧ X = ∅ ∧ k = r - 1) ∨
    (∃ a : Fin n, c = a.val + 1 ∧ k ≤ r - 1 ∧ X = {(a, sg hr σ k a)})

lemma rep_exists {n r : ℕ} (hr : 0 < r) (σ : Fin r → Equiv.Perm (Fin n))
    (D : Finset (Fin n × Fin n)) (hcov : ∀ e ∈ D, ∃ k, e.2 = σ k e.1)
    (X : Finset (Fin n × Fin n)) (hX : X ⊆ D) (hc : X.card ≤ 1) :
    ∃ k c, Rep hr σ X k c ∧ c ≤ n := by
  rcases Finset.eq_empty_or_nonempty X with h0 | h1
  · exact ⟨r - 1, 0, Or.inl ⟨rfl, h0, rfl⟩, Nat.zero_le _⟩
  · have hcard : X.card = 1 := by
      have := Finset.card_pos.mpr h1; omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
    have heD : e ∈ D := hX (by rw [he]; simp)
    obtain ⟨k, hk⟩ := hcov e heD
    refine ⟨k.val, e.1.val + 1, Or.inr ⟨e.1, rfl, by omega, ?_⟩, by have := e.1.isLt; omega⟩
    rw [he, sg_of_lt hr σ k.val k.isLt]
    simp [← hk]

lemma A1 {n r : ℕ} (hr : 0 < r) (σ : Fin r → Equiv.Perm (Fin n))
    (hinj : ∀ k k' i, σ k i = σ k' i → k = k')
    (X : Finset (Fin n × Fin n)) (k c : ℕ) (hrep : Rep hr σ X k c) (j : ℕ) (hj : j < r - 1) :
    PM (Q (sg hr σ j) Finset.univ \ X) ↔ j ≠ k := by
  rcases hrep with ⟨_, rfl, rfl⟩ | ⟨a, _, hk, rfl⟩
  · simp only [Finset.sdiff_empty]
    exact ⟨fun _ => by omega, fun _ => Q1 _ _⟩
  · by_cases hjk : j = k
    · subst hjk
      simp only [ne_eq, not_true_eq_false, iff_false]
      exact Q2 _ _ a (Finset.mem_univ a)
    · simp only [ne_eq, hjk, not_false_eq_true, iff_true]
      apply Q5
      rw [mem_Q]
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · simp only at h2
        rw [sg_of_lt hr σ k (by omega), sg_of_lt hr σ j (by omega)] at h2
        have := hinj _ _ _ h2.symm
        apply hjk
        have := congrArg Fin.val this
        simpa using this
      · exact h1 (Finset.mem_univ _)

lemma A2 {n r : ℕ} (h4 : 4 ≤ n) (hr : 0 < r) (σ : Fin r → Equiv.Perm (Fin n))
    (X : Finset (Fin n × Fin n)) (k c : ℕ) (hrep : Rep hr σ X k c) (b : ℕ) :
    PM (Q (sg hr σ k) (Tb n b) \ X) ↔ ¬ c.testBit b := by
  rcases hrep with ⟨rfl, rfl, _⟩ | ⟨a, rfl, hk, rfl⟩
  · simp only [Finset.sdiff_empty]
    exact ⟨fun _ => by simp, fun _ => Q1 _ _⟩
  · by_cases hb : (a.val + 1).testBit b
    · have : a ∈ Tb n b := by simp [Tb, hb]
      simp only [hb, not_true_eq_false, iff_false]
      exact Q2 _ _ a this
    · refine ⟨fun _ => by simp [hb], fun _ => ?_⟩
      have ha : a ∉ Tb n b := by simp [Tb, hb]
      obtain ⟨u, v, huv, hu, hv⟩ := two_zero h4 b
      have hu' : u ∉ Tb n b := by simp [Tb, hu]
      have hv' : v ∉ Tb n b := by simp [Tb, hv]
      by_cases hau : a = u
      · exact Q3 _ _ a v ha hv' (fun h => huv (by rw [← hau, h]))
      · exact Q3 _ _ a u ha hu' (fun h => hau h.symm)
def ConsU {n r : ℕ} (hr : 0 < r) (σ : Fin r → Equiv.Perm (Fin n)) (L m : ℕ)
    (X : Finset (Fin n × Fin n)) (y : Fin m → Bool) : Prop :=
  ∀ i : Fin m, y i = true ↔
    PM (askU hr σ L i.val (if i.val < r - 1 then [] else (List.ofFn y).take (r - 1)) \ X)

lemma getD_take_ofFn {m : ℕ} (y : Fin m → Bool) (q j : ℕ) (hj : j < q) (hq : q ≤ m) :
    ((List.ofFn y).take q).getD j true = y ⟨j, by omega⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_ofFn]
  simp [hj, show j < m by omega]

lemma kstar_eq (r : ℕ) (h : List Bool) (k : ℕ) (hk : k ≤ r - 1)
    (H : ∀ j, j < r - 1 → (h.getD j true = false ↔ j = k)) : kstar r h = k := by
  classical
  unfold kstar
  split_ifs with hex
  · have := Nat.find_spec hex
    exact (H _ this.1).mp this.2
  · by_contra hne
    apply hex
    by_cases hlt : k < r - 1
    · exact ⟨k, hlt, (H k hlt).mpr rfl⟩
    · omega

lemma A3 {n r : ℕ} (h4 : 4 ≤ n) (hr : 0 < r) (σ : Fin r → Equiv.Perm (Fin n))
    (hinj : ∀ k k' i, σ k i = σ k' i → k = k') (L m : ℕ) (hm : r ≤ m)
    (X : Finset (Fin n × Fin n)) (y : Fin m → Bool) (hcons : ConsU hr σ L m X y)
    (k c : ℕ) (hrep : Rep hr σ X k c) :
    kstar r ((List.ofFn y).take (r - 1)) = k := by
  have hk : k ≤ r - 1 := by
    rcases hrep with ⟨_, _, h⟩ | ⟨a, _, h, _⟩ <;> omega
  apply kstar_eq r _ k hk
  intro j hj
  rw [getD_take_ofFn y (r - 1) j hj (by omega)]
  have h1 := hcons ⟨j, by omega⟩
  have h2 := A1 hr σ hinj X k c hrep j hj
  simp only [askU, if_pos hj] at h1
  rw [Bool.eq_false_iff, ne_eq, h1, h2]
  simp

lemma Inj {n r : ℕ} (h4 : 4 ≤ n) (hr : 0 < r) (σ : Fin r → Equiv.Perm (Fin n))
    (hinj : ∀ k k' i, σ k i = σ k' i → k = k') (L m : ℕ) (hL : n < 2 ^ (L + 1))
    (hm : r + L ≤ m)
    (X X' : Finset (Fin n × Fin n)) (k c k' c' : ℕ) (hrep : Rep hr σ X k c) (hc : c ≤ n)
    (hrep' : Rep hr σ X' k' c') (hc' : c' ≤ n) (y : Fin m → Bool)
    (hcons : ConsU hr σ L m X y) (hcons' : ConsU hr σ L m X' y) : X = X' := by
  have e1 := A3 h4 hr σ hinj L m (by omega) X y hcons k c hrep
  have e2 := A3 h4 hr σ hinj L m (by omega) X' y hcons' k' c' hrep'
  have hkk : k = k' := by rw [← e1, ← e2]
  subst hkk
  have hbits : ∀ b, c.testBit b = c'.testBit b := by
    intro b
    by_cases hb : b < L + 1
    · have hi : r - 1 + b < m := by omega
      have h1 := hcons ⟨r - 1 + b, hi⟩
      have h2 := hcons' ⟨r - 1 + b, hi⟩
      have hn1 : ¬ (r - 1 + b < r - 1) := by omega
      have hn2 : r - 1 + b < r - 1 + (L + 1) := by omega
      simp only [askU, if_neg hn1, if_pos hn2, e1, Nat.add_sub_cancel_left] at h1 h2
      rw [A2 h4 hr σ X k c hrep b] at h1
      rw [A2 h4 hr σ X' k c' hrep' b] at h2
      have : (¬ c.testBit b = true) ↔ (¬ c'.testBit b = true) := by rw [← h1, ← h2]
      simpa using this
    · have hp : 2 ^ (L + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have hcc : c = c' := Nat.eq_of_testBit_eq hbits
  subst hcc
  rcases hrep with ⟨h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩ <;>
    rcases hrep' with ⟨h1', h2', h3'⟩ | ⟨a', h1', h2', h3'⟩
  · rw [h2, h2']
  · omega
  · omega
  · have : a = a' := Fin.ext (by omega)
    rw [h3, h3', this]

lemma upper {n r m : ℕ} (D : Finset (Fin n × Fin n)) (h4 : 4 ≤ n) (hr : 0 < r)
    (hreg : ∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r) (hm : r + Nat.log2 n ≤ m) :
    ∃ (ask : ℕ → List Bool → Finset (Fin n × Fin n)) (decode : List Bool → Finset (Fin n × Fin n)),
      ∀ X ⊆ D, X.card ≤ 1 → ∀ y : Fin m → Bool,
        (∀ i : Fin m, y i = true ↔
          PM (ask i.val (if i.val < r - 1 then [] else (List.ofFn y).take (r - 1)) \ X)) →
        decode (List.ofFn y) = X := by
  classical
  obtain ⟨σ, -, hinj, hcov⟩ := decomp r D hreg
  have hL : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  let P : List Bool → Prop := fun w => ∃ X, X ⊆ D ∧ X.card ≤ 1 ∧
    ∃ y : Fin m → Bool, w = List.ofFn y ∧ ConsU hr σ (Nat.log2 n) m X y
  refine ⟨askU hr σ (Nat.log2 n), fun w => if h : P w then Classical.choose h else ∅, ?_⟩
  intro X hX hc y hy
  have hP : P (List.ofFn y) := ⟨X, hX, hc, y, rfl, hy⟩
  simp only [hP, dite_true]
  obtain ⟨hX1, hc1, y1, hy1, hcons1⟩ := Classical.choose_spec hP
  have hyy : y1 = y := List.ofFn_injective hy1.symm
  subst hyy
  obtain ⟨k, c, hrep, hcn⟩ := rep_exists hr σ D hcov X hX hc
  obtain ⟨k1, c1, hrep1, hcn1⟩ := rep_exists hr σ D hcov _ hX1 hc1
  exact Inj h4 hr σ hinj (Nat.log2 n) m hL hm _ X k1 c1 k c hrep1 hcn1 hrep hcn y1 hcons1 hy

open Classical in
noncomputable def yf {n : ℕ} (ask : ℕ → List Bool → Finset (Fin n × Fin n))
    (X : Finset (Fin n × Fin n)) : ℕ → List Bool → Bool :=
  fun i h => decide (PM (ask i h \ X))

noncomputable def ff {n : ℕ} (ask : ℕ → List Bool → Finset (Fin n × Fin n))
    (X : Finset (Fin n × Fin n)) : ℕ → List Bool
  | 0 => []
  | i + 1 => ff ask X i ++ [yf ask X i (ff ask X i)]

lemma ff_len {n : ℕ} (ask : ℕ → List Bool → Finset (Fin n × Fin n))
    (X : Finset (Fin n × Fin n)) (i : ℕ) : (ff ask X i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [ff, ih]

lemma ff_take {n : ℕ} (ask : ℕ → List Bool → Finset (Fin n × Fin n))
    (X : Finset (Fin n × Fin n)) (i j : ℕ) (h : i ≤ j) : (ff ask X j).take i = ff ask X i := by
  induction j, h using Nat.le_induction with
  | base => exact List.take_of_length_le (by rw [ff_len])
  | succ j hij ih =>
    rw [ff, List.take_append_of_le_length (by rw [ff_len]; omega), ih]

lemma ff_ofFn {n : ℕ} (ask : ℕ → List Bool → Finset (Fin n × Fin n))
    (X : Finset (Fin n × Fin n)) (i : ℕ) :
    ff ask X i = List.ofFn (fun j : Fin i => yf ask X j.val (ff ask X j.val)) := by
  induction i with
  | zero => simp [ff]
  | succ i ih =>
    rw [ff, List.ofFn_succ', ← List.concat_eq_append]
    congr 1

lemma ff_succ_take {n : ℕ} (ask : ℕ → List Bool → Finset (Fin n × Fin n))
    (X : Finset (Fin n × Fin n)) (m : ℕ) (i : ℕ) (hi : i ≤ m) :
    (List.ofFn (fun j : Fin m => yf ask X j.val (ff ask X j.val))).take i = ff ask X i := by
  rw [← ff_ofFn, ff_take _ _ _ _ hi]

lemma hyp' {n r m : ℕ} (D : Finset (Fin n × Fin n))
    (ask : ℕ → List Bool → Finset (Fin n × Fin n))
    (decode : List Bool → Finset (Fin n × Fin n))
    (H : ∀ X ⊆ D, X.card ≤ 1 → ∀ y : Fin m → Bool,
      (∀ i : Fin m, y i = true ↔ PM (ask i.val ((List.ofFn y).take i.val) \ X)) →
      decode (List.ofFn y) = X) :
    ∀ X ⊆ D, X.card ≤ 1 → decode (ff ask X m) = X := by
  intro X hX hc
  have := H X hX hc (fun j : Fin m => yf ask X j.val (ff ask X j.val)) ?_
  · rw [← ff_ofFn] at this; exact this
  · intro i
    rw [ff_succ_take ask X m i.val i.isLt.le]
    simp [yf]
lemma info {n m : ℕ} (D : Finset (Fin n × Fin n))
    (ask : ℕ → List Bool → Finset (Fin n × Fin n))
    (decode : List Bool → Finset (Fin n × Fin n))
    (hd : ∀ X ⊆ D, X.card ≤ 1 → decode (ff ask X m) = X) :
    ∀ j i (u : List Bool), i + j = m →
      (D.filter (fun e => ff ask {e} i = u)).card ≤ 2 ^ j := by
  classical
  intro j
  induction j with
  | zero =>
    intro i u hij
    have : i = m := by omega
    subst this
    simp only [pow_zero]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have h1 := hd {a} (by simpa using ha.1) (by simp)
    have h2 := hd {b} (by simpa using hb.1) (by simp)
    rw [ha.2, ← hb.2] at h1
    rw [h2] at h1
    exact (Finset.singleton_inj.mp h1).symm
  | succ j ih =>
    intro i u hij
    have hsub : D.filter (fun e => ff ask {e} i = u) ⊆
        D.filter (fun e => ff ask {e} (i + 1) = u ++ [true]) ∪
        D.filter (fun e => ff ask {e} (i + 1) = u ++ [false]) := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rw [ff, he.2]
      cases yf ask {e} i u <;> simp [he.1]
    have h1 := ih (i + 1) (u ++ [true]) (by omega)
    have h2 := ih (i + 1) (u ++ [false]) (by omega)
    have := Finset.card_le_card hsub
    have := Finset.card_union_le (D.filter (fun e => ff ask {e} (i + 1) = u ++ [true]))
      (D.filter (fun e => ff ask {e} (i + 1) = u ++ [false]))
    rw [pow_succ]
    omega
def Fb (n j : ℕ) : ℕ := ∑ t ∈ Finset.range j, min n (2 ^ t)

open Classical in
lemma forced_card {n : ℕ} (A : Finset (Fin n × Fin n)) :
    (Finset.univ.filter (fun e : Fin n × Fin n => ¬ (PM (A \ {e}) ↔ PM (A \ ∅)))).card ≤ n := by
  classical
  by_cases hA : PM A
  · obtain ⟨p, hp⟩ := hA
    have hsub : Finset.univ.filter (fun e : Fin n × Fin n => ¬ (PM (A \ {e}) ↔ PM (A \ ∅))) ⊆
        Finset.univ.image (fun i => (i, p i)) := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_image]
      by_contra hne
      apply he.2
      simp only [Finset.sdiff_empty]
      refine ⟨fun _ => ⟨p, hp⟩, fun _ => ⟨p, fun i => ?_⟩⟩
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      refine ⟨hp i, fun h => hne ⟨i, Finset.mem_univ _, h⟩⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  · have : Finset.univ.filter (fun e : Fin n × Fin n => ¬ (PM (A \ {e}) ↔ PM (A \ ∅))) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e _ h
      apply h
      simp only [Finset.sdiff_empty]
      refine ⟨fun ⟨p, hp⟩ => ⟨p, fun i => (Finset.mem_sdiff.mp (hp i)).1⟩, fun h' => absurd h' hA⟩
    rw [this]; simp

lemma cnt {n m : ℕ} (D : Finset (Fin n × Fin n))
    (ask : ℕ → List Bool → Finset (Fin n × Fin n))
    (decode : List Bool → Finset (Fin n × Fin n))
    (hd : ∀ X ⊆ D, X.card ≤ 1 → decode (ff ask X m) = X) :
    ∀ j i, i + j = m →
      (D.filter (fun e => ff ask {e} i = ff ask ∅ i)).card ≤ Fb n j := by
  classical
  intro j
  induction j with
  | zero =>
    intro i hij
    have : i = m := by omega
    subst this
    have : D.filter (fun e => ff ask {e} i = ff ask ∅ i) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro e he h
      have h1 := hd {e} (by simpa using he) (by simp)
      have h2 := hd ∅ (Finset.empty_subset _) (by simp)
      rw [h, h2] at h1
      exact Finset.notMem_empty e (by rw [h1]; simp)
    rw [this]; simp
  | succ j ih =>
    intro i hij
    let b0 := yf ask ∅ i (ff ask ∅ i)
    let A0 := ask i (ff ask ∅ i)
    have hsub : D.filter (fun e => ff ask {e} i = ff ask ∅ i) ⊆
        D.filter (fun e => ff ask {e} (i + 1) = ff ask ∅ (i + 1)) ∪
        D.filter (fun e => ff ask {e} i = ff ask ∅ i ∧
          ff ask {e} (i + 1) ≠ ff ask ∅ (i + 1)) := by
      intro e he
      simp only [Finset.mem_union, Finset.mem_filter] at he ⊢
      by_cases h : ff ask {e} (i + 1) = ff ask ∅ (i + 1)
      · exact Or.inl ⟨he.1, h⟩
      · exact Or.inr ⟨he.1, he.2, h⟩
    have hA := ih (i + 1) (by omega)
    have hB1 : (D.filter (fun e => ff ask {e} i = ff ask ∅ i ∧
          ff ask {e} (i + 1) ≠ ff ask ∅ (i + 1))).card ≤ 2 ^ j := by
      have hsub2 : D.filter (fun e => ff ask {e} i = ff ask ∅ i ∧
          ff ask {e} (i + 1) ≠ ff ask ∅ (i + 1)) ⊆
          D.filter (fun e => ff ask {e} (i + 1) = ff ask ∅ i ++ [!b0]) := by
        intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨he.1, ?_⟩
        obtain ⟨_, h1, h2⟩ := he
        have e1 : ff ask {e} (i + 1) = ff ask ∅ i ++ [yf ask {e} i (ff ask ∅ i)] := by
          rw [ff, h1]
        have e2 : ff ask ∅ (i + 1) = ff ask ∅ i ++ [b0] := rfl
        rw [e1]
        rw [e1, e2] at h2
        have h3 : yf ask {e} i (ff ask ∅ i) ≠ b0 := fun h => h2 (by rw [h])
        have h4 := (by decide : ∀ a b : Bool, a ≠ b → a = !b) _ _ h3
        rw [h4]
      exact (Finset.card_le_card hsub2).trans (info D ask decode hd j (i + 1) _ (by omega))
    have hB2 : (D.filter (fun e => ff ask {e} i = ff ask ∅ i ∧
          ff ask {e} (i + 1) ≠ ff ask ∅ (i + 1))).card ≤ n := by
      have hsub3 : D.filter (fun e => ff ask {e} i = ff ask ∅ i ∧
          ff ask {e} (i + 1) ≠ ff ask ∅ (i + 1)) ⊆
          Finset.univ.filter (fun e : Fin n × Fin n => ¬ (PM (A0 \ {e}) ↔ PM (A0 \ ∅))) := by
        intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨Finset.mem_univ _, fun hiff => he.2.2 ?_⟩
        rw [ff, ff, he.2.1]
        have : yf ask {e} i (ff ask ∅ i) = yf ask ∅ i (ff ask ∅ i) := by
          simp only [yf]
          have : decide (PM (A0 \ {e})) = decide (PM (A0 \ ∅)) := by
            simp [hiff]
          exact this
        rw [this]
      exact (Finset.card_le_card hsub3).trans (forced_card A0)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (D.filter (fun e => ff ask {e} (i + 1) = ff ask ∅ (i + 1)))
      (D.filter (fun e => ff ask {e} i = ff ask ∅ i ∧
          ff ask {e} (i + 1) ≠ ff ask ∅ (i + 1)))
    have h3 : Fb n (j + 1) = Fb n j + min n (2 ^ j) := by simp [Fb, Finset.sum_range_succ]
    rw [h3]
    have : min n (2 ^ j) ≥ _ := le_min hB2 hB1
    omega
lemma Fb_lt {n r m : ℕ} (hn : 1 ≤ n) (hr : 0 < r) (hm : m < r + Nat.log2 n) :
    Fb n m < r * n := by
  have hL : 2 ^ (Nat.log2 n) ≤ n := Nat.log2_self_le (by omega)
  have hsucc : ∀ t, Fb n t + 1 ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => simp [Fb]
    | succ t ih =>
      have : Fb n (t + 1) = Fb n t + min n (2 ^ t) := by simp [Fb, Finset.sum_range_succ]
      have h2 := min_le_right n (2 ^ t)
      rw [this, pow_succ]
      omega
  have hadd : ∀ s, Fb n (Nat.log2 n + s) ≤ Fb n (Nat.log2 n) + n * s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have : Fb n (Nat.log2 n + (s + 1)) = Fb n (Nat.log2 n + s) + min n (2 ^ (Nat.log2 n + s)) := by
        rw [← add_assoc]; simp [Fb, Finset.sum_range_succ]
      have h2 := min_le_left n (2 ^ (Nat.log2 n + s))
      rw [this, Nat.mul_succ]
      omega
  rcases le_or_gt m (Nat.log2 n) with h | h
  · have h1 := hsucc m
    have h2 : 2 ^ m ≤ 2 ^ (Nat.log2 n) := Nat.pow_le_pow_right (by norm_num) h
    have h3 : n ≤ r * n := Nat.le_mul_of_pos_left n hr
    omega
  · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt h
    have h1 := hadd (s + 1)
    have h2 := hsucc (Nat.log2 n)
    have h3 : n * (s + 1 + 1) ≤ n * r := Nat.mul_le_mul_left n (by omega)
    have h5 : n * (s + 1 + 1) = n * (s + 1) + n := Nat.mul_succ _ _
    have h4 : Nat.log2 n + (s + 1) = m := by omega
    rw [h4] at h1
    rw [mul_comm r n]
    omega

lemma lower {n r m : ℕ} (D : Finset (Fin n × Fin n)) (hn : 1 ≤ n) (hr : 0 < r)
    (hreg : ∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r)
    (ask : ℕ → List Bool → Finset (Fin n × Fin n))
    (decode : List Bool → Finset (Fin n × Fin n))
    (H : ∀ X ⊆ D, X.card ≤ 1 → ∀ y : Fin m → Bool,
      (∀ i : Fin m, y i = true ↔ PM (ask i.val ((List.ofFn y).take i.val) \ X)) →
      decode (List.ofFn y) = X) : r + Nat.log2 n ≤ m := by
  classical
  by_contra hcon
  have hm : m < r + Nat.log2 n := by omega
  have hd := hyp' (r := r) D ask decode H
  have hc := cnt D ask decode hd m 0 (by omega)
  have h0 : D.filter (fun e => ff ask {e} 0 = ff ask ∅ 0) = D := by
    apply Finset.filter_true_of_mem
    intro e _; rfl
  rw [h0] at hc
  have hcard : D.card = r * n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)]
    rw [Finset.sum_congr rfl (g := fun _ => r) (fun i _ => (hreg i).1)]
    simp [mul_comm]
  have := Fb_lt (n := n) hn hr hm
  omega

end PEqualNP.Outside.L_pcx_531

namespace PEqualNP.Outside.L_pcx_531
lemma bool_decide (b : Bool) (P : Prop) [Decidable P] : b = decide P ↔ (b = true ↔ P) := by
  cases b <;> simp

lemma hist_eq (r i : ℕ) (w : List Bool) :
    (if i < r - 1 then ([] : List Bool) else (w.take i).take (r - 1)) =
      (if i < r - 1 then [] else w.take (r - 1)) := by
  by_cases hi : i < r - 1
  · simp [hi]
  · simp only [hi, if_false]
    rw [List.take_take]
    congr 1
    omega
end PEqualNP.Outside.L_pcx_531

open PEqualNP.Outside.L_pcx_531

theorem PEqualNP.Outside.L_pcx_531 :
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  ∀ (n r m : Nat) (D : Finset (Fin n × Fin n)) (twoBatches : Bool),
    4 ≤ n → 0 < r →
    (∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
                  (D.filter (fun u => u.2 = i)).card = r) →
    let E := Fin n × Fin n
    let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
    let recover : Prop :=
      ∃ (ask : Nat → List Bool → Finset E) (decode : List Bool → Finset E),
        ∀ X ⊆ D, X.card ≤ 1 → ∀ y : Fin m → Bool,
          let w := List.ofFn y
          (∀ i : Fin m,
            let history := if twoBatches then
              (if i.val < r-1 then [] else w.take (r-1)) else w.take i.val
            y i = decide (pm (ask i.val history \ X))) → decode w = X
    recover ↔ r + Nat.log2 n ≤ m := by
  intro n r m D twoBatches h4 hr hreg E pm recover
  have hn : 1 ≤ n := by omega
  have hsd : ∀ A X : Finset (Fin n × Fin n), @SDiff.sdiff _
      (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b))) A X = A \ X := by
    intro A X; ext; simp
  have hpm : ∀ A, pm A ↔ PM A := fun A => Iff.rfl
  have hreg' : ∀ i : Fin n, (D.filter (fun u => u.1 = i)).card = r ∧
      (D.filter (fun u => u.2 = i)).card = r := by convert hreg
  constructor
  · intro hrec
    obtain ⟨ask, decode, H⟩ := hrec
    refine lower D hn hr hreg'
      (fun i h => ask i (if twoBatches = true then (if i < r - 1 then [] else h.take (r - 1)) else h))
      decode ?_
    intro X hX hc y hy
    have h2 := H X hX hc y
    simp only [] at h2
    apply h2
    intro i
    have hyi := hy i
    rw [bool_decide]
    by_cases hi : (i : ℕ) < r - 1
    · cases twoBatches <;> simpa [hi, hpm, hsd] using hyi
    · have hle : r - 1 ≤ (i : ℕ) := by omega
      cases twoBatches
      · simpa [hi, hpm, hsd] using hyi
      · simpa [hi, hpm, hsd, List.take_take, min_eq_left hle] using hyi
  · intro hm
    obtain ⟨ask, decode, H⟩ := upper D h4 hr hreg' hm
    refine ⟨fun i h => ask i (if twoBatches = true then h else
      (if i < r - 1 then [] else h.take (r - 1))), decode, ?_⟩
    intro X hX hc y
    intro w hy
    apply H X hX hc y
    intro i
    have hyi := hy i
    simp only [] at hyi
    rw [bool_decide] at hyi
    by_cases hi : (i : ℕ) < r - 1
    · cases twoBatches <;> simpa [hi, hpm, hsd] using hyi
    · have hle : r - 1 ≤ (i : ℕ) := by omega
      cases twoBatches
      · simpa [hi, hpm, hsd, List.take_take, min_eq_left hle] using hyi
      · simpa [hi, hpm, hsd] using hyi
