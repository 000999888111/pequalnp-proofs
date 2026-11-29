import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1036

def sat (k : ℕ) (A : Finset ((Fin k × Bool) × (Fin k × Bool))) (w : Fin k → Bool) : Bool :=
  decide (∀ c ∈ A, w c.1.1 ≠ c.1.2 ∨ w c.2.1 ≠ c.2.2)

def tr (n : ℕ) (A : Finset ((Fin n × Bool) × (Fin n × Bool)))
    (a : List Bool → (Fin n → Bool)) (k : ℕ) : List Bool :=
  (List.range k).foldl (fun past _ => past ++ [sat n A (a past)]) ([] : List Bool)

def good (n q M : ℕ) (ask : Fin M → List Bool → (Fin n → Bool))
    (say : Fin M → List Bool → Bool) (A : Finset ((Fin n × Bool) × (Fin n × Bool)))
    (label : Bool) : ℕ :=
  (Finset.univ.filter (fun seed : Fin M => say seed (tr n A (ask seed) q) = label)).card

def meets (n q : ℕ) (base : Finset ((Fin n × Bool) × (Fin n × Bool)))
    (S : Finset (Fin n → Bool))
    (extend : (Fin n → Bool) → Finset ((Fin n × Bool) × (Fin n × Bool)))
    (M num den : ℕ) (ask : Fin M → List Bool → (Fin n → Bool))
    (say : Fin M → List Bool → Bool) : Prop :=
  (num * M ≤ den * good n q M ask say base false) ∧
    ∀ z ∈ S, num * M ≤ den * good n q M ask say (extend z) true

def sayF (N M : ℕ) (seed : Fin M) (l : List Bool) : Bool :=
  if seed.val < N then decide (true ∈ l) else true

lemma sayF_lt (N M : ℕ) (seed : Fin M) (l : List Bool) (h : seed.val < N) :
    sayF N M seed l = decide (true ∈ l) := if_pos h

lemma sayF_ge (N M : ℕ) (seed : Fin M) (l : List Bool) (h : ¬ seed.val < N) :
    sayF N M seed l = true := if_neg h

lemma tr_succ (n : ℕ) (A : Finset ((Fin n × Bool) × (Fin n × Bool)))
    (a : List Bool → (Fin n → Bool)) (k : ℕ) :
    tr n A a (k + 1) = tr n A a k ++ [sat n A (a (tr n A a k))] := by
  unfold tr
  rw [List.range_succ, List.foldl_append]
  rfl

lemma agree (n : ℕ) (A A' : Finset ((Fin n × Bool) × (Fin n × Bool))) (z : Fin n → Bool)
    (hx : ∀ x, x ≠ z → sat n A' x = sat n A x) (a : List Bool → (Fin n → Bool)) :
    ∀ k, (∀ i, i < k → a (tr n A a i) ≠ z) → tr n A' a k = tr n A a k := by
  intro k
  induction k with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro hk
    rw [tr_succ, tr_succ, ih (fun i hi => hk i (Nat.lt_succ_of_lt hi)),
      hx _ (hk k (Nat.lt_succ_self k))]

lemma tr_pool (n : ℕ) (A : Finset ((Fin n × Bool) × (Fin n × Bool)))
    (p : ℕ → (Fin n → Bool)) :
    ∀ k, tr n A (fun past => p past.length) k = (List.range k).map (fun i => sat n A (p i)) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tr_succ, ih, List.range_succ, List.map_append]
    simp

lemma tr_pool2 (n : ℕ) (A : Finset ((Fin n × Bool) × (Fin n × Bool)))
    (pt : ℕ → (Fin n → Bool)) (v k : ℕ) :
    tr n A (fun past => pt (v + past.length)) k
      = (List.range k).map (fun i => sat n A (pt (v + i))) :=
  tr_pool n A (fun j => pt (v + j)) k

lemma cardN (N M : ℕ) (P : Fin M → Prop) [DecidablePred P] (f : Fin N → Fin M)
    (hf : ∀ i, P (f i)) (hinj : Function.Injective f) :
    N ≤ (Finset.univ.filter P).card := by
  have h1 : (Finset.univ.image f).card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  calc N = (Finset.univ.image f).card := h1.symm
    _ ≤ (Finset.univ.filter P).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf i⟩

lemma modinj (N a i j : ℕ) (hi : i < N) (hj : j < N)
    (h : (a + N - i) % N = (a + N - j) % N) : i = j := by
  have h1 : (a + N - i + (i + j)) % N = (a + N - j + (i + j)) % N := by
    rw [Nat.add_mod, h, ← Nat.add_mod]
  have e1 : a + N - i + (i + j) = j + (a + N) := by omega
  have e2 : a + N - j + (i + j) = i + (a + N) := by omega
  rw [e1, e2] at h1
  have h2 : j ≡ i [MOD N] := Nat.ModEq.add_right_cancel' (a + N) h1
  unfold Nat.ModEq at h2
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi] at h2
  exact h2.symm

lemma part1 (n : ℕ) (base : Finset ((Fin n × Bool) × (Fin n × Bool)))
    (S : Finset (Fin n → Bool))
    (extend : (Fin n → Bool) → Finset ((Fin n × Bool) × (Fin n × Bool)))
    (hp : ∀ z ∈ S, sat n base z = false ∧ ∀ x : Fin n → Bool,
      (sat n (extend z) x = true ↔ (sat n base x = true ∨ x = z)))
    (q : ℕ) (hq : q ≤ S.card) (M num den : ℕ) (hM : 0 < M)
    (ask : Fin M → List Bool → (Fin n → Bool)) (say : Fin M → List Bool → Bool)
    (hm : meets n q base S extend M num den ask say) :
    num * (2 * S.card - q) ≤ den * S.card := by
  obtain ⟨hm1, hm2⟩ := hm
  have hseed : ∀ seed : Fin M,
      (S.filter (fun z => say seed (tr n (extend z) (ask seed) q) = true)).card
        ≤ if say seed (tr n base (ask seed) q) = false then q else S.card := by
    intro seed
    split_ifs with h
    · refine (Finset.card_le_card
        (t := (Finset.range q).image (fun i => ask seed (tr n base (ask seed) i))) ?_).trans
        (Finset.card_image_le.trans (le_of_eq (Finset.card_range q)))
      intro z hz
      rw [Finset.mem_filter] at hz
      by_contra hnot
      have hag := agree n base (extend z) z (fun x hxz => by
          rw [Bool.eq_iff_iff, (hp z hz.1).2 x]
          constructor
          · rintro (h' | h')
            · exact h'
            · exact absurd h' hxz
          · exact Or.inl) (ask seed) q
        (fun i hi heq => hnot (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq⟩))
      rw [hag, h] at hz
      exact absurd hz.2 (by decide)
    · exact Finset.card_filter_le _ _
  have hswap : ∑ z ∈ S, good n q M ask say (extend z) true
      = ∑ seed : Fin M,
        (S.filter (fun z => say seed (tr n (extend z) (ask seed) q) = true)).card := by
    unfold good
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  obtain ⟨g0, hg0⟩ : ∃ g0, g0 = good n q M ask say base false := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1, g1 = (Finset.univ.filter
      (fun seed : Fin M => ¬ (say seed (tr n base (ask seed) q) = false))).card := ⟨_, rfl⟩
  have hgM : g0 + g1 = M := by
    rw [hg0, hg1]
    unfold good
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (fun seed => say seed (tr n base (ask seed) q) = false)
    rw [h3, Finset.card_univ, Fintype.card_fin]
  have hsumite : ∑ seed : Fin M,
      (if say seed (tr n base (ask seed) q) = false then q else S.card)
      = g0 * q + g1 * S.card := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hg0, hg1]
    rfl
  have hA : S.card * (num * M) ≤ den * (g0 * q + g1 * S.card) := by
    calc S.card * (num * M) = ∑ z ∈ S, num * M := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ S, den * good n q M ask say (extend z) true := Finset.sum_le_sum hm2
      _ = den * ∑ z ∈ S, good n q M ask say (extend z) true := by rw [Finset.mul_sum]
      _ ≤ den * (g0 * q + g1 * S.card) := by
          apply Nat.mul_le_mul_left
          rw [hswap, ← hsumite]
          exact Finset.sum_le_sum (fun seed _ => hseed seed)
  have hB : num * M ≤ den * g0 := by
    rw [hg0]
    exact hm1
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
  have hid : den * (g0 * q + g1 * S.card) + r * (den * g0) = den * S.card * M := by
    rw [← hgM, hr]
    ring
  have hfin : (S.card + r) * (num * M) ≤ den * S.card * M := by
    calc (S.card + r) * (num * M) = S.card * (num * M) + r * (num * M) := by ring
      _ ≤ den * (g0 * q + g1 * S.card) + r * (den * g0) :=
          Nat.add_le_add hA (Nat.mul_le_mul_left r hB)
      _ = den * S.card * M := hid
  have h2 : 2 * S.card - q = S.card + r := by omega
  rw [h2]
  apply Nat.le_of_mul_le_mul_right _ hM
  calc num * (S.card + r) * M = (S.card + r) * (num * M) := by ring
    _ ≤ den * S.card * M := hfin

lemma part2 (n : ℕ) (base : Finset ((Fin n × Bool) × (Fin n × Bool)))
    (S : Finset (Fin n → Bool))
    (extend : (Fin n → Bool) → Finset ((Fin n × Bool) × (Fin n × Bool)))
    (hS : S.Nonempty)
    (hp : ∀ z ∈ S, sat n base z = false ∧ ∀ x : Fin n → Bool,
      (sat n (extend z) x = true ↔ (sat n base x = true ∨ x = z)))
    (q : ℕ) (hq : q ≤ S.card) :
    ∃ (M : ℕ) (pool : Fin M → ℕ → (Fin n → Bool)) (say : Fin M → List Bool → Bool),
      0 < M ∧ meets n q base S extend M S.card (2 * S.card - q)
        (fun seed past => pool seed past.length) say := by
  have hN : 0 < S.card := Finset.card_pos.mpr hS
  obtain ⟨pt, hptS, hpts⟩ : ∃ pt : ℕ → (Fin n → Bool), (∀ j, pt j ∈ S) ∧
      (∀ z ∈ S, ∃ a, a < S.card ∧ ∀ j, j % S.card = a → pt j = z) := by
    refine ⟨fun j => (S.equivFin.symm ⟨j % S.card, Nat.mod_lt _ hN⟩).val,
      fun j => (S.equivFin.symm _).property, ?_⟩
    intro z hz
    refine ⟨(S.equivFin ⟨z, hz⟩).val, (S.equivFin ⟨z, hz⟩).isLt, ?_⟩
    intro j hj
    have e : (⟨j % S.card, Nat.mod_lt _ hN⟩ : Fin S.card) = S.equivFin ⟨z, hz⟩ := Fin.ext hj
    show (S.equivFin.symm ⟨j % S.card, Nat.mod_lt _ hN⟩).val = z
    rw [e, Equiv.symm_apply_apply]
  refine ⟨2 * S.card - q, fun seed j => pt (seed.val + j), sayF S.card (2 * S.card - q),
    by omega, ?_⟩
  unfold meets
  refine ⟨?_, ?_⟩
  · have hg : S.card ≤ good n q (2 * S.card - q)
        (fun seed past => (fun (seed : Fin (2 * S.card - q)) j => pt (seed.val + j)) seed
          past.length)
        (sayF S.card (2 * S.card - q)) base false := by
      refine cardN S.card (2 * S.card - q)
        (fun seed => sayF S.card (2 * S.card - q) seed
          (tr n base (fun past => pt (seed.val + past.length)) q) = false)
        (fun i => ⟨i.val, by have := i.isLt; omega⟩) ?_ ?_
      · intro i
        show sayF S.card (2 * S.card - q) ⟨i.val, _⟩
          (tr n base (fun past => pt (i.val + past.length)) q) = false
        have e := sayF_lt S.card (2 * S.card - q)
          (⟨i.val, by have := i.isLt; omega⟩ : Fin (2 * S.card - q))
          (tr n base (fun past => pt (i.val + past.length)) q) i.isLt
        rw [e, tr_pool2, decide_eq_false_iff_not]
        intro hmem
        obtain ⟨j, -, hj⟩ := List.mem_map.mp hmem
        have h3 := (hp _ (hptS (i.val + j))).1
        exact absurd (h3.symm.trans hj) (by decide)
      · intro i j hij
        have hv := congrArg Fin.val hij
        exact Fin.ext hv
    exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hg)
  · intro z hz
    obtain ⟨a, ha, hpa⟩ := hpts z hz
    obtain ⟨f, hf1, hf2⟩ : ∃ f : Fin S.card → Fin (2 * S.card - q),
        (∀ i : Fin S.card, i.val < q → (f i).val = (a + S.card - i.val) % S.card) ∧
        (∀ i : Fin S.card, ¬ i.val < q → (f i).val = S.card + (i.val - q)) := by
      refine ⟨fun i => if h : i.val < q
          then ⟨(a + S.card - i.val) % S.card,
            lt_of_lt_of_le (Nat.mod_lt _ hN) (by omega)⟩
          else ⟨S.card + (i.val - q), by have := i.isLt; omega⟩, ?_, ?_⟩
      · intro i h
        simp only [dif_pos h]
      · intro i h
        simp only [dif_neg h]
    have hg : S.card ≤ good n q (2 * S.card - q)
        (fun seed past => (fun (seed : Fin (2 * S.card - q)) j => pt (seed.val + j)) seed
          past.length)
        (sayF S.card (2 * S.card - q)) (extend z) true := by
      refine cardN S.card (2 * S.card - q)
        (fun seed => sayF S.card (2 * S.card - q) seed
          (tr n (extend z) (fun past => pt (seed.val + past.length)) q) = true) f ?_ ?_
      · intro i
        show sayF S.card (2 * S.card - q) (f i)
          (tr n (extend z) (fun past => pt ((f i).val + past.length)) q) = true
        by_cases h : i.val < q
        · have hlt : (f i).val < S.card := by
            rw [hf1 i h]
            exact Nat.mod_lt _ hN
          rw [sayF_lt _ _ _ _ hlt, tr_pool2, decide_eq_true_iff]
          refine List.mem_map.mpr ⟨i.val, List.mem_range.mpr h, ?_⟩
          show sat n (extend z) (pt ((f i).val + i.val)) = true
          have hmod : ((f i).val + i.val) % S.card = a := by
            have := i.isLt
            rw [hf1 i h, Nat.mod_add_mod, show a + S.card - i.val + i.val = a + S.card by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ha]
          rw [hpa _ hmod]
          exact ((hp z hz).2 z).mpr (Or.inr rfl)
        · exact sayF_ge _ _ _ _ (by rw [hf2 i h]; omega)
      · intro i j hij
        have hv := congrArg Fin.val hij
        have hi' := i.isLt
        have hj' := j.isLt
        by_cases hi : i.val < q <;> by_cases hj : j.val < q
        · rw [hf1 i hi, hf1 j hj] at hv
          exact Fin.ext (modinj _ _ _ _ hi' hj' hv)
        · rw [hf1 i hi, hf2 j hj] at hv
          have := Nat.mod_lt (a + S.card - i.val) hN
          omega
        · rw [hf2 i hi, hf1 j hj] at hv
          have := Nat.mod_lt (a + S.card - j.val) hN
          omega
        · rw [hf2 i hi, hf2 j hj] at hv
          exact Fin.ext (by omega)
    exact (Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ hg)

theorem core (n : ℕ) (base : Finset ((Fin n × Bool) × (Fin n × Bool)))
    (S : Finset (Fin n → Bool))
    (extend : (Fin n → Bool) → Finset ((Fin n × Bool) × (Fin n × Bool)))
    (hS : S.Nonempty)
    (hp : ∀ z ∈ S, sat n base z = false ∧ ∀ x : Fin n → Bool,
      (sat n (extend z) x = true ↔ (sat n base x = true ∨ x = z)))
    (q : ℕ) (hq : q ≤ S.card) :
    ((∀ (M num den : ℕ), 0 < M → 0 < den →
       ∀ (ask : Fin M → List Bool → (Fin n → Bool)) (say : Fin M → List Bool → Bool),
         meets n q base S extend M num den ask say →
           num * (2 * S.card - q) ≤ den * S.card) ∧
     ∃ (M : ℕ) (pool : Fin M → ℕ → (Fin n → Bool)) (say : Fin M → List Bool → Bool),
       0 < M ∧ meets n q base S extend M S.card (2 * S.card - q)
         (fun seed past => pool seed past.length) say) :=
  ⟨fun M num den hM _ ask say hm => part1 n base S extend hp q hq M num den hM ask say hm,
    part2 n base S extend hS hp q hq⟩

theorem main : let W := fun k : ℕ => Fin k → Bool
  let F := fun k : ℕ => Finset ((Fin k × Bool) × (Fin k × Bool))
  let sat := fun (k : ℕ) (A : F k) (w : W k) => decide (∀ c ∈ A,
    w c.1.1 ≠ c.1.2 ∨ w c.2.1 ≠ c.2.2)
  ∀ (n : ℕ) (base : F n) (S : Finset (W n)) (extend : W n → F n), S.Nonempty →
    (∀ z ∈ S, sat n base z = false ∧ ∀ x : W n,
      (sat n (extend z) x = true ↔ (sat n base x = true ∨ x = z))) →
    ∀ q : ℕ, q ≤ S.card →
      let N := S.card
      let good := fun (M : ℕ) (ask : Fin M → List Bool → W n)
        (say : Fin M → List Bool → Bool) (A : F n) (label : Bool) =>
          (Finset.univ.filter (fun seed : Fin M =>
            let tr := (List.range q).foldl (fun past _ =>
              past ++ [sat n A (ask seed past)]) ([] : List Bool)
            say seed tr = label)).card
      let meets := fun (M num den : ℕ) (ask : Fin M → List Bool → W n)
        (say : Fin M → List Bool → Bool) =>
          (num * M ≤ den * good M ask say base false) ∧
          ∀ z ∈ S, num * M ≤ den * good M ask say (extend z) true
      ((∀ (M num den : ℕ), 0 < M → 0 < den →
         ∀ (ask : Fin M → List Bool → W n) (say : Fin M → List Bool → Bool),
           meets M num den ask say → num * (2 * N - q) ≤ den * N) ∧
       ∃ (M : ℕ) (pool : Fin M → ℕ → W n) (say : Fin M → List Bool → Bool),
         0 < M ∧ meets M N (2 * N - q) (fun seed past => pool seed past.length) say) := by
  intro W F sat n base S extend hS hp q hq N good meets
  exact core n base S extend hS hp q hq

end PEqualNP.Outside.L_lib_1036

theorem PEqualNP.Outside.L_lib_1036 : let W := fun k : ℕ => Fin k → Bool
  let F := fun k : ℕ => Finset ((Fin k × Bool) × (Fin k × Bool))
  let sat := fun (k : ℕ) (A : F k) (w : W k) => decide (∀ c ∈ A,
    w c.1.1 ≠ c.1.2 ∨ w c.2.1 ≠ c.2.2)
  ∀ (n : ℕ) (base : F n) (S : Finset (W n)) (extend : W n → F n), S.Nonempty →
    (∀ z ∈ S, sat n base z = false ∧ ∀ x : W n,
      (sat n (extend z) x = true ↔ (sat n base x = true ∨ x = z))) →
    ∀ q : ℕ, q ≤ S.card →
      let N := S.card
      let good := fun (M : ℕ) (ask : Fin M → List Bool → W n)
        (say : Fin M → List Bool → Bool) (A : F n) (label : Bool) =>
          (Finset.univ.filter (fun seed : Fin M =>
            let tr := (List.range q).foldl (fun past _ =>
              past ++ [sat n A (ask seed past)]) ([] : List Bool)
            say seed tr = label)).card
      let meets := fun (M num den : ℕ) (ask : Fin M → List Bool → W n)
        (say : Fin M → List Bool → Bool) =>
          (num * M ≤ den * good M ask say base false) ∧
          ∀ z ∈ S, num * M ≤ den * good M ask say (extend z) true
      ((∀ (M num den : ℕ), 0 < M → 0 < den →
         ∀ (ask : Fin M → List Bool → W n) (say : Fin M → List Bool → Bool),
           meets M num den ask say → num * (2 * N - q) ≤ den * N) ∧
       ∃ (M : ℕ) (pool : Fin M → ℕ → W n) (say : Fin M → List Bool → Bool),
         0 < M ∧ meets M N (2 * N - q) (fun seed past => pool seed past.length) say) :=
  PEqualNP.Outside.L_lib_1036.main
