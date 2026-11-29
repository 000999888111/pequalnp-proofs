import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62445

private noncomputable def wdist (n q : Nat) (x z : Fin n → Fin q) : Nat :=
  (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
   ((Finset.univ : Finset (Fin n)).filter (fun v => x v ≠ z v)).card)

private lemma wdist_self (n q : Nat) (x : Fin n → Fin q) : wdist n q x x = 0 := by
  unfold wdist
  simp

private lemma wdist_comm (n q : Nat) (x z : Fin n → Fin q) : wdist n q x z = wdist n q z x := by
  unfold wdist
  congr 1
  ext v
  simp [ne_comm]

private lemma wdist_le (n q : Nat) (x z : Fin n → Fin q) : wdist n q x z ≤ n := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold wdist
  exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])

private noncomputable def ball (n q : Nat) (x : Fin n → Fin q) (r : Nat) :
    Finset (Fin n → Fin q) :=
  (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
   (Finset.univ : Finset (Fin n → Fin q)).filter (fun y => wdist n q x y ≤ r))

private lemma mem_ball (n q : Nat) (x y : Fin n → Fin q) (r : Nat) :
    y ∈ ball n q x r ↔ wdist n q x y ≤ r := by
  unfold ball
  simp

private lemma card_filter_support (n q : Nat) (hq : 2 ≤ q) (S : Finset (Fin n)) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     ((Finset.univ : Finset (Fin n → Fin q)).filter
       (fun d => (Finset.univ : Finset (Fin n)).filter
         (fun v => d v ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq⟩) = S)).card)
    = (q - 1) ^ S.card := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let c0 : Fin q := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq⟩
  let P := fun d : Fin n → Fin q =>
    (Finset.univ : Finset (Fin n)).filter (fun v => d v ≠ c0) = S
  let e1 : {d : Fin n → Fin q // P d} ≃ (S → {c : Fin q // c ≠ c0}) :=
    { toFun := fun ⟨d, hd⟩ v =>
        ⟨d v.1, by
          have hv : v.1 ∈ (Finset.univ : Finset (Fin n)).filter (fun w => d w ≠ c0) := by
            rw [hd]; exact v.2
          exact (Finset.mem_filter.mp hv).2⟩
      invFun := fun f =>
        ⟨fun v => if hv : v ∈ S then (f ⟨v, hv⟩).1 else c0, by
          dsimp [P]
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hv : v ∈ S
          · simp [hv, (f ⟨v, hv⟩).2]
          · simp [hv]⟩
      left_inv := fun ⟨d, hd⟩ => by
        ext v
        by_cases hv : v ∈ S
        · simp [hv]
        · have hv' : v ∉ (Finset.univ : Finset (Fin n)).filter (fun w => d w ≠ c0) := by
            rw [hd]; exact hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv'
          simp [hv, hv']
      right_inv := fun f => by
        ext ⟨v, hv⟩
        simp [hv] }
  have hcard1 : ((Finset.univ : Finset (Fin n → Fin q)).filter P).card =
      Fintype.card {d : Fin n → Fin q // P d} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr e1, Fintype.card_fun, Fintype.card_coe]
  have hne : Fintype.card {c : Fin q // c ≠ c0} = q - 1 := by
    rw [Fintype.card_subtype]
    have hf : (Finset.univ : Finset (Fin q)).filter (fun c => c ≠ c0) =
        (Finset.univ : Finset (Fin q)).erase c0 := by
      ext c
      simp [Finset.mem_erase]
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
  rw [hne]

private lemma card_ball (n q : Nat) (hq : 2 ≤ q) (x : Fin n → Fin q) (r : Nat) :
    (ball n q x r).card = (Finset.range (r + 1)).sum (fun j => Nat.choose n j * (q - 1) ^ j) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let c0 : Fin q := ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq⟩
  let shift : (Fin n → Fin q) ≃ (Fin n → Fin q) :=
    { toFun := fun y v => Equiv.swap c0 (x v) (y v)
      invFun := fun d v => Equiv.swap c0 (x v) (d v)
      left_inv := fun y => by
        funext v
        calc
          Equiv.swap c0 (x v) (Equiv.swap c0 (x v) (y v))
            = (Equiv.swap c0 (x v)).symm (Equiv.swap c0 (x v) (y v)) := by rw [Equiv.symm_swap]
          _ = y v := Equiv.symm_apply_apply _ _
      right_inv := fun d => by
        funext v
        calc
          Equiv.swap c0 (x v) (Equiv.swap c0 (x v) (d v))
            = (Equiv.swap c0 (x v)).symm (Equiv.swap c0 (x v) (d v)) := by rw [Equiv.symm_swap]
          _ = d v := Equiv.symm_apply_apply _ _ }
  have hshift_dist : ∀ y, wdist n q x y =
      ((Finset.univ : Finset (Fin n)).filter (fun v => shift y v ≠ c0)).card := by
    intro y
    unfold wdist
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsy : shift y v = Equiv.swap c0 (x v) (y v) := rfl
    rw [hsy]
    constructor
    · intro hxy h0
      apply hxy
      have h1 : Equiv.swap c0 (x v) (y v) = Equiv.swap c0 (x v) (x v) := by
        rw [h0, Equiv.swap_apply_right]
      exact ((Equiv.swap c0 (x v)).injective h1).symm
    · intro h0 hxy
      apply h0
      rw [← hxy, Equiv.swap_apply_right]
  let supp := fun d : Fin n → Fin q =>
    (Finset.univ : Finset (Fin n)).filter (fun v => d v ≠ c0)
  let B0 : Finset (Fin n → Fin q) :=
    (Finset.univ : Finset (Fin n → Fin q)).filter (fun d => (supp d).card ≤ r)
  have hcard_ball : (ball n q x r).card = B0.card := by
    have heq : (ball n q x r) = B0.map shift.symm.toEmbedding := by
      ext d
      simp only [ball, B0, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hd
        refine ⟨shift d, ?_, shift.left_inv d⟩
        rw [← hshift_dist d]
        exact hd
      · rintro ⟨d', hd', rfl⟩
        rw [hshift_dist]
        simpa [shift] using hd'
    rw [heq, Finset.card_map]
  rw [hcard_ball]
  let sets : Finset (Finset (Fin n)) :=
    (Finset.range (r + 1)).biUnion (fun j => (Finset.univ : Finset (Fin n)).powersetCard j)
  have hB0 : B0 = sets.biUnion (fun S =>
      (Finset.univ : Finset (Fin n → Fin q)).filter (fun d => supp d = S)) := by
    ext d
    simp only [B0, sets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hd
      refine ⟨supp d, ⟨(supp d).card, Nat.lt_succ_of_le hd, rfl⟩, rfl⟩
    · rintro ⟨S, ⟨j, hj, rfl⟩, rfl⟩
      exact Nat.lt_succ_iff.mp hj
  rw [hB0, Finset.card_biUnion]
  · have hsets_disj : (Finset.range (r + 1) : Set Nat).PairwiseDisjoint
        (fun j => (Finset.univ : Finset (Fin n)).powersetCard j) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro S hi hj
      rw [Finset.mem_powersetCard] at hi hj
      exact hij (hi.2.symm.trans hj.2)
    rw [Finset.sum_biUnion hsets_disj]
    refine Finset.sum_congr rfl ?_
    intro j _
    calc
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
          ((Finset.univ : Finset (Fin n → Fin q)).filter (fun d => supp d = S)).card
        = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard j, (q - 1) ^ j := by
          refine Finset.sum_congr rfl ?_
          intro S hS
          rw [card_filter_support n q hq S, (Finset.mem_powersetCard.mp hS).2]
      _ = ((Finset.univ : Finset (Fin n)).powersetCard j).card * (q - 1) ^ j := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose n j * (q - 1) ^ j := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro S1 _ S2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro d h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

private noncomputable def wwords (n q : Nat) (G : SimpleGraph (Fin n)) :
    Finset (Fin n → Fin q) :=
  (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
   (Finset.univ : Finset (Fin n → Fin q)).filter (fun z => ∀ i j, G.Adj i j → z i ≠ z j))

private lemma wwords_top_empty (n q : Nat) (hqn : q < n) :
    wwords n q (⊤ : SimpleGraph (Fin n)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  unfold wwords at hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.top_adj] at hz
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    exact hz i j hne hij
  have hle : Fintype.card (Fin n) ≤ Fintype.card (Fin q) := Fintype.card_le_of_injective z hinj
  simp only [Fintype.card_fin] at hle
  omega

private lemma exists_surj_of_lt (n q : Nat) (hq2 : 2 ≤ q) (hqn : q < n) :
    ∃ z : Fin n → Fin q, Function.Surjective z := by
  refine ⟨fun v => ⟨min v.val (q - 1), by omega⟩, ?_⟩
  intro c
  refine ⟨⟨c.val, by omega⟩, ?_⟩
  ext
  simp [Nat.min_eq_left (by omega : c.val ≤ q - 1)]

private def graphOfWord (n q : Nat) (z : Fin n → Fin q) : SimpleGraph (Fin n) :=
  { Adj := fun i j => z i ≠ z j
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => h rfl⟩ }

private lemma mem_wwords_graphOfWord (n q : Nat) (z : Fin n → Fin q) (hz : Function.Surjective z)
    (w : Fin n → Fin q) :
    w ∈ wwords n q (graphOfWord n q z) ↔ ∃ s : Equiv.Perm (Fin q), w = fun v => s (z v) := by
  have hmem : ∀ u : Fin n → Fin q,
      u ∈ wwords n q (graphOfWord n q z) ↔ ∀ i j, z i ≠ z j → u i ≠ u j := by
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    intro u
    unfold wwords
    rw [Finset.mem_filter]
    simp [graphOfWord]
  rw [hmem w]
  constructor
  · intro hw
    let g : Fin q → Fin n := fun c => Classical.choose (hz c)
    have hg : ∀ c, z (g c) = c := fun c => Classical.choose_spec (hz c)
    let f : Fin q → Fin q := fun c => w (g c)
    have hinj : Function.Injective f := by
      intro c1 c2 hfc
      by_contra hne
      have hadj : z (g c1) ≠ z (g c2) := by rw [hg c1, hg c2]; exact hne
      exact hw (g c1) (g c2) hadj hfc
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
    refine ⟨Equiv.ofBijective f hbij, ?_⟩
    funext v
    obtain ⟨c', hc'⟩ := hbij.2 (w v)
    have hcz : c' = z v := by
      by_contra hne
      have hadj : z (g c') ≠ z v := by rw [hg c']; exact hne
      exact hw (g c') v hadj hc'
    subst hcz
    exact hc'.symm
  · rintro ⟨s, rfl⟩ i j hij
    exact s.injective.ne hij

private lemma card_wwords_graphOfWord (n q : Nat) (z : Fin n → Fin q) (hz : Function.Surjective z) :
    (wwords n q (graphOfWord n q z)).card = q.factorial := by
  have heq : wwords n q (graphOfWord n q z) =
      (Finset.univ : Finset (Equiv.Perm (Fin q))).image (fun s => fun v => s (z v)) := by
    ext w
    simp [mem_wwords_graphOfWord n q z hz w, eq_comm]
  rw [heq, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · intro s1 s2 hs
    apply Equiv.ext
    intro c
    obtain ⟨v, rfl⟩ := hz c
    exact congr_fun hs v

private lemma exists_surjective_of_wwords_nonempty (n q : Nat) (hqn : q < n)
    (G : SimpleGraph (Fin n)) (hne : (wwords n q G).Nonempty) :
    ∃ z ∈ wwords n q G, Function.Surjective z := by
  obtain ⟨z, hz, hmax⟩ := (wwords n q G).exists_max_image (fun z => (Finset.univ.image z).card) hne
  by_cases hsurj : Function.Surjective z
  · exact ⟨z, hz, hsurj⟩
  · exfalso
    have hc : ∃ c : Fin q, ∀ v : Fin n, z v ≠ c := by
      simpa [Function.Surjective] using hsurj
    obtain ⟨c, hc⟩ := hc
    have hnotinj : ¬ Function.Injective z := by
      intro hinj
      have hle : Fintype.card (Fin n) ≤ Fintype.card (Fin q) := Fintype.card_le_of_injective z hinj
      simp only [Fintype.card_fin] at hle
      omega
    have hpair : ∃ v1 v2 : Fin n, z v1 = z v2 ∧ v1 ≠ v2 := by
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      exact hnotinj
    obtain ⟨v1, v2, hv12, hvne⟩ := hpair
    let z' : Fin n → Fin q := fun v => if v = v1 then c else z v
    have hz' : z' ∈ wwords n q G := by
      unfold wwords
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hij
      unfold wwords at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      by_cases hi : i = v1 <;> by_cases hj : j = v1
      · exfalso; rw [hi, hj] at hij; exact G.loopless.irrefl v1 hij
      · simp only [z', hi, hj, ite_true, ite_false]
        exact (hc j).symm
      · simp only [z', hi, hj, ite_true, ite_false]
        exact hc i
      · simp only [z', hi, hj, ite_false]
        exact hz i j hij
    have hss : Finset.univ.image z ⊂ Finset.univ.image z' := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨c, ?_, ?_⟩
        · simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨v1, by simp [z']⟩
        · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro v
          exact hc v
      · intro a ha
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ⊢
        obtain ⟨v, rfl⟩ := ha
        by_cases hv : v = v1
        · refine ⟨v2, ?_⟩
          simp [z', hvne.symm, hv, hv12]
        · refine ⟨v, ?_⟩
          simp [z', hv]
    have hlt : (Finset.univ.image z).card < (Finset.univ.image z').card := Finset.card_lt_card hss
    have hle := hmax z' hz'
    omega

private lemma nat_bernoulli (a b k : Nat) :
    a ^ (k + 1) + (k + 1) * a ^ k * b ≤ (a + b) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (a + b) * (a ^ (k + 1) + (k + 1) * a ^ k * b) ≤ (a + b) ^ (k + 2) := by
      calc
        (a + b) * (a ^ (k + 1) + (k + 1) * a ^ k * b)
          ≤ (a + b) * (a + b) ^ (k + 1) := Nat.mul_le_mul_left (a + b) ih
        _ = (a + b) ^ (k + 2) := (pow_succ' (a + b) (k + 1)).symm
    have hexp : a ^ (k + 2) + (k + 2) * a ^ (k + 1) * b ≤
        (a + b) * (a ^ (k + 1) + (k + 1) * a ^ k * b) := by
      have h1 : (a + b) * (a ^ (k + 1) + (k + 1) * a ^ k * b) =
          a ^ (k + 2) + (k + 2) * a ^ (k + 1) * b + (k + 1) * a ^ k * b ^ 2 := by
        ring
      omega
    exact le_trans hexp hmul

private lemma half_pow_ceil (M V m : Nat) (hM : 1 ≤ M) (hVM : V ≤ M) (hm : 1 ≤ m)
    (hdiv : M ≤ m * V) : 2 * (M - V) ^ m ≤ M ^ m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h1 : M ^ (m' + 1) + (m' + 1) * M ^ m' * V ≤ (M + V) ^ (m' + 1) :=
    nat_bernoulli M V m'
  have h2 : M ^ (m' + 1) ≤ (m' + 1) * M ^ m' * V := by
    calc
      M ^ (m' + 1) = M ^ m' * M := pow_succ M m'
      _ ≤ M ^ m' * ((m' + 1) * V) := Nat.mul_le_mul_left _ hdiv
      _ = (m' + 1) * M ^ m' * V := by ring
  have h3 : 2 * M ^ (m' + 1) ≤ (M + V) ^ (m' + 1) := by omega
  have h4 : (M + V) * (M - V) ≤ M ^ 2 := by
    zify [hVM]
    nlinarith
  have h5 : (M + V) ^ (m' + 1) * (M - V) ^ (m' + 1) ≤ M ^ (m' + 1) * M ^ (m' + 1) := by
    calc
      (M + V) ^ (m' + 1) * (M - V) ^ (m' + 1) = ((M + V) * (M - V)) ^ (m' + 1) := (mul_pow _ _ _).symm
      _ ≤ (M ^ 2) ^ (m' + 1) := Nat.pow_le_pow_left h4 _
      _ = M ^ (m' + 1) * M ^ (m' + 1) := by
          rw [← pow_mul, two_mul, pow_add]
  have h6 : M ^ (m' + 1) * (2 * (M - V) ^ (m' + 1)) ≤ M ^ (m' + 1) * M ^ (m' + 1) := by
    calc
      M ^ (m' + 1) * (2 * (M - V) ^ (m' + 1)) = (2 * M ^ (m' + 1)) * (M - V) ^ (m' + 1) := by ring
      _ ≤ (M + V) ^ (m' + 1) * (M - V) ^ (m' + 1) := Nat.mul_le_mul_right _ h3
      _ ≤ M ^ (m' + 1) * M ^ (m' + 1) := h5
  exact Nat.le_of_mul_le_mul_left h6 (pow_pos (by omega : 0 < M) _)

private lemma q_pow_lt_two_pow (n q : Nat) : q ^ n < 2 ^ (n * q + 1) := by
  have hq2 : q < 2 ^ q := Nat.lt_two_pow_self
  calc
    q ^ n ≤ (2 ^ q) ^ n := Nat.pow_le_pow_left hq2.le n
    _ = 2 ^ (n * q) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ (n * q + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)

private lemma greedy_step (n q r : Nat) (hq2 : 2 ≤ q) (U : Finset (Fin n → Fin q))
    (_hU : U.Nonempty) :
    let vol := (Finset.range (r + 1)).sum (fun j => Nat.choose n j * (q - 1) ^ j)
    ∃ x : Fin n → Fin q, U.card * vol ≤ (U ∩ ball n q x r).card * q ^ n := by
  intro vol
  have hsum : (Finset.univ : Finset (Fin n → Fin q)).sum (fun x => (U ∩ ball n q x r).card) =
      U.card * vol := by
    have hstep1 : ∀ x : Fin n → Fin q,
        (U ∩ ball n q x r).card = U.sum (fun z => if wdist n q x z ≤ r then 1 else 0) := by
      intro x
      rw [← Finset.card_filter]
      congr 1
      ext z
      simp [mem_ball]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hstep2 : ∀ z ∈ U,
        (Finset.univ : Finset (Fin n → Fin q)).sum (fun x => if wdist n q x z ≤ r then 1 else 0) =
          vol := by
      intro z _
      have hcard : (Finset.univ : Finset (Fin n → Fin q)).sum
          (fun x => if wdist n q x z ≤ r then 1 else 0) = (ball n q z r).card := by
        rw [← Finset.card_filter]
        congr 1
        ext x
        simp [mem_ball, wdist_comm]
      rw [hcard, card_ball n q hq2 z r]
    rw [Finset.sum_congr rfl hstep2, Finset.sum_const, smul_eq_mul]
  by_contra hno
  push Not at hno
  have hlt : ((Finset.univ : Finset (Fin n → Fin q)).sum (fun x => (U ∩ ball n q x r).card * q ^ n)) <
      (Finset.univ : Finset (Fin n → Fin q)).sum (fun _ => U.card * vol) := by
    refine Finset.sum_lt_sum (fun x _ => (hno x).le) ?_
    let x0 : Fin n → Fin q := fun _ => ⟨0, by omega⟩
    exact ⟨x0, Finset.mem_univ x0, hno x0⟩
  rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at hlt
  rw [mul_comm] at hlt
  exact lt_irrefl _ hlt

private noncomputable def greedyPair (n q r : Nat) (hq2 : 2 ≤ q) :
    Nat → Finset (Fin n → Fin q) × Finset (Fin n → Fin q)
  | 0 => (∅, Finset.univ)
  | t + 1 =>
    let p := greedyPair n q r hq2 t
    if h : p.2.Nonempty then
      let x := Classical.choose (greedy_step n q r hq2 p.2 h)
      (insert x p.1, p.2 \ ball n q x r)
    else
      (p.1, ∅)

private lemma greedyPair_spec (n q r : Nat) (hq2 : 2 ≤ q) (t : Nat) :
    let vol := (Finset.range (r + 1)).sum (fun j => Nat.choose n j * (q - 1) ^ j)
    let p := greedyPair n q r hq2 t
    p.1.card ≤ t ∧
    (∀ z, z ∉ p.2 → ∃ x ∈ p.1, wdist n q x z ≤ r) ∧
    (q ^ n) ^ t * p.2.card ≤ (q ^ n - vol) ^ t * (q ^ n) := by
  intro vol
  have hvol_le : vol ≤ q ^ n := by
    let x0 : Fin n → Fin q := fun _ => ⟨0, by omega⟩
    dsimp [vol]
    rw [← card_ball n q hq2 x0 r]
    calc
      (ball n q x0 r).card ≤ (Finset.univ : Finset (Fin n → Fin q)).card := Finset.card_le_univ _
      _ = q ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  induction t with
  | zero =>
    refine ⟨by simp [greedyPair], ?_, ?_⟩
    · intro z hz
      simp [greedyPair] at hz
    · simp [greedyPair, Fintype.card_fin]
  | succ t ih =>
    rcases ih with ⟨hcard, hcov, hpow⟩
    dsimp [greedyPair]
    split_ifs with hne
    · set p := greedyPair n q r hq2 t
      set x := Classical.choose (greedy_step n q r hq2 p.2 hne)
      have hx : p.2.card * vol ≤ (p.2 ∩ ball n q x r).card * q ^ n :=
        Classical.choose_spec (greedy_step n q r hq2 p.2 hne)
      refine ⟨?_, ?_, ?_⟩
      · exact le_trans (Finset.card_insert_le x p.1) (Nat.succ_le_succ hcard)
      · intro z hz
        rw [Finset.mem_sdiff] at hz
        by_cases hzp : z ∈ p.2
        · have hzb : z ∈ ball n q x r := by
            by_contra hnb
            exact hz ⟨hzp, hnb⟩
          exact ⟨x, Finset.mem_insert_self _ _, (mem_ball n q x z r).mp hzb⟩
        · obtain ⟨x', hx', hdx'⟩ := hcov z hzp
          exact ⟨x', Finset.mem_insert_of_mem hx', hdx'⟩
      · have hsdiff : (p.2 \ ball n q x r).card + (p.2 ∩ ball n q x r).card = p.2.card :=
          Finset.card_sdiff_add_card_inter p.2 (ball n q x r)
        have hstep : (p.2 \ ball n q x r).card * q ^ n ≤ p.2.card * (q ^ n - vol) := by
          have hmul : (p.2 \ ball n q x r).card * q ^ n + (p.2 ∩ ball n q x r).card * q ^ n =
              p.2.card * q ^ n := by
            rw [← add_mul, hsdiff]
          have hsub : p.2.card * (q ^ n - vol) + p.2.card * vol = p.2.card * q ^ n := by
            rw [← mul_add, Nat.sub_add_cancel hvol_le]
          omega
        calc
          (q ^ n) ^ (t + 1) * (p.2 \ ball n q x r).card
            = (q ^ n) ^ t * ((p.2 \ ball n q x r).card * q ^ n) := by ring
          _ ≤ (q ^ n) ^ t * (p.2.card * (q ^ n - vol)) := Nat.mul_le_mul_left _ hstep
          _ = ((q ^ n) ^ t * p.2.card) * (q ^ n - vol) := by ring
          _ ≤ ((q ^ n - vol) ^ t * q ^ n) * (q ^ n - vol) := Nat.mul_le_mul_right _ hpow
          _ = (q ^ n - vol) ^ (t + 1) * q ^ n := by ring
    · refine ⟨le_trans hcard (Nat.le_succ t), ?_, ?_⟩
      · intro z _
        have hmt : (greedyPair n q r hq2 t).2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        apply hcov z
        rw [hmt]
        exact Finset.notMem_empty z
      · simp

private lemma greedy_cover_exists (n q r : Nat) (hq2 : 2 ≤ q) :
    let vol := (Finset.range (r + 1)).sum (fun j => Nat.choose n j * (q - 1) ^ j)
    ∃ C : Finset (Fin n → Fin q),
      C.card ≤ (n * q + 1) * ((q ^ n + vol - 1) / vol) ∧
      ∀ z : Fin n → Fin q, ∃ x ∈ C, wdist n q x z ≤ r := by
  intro vol
  have hvol_pos : 1 ≤ vol := by
    have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
    have hle := Finset.single_le_sum (f := fun j => Nat.choose n j * (q - 1) ^ j)
      (fun _ _ => Nat.zero_le _) h0
    simpa using hle
  have hvol_le : vol ≤ q ^ n := by
    let x0 : Fin n → Fin q := fun _ => ⟨0, by omega⟩
    dsimp [vol]
    rw [← card_ball n q hq2 x0 r]
    calc
      (ball n q x0 r).card ≤ (Finset.univ : Finset (Fin n → Fin q)).card := Finset.card_le_univ _
      _ = q ^ n := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hM_pos : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
  set m := (q ^ n + vol - 1) / vol
  have hm_pos : 1 ≤ m := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < vol)]
    omega
  have hdiv : q ^ n ≤ m * vol := by
    have hdm : vol * m + (q ^ n + vol - 1) % vol = q ^ n + vol - 1 :=
      Nat.div_add_mod (q ^ n + vol - 1) vol
    rw [mul_comm vol m] at hdm
    have hmod : (q ^ n + vol - 1) % vol < vol := Nat.mod_lt _ (by omega)
    omega
  have hhalf : 2 * (q ^ n - vol) ^ m ≤ (q ^ n) ^ m :=
    half_pow_ceil (q ^ n) vol m hM_pos hvol_le hm_pos hdiv
  set k := n * q + 1
  set t0 := k * m
  have hpowk : 2 ^ k * (q ^ n - vol) ^ t0 ≤ (q ^ n) ^ t0 := by
    calc
      2 ^ k * (q ^ n - vol) ^ t0 = (2 * (q ^ n - vol) ^ m) ^ k := by
          rw [mul_pow, ← pow_mul, mul_comm m k]
      _ ≤ ((q ^ n) ^ m) ^ k := Nat.pow_le_pow_left hhalf k
      _ = (q ^ n) ^ t0 := by rw [← pow_mul, mul_comm m k]
  obtain ⟨hcard, hcov, hrem⟩ := greedyPair_spec n q r hq2 t0
  have hrem_zero : (greedyPair n q r hq2 t0).2.card = 0 := by
    by_contra hne
    have h1 : 1 ≤ (greedyPair n q r hq2 t0).2.card := Nat.one_le_iff_ne_zero.mpr hne
    have hltq : q ^ n < 2 ^ k := q_pow_lt_two_pow n q
    have hbad : (q ^ n) ^ t0 < (q ^ n) ^ t0 := by
      by_cases h0 : (q ^ n - vol) ^ t0 = 0
      · have hpos : 0 < (q ^ n) ^ t0 := pow_pos (by omega) _
        rw [h0, zero_mul] at hrem
        have hpos2 : 0 < (q ^ n) ^ t0 * (greedyPair n q r hq2 t0).2.card :=
          Nat.mul_pos hpos h1
        omega
      · calc
          (q ^ n) ^ t0 = (q ^ n) ^ t0 * 1 := (mul_one _).symm
          _ ≤ (q ^ n) ^ t0 * (greedyPair n q r hq2 t0).2.card := Nat.mul_le_mul_left _ h1
          _ ≤ (q ^ n - vol) ^ t0 * q ^ n := hrem
          _ < (q ^ n - vol) ^ t0 * 2 ^ k := Nat.mul_lt_mul_of_pos_left hltq (Nat.pos_of_ne_zero h0)
          _ = 2 ^ k * (q ^ n - vol) ^ t0 := mul_comm _ _
          _ ≤ (q ^ n) ^ t0 := hpowk
    exact lt_irrefl _ hbad
  refine ⟨(greedyPair n q r hq2 t0).1, hcard, ?_⟩
  intro z
  apply hcov z
  rw [Finset.card_eq_zero.mp hrem_zero]
  exact Finset.notMem_empty z

private lemma r_zero_cover (n q d : Nat) (hq2 : 2 ≤ q) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     let N := ((Finset.univ : Finset (Fin n → Fin q)).filter (fun z => Function.Surjective z)).card
     N ≤ d * q.factorial →
     ∃ C : Finset (Fin n → Fin q), C.card ≤ d ∧
       ∀ z : Fin n → Fin q, Function.Surjective z →
         ∃ x ∈ C, ∃ s : Equiv.Perm (Fin q), wdist n q x (fun v => s (z v)) ≤ 0) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro N hN
  let S_surj : Finset (Fin n → Fin q) :=
    (Finset.univ : Finset (Fin n → Fin q)).filter (fun z => Function.Surjective z)
  let orb (z : Fin n → Fin q) : Finset (Fin n → Fin q) :=
    (Finset.univ : Finset (Equiv.Perm (Fin q))).image (fun s => fun v => s (z v))
  have horb_mem : ∀ z, z ∈ orb z := by
    intro z
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨1, rfl⟩
  have horb_sub : ∀ z ∈ S_surj, orb z ⊆ S_surj := by
    intro z hz w hw
    simp only [S_surj, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨s, rfl⟩ := hw
    intro c
    obtain ⟨v, hv⟩ := hz (s.symm c)
    exact ⟨v, by simp [hv]⟩
  have horb_eq : ∀ z1 z2, z2 ∈ orb z1 → orb z1 = orb z2 := by
    intro z1 z2 hz2
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and] at hz2
    obtain ⟨s0, rfl⟩ := hz2
    ext w
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨s * s0.symm, ?_⟩
      funext v
      simp
    · rintro ⟨s, rfl⟩
      refine ⟨s * s0, ?_⟩
      funext v
      simp
  have horb_card : ∀ z ∈ S_surj, (orb z).card = q.factorial := by
    intro z hz
    simp only [S_surj, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · intro s1 s2 hs
      apply Equiv.ext
      intro c
      obtain ⟨v, rfl⟩ := hz c
      exact congr_fun hs v
  let Orbits : Finset (Finset (Fin n → Fin q)) := S_surj.image orb
  have hS_eq : S_surj = Orbits.biUnion id := by
    ext z
    simp only [Orbits, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hz
      exact ⟨orb z, ⟨z, hz, rfl⟩, horb_mem z⟩
    · rintro ⟨O, ⟨z0, hz0, rfl⟩, hzo⟩
      exact horb_sub z0 hz0 hzo
  have hdisj : (Orbits : Set (Finset (Fin n → Fin q))).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    simp only [Finset.mem_coe, Orbits, Finset.mem_image] at hO1 hO2
    obtain ⟨z1, _, rfl⟩ := hO1
    obtain ⟨z2, _, rfl⟩ := hO2
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    have h1 : orb z1 = orb w := horb_eq z1 w hw1
    have h2 : orb z2 = orb w := horb_eq z2 w hw2
    exact hne (h1.trans h2.symm)
  have hN_eq : N = Orbits.card * q.factorial := by
    change S_surj.card = Orbits.card * q.factorial
    rw [hS_eq, Finset.card_biUnion hdisj]
    have hOcard : ∀ O ∈ Orbits, O.card = q.factorial := by
      intro O hO
      simp only [Orbits, Finset.mem_image] at hO
      obtain ⟨z, hz, rfl⟩ := hO
      exact horb_card z hz
    simp_rw [id_eq]
    rw [Finset.sum_congr rfl hOcard, Finset.sum_const, smul_eq_mul]
  have hOrbits_le : Orbits.card ≤ d := by
    have hfac : 0 < q.factorial := Nat.factorial_pos q
    rw [hN_eq] at hN
    exact Nat.le_of_mul_le_mul_right hN hfac
  let rep : Finset (Fin n → Fin q) → (Fin n → Fin q) :=
    fun O => if h : O.Nonempty then Classical.choose h else
      fun _ => ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hq2⟩
  refine ⟨Orbits.image rep, le_trans Finset.card_image_le hOrbits_le, ?_⟩
  intro z hz
  have hzS : z ∈ S_surj := by
    simp [S_surj, hz]
  have horb_in : orb z ∈ Orbits := Finset.mem_image_of_mem orb hzS
  have hne : (orb z).Nonempty := ⟨z, horb_mem z⟩
  have hmem : rep (orb z) ∈ orb z := by
    dsimp [rep]
    split_ifs
    exact Classical.choose_spec hne
  simp only [orb, Finset.mem_image, Finset.mem_univ, true_and] at hmem
  obtain ⟨s, hs⟩ := hmem
  refine ⟨rep (orb z), Finset.mem_image_of_mem rep horb_in, s, ?_⟩
  rw [← hs, wdist_self]

end PEqualNP.Outside.L_meta_62445

theorem PEqualNP.Outside.L_meta_62445 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q : Nat), 2 ≤ q → q < n →
  let V := Fin n
  let W := V → Fin q
  let words := fun (G : SimpleGraph V) =>
    (Finset.univ : Finset W).filter (fun z => ∀ i j, G.Adj i j → z i ≠ z j)
  ∀ (r : Nat) (B : ℚ), r < n → (q.factorial : ℚ) < B →
    let dist := fun (x z : W) => ((Finset.univ : Finset V).filter (fun v => x v ≠ z v)).card
    let score := fun (G : SimpleGraph V) (x : W) =>
      (words G).sum (fun z => B^(n-dist x z))
    let e := (q.factorial : ℚ)*B^(n-r-1)/2
    let vol := (Finset.range (r+1)).sum (fun j => Nat.choose n j * (q-1)^j)
    let N := ((Finset.univ : Finset W).filter (fun z => Function.Surjective z)).card
    let win := fun d : Nat =>
      ∃ (ask : Fin d → List ℚ → W) (accept : (Fin d → ℚ) → Bool),
        ∀ (G : SimpleGraph V) (y : Fin d → ℚ),
          (∀ j, |y j - score G (ask j ((List.ofFn y).take j.val))| ≤ e) →
          (accept y = true ↔ (words G).Nonempty)
    ∀ d : Nat,
      (win d ↔ ∃ C : Finset W, C.card ≤ d ∧ ∀ z : W, Function.Surjective z →
        ∃ x ∈ C, ∃ s : Equiv.Perm (Fin q), dist x (fun v => s (z v)) ≤ r) ∧
      (win d → N ≤ d*q.factorial*vol) ∧
      ((n*q+1)*((q^n+vol-1)/vol) ≤ d → win d) ∧
      (r = 0 → (win d ↔ N ≤ d*q.factorial))) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n q hq2 hqn V W words r B hrn hB dist score e vol N win d
  have hqfac_ge2 : (2 : ℚ) ≤ (q.factorial : ℚ) := by
    exact_mod_cast (by
      calc 2 = Nat.factorial 2 := by simp
      _ ≤ q.factorial := Nat.factorial_le hq2)
  have hB1 : 1 < B := by linarith
  have hB0 : 0 < B := by linarith
  have he0 : 0 ≤ e := by
    dsimp [e]
    positivity
  have hdist_eq : ∀ x z : W, dist x z = PEqualNP.Outside.L_meta_62445.wdist n q x z := by
    intro x z
    rfl
  have hwords_eq : ∀ G : SimpleGraph V, words G = PEqualNP.Outside.L_meta_62445.wwords n q G := by
    intro G
    rfl
  have hpart1 : win d ↔ ∃ C : Finset W, C.card ≤ d ∧ ∀ z : W, Function.Surjective z →
      ∃ x ∈ C, ∃ s : Equiv.Perm (Fin q), dist x (fun v => s (z v)) ≤ r := by
    constructor
    · rintro ⟨ask, accept, hwin⟩
      let y0 : Fin d → ℚ := fun _ => e
      let qx : Fin d → W := fun j => ask j ((List.ofFn y0).take j.val)
      have htop_words : words (⊤ : SimpleGraph V) = ∅ := by
        rw [hwords_eq]
        exact PEqualNP.Outside.L_meta_62445.wwords_top_empty n q hqn
      have htop_score : ∀ x, score (⊤ : SimpleGraph V) x = 0 := by
        intro x
        dsimp [score]
        rw [htop_words, Finset.sum_empty]
      have htop_y : ∀ j, |y0 j - score (⊤ : SimpleGraph V) (qx j)| ≤ e := by
        intro j
        rw [htop_score]
        simp only [y0, sub_zero, abs_of_nonneg he0, le_refl]
      have hacc_false : accept y0 ≠ true := by
        intro ht
        have hne := (hwin ⊤ y0 htop_y).mp ht
        rw [htop_words] at hne
        exact Finset.not_nonempty_empty hne
      let C : Finset W := (Finset.univ : Finset (Fin d)).image qx
      refine ⟨C, ?_, ?_⟩
      · exact le_trans Finset.card_image_le (by simp)
      · intro z hz
        by_contra hnocov
        push Not at hnocov
        let Gz := PEqualNP.Outside.L_meta_62445.graphOfWord n q z
        have hGz_words : words Gz = PEqualNP.Outside.L_meta_62445.wwords n q Gz := hwords_eq Gz
        have hGz_ne : (words Gz).Nonempty := by
          refine ⟨z, ?_⟩
          rw [hGz_words, PEqualNP.Outside.L_meta_62445.mem_wwords_graphOfWord n q z hz z]
          exact ⟨1, rfl⟩
        have hGz_card : (words Gz).card = q.factorial := by
          rw [hGz_words, PEqualNP.Outside.L_meta_62445.card_wwords_graphOfWord n q z hz]
        have hGz_y : ∀ j, |y0 j - score Gz (qx j)| ≤ e := by
          intro j
          have hxj_mem : qx j ∈ C := Finset.mem_image_of_mem qx (Finset.mem_univ j)
          have hterm : ∀ w ∈ words Gz, B ^ (n - dist (qx j) w) ≤ B ^ (n - r - 1) := by
            intro w hw
            rw [hGz_words, PEqualNP.Outside.L_meta_62445.mem_wwords_graphOfWord n q z hz w] at hw
            obtain ⟨s, rfl⟩ := hw
            have hdr : r + 1 ≤ dist (qx j) (fun v => s (z v)) := hnocov (qx j) hxj_mem s
            have hexp : n - dist (qx j) (fun v => s (z v)) ≤ n - r - 1 := by
              rw [Nat.sub_sub]
              exact Nat.sub_le_sub_left hdr n
            exact pow_le_pow_right₀ hB1.le hexp
          have hscore_nonneg : 0 ≤ score Gz (qx j) := by
            dsimp [score]
            exact Finset.sum_nonneg (fun _ _ => pow_nonneg hB0.le _)
          have hscore_le : score Gz (qx j) ≤ 2 * e := by
            calc
              score Gz (qx j) = (words Gz).sum (fun w => B ^ (n - dist (qx j) w)) := rfl
              _ ≤ (words Gz).sum (fun _ => B ^ (n - r - 1)) := Finset.sum_le_sum hterm
              _ = ((words Gz).card : ℚ) * B ^ (n - r - 1) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = (q.factorial : ℚ) * B ^ (n - r - 1) := by rw [hGz_card]
              _ = 2 * e := by dsimp [e]; ring
          dsimp [y0]
          rw [abs_le]
          constructor <;> linarith
        have hacc_true : accept y0 = true := (hwin Gz y0 hGz_y).mpr hGz_ne
        exact hacc_false hacc_true
    · rintro ⟨C, hCd, hCcov⟩
      obtain ⟨z0, hz0⟩ := PEqualNP.Outside.L_meta_62445.exists_surj_of_lt n q hq2 hqn
      obtain ⟨x0, hx0, _⟩ := hCcov z0 hz0
      let qvec : Fin d → W := fun j =>
        if hj : j.val < C.card then (C.equivFin.symm ⟨j.val, hj⟩).1 else x0
      have hqvec_hit : ∀ x ∈ C, ∃ j : Fin d, qvec j = x := by
        intro x hx
        let k := C.equivFin ⟨x, hx⟩
        refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hCd⟩, ?_⟩
        dsimp [qvec]
        split_ifs with hlt
        · dsimp [k]
          rw [Equiv.symm_apply_apply]
        · exfalso; exact hlt k.isLt
      refine ⟨fun j _ => qvec j, fun y => decide (∃ j : Fin d, e < y j), ?_⟩
      intro G y hy
      dsimp only
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj⟩
        by_contra hne
        have hmt : words G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hsc0 : score G (qvec j) = 0 := by
          dsimp [score]
          rw [hmt, Finset.sum_empty]
        have hyj := hy j
        dsimp only at hyj
        rw [hsc0, sub_zero, abs_le] at hyj
        linarith
      · intro hne
        rw [hwords_eq] at hne
        obtain ⟨z, hz_mem, hz_surj⟩ :=
          PEqualNP.Outside.L_meta_62445.exists_surjective_of_wwords_nonempty n q hqn G hne
        obtain ⟨x, hxC, s, hsdist⟩ := hCcov z hz_surj
        obtain ⟨j, hj⟩ := hqvec_hit x hxC
        let zs : W := fun v => s (z v)
        have hzs_mem : zs ∈ words G := by
          rw [hwords_eq]
          unfold PEqualNP.Outside.L_meta_62445.wwords at hz_mem ⊢
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz_mem ⊢
          intro a b hab
          exact s.injective.ne (hz_mem a b hab)
        have hpow_le : B ^ (n - r) ≤ B ^ (n - dist x zs) := by
          apply pow_le_pow_right₀ hB1.le
          exact Nat.sub_le_sub_left hsdist n
        have h2e_lt : 2 * e < B ^ (n - r) := by
          have hnr : n - r = (n - r - 1) + 1 :=
            (Nat.sub_add_cancel (Nat.sub_pos_of_lt hrn)).symm
          rw [hnr, pow_succ]
          have hpow_pos : 0 < B ^ (n - r - 1) := pow_pos hB0 _
          calc
            2 * e = (q.factorial : ℚ) * B ^ (n - r - 1) := by dsimp [e]; ring
            _ = B ^ (n - r - 1) * (q.factorial : ℚ) := mul_comm _ _
            _ < B ^ (n - r - 1) * B := mul_lt_mul_of_pos_left hB hpow_pos
        have hsingle_le : B ^ (n - dist x zs) ≤ score G x := by
          dsimp [score]
          exact Finset.single_le_sum (fun _ _ => pow_nonneg hB0.le _) hzs_mem
        have hyj := hy j
        dsimp only at hyj
        rw [hj, abs_le] at hyj
        refine ⟨j, ?_⟩
        linarith
  have hpart2 : win d → N ≤ d * q.factorial * vol := by
    intro hwin
    obtain ⟨C, hCd, hCcov⟩ := hpart1.mp hwin
    let S_surj : Finset W := (Finset.univ : Finset W).filter (fun z => Function.Surjective z)
    have hsub : S_surj ⊆ C.biUnion (fun x =>
        (Finset.univ : Finset (Equiv.Perm (Fin q))).biUnion (fun s =>
          (PEqualNP.Outside.L_meta_62445.ball n q x r).image (fun y v => s (y v)))) := by
      intro z hz
      simp only [S_surj, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨x, hxC, s, hsdist⟩ := hCcov z hz
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨x, hxC, s.symm, fun v => s (z v), ?_, ?_⟩
      · rw [PEqualNP.Outside.L_meta_62445.mem_ball, ← hdist_eq]
        exact hsdist
      · funext v
        exact s.symm_apply_apply (z v)
    calc
      N = S_surj.card := rfl
      _ ≤ (C.biUnion (fun x =>
            (Finset.univ : Finset (Equiv.Perm (Fin q))).biUnion (fun s =>
              (PEqualNP.Outside.L_meta_62445.ball n q x r).image (fun y v => s (y v))))).card :=
          Finset.card_le_card hsub
      _ ≤ C.sum (fun x => ((Finset.univ : Finset (Equiv.Perm (Fin q))).biUnion (fun s =>
            (PEqualNP.Outside.L_meta_62445.ball n q x r).image (fun y v => s (y v)))).card) :=
          Finset.card_biUnion_le
      _ ≤ C.sum (fun _ => q.factorial * vol) := by
          refine Finset.sum_le_sum ?_
          intro x _
          calc
            ((Finset.univ : Finset (Equiv.Perm (Fin q))).biUnion (fun s =>
                (PEqualNP.Outside.L_meta_62445.ball n q x r).image (fun y v => s (y v)))).card
              ≤ (Finset.univ : Finset (Equiv.Perm (Fin q))).sum (fun s =>
                  ((PEqualNP.Outside.L_meta_62445.ball n q x r).image (fun y v => s (y v))).card) :=
                Finset.card_biUnion_le
            _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin q))).sum (fun _ => vol) := by
                refine Finset.sum_le_sum ?_
                intro s _
                calc
                  ((PEqualNP.Outside.L_meta_62445.ball n q x r).image (fun y v => s (y v))).card
                    ≤ (PEqualNP.Outside.L_meta_62445.ball n q x r).card := Finset.card_image_le
                  _ = vol := PEqualNP.Outside.L_meta_62445.card_ball n q hq2 x r
            _ = q.factorial * vol := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                  smul_eq_mul]
      _ = C.card * (q.factorial * vol) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ d * (q.factorial * vol) := Nat.mul_le_mul_right _ hCd
      _ = d * q.factorial * vol := by ring
  refine ⟨hpart1, hpart2, ?_, ?_⟩
  · intro hd
    obtain ⟨C, hCcard, hCcov⟩ := PEqualNP.Outside.L_meta_62445.greedy_cover_exists n q r hq2
    rw [hpart1]
    refine ⟨C, le_trans hCcard hd, ?_⟩
    intro z _
    obtain ⟨x, hxC, hdx⟩ := hCcov z
    exact ⟨x, hxC, 1, by simpa [hdist_eq] using hdx⟩
  · intro hr0
    have hvol1 : vol = 1 := by
      dsimp [vol]
      rw [hr0]
      simp
    constructor
    · intro hwin
      have h := hpart2 hwin
      rw [hvol1, mul_one] at h
      exact h
    · intro hN
      rw [hpart1]
      obtain ⟨C, hCd, hCcov⟩ := PEqualNP.Outside.L_meta_62445.r_zero_cover n q d hq2 hN
      refine ⟨C, hCd, ?_⟩
      intro z hz
      obtain ⟨x, hxC, s, hdx⟩ := hCcov z hz
      exact ⟨x, hxC, s, by rw [hr0]; exact hdx⟩
