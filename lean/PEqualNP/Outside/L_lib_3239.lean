import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3239_aux

open Classical

abbrev W (n : ℕ) := Fin n → Fin 3

noncomputable def words {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (W n) :=
  (Finset.univ : Finset (W n)).filter (fun z => ∀ u v, G.Adj u v → z u ≠ z v)

noncomputable def query {n : ℕ} (G : SimpleGraph (Fin n)) (t : W n) : ℕ :=
  (words G).sum (fun z =>
    (2 : ℕ) ^ ((Finset.univ : Finset (Fin n)).filter (fun u => z u = t u)).card)

def same {n : ℕ} (b : ℕ) (G H : SimpleGraph (Fin n)) : Prop :=
  ∀ t : W n, query G t % (2 ^ b) = query H t % (2 ^ b)

def hasEdge {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ u v, G.Adj u v

noncomputable def indicator {n : ℕ} (G : SimpleGraph (Fin n)) (x : W n) : ℤ :=
  if x ∈ words G then (1 : ℤ) else 0

def m1Nat (a b : Fin 3) : ℕ := if a = b then 2 else 1

def m1Int (a b : Fin 3) : ℤ := if a = b then 2 else 1

def k1Int (a b : Fin 3) : ℤ := if a = b then 3 else -1

def dInt (a b : Fin 3) : ℤ := if a = b then 1 else 0

lemma k1_eq (a b : Fin 3) : k1Int a b = 4 * dInt a b + (-1 : ℤ) := by
  fin_cases a <;> fin_cases b <;> decide

lemma k1_mul_m1 (x z : Fin 3) :
    Finset.univ.sum (fun t : Fin 3 => k1Int x t * m1Int z t) = if x = z then 4 else 0 := by
  fin_cases x <;> fin_cases z <;> decide

lemma sum_m1Nat (b : Fin 3) :
    Finset.univ.sum (fun a : Fin 3 => m1Nat a b) = 4 := by
  fin_cases b <;> decide

lemma sum_m1Nat_pair (t0 t1 : Fin 3) :
    (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2)).sum
      (fun p => m1Nat p.1 t0 * m1Nat p.2 t1) = if t0 = t1 then 10 else 11 := by
  fin_cases t0 <;> fin_cases t1 <;> decide

lemma pow_card_eq_prod_m1Nat {n : ℕ} (z t : W n) :
    (2 : ℕ) ^ ((Finset.univ : Finset (Fin n)).filter (fun u => z u = t u)).card =
    Finset.univ.prod (fun u : Fin n => m1Nat (z u) (t u)) := by
  have h1 : Finset.univ.prod (fun u : Fin n => m1Nat (z u) (t u)) =
      (Finset.univ.filter (fun u : Fin n => z u = t u)).prod (fun _ => (2 : ℕ)) *
      (Finset.univ.filter (fun u : Fin n => ¬ z u = t u)).prod (fun _ => (1 : ℕ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun u => z u = t u) (f := fun u => m1Nat (z u) (t u))]
    congr 1
    · refine Finset.prod_congr rfl fun u hu => ?_
      have hzu : z u = t u := (Finset.mem_filter.mp hu).2
      simp [m1Nat, hzu]
    · refine Finset.prod_congr rfl fun u hu => ?_
      have hzu : ¬ z u = t u := (Finset.mem_filter.mp hu).2
      simp [m1Nat, hzu]
  rw [h1, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma pow_card_eq_prod_m1Int {n : ℕ} (z t : W n) :
    (((2 : ℕ) ^ ((Finset.univ : Finset (Fin n)).filter (fun u => z u = t u)).card : ℕ) : ℤ) =
    Finset.univ.prod (fun u : Fin n => m1Int (z u) (t u)) := by
  rw [pow_card_eq_prod_m1Nat, Nat.cast_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  unfold m1Nat m1Int
  split_ifs <;> rfl

def kTensor {n : ℕ} (x t : W n) : ℤ :=
  Finset.univ.prod (fun u : Fin n => k1Int (x u) (t u))

lemma sum_kTensor_query {n : ℕ} (G : SimpleGraph (Fin n)) (x : W n) :
    Finset.univ.sum (fun t : W n => kTensor x t * (query G t : ℤ)) =
    (4 : ℤ) ^ n * indicator G x := by
  have hq : ∀ t : W n, (query G t : ℤ) =
      (words G).sum (fun z => Finset.univ.prod (fun u : Fin n => m1Int (z u) (t u))) := by
    intro t
    unfold query
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun z _ => pow_card_eq_prod_m1Int z t
  calc
    Finset.univ.sum (fun t : W n => kTensor x t * (query G t : ℤ))
      = Finset.univ.sum (fun t : W n =>
          (words G).sum (fun z => kTensor x t * Finset.univ.prod (fun u : Fin n => m1Int (z u) (t u)))) := by
        refine Finset.sum_congr rfl fun t _ => by rw [hq t, Finset.mul_sum]
    _ = (words G).sum (fun z =>
          Finset.univ.sum (fun t : W n =>
            Finset.univ.prod (fun u : Fin n => k1Int (x u) (t u) * m1Int (z u) (t u)))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ => ?_
        unfold kTensor
        rw [Finset.prod_mul_distrib]
    _ = (words G).sum (fun z =>
          Finset.univ.prod (fun u : Fin n =>
            Finset.univ.sum (fun a : Fin 3 => k1Int (x u) a * m1Int (z u) a))) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        exact (Fintype.prod_sum (fun (u : Fin n) (a : Fin 3) => k1Int (x u) a * m1Int (z u) a)).symm
    _ = (words G).sum (fun z => if z = x then (4 : ℤ) ^ n else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have h1 : Finset.univ.prod (fun u : Fin n =>
            Finset.univ.sum (fun a : Fin 3 => k1Int (x u) a * m1Int (z u) a)) =
            Finset.univ.prod (fun u : Fin n => if x u = z u then (4 : ℤ) else 0) :=
          Finset.prod_congr rfl fun u _ => k1_mul_m1 (x u) (z u)
        rw [h1]
        by_cases hzx : z = x
        · subst hzx
          simp
        · simp only [hzx, ite_false]
          have hex : ∃ u : Fin n, x u ≠ z u := by
            by_contra hall
            push Not at hall
            exact hzx (funext fun u => (hall u).symm)
          rcases hex with ⟨u₀, hu₀⟩
          refine Finset.prod_eq_zero (Finset.mem_univ u₀) ?_
          simp [hu₀]
    _ = (4 : ℤ) ^ n * indicator G x := by
        rw [Finset.sum_ite_eq']
        unfold indicator
        split_ifs <;> ring

lemma query_color_perm {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin 3)) (t : W n) :
    query G (fun u => σ (t u)) = query G t := by
  unfold query
  symm
  refine Finset.sum_bij (fun z _ => fun u => σ (z u)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [words, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    intro u v hadj
    exact fun h => hz u v hadj (σ.injective h)
  · intro z₁ _ z₂ _ heq
    funext u
    exact σ.injective (congrFun heq u)
  · intro z' hz'
    simp only [words, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
    refine ⟨fun u => σ⁻¹ (z' u), ?_, funext fun u => by simp⟩
    simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]
    intro u v hadj
    exact fun h => hz' u v hadj (σ⁻¹.injective h)
  · intro z _
    congr 1
    apply congrArg Finset.card
    ext u
    simp [σ.injective.eq_iff]

lemma sum_one_site_query {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (a : Fin 3) :
    Finset.univ.sum (fun t : W n => dInt a (t u) * (query G t : ℤ)) =
    Finset.univ.sum (fun t : W n => dInt 0 (t u) * (query G t : ℤ)) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap a 0
  let eW : W n ≃ W n := {
    toFun := fun t v => σ (t v)
    invFun := fun t v => σ⁻¹ (t v)
    left_inv := fun t => funext fun v => by simp
    right_inv := fun t => funext fun v => by simp
  }
  refine Fintype.sum_equiv eW _ _ fun t => ?_
  have hq : query G (eW t) = query G t := query_color_perm G σ t
  have hd : dInt a (t u) = dInt 0 (eW t u) := by
    change dInt a (t u) = dInt 0 (σ (t u))
    unfold dInt
    have hiff : a = t u ↔ 0 = σ (t u) := by
      constructor
      · intro h; rw [← h]; simp [σ]
      · intro h
        have h1 : σ a = σ (t u) := by rw [← h]; simp [σ]
        exact σ.injective h1
    by_cases h : a = t u
    · simp [h, hiff.mp h]
    · have hn' : ¬ 0 = σ (t u) := fun h' => h (hiff.mpr h')
      simp [h, hn']
  rw [hq, hd]

def c0 {n : ℕ} (x t : W n) : ℤ :=
  ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => 2 ≤ S.card)).sum (fun S =>
    (-1 : ℤ) ^ (n - S.card) * (4 : ℤ) ^ (S.card - 2) *
      (S.prod (fun u => dInt (x u) (t u)) - S.prod (fun u => dInt 0 (t u))))

lemma kTensor_expand {n : ℕ} (x t : W n) :
    kTensor x t = (Finset.univ : Finset (Fin n)).powerset.sum (fun S =>
      (-1 : ℤ) ^ (n - S.card) * (4 : ℤ) ^ S.card * S.prod (fun u => dInt (x u) (t u))) := by
  unfold kTensor
  have h1 : Finset.univ.prod (fun u : Fin n => k1Int (x u) (t u)) =
      Finset.univ.prod (fun u : Fin n => (4 * dInt (x u) (t u) + (-1 : ℤ))) :=
    Finset.prod_congr rfl fun u _ => k1_eq (x u) (t u)
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSsub : S ⊆ (Finset.univ : Finset (Fin n)) := Finset.mem_powerset.mp hS
  have hcard : ((Finset.univ : Finset (Fin n)) \ S).card = n - S.card := by
    rw [Finset.card_sdiff]
    have hinter : S ∩ Finset.univ = S := Finset.inter_univ S
    rw [hinter, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, hcard]
  ring

lemma sixteen_mul_c0 {n : ℕ} (_hn : 2 ≤ n) (x t : W n) :
    16 * c0 x t = (kTensor x t - kTensor (fun _ => 0) t) -
      (-1 : ℤ) ^ (n - 1) * 4 *
        Finset.univ.sum (fun u : Fin n => dInt (x u) (t u) - dInt 0 (t u)) := by
  have hdiff : kTensor x t - kTensor (fun _ => 0) t =
      (Finset.univ : Finset (Fin n)).powerset.sum (fun S =>
        (-1 : ℤ) ^ (n - S.card) * (4 : ℤ) ^ S.card *
          (S.prod (fun u => dInt (x u) (t u)) - S.prod (fun u => dInt 0 (t u)))) := by
    rw [kTensor_expand x t, kTensor_expand (fun _ => 0) t, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  let f : Finset (Fin n) → ℤ := fun S =>
    (-1 : ℤ) ^ (n - S.card) * (4 : ℤ) ^ S.card *
      (S.prod (fun u => dInt (x u) (t u)) - S.prod (fun u => dInt 0 (t u)))
  have hsplit : (Finset.univ : Finset (Fin n)).powerset.sum f =
      ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => 2 ≤ S.card)).sum f +
      ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => ¬ 2 ≤ S.card)).sum f := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hge2 : ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => 2 ≤ S.card)).sum f =
      16 * c0 x t := by
    unfold c0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have h2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2
    have hpow : (4 : ℤ) ^ S.card = 16 * (4 : ℤ) ^ (S.card - 2) := by
      have hexp : S.card = 2 + (S.card - 2) := by omega
      conv_lhs => rw [hexp, pow_add]
      norm_num
    simp only [f, hpow]
    ring
  have hlt2 : ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => ¬ 2 ≤ S.card)).sum f =
      (-1 : ℤ) ^ (n - 1) * 4 *
        Finset.univ.sum (fun u : Fin n => dInt (x u) (t u) - dInt 0 (t u)) := by
    have h0 : f ∅ = 0 := by simp [f]
    have hlt_eq : ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => ¬ 2 ≤ S.card)).sum f =
        ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card = 1)).sum f := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
        exact ⟨hS.1, by omega⟩
      · intro S hS hnot1
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS hnot1
        have hne1 : S.card ≠ 1 := fun h1 => hnot1 ⟨hS.1, h1⟩
        have hc0 : S.card = 0 := by omega
        have hSe : S = ∅ := Finset.card_eq_zero.mp hc0
        rw [hSe]
        simp
    rw [hlt_eq]
    have hsing : ((Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card = 1)).sum f =
        Finset.univ.sum (fun u : Fin n => f {u}) := by
      symm
      refine Finset.sum_bij (fun (u : Fin n) _ => ({u} : Finset (Fin n))) ?_ ?_ ?_ ?_
      · intro u _
        simp
      · intro u₁ _ u₂ _ heq
        exact Finset.singleton_injective heq
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        rcases Finset.card_eq_one.mp hS.2 with ⟨u, rfl⟩
        exact ⟨u, Finset.mem_univ u, rfl⟩
      · intro _ _; rfl
    rw [hsing, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [f, Finset.card_singleton, Finset.prod_singleton, pow_one]
  have hcomb : kTensor x t - kTensor (fun _ => 0) t =
      16 * c0 x t + (-1 : ℤ) ^ (n - 1) * 4 *
        Finset.univ.sum (fun u : Fin n => dInt (x u) (t u) - dInt 0 (t u)) := by
    rw [hdiff]
    change (Finset.univ : Finset (Fin n)).powerset.sum f = _
    rw [hsplit, hge2, hlt2]
  linarith

lemma sum_c0_query {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (x : W n) :
    Finset.univ.sum (fun t : W n => c0 x t * (query G t : ℤ)) =
    (4 : ℤ) ^ (n - 2) * (indicator G x - indicator G (fun _ => 0)) := by
  have h16 : 16 * Finset.univ.sum (fun t : W n => c0 x t * (query G t : ℤ)) =
      16 * ((4 : ℤ) ^ (n - 2) * (indicator G x - indicator G (fun _ => 0))) := by
    have hmul : 16 * Finset.univ.sum (fun t : W n => c0 x t * (query G t : ℤ)) =
        Finset.univ.sum (fun t : W n => (16 * c0 x t) * (query G t : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hmul]
    have hsub : Finset.univ.sum (fun t : W n => (16 * c0 x t) * (query G t : ℤ)) =
        Finset.univ.sum (fun t : W n => (kTensor x t - kTensor (fun _ => 0) t) * (query G t : ℤ)) -
        (-1 : ℤ) ^ (n - 1) * 4 * Finset.univ.sum (fun u : Fin n =>
          Finset.univ.sum (fun t : W n => (dInt (x u) (t u) - dInt 0 (t u)) * (query G t : ℤ))) := by
      have hstep : Finset.univ.sum (fun t : W n => (16 * c0 x t) * (query G t : ℤ)) =
          Finset.univ.sum (fun t : W n => (kTensor x t - kTensor (fun _ => 0) t) * (query G t : ℤ)) -
          Finset.univ.sum (fun t : W n =>
            ((-1 : ℤ) ^ (n - 1) * 4 * Finset.univ.sum (fun u : Fin n => dInt (x u) (t u) - dInt 0 (t u))) *
              (query G t : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [sixteen_mul_c0 hn x t]
        ring
      rw [hstep]
      congr 1
      calc
        Finset.univ.sum (fun t : W n =>
            ((-1 : ℤ) ^ (n - 1) * 4 * Finset.univ.sum (fun u : Fin n => dInt (x u) (t u) - dInt 0 (t u))) *
              (query G t : ℤ))
          = (-1 : ℤ) ^ (n - 1) * 4 * Finset.univ.sum (fun t : W n =>
              Finset.univ.sum (fun u : Fin n => (dInt (x u) (t u) - dInt 0 (t u)) * (query G t : ℤ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [mul_assoc, Finset.sum_mul]
        _ = (-1 : ℤ) ^ (n - 1) * 4 * Finset.univ.sum (fun u : Fin n =>
              Finset.univ.sum (fun t : W n => (dInt (x u) (t u) - dInt 0 (t u)) * (query G t : ℤ))) := by
            rw [Finset.sum_comm]
    rw [hsub]
    have hzero1 : Finset.univ.sum (fun u : Fin n =>
        Finset.univ.sum (fun t : W n => (dInt (x u) (t u) - dInt 0 (t u)) * (query G t : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      have hs : Finset.univ.sum (fun t : W n => (dInt (x u) (t u) - dInt 0 (t u)) * (query G t : ℤ)) =
          Finset.univ.sum (fun t : W n => dInt (x u) (t u) * (query G t : ℤ)) -
          Finset.univ.sum (fun t : W n => dInt 0 (t u) * (query G t : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hs, sum_one_site_query G u (x u), sub_self]
    rw [hzero1, mul_zero, sub_zero]
    have hmain : Finset.univ.sum (fun t : W n => (kTensor x t - kTensor (fun _ => 0) t) * (query G t : ℤ)) =
        (4 : ℤ) ^ n * (indicator G x - indicator G (fun _ => 0)) := by
      have hs : Finset.univ.sum (fun t : W n => (kTensor x t - kTensor (fun _ => 0) t) * (query G t : ℤ)) =
          Finset.univ.sum (fun t : W n => kTensor x t * (query G t : ℤ)) -
          Finset.univ.sum (fun t : W n => kTensor (fun _ => 0) t * (query G t : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hs, sum_kTensor_query G x, sum_kTensor_query G (fun _ => 0)]
      ring
    rw [hmain]
    have hpow : (4 : ℤ) ^ n = 16 * (4 : ℤ) ^ (n - 2) := by
      have hexp : n = 2 + (n - 2) := by omega
      conv_lhs => rw [hexp, pow_add]
      norm_num
    rw [hpow]
    ring
  linarith

lemma query_bot {n : ℕ} (t : W n) : query (⊥ : SimpleGraph (Fin n)) t = 4 ^ n := by
  unfold query
  have hw : words (⊥ : SimpleGraph (Fin n)) = Finset.univ := by
    ext z
    simp [words]
  rw [hw]
  calc
    Finset.univ.sum (fun z : W n =>
        (2 : ℕ) ^ ((Finset.univ : Finset (Fin n)).filter (fun u => z u = t u)).card)
      = Finset.univ.sum (fun z : W n => Finset.univ.prod (fun u : Fin n => m1Nat (z u) (t u))) :=
        Finset.sum_congr rfl fun z _ => pow_card_eq_prod_m1Nat z t
    _ = Finset.univ.prod (fun u : Fin n => Finset.univ.sum (fun a : Fin 3 => m1Nat a (t u))) :=
        (Fintype.prod_sum (fun (u : Fin n) (a : Fin 3) => m1Nat a (t u))).symm
    _ = Finset.univ.prod (fun _ : Fin n => (4 : ℕ)) :=
        Finset.prod_congr rfl fun u _ => sum_m1Nat (t u)
    _ = 4 ^ n := by simp

lemma query_le_four_pow {n : ℕ} (G : SimpleGraph (Fin n)) (t : W n) :
    query G t ≤ 4 ^ n := by
  rw [← query_bot t]
  unfold query
  refine Finset.sum_le_sum_of_subset ?_
  intro z _
  simp [words]

def singleEdge {n : ℕ} (u₀ u₁ : Fin n) (hne : u₀ ≠ u₁) : SimpleGraph (Fin n) where
  Adj a b := (a = u₀ ∧ b = u₁) ∨ (a = u₁ ∧ b = u₀)
  symm := ⟨fun a b hab => by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun a ha => by rcases ha with ⟨rfl, h⟩ | ⟨rfl, h⟩; exact hne h; exact hne h.symm⟩

lemma query_singleEdge {n : ℕ} (u₀ u₁ : Fin n) (hne : u₀ ≠ u₁) (t : W n) :
    query (singleEdge u₀ u₁ hne) t = (if t u₀ = t u₁ then 10 else 11) * 4 ^ (n - 2) := by
  let R := { u : Fin n // u ≠ u₀ ∧ u ≠ u₁ }
  have hRcard : Fintype.card R = n - 2 := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter (fun u : Fin n => u ≠ u₀ ∧ u ≠ u₁)) =
        (Finset.univ : Finset (Fin n)) \ ({u₀, u₁} : Finset (Fin n)) := by
      ext u
      simp
    rw [heq, Finset.card_sdiff]
    have hinter : ({u₀, u₁} : Finset (Fin n)) ∩ Finset.univ = {u₀, u₁} := Finset.inter_univ _
    rw [hinter, Finset.card_univ, Fintype.card_fin, Finset.card_pair hne]
  let eW : W n ≃ (Fin 3 × Fin 3) × (R → Fin 3) := {
    toFun := fun z => ((z u₀, z u₁), fun r => z r.1)
    invFun := fun p u =>
      if h0 : u = u₀ then p.1.1
      else if h1 : u = u₁ then p.1.2
      else p.2 ⟨u, h0, h1⟩
    left_inv := fun z => funext fun u => by
      by_cases h0 : u = u₀
      · subst h0; simp
      · by_cases h1 : u = u₁
        · subst h1; simp [h0]
        · simp [h0, h1]
    right_inv := fun ⟨⟨a, b⟩, f⟩ => by
      refine Prod.ext (Prod.ext ?_ ?_) (funext fun ⟨u, hu0, hu1⟩ => ?_)
      · simp
      · simp [hne.symm]
      · simp [hu0, hu1]
  }
  have hprod_split : ∀ z : W n,
      Finset.univ.prod (fun u : Fin n => m1Nat (z u) (t u)) =
      (m1Nat (z u₀) (t u₀) * m1Nat (z u₁) (t u₁)) *
        Finset.univ.prod (fun r : R => m1Nat (z r.1) (t r.1)) := by
    intro z
    have hU : (Finset.univ : Finset (Fin n)) =
        ({u₀, u₁} : Finset (Fin n)) ∪ (Finset.univ.filter (fun u : Fin n => u ≠ u₀ ∧ u ≠ u₁)) := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, true_and, true_iff]
      tauto
    have hdisj : Disjoint ({u₀, u₁} : Finset (Fin n))
        (Finset.univ.filter (fun u : Fin n => u ≠ u₀ ∧ u ≠ u₁)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at hu1 hu2
      rcases hu1 with rfl | rfl
      · exact hu2.1 rfl
      · exact hu2.2 rfl
    conv_lhs => rw [hU]
    rw [Finset.prod_union hdisj, Finset.prod_pair hne]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.filter (fun u : Fin n => u ≠ u₀ ∧ u ≠ u₁))
      (p := fun u => u ≠ u₀ ∧ u ≠ u₁) (fun _ => by simp)]
  have hw_iff : ∀ z : W n, z ∈ words (singleEdge u₀ u₁ hne) ↔ z u₀ ≠ z u₁ := by
    intro z
    unfold words
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, singleEdge]
    constructor
    · intro h
      exact h u₀ u₁ (Or.inl ⟨rfl, rfl⟩)
    · intro h a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.symm
  unfold query
  calc
    (words (singleEdge u₀ u₁ hne)).sum (fun z =>
        (2 : ℕ) ^ ((Finset.univ : Finset (Fin n)).filter (fun u => z u = t u)).card)
      = (words (singleEdge u₀ u₁ hne)).sum (fun z =>
          Finset.univ.prod (fun u : Fin n => m1Nat (z u) (t u))) :=
        Finset.sum_congr rfl fun z _ => pow_card_eq_prod_m1Nat z t
    _ = ((Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2)) ×ˢ
          (Finset.univ : Finset (R → Fin 3))).sum (fun q =>
          (m1Nat q.1.1 (t u₀) * m1Nat q.1.2 (t u₁)) *
            Finset.univ.prod (fun r : R => m1Nat (q.2 r) (t r.1))) := by
        refine Finset.sum_bij (fun z _ => eW z) ?_ ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          exact (hw_iff z).mp hz
        · intro z₁ _ z₂ _ heq; exact eW.injective heq
        · intro q hq
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hq
          refine ⟨eW.symm q, ?_, eW.apply_symm_apply q⟩
          rw [hw_iff]
          have h0 : eW.symm q u₀ = q.1.1 := by simp [eW]
          have h1 : eW.symm q u₁ = q.1.2 := by simp [eW, hne.symm]
          rw [h0, h1]
          exact hq
        · intro z _
          exact hprod_split z
    _ = ((Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2)).sum
            (fun p => m1Nat p.1 (t u₀) * m1Nat p.2 (t u₁))) *
          (Finset.univ.sum (fun f : R → Fin 3 =>
            Finset.univ.prod (fun r : R => m1Nat (f r) (t r.1)))) := by
        rw [Finset.sum_product]
        have hstep : (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2)).sum (fun p =>
            Finset.univ.sum (fun f : R → Fin 3 =>
              (m1Nat p.1 (t u₀) * m1Nat p.2 (t u₁)) *
                Finset.univ.prod (fun r : R => m1Nat (f r) (t r.1)))) =
            (Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 ≠ p.2)).sum (fun p =>
              (m1Nat p.1 (t u₀) * m1Nat p.2 (t u₁)) *
                Finset.univ.sum (fun f : R → Fin 3 =>
                  Finset.univ.prod (fun r : R => m1Nat (f r) (t r.1)))) :=
          Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        rw [hstep, ← Finset.sum_mul]
    _ = (if t u₀ = t u₁ then 10 else 11) * 4 ^ (n - 2) := by
        rw [sum_m1Nat_pair (t u₀) (t u₁)]
        congr 1
        rw [← Fintype.prod_sum (fun (r : R) (a : Fin 3) => m1Nat a (t r.1))]
        calc
          Finset.univ.prod (fun r : R => Finset.univ.sum (fun a : Fin 3 => m1Nat a (t r.1)))
            = Finset.univ.prod (fun _ : R => (4 : ℕ)) :=
              Finset.prod_congr rfl fun r _ => sum_m1Nat (t r.1)
          _ = 4 ^ Fintype.card R := by simp
          _ = 4 ^ (n - 2) := by rw [hRcard]

def query3Comp (e01 e02 e12 : Bool) (t : Fin 3 → Fin 3) : ℕ :=
  (Finset.univ.filter (fun z : Fin 3 → Fin 3 =>
    (e01 = true → z 0 ≠ z 1) ∧ (e02 = true → z 0 ≠ z 2) ∧ (e12 = true → z 1 ≠ z 2))).sum
    (fun z => (2 : ℕ) ^ ((Finset.univ : Finset (Fin 3)).filter (fun u => z u = t u)).card)

lemma query3_mod8_nonzero :
    ∀ e01 e02 e12 : Bool, (e01 = true ∨ e02 = true ∨ e12 = true) →
      query3Comp e01 e02 e12 (fun _ => 0) % 8 ≠ 0 ∨
      query3Comp e01 e02 e12 (fun i => i) % 8 ≠ 0 := by
  decide

lemma query_fin3_eq_comp (H : SimpleGraph (Fin 3)) (t : W 3) :
    query H t = query3Comp (decide (H.Adj 0 1)) (decide (H.Adj 0 2)) (decide (H.Adj 1 2)) t := by
  unfold query query3Comp
  refine Finset.sum_congr ?_ fun z _ => rfl
  ext z
  simp only [words, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun h01 => h 0 1 h01, fun h02 => h 0 2 h02, fun h12 => h 1 2 h12⟩
  · rintro ⟨h01, h02, h12⟩ u v huv
    fin_cases u <;> fin_cases v
    · exact absurd huv (H.loopless.irrefl _)
    · exact h01 huv
    · exact h02 huv
    · exact (h01 (H.symm.symm _ _ huv)).symm
    · exact absurd huv (H.loopless.irrefl _)
    · exact h12 huv
    · exact (h02 (H.symm.symm _ _ huv)).symm
    · exact (h12 (H.symm.symm _ _ huv)).symm
    · exact absurd huv (H.loopless.irrefl _)

lemma n3_no_collide_bot (H : SimpleGraph (Fin 3)) (hH : hasEdge H) (hs : same 3 ⊥ H) : False := by
  have he : decide (H.Adj 0 1) = true ∨ decide (H.Adj 0 2) = true ∨ decide (H.Adj 1 2) = true := by
    rcases hH with ⟨u, v, huv⟩
    simp only [decide_eq_true_eq]
    fin_cases u <;> fin_cases v
    · exact absurd huv (H.loopless.irrefl _)
    · exact Or.inl huv
    · exact Or.inr (Or.inl huv)
    · exact Or.inl (H.symm.symm _ _ huv)
    · exact absurd huv (H.loopless.irrefl _)
    · exact Or.inr (Or.inr huv)
    · exact Or.inr (Or.inl (H.symm.symm _ _ huv))
    · exact Or.inr (Or.inr (H.symm.symm _ _ huv))
    · exact absurd huv (H.loopless.irrefl _)
  have h1 := hs (fun _ => 0)
  have h2 := hs (fun i => i)
  rw [query_bot, query_fin3_eq_comp] at h1 h2
  rcases query3_mod8_nonzero _ _ _ he with hne1 | hne2
  · exact hne1 h1.symm
  · exact hne2 h2.symm

def k4Graph (n : ℕ) (_hn : 4 ≤ n) : SimpleGraph (Fin n) where
  Adj u v := u.val < 4 ∧ v.val < 4 ∧ u ≠ v
  symm := ⟨fun _ _ ⟨hu, hv, hne⟩ => ⟨hv, hu, hne.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne⟩ => hne rfl⟩

lemma words_k4Graph_empty (n : ℕ) (hn : 4 ≤ n) : words (k4Graph n hn) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  unfold words at hz
  rw [Finset.mem_filter] at hz
  have hz' := hz.2
  simp only [k4Graph] at hz'
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let v3 : Fin n := ⟨3, by omega⟩
  have h01 : z v0 ≠ z v1 := hz' v0 v1 ⟨by dsimp [v0]; omega, by dsimp [v1]; omega, by simp [v0, v1]⟩
  have h02 : z v0 ≠ z v2 := hz' v0 v2 ⟨by dsimp [v0]; omega, by dsimp [v2]; omega, by simp [v0, v2]⟩
  have h03 : z v0 ≠ z v3 := hz' v0 v3 ⟨by dsimp [v0]; omega, by dsimp [v3]; omega, by simp [v0, v3]⟩
  have h12 : z v1 ≠ z v2 := hz' v1 v2 ⟨by dsimp [v1]; omega, by dsimp [v2]; omega, by simp [v1, v2]⟩
  have h13 : z v1 ≠ z v3 := hz' v1 v3 ⟨by dsimp [v1]; omega, by dsimp [v3]; omega, by simp [v1, v3]⟩
  have h23 : z v2 ≠ z v3 := hz' v2 v3 ⟨by dsimp [v2]; omega, by dsimp [v3]; omega, by simp [v2, v3]⟩
  have a0 := z v0; have a1 := z v1; have a2 := z v2; have a3 := z v3
  revert h01 h02 h03 h12 h13 h23
  generalize z v0 = c0; generalize z v1 = c1; generalize z v2 = c2; generalize z v3 = c3
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> decide

lemma main_aux (n b : ℕ) (hn : 3 ≤ n) :
    (∀ d : ℕ, (∃ c : W n → W n → ℤ, ∀ (G : SimpleGraph (Fin n)) (x : W n),
      (Finset.univ : Finset (W n)).sum (fun t => c x t * (query G t : ℤ)) =
        (d : ℤ) * (indicator G x - indicator G (fun _ => 0))) ↔ 4 ^ (n - 2) ∣ d) ∧
    ((∀ G H : SimpleGraph (Fin n), hasEdge G → hasEdge H → same b G H →
      words G = words H) ↔ 2 * (n - 2) + 1 ≤ b) ∧
    ((∀ G H : SimpleGraph (Fin n), same b G H → words G = words H) ↔
      (if n = 3 then 2 * (n - 2) + 1 else 2 * n + 1) ≤ b) := by
  have hn2 : 2 ≤ n := by omega
  let u0 : Fin n := ⟨0, by omega⟩
  let u1 : Fin n := ⟨1, by omega⟩
  let u2 : Fin n := ⟨2, by omega⟩
  have h01 : u0 ≠ u1 := by intro h; have := congrArg Fin.val h; simp [u0, u1] at this
  have h02 : u0 ≠ u2 := by intro h; have := congrArg Fin.val h; simp [u0, u2] at this
  have h12 : u1 ≠ u2 := by intro h; have := congrArg Fin.val h; simp [u1, u2] at this
  have hPart1 : ∀ d : ℕ, (∃ c : W n → W n → ℤ, ∀ (G : SimpleGraph (Fin n)) (x : W n),
      (Finset.univ : Finset (W n)).sum (fun t => c x t * (query G t : ℤ)) =
        (d : ℤ) * (indicator G x - indicator G (fun _ => 0))) ↔ 4 ^ (n - 2) ∣ d := by
    intro d
    constructor
    · rintro ⟨c, hc⟩
      let G := singleEdge u0 u1 h01
      let x : W n := fun u => if u = u1 then 1 else 0
      have hx_in : x ∈ words G := by
        simp only [words, Finset.mem_filter, Finset.mem_univ, true_and, G, singleEdge]
        intro a b hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [x, h01]
        · simp [x, h01]
      have h0_out : (fun _ : Fin n => (0 : Fin 3)) ∉ words G := by
        simp only [words, Finset.mem_filter, Finset.mem_univ, true_and, G, singleEdge]
        intro h
        exact h u0 u1 (Or.inl ⟨rfl, rfl⟩) rfl
      have hspec := hc G x
      simp only [indicator, hx_in, h0_out, ite_true, ite_false, sub_zero, mul_one] at hspec
      have hdvd : ((4 ^ (n - 2) : ℕ) : ℤ) ∣ (d : ℤ) := by
        rw [← hspec]
        refine Finset.dvd_sum fun t _ => ?_
        have hqt := query_singleEdge u0 u1 h01 t
        rw [show query G t = (if t u0 = t u1 then 10 else 11) * 4 ^ (n - 2) from hqt,
          Nat.cast_mul]
        exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      exact Int.natCast_dvd_natCast.mp hdvd
    · rintro ⟨q, rfl⟩
      refine ⟨fun x t => (q : ℤ) * c0 x t, fun G x => ?_⟩
      calc
        Finset.univ.sum (fun t : W n => ((q : ℤ) * c0 x t) * (query G t : ℤ))
          = (q : ℤ) * Finset.univ.sum (fun t : W n => c0 x t * (query G t : ℤ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
        _ = (q : ℤ) * ((4 : ℤ) ^ (n - 2) * (indicator G x - indicator G (fun _ => 0))) := by
            rw [sum_c0_query hn2 G x]
        _ = ((4 ^ (n - 2) * q : ℕ) : ℤ) * (indicator G x - indicator G (fun _ => 0)) := by
            push_cast
            ring
  have hPart2_rev : 2 * (n - 2) + 1 ≤ b →
      ∀ G H : SimpleGraph (Fin n), hasEdge G → hasEdge H → same b G H → words G = words H := by
    intro hb G H hG hH hsame
    have h0G : indicator G (fun _ => 0) = 0 := by
      unfold indicator
      have hnot : (fun _ : Fin n => (0 : Fin 3)) ∉ words G := by
        rcases hG with ⟨u, v, huv⟩
        simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h; exact h u v huv rfl
      simp [hnot]
    have h0H : indicator H (fun _ => 0) = 0 := by
      unfold indicator
      have hnot : (fun _ : Fin n => (0 : Fin 3)) ∉ words H := by
        rcases hH with ⟨u, v, huv⟩
        simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h; exact h u v huv rfl
      simp [hnot]
    ext x
    have h1 := sum_c0_query hn2 G x
    have h2 := sum_c0_query hn2 H x
    rw [h0G, sub_zero] at h1
    rw [h0H, sub_zero] at h2
    have hdiff : (4 : ℤ) ^ (n - 2) * (indicator G x - indicator H x) =
        Finset.univ.sum (fun t : W n => c0 x t * ((query G t : ℤ) - (query H t : ℤ))) := by
      have hs : Finset.univ.sum (fun t : W n => c0 x t * ((query G t : ℤ) - (query H t : ℤ))) =
          Finset.univ.sum (fun t : W n => c0 x t * (query G t : ℤ)) -
          Finset.univ.sum (fun t : W n => c0 x t * (query H t : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hs, h1, h2]
      ring
    have hdvd_b : ((2 ^ b : ℕ) : ℤ) ∣ (4 : ℤ) ^ (n - 2) * (indicator G x - indicator H x) := by
      rw [hdiff]
      refine Finset.dvd_sum fun t _ => dvd_mul_of_dvd_right ?_ _
      have hmod := hsame t
      have hsub : ((query G t : ℤ) - (query H t : ℤ)) % (2 ^ b : ℕ) = 0 := by
        rw [Int.sub_emod]
        have hm1 : (query G t : ℤ) % (2 ^ b : ℕ) = ((query G t % 2 ^ b : ℕ) : ℤ) := by
          exact_mod_cast rfl
        have hm2 : (query H t : ℤ) % (2 ^ b : ℕ) = ((query H t % 2 ^ b : ℕ) : ℤ) := by
          exact_mod_cast rfl
        rw [hm1, hm2, hmod, sub_self, Int.zero_emod]
      exact Int.dvd_of_emod_eq_zero hsub
    have hpow_dvd : ((2 ^ (2 * (n - 2) + 1) : ℕ) : ℤ) ∣ ((2 ^ b : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 hb
    have hdiv2 : ((2 ^ (2 * (n - 2) + 1) : ℕ) : ℤ) ∣
        (4 : ℤ) ^ (n - 2) * (indicator G x - indicator H x) :=
      dvd_trans hpow_dvd hdvd_b
    have hpow4 : (4 : ℤ) ^ (n - 2) = (2 : ℤ) ^ (2 * (n - 2)) := by
      rw [pow_mul]; norm_num
    have hdiv2' : (2 : ℤ) ^ (2 * (n - 2)) * 2 ∣
        (2 : ℤ) ^ (2 * (n - 2)) * (indicator G x - indicator H x) := by
      rw [hpow4] at hdiv2
      simpa [pow_succ] using hdiv2
    have h2dvd : (2 : ℤ) ∣ (indicator G x - indicator H x) :=
      (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (2 * (n - 2)) ≠ 0)).mp hdiv2'
    have hind_eq : indicator G x = indicator H x := by
      unfold indicator at h2dvd ⊢
      rcases h2dvd with ⟨k, hk⟩
      split_ifs at hk ⊢ <;> omega
    unfold indicator at hind_eq
    split_ifs at hind_eq with h1' h2' h2'
    · exact ⟨fun _ => h2', fun _ => h1'⟩
    · norm_num at hind_eq
    · norm_num at hind_eq
    · exact ⟨fun h => absurd h h1', fun h => absurd h h2'⟩
  have hcounter_edges : b < 2 * (n - 2) + 1 →
      ∃ G H : SimpleGraph (Fin n), hasEdge G ∧ hasEdge H ∧ same b G H ∧ words G ≠ words H := by
    intro hb
    let G := singleEdge u0 u1 h01
    let H := singleEdge u0 u2 h02
    refine ⟨G, H, ⟨u0, u1, Or.inl ⟨rfl, rfl⟩⟩, ⟨u0, u2, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
    · intro t
      have hG := query_singleEdge u0 u1 h01 t
      have hH := query_singleEdge u0 u2 h02 t
      have hdvd : 2 ^ b ∣ 4 ^ (n - 2) := by
        have h4 : 4 ^ (n - 2) = 2 ^ (2 * (n - 2)) := by rw [pow_mul]; norm_num
        rw [h4]
        exact Nat.pow_dvd_pow 2 (by omega)
      have hmG : query G t % 2 ^ b = 0 := Nat.mod_eq_zero_of_dvd
        (dvd_trans hdvd (by rw [show query G t = _ from hG]; exact dvd_mul_left _ _))
      have hmH : query H t % 2 ^ b = 0 := Nat.mod_eq_zero_of_dvd
        (dvd_trans hdvd (by rw [show query H t = _ from hH]; exact dvd_mul_left _ _))
      rw [hmG, hmH]
    · intro heq
      let z : W n := fun u => if u = u2 then 1 else 0
      have hzH : z ∈ words H := by
        simp only [words, Finset.mem_filter, Finset.mem_univ, true_and, H, singleEdge]
        intro a b hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [z, h02]
      have hzG : z ∉ words G := by
        simp only [words, Finset.mem_filter, Finset.mem_univ, true_and, G, singleEdge]
        intro h
        have := h u0 u1 (Or.inl ⟨rfl, rfl⟩)
        simp [z, h02, h12] at this
      rw [← heq] at hzH
      exact hzG hzH
  have hPart2 : (∀ G H : SimpleGraph (Fin n), hasEdge G → hasEdge H → same b G H →
      words G = words H) ↔ 2 * (n - 2) + 1 ≤ b := by
    constructor
    · intro hall
      by_contra hlt
      push Not at hlt
      rcases hcounter_edges hlt with ⟨G, H, hG, hH, hsame, hne⟩
      exact hne (hall G H hG hH hsame)
    · exact hPart2_rev
  have hPart3 : (∀ G H : SimpleGraph (Fin n), same b G H → words G = words H) ↔
      (if n = 3 then 2 * (n - 2) + 1 else 2 * n + 1) ≤ b := by
    by_cases hn3 : n = 3
    · subst hn3
      simp only [ite_true]
      constructor
      · intro hall
        by_contra hlt
        push Not at hlt
        rcases hcounter_edges hlt with ⟨G, H, _, _, hsame, hne⟩
        exact hne (hall G H hsame)
      · intro hb G H hsame
        by_cases hG : hasEdge G
        · by_cases hH : hasEdge H
          · exact hPart2_rev hb G H hG hH hsame
          · exfalso
            have hHbot : H = ⊥ := by
              ext u v
              simp only [SimpleGraph.bot_adj, iff_false]
              intro huv; exact hH ⟨u, v, huv⟩
            subst hHbot
            have hsame3 : same 3 ⊥ G := by
              intro t
              have hdvd : 2 ^ 3 ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
              have h1 := congrArg (· % 2 ^ 3) (hsame t).symm
              rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
              exact h1
            exact n3_no_collide_bot G hG hsame3
        · by_cases hH : hasEdge H
          · exfalso
            have hGbot : G = ⊥ := by
              ext u v
              simp only [SimpleGraph.bot_adj, iff_false]
              intro huv; exact hG ⟨u, v, huv⟩
            subst hGbot
            have hsame3 : same 3 ⊥ H := by
              intro t
              have hdvd : 2 ^ 3 ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
              have h1 := congrArg (· % 2 ^ 3) (hsame t)
              rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at h1
              exact h1
            exact n3_no_collide_bot H hH hsame3
          · have hGbot : G = ⊥ := by
              ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro huv; exact hG ⟨u, v, huv⟩
            have hHbot : H = ⊥ := by
              ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro huv; exact hH ⟨u, v, huv⟩
            rw [hGbot, hHbot]
    · simp only [hn3, ite_false]
      have hn4 : 4 ≤ n := by omega
      constructor
      · intro hall
        by_contra hlt
        push Not at hlt
        let G : SimpleGraph (Fin n) := ⊥
        let H : SimpleGraph (Fin n) := k4Graph n hn4
        have hsame : same b G H := by
          intro t
          have hqG : query G t = 4 ^ n := query_bot t
          have hqH : query H t = 0 := by
            unfold query
            rw [words_k4Graph_empty n hn4, Finset.sum_empty]
          have hdvd : 2 ^ b ∣ 4 ^ n := by
            have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
            rw [h4]
            exact Nat.pow_dvd_pow 2 (by omega)
          rw [hqG, hqH, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_mod]
        have hne : words G ≠ words H := by
          intro heq
          have h0in : (fun _ : Fin n => (0 : Fin 3)) ∈ words G := by simp [G, words]
          rw [heq, words_k4Graph_empty n hn4] at h0in
          exact Finset.notMem_empty _ h0in
        exact hne (hall G H hsame)
      · intro hb G H hsame
        have hqeq : ∀ t : W n, query G t = query H t := by
          intro t
          have hltG : query G t < 2 ^ b := by
            have hle := query_le_four_pow G t
            have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
            have hlt1 : 2 ^ (2 * n) < 2 ^ (2 * n + 1) :=
              Nat.pow_lt_pow_right (by norm_num) (by omega)
            have hle2 : 2 ^ (2 * n + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
            omega
          have hltH : query H t < 2 ^ b := by
            have hle := query_le_four_pow H t
            have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
            have hlt1 : 2 ^ (2 * n) < 2 ^ (2 * n + 1) :=
              Nat.pow_lt_pow_right (by norm_num) (by omega)
            have hle2 : 2 ^ (2 * n + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
            omega
          have hm := hsame t
          rwa [Nat.mod_eq_of_lt hltG, Nat.mod_eq_of_lt hltH] at hm
        ext x
        have h1 := sum_kTensor_query G x
        have h2 := sum_kTensor_query H x
        have hsum : Finset.univ.sum (fun t : W n => kTensor x t * (query G t : ℤ)) =
            Finset.univ.sum (fun t : W n => kTensor x t * (query H t : ℤ)) :=
          Finset.sum_congr rfl fun t _ => by rw [hqeq t]
        rw [h1, h2] at hsum
        have hind : indicator G x = indicator H x :=
          mul_left_cancel₀ (by positivity : (4 : ℤ) ^ n ≠ 0) hsum
        unfold indicator at hind
        split_ifs at hind with h1' h2' h2'
        · exact ⟨fun _ => h2', fun _ => h1'⟩
        · norm_num at hind
        · norm_num at hind
        · exact ⟨fun h => absurd h h1', fun h => absurd h h2'⟩
  exact ⟨hPart1, hPart2, hPart3⟩

noncomputable def lhs1Aux {n : ℕ} (c : W n → W n → ℤ) (G : SimpleGraph (Fin n)) (x : W n) : ℤ :=
  (Finset.univ : Finset (W n)).sum (fun t => c x t * (query G t : ℤ))

lemma main_aux_wrapped (n b : ℕ) (hn : 3 ≤ n) :
    (∀ d : ℕ, (∃ c : W n → W n → ℤ, ∀ (G : SimpleGraph (Fin n)) (x : W n),
      lhs1Aux c G x = (d : ℤ) * (indicator G x - indicator G (fun _ => 0))) ↔ 4 ^ (n - 2) ∣ d) ∧
    ((∀ G H : SimpleGraph (Fin n), hasEdge G → hasEdge H → same b G H →
      words G = words H) ↔ 2 * (n - 2) + 1 ≤ b) ∧
    ((∀ G H : SimpleGraph (Fin n), same b G H → words G = words H) ↔
      (if n = 3 then 2 * (n - 2) + 1 else 2 * n + 1) ≤ b) :=
  main_aux n b hn

end PEqualNP.Outside.L_lib_3239_aux

theorem PEqualNP.Outside.L_lib_3239 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n b : Nat), 3 ≤ n →
  let V := Fin n
  let W := V → Fin 3
  let words := fun (G : SimpleGraph V) =>
    (Finset.univ : Finset W).filter (fun z => ∀ u v, G.Adj u v → z u ≠ z v)
  let query := fun (G : SimpleGraph V) (t : W) =>
    (words G).sum (fun z =>
      (2 : Nat)^((Finset.univ : Finset V).filter (fun u => z u = t u)).card)
  let same := fun (G H : SimpleGraph V) =>
    ∀ t : W, query G t % (2^b) = query H t % (2^b)
  let hasEdge := fun (G : SimpleGraph V) => ∃ u v, G.Adj u v
  let indicator := fun (G : SimpleGraph V) (x : W) =>
    if x ∈ words G then (1 : ℤ) else 0
  (∀ d : Nat, (∃ c : W → W → ℤ, ∀ (G : SimpleGraph V) (x : W),
    (Finset.univ : Finset W).sum (fun t => c x t * (query G t : ℤ)) =
      (d : ℤ) * (indicator G x - indicator G (fun _ => 0))) ↔ 4^(n-2) ∣ d) ∧
  ((∀ G H : SimpleGraph V, hasEdge G → hasEdge H → same G H →
    words G = words H) ↔ 2*(n-2)+1 ≤ b) ∧
  ((∀ G H : SimpleGraph V, same G H → words G = words H) ↔
    (if n = 3 then 2*(n-2)+1 else 2*n+1) ≤ b) := by
  let _inst : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n b hn V W words query same hasEdge indicator
  have hmain := PEqualNP.Outside.L_lib_3239_aux.main_aux_wrapped n b hn
  have hwords_eq : ∀ G : SimpleGraph (Fin n),
      words G = PEqualNP.Outside.L_lib_3239_aux.words G := by
    intro G
    unfold PEqualNP.Outside.L_lib_3239_aux.words
    dsimp only [words]
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hquery_eq : ∀ (G : SimpleGraph (Fin n)) (t : Fin n → Fin 3),
      query G t = PEqualNP.Outside.L_lib_3239_aux.query G t := by
    intro G t
    unfold PEqualNP.Outside.L_lib_3239_aux.query
    dsimp only [query]
    rw [hwords_eq G]
    refine Finset.sum_congr rfl fun z _ => congrArg ((2 : ℕ) ^ ·) ?_
    apply congrArg Finset.card
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsame_eq : ∀ G H : SimpleGraph (Fin n),
      same G H ↔ PEqualNP.Outside.L_lib_3239_aux.same b G H := by
    intro G H
    unfold PEqualNP.Outside.L_lib_3239_aux.same
    dsimp only [same]
    exact forall_congr' fun t => by rw [hquery_eq G t, hquery_eq H t]
  have hind_eq : ∀ (G : SimpleGraph (Fin n)) (x : Fin n → Fin 3),
      indicator G x = PEqualNP.Outside.L_lib_3239_aux.indicator G x := by
    intro G x
    unfold PEqualNP.Outside.L_lib_3239_aux.indicator
    dsimp only [indicator]
    rw [hwords_eq G]
    split_ifs <;> rfl
  have hlhs1_eq : ∀ (c : (Fin n → Fin 3) → (Fin n → Fin 3) → ℤ)
      (G : SimpleGraph (Fin n)) (x : Fin n → Fin 3),
      (Finset.univ : Finset W).sum (fun t => c x t * (query G t : ℤ)) =
      PEqualNP.Outside.L_lib_3239_aux.lhs1Aux c G x := by
    intro c G x
    unfold PEqualNP.Outside.L_lib_3239_aux.lhs1Aux
    exact Finset.sum_congr (by ext t; simp) fun t _ => by rw [hquery_eq G t]
  refine ⟨fun d => ?_, ?_, ?_⟩
  · have h1 := hmain.1 d
    refine Iff.trans ?_ h1
    refine exists_congr fun c => forall_congr' fun G => forall_congr' fun x => ?_
    rw [hlhs1_eq c G x, hind_eq G x, hind_eq G (fun _ => 0)]
  · have h2 := hmain.2.1
    refine Iff.trans ?_ h2
    refine forall_congr' fun G => forall_congr' fun H => imp_congr Iff.rfl <|
      imp_congr Iff.rfl <| imp_congr (hsame_eq G H) ?_
    rw [hwords_eq G, hwords_eq H]
  · have h3 := hmain.2.2
    have hite : @ite ℕ (n = 3) (Classical.propDecidable (n = 3)) (2 * (n - 2) + 1) (2 * n + 1) =
        @ite ℕ (n = 3) (instDecidableEqNat n 3) (2 * (n - 2) + 1) (2 * n + 1) := by
      by_cases h : n = 3 <;> simp [h]
    rw [hite]
    refine Iff.trans ?_ h3
    refine forall_congr' fun G => forall_congr' fun H => imp_congr (hsame_eq G H) ?_
    rw [hwords_eq G, hwords_eq H]
