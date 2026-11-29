import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3217

open Finset

lemma ratio (b : ℕ) : (3*b).choose b * 4^b ≤ 3^b * (4*b).choose b := by
  have h : (3*b).descFactorial b * 4^b ≤ 3^b * (4*b).descFactorial b := by
    have e1 : (4:ℕ)^b = ∏ _i ∈ range b, 4 := by simp
    have e2 : (3:ℕ)^b = ∏ _i ∈ range b, 3 := by simp
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, e1, e2,
      ← prod_mul_distrib, ← prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i hi
    rw [mem_range] at hi
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have h' : b.factorial * ((3*b).choose b * 4^b) ≤ b.factorial * (3^b * (4*b).choose b) := by
    calc _ = b.factorial * (3*b).choose b * 4^b := by ring
      _ ≤ 3^b * (b.factorial * (4*b).choose b) := h
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h' (Nat.factorial_pos b)

lemma bad_card (b : ℕ) (I J : Finset (Fin (4*b))) (hI : I.card = b) (hJ : J.card = b) :
    ((univ : Finset (Equiv.Perm (Fin (4*b)))).filter (fun π => ∀ i ∈ I, π i ∉ J)).card * 4^b
      ≤ 3^b * (4*b).factorial := by
  classical
  let N : Finset (Fin (4*b)) → ℕ := fun T =>
    ((univ : Finset (Equiv.Perm (Fin (4*b)))).filter (fun π : Equiv.Perm (Fin (4*b)) => I.image π = T)).card
  have hconst : ∀ T : Finset (Fin (4*b)), T.card = b → N T = N I := by
    intro T hT
    have hc : Fintype.card {x // x ∈ I} = Fintype.card {x // x ∈ T} := by
      simp [hI, hT]
    let f := Fintype.equivOfCardEq hc
    let σ : Equiv.Perm (Fin (4*b)) := f.extendSubtype
    have hσ : I.image σ = T := by
      apply eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        exact f.extendSubtype_mem x hx
      · rw [card_image_of_injective _ σ.injective, hI, hT]
    symm
    refine card_bij' (fun π _ => σ * π) (fun π _ => σ⁻¹ * π) ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      have : I.image (σ * π) = (I.image π).image σ := by
        rw [image_image]; rfl
      rw [this, hπ, hσ]
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      have : I.image (σ⁻¹ * π) = (I.image π).image σ.symm := by
        rw [image_image]; rfl
      rw [this, hπ, ← hσ, image_image]
      simp
    · intro π _; simp
    · intro π _; simp
  have hfib : ∀ U : Finset (Fin (4*b)),
      ((univ : Finset (Equiv.Perm (Fin (4*b)))).filter (fun π : Equiv.Perm (Fin (4*b)) => I.image π ⊆ U)).card
        = U.card.choose b * N I := by
    intro U
    rw [card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin (4*b)) => I.image π)
      (t := U.powersetCard b)]
    · have : ∀ T ∈ U.powersetCard b,
          (((univ : Finset (Equiv.Perm (Fin (4*b)))).filter (fun π : Equiv.Perm (Fin (4*b)) => I.image π ⊆ U)).filter
            (fun π : Equiv.Perm (Fin (4*b)) => I.image π = T)).card = N I := by
        intro T hT
        rw [mem_powersetCard] at hT
        rw [← hconst T hT.2, filter_filter]
        refine congrArg card (filter_congr (fun π _ => ?_))
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨h ▸ hT.1, h⟩
      rw [sum_congr rfl this, sum_const, card_powersetCard, smul_eq_mul]
    · intro π hπ
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hπ
      rw [mem_coe, mem_powersetCard]
      exact ⟨hπ, by rw [card_image_of_injective _ π.injective, hI]⟩
  have htot := hfib univ
  have hbad := hfib Jᶜ
  have e1 : ((univ : Finset (Equiv.Perm (Fin (4*b)))).filter (fun π : Equiv.Perm (Fin (4*b)) => I.image π ⊆ univ)) = univ := by
    apply filter_true_of_mem; intro π _; exact subset_univ _
  have e2 : ((univ : Finset (Equiv.Perm (Fin (4*b)))).filter (fun π => ∀ i ∈ I, π i ∉ J))
      = (univ : Finset (Equiv.Perm (Fin (4*b)))).filter (fun π : Equiv.Perm (Fin (4*b)) => I.image π ⊆ Jᶜ) := by
    refine filter_congr (fun π _ => ?_)
    simp [subset_iff]
  have hJc : Jᶜ.card = 3*b := by
    rw [card_compl, Fintype.card_fin, hJ]; omega
  rw [e1, card_univ, Fintype.card_perm, card_univ, Fintype.card_fin] at htot
  rw [e2, hbad, hJc, htot]
  calc (3*b).choose b * N I * 4^b = ((3*b).choose b * 4^b) * N I := by ring
    _ ≤ (3^b * (4*b).choose b) * N I := Nat.mul_le_mul_right _ (ratio b)
    _ = _ := by ring

lemma exists_perms (b : ℕ) (hb : 0 < b) : ∃ perms : Fin 24 → Equiv.Perm (Fin (4*b)),
    ∀ I J : Finset (Fin (4*b)), I.card = b → J.card = b → ∃ k, ∃ i ∈ I, perms k i ∈ J := by
  classical
  by_contra hcon
  let bad : Finset (Fin (4*b)) × Finset (Fin (4*b)) → Finset (Equiv.Perm (Fin (4*b))) :=
    fun q => univ.filter (fun π => ∀ i ∈ q.1, π i ∉ q.2)
  let P : Finset (Finset (Fin (4*b))) := (univ : Finset (Fin (4*b))).powersetCard b
  let F := (4*b).factorial
  have hcover : (univ : Finset (Fin 24 → Equiv.Perm (Fin (4*b))))
      ⊆ (P ×ˢ P).biUnion (fun q => Fintype.piFinset (fun _ : Fin 24 => bad q)) := by
    intro perms _
    by_contra h
    apply hcon
    refine ⟨perms, fun I J hI hJ => ?_⟩
    by_contra h2
    apply h
    rw [mem_biUnion]
    refine ⟨(I, J), ?_, ?_⟩
    · simp [P, hI, hJ]
    · rw [Fintype.mem_piFinset]
      intro k
      simp only [bad, mem_filter, mem_univ, true_and]
      intro i hi hj
      exact h2 ⟨k, i, hi, hj⟩
  have h1 := (card_le_card hcover).trans card_biUnion_le
  have hu : (univ : Finset (Fin 24 → Equiv.Perm (Fin (4*b)))).card = F^24 := by
    rw [card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  rw [hu] at h1
  have h2 : F^24 * (4^b)^24 ≤ ∑ _q ∈ P ×ˢ P, (3^b * F)^24 := by
    refine (Nat.mul_le_mul_right _ h1).trans ?_
    rw [sum_mul]
    apply sum_le_sum
    intro q hq
    rw [mem_product] at hq
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← mul_pow]
    apply Nat.pow_le_pow_left
    exact bad_card b q.1 q.2 (mem_powersetCard.1 hq.1).2 (mem_powersetCard.1 hq.2).2
  have hP : P.card ≤ 2^(4*b) := by
    simp only [P, card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_le_two_pow _ _
  rw [sum_const, card_product, smul_eq_mul, mul_pow] at h2
  have h3 : F^24 * (4^b)^24 ≤ F^24 * ((2^(4*b) * 2^(4*b)) * (3^b)^24) := by
    refine h2.trans ?_
    calc P.card * P.card * ((3^b)^24 * F^24)
        ≤ (2^(4*b) * 2^(4*b)) * ((3^b)^24 * F^24) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hP hP)
      _ = _ := by ring
  have h4 := Nat.le_of_mul_le_mul_left h3 (pow_pos (Nat.factorial_pos _) _)
  have l : (4^b)^24 = (4^24 : ℕ)^b := by rw [← pow_mul, ← pow_mul, mul_comm]
  have r : (2^(4*b) * 2^(4*b)) * (3^b)^24 = (2^8 * 3^24 : ℕ)^b := by
    rw [mul_pow, ← pow_add, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 2 <;> omega
  rw [l, r] at h4
  have h5 : (2^8 * 3^24 : ℕ)^b < (4^24)^b := Nat.pow_lt_pow_left (by norm_num) (by omega)
  omega

variable {n : ℕ}

def rk (p : Fin n × Fin 24) : ℕ := p.2.val + 24 * p.1.val

def Edge (h X : Fin n × Fin 24 → Bool) (d : Bool) (u v : Fin n × Fin 24) : Prop :=
  u.1 = v.1 → u.2.val + 1 = v.2.val → xor (X u) (X v) = !(d && xor (h u) (h v))

def Acc (h X : Fin n × Fin 24 → Bool) : Prop := ∃ d : Bool, ∀ u v, Edge h X d u v

lemma rk_inj (u v : Fin n × Fin 24) (h : rk u = rk v) : u = v := by
  unfold rk at h
  have h1 := u.2.isLt
  have h2 := v.2.isLt
  apply Prod.ext
  · apply Fin.ext; omega
  · apply Fin.ext; omega

lemma rk_succ (u v : Fin n × Fin 24) (h1 : u.1 = v.1) (h2 : u.2.val + 1 = v.2.val) :
    rk v = rk u + 1 := by
  unfold rk; rw [h1]; omega

lemma upper (h : Fin n × Fin 24 → Bool) (t : ℕ) (e : (Fin n × Fin 24) ≃ (Fin n × Fin 24))
    (F : (Fin n × Fin 24 → Bool) → (Fin n × Fin 24 → Bool) → Bool)
    (hF : ∀ x y, F x y = true ↔
      Acc h (fun p => if rk p < t then x (e.symm p) else y (e.symm p))) :
    (Set.range F).ncard ≤ 5 := by
  classical
  let A : Bool → (Fin n × Fin 24 → Bool) → Prop := fun d x =>
    ∀ u v, rk u < t → rk v < t → Edge h (fun p => x (e.symm p)) d u v
  let bit : (Fin n × Fin 24 → Bool) → Prop := fun x =>
    ∃ u : Fin n × Fin 24, rk u + 1 = t ∧ x (e.symm u) = true
  let s : (Fin n × Fin 24 → Bool) → Bool × Bool × Bool := fun x =>
    (decide (A false x), decide (A true x), decide ((A false x ∨ A true x) ∧ bit x))
  have key : ∀ x x' y, s x = s x' → F x y = true → F x' y = true := by
    intro x x' y hs hx
    simp only [s, Prod.mk.injEq, decide_eq_decide] at hs
    obtain ⟨s0, s1, s2⟩ := hs
    rw [hF] at hx ⊢
    obtain ⟨d, hd⟩ := hx
    refine ⟨d, fun u v h1 h2 => ?_⟩
    have hA : A d x := by
      intro a c ha hc k1 k2
      have := hd a c k1 k2
      simpa only [if_pos ha, if_pos hc] using this
    have hA' : A d x' := by
      cases d
      · exact s0.1 hA
      · exact s1.1 hA
    have hr := rk_succ u v h1 h2
    have hu := hd u v h1 h2
    by_cases hv : rk v < t
    · have hu' : rk u < t := by omega
      have := hA' u v hu' hv h1 h2
      simpa only [if_pos hu', if_pos hv] using this
    · by_cases hu' : rk u < t
      · simp only [if_pos hu', if_neg hv] at hu ⊢
        have ht : rk u + 1 = t := by omega
        have hb : ∀ z : Fin n × Fin 24 → Bool, bit z ↔ z (e.symm u) = true := by
          intro z
          constructor
          · rintro ⟨w, hw, hz⟩
            have : w = u := rk_inj _ _ (by omega)
            rwa [this] at hz
          · exact fun hz => ⟨u, ht, hz⟩
        have o : A false x ∨ A true x := by
          cases d
          · exact Or.inl hA
          · exact Or.inr hA
        have o' : A false x' ∨ A true x' := by
          cases d
          · exact Or.inl hA'
          · exact Or.inr hA'
        have : x (e.symm u) = x' (e.symm u) := by
          rw [Bool.eq_iff_iff, ← hb x, ← hb x']
          constructor
          · intro hz; exact (s2.1 ⟨o, hz⟩).2
          · intro hz; exact (s2.2 ⟨o', hz⟩).2
        rwa [← this]
      · simpa only [if_neg hu', if_neg hv] using hu
  have hsub : Set.range F ⊆ ↑((univ.image s).image
      (fun q => if hq : ∃ x, s x = q then F hq.choose else fun _ => false)) := by
    rintro f ⟨x, rfl⟩
    rw [mem_coe, mem_image]
    refine ⟨s x, mem_image_of_mem _ (mem_univ _), ?_⟩
    have hq : ∃ x', s x' = s x := ⟨x, rfl⟩
    rw [dif_pos hq]
    funext y
    rw [Bool.eq_iff_iff]
    exact ⟨key _ _ y hq.choose_spec, key _ _ y hq.choose_spec.symm⟩
  have hle := Set.ncard_le_ncard hsub (finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  refine hle.trans (card_image_le.trans ?_)
  by_cases hP : ∃ u v : Fin n × Fin 24, rk u < t ∧ rk v < t ∧ u.1 = v.1 ∧
      u.2.val + 1 = v.2.val ∧ xor (h u) (h v) = true
  · have : univ.image s ⊆ (univ : Finset (Bool × Bool × Bool)).filter
        (fun q => (q.1 && q.2.1) = false ∧ (q.2.2 = true → (q.1 || q.2.1) = true)) := by
      intro q hq
      obtain ⟨x, -, rfl⟩ := mem_image.1 hq
      rw [mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · simp only [s]
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        obtain ⟨u, v, hu, hv, k1, k2, k3⟩ := hP
        have a := hc.1 u v hu hv k1 k2
        have c := hc.2 u v hu hv k1 k2
        rw [k3] at c
        rw [a] at c
        simp at c
      · simp only [s]
        intro hb
        rw [decide_eq_true_iff] at hb
        rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
        exact hb.1
    exact (card_le_card this).trans (by decide)
  · have hiff : ∀ x, A false x ↔ A true x := by
      intro x
      have z : ∀ u v : Fin n × Fin 24, rk u < t → rk v < t → u.1 = v.1 →
          u.2.val + 1 = v.2.val → xor (h u) (h v) = false := by
        intro u v hu hv k1 k2
        rw [← Bool.not_eq_true]
        exact fun k3 => hP ⟨u, v, hu, hv, k1, k2, k3⟩
      constructor
      · intro a u v hu hv k1 k2
        have := a u v hu hv k1 k2
        rw [z u v hu hv k1 k2] at this ⊢
        simpa using this
      · intro a u v hu hv k1 k2
        have := a u v hu hv k1 k2
        rw [z u v hu hv k1 k2] at this ⊢
        simpa using this
    have : univ.image s ⊆ (univ : Finset (Bool × Bool × Bool)).filter
        (fun q => q.1 = q.2.1 ∧ (q.2.2 = true → q.1 = true)) := by
      intro q hq
      obtain ⟨x, -, rfl⟩ := mem_image.1 hq
      rw [mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · simp only [s]
        rw [decide_eq_decide]; exact hiff x
      · simp only [s]
        intro hb
        rw [decide_eq_true_iff] at hb ⊢
        exact hb.1.elim id (hiff x).2
    exact (card_le_card this).trans (le_trans (b := 3) (by decide) (by norm_num))

def par (k : Fin 24) : Bool := decide (k.val % 2 = 1)

lemma par_succ (k k' : Fin 24) (h : k.val + 1 = k'.val) : par k' = !par k := by
  unfold par
  rw [← decide_not, decide_eq_decide]
  omega

lemma const_path (q : Fin 24 → Bool) (h : ∀ k k' : Fin 24, k.val + 1 = k'.val → q k = q k')
    (a c : Fin 24) : q a = q c := by
  have z : ∀ m (hm : m < 24), q ⟨m, hm⟩ = q 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← ih (by omega)]
      exact (h ⟨m, by omega⟩ ⟨m+1, hm⟩ rfl).symm
  rw [z a.val a.isLt, z c.val c.isLt]

lemma lower {b : ℕ} (h : Fin n × Fin 24 → Bool) (P : Fin n × Fin 24 → Prop) [DecidablePred P]
    (e : (Fin n × Fin 24) ≃ (Fin n × Fin 24))
    (F : (Fin n × Fin 24 → Bool) → (Fin n × Fin 24 → Bool) → Bool)
    (hF : ∀ x y, F x y = true ↔
      Acc h (fun p => if P p then x (e.symm p) else y (e.symm p)))
    (S : Finset (Fin n)) (hS : S.card = b+1)
    (hsplit : ∀ j ∈ S, (∃ k, P (j,k)) ∧ (∃ k, ¬ P (j,k))) :
    2^b ≤ (Set.range F).ncard := by
  classical
  have ha : ∀ j : S, ∃ k, P (j.1,k) := fun j => (hsplit j.1 j.2).1
  have hc : ∀ j : S, ∃ k, ¬ P (j.1,k) := fun j => (hsplit j.1 j.2).2
  choose a ha using ha
  choose z hz using hc
  let X : (S → Bool) → Fin n × Fin 24 → Bool := fun c p =>
    xor (if hp : p.1 ∈ S then c ⟨p.1, hp⟩ else false) (par p.2)
  let R : (S → Bool) → (Fin n × Fin 24 → Bool) → Bool := fun c => F (fun v => X c (e v))
  let τ : S → Bool := fun j => xor (h (j.1, a j)) (h (j.1, z j))
  have self : ∀ c, R c (fun v => X c (e v)) = true := by
    intro c
    simp only [R]
    rw [hF]
    refine ⟨false, fun u v h1 h2 => ?_⟩
    simp only [Equiv.apply_symm_apply, ite_self, X]
    rw [par_succ u.2 v.2 h2, ← h1]
    simp
  have coll : ∀ c c', R c = R c' → c ≠ c' → c' = fun j => xor (c j) (τ j) := by
    intro c c' hR hne
    have h1 : R c' (fun v => X c (e v)) = true := by rw [← hR]; exact self c
    simp only [R] at h1
    rw [hF] at h1
    simp only [Equiv.apply_symm_apply] at h1
    obtain ⟨d, hd⟩ := h1
    have main : ∀ j : S, xor (c' j) (d && h (j.1, a j)) = xor (c j) (d && h (j.1, z j)) := by
      intro j
      have := const_path (fun k => xor (xor (if P (j.1,k) then X c' (j.1,k) else X c (j.1,k))
        (par k)) (d && h (j.1,k))) (by
          intro k k' hk
          have he := hd (j.1,k) (j.1,k') rfl hk
          have hp := par_succ k k' hk
          have bl : ∀ dd w w' pp g1 g2 : Bool, xor w w' = !(dd && xor g1 g2) →
              xor (xor w pp) (dd && g1) = xor (xor w' (!pp)) (dd && g2) := by decide
          rw [hp]
          exact bl d _ _ _ _ _ he) (a j) (z j)
      simp only [if_pos (ha j), if_neg (hz j), X, dif_pos j.2, Subtype.coe_eta] at this
      simpa using this
    cases d with
    | false =>
      exact absurd (funext fun j => by simpa using (main j).symm) hne
    | true =>
      funext j
      have := main j
      simp only [Bool.true_and] at this
      simp only [τ]
      revert this
      generalize c' j = p1
      generalize c j = p2
      generalize h (j.1, a j) = p3
      generalize h (j.1, z j) = p4
      revert p1 p2 p3 p4
      decide
  have hfib : (univ : Finset (S → Bool)).card ≤ 2 * (univ.image R).card := by
    apply card_le_mul_card_image
    intro f hf
    obtain ⟨c, -, rfl⟩ := mem_image.1 hf
    refine (card_le_card (t := {c, fun j => xor (c j) (τ j)}) ?_).trans card_le_two
    intro c' hc'
    rw [mem_filter] at hc'
    rw [mem_insert, mem_singleton]
    by_cases heq : c = c'
    · exact Or.inl heq.symm
    · exact Or.inr (coll c c' hc'.2.symm heq)
  have hu : (univ : Finset (S → Bool)).card = 2^(b+1) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hS]
  have hsub : (↑(univ.image R) : Set _) ⊆ Set.range F := by
    intro f hf
    obtain ⟨c, -, rfl⟩ := mem_image.1 (mem_coe.1 hf)
    exact ⟨_, rfl⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle
  rw [hu, pow_succ] at hfib
  omega

lemma full {b : ℕ} (A : Finset (Fin n × Fin 24)) (hA : A.card = 48*b)
    (S : Finset (Fin n)) (hS : S.card ≤ b)
    (hsp : ∀ j k k', (j,k) ∈ A → (j,k') ∉ A → j ∈ S)
    (hsp2 : ∀ j ∈ S, ∃ k, (j,k) ∉ A) :
    b ≤ (univ.filter fun j => ∀ k, (j,k) ∈ A).card := by
  classical
  set G := univ.filter fun j => ∀ k, (j,k) ∈ A with hG
  have h1 : A.card = ∑ j : Fin n, (univ.filter fun k : Fin 24 => (j,k) ∈ A).card := by
    have : A.card = ∑ p : Fin n × Fin 24, if p ∈ A then 1 else 0 := by
      rw [← card_filter]; congr 1; ext p; simp
    rw [this, Fintype.sum_prod_type]
    exact sum_congr rfl (fun j _ => (card_filter _ _).symm)
  have h2 : ∀ j : Fin n, (univ.filter fun k : Fin 24 => (j,k) ∈ A).card
      ≤ (if j ∈ G then 24 else 0) + (if j ∈ S then 23 else 0) := by
    intro j
    by_cases hg : j ∈ G
    · rw [if_pos hg]
      exact le_trans (card_le_univ _) (by simp)
    · rw [if_neg hg, Nat.zero_add]
      by_cases hs : j ∈ S
      · rw [if_pos hs]
        obtain ⟨k, hk⟩ := hsp2 j hs
        have : (univ.filter fun k : Fin 24 => (j,k) ∈ A) ⊆ univ.erase k := by
          intro k' hk'
          rw [mem_filter] at hk'
          rw [mem_erase]
          exact ⟨fun h => hk (h ▸ hk'.2), mem_univ _⟩
        refine (card_le_card this).trans ?_
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      · rw [if_neg hs, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro k _ hk
        apply hg
        rw [hG, mem_filter]
        refine ⟨mem_univ _, fun k' => ?_⟩
        by_contra hk'
        exact hs (hsp j k k' hk hk')
  have h3 := sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => h2 j)
  rw [← h1, hA, sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h3
  omega

def ee {b : ℕ} (perms : Fin 24 → Equiv.Perm (Fin (4*b))) (side : Bool) :
    (Fin (4*b) × Fin 24) ≃ (Fin (4*b) × Fin 24) where
  toFun v := (if side then perms v.2 v.1 else v.1, v.2)
  invFun p := (if side then (perms p.2).symm p.1 else p.1, p.2)
  left_inv v := by cases side <;> simp
  right_inv p := by cases side <;> simp

lemma acc_iff {b : ℕ} (perms : Fin 24 → Equiv.Perm (Fin (4*b))) (side : Bool)
    (g x : Fin (4*b) × Fin 24 → Bool) (G : Fin (4*b) × Fin 24 → Fin (4*b))
    (hG : ∀ v, G v = (ee perms side v).1) :
    (∃ flip : Bool → Bool, ∀ u v : Fin (4*b) × Fin 24,
      G u = G v →
      u.2.val + 1 = v.2.val → Bool.xor (x u) (flip (g u)) ≠ Bool.xor (x v) (flip (g v)))
    ↔ Acc (fun p => g ((ee perms side).symm p)) (fun p => x ((ee perms side).symm p)) := by
  have flipc : ∀ (flip : Bool → Bool) (x1 x2 g1 g2 : Bool),
      (Bool.xor x1 (flip g1) ≠ Bool.xor x2 (flip g2)) ↔
      xor x1 x2 = !(xor (flip false) (flip true) && xor g1 g2) := by
    intro flip x1 x2 g1 g2
    cases g1 <;> cases g2 <;> cases h0 : flip false <;> cases h1 : flip true <;>
      cases x1 <;> cases x2 <;> simp [h0, h1]
  constructor
  · rintro ⟨flip, hf⟩
    refine ⟨xor (flip false) (flip true), fun u v h1 h2 => ?_⟩
    have := hf ((ee perms side).symm u) ((ee perms side).symm v) (by
      rw [hG, hG, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h1) h2
    exact (flipc _ _ _ _ _).1 this
  · rintro ⟨d, hd⟩
    refine ⟨fun c => d && c, fun u v h1 h2 => ?_⟩
    have := hd (ee perms side u) (ee perms side v) (by rw [← hG, ← hG]; exact h1) h2
    simp only [Equiv.symm_apply_apply] at this
    rw [flipc]
    simpa using this

end PEqualNP.Outside.L_lib_3217

open PEqualNP.Outside.L_lib_3217 Finset in
theorem PEqualNP.Outside.L_lib_3217 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ b : Nat, 0 < b →
  let V := Fin (4*b) × Fin 24
  ∃ perms : Fin 24 → Equiv.Perm (Fin (4*b)),
    ∀ g : V → Bool,
    let group := fun (side : Bool) (v : V) =>
      if side then perms v.2 v.1 else v.1
    let accept := fun (side : Bool) (x : V → Bool) =>
      ∃ flip : Bool → Bool, ∀ u v : V, group side u = group side v →
        u.2.val + 1 = v.2.val →
        Bool.xor (x u) (flip (g u)) ≠ Bool.xor (x v) (flip (g v))
    let width := fun (side : Bool) (pos : V ≃ Fin (96*b)) (t : Nat) =>
      (Set.range (fun x : V → Bool => fun y : V → Bool =>
        decide (accept side (fun v => if (pos v).val < t then x v else y v)))).ncard
    (∀ side : Bool, ∃ pos : V ≃ Fin (96*b), ∀ t : Nat, width side pos t ≤ 5) ∧
    (∀ pos : V ≃ Fin (96*b), ∃ side : Bool, 2^b ≤ width side pos (48*b))) := by
  intro b hb V
  obtain ⟨perms, hp⟩ := exists_perms b hb
  refine ⟨perms, fun g => ?_⟩
  intro group accept width
  refine ⟨fun side => ?_, fun pos => ?_⟩
  · have hN : 4*b*24 = 96*b := by ring
    refine ⟨(ee perms side).trans (finProdFinEquiv.trans (finCongr hN)), fun t => ?_⟩
    refine upper (fun p => g ((ee perms side).symm p)) t (ee perms side) _ (fun x y => ?_)
    have key : ∀ z : Fin (4*b) × Fin 24 → Bool, accept side z ↔
        Acc (fun p => g ((ee perms side).symm p)) (fun p => z ((ee perms side).symm p)) :=
      fun z => acc_iff perms side g z (group side) (fun v => by cases side <;> simp [group, ee])
    refine (@decide_eq_true_iff _ (_)).trans ((key _).trans (Iff.of_eq (congrArg _ ?_)))
    funext p
    have : (((ee perms side).trans (finProdFinEquiv.trans (finCongr hN)))
        ((ee perms side).symm p)).val = rk p := by
      simp [rk, finProdFinEquiv_apply_val]
    by_cases hh : rk p < t
    · simp [this, hh]
      exact fun h' => absurd (show t ≤ rk p from h') (Nat.not_le.2 hh)
    · simp [this, hh]
      exact fun h' => absurd (show rk p < t from h') hh
  · set AV : Finset (Fin (4*b) × Fin 24) := univ.filter (fun v => (pos v).val < 48*b) with hAV
    have cardAV : AV.card = 48*b := by
      have : AV = (univ.filter (fun i : Fin (96*b) => i.val < 48*b)).map pos.symm.toEmbedding := by
        ext v
        simp [hAV, mem_map_equiv]
      rw [this, card_map, Fin.card_filter_val_lt]
      exact min_eq_right (Nat.mul_le_mul_right _ (by norm_num))
    have cardc : AVᶜ.card = 48*b := by
      rw [card_compl, cardAV, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
    let M : Bool → Finset (Fin (4*b) × Fin 24) → Finset (Fin (4*b) × Fin 24) :=
      fun side B => B.map (ee perms side).toEmbedding
    let S : Bool → Finset (Fin (4*b)) := fun side =>
      univ.filter (fun j => (∃ k, (j,k) ∈ M side AV) ∧ (∃ k, (j,k) ∉ M side AV))
    have memc : ∀ side p, p ∈ M side AVᶜ ↔ p ∉ M side AV := by
      intro side p
      simp only [M, mem_map_equiv, mem_compl]
    have big : ∃ side, b+1 ≤ (S side).card := by
      by_contra hcon
      have hs : ∀ side, (S side).card ≤ b := by
        intro side
        by_contra h
        exact hcon ⟨side, by omega⟩
      have g1 : b ≤ (univ.filter fun j => ∀ k, (j,k) ∈ M false AV).card := by
        refine full (M false AV) (by simp only [M, card_map]; exact cardAV) (S false) (hs _) ?_ ?_
        · intro j k k' h1 h2
          exact mem_filter.2 ⟨mem_univ _, ⟨k, h1⟩, ⟨k', h2⟩⟩
        · intro j hj
          exact (mem_filter.1 hj).2.2
      have g2 : b ≤ (univ.filter fun j => ∀ k, (j,k) ∈ M true AVᶜ).card := by
        refine full (M true AVᶜ) (by simp only [M, card_map]; exact cardc) (S true) (hs _) ?_ ?_
        · intro j k k' h1 h2
          rw [memc] at h1 h2
          exact mem_filter.2 ⟨mem_univ _, ⟨k', not_not.1 h2⟩, ⟨k, h1⟩⟩
        · intro j hj
          obtain ⟨k, hk⟩ := (mem_filter.1 hj).2.1
          exact ⟨k, fun h => (memc _ _).1 h hk⟩
      obtain ⟨I, hI, cI⟩ := exists_subset_card_eq g1
      obtain ⟨J, hJ, cJ⟩ := exists_subset_card_eq g2
      obtain ⟨k, i, hi, hj⟩ := hp I J cI cJ
      have a := (mem_filter.1 (hI hi)).2 k
      have c := (mem_filter.1 (hJ hj)).2 k
      simp only [M, mem_map_equiv] at a c
      have e0 : (ee perms false).symm (i,k) = (i,k) := rfl
      have e1 : (ee perms true).symm (perms k i, k) = (i,k) := (ee perms true).symm_apply_apply (i,k)
      rw [e0] at a
      rw [e1, mem_compl] at c
      exact c a
    obtain ⟨side, hside⟩ := big
    obtain ⟨T, hT, cT⟩ := exists_subset_card_eq hside
    refine ⟨side, ?_⟩
    show 2^b ≤ (Set.range _).ncard
    refine lower (fun p => g ((ee perms side).symm p))
      (fun p => (pos ((ee perms side).symm p)).val < 48*b) (ee perms side) _ (fun x y => ?_) T cT ?_
    · have key : ∀ z : Fin (4*b) × Fin 24 → Bool, accept side z ↔
          Acc (fun p => g ((ee perms side).symm p)) (fun p => z ((ee perms side).symm p)) :=
        fun z => acc_iff perms side g z (group side) (fun v => by cases side <;> simp [group, ee])
      refine (@decide_eq_true_iff _ (_)).trans ((key _).trans (Iff.of_eq (congrArg _ ?_)))
      funext p
      by_cases hh : (pos ((ee perms side).symm p)).val < 48*b <;> simp [hh]
    · intro j hj
      have hm : ∀ k, (j,k) ∈ M side AV ↔ (pos ((ee perms side).symm (j,k))).val < 48*b := by
        intro k
        simp only [M, mem_map_equiv, hAV, mem_filter, mem_univ, true_and]
      obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := (mem_filter.1 (hT hj)).2
      exact ⟨⟨k, (hm k).1 hk⟩, ⟨k', fun h => hk' ((hm k').2 h)⟩⟩
