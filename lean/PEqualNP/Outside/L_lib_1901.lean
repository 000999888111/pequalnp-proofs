import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1901

private theorem greedyColor {V : Type*} [DecidableEq V] (N : V → Finset V)
    (hsym : ∀ x y, y ∈ N x → x ∈ N y) (hirr : ∀ x, x ∉ N x) (S : Finset V) :
    ∃ c : V → ℕ, (∀ x ∈ S, c x ≤ (N x).card) ∧
      ∀ x ∈ S, ∀ y ∈ S, y ∈ N x → c x ≠ c y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨c, hc, hp⟩ := ih
    let forbidden := (N a).image c
    have hcard : forbidden.card < (Finset.range ((N a).card + 1)).card := by
      simpa using Nat.lt_succ_of_le (Finset.card_image_le (s := N a) (f := c))
    obtain ⟨k, hk, hkn⟩ : ∃ k ∈ Finset.range ((N a).card + 1), k ∉ forbidden := by
      by_contra! H
      exact (not_le_of_gt hcard) (Finset.card_le_card H)
    have hk' : k ≤ (N a).card := by simpa using hk
    have hav : ∀ y ∈ N a, k ≠ c y := by
      intro y hy he
      exact hkn (Finset.mem_image.mpr ⟨y, hy, he.symm⟩)
    have hne : ∀ x ∈ S, x ≠ a := fun x hx e => ha (e ▸ hx)
    refine ⟨Function.update c a k, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simpa using hk'
      · rw [Function.update_of_ne (hne x hx)]
        exact hc x hx
    · intro x hx y hy he
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hirr _ he).elim
      · rw [Function.update_self, Function.update_of_ne (hne y hy)]
        exact hav y he
      · rw [Function.update_self, Function.update_of_ne (hne x hx)]
        exact (hav x (hsym x _ he)).symm
      · rw [Function.update_of_ne (hne x hx), Function.update_of_ne (hne y hy)]
        exact hp x hx y hy he

private theorem largeFiber {V : Type*} [DecidableEq V] (c : V → ℕ)
    (hc : ∀ x, 0 < c x) (S : Finset V) (hS : S.Nonempty) (T : ℕ)
    (hT : ∑ x ∈ S, c x ≤ T) :
    ∃ k, S.card * S.card ≤ 4 * T * (S.filter fun x => c x = k).card := by
  classical
  let u := S.card
  have hu : 0 < u := Finset.card_pos.mpr hS
  let d := 2 * T / u
  let L := S.filter fun x => c x ≤ d
  let H := S.filter fun x => ¬ c x ≤ d
  have hh : (d+1)*H.card ≤ T := by
    calc
      (d+1)*H.card = ∑ _ ∈ H, (d+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ H, c x := Finset.sum_le_sum fun x hx =>
        Nat.succ_le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2)
      _ ≤ ∑ x ∈ S, c x := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ T := hT
  have hd : 2*T < (d+1)*u :=
    (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self d)
  have hsmall : 2*H.card < u := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left (d+1) h
    rw [show (d+1)*(2*H.card) = 2*((d+1)*H.card) by ring] at h₁
    omega
  have hpart : L.card + H.card = u := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      by_cases hx : c x ≤ d
      · simp [L, H, hx]
      · simp [L, H, hx, Nat.lt_of_not_ge hx]
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  have hlarge : u ≤ 2*L.card := by omega
  have hL : L.Nonempty := Finset.card_pos.mp (by omega)
  let F := fun k => (S.filter fun x => c x = k).card
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image (L.image c) F (hL.image c)
  have hI : (L.image c).card ≤ d := by
    calc
      _ ≤ (Finset.Icc 1 d).card := Finset.card_le_card (by
        rintro _ hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_Icc.mpr ⟨hc x, (Finset.mem_filter.mp hx).2⟩)
      _ = d := by simp
  have hcount : L.card ≤ d * F k := by
    rw [Finset.card_eq_sum_card_image c L]
    calc
      _ ≤ ∑ _ ∈ L.image c, F k := Finset.sum_le_sum fun a ha =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
          (hk a ha)
      _ = (L.image c).card * F k := by simp
      _ ≤ d * F k := Nat.mul_le_mul_right _ hI
  have hdu : d*u ≤ 2*T := Nat.div_mul_le_self _ _
  refine ⟨k, ?_⟩
  calc
    u*u ≤ u*(2*L.card) := Nat.mul_le_mul_left _ hlarge
    _ ≤ u*(2*(d*F k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcount)
    _ = 2*(d*u)*F k := by ring
    _ ≤ 2*(2*T)*F k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdu)
    _ = 4*T*F k := by ring

private theorem dyadicFiber {V : Type*} [DecidableEq V] (c : V → ℕ)
    (hc : ∀ x, 0 < c x) (S : Finset V) (hS : S.Nonempty) (T : ℕ)
    (hT : ∑ x ∈ S, c x ≤ T) :
    ∃ (A : Finset V) (r k : ℕ), A ⊆ S ∧ A.card = 2^r ∧
      (∀ x ∈ A, c x = k) ∧ S.card^2 < 8*T*2^r := by
  classical
  obtain ⟨k, hk⟩ := largeFiber c hc S hS T hT
  let F := S.filter fun x => c x = k
  have hF : F.card ≠ 0 := by
    intro h
    have h' : 0 < S.card := Finset.card_pos.mpr hS
    change S.card * S.card ≤ 4 * T * F.card at hk
    rw [h, Nat.mul_zero] at hk
    nlinarith
  let r := Nat.log 2 F.card
  obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (Nat.pow_log_le_self 2 hF)
  refine ⟨A, r, k, hA.trans (Finset.filter_subset _ _), hcard,
    fun x hx => (Finset.mem_filter.mp (hA hx)).2, ?_⟩
  have hLt : F.card < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hTpos : 0 < T := by
    obtain ⟨x, hx⟩ := hS
    have hle := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) hx
    have := hc x
    omega
  calc
    S.card^2 ≤ 4*T*F.card := by simpa [pow_two] using hk
    _ < 4*T*2^(r+1) := Nat.mul_lt_mul_of_pos_left hLt (by omega)
    _ = 8*T*2^r := by rw [pow_succ]; ring

private theorem sumQuot (n m : ℕ) : ∑ k ∈ Finset.range m, n / 2^(k+1) ≤ n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ']
      have he : ∀ k : ℕ, n / 2^(k+1+1) = (n/2) / 2^(k+1) := by
        intro k
        rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
      simp only [he, Nat.zero_add, pow_one]
      have := ih (n/2)
      omega

private def mass (n m u : ℕ) : ℕ :=
  ∑ k ∈ Finset.range m, min u (n/2^(k+1))

private theorem mass_le (n m u : ℕ) : mass n m u ≤ n := by
  exact (Finset.sum_le_sum fun k _ => min_le_right u (n/2^(k+1))).trans (sumQuot n m)

private theorem mass_step (n m u a j : ℕ) (ha : a ≤ u) (hj : j ≤ m)
    (hu : u * 2^j ≤ n) :
    mass n m (u-a) + a*j ≤ mass n m u := by
  unfold mass
  have hadd : a*j = ∑ k ∈ Finset.range m, if k < j then a else 0 := by
    rw [← Finset.sum_filter]
    have hf : ((Finset.range m).filter fun k => k < j) = Finset.range j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf]
    simp [Nat.mul_comm]
  rw [hadd, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  split_ifs with hk
  · have hpow : 2^(k+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    have h' : u ≤ n/2^(k+1) :=
      (Nat.le_div_iff_mul_le (by positivity)).2 ((Nat.mul_le_mul_left _ hpow).trans hu)
    rw [min_eq_left h', min_eq_left ((Nat.sub_le _ _).trans h')]
    omega
  · simp

private theorem ancestorBound (n m q u r : ℕ) (hu : 0 < u) (hun : u ≤ n)
    (hn : n ≤ 2^m) (hm : 2^m < 2*n) (hv : u^2 < 8*(n*2^q)*2^r) :
    ∃ j ≤ m, u*2^j ≤ n ∧ m-r ≤ q+2*j+5 := by
  let j := Nat.log 2 (n/u)
  have hpos : 0 < n/u := Nat.div_pos hun hu
  have hlo : u*2^j ≤ n := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hu).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hhi : n < u*2^(j+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_pow_succ_log_self (by decide) _)
  have hj : j ≤ m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have h := Nat.mul_le_mul_right (2^j) (show 1 ≤ u by omega)
    simpa only [Nat.one_mul] using h.trans (hlo.trans hn)
  refine ⟨j, hj, hlo, ?_⟩
  have hsq : n^2 < n*2^(q+r+2*j+5) := calc
    n^2 < (u*2^(j+1))^2 := Nat.pow_lt_pow_left hhi (by decide)
    _ = u^2*(2^(j+1))^2 := by ring
    _ < (8*(n*2^q)*2^r)*(2^(j+1))^2 :=
      Nat.mul_lt_mul_of_pos_right hv (by positivity)
    _ = n*2^(q+r+2*j+5) := by
      rw [← pow_mul, show (j + 1)*2 = 2*j+2 by omega]
      rw [show q+r+2*j+5 = q+r+(2*j+2)+3 by omega]
      simp only [pow_add]
      norm_num
      ring
  have ht : n < 2^(q+r+2*j+5) := by
    rw [pow_two] at hsq
    exact Nat.lt_of_mul_lt_mul_left hsq
  have he : 2^m < 2^(q+r+2*j+5+1) := by
    rw [pow_succ, Nat.mul_comm]
    exact hm.trans (Nat.mul_lt_mul_of_pos_left ht (by decide))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp he
  omega

private def covered {V : Type*} [DecidableEq V] (L : List (Finset V × ℕ)) : Finset V :=
  L.foldr (fun A S => A.1 ∪ S) ∅

private def cost {V : Type*} (m : ℕ) (L : List (Finset V × ℕ)) : ℕ :=
  (L.map fun A => A.1.card * (m-A.2)).sum

private theorem blockList {V : Type*} [DecidableEq V] (n m q : ℕ) (hn : n ≤ 2^m)
    (hm : 2^m < 2*n) (c : V → ℕ) (hc : ∀ x, 0 < c x) (S : Finset V) (hSn : S.card ≤ n)
    (hT : ∑ x ∈ S, c x ≤ n*2^q) :
    ∃ L : List (Finset V × ℕ), covered L = S ∧
      L.Pairwise (fun A B => Disjoint A.1 B.1) ∧
      (∀ A ∈ L, A.1.card = 2^A.2 ∧ A.2 ≤ m ∧ ∃ k, ∀ x ∈ A.1, c x = k) ∧
      cost m L ≤ S.card * (q+5) + 2 * mass n m S.card := by
  classical
  induction S using Finset.strongInductionOn
  next S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨A,r,k,hAS,hA,hcA,hu⟩ := dyadicFiber c hc S hS _ hT
      have hApos : 0 < A.card := hA ▸ (by positivity)
      have hAle := Finset.card_le_card hAS
      have hAne := Finset.card_pos.mp hApos
      have hdiff : S \ A ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro e
        obtain ⟨x,hx⟩ := hAne
        exact (Finset.mem_sdiff.mp (e ▸ hAS hx)).2 hx
      have hcnt := Finset.card_sdiff_of_subset hAS
      have ht' : ∑ x ∈ S \ A, c x ≤ n*2^q :=
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans hT
      obtain ⟨L,hcov,hdis,hblocks,hcost⟩ := ih _ hdiff
        ((Finset.card_le_card Finset.sdiff_subset).trans hSn) ht'
      obtain ⟨j,hjm,hj,ha⟩ := ancestorBound n m q S.card r
        (Finset.card_pos.mpr hS) hSn hn hm hu
      have hr : r ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hA ▸ hAle.trans (hSn.trans hn))
      refine ⟨(A,r)::L, ?_, ?_, ?_, ?_⟩
      · change A ∪ covered L = S
        rw [hcov]
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        by_cases hx : x ∈ A
        · simp [hx, hAS hx]
        · simp [hx]
      · apply List.pairwise_cons.mpr
        refine ⟨?_, hdis⟩
        intro B hB
        have hBc : B.1 ⊆ covered L := by
          clear hblocks hcost hdis hcov
          induction L with
          | nil => simp at hB
          | cons C L ihL =>
            rcases List.mem_cons.mp hB with rfl | hB
            · exact Finset.subset_union_left
            · exact (ihL hB).trans Finset.subset_union_right
        apply Finset.disjoint_left.mpr
        intro x hx hxB
        have hxin := hBc hxB
        rw [hcov] at hxin
        exact (Finset.mem_sdiff.mp hxin).2 hx
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact ⟨hA,hr,k,hcA⟩
        · exact hblocks B hB
      · have hmass := mass_step n m S.card A.card j hAle hjm hj
        rw [hcnt] at hcost
        have hadd : A.card * (m-r) ≤ A.card * (q+5) + 2*(A.card*j) := calc
          _ ≤ A.card*(q+2*j+5) := Nat.mul_le_mul_left _ ha
          _ = _ := by ring
        have heq : A.card*(q+5)+(S.card-A.card)*(q+5) = S.card*(q+5) := by
          rw [← Nat.add_mul, show A.card + (S.card-A.card) = S.card by omega]
        change A.card * (m-r) + cost m L ≤ _
        omega
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      exact ⟨[], by simpa [covered] using he.symm, by simp, by simp, by simp [cost, he]⟩

private theorem pinColors {V : Type*} [Fintype V] [DecidableEq V] (D : V → Finset V)
    (hD : ∀ x, x ∉ D x) : ∃ c : V → ℕ, (∀ x, 0 < c x) ∧
      (∀ x y, y ∈ D x → c x ≠ c y) ∧
      (∑ x, c x) ≤ Fintype.card V + 2 * ∑ x, (D x).card := by
  classical
  let rev : V → Finset V := fun x => Finset.univ.filter fun y => x ∈ D y
  let adj : V → Finset V := fun x => D x ∪ rev x
  have hm (x y : V) : y ∈ adj x ↔ y ∈ D x ∨ x ∈ D y := by simp [adj, rev]
  obtain ⟨c, hc, hd⟩ := greedyColor adj
    (fun x y h => (hm y x).mpr ((hm x y).mp h).symm)
    (fun x => by simp [hm, hD]) Finset.univ
  refine ⟨fun x => c x+1, fun _ => Nat.succ_pos _, ?_, ?_⟩
  · intro x y hy he
    exact hd x (Finset.mem_univ x) y (Finset.mem_univ y) ((hm x y).mpr (Or.inl hy))
      (Nat.succ.inj he)
  have hr : (∑ x, (rev x).card) = ∑ x, (D x).card := calc
    _ = ∑ x, ∑ y : V, if x ∈ D y then 1 else 0 := by
      simp only [rev, ← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
    _ = ∑ y, ∑ x : V, if x ∈ D y then 1 else 0 := Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    _ ≤ ∑ x, ((D x).card + (rev x).card + 1) :=
      Finset.sum_le_sum fun x hx => Nat.add_le_add_right ((hc x hx).trans (Finset.card_union_le ..)) 1
    _ = _ := by
      simp only [Finset.sum_add_distrib, hr, Finset.sum_const, Nat.nsmul_eq_mul,
        Nat.mul_one, Finset.card_univ]
      ring

private theorem pinBlocks (n m q : ℕ) (hm : 2^m < 2*n) (hn : n ≤ 2^m)
    (D : Fin n → Finset (Fin n)) (hD : ∀ i, i ∉ D i)
    (hp : n + 2 * ∑ i, (D i).card ≤ n*2^q) :
    ∃ L : List (Finset (Fin n) × ℕ), covered L = Finset.univ ∧
      L.Pairwise (fun A B => Disjoint A.1 B.1) ∧
      (∀ A ∈ L, A.1.card = 2^A.2 ∧ A.2 ≤ m ∧ ∀ x ∈ A.1, ∀ y ∈ A.1, y ∉ D x) ∧
      cost m L ≤ n*(q+7) := by
  obtain ⟨c, hc, he, hT⟩ := pinColors D hD
  have hT' : ∑ x, c x ≤ n*2^q := hT.trans (by simpa using hp)
  obtain ⟨L,hcov,hdis,hblk,hcost⟩ := blockList n m q hn hm c hc Finset.univ
    (by simp) hT'
  refine ⟨L,hcov,hdis,?_,?_⟩
  · intro A hA
    obtain ⟨ha, hm, k, hk⟩ := hblk A hA
    exact ⟨ha, hm, fun x hx y hy h => he x y h ((hk x hx).trans (hk y hy).symm)⟩
  · have hm := mass_le n m n
    have h := hcost
    simp only [Finset.card_univ, Fintype.card_fin] at h
    rw [show n*(q+7) = n*(q+5)+2*n by ring]
    omega

private def weight {α : Type*} (r : α → ℕ) (L : List α) : ℕ :=
  (L.map fun a => 2^r a).sum

private theorem packSplitAux {α : Type*} (r : α → ℕ) (right : ℕ) (L : List α)
    (hs : L.Pairwise fun a b => r b ≤ r a) (c : ℕ)
    (hc : ∀ a ∈ L, 2^r a ∣ c) (hw : weight r L ≤ c+right) :
    ∃ A B, L = A ++ B ∧ weight r A ≤ c ∧ weight r B ≤ right := by
  induction L generalizing c with
  | nil => exact ⟨[],[],rfl,by simp [weight],by simp [weight]⟩
  | cons x L ih =>
    by_cases hz : c = 0
    · exact ⟨[],x::L,rfl,by simp [weight],by simpa [hz] using hw⟩
    have hd := hc x (List.mem_cons_self ..)
    have hxl : 2^r x ≤ c := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd
    have hs' := List.pairwise_cons.mp hs
    have hdc : ∀ a ∈ L, 2^r a ∣ c-2^r x := fun a ha =>
      Nat.dvd_sub (hc a (List.mem_cons_of_mem _ ha)) (pow_dvd_pow 2 (hs'.1 a ha))
    have hwt : weight r L ≤ c - 2^r x + right := by
      change 2^r x + weight r L ≤ c + right at hw
      omega
    obtain ⟨A,B,he,hA,hB⟩ := ih hs'.2 _ hdc hwt
    refine ⟨x::A,B,by simpa [he],?_,hB⟩
    change 2^r x + weight r A ≤ c
    omega

private theorem packSplit {α : Type*} (r : α → ℕ) (h : ℕ) (L : List α)
    (hs : L.Pairwise fun a b => r b ≤ r a)
    (hb : ∀ a ∈ L, r a ≤ h) (hw : weight r L ≤ 2^(h+1)) :
    ∃ A B, L = A ++ B ∧ weight r A ≤ 2^h ∧ weight r B ≤ 2^h := by
  apply packSplitAux r (2^h) L hs (2^h)
  · exact fun a ha => pow_dvd_pow 2 (hb a ha)
  · simpa [pow_succ, Nat.mul_two] using hw

private theorem cover_append {V : Type*} [DecidableEq V] (L K : List (Finset V × ℕ)) :
    covered (L++K) = covered L ∪ covered K := by
  induction L with
  | nil => simp [covered]
  | cons a L ih =>
    change a.1 ∪ covered (L++K) = (a.1 ∪ covered L) ∪ covered K
    rw [ih,Finset.union_assoc]

private theorem mem_cover {V : Type*} [DecidableEq V] (L : List (Finset V × ℕ)) (i : V) :
    i ∈ covered L ↔ ∃ A ∈ L, i ∈ A.1 := by
  induction L with
  | nil => simp [covered]
  | cons a L ih =>
    change i ∈ a.1 ∪ covered L ↔ _
    simp only [Finset.mem_union,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨A,hA,hi⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨A,Or.inr hA,hi⟩
    · rintro ⟨A,rfl | hA,hi⟩
      · exact Or.inl hi
      · exact Or.inr ⟨A,hA,hi⟩

private theorem cover_disjoint {V : Type*} [DecidableEq V] {L K : List (Finset V × ℕ)}
    (h : ∀ A ∈ L, ∀ B ∈ K, Disjoint A.1 B.1) :
    Disjoint (covered L) (covered K) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨A,hA,hx⟩ := (mem_cover L x).mp hx
  obtain ⟨B,hB,hy⟩ := (mem_cover K x).mp hy
  exact Finset.disjoint_left.mp (h A hA B hB) hx hy

private theorem weight_cover {V : Type*} [DecidableEq V] (L : List (Finset V × ℕ))
    (hd : L.Pairwise fun A B => Disjoint A.1 B.1)
    (hs : ∀ A ∈ L, A.1.card = 2^A.2) : weight Prod.snd L = (covered L).card := by
  induction L with
  | nil => simp [weight,covered]
  | cons a L ih =>
    have hd' := List.pairwise_cons.mp hd
    have hz : Disjoint a.1 (covered L) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨B,hB,hy⟩ := (mem_cover L x).mp hy
      exact Finset.disjoint_left.mp (hd'.1 B hB) hx hy
    change 2^a.2 + weight Prod.snd L = (a.1 ∪ covered L).card
    rw [Finset.card_union_of_disjoint hz, hs a (List.mem_cons_self ..),
      ih hd'.2 (fun A hA => hs A (List.mem_cons_of_mem _ hA))]

private theorem cost_append {V : Type*} (h : ℕ) (L K : List (Finset V × ℕ)) :
    cost h (L++K) = cost h L + cost h K := by simp [cost]

private theorem cost_step {V : Type*} [DecidableEq V] (h : ℕ) (L : List (Finset V × ℕ))
    (hd : L.Pairwise fun A B => Disjoint A.1 B.1)
    (hr : ∀ A ∈ L, A.2 ≤ h) :
    cost (h+1) L = cost h L + (covered L).card := by
  induction L with
  | nil => simp [cost,covered]
  | cons a L ih =>
    have hd' := List.pairwise_cons.mp hd
    have hz : Disjoint a.1 (covered L) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨B,hB,hy⟩ := (mem_cover L x).mp hy
      exact Finset.disjoint_left.mp (hd'.1 B hB) hx hy
    change a.1.card*((h+1)-a.2) + cost (h+1) L =
      a.1.card*(h-a.2) + cost h L + (a.1 ∪ covered L).card
    have ha := hr a (List.mem_cons_self ..)
    rw [Finset.card_union_of_disjoint hz, ih hd'.2 (fun A hA => hr A (List.mem_cons_of_mem _ hA)),
      show (h+1)-a.2 = (h-a.2)+1 by omega, Nat.mul_add, Nat.mul_one]
    omega

private abbrev Node (N : ℕ) := Finset (Fin N) × ℕ
private abbrev Bank (N : ℕ) := Finset (Node N)

private def available {N : ℕ} (B : Bank N) (w : Node N) : Prop :=
  w ∈ B ∨ ∃ i, w = ({i}, 0)

private theorem available_mono {N : ℕ} {B H : Bank N} (h : B ⊆ H) {w : Node N}
    (hw : available B w) : available H w := hw.imp (fun hmem => h hmem) id

private def join {N : ℕ} (a b : Node N) : Node N := (a.1 ∪ b.1, max a.2 b.2+1)

private def legal {N : ℕ} (B H : Bank N) : Prop :=
  ∀ w ∈ H, ∃ a b : Node N, available (B ∪ H) a ∧ available (B ∪ H) b ∧ w = join a b

private theorem legal_empty {N : ℕ} (B : Bank N) : legal B ∅ := by simp [legal]

private theorem legal_chain {N : ℕ} {B H K : Bank N} (hH : legal B H)
    (hK : legal (B ∪ H) K) : legal B (H ∪ K) := by
  intro w hw
  rcases Finset.mem_union.mp hw with hw | hw
  · obtain ⟨a,b,ha,hb,e⟩ := hH w hw
    have h : B ∪ H ⊆ B ∪ (H ∪ K) := Finset.union_subset_union (fun _ h => h) Finset.subset_union_left
    exact ⟨a,b,available_mono h ha,available_mono h hb,e⟩
  · simpa only [Finset.union_assoc] using hK w hw

private theorem addJoins {N : ℕ} {ι : Type*} (G : Bank N) (S : Finset ι)
    (a b : ι → Node N) (ha : ∀ i ∈ S, available G (a i)) (hb : ∀ i ∈ S, available G (b i)) :
    ∃ H : Bank N, legal G H ∧ H.card ≤ S.card ∧ ∀ i ∈ S, available (G ∪ H) (join (a i) (b i)) := by
  classical
  let H := S.image fun i => join (a i) (b i)
  refine ⟨H,?_,Finset.card_image_le,?_⟩
  · intro w hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨_,_,available_mono Finset.subset_union_left (ha i hi),
      available_mono Finset.subset_union_left (hb i hi),rfl⟩
  · intro i hi
    exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))

private theorem depth_join {N : ℕ} {a b : Node N} {d : ℕ} (ha : a.2 ≤ d) (hb : b.2 ≤ d) :
    (join a b).2 ≤ d+1 := Nat.succ_le_succ (max_le ha hb)

private def preBits {N : ℕ} (f : ℕ → Node N) (k : ℕ) : Finset (Fin N) :=
  (Finset.range k).biUnion fun i => (f i).1

private theorem mem_prefix {N : ℕ} {f : ℕ → Node N} {k : ℕ} {x : Fin N} :
    x ∈ preBits f k ↔ ∃ i < k, x ∈ (f i).1 := by
  simp [preBits]

private theorem prefix_succ {N : ℕ} (f : ℕ → Node N) (k : ℕ) :
    preBits f (k+1) = preBits f k ∪ (f k).1 := by
  ext x
  simp only [mem_prefix, Finset.mem_union]
  constructor
  · rintro ⟨i,hi,hx⟩
    by_cases e : i = k
    · exact Or.inr (e ▸ hx)
    · exact Or.inl ⟨i,by omega,hx⟩
  · rintro (⟨i,hi,hx⟩ | hx)
    · exact ⟨i,by omega,hx⟩
    · exact ⟨k,by omega,hx⟩

private theorem prefix_add {N : ℕ} (f : ℕ → Node N) (j k : ℕ) :
    preBits f (j+k) = preBits f j ∪ preBits (fun i => f (j+i)) k := by
  induction k with
  | zero => simp [preBits]
  | succ k ih =>
      rw [← Nat.add_assoc, prefix_succ, prefix_succ (fun i => f (j+i)), ih, Finset.union_assoc]

private theorem prefix_pairs {N : ℕ} (f : ℕ → Node N) (k : ℕ) :
    preBits (fun i => join (f (2*i)) (f (2*i+1))) k = preBits f (2*k) := by
  induction k with
  | zero => simp [preBits]
  | succ k ih =>
      rw [prefix_succ, ih, show 2*(k+1) = 2*k+1+1 by omega, prefix_succ, prefix_succ]
      exact (Finset.union_assoc ..).symm

private theorem avail_left {N : ℕ} {B H : Bank N} {w : Node N}
    (h : available B w) : available (B ∪ H) w :=
  available_mono Finset.subset_union_left h

private theorem chain_card {N : ℕ} {H K : Bank N} {a b : ℕ}
    (ha : H.card ≤ a) (hb : K.card ≤ b) : (H ∪ K).card ≤ a+b :=
  (Finset.card_union_le ..).trans (Nat.add_le_add ha hb)

private def scanSpec {N : ℕ} (B : Bank N) (f g : ℕ → Node N)
    (k d : ℕ) : Prop :=
  ∀ i < k, available B (g i) ∧ (g i).2 ≤ d ∧ (g i).1 = preBits f (i+1)

private theorem scanPairExpand {N : ℕ} (B : Bank N) (f g : ℕ → Node N) (k d : ℕ)
    (hf : ∀ i < 2*k, available B (f i) ∧ (f i).2 ≤ d)
    (hg : scanSpec B (fun i => join (f (2*i)) (f (2*i+1))) g k d) :
    ∃ H p, legal B H ∧ H.card ≤ k ∧ scanSpec (B ∪ H) f p (2*k) (d+1) ∧
      ∀ i < k, p (2*i+1) = g i := by
  let S := (Finset.range k).erase 0
  obtain ⟨H, hh, hH, hp⟩ := addJoins B S (fun i => g (i-1)) (fun i => f (2*i))
    (fun i hi => (hg _ (by have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; omega)).1)
    (fun i hi => (hf _ (by have := Finset.mem_range.mp (Finset.mem_erase.mp hi).2; omega)).1)
  let p := fun i => if i = 0 then f 0 else if i % 2 = 1 then g (i/2)
    else join (g (i/2-1)) (f i)
  refine ⟨H,p,hh,hH.trans (by simpa [S] using Finset.card_erase_le (s := Finset.range k) (a := 0)),?_,?_⟩
  · intro i hi
    by_cases iz : i = 0
    · subst i
      have h := hf 0 hi
      exact ⟨by simpa [p] using avail_left h.1, by simpa [p] using h.2.trans (Nat.le_succ _),
        by simp [p, prefix_succ, preBits]⟩
    by_cases io : i % 2 = 1
    · have h := hg (i/2) (by omega)
      simp only [p, if_neg iz, if_pos io]
      refine ⟨avail_left h.1,h.2.1.trans (Nat.le_succ _),?_⟩
      rw [h.2.2,prefix_pairs,show 2*(i/2+1) = i+1 by omega]
    · have hn : i/2 ≠ 0 := by omega
      have hi' : i/2 < k := by omega
      have h := hg (i/2-1) (by omega)
      have he : 2*(i/2) = i := by omega
      simp only [p, if_neg iz, if_neg io]
      refine ⟨?_,depth_join h.2.1 (hf i hi).2,?_⟩
      · have hh := hp (i/2) (Finset.mem_erase.mpr ⟨hn, Finset.mem_range.mpr hi'⟩)
        simpa only [he] using hh
      · change (g (i/2-1)).1 ∪ (f i).1 = _
        rw [h.2.2,prefix_pairs,show 2*(i/2-1+1) = i by omega,prefix_succ]
  · intro i _
    simp only [p, show 2*i+1 ≠ 0 by omega, if_false,
      show (2*i+1)%2 = 1 by omega, if_true, show (2*i+1)/2 = i by omega]

private theorem scanMerge {N : ℕ} (B : Bank N) (f a b : ℕ → Node N) (k d : ℕ)
    (hk : 0 < k) (ha : scanSpec B f a k (d+1)) (ha' : (a (k-1)).2 ≤ d)
    (hb : scanSpec B (fun i => f (k+i)) b k d) :
    ∃ H c, legal B H ∧ H.card ≤ k ∧ scanSpec (B ∪ H) f c (2*k) (d+1) := by
  have htot := ha (k-1) (by omega)
  have hs : (a (k-1)).1 = preBits f k := by simpa only [show k-1+1 = k by omega] using htot.2.2
  obtain ⟨H,hlegal,hcard,havail⟩ := addJoins B (Finset.range k) (fun _ => a (k-1)) b
    (fun _ _ => htot.1) (fun i hi => (hb i (Finset.mem_range.mp hi)).1)
  refine ⟨H,fun i => if i < k then a i else join (a (k-1)) (b (i-k)),
    hlegal,by simpa using hcard,?_⟩
  intro i hi
  by_cases hl : i < k
  · have h := ha i hl
    simpa only [if_pos hl] using And.intro (avail_left (H := H) h.1) h.2
  · have hi' : i-k < k := by omega
    have h := hb (i-k) hi'
    simp only [if_neg hl]
    refine ⟨havail _ (Finset.mem_range.mpr hi'),depth_join ha' h.2.1,?_⟩
    change (a (k-1)).1 ∪ (b (i-k)).1 = _
    rw [hs,h.2.2,← prefix_add,show k+(i-k+1) = i+1 by omega]

private theorem scanMono {N : ℕ} {B H : Bank N} {f g : ℕ → Node N} {k d e : ℕ}
    (hB : B ⊆ H) (hde : d ≤ e) (hg : scanSpec B f g k d) : scanSpec H f g k e :=
  fun i hi => let h := hg i hi; ⟨available_mono hB h.1,h.2.1.trans hde,h.2.2⟩

private theorem scanExact {N : ℕ} (h : ℕ) (B : Bank N) (f : ℕ → Node N) (d : ℕ)
    (hf : ∀ i < 2^h, available B (f i) ∧ (f i).2 ≤ d) :
    ∃ H g, legal B H ∧ H.card ≤ 4*2^h ∧ scanSpec (B ∪ H) f g (2^h) (d+h) := by
  induction h using Nat.strong_induction_on generalizing B f d
  next h ih =>
    rcases h with _ | h
    · refine ⟨∅,f,legal_empty B,by simp,?_⟩
      intro i hi
      have hi' : i = 0 := by simpa using hi
      subst i
      have h := hf 0 (by decide)
      exact ⟨avail_left h.1,by simpa using h.2,by simp [prefix_succ,preBits]⟩
    rcases h with _ | h
    · have hl : scanSpec B f f 1 (d+1) := by
        intro i hi
        have hi' : i = 0 := by omega
        subst i
        exact ⟨(hf 0 (by decide)).1,(hf 0 (by decide)).2.trans (Nat.le_succ _),
          by simp [prefix_succ,preBits]⟩
      have hr : scanSpec B (fun i => f (1+i)) (fun i => f (1+i)) 1 d := by
        intro i hi
        have hi' : i = 0 := by omega
        subst i
        exact ⟨(hf 1 (by decide)).1,(hf 1 (by decide)).2,by simp [prefix_succ,preBits]⟩
      obtain ⟨H,c,hH,hcard,hc⟩ := scanMerge B f f (fun i => f (1+i)) 1 d
        (by decide) hl (hf 0 (by decide)).2 hr
      exact ⟨H,c,hH,hcard.trans (by decide),hc⟩
    let t := 2^h
    let k := 2*t
    have ht : 0 < t := by dsimp [t]; positivity
    have hk : 0 < k := by dsimp [k]; omega
    have he : 2^(h+1+1) = 2*k := by simp [k,t,pow_succ]; ring
    have he' : 2^(h+1) = k := by simp [k,t,pow_succ]; ring
    let pair := fun i => join (f (2*i)) (f (2*i+1))
    obtain ⟨H₁, hh₁, hc₁, hw₁⟩ := addJoins B (Finset.range t)
      (fun i => f (2*i)) (fun i => f (2*i+1))
      (fun i hi => (hf _ (by rw [he]; have := Finset.mem_range.mp hi; dsimp [k]; omega)).1)
      (fun i hi => (hf _ (by rw [he]; have := Finset.mem_range.mp hi; dsimp [k]; omega)).1)
    let B₁ := B ∪ H₁
    obtain ⟨H₂,g,hh₂,hc₂,hw₂⟩ := ih h (by omega) B₁ pair (d+1) (by
      intro i hi
      refine ⟨hw₁ i (Finset.mem_range.mpr hi), depth_join (hf _ ?_).2 (hf _ ?_).2⟩ <;>
        rw [he] <;> change i < t at hi <;> dsimp [k] <;> omega)
    let B₂ := B₁ ∪ H₂
    let e := d+1+h
    obtain ⟨H₃,a,hh₃,hc₃,ha,ha'⟩ := scanPairExpand B₂ f g t e (by
      intro i hi
      have hx := hf i (by rw [he]; dsimp [k]; omega)
      exact ⟨avail_left (avail_left hx.1), by dsimp [e]; omega⟩) hw₂
    let B₃ := B₂ ∪ H₃
    have ha' : (a (k-1)).2 ≤ e := by
      have h := ha' (t-1) (by omega)
      have hh : 2*(t-1)+1 = k-1 := by dsimp [k]; omega
      rw [hh] at h
      rw [h]
      exact (hw₂ (t-1) (by change t-1 < t; omega)).2.1
    obtain ⟨H₄,b,hh₄,hc₄,hb⟩ := ih (h+1) (by omega) B₃ (fun i => f (k+i)) d (by
      intro i hi
      rw [he'] at hi
      have hx := hf (k+i) (by rw [he]; omega)
      exact ⟨avail_left (avail_left (avail_left hx.1)),hx.2⟩)
    let B₄ := B₃ ∪ H₄
    have hb : scanSpec B₄ (fun i => f (k+i)) b k e := by
      simpa only [he', show d+(h+1) = e by dsimp [e]; omega] using hb
    obtain ⟨H₅,c,hh₅,hc₅,hf₅⟩ := scanMerge B₄ f a b k e hk
      (scanMono Finset.subset_union_left (Nat.le_refl _) ha) ha' hb
    refine ⟨H₁ ∪ (H₂ ∪ (H₃ ∪ (H₄ ∪ H₅))), c,
      legal_chain hh₁ (legal_chain hh₂ (legal_chain hh₃ (legal_chain hh₄ hh₅))), ?_, ?_⟩
    · have h₁ : H₁.card ≤ t := by simpa using hc₁
      have h₄ : H₄.card ≤ 4*k := by simpa only [he'] using hc₄
      have hsum := chain_card h₁ (chain_card hc₂ (chain_card hc₃ (chain_card h₄ hc₅)))
      rw [he]
      change H₂.card ≤ 4*t at hc₂
      change ((H₁ ∪ (H₂ ∪ (H₃ ∪ (H₄ ∪ H₅)))).card ≤ _) at hsum
      dsimp [k] at *
      omega
    · simpa only [he, show d+(h+1+1) = e+1 by dsimp [e]; omega, B₄, B₃, B₂, B₁,
        Finset.union_assoc] using hf₅

private def signSpec {N : ℕ} (B : Bank N) (f p g : ℕ → Node N)
    (k d : ℕ) : Prop :=
  ∀ i < k, available B (g i) ∧ (g i).2 ≤ d ∧ (g i).1 = preBits f i ∪ (p i).1

private def totalSpec {N : ℕ} (B : Bank N) (f : ℕ → Node N) (a : Node N)
    (k d : ℕ) : Prop :=
  available B a ∧ a.2 ≤ d ∧ a.1 = preBits f k

private theorem signRelaxed {N : ℕ} (h : ℕ) (B : Bank N) (f p : ℕ → Node N) (d : ℕ)
    (hf : ∀ i < 2^h, available B (f i) ∧ (f i).2 ≤ d)
    (hp : ∀ i < 2^h, available B (p i) ∧ (p i).2 ≤ d) :
    ∃ H g a, legal B H ∧ H.card ≤ 4*2^h ∧
      signSpec (B ∪ H) f p g (2^h) (d+h+1) ∧ totalSpec (B ∪ H) f a (2^h) (d+h) := by
  rcases h with _ | h
  · refine ⟨∅,p,f 0,legal_empty B,by simp,?_,?_⟩
    · intro i hi
      have hi' : i = 0 := by simpa using hi
      subst i
      have h := hp 0 (by decide)
      exact ⟨avail_left h.1,by simpa using h.2.trans (Nat.le_succ _),by simp [preBits]⟩
    · have h := hf 0 (by decide)
      exact ⟨avail_left h.1,by simpa using h.2,by simp [prefix_succ,preBits]⟩
  let k := 2^h
  have hk : 0 < k := by dsimp [k]; positivity
  have he : 2^(h+1) = 2*k := by simp [k,pow_succ,Nat.mul_comm]
  let e := d+h+1
  let S := Finset.range k
  have hf' i (hi : i < 2*k) := hf i (he.symm ▸ hi)
  have hp' i (hi : i < 2*k) := hp i (he.symm ▸ hi)
  let pair := fun i => join (f (2*i)) (f (2*i+1))
  obtain ⟨H₁,h₁,hc₁,hw₁⟩ := addJoins B S (fun i => f (2*i)) (fun i => f (2*i+1))
    (fun i hi => (hf' _ (by have := Finset.mem_range.mp hi; omega)).1)
    (fun i hi => (hf' _ (by have := Finset.mem_range.mp hi; omega)).1)
  let B₁ := B ∪ H₁
  obtain ⟨H₂,a,h₂,hc₂,hw₂⟩ := scanExact h B₁ pair (d+1) (by
    intro i hi
    change i < k at hi
    exact ⟨hw₁ i (Finset.mem_range.mpr hi),depth_join (hf' _ (by omega)).2 (hf' _ (by omega)).2⟩)
  let B₂ := B₁ ∪ H₂
  obtain ⟨H₃,h₃,hc₃,hw₃⟩ := addJoins B₂ S (fun i => f (2*i)) (fun i => p (2*i+1))
    (fun i hi => avail_left (avail_left (hf' _ (by have := Finset.mem_range.mp hi; omega)).1))
    (fun i hi => avail_left (avail_left (hp' _ (by have := Finset.mem_range.mp hi; omega)).1))
  let B₃ := B₂ ∪ H₃
  let b := fun i => if i%2 = 0 then p i else join (f (2*(i/2))) (p i)
  have hb : ∀ i < 2*k, available B₃ (b i) ∧ (b i).2 ≤ e ∧
      (b i).1 ∪ preBits f (2*(i/2)) = preBits f i ∪ (p i).1 := by
    intro i hi
    by_cases ev : i%2 = 0
    · simp only [b,if_pos ev]
      refine ⟨avail_left (avail_left (avail_left (hp' _ hi).1)),
        (hp' _ hi).2.trans (by dsimp [e]; omega),?_⟩
      rw [show 2*(i/2) = i by omega, Finset.union_comm]
    · have hi' : i/2 < k := by omega
      have io : 2*(i/2)+1 = i := by omega
      simp only [b,if_neg ev]
      refine ⟨?_,(depth_join (hf' _ (by omega)).2 (hp' _ hi).2).trans (by dsimp [e]; omega),?_⟩
      · simpa only [io] using hw₃ (i/2) (Finset.mem_range.mpr hi')
      · change ((f (2*(i/2))).1 ∪ (p i).1) ∪ preBits f (2*(i/2)) = _
        conv_rhs => rw [← io, prefix_succ, io]
        ac_rfl
  let T := (Finset.range (2*k)).filter fun i => 0 < i/2
  obtain ⟨H₄,h₄,hc₄,hw₄⟩ := addJoins B₃ T (fun i => a (i/2-1)) b
    (fun i hi => avail_left (hw₂ _ (by
      have ht := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      change i/2-1 < k
      omega)).1)
    (fun i hi => (hb i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).1)
  let g := fun i => if 0 < i/2 then join (a (i/2-1)) (b i) else b i
  have hg : signSpec (B₃ ∪ H₄) f p g (2*k) (e+1) := by
    intro i hi
    have hb' := hb i hi
    by_cases hs : 0 < i/2
    · have h := hw₂ (i/2-1) (by change i/2-1 < k; omega)
      have hdepth : (a (i/2-1)).2 ≤ e := h.2.1.trans (by dsimp [e]; omega)
      simp only [g,ite_eq_left hs]
      refine ⟨hw₄ i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hs⟩),
        depth_join hdepth hb'.2.1,?_⟩
      change (a (i/2-1)).1 ∪ (b i).1 = _
      rw [h.2.2,prefix_pairs,show 2*(i/2-1+1) = 2*(i/2) by omega,Finset.union_comm]
      exact hb'.2.2
    · simp only [g,if_neg hs]
      refine ⟨avail_left hb'.1,hb'.2.1.trans (Nat.le_succ _),?_⟩
      simpa [show i/2 = 0 by omega,preBits] using hb'.2.2
  have ht := hw₂ (k-1) (by change k-1 < k; omega)
  have ha : totalSpec (B₃ ∪ H₄) f (a (k-1)) (2*k) e := by
    refine ⟨avail_left (avail_left ht.1),by simpa [e,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht.2.1,?_⟩
    rw [ht.2.2,prefix_pairs,show k-1+1 = k by omega]
  refine ⟨H₁ ∪ (H₂ ∪ (H₃ ∪ H₄)),g,a (k-1),legal_chain h₁ (legal_chain h₂ (legal_chain h₃ h₄)),?_,?_,?_⟩
  · have ha : H₁.card ≤ k := by simpa [S] using hc₁
    have hb : H₃.card ≤ k := by simpa [S] using hc₃
    have hc : H₄.card ≤ 2*k := hc₄.trans ((Finset.card_filter_le ..).trans_eq (Finset.card_range _))
    have hs := chain_card ha (chain_card hc₂ (chain_card hb hc))
    rw [he]
    change H₂.card ≤ 4*k at hc₂
    change (H₁ ∪ (H₂ ∪ (H₃ ∪ H₄))).card ≤ _ at hs
    omega
  · simpa only [he, e, Nat.add_assoc, B₃, B₂, B₁, Finset.union_assoc] using hg
  · simpa only [he, e, Nat.add_assoc, B₃, B₂, B₁, Finset.union_assoc] using ha

private theorem signExact {N : ℕ} (h : ℕ) (B : Bank N) (f p : ℕ → Node N) (d : ℕ)
    (hf : ∀ i < 2^h, available B (f i) ∧ (f i).2 ≤ d)
    (hp : ∀ i < 2^h, available B (p i) ∧ (p i).2 ≤ d) :
    ∃ H g a, legal B H ∧ H.card+1 ≤ 6*2^h ∧
      signSpec (B ∪ H) f p g (2^h) (d+h) ∧ totalSpec (B ∪ H) f a (2^h) (d+h) := by
  induction h generalizing B f p with
  | zero =>
    refine ⟨∅,p,f 0,legal_empty B,by simp,?_,?_⟩
    · intro i hi
      have hi' : i = 0 := by simpa using hi
      subst i
      have h := hp 0 (by decide)
      exact ⟨avail_left h.1,by simpa using h.2,by simp [preBits]⟩
    · have h := hf 0 (by decide)
      exact ⟨avail_left h.1,by simpa using h.2,by simp [prefix_succ,preBits]⟩
  | succ h ih =>
    let k := 2^h
    have hk : 0 < k := by dsimp [k]; positivity
    have he : 2^(h+1) = 2*k := by simp [k,pow_succ,Nat.mul_comm]
    let e := d+h
    obtain ⟨H₁,a,ta,h₁,hc₁,ha,hta⟩ := signRelaxed h B f p d
      (fun i hi => hf i (by rw [he]; change i < k at hi; omega))
      (fun i hi => hp i (by rw [he]; change i < k at hi; omega))
    let B₁ := B ∪ H₁
    let f' := fun i => f (k+i)
    let p' := fun i => p (k+i)
    have hshift (i : ℕ) (hi : i < 2^h) : k+i < 2^(h+1) := by
      change i < k at hi
      rw [he]; omega
    obtain ⟨H₂,b,tb,h₂,hc₂,hb,htb⟩ := ih B₁ f' p'
      (fun i hi => let w := hf _ (hshift i hi); ⟨avail_left w.1,w.2⟩)
      (fun i hi => let w := hp _ (hshift i hi); ⟨avail_left w.1,w.2⟩)
    let B₂ := B₁ ∪ H₂
    let right := fun i => if i = k then tb else b i
    have hav (i : ℕ) (hi : i < k+1) : available B₂ (right i) := by
      by_cases he : i = k
      · simpa [right,he] using htb.1
      · simpa [right,he] using (hb i (by change i < k; omega)).1
    obtain ⟨H₃,h₃,hc₃,hw₃⟩ := addJoins B₂ (Finset.range (k+1)) (fun _ => ta) right
      (fun _ _ => avail_left hta.1) (fun i hi => hav i (Finset.mem_range.mp hi))
    let B₃ := B₂ ∪ H₃
    let c := fun i => if i < k then a i else join ta (b (i-k))
    have hc : signSpec B₃ f p c (2*k) (e+1) := by
      intro i hi
      by_cases hl : i < k
      · have hh := ha i hl
        simp only [c,ite_eq_left hl]
        exact ⟨avail_left (avail_left hh.1),hh.2⟩
      · have hi' : i-k < k := by omega
        have h := hb _ hi'
        simp only [c,if_neg hl]
        refine ⟨?_,depth_join hta.2.1 h.2.1,?_⟩
        · have hw := hw₃ (i-k) (Finset.mem_range.mpr (show i-k < k+1 by omega))
          simpa only [right, if_neg (show i-k ≠ k by omega)] using hw
        · change ta.1 ∪ (b (i-k)).1 = _
          rw [hta.2.2,h.2.2,← Finset.union_assoc]
          rw [show p' (i-k) = p i by dsimp [p']; congr 1; omega]
          change preBits f k ∪ preBits (fun j => f (k+j)) (i-k) ∪ (p i).1 = _
          rw [← prefix_add,show k+(i-k)=i by omega]
    have ht : totalSpec B₃ f (join ta tb) (2*k) (e+1) := by
      refine ⟨?_,depth_join hta.2.1 htb.2.1,?_⟩
      · have hw := hw₃ k (Finset.mem_range.mpr (Nat.lt_succ_self _))
        simpa only [right,if_pos rfl] using hw
      · change ta.1 ∪ tb.1 = _
        rw [hta.2.2,htb.2.2]
        change preBits f k ∪ preBits (fun j => f (k+j)) k = _
        rw [← prefix_add,show k+k=2*k by omega]
    refine ⟨H₁ ∪ (H₂ ∪ H₃),c,join ta tb,legal_chain h₁ (legal_chain h₂ h₃),?_,?_,?_⟩
    · have hc₁' : H₁.card ≤ 4*k := hc₁
      have hc₂' : H₂.card ≤ 6*k-1 := by change H₂.card+1 ≤ 6*k at hc₂; omega
      have hc₃' : H₃.card ≤ k+1 := by simpa only [Finset.card_range] using hc₃
      have hs := chain_card hc₁' (chain_card hc₂' hc₃')
      rw [he]
      omega
    · simpa only [he,e,Nat.add_assoc,B₃,B₂,B₁,Finset.union_assoc] using hc
    · simpa only [he,e,Nat.add_assoc,B₃,B₂,B₁,Finset.union_assoc] using ht

private def neg {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨2*i.val,by have := i.isLt; omega⟩
private def pos {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by have := i.isLt; omega⟩

private def inNode {N : ℕ} (i : Fin N) : Node N := ({i},0)

private theorem avail_in {N : ℕ} (B : Bank N) (i : Fin N) : available B (inNode i) :=
  Or.inr ⟨i,rfl⟩

private def signs {n : ℕ} (i : Fin n) (R : Finset (Fin n)) : Finset (Fin (2*n)) :=
  R.image neg ∪ {pos i}

private def Built {n : ℕ} (D : Fin n → Finset (Fin n)) (S : Finset (Fin n))
    (B : Bank (2*n)) (h : ℕ) (a : Node (2*n)) (R : Fin n → Finset (Fin n))
    (w : Fin n → Node (2*n)) : Prop :=
  (available B a ∧ a.2 ≤ h ∧ a.1 = S.image neg) ∧
  (∀ i ∈ S, R i ⊆ S.erase i ∧ D i ∩ S ⊆ R i ∧
    available B (w i) ∧ (w i).2 ≤ h ∧ (w i).1 = signs i (R i)) ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i ∈ R j ∨ j ∈ R i

private theorem built_mono {n : ℕ} {D : Fin n → Finset (Fin n)} {S : Finset (Fin n)}
    {B H : Bank (2*n)} {h k : ℕ} {a R w}
    (hB : B ⊆ H) (hh : h ≤ k) (hb : Built D S B h a R w) : Built D S H k a R w :=
  ⟨⟨available_mono hB hb.1.1,hb.1.2.1.trans hh,hb.1.2.2⟩,
    fun i hi => let h := hb.2.1 i hi
      ⟨h.1,h.2.1,available_mono hB h.2.2.1,h.2.2.2.1.trans hh,h.2.2.2.2⟩,hb.2.2⟩

private theorem singleBlock {n h : ℕ} (D : Fin n → Finset (Fin n)) (S : Finset (Fin n))
    (hS : S.card = 2^h) (hind : ∀ i ∈ S, ∀ j ∈ S, j ∉ D i) (B : Bank (2*n)) :
    ∃ H a R w, legal B H ∧ H.card+1 ≤ 6*S.card ∧ Built D S (B ∪ H) h a R w := by
  classical
  let e : Fin (2^h) ≃ {i // i ∈ S} := (Finset.equivFinOfCardEq hS).symm
  let lab := fun k : ℕ =>
    (e (if hk : k < 2^h then ⟨k,hk⟩ else ⟨0,by positivity⟩)).val
  have hl (k : ℕ) (hk : k < 2^h) : lab k = e ⟨k,hk⟩ := by simp [lab,hk]
  have hmem (k : ℕ) : lab k ∈ S := (e _).property
  let idx := fun i : Fin n => if hi : i ∈ S then (e.symm ⟨i,hi⟩).val else 0
  have hidx (i : Fin n) (hi : i ∈ S) : idx i < 2^h := by
    simpa [idx,hi] using (e.symm ⟨i,hi⟩).isLt
  have hback (i : Fin n) (hi : i ∈ S) : lab (idx i) = i := by
    rw [hl _ (hidx i hi)]
    simp [idx,hi]
  have hinj (i j : ℕ) (hi : i < 2^h) (hj : j < 2^h) (he : lab i = lab j) : i = j := by
    rw [hl _ hi,hl _ hj] at he
    exact congrArg Fin.val (e.injective (Subtype.ext he))
  let f := fun k => inNode (neg (lab k))
  let p := fun k => inNode (pos (lab k))
  let R := fun i => (Finset.range (idx i)).image lab
  have hpre (k : ℕ) : preBits f k = ((Finset.range k).image lab).image neg := by
    ext l
    simp only [mem_prefix, Finset.mem_image, Finset.mem_range, f, inNode, Finset.mem_singleton]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨lab j,⟨j,hj,rfl⟩,rfl⟩
    · rintro ⟨i,⟨j,hj,rfl⟩,rfl⟩
      exact ⟨j,hj,rfl⟩
  have hall : (Finset.range (2^h)).image lab = S := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact hmem _
    · intro hi
      exact Finset.mem_image.mpr ⟨idx i,Finset.mem_range.mpr (hidx i hi),hback i hi⟩
  obtain ⟨H,g,a,hh,hc,hg,ha⟩ := signExact h B f p 0
    (fun i _ => ⟨avail_in B _,Nat.le_refl _⟩) (fun i _ => ⟨avail_in B _,Nat.le_refl _⟩)
  refine ⟨H,a,R,fun i => g (idx i),hh,by simpa only [hS] using hc,?_,?_,?_⟩
  · exact ⟨ha.1,by simpa using ha.2.1,by rw [ha.2.2,hpre,hall]⟩
  · intro i hi
    have hs := hg (idx i) (hidx i hi)
    refine ⟨?_,?_,hs.1,by simpa using hs.2.1,?_⟩
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      have hk' := Finset.mem_range.mp hk
      refine Finset.mem_erase.mpr ⟨?_,hmem _⟩
      intro e
      have := hinj _ _ (hk'.trans (hidx i hi)) (hidx i hi) (e.trans (hback i hi).symm)
      omega
    · intro j hj
      exact (hind i hi j (Finset.mem_inter.mp hj).2 (Finset.mem_inter.mp hj).1).elim
    · rw [hs.2.2,hpre]
      simp [p,inNode,signs,R,hback i hi]
  · intro i hi j hj hne
    have hd : idx i ≠ idx j := fun he =>
      hne ((hback i hi).symm.trans ((congrArg lab he).trans (hback j hj)))
    rcases lt_or_gt_of_ne hd with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨idx i,Finset.mem_range.mpr h,hback i hi⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨idx j,Finset.mem_range.mpr h,hback j hj⟩)

private theorem widenRow {n : ℕ} {i : Fin n} {D A K T : Finset (Fin n)}
    {a w : Node (2*n)} {B : Bank (2*n)} {h : ℕ}
    (hd : Disjoint A K) (hi : i ∈ A) (hs : T ⊆ A.erase i) (hp : D ∩ A ⊆ T)
    (ha : a.1 = K.image neg) (hw : w.1 = signs i T)
    (hv : available B (join w a)) (ha' : a.2 ≤ h) (hw' : w.2 ≤ h) :
    T ∪ K ⊆ (A ∪ K).erase i ∧ D ∩ (A ∪ K) ⊆ T ∪ K ∧
      available B (join w a) ∧ (join w a).2 ≤ h+1 ∧
      (join w a).1 = signs i (T ∪ K) := by
  refine ⟨?_,?_,hv,depth_join hw' ha',?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have he := Finset.mem_erase.mp (hs hx)
      exact Finset.mem_erase.mpr ⟨he.1,Finset.mem_union_left _ he.2⟩
    · have he : x ≠ i := fun e => Finset.disjoint_left.mp hd hi (e ▸ hx)
      exact Finset.mem_erase.mpr ⟨he,Finset.mem_union_right _ hx⟩
  · intro x hx
    obtain ⟨hxD,hx⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (hp (Finset.mem_inter.mpr ⟨hxD,hx⟩))
    · exact Finset.mem_union_right _ hx
  · change w.1 ∪ a.1 = _
    simp only [ha,hw,signs,Finset.image_union]
    ac_rfl

private theorem mergeBuilt {n h : ℕ} (D : Fin n → Finset (Fin n)) (S T : Finset (Fin n))
    (hd : Disjoint S T) (B : Bank (2*n)) {sa ta sr tr sw tw}
    (hS : Built D S B h sa sr sw) (hT : Built D T B h ta tr tw) :
    ∃ H a R w, legal B H ∧ H.card ≤ (S ∪ T).card + 1 ∧
      Built D (S ∪ T) (B ∪ H) (h+1) a R w := by
  classical
  let I := insert none ((S ∪ T).image some)
  let a := fun k : Option (Fin n) => match k with
    | none => sa
    | some i => if i ∈ S then sw i else tw i
  let b := fun k : Option (Fin n) => match k with
    | none => ta
    | some i => if i ∈ S then ta else sa
  have hI (i : Fin n) (hi : i ∈ S ∪ T) : some i ∈ I :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hi)
  have hab (k : Option (Fin n)) (hk : k ∈ I) :
      available B (a k) ∧ available B (b k) := by
    cases k with
    | none => exact ⟨hS.1.1,hT.1.1⟩
    | some i =>
        have hi : i ∈ S ∪ T := by simpa [I] using hk
        by_cases hs : i ∈ S
        · simpa only [a,b,ite_eq_left hs] using And.intro (hS.2.1 i hs).2.2.1 hT.1.1
        · simpa only [a,b,ite_eq_right hs] using And.intro
            (hT.2.1 i ((Finset.mem_union.mp hi).resolve_left hs)).2.2.1 hS.1.1
  obtain ⟨H,hh,hc,hw⟩ := addJoins B I a b (fun i hi => (hab i hi).1) (fun i hi => (hab i hi).2)
  let R := fun i => if i ∈ S then sr i ∪ T else tr i ∪ S
  let w := fun i => join (a (some i)) (b (some i))
  refine ⟨H,join sa ta,R,w,hh,?_,?_,?_,?_⟩
  · exact hc.trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  · refine ⟨hw none (Finset.mem_insert_self ..),depth_join hS.1.2.1 hT.1.2.1,?_⟩
    change sa.1 ∪ ta.1 = _
    rw [hS.1.2.2,hT.1.2.2,Finset.image_union]
  · intro i hi
    by_cases hs : i ∈ S
    · have q := hS.2.1 i hs
      have ha : available (B ∪ H) (join (sw i) ta) := by
        simpa only [a,b,ite_eq_left hs] using hw (some i) (hI i hi)
      simpa only [R,w,a,b,ite_eq_left hs] using
        widenRow hd hs q.1 q.2.1 hT.1.2.2 q.2.2.2.2 ha hT.1.2.1 q.2.2.2.1
    · have ht := (Finset.mem_union.mp hi).resolve_left hs
      have q := hT.2.1 i ht
      have ha : available (B ∪ H) (join (tw i) sa) := by
        simpa only [a,b,ite_eq_right hs] using hw (some i) (hI i hi)
      have hh := widenRow hd.symm ht q.1 q.2.1 hS.1.2.2 q.2.2.2.2 ha hS.1.2.1 q.2.2.2.1
      simpa only [R,w,a,b,ite_eq_right hs,Finset.union_comm T S] using hh
  · intro i hi j hj hij
    by_cases hs : i ∈ S <;> by_cases ht : j ∈ S
    · rcases hS.2.2 i hs j ht hij with h | h
      · exact Or.inl (by simpa [R,ht] using Or.inl h)
      · exact Or.inr (by simpa [R,hs] using Or.inl h)
    · exact Or.inl (by simpa [R,ht] using Or.inr hs)
    · exact Or.inr (by simpa [R,hs] using Or.inr ht)
    · have hi := (Finset.mem_union.mp hi).resolve_left hs
      have hj := (Finset.mem_union.mp hj).resolve_left ht
      rcases hT.2.2 i hi j hj hij with h | h
      · exact Or.inl (by simpa [R,ht] using Or.inl h)
      · exact Or.inr (by simpa [R,hs] using Or.inl h)

private theorem buildBlocks {n : ℕ} (D : Fin n → Finset (Fin n)) (h : ℕ)
    (L : List (Finset (Fin n) × ℕ)) (B : Bank (2*n)) (hne : L ≠ [])
    (hsort : L.Pairwise fun A K => K.2 ≤ A.2)
    (hdis : L.Pairwise fun A K => Disjoint A.1 K.1)
    (hok : ∀ A ∈ L, A.1.card = 2^A.2 ∧ ∀ i ∈ A.1, ∀ j ∈ A.1, j ∉ D i)
    (hweight : weight Prod.snd L ≤ 2^h) :
    ∃ H a R w, legal B H ∧ H.card+1 ≤ 6*(covered L).card+cost h L ∧
      Built D (covered L) (B ∪ H) h a R w := by
  induction h generalizing L B with
  | zero =>
    rcases L with _ | ⟨A,L⟩
    · exact (hne rfl).elim
    have ha := hok A (List.mem_cons_self ..)
    cases L with
    | nil =>
      have hr : A.2 = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        simpa [weight] using hweight
      obtain ⟨H,a,R,w,hH,hc,hb⟩ := singleBlock D A.1 (h := 0) (by simpa [hr] using ha.1) ha.2 B
      refine ⟨H,a,R,w,hH,?_,?_⟩
      · simpa [covered,cost,hr] using hc
      · simpa [covered] using hb
    | cons K L =>
      change 2^A.2 + (2^K.2 + weight Prod.snd L) ≤ 1 at hweight
      have hA : 0 < 2^A.2 := by positivity
      have hK : 0 < 2^K.2 := by positivity
      omega
  | succ h ih =>
    rcases L with _ | ⟨A,L⟩
    · exact (hne rfl).elim
    have ha := hok A (List.mem_cons_self ..)
    by_cases hL : L = []
    · subst L
      have hr : A.2 ≤ h+1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa [weight] using hweight)
      obtain ⟨H,a,R,w,hH,hc,hb⟩ := singleBlock D A.1 ha.1 ha.2 B
      refine ⟨H,a,R,w,hH,?_,?_⟩
      · simpa [covered] using hc.trans (Nat.le_add_right _ (cost (h+1) [A]))
      · simpa [covered] using built_mono (fun _ hx => hx) hr hb
    have hrA : A.2 ≤ h := by
      have hp : 0 < weight Prod.snd L := by
        rcases L with _ | ⟨K,L⟩
        · exact (hL rfl).elim
        · change 0 < 2^K.2 + weight Prod.snd L
          positivity
      change 2^A.2 + weight Prod.snd L ≤ 2^(h+1) at hweight
      have hp' : 2^A.2 < 2^(h+1) := by omega
      have hr := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp'
      omega
    have hr : ∀ K ∈ A::L, K.2 ≤ h := by
      intro K hK
      rcases List.mem_cons.mp hK with rfl | hK
      · exact hrA
      · exact ((List.pairwise_cons.mp hsort).1 K hK).trans hrA
    obtain ⟨X,Y,he,hX,hY⟩ := packSplit Prod.snd h (A::L) hsort hr hweight
    rw [he] at hne hsort hdis hok hr ⊢
    by_cases hx : X = []
    · subst X
      simp only [List.nil_append] at hne hsort hdis hok hr ⊢
      obtain ⟨H,a,R,w,hH,hc,hb⟩ := ih Y B hne hsort hdis hok hY
      refine ⟨H,a,R,w,hH,?_,built_mono (fun _ h => h) (Nat.le_succ _) hb⟩
      rw [cost_step h Y hdis hr]
      omega
    by_cases hy : Y = []
    · subst Y
      simp only [List.append_nil] at hne hsort hdis hok hr ⊢
      obtain ⟨H,a,R,w,hH,hc,hb⟩ := ih X B hne hsort hdis hok hX
      refine ⟨H,a,R,w,hH,?_,built_mono (fun _ h => h) (Nat.le_succ _) hb⟩
      rw [cost_step h X hdis hr]
      omega
    obtain ⟨hsX,hsY,-⟩ := List.pairwise_append.mp hsort
    obtain ⟨hdX,hdY,hcross⟩ := List.pairwise_append.mp hdis
    let S := covered X
    let T := covered Y
    have hd : Disjoint S T := cover_disjoint hcross
    obtain ⟨H₁,a₁,R₁,w₁,h₁,hc₁,hb₁⟩ := ih X B hx hsX hdX
      (fun K hK => hok K (List.mem_append_left _ hK)) hX
    obtain ⟨H₂,a₂,R₂,w₂,h₂,hc₂,hb₂⟩ := ih Y (B ∪ H₁) hy hsY hdY
      (fun K hK => hok K (List.mem_append_right _ hK)) hY
    obtain ⟨H₃,a,R,w,h₃,hc₃,hb₃⟩ := mergeBuilt D S T hd ((B ∪ H₁) ∪ H₂)
      (built_mono Finset.subset_union_left (Nat.le_refl _) hb₁) hb₂
    refine ⟨H₁ ∪ (H₂ ∪ H₃),a,R,w,legal_chain h₁ (legal_chain h₂ h₃),?_,?_⟩
    · have hsum := chain_card (Nat.le_refl H₁.card)
        (chain_card (Nat.le_refl H₂.card) hc₃)
      rw [cost_step h (X++Y) hdis hr, cost_append, cover_append]
      change (H₁ ∪ (H₂ ∪ H₃)).card+1 ≤ 6*(S ∪ T).card+(cost h X+cost h Y+(S ∪ T).card)
      change H₁.card+1 ≤ 6*S.card+cost h X at hc₁
      change H₂.card+1 ≤ 6*T.card+cost h Y at hc₂
      rw [Finset.card_union_of_disjoint hd] at hsum ⊢
      omega
    · simpa only [cover_append,Finset.union_assoc,S,T] using hb₃

private theorem pruneBank {N : ℕ} (G : Bank N) (h : ℕ) (hg : legal ∅ G) :
    ∃ H : Bank N, legal ∅ H ∧ H.card ≤ G.card ∧ (∀ w ∈ H, w.2 ≤ h) ∧
      ∀ w, available G w → w.2 ≤ h → available H w := by
  let H := G.filter fun w => w.2 ≤ h
  have he (w : Node N) (hw : available G w) (hw' : w.2 ≤ h) : available H w := by
    rcases hw with hw | hw
    · exact Or.inl (Finset.mem_filter.mpr ⟨hw,hw'⟩)
    · exact Or.inr hw
  refine ⟨H,?_,Finset.card_filter_le ..,fun w hw => (Finset.mem_filter.mp hw).2,he⟩
  intro w hw
  obtain ⟨hwG,hw'⟩ := Finset.mem_filter.mp hw
  obtain ⟨a,b,ha,hb,e⟩ := hg w hwG
  rw [e] at hw'
  have ha' : a.2 ≤ h := (Nat.le_succ_of_le (le_max_left ..)).trans hw'
  have hb' : b.2 ≤ h := (Nat.le_succ_of_le (le_max_right ..)).trans hw'
  simp only [Finset.empty_union] at ha hb ⊢
  exact ⟨a,b,he a ha ha',he b hb hb',e⟩

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

-- Adapted from L_lib_1826.lean at fc7024bd14f06002e3de9c2851e9cdee9060f3dd.
private theorem fold_prefix {α : Type} (F : List α → Gate → α) (gs : List Gate) (acc : List α) :
    ∃ t, gs.foldl (fun w g => w ++ [F w g]) acc = acc ++ t ∧ t.length = gs.length := by
  induction gs generalizing acc with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    obtain ⟨t, ht, hl⟩ := ih (acc ++ [F acc g])
    exact ⟨[F acc g] ++ t, by simp [List.foldl_cons, ht], by simp [hl]⟩

private theorem fold_at {α : Type} (F : List α → Gate → α) (gs : List Gate) (g : Gate) (j : ℕ)
    (hj : gs[j]? = some g) (acc : List α) (d : α) :
    ((gs.take j).foldl (fun w g => w ++ [F w g]) acc).length = acc.length + j ∧
    (gs.foldl (fun w g => w ++ [F w g]) acc).getD (acc.length + j) d =
      F ((gs.take j).foldl (fun w g => w ++ [F w g]) acc) g ∧
    ∀ a < acc.length + j, (gs.foldl (fun w g => w ++ [F w g]) acc).getD a d =
      ((gs.take j).foldl (fun w g => w ++ [F w g]) acc).getD a d := by
  have hjl : j < gs.length := by
    rcases Nat.lt_or_ge j gs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hj; cases hj
  have hg : gs[j] = g := by
    rw [List.getElem?_eq_getElem hjl] at hj; exact Option.some.inj hj
  have hsplit : gs = gs.take j ++ g :: gs.drop (j+1) := by
    rw [← hg, ← List.drop_eq_getElem_cons hjl, List.take_append_drop]
  have htl : (gs.take j).length = j := by simp; omega
  obtain ⟨t, ht, hl⟩ := fold_prefix F (gs.take j) acc
  set mid := (gs.take j).foldl (fun w g => w ++ [F w g]) acc with hmid
  have hml : mid.length = acc.length + j := by rw [ht]; simp [hl, htl]
  obtain ⟨u, hu, -⟩ := fold_prefix F (gs.drop (j+1)) (mid ++ [F mid g])
  have hres : gs.foldl (fun w g => w ++ [F w g]) acc = mid ++ [F mid g] ++ u := by
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons, ← hmid, hu]
  refine ⟨hml, ?_, ?_⟩
  · rw [hres, List.append_assoc, List.getD_append_right _ _ _ _ (by omega)]
    simp [hml]
  · intro a ha
    rw [hres, List.append_assoc, List.getD_append _ _ _ _ (by omega)]

private def evalWire (gs : List Gate) (x : List Bool) (w : ℕ) : Bool :=
  (Circuit.wires ⟨gs, 0⟩ x).getD w false

private theorem eval_input (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    evalWire gs x w = x.getD w false := by
  unfold evalWire Circuit.wires
  obtain ⟨t, ht, -⟩ := fold_prefix
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) gs x
  rw [ht, List.getD_append _ _ _ _ hw]

private theorem eval_or (gs : List Gate) (x : List Bool) (j a b : ℕ)
    (hj : gs[j]? = some ⟨GateOp.or, [a, b]⟩) (ha : a < x.length + j) (hb : b < x.length + j) :
    evalWire gs x (x.length + j) = (evalWire gs x a || evalWire gs x b) := by
  unfold evalWire Circuit.wires
  obtain ⟨-, h2, h3⟩ := fold_at
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) gs _ j hj x false
  simp only at h2 h3 ⊢
  rw [h2, h3 a ha, h3 b hb]
  simp [GateOp.eval]

private theorem compile {N h : ℕ} (G : Bank N) (hg : legal ∅ G)
    (hd : ∀ w ∈ G, w.2 ≤ h) :
    ∃ C : Circuit, C.size = G.card ∧ ReadsBack N C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∃ level : ℕ → ℕ, (∀ w < N, level w = 0) ∧
        ∀ j < C.size, level (N+j) ≤ h ∧ ∀ w ∈ (gateAt C j).inputs, level w < level (N+j)) ∧
      ∀ w, available G w → ∃ k < N+C.size, ∀ l : Fin N,
        (C.wires (List.ofFn (fun i : Fin N => decide (i = l)))).getD k false = decide (l ∈ w.1) := by
  classical
  let L := G.toList.mergeSort (fun a b => decide (a.2 ≤ b.2))
  have hmem (w : Node N) : w ∈ L ↔ w ∈ G := by simp [L]
  have hlen : L.length = G.card := by simp [L]
  have hord : L.Pairwise (fun a b => a.2 ≤ b.2) := by
    simpa only [decide_eq_true_eq] using (List.pairwise_mergeSort
      (le := fun (a b : Node N) => decide (a.2 ≤ b.2))
      (fun a b c => by simp; exact Nat.le_trans)
      (fun a b => by simp; exact Nat.le_total ..) G.toList)
  have hnodup : L.Nodup := (List.mergeSort_perm ..).nodup_iff.mpr G.nodup_toList
  have step (w : Node N) (hw : w ∈ G) :
      ∃ a b, available G a ∧ available G b ∧ w = join a b := by
    simpa only [Finset.empty_union] using hg w hw
  have hpos (w : Node N) (hw : w ∈ G) : 0 < w.2 := by
    obtain ⟨a,b,-,-,rfl⟩ := step w hw
    exact Nat.succ_pos _
  have hinj : Function.Injective (inNode (N := N)) := by
    intro a b he
    exact Finset.singleton_injective (congrArg Prod.fst he)
  let wire := fun w : Node N => if w ∈ G then N+L.idxOf w else
    if e : ∃ i, w = inNode i then (Classical.choose e).val else 0
  have wire_gate (w : Node N) (hw : w ∈ G) : wire w = N+L.idxOf w := by simp only [wire,ite_eq_left hw]
  have wire_input (i : Fin N) : wire (inNode i) = i.val := by
    have hm : inNode i ∉ G := fun h => Nat.lt_irrefl 0 (hpos _ h)
    let e : ∃ j, inNode i = inNode j := ⟨i,rfl⟩
    have he := hinj (Classical.choose_spec e)
    simp only [wire,ite_eq_right hm,dif_pos e,← he]
  have hidx (w : Node N) (hw : w ∈ G) : L.idxOf w < L.length :=
    List.idxOf_lt_length_iff.mpr ((hmem w).mpr hw)
  have hbefore {w a : Node N} (hw : w ∈ G) (ha : available G a) (hlt : a.2 < w.2) :
      wire a < wire w := by
    rw [wire_gate _ hw]
    rcases ha with ha | ⟨i,rfl⟩
    · rw [wire_gate _ ha]
      have hia := hidx a ha
      have hiw := hidx w hw
      suffices hl : L.idxOf a < L.idxOf w by omega
      by_contra! hle
      rcases lt_or_eq_of_le hle with hlt' | he
      · have h := List.pairwise_iff_getElem.mp hord _ _ hiw hia hlt'
        rw [List.getElem_idxOf,List.getElem_idxOf] at h
        omega
      · have he' := (List.idxOf_inj ((hmem w).mpr hw)).mp he
        exact (Nat.lt_irrefl _ (he' ▸ hlt))
    · change wire (inNode i) < _
      rw [wire_input]
      have := i.isLt
      omega
  let left := fun w : Node N => if hw : w ∈ G then Classical.choose (step w hw) else w
  let right := fun w : Node N => if hw : w ∈ G then
    Classical.choose (Classical.choose_spec (step w hw)) else w
  have hstep (w : Node N) (hw : w ∈ G) :
      available G (left w) ∧ available G (right w) ∧ w = join (left w) (right w) := by
    simp only [left,right,dif_pos hw]
    exact Classical.choose_spec (Classical.choose_spec (step w hw))
  let gate := fun w : Node N => (⟨GateOp.or, [wire (left w),wire (right w)]⟩ : Gate)
  let gs := L.map gate
  let C : Circuit := ⟨gs,0⟩
  have hsize : C.size = L.length := by simp [C,Circuit.size,gs]
  let lookup := fun k : ℕ => if hk : k < N then inNode ⟨k,hk⟩ else
    L[k-N]?.getD (∅,0)
  have lookup_input (i : Fin N) : lookup i.val = inNode i := by simp [lookup,i.isLt]
  have lookup_gate (j : ℕ) (hj : j < L.length) : lookup (N+j) = L[j] := by
    simp only [lookup,dif_neg (show ¬N+j < N by omega),show N+j-N = j by omega,
      List.getElem?_eq_getElem hj,Option.getD_some]
  have hwlookup (w : Node N) (hw : available G w) : lookup (wire w) = w := by
    rcases hw with hw | ⟨i,rfl⟩
    · rw [wire_gate _ hw,lookup_gate _ (hidx w hw),List.getElem_idxOf]
    · change lookup (wire (inNode i)) = inNode i
      rw [wire_input,lookup_input]
  have hw_bound (w : Node N) (hw : available G w) : wire w < N+L.length := by
    rcases hw with hw | ⟨i,rfl⟩
    · rw [wire_gate _ hw]
      exact Nat.add_lt_add_left (hidx w hw) _
    · change wire (inNode i) < _
      rw [wire_input]
      exact i.isLt.trans_le (Nat.le_add_right ..)
  have indexed (j : ℕ) (hj : j < L.length) :
      ∃ a b : Node N, L[j] = join a b ∧ available G a ∧ available G b ∧
        gs[j]? = some ⟨GateOp.or,[wire a,wire b]⟩ ∧ wire a < N+j ∧ wire b < N+j := by
    let w := L[j]
    have hm : w ∈ G := (hmem w).mp (List.getElem_mem ..)
    obtain ⟨ha,hb,he⟩ := hstep w hm
    have hw : wire w = N+j := by rw [wire_gate _ hm,hnodup.idxOf_getElem]
    have ha' : (left w).2 < w.2 := by
      have hh := congrArg Prod.snd he
      rw [hh]
      exact Nat.lt_succ_of_le (le_max_left ..)
    have hb' : (right w).2 < w.2 := by
      have hh := congrArg Prod.snd he
      rw [hh]
      exact Nat.lt_succ_of_le (le_max_right ..)
    refine ⟨left w,right w,he,ha,hb,?_,hw ▸ hbefore hm ha ha',hw ▸ hbefore hm hb hb'⟩
    simp [gs,List.getElem?_eq_getElem hj,gate,w]
  have at_eq {j : ℕ} {g : Gate} (hg : gs[j]? = some g) : gateAt C j = g := by
    simp [gateAt,C,List.getD_eq_getElem?_getD,hg]
  refine ⟨C,hsize.trans hlen,?_,?_,?_,?_⟩
  · intro j hj w hw
    obtain ⟨a,b,-,-,-,he,ha,hb⟩ := indexed j (hsize ▸ hj)
    rw [at_eq he] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl <;> assumption
  · intro g hg
    change g ∈ L.map gate at hg
    obtain ⟨w,-,rfl⟩ := List.mem_map.mp hg
    exact ⟨rfl,rfl⟩
  · refine ⟨fun k => (lookup k).2,?_,?_⟩
    · intro w hw
      let i : Fin N := ⟨w,hw⟩
      change (lookup i.val).2 = 0
      rw [lookup_input]
      rfl
    · intro j hj
      have hj' : j < L.length := hsize ▸ hj
      have hm := (hmem L[j]).mp (List.getElem_mem ..)
      obtain ⟨a,b,hs,ha,hb,he,-,-⟩ := indexed j hj'
      change (lookup (N+j)).2 ≤ h ∧ ∀ k ∈ (gateAt C j).inputs, (lookup k).2 < (lookup (N+j)).2
      rw [lookup_gate _ hj']
      refine ⟨hd _ hm,?_⟩
      intro k hk
      rw [at_eq he] at hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl | rfl
      · rw [hwlookup _ ha,hs]
        exact Nat.lt_succ_of_le (le_max_left ..)
      · rw [hwlookup _ hb,hs]
        exact Nat.lt_succ_of_le (le_max_right ..)
  · intro w hw
    refine ⟨wire w,by rw [hsize]; exact hw_bound w hw,?_⟩
    intro l
    let x := List.ofFn (fun i : Fin N => decide (i=l))
    have hx : x.length = N := by simp [x]
    have hv (k : ℕ) (hk : k < N+L.length) :
        evalWire gs x k = decide (l ∈ (lookup k).1) := by
      induction k using Nat.strong_induction_on
      next k ih =>
        by_cases hi : k < N
        · let i : Fin N := ⟨k,hi⟩
          rw [eval_input _ _ _ (hx.symm ▸ hi)]
          change x.getD i.val false = decide (l ∈ (lookup i.val).1)
          rw [lookup_input,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (hx.symm ▸ hi)]
          simp [x,inNode,eq_comm]
        · let j := k-N
          have hj : j < L.length := by dsimp [j]; omega
          have he : k = N+j := by dsimp [j]; omega
          obtain ⟨a,b,hs,ha,hb,hg,ha',hb'⟩ := indexed j hj
          have hval := eval_or gs x j (wire a) (wire b) hg (hx.symm ▸ ha') (hx.symm ▸ hb')
          rw [hx] at hval
          rw [he, hval,lookup_gate _ hj,hs, ih _ (he ▸ ha') (ha'.trans (by omega)),
            ih _ (he ▸ hb') (hb'.trans (by omega)),hwlookup _ ha,hwlookup _ hb]
          rw [Bool.eq_iff_iff]
          simp [join]
    have hv' := hv (wire w) (hw_bound w hw)
    rw [hwlookup _ hw] at hv'
    exact hv'

end PEqualNP.Outside.L_lib_1901

open PEqualNP.Outside.L_lib_1901

theorem PEqualNP.Outside.L_lib_1901 :
    ∀ n : Nat, 3 ≤ n →
      let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
        ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
      let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
        (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
        ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
          (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
      let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
        ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
          ∀ j < C.size, level (2*n+j) ≤ h ∧
            ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
      ∀ (P : Bool → Fin n → Finset (Fin n)) (m q : Nat),
        2^m < 2*n → n ≤ 2^m →
        let p := Finset.univ.sum (fun i : Fin n => (((P false i) ∪ (P true i)).erase i).card)
        n+2*p ≤ n*2^q →
        ∃ M C, (∀ b i, P b i ⊆ M b i) ∧ (∀ i, i ∈ M false i) ∧ M false = M true ∧
          fits M ∧ makes M C ∧ shallow C m ∧ C.size ≤ n*(q+14) := by
  classical
  intro n hn fits makes shallow P m q hm hnm p hp
  let D := fun i => ((P false i) ∪ (P true i)).erase i
  obtain ⟨L,hcov,hdis,hblk,hcost⟩ := pinBlocks n m q hm hnm D (fun i => by simp [D]) hp
  let le := fun A B : Finset (Fin n) × ℕ => decide (B.2 ≤ A.2)
  let K := L.mergeSort le
  have hperm : K.Perm L := List.mergeSort_perm _ _
  have hsort : K.Pairwise fun A B => B.2 ≤ A.2 := by
    simpa only [le, decide_eq_true_eq] using (List.pairwise_mergeSort (le := le)
      (fun a b c => by simp only [le,decide_eq_true_eq]; exact fun h h' => h'.trans h)
      (fun a b => by simp [le]; exact Nat.le_total ..) L)
  have hdis' : K.Pairwise (fun A B => Disjoint A.1 B.1) :=
    (List.Perm.pairwise_iff (fun h => h.symm) hperm).mpr hdis
  have hcov' : covered K = Finset.univ := by
    rw [← hcov]
    ext i
    simp only [mem_cover,hperm.mem_iff]
  have hne : K ≠ [] := by
    intro he
    have h := congrArg Finset.card hcov'
    simp [he,covered] at h
    omega
  have hblk' A (hA : A ∈ K) := hblk A (hperm.mem_iff.mp hA)
  have hweight : weight Prod.snd K ≤ 2^m := by
    rw [weight_cover K hdis' (fun A hA => (hblk' A hA).1), hcov']
    simpa using hnm
  have hcost' : cost m K ≤ n*(q+7) :=
    ((hperm.map fun A => A.1.card*(m-A.2)).sum_eq).le.trans hcost
  obtain ⟨G,a,R,w,hG,hsize,hb⟩ := buildBlocks D m K ∅ hne hsort hdis'
    (fun A hA => ⟨(hblk' A hA).1,(hblk' A hA).2.2⟩) hweight
  rw [hcov'] at hb hsize
  simp only [Finset.empty_union] at hb
  obtain ⟨H,hH,hHG,hd,ha⟩ := pruneBank G m hG
  obtain ⟨C,hC,hback,hops,hs,hcompile⟩ := compile H hH hd
  let M := fun (_ : Bool) i => insert i (R i)
  refine ⟨M,C,?_,?_,rfl,?_,⟨hback,hops,?_⟩,hs,?_⟩
  · intro b i j hj
    by_cases he : j = i
    · simp [M,he]
    have hD : j ∈ D i := by
      apply Finset.mem_erase.mpr
      refine ⟨he,?_⟩
      cases b
      · exact Finset.mem_union_left _ hj
      · exact Finset.mem_union_right _ hj
    exact Finset.mem_insert_of_mem ((hb.2.1 i (Finset.mem_univ i)).2.1 (by simpa using hD))
  · intro i
    exact Finset.mem_insert_self ..
  · intro i z hne
    rcases hb.2.2 i (Finset.mem_univ i) z (Finset.mem_univ z) hne with h | h
    · exact ⟨i,Finset.mem_insert_self ..,Finset.mem_insert_of_mem h,fun _ => hne,fun _ => rfl⟩
    · refine ⟨z,Finset.mem_insert_of_mem h,Finset.mem_insert_self ..,?_⟩
      exact ⟨fun he => (hne he.symm).elim, fun he => (he rfl).elim⟩
  · intro b i
    have hi := hb.2.1 i (Finset.mem_univ i)
    obtain ⟨k,hk,hout⟩ := hcompile (w i) (ha _ hi.2.2.1 hi.2.2.2.1)
    refine ⟨k,hk,fun l => ?_⟩
    rw [hout,hi.2.2.2.2,decide_eq_decide]
    constructor
    · intro hl
      rcases Finset.mem_union.mp hl with h | h
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have hne := (Finset.mem_erase.mp (hi.1 hj)).1
        exact ⟨j,Finset.mem_insert_of_mem hj,by simp [neg,hne]⟩
      · have h := Finset.mem_singleton.mp h
        subst l
        exact ⟨i,Finset.mem_insert_self ..,by simp [pos]⟩
    · rintro ⟨j,hj,hl⟩
      by_cases he : j = i
      · subst j
        exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Fin.ext (by simpa [pos] using hl)))
      · have hj' := (Finset.mem_insert.mp hj).resolve_left he
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨j,hj',Fin.ext (by simpa [neg,he] using hl.symm)⟩)
  · rw [hC]
    simp only [Finset.card_univ,Fintype.card_fin] at hsize
    rw [show n*(q+14) = n*(q+7)+7*n by ring]
    omega
