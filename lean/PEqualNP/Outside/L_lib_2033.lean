import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2033_aux

private def maj3 (c1 c2 c3 : Fin 3) : Fin 3 :=
  if c1 = c2 then c1 else c3

private lemma maj3_pairs (c1 c2 c3 : Fin 3) (h : c1 = c2 ∨ c1 = c3 ∨ c2 = c3) :
    (maj3 c1 c2 c3 = c1 ∧ maj3 c1 c2 c3 = c2) ∨
    (maj3 c1 c2 c3 = c1 ∧ maj3 c1 c2 c3 = c3) ∨
    (maj3 c1 c2 c3 = c2 ∧ maj3 c1 c2 c3 = c3) := by
  dsimp only [maj3]
  by_cases h12 : c1 = c2
  · simp [h12]
  · rcases h with h12' | h13 | h23
    · exact False.elim (h12 h12')
    · simp [h13]
    · simp [h23]

private lemma maj3_mem (c1 c2 c3 : Fin 3) :
    maj3 c1 c2 c3 = c1 ∨ maj3 c1 c2 c3 = c2 ∨ maj3 c1 c2 c3 = c3 := by
  dsimp only [maj3]
  by_cases h12 : c1 = c2 <;> simp [h12]

private lemma maj3_ne (a1 a2 a3 b1 b2 b3 : Fin 3)
    (ha : a1 = a2 ∨ a1 = a3 ∨ a2 = a3)
    (hb : b1 = b2 ∨ b1 = b3 ∨ b2 = b3)
    (h1 : a1 ≠ b1) (h2 : a2 ≠ b2) (h3 : a3 ≠ b3) :
    maj3 a1 a2 a3 ≠ maj3 b1 b2 b3 := by
  rcases maj3_pairs a1 a2 a3 ha with ⟨ha1, ha2⟩ | ⟨ha1, ha3⟩ | ⟨ha2, ha3⟩ <;>
    rcases maj3_pairs b1 b2 b3 hb with ⟨hb1, hb2⟩ | ⟨hb1, hb3⟩ | ⟨hb2, hb3⟩
  · intro heq; exact h1 (ha1.symm.trans (heq.trans hb1))
  · intro heq; exact h1 (ha1.symm.trans (heq.trans hb1))
  · intro heq; exact h2 (ha2.symm.trans (heq.trans hb2))
  · intro heq; exact h1 (ha1.symm.trans (heq.trans hb1))
  · intro heq; exact h1 (ha1.symm.trans (heq.trans hb1))
  · intro heq; exact h3 (ha3.symm.trans (heq.trans hb3))
  · intro heq; exact h2 (ha2.symm.trans (heq.trans hb2))
  · intro heq; exact h3 (ha3.symm.trans (heq.trans hb3))
  · intro heq; exact h2 (ha2.symm.trans (heq.trans hb2))

private lemma two_equal_of_forbid (p : Fin 3 → Bool) (c0 : Fin 3) (h0 : p c0 = false)
    (c1 c2 c3 : Fin 3) (h1 : p c1 = true) (h2 : p c2 = true) (h3 : p c3 = true) :
    c1 = c2 ∨ c1 = c3 ∨ c2 = c3 := by
  have hn1 : c1 ≠ c0 := fun h => by rw [h, h0] at h1; exact Bool.false_ne_true h1
  have hn2 : c2 ≠ c0 := fun h => by rw [h, h0] at h2; exact Bool.false_ne_true h2
  have hn3 : c3 ≠ c0 := fun h => by rw [h, h0] at h3; exact Bool.false_ne_true h3
  have hv1 : c1.val ≠ c0.val := fun h => hn1 (Fin.ext h)
  have hv2 : c2.val ≠ c0.val := fun h => hn2 (Fin.ext h)
  have hv3 : c3.val ≠ c0.val := fun h => hn3 (Fin.ext h)
  have hlt0 := c0.isLt; have hlt1 := c1.isLt; have hlt2 := c2.isLt; have hlt3 := c3.isLt
  by_cases e12 : c1.val = c2.val
  · exact Or.inl (Fin.ext e12)
  · by_cases e13 : c1.val = c3.val
    · exact Or.inr (Or.inl (Fin.ext e13))
    · exact Or.inr (Or.inr (Fin.ext (by omega)))

private lemma card_pi_fin3 : ∀ (r : Nat) (B : Fin r → Finset (Fin 3)),
    (Finset.univ.filter fun g : Fin r → Fin 3 => ∀ i : Fin r, g i ∈ B i).card =
      ∏ i : Fin r, (B i).card
  | 0, B => by
    have heq : (Finset.univ.filter fun g : Fin 0 → Fin 3 => ∀ i : Fin 0, g i ∈ B i) = Finset.univ := by
      ext g; simp
    rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    simp
  | r + 1, B => by
    let B' : Fin r → Finset (Fin 3) := fun i => B i.succ
    let S := Finset.univ.filter fun g : Fin (r + 1) → Fin 3 => ∀ i : Fin (r + 1), g i ∈ B i
    let S' := Finset.univ.filter fun g : Fin r → Fin 3 => ∀ i : Fin r, g i ∈ B' i
    have hbij : S.card = (B 0 ×ˢ S').card := by
      refine Finset.card_bij (fun g _ => (g 0, fun i => g i.succ)) ?_ ?_ ?_
      · intro g hg
        have hall := (Finset.mem_filter.mp hg).2
        exact Finset.mem_product.mpr ⟨hall 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hall i.succ⟩⟩
      · intro g1 _ g2 _ heq
        have h0 : g1 0 = g2 0 := congrArg Prod.fst heq
        have hs : (fun i : Fin r => g1 i.succ) = (fun i : Fin r => g2 i.succ) := congrArg Prod.snd heq
        funext i
        refine Fin.cases h0 (fun j => congrFun hs j) i
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have hall := (Finset.mem_filter.mp hp2).2
        refine ⟨Fin.cons p.1 p.2, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
          refine Fin.cases ?_ ?_ i
          · simpa using hp1
          · intro j; simpa using hall j
        · apply Prod.ext
          · simp
          · funext j; simp
    rw [Fin.prod_univ_succ, ← card_pi_fin3 r B']
    change S.card = (B 0).card * S'.card
    rw [hbij, Finset.card_product]

private lemma odd_pow_three (t : Nat) : (3 ^ t) % 2 = 1 := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ]; omega

private lemma dvd_pow_three_le_three (t d : Nat) (hle : d ≤ 3) (hdvd : d ∣ 3 ^ t) :
    d = 1 ∨ d = 3 := by
  rcases hdvd with ⟨q, hq⟩
  have hpos : 0 < 3 ^ t := by positivity
  have hodd := odd_pow_three t
  by_cases hd0 : d = 0
  · rw [hd0, zero_mul] at hq; omega
  · by_cases hd2 : d = 2
    · rw [hd2] at hq; omega
    · omega

private lemma prod_eq_pow_three_sub_one {r : Nat} (hr : 1 ≤ r) (d : Fin r → Nat)
    (hle : ∀ v : Fin r, d v ≤ 3)
    (hprod : ∏ v : Fin r, d v = 3 ^ (r - 1)) :
    ∃ v0 : Fin r, d v0 = 1 ∧ ∀ v : Fin r, v ≠ v0 → d v = 3 := by
  have hd13 : ∀ v : Fin r, d v = 1 ∨ d v = 3 := fun v =>
    dvd_pow_three_le_three (r - 1) (d v) (hle v) (by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem d (Finset.mem_univ v))
  let Ones : Finset (Fin r) := Finset.univ.filter fun v => d v = 1
  let Threes : Finset (Fin r) := Finset.univ.filter fun v => d v = 3
  have hd : Disjoint Ones Threes := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hu : Ones ∪ Threes = Finset.univ := by
    ext v; simp only [Ones, Threes, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact hd13 v
  have hcard : Ones.card + Threes.card = r := by
    have h1 := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hpeq : ∏ v : Fin r, d v = 3 ^ Threes.card := by
    rw [← hu, Finset.prod_union hd]
    have hp1 : ∏ v ∈ Ones, d v = 1 := Finset.prod_eq_one fun v hv => (Finset.mem_filter.mp hv).2
    have hp3 : ∏ v ∈ Threes, d v = 3 ^ Threes.card := by
      calc ∏ v ∈ Threes, d v = ∏ _v ∈ Threes, 3 := Finset.prod_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = 3 ^ Threes.card := by simp
    rw [hp1, hp3, one_mul]
  rw [hpeq] at hprod
  have hT_eq : Threes.card = r - 1 := Nat.pow_right_injective (by omega : 2 ≤ 3) hprod
  have hO_eq : Ones.card = 1 := by omega
  rcases Finset.card_eq_one.mp hO_eq with ⟨v0, hv0⟩
  have hv0_mem : v0 ∈ Ones := by rw [hv0]; exact Finset.mem_singleton_self v0
  refine ⟨v0, (Finset.mem_filter.mp hv0_mem).2, fun v hne => ?_⟩
  rcases hd13 v with h1 | h3
  · exfalso
    have hvO : v ∈ Ones := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    rw [hv0, Finset.mem_singleton] at hvO
    exact hne hvO
  · exact h3

private lemma main_core
    (k : Nat) (R : Finset (Fin k → Fin 3)) (hk : 2 ≤ k)
    (hpair : ∀ (i j : Fin k), i ≠ j → ∀ (a b : Fin 3), ∃ x ∈ R, x i = a ∧ x j = b)
    (hbal : ∀ (i : Fin k) (a : Fin 3), 3 * (R.filter (fun x => x i = a)).card = R.card)
    (hdist : ∀ x ∈ R, ∀ y ∈ R, ∀ i : Fin k, (∀ j, j ≠ i → x j = y j) → x = y)
    (n m : Nat) (src dst : Fin m → Sum (Fin k) (Fin n)) (allow : Fin n → Fin 3 → Bool)
    (himpl : ∀ x : Fin k → Fin 3, x ∈ R ↔ ∃ f : Fin n → Fin 3,
      (∀ v, allow v (f v) = true) ∧
      ∀ e : Fin m, Sum.elim x f (src e) ≠ Sum.elim x f (dst e)) :
    R.card < 3 ^ ((Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, allow v c = true)).card := by
  let F : Finset (Fin n) := Finset.univ.filter fun v => ∀ c : Fin 3, allow v c = true
  let r := F.card
  change R.card < 3 ^ r
  have hR_ne : R.Nonempty := by
    rcases hpair ⟨0, by omega⟩ ⟨1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega) 0 0 with ⟨x, hxR, _, _⟩
    exact ⟨x, hxR⟩
  have hno_term_edge : ∀ (e : Fin m) (i j : Fin k),
      src e = Sum.inl i → dst e = Sum.inl j → False := by
    intro e i j hs hd
    by_cases hij : i = j
    · rcases hR_ne with ⟨x, hxR⟩
      rcases (himpl x).mp hxR with ⟨f, _, hedge⟩
      have hne := hedge e
      rw [hs, hd, hij] at hne
      exact hne rfl
    · rcases hpair i j hij 0 0 with ⟨x, hxR, hxi, hxj⟩
      rcases (himpl x).mp hxR with ⟨f, _, hedge⟩
      have hne := hedge e
      rw [hs, hd] at hne
      dsimp only [Sum.elim] at hne
      exact hne (hxi.trans hxj.symm)
  let eF : {v : Fin n // v ∈ F} ≃ Fin r := Fintype.equivFinOfCardEq (Fintype.card_coe F)
  let B := Sum (Fin k) (Fin r)
  let toV : B → Sum (Fin k) (Fin n) := fun b =>
    match b with
    | Sum.inl i => Sum.inl i
    | Sum.inr u => Sum.inr (eF.symm u).val
  have htoV_F : ∀ u : Fin r, (eF.symm u).val ∈ F := fun u => (eF.symm u).property
  let hValid : Finset B → (B → Fin 3) → Prop := fun T a =>
    ∃ h : Fin n → Fin 3,
      (∀ v : Fin n, v ∉ F → allow v (h v) = true) ∧
      (∀ (e : Fin m) (v1 v2 : Fin n), src e = Sum.inr v1 → dst e = Sum.inr v2 →
        v1 ∉ F → v2 ∉ F → h v1 ≠ h v2) ∧
      (∀ (e : Fin m) (b : B), b ∈ T → ∀ (v : Fin n), v ∉ F →
        ((src e = toV b ∧ dst e = Sum.inr v) ∨ (src e = Sum.inr v ∧ dst e = toV b)) →
        a b ≠ h v)
  have hValid_of_pairs : ∀ (a : B → Fin 3), (∀ b1 b2 : B, hValid {b1, b2} a) →
      ∀ T : Finset B, hValid T a := by
    intro a hpairs T
    induction hcard : T.card using Nat.strong_induction_on generalizing T with
    | ind c ih =>
      by_cases h0 : c = 0
      · have hemp : T = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
        subst hemp
        let b0 : B := Sum.inl ⟨0, by omega⟩
        rcases hpairs b0 b0 with ⟨h, h1, h2, _⟩
        exact ⟨h, h1, h2, fun _ _ hb => False.elim (Finset.notMem_empty _ hb)⟩
      · by_cases h1 : c = 1
        · rcases Finset.card_eq_one.mp (hcard.trans h1) with ⟨b1, hb1⟩
          subst hb1
          rcases hpairs b1 b1 with ⟨h, ha1, ha2, ha3⟩
          refine ⟨h, ha1, ha2, fun e b hb v hv hsrc => ha3 e b ?_ v hv hsrc⟩
          simp only [Finset.mem_singleton] at hb
          simp [hb]
        · by_cases h2 : c = 2
          · rcases Finset.card_eq_two.mp (hcard.trans h2) with ⟨b1, b2, _, hT⟩
            subst hT
            exact hpairs b1 b2
          · have hc3 : 3 ≤ T.card := by omega
            rcases Finset.card_pos.mp (by omega : 0 < T.card) with ⟨b1, hb1⟩
            have hc2 : 0 < (T.erase b1).card := by rw [Finset.card_erase_of_mem hb1]; omega
            rcases Finset.card_pos.mp hc2 with ⟨b2, hb2e⟩
            have hne12 : b2 ≠ b1 := (Finset.mem_erase.mp hb2e).1
            have hb2 : b2 ∈ T := (Finset.mem_erase.mp hb2e).2
            have hc1 : 0 < ((T.erase b1).erase b2).card := by
              rw [Finset.card_erase_of_mem hb2e, Finset.card_erase_of_mem hb1]; omega
            rcases Finset.card_pos.mp hc1 with ⟨b3, hb3e⟩
            have hne32 : b3 ≠ b2 := (Finset.mem_erase.mp hb3e).1
            have hb3e1 : b3 ∈ T.erase b1 := (Finset.mem_erase.mp hb3e).2
            have hne31 : b3 ≠ b1 := (Finset.mem_erase.mp hb3e1).1
            have hlt1 : (T.erase b1).card < c := by rw [Finset.card_erase_of_mem hb1]; omega
            have hlt2 : (T.erase b2).card < c := by rw [Finset.card_erase_of_mem hb2]; omega
            have hlt3 : (T.erase b3).card < c := by rw [Finset.card_erase_of_mem (Finset.mem_erase.mp hb3e1).2]; omega
            rcases ih _ hlt1 (T.erase b1) rfl with ⟨h1', h1a, h1b, h1c⟩
            rcases ih _ hlt2 (T.erase b2) rfl with ⟨h2', h2a, h2b, h2c⟩
            rcases ih _ hlt3 (T.erase b3) rfl with ⟨h3', h3a, h3b, h3c⟩
            let hm : Fin n → Fin 3 := fun v => maj3 (h1' v) (h2' v) (h3' v)
            have h2eq : ∀ v : Fin n, v ∉ F → h1' v = h2' v ∨ h1' v = h3' v ∨ h2' v = h3' v := by
              intro v hv
              have hnotF : ¬ ∀ c : Fin 3, allow v c = true := fun hall =>
                hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
              push Not at hnotF
              rcases hnotF with ⟨c0, hc0⟩
              have hc0f : allow v c0 = false := Bool.eq_false_iff.mpr hc0
              exact two_equal_of_forbid (allow v) c0 hc0f (h1' v) (h2' v) (h3' v)
                (h1a v hv) (h2a v hv) (h3a v hv)
            refine ⟨hm, ?_, ?_, ?_⟩
            · intro v hv
              rcases maj3_mem (h1' v) (h2' v) (h3' v) with he | he | he
              · dsimp only [hm]; rw [he]; exact h1a v hv
              · dsimp only [hm]; rw [he]; exact h2a v hv
              · dsimp only [hm]; rw [he]; exact h3a v hv
            · intro e v1 v2 hs hd hv1 hv2
              exact maj3_ne (h1' v1) (h2' v1) (h3' v1) (h1' v2) (h2' v2) (h3' v2)
                (h2eq v1 hv1) (h2eq v2 hv2)
                (h1b e v1 v2 hs hd hv1 hv2) (h2b e v1 v2 hs hd hv1 hv2) (h3b e v1 v2 hs hd hv1 hv2)
            · intro e b hb v hv hsrc
              rcases maj3_pairs (h1' v) (h2' v) (h3' v) (h2eq v hv) with ⟨he1, he2⟩ | ⟨he1, he3⟩ | ⟨he2, he3⟩
              · by_cases hbb1 : b = b1
                · have hb_in2 : b ∈ T.erase b2 := Finset.mem_erase.mpr ⟨fun h => hne12 (hbb1.symm.trans h).symm, hb⟩
                  dsimp only [hm]; rw [he2]; exact h2c e b hb_in2 v hv hsrc
                · have hb_in1 : b ∈ T.erase b1 := Finset.mem_erase.mpr ⟨hbb1, hb⟩
                  dsimp only [hm]; rw [he1]; exact h1c e b hb_in1 v hv hsrc
              · by_cases hbb1 : b = b1
                · have hb_in3 : b ∈ T.erase b3 := Finset.mem_erase.mpr ⟨fun h => hne31 (hbb1.symm.trans h).symm, hb⟩
                  dsimp only [hm]; rw [he3]; exact h3c e b hb_in3 v hv hsrc
                · have hb_in1 : b ∈ T.erase b1 := Finset.mem_erase.mpr ⟨hbb1, hb⟩
                  dsimp only [hm]; rw [he1]; exact h1c e b hb_in1 v hv hsrc
              · by_cases hbb2 : b = b2
                · have hb_in3 : b ∈ T.erase b3 := Finset.mem_erase.mpr ⟨fun h => hne32 (hbb2.symm.trans h).symm, hb⟩
                  dsimp only [hm]; rw [he3]; exact h3c e b hb_in3 v hv hsrc
                · have hb_in2 : b ∈ T.erase b2 := Finset.mem_erase.mpr ⟨hbb2, hb⟩
                  dsimp only [hm]; rw [he2]; exact h2c e b hb_in2 v hv hsrc
  let extValid : (Fin k → Fin 3) → (Fin r → Fin 3) → Prop := fun x g =>
    ∃ f : Fin n → Fin 3,
      (∀ u : Fin r, f (eF.symm u).val = g u) ∧
      (∀ v : Fin n, allow v (f v) = true) ∧
      (∀ e : Fin m, Sum.elim x f (src e) ≠ Sum.elim x f (dst e))
  have extValid_to_hValid : ∀ (x : Fin k → Fin 3) (g : Fin r → Fin 3) (T : Finset B),
      extValid x g → hValid T (Sum.elim x g) := by
    rintro x g T ⟨f, hfg, hall, hedge⟩
    refine ⟨f, fun v _ => hall v, ?_, ?_⟩
    · intro e v1 v2 hs hd _ _
      have hne := hedge e
      rw [hs, hd] at hne
      exact hne
    · intro e b _ v _ hsrc
      have hne := hedge e
      have hval : Sum.elim x f (toV b) = Sum.elim x g b := by
        cases b with
        | inl i => rfl
        | inr u => dsimp [toV, Sum.elim]; exact hfg u
      rcases hsrc with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · rw [hs, hd, hval] at hne; exact hne
      · rw [hs, hd, hval] at hne; exact hne.symm
  have extValid_of_hValid : ∀ (x : Fin k → Fin 3) (g : Fin r → Fin 3),
      hValid Finset.univ (Sum.elim x g) →
      (∀ (e : Fin m) (b1 b2 : B), src e = toV b1 → dst e = toV b2 → Sum.elim x g b1 ≠ Sum.elim x g b2) →
      extValid x g := by
    rintro x g ⟨h, hh_allow, hh_edge, hh_cross⟩ hB_edge
    let f : Fin n → Fin 3 := fun v =>
      if hv : v ∈ F then g (eF ⟨v, hv⟩) else h v
    refine ⟨f, ?_, ?_, ?_⟩
    · intro u
      dsimp only [f]
      have hu : (eF.symm u).val ∈ F := (eF.symm u).property
      simp only [hu, ↓reduceDIte]
      have hsub : (⟨(eF.symm u).val, hu⟩ : {v : Fin n // v ∈ F}) = eF.symm u := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply]
    · intro v
      dsimp only [f]
      by_cases hv : v ∈ F
      · simp only [hv, ↓reduceDIte]
        exact (Finset.mem_filter.mp hv).2 _
      · simp only [hv, ↓reduceDIte]
        exact hh_allow v hv
    · intro e
      have hfv : ∀ (v : Fin n) (hv : v ∈ F), Sum.inr v = toV (Sum.inr (eF ⟨v, hv⟩)) ∧ f v = Sum.elim x g (Sum.inr (eF ⟨v, hv⟩)) := by
        intro v hv
        constructor
        · dsimp only [toV]; rw [Equiv.symm_apply_apply]
        · dsimp only [f, Sum.elim]; simp only [hv, ↓reduceDIte]
      cases hs : src e with
      | inl i1 =>
        cases hd : dst e with
        | inl i2 => exact False.elim (hno_term_edge e i1 i2 hs hd)
        | inr v2 =>
          by_cases hv2 : v2 ∈ F
          · rcases hfv v2 hv2 with ⟨ht2, hf2⟩
            have hne := hB_edge e (Sum.inl i1) (Sum.inr (eF ⟨v2, hv2⟩)) hs (hd.trans ht2)
            dsimp only [Sum.elim] at hne ⊢
            rwa [hf2]
          · have hf2 : f v2 = h v2 := by dsimp only [f]; simp only [hv2, ↓reduceDIte]
            dsimp only [Sum.elim]; rw [hf2]
            exact hh_cross e (Sum.inl i1) (Finset.mem_univ _) v2 hv2 (Or.inl ⟨hs, hd⟩)
      | inr v1 =>
        cases hd : dst e with
        | inl i2 =>
          by_cases hv1 : v1 ∈ F
          · rcases hfv v1 hv1 with ⟨ht1, hf1⟩
            have hne := hB_edge e (Sum.inr (eF ⟨v1, hv1⟩)) (Sum.inl i2) (hs.trans ht1) hd
            dsimp only [Sum.elim] at hne ⊢
            rwa [hf1]
          · have hf1 : f v1 = h v1 := by dsimp only [f]; simp only [hv1, ↓reduceDIte]
            dsimp only [Sum.elim]; rw [hf1]
            exact (hh_cross e (Sum.inl i2) (Finset.mem_univ _) v1 hv1 (Or.inr ⟨hs, hd⟩)).symm
        | inr v2 =>
          by_cases hv1 : v1 ∈ F <;> by_cases hv2 : v2 ∈ F
          · rcases hfv v1 hv1 with ⟨ht1, hf1⟩
            rcases hfv v2 hv2 with ⟨ht2, hf2⟩
            have hne := hB_edge e (Sum.inr (eF ⟨v1, hv1⟩)) (Sum.inr (eF ⟨v2, hv2⟩)) (hs.trans ht1) (hd.trans ht2)
            dsimp only [Sum.elim] at hne ⊢
            rwa [hf1, hf2]
          · rcases hfv v1 hv1 with ⟨ht1, hf1⟩
            have hf2 : f v2 = h v2 := by dsimp only [f]; simp only [hv2, ↓reduceDIte]
            dsimp only [Sum.elim]; rw [hf1, hf2]
            exact hh_cross e (Sum.inr (eF ⟨v1, hv1⟩)) (Finset.mem_univ _) v2 hv2 (Or.inl ⟨hs.trans ht1, hd⟩)
          · rcases hfv v2 hv2 with ⟨ht2, hf2⟩
            have hf1 : f v1 = h v1 := by dsimp only [f]; simp only [hv1, ↓reduceDIte]
            dsimp only [Sum.elim]; rw [hf1, hf2]
            exact (hh_cross e (Sum.inr (eF ⟨v2, hv2⟩)) (Finset.mem_univ _) v1 hv1 (Or.inr ⟨hs, hd.trans ht2⟩)).symm
          · have hf1 : f v1 = h v1 := by dsimp only [f]; simp only [hv1, ↓reduceDIte]
            have hf2 : f v2 = h v2 := by dsimp only [f]; simp only [hv2, ↓reduceDIte]
            dsimp only [Sum.elim]; rw [hf1, hf2]
            exact hh_edge e v1 v2 hs hd hv1 hv2
  have hValid_congr : ∀ (T : Finset B) (a1 a2 : B → Fin 3),
      (∀ b ∈ T, a1 b = a2 b) → hValid T a1 → hValid T a2 := by
    rintro T a1 a2 hagr ⟨h, h1, h2, h3⟩
    exact ⟨h, h1, h2, fun e b hb v hv hsrc => by rw [← hagr b hb]; exact h3 e b hb v hv hsrc⟩
  have hValid_inl_pair : ∀ (a : B → Fin 3) (i1 i2 : Fin k),
      hValid {Sum.inl i1, Sum.inl i2} a := by
    intro a i1 i2
    have hex : ∃ w ∈ R, w i1 = a (Sum.inl i1) ∧ w i2 = a (Sum.inl i2) := by
      by_cases heq : i1 = i2
      · subst heq
        let j : Fin k := if i1.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hne : i1 ≠ j := by
          intro h; have hv := congrArg Fin.val h; dsimp [j] at hv; split_ifs at hv <;> dsimp at hv <;> omega
        rcases hpair i1 j hne (a (Sum.inl i1)) 0 with ⟨w, hwR, hw1, _⟩
        exact ⟨w, hwR, hw1, hw1⟩
      · exact hpair i1 i2 heq (a (Sum.inl i1)) (a (Sum.inl i2))
    rcases hex with ⟨w, hwR, hw1, hw2⟩
    rcases (himpl w).mp hwR with ⟨f, hall, hedge⟩
    let gw : Fin r → Fin 3 := fun u => f (eF.symm u).val
    have hext : extValid w gw := ⟨f, fun _ => rfl, hall, hedge⟩
    refine hValid_congr {Sum.inl i1, Sum.inl i2} (Sum.elim w gw) a ?_ (extValid_to_hValid w gw _ hext)
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hw1
    · exact hw2
  have extValid_B_edge : ∀ (x : Fin k → Fin 3) (g : Fin r → Fin 3), extValid x g →
      ∀ (e : Fin m) (b1 b2 : B), src e = toV b1 → dst e = toV b2 → Sum.elim x g b1 ≠ Sum.elim x g b2 := by
    rintro x g ⟨f, hfg, _, hedge⟩ e b1 b2 hs hd
    have hval : ∀ b : B, Sum.elim x f (toV b) = Sum.elim x g b := fun b => by
      cases b with
      | inl i => rfl
      | inr u => dsimp [toV, Sum.elim]; exact hfg u
    have hne := hedge e
    rw [hs, hd, hval b1, hval b2] at hne
    exact hne
  have extValid_unique : ∀ (x y : Fin k → Fin 3) (g : Fin r → Fin 3),
      extValid x g → extValid y g → x = y := by
    intro x y g hx hy
    have hxR : x ∈ R := (himpl x).mpr (by rcases hx with ⟨f, _, ha, he⟩; exact ⟨f, ha, he⟩)
    funext i0
    let z : Fin k → Fin 3 := Function.update x i0 (y i0)
    have hz_valid : extValid z g := by
      refine extValid_of_hValid z g ?_ ?_
      · refine hValid_of_pairs (Sum.elim z g) (fun b1 b2 => ?_) Finset.univ
        cases b1 with
        | inl i1 =>
          cases b2 with
          | inl i2 => exact hValid_inl_pair (Sum.elim z g) i1 i2
          | inr u2 =>
            by_cases hi : i1 = i0
            · subst hi
              refine hValid_congr _ (Sum.elim y g) (Sum.elim z g) ?_ (extValid_to_hValid y g _ hy)
              intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl
              · simp [z]
              · rfl
            · refine hValid_congr _ (Sum.elim x g) (Sum.elim z g) ?_ (extValid_to_hValid x g _ hx)
              intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl
              · simp [z, hi]
              · rfl
        | inr u1 =>
          cases b2 with
          | inl i2 =>
            by_cases hi : i2 = i0
            · subst hi
              refine hValid_congr _ (Sum.elim y g) (Sum.elim z g) ?_ (extValid_to_hValid y g _ hy)
              intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl
              · rfl
              · simp [z]
            · refine hValid_congr _ (Sum.elim x g) (Sum.elim z g) ?_ (extValid_to_hValid x g _ hx)
              intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl
              · rfl
              · simp [z, hi]
          | inr u2 =>
            refine hValid_congr _ (Sum.elim x g) (Sum.elim z g) ?_ (extValid_to_hValid x g _ hx)
            intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl <;> rfl
      · intro e b1 b2 hs hd
        cases b1 with
        | inl i1 =>
          cases b2 with
          | inl i2 => exact False.elim (hno_term_edge e i1 i2 hs hd)
          | inr u2 =>
            by_cases hi : i1 = i0
            · subst hi
              have hne := extValid_B_edge y g hy e (Sum.inl i1) (Sum.inr u2) hs hd
              simpa [z] using hne
            · have hne := extValid_B_edge x g hx e (Sum.inl i1) (Sum.inr u2) hs hd
              simpa [z, hi] using hne
        | inr u1 =>
          cases b2 with
          | inl i2 =>
            by_cases hi : i2 = i0
            · subst hi
              have hne := extValid_B_edge y g hy e (Sum.inr u1) (Sum.inl i2) hs hd
              simpa [z] using hne
            · have hne := extValid_B_edge x g hx e (Sum.inr u1) (Sum.inl i2) hs hd
              simpa [z, hi] using hne
          | inr u2 =>
            exact extValid_B_edge x g hx e (Sum.inr u1) (Sum.inr u2) hs hd
    have hzR : z ∈ R := (himpl z).mpr (by rcases hz_valid with ⟨f, _, ha, he⟩; exact ⟨f, ha, he⟩)
    have hxz : x = z := hdist x hxR z hzR i0 fun j hj => by simp [z, hj]
    have hi0 := congrFun hxz i0
    simpa [z] using hi0
  have hex_g : ∀ x ∈ R, ∃ g : Fin r → Fin 3, extValid x g := by
    intro x hxR
    rcases (himpl x).mp hxR with ⟨f, hall, hedge⟩
    exact ⟨fun u => f (eF.symm u).val, f, fun _ => rfl, hall, hedge⟩
  let gOf : (Fin k → Fin 3) → (Fin r → Fin 3) := fun x =>
    if hx : x ∈ R then Classical.choose (hex_g x hx) else fun _ => 0
  have hgOf_spec : ∀ x (hx : x ∈ R), extValid x (gOf x) := fun x hx => by
    dsimp only [gOf]; simp only [hx, ↓reduceDIte]; exact Classical.choose_spec (hex_g x hx)
  have hgOf_inj : Set.InjOn gOf (R : Set (Fin k → Fin 3)) := by
    intro x hx y hy heq
    exact extValid_unique x y (gOf y) (heq ▸ hgOf_spec x hx) (hgOf_spec y hy)
  have hcard_le : R.card ≤ 3 ^ r := by
    have h1 := Finset.card_le_card_of_injOn gOf (fun _ _ => Finset.mem_univ _) hgOf_inj
    simpa [Fintype.card_fun, Fintype.card_fin] using h1
  by_contra hnotlt
  have hcard_eq : R.card = 3 ^ r := by omega
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hrz : r = 0 := by omega
    rw [hrz, pow_zero] at hcard_eq
    have hR3 : 3 ≤ R.card := by
      rcases hpair ⟨0, by omega⟩ ⟨1, by omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega) 0 0 with ⟨x, hxR, hx0, _⟩
      have hpos : 0 < (R.filter fun y => y ⟨0, by omega⟩ = 0).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxR, hx0⟩⟩
      have hb := hbal ⟨0, by omega⟩ 0
      omega
    omega
  have him_univ : R.image gOf = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_image_of_injOn hgOf_inj, hcard_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsurj : ∀ g : Fin r → Fin 3, ∃ x ∈ R, extValid x g := by
    intro g
    have hg : g ∈ R.image gOf := by rw [him_univ]; exact Finset.mem_univ g
    rcases Finset.mem_image.mp hg with ⟨x, hxR, hxg⟩
    exact ⟨x, hxR, hxg ▸ hgOf_spec x hxR⟩
  let phi : (Fin r → Fin 3) → (Fin k → Fin 3) := fun g => Classical.choose (hsurj g)
  have hphi_mem : ∀ g : Fin r → Fin 3, phi g ∈ R := fun g => (Classical.choose_spec (hsurj g)).1
  have hphi_ext : ∀ g : Fin r → Fin 3, extValid (phi g) g := fun g => (Classical.choose_spec (hsurj g)).2
  have hphi_eq : ∀ x g, extValid x g → phi g = x := fun x g h => extValid_unique (phi g) x g (hphi_ext g) h
  have hphi_inj : Function.Injective phi := by
    intro g1 g2 heq
    have hx1 : gOf (phi g1) = g1 := by
      have h1 := hgOf_spec (phi g1) (hphi_mem g1)
      by_contra hne
      have h2 := hphi_ext g1
      have hcard_lt : (R.image gOf).card = R.card := Finset.card_image_of_injOn hgOf_inj
      have heq_phi : phi (gOf (phi g1)) = phi g1 := hphi_eq (phi g1) (gOf (phi g1)) h1
      have : ∀ x ∈ R, ∀ g', extValid x g' → g' = gOf x := by
        intro x hxR g' hg'
        by_contra hneq'
        have hsur : ∃ y ∈ R, gOf y = g' := by
          have hg'm : g' ∈ R.image gOf := by rw [him_univ]; exact Finset.mem_univ g'
          exact Finset.mem_image.mp hg'm
        rcases hsur with ⟨y, hyR, rfl⟩
        have hyx : y = x := extValid_unique y x (gOf y) (hgOf_spec y hyR) hg'
        exact hneq' (congrArg gOf hyx)
      exact hne (this (phi g1) (hphi_mem g1) g1 h2).symm
    have hx2 : gOf (phi g2) = g2 := by
      have : ∀ x ∈ R, ∀ g', extValid x g' → g' = gOf x := by
        intro x hxR g' hg'
        have hg'm : g' ∈ R.image gOf := by rw [him_univ]; exact Finset.mem_univ g'
        rcases Finset.mem_image.mp hg'm with ⟨y, hyR, rfl⟩
        exact congrArg gOf (extValid_unique y x (gOf y) (hgOf_spec y hyR) hg')
      exact (this (phi g2) (hphi_mem g2) g2 (hphi_ext g2)).symm
    rw [← hx1, ← hx2, heq]
  have hphi_im : Finset.univ.image phi = R := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨g, _, rfl⟩
      exact hphi_mem g
    · rw [Finset.card_image_of_injective _ hphi_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, hcard_eq]
  let Bset : Fin k → Fin r → Fin 3 → Finset (Fin 3) := fun i u a =>
    Finset.univ.filter fun c : Fin 3 => ∃ g' : Fin r → Fin 3, phi g' i = a ∧ g' u = c
  have hphi_iff_Bset : ∀ (i : Fin k) (a : Fin 3) (g : Fin r → Fin 3),
      phi g i = a ↔ ∀ u : Fin r, g u ∈ Bset i u a := by
    intro i a g
    constructor
    · intro hia u
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hia, rfl⟩
    · intro hall
      let z : Fin k → Fin 3 := Function.update (phi g) i a
      have hz_ext : extValid z g := by
        refine extValid_of_hValid z g ?_ ?_
        · refine hValid_of_pairs (Sum.elim z g) (fun b1 b2 => ?_) Finset.univ
          cases b1 with
          | inl i1 =>
            cases b2 with
            | inl i2 => exact hValid_inl_pair (Sum.elim z g) i1 i2
            | inr u2 =>
              by_cases hi : i1 = i
              · subst hi
                rcases (Finset.mem_filter.mp (hall u2)).2 with ⟨g', hg'i, hg'u⟩
                refine hValid_congr _ (Sum.elim (phi g') g') (Sum.elim z g) ?_ (extValid_to_hValid (phi g') g' _ (hphi_ext g'))
                intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl
                · simp [z, hg'i]
                · exact hg'u
              · refine hValid_congr _ (Sum.elim (phi g) g) (Sum.elim z g) ?_ (extValid_to_hValid (phi g) g _ (hphi_ext g))
                intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl
                · simp [z, hi]
                · rfl
          | inr u1 =>
            cases b2 with
            | inl i2 =>
              by_cases hi : i2 = i
              · subst hi
                rcases (Finset.mem_filter.mp (hall u1)).2 with ⟨g', hg'i, hg'u⟩
                refine hValid_congr _ (Sum.elim (phi g') g') (Sum.elim z g) ?_ (extValid_to_hValid (phi g') g' _ (hphi_ext g'))
                intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl
                · exact hg'u
                · simp [z, hg'i]
              · refine hValid_congr _ (Sum.elim (phi g) g) (Sum.elim z g) ?_ (extValid_to_hValid (phi g) g _ (hphi_ext g))
                intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
                rcases hb with rfl | rfl
                · rfl
                · simp [z, hi]
            | inr u2 =>
              refine hValid_congr _ (Sum.elim (phi g) g) (Sum.elim z g) ?_ (extValid_to_hValid (phi g) g _ (hphi_ext g))
              intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl <;> rfl
        · intro e b1 b2 hs hd
          cases b1 with
          | inl i1 =>
            cases b2 with
            | inl i2 => exact False.elim (hno_term_edge e i1 i2 hs hd)
            | inr u2 =>
              by_cases hi : i1 = i
              · subst hi
                rcases (Finset.mem_filter.mp (hall u2)).2 with ⟨g', hg'i, hg'u⟩
                have hne := extValid_B_edge (phi g') g' (hphi_ext g') e (Sum.inl i1) (Sum.inr u2) hs hd
                dsimp only [Sum.elim] at hne ⊢
                rw [hg'i, hg'u] at hne
                simpa [z] using hne
              · have hne := extValid_B_edge (phi g) g (hphi_ext g) e (Sum.inl i1) (Sum.inr u2) hs hd
                simpa [z, hi] using hne
          | inr u1 =>
            cases b2 with
            | inl i2 =>
              by_cases hi : i2 = i
              · subst hi
                rcases (Finset.mem_filter.mp (hall u1)).2 with ⟨g', hg'i, hg'u⟩
                have hne := extValid_B_edge (phi g') g' (hphi_ext g') e (Sum.inr u1) (Sum.inl i2) hs hd
                dsimp only [Sum.elim] at hne ⊢
                rw [hg'i, hg'u] at hne
                simpa [z] using hne
              · have hne := extValid_B_edge (phi g) g (hphi_ext g) e (Sum.inr u1) (Sum.inl i2) hs hd
                simpa [z, hi] using hne
            | inr u2 =>
              exact extValid_B_edge (phi g) g (hphi_ext g) e (Sum.inr u1) (Sum.inr u2) hs hd
      have hz_eq : phi g = z := hphi_eq z g hz_ext
      have hi_eq := congrFun hz_eq i
      simpa [z] using hi_eq
  have hhyperplane : ∀ (i : Fin k) (a : Fin 3),
      ∃ (u0 : Fin r) (c0 : Fin 3), ∀ g : Fin r → Fin 3, phi g i = a ↔ g u0 = c0 := by
    intro i a
    have hcard_S : (Finset.univ.filter fun g : Fin r → Fin 3 => phi g i = a).card = 3 ^ (r - 1) := by
      have him : (Finset.univ.filter fun g : Fin r → Fin 3 => phi g i = a).image phi =
          R.filter fun x => x i = a := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨g, hga, rfl⟩; exact ⟨hphi_mem g, hga⟩
        · rintro ⟨hxR, hxa⟩
          have hx_im : x ∈ Finset.univ.image phi := by rw [hphi_im]; exact hxR
          rcases Finset.mem_image.mp hx_im with ⟨g, _, rfl⟩
          exact ⟨g, hxa, rfl⟩
      have hc1 : (Finset.univ.filter fun g : Fin r → Fin 3 => phi g i = a).card =
          (R.filter fun x => x i = a).card := by
        rw [← him, Finset.card_image_of_injective _ hphi_inj]
      have hb := hbal i a
      rw [← hc1, hcard_eq] at hb
      have hpow : 3 ^ r = 3 * 3 ^ (r - 1) := by
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1]
        rw [pow_succ, mul_comm]
      omega
    have hfilt_eq : (Finset.univ.filter fun g : Fin r → Fin 3 => phi g i = a) =
        Finset.univ.filter fun g : Fin r → Fin 3 => ∀ u : Fin r, g u ∈ Bset i u a := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hphi_iff_Bset i a g
    rw [hfilt_eq, card_pi_fin3 r (fun u => Bset i u a)] at hcard_S
    have hle3 : ∀ u : Fin r, (Bset i u a).card ≤ 3 := fun u => by
      have h1 := Finset.card_le_card (Finset.subset_univ (Bset i u a))
      simpa [Fintype.card_fin] using h1
    rcases prod_eq_pow_three_sub_one hr_pos (fun u => (Bset i u a).card) hle3 hcard_S with ⟨u0, hu0, hother⟩
    rcases Finset.card_eq_one.mp hu0 with ⟨c0, hc0⟩
    refine ⟨u0, c0, fun g => ?_⟩
    rw [hphi_iff_Bset i a g]
    constructor
    · intro hall
      have hm := hall u0
      rw [hc0, Finset.mem_singleton] at hm
      exact hm
    · intro hgu u
      by_cases hu : u = u0
      · subst hu; rw [hc0, Finset.mem_singleton]; exact hgu
      · have hfull : Bset i u a = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hother u hu, Finset.card_univ, Fintype.card_fin])
        rw [hfull]; exact Finset.mem_univ _
  let uOf : Fin k → Fin 3 → Fin r := fun i a => Classical.choose (hhyperplane i a)
  let cOf : Fin k → Fin 3 → Fin 3 := fun i a => Classical.choose (Classical.choose_spec (hhyperplane i a))
  have hspec : ∀ (i : Fin k) (a : Fin 3) (g : Fin r → Fin 3),
      phi g i = a ↔ g (uOf i a) = cOf i a := fun i a =>
    Classical.choose_spec (Classical.choose_spec (hhyperplane i a))
  have hu_same : ∀ (i : Fin k) (a1 a2 : Fin 3), uOf i a1 = uOf i a2 := by
    intro i a1 a2
    by_cases ha : a1 = a2
    · rw [ha]
    · by_contra hne
      let g : Fin r → Fin 3 := fun u => if u = uOf i a1 then cOf i a1 else cOf i a2
      have h1 : phi g i = a1 := (hspec i a1 g).mpr (by dsimp [g]; simp)
      have h2 : phi g i = a2 := (hspec i a2 g).mpr (by dsimp [g]; simp [Ne.symm hne])
      exact ha (h1.symm.trans h2)
  let vi : Fin k → Fin r := fun i => uOf i 0
  have hdep_one : ∀ (i : Fin k) (g1 g2 : Fin r → Fin 3),
      g1 (vi i) = g2 (vi i) → phi g1 i = phi g2 i := by
    intro i g1 g2 heq
    let a := phi g1 i
    have h1 : g1 (uOf i a) = cOf i a := (hspec i a g1).mp rfl
    have h2 : g2 (uOf i a) = cOf i a := by
      have hu : uOf i a = vi i := hu_same i a 0
      rw [hu] at h1 ⊢
      exact heq.symm.trans h1
    exact ((hspec i a g2).mpr h2).symm
  have hvi_inj : Function.Injective vi := by
    intro i j hij
    by_contra hne
    let g0 : Fin r → Fin 3 := fun _ => cOf i 0
    let cBad : Fin 3 := ⟨((phi g0 j).val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    have hcBad_ne : cBad ≠ phi g0 j := by
      intro h; have hv := congrArg Fin.val h; dsimp [cBad] at hv; have := (phi g0 j).isLt; omega
    rcases hpair i j hne 0 cBad with ⟨x, hxR, hxi, hxj⟩
    have hx_im : x ∈ Finset.univ.image phi := by rw [hphi_im]; exact hxR
    rcases Finset.mem_image.mp hx_im with ⟨g, _, rfl⟩
    have hg_vi : g (vi i) = cOf i 0 := (hspec i 0 g).mp hxi
    have hg_eq : g (vi j) = g0 (vi j) := by rw [← hij]; exact hg_vi
    have hphij : phi g j = phi g0 j := hdep_one j g g0 hg_eq
    exact hcBad_ne (hxj.symm.trans hphij)
  let i0 : Fin k := ⟨0, by omega⟩
  let g0 : Fin r → Fin 3 := fun _ => cOf i0 0
  let g1 : Fin r → Fin 3 := Function.update g0 (vi i0) (cOf i0 1)
  have h0 : phi g0 i0 = 0 := (hspec i0 0 g0).mpr rfl
  have h1 : phi g1 i0 = 1 := (hspec i0 1 g1).mpr (by
    rw [hu_same i0 1 0]
    change Function.update g0 (vi i0) (cOf i0 1) (vi i0) = cOf i0 1
    simp)
  have hsame : ∀ j : Fin k, j ≠ i0 → phi g0 j = phi g1 j := by
    intro j hj
    refine hdep_one j g0 g1 ?_
    have hne_v : vi j ≠ vi i0 := fun h => hj (hvi_inj h)
    dsimp [g1]
    simp [hne_v]
  have hEq : phi g0 = phi g1 := hdist (phi g0) (hphi_mem g0) (phi g1) (hphi_mem g1) i0 hsame
  have h01 : (0 : Fin 3) = 1 := by rw [← h0, ← h1, hEq]
  have hv := congrArg Fin.val h01
  exact absurd hv (by decide)

private theorem main_proof :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k : Nat) (R : Finset (Fin k → Fin 3)), 2 ≤ k →
  (∀ (i j : Fin k), i ≠ j → ∀ (a b : Fin 3), ∃ x ∈ R, x i = a ∧ x j = b) →
  (∀ (i : Fin k) (a : Fin 3), 3*(R.filter (fun x => x i = a)).card = R.card) →
  (∀ x ∈ R, ∀ y ∈ R, ∀ i : Fin k, (∀ j, j ≠ i → x j = y j) → x = y) →
  ∀ n m : Nat,
  let V := Sum (Fin k) (Fin n)
  ∀ (src dst : Fin m → V) (allow : Fin n → Fin 3 → Bool),
    let r := ((Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, allow v c = true)).card
    (∀ x : Fin k → Fin 3, x ∈ R ↔ ∃ f : Fin n → Fin 3,
      (∀ v, allow v (f v) = true) ∧
        let col : V → Fin 3 := Sum.elim x f
        ∀ e, col (src e) ≠ col (dst e)) →
    R.card < 3^r := by
  intro k R hk hpair hbal hdist n m V src dst allow r himpl
  have hbal' : ∀ (i : Fin k) (a : Fin 3), 3 * (R.filter (fun x => x i = a)).card = R.card := by
    intro i a
    convert hbal i a using 3
    ext x
    simp only [Finset.mem_filter]
  have hr_eq : r = ((Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, allow v c = true)).card := by
    dsimp only [r]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hr_eq]
  exact main_core k R hk hpair hbal' hdist n m src dst allow himpl

end PEqualNP.Outside.L_lib_2033_aux

theorem PEqualNP.Outside.L_lib_2033 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k : Nat) (R : Finset (Fin k → Fin 3)), 2 ≤ k →
  (∀ (i j : Fin k), i ≠ j → ∀ (a b : Fin 3), ∃ x ∈ R, x i = a ∧ x j = b) →
  (∀ (i : Fin k) (a : Fin 3), 3*(R.filter (fun x => x i = a)).card = R.card) →
  (∀ x ∈ R, ∀ y ∈ R, ∀ i : Fin k, (∀ j, j ≠ i → x j = y j) → x = y) →
  ∀ n m : Nat,
  let V := Sum (Fin k) (Fin n)
  ∀ (src dst : Fin m → V) (allow : Fin n → Fin 3 → Bool),
    let r := ((Finset.univ : Finset (Fin n)).filter (fun v => ∀ c, allow v c = true)).card
    (∀ x : Fin k → Fin 3, x ∈ R ↔ ∃ f : Fin n → Fin 3,
      (∀ v, allow v (f v) = true) ∧
        let col : V → Fin 3 := Sum.elim x f
        ∀ e, col (src e) ≠ col (dst e)) →
    R.card < 3^r := by
  exact PEqualNP.Outside.L_lib_2033_aux.main_proof
