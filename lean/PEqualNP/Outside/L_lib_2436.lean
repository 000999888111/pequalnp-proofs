import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2436_aux

open Finset

variable {n : ℕ}

def fits (A : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun σ => ∀ i, (i, σ i) ∈ A)

def gn (A : Finset (Fin n × Fin n)) : ℕ :=
  ∑ e : Fin n × Fin n, ((fits (insert e A)).card - (fits A).card)

def bd (M : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => p.1 ≤ p.2 ∧ p ∉ M)

def up : Finset (Fin n × Fin n) :=
  univ.filter (fun p => p.1 < p.2)

def cons (S : Finset (Fin n)) (p : Fin n × Fin n) : Prop :=
  p.1 ∈ S ∧ p.2 ∈ S ∧ ∀ x ∈ S, p.1 < x → x < p.2 → False

instance (S : Finset (Fin n)) (p : Fin n × Fin n) : Decidable (cons S p) := by
  unfold cons; infer_instance

def K (p : Fin n × Fin n) : Finset (Finset (Fin n)) :=
  univ.filter (fun S => cons S p)

lemma mem_bd (M : Finset (Fin n × Fin n)) (a b : Fin n) :
    (a, b) ∈ bd M ↔ a ≤ b ∧ (a, b) ∉ M := by
  simp [bd]

lemma eq_one_of_le (σ : Equiv.Perm (Fin n)) (h : ∀ i, i ≤ σ i) : σ = 1 := by
  have key : ∀ k : ℕ, ∀ i : Fin n, n - i.val = k → σ i = i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      rcases eq_or_lt_of_le (h i) with h1 | h1
      · exact h1.symm
      · have h2 : σ (σ i) = σ i := by
          have := (σ i).isLt
          have := i.isLt
          have : i.val < (σ i).val := h1
          exact ih (n - (σ i).val) (by omega) (σ i) rfl
        exact σ.injective h2
  exact Equiv.ext (fun i => key _ i rfl)

lemma fits_bd (M : Finset (Fin n × Fin n)) (hM : M ⊆ up) : fits (bd M) = {1} := by
  ext σ
  simp only [fits, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    exact eq_one_of_le σ (fun i => ((mem_bd M _ _).1 (h i)).1)
  · rintro rfl i
    rw [mem_bd]
    refine ⟨le_rfl, fun hi => ?_⟩
    have := hM hi
    simp [up] at this

def nx (S : Finset (Fin n)) (x : Fin n) : Fin n :=
  if x ∈ S then
    if h : (S.filter (fun y => x < y)).Nonempty then (S.filter (fun y => x < y)).min' h
    else if h' : S.Nonempty then S.min' h' else x
  else x

lemma nx_out (S : Finset (Fin n)) (x : Fin n) (hx : x ∉ S) : nx S x = x := by
  simp [nx, hx]

lemma nx_up (S : Finset (Fin n)) (x : Fin n) (hx : x ∈ S)
    (h : (S.filter (fun y => x < y)).Nonempty) :
    nx S x ∈ S ∧ x < nx S x ∧ ∀ y ∈ S, x < y → nx S x ≤ y := by
  have e : nx S x = (S.filter (fun y => x < y)).min' h := by
    unfold nx; rw [if_pos hx, dif_pos h]
  have hm := min'_mem _ h
  rw [mem_filter] at hm
  rw [e]
  refine ⟨hm.1, hm.2, fun y hy hxy => ?_⟩
  exact min'_le _ _ (mem_filter.2 ⟨hy, hxy⟩)

lemma nx_top (S : Finset (Fin n)) (x : Fin n) (hx : x ∈ S)
    (h : ¬ (S.filter (fun y => x < y)).Nonempty) :
    nx S x ∈ S ∧ ∀ y ∈ S, nx S x ≤ y := by
  have hS : S.Nonempty := ⟨x, hx⟩
  have e : nx S x = S.min' hS := by
    unfold nx; rw [if_pos hx, dif_neg h, dif_pos hS]
  rw [e]
  exact ⟨min'_mem _ _, fun y hy => min'_le _ _ hy⟩

lemma le_of_top (S : Finset (Fin n)) (x : Fin n)
    (h : ¬ (S.filter (fun y => x < y)).Nonempty) : ∀ y ∈ S, y ≤ x := by
  intro y hy
  by_contra hc
  exact h ⟨y, mem_filter.2 ⟨hy, not_le.1 hc⟩⟩

lemma nx_inj (S : Finset (Fin n)) : Function.Injective (nx S) := by
  intro x y hxy
  have mem : ∀ z ∈ S, nx S z ∈ S := by
    intro z hz
    by_cases h : (S.filter (fun w => z < w)).Nonempty
    · exact (nx_up S z hz h).1
    · exact (nx_top S z hz h).1
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · by_cases h1 : (S.filter (fun w => x < w)).Nonempty
      · by_cases h2 : (S.filter (fun w => y < w)).Nonempty
        · have a := nx_up S x hx h1
          have b := nx_up S y hy h2
          rcases lt_trichotomy x y with hlt | heq | hlt
          · exact absurd (lt_of_le_of_lt (a.2.2 y hy hlt) b.2.1) (by rw [hxy]; exact lt_irrefl _)
          · exact heq
          · exact absurd (lt_of_le_of_lt (b.2.2 x hx hlt) a.2.1) (by rw [hxy]; exact lt_irrefl _)
        · have a := nx_up S x hx h1
          have b := nx_top S y hy h2
          exact absurd (lt_of_lt_of_le a.2.1 (hxy ▸ b.2 x hx)) (lt_irrefl _)
      · by_cases h2 : (S.filter (fun w => y < w)).Nonempty
        · have a := nx_top S x hx h1
          have b := nx_up S y hy h2
          exact absurd (lt_of_lt_of_le b.2.1 (hxy ▸ a.2 y hy)) (lt_irrefl _)
        · exact le_antisymm (le_of_top S y h2 x hx) (le_of_top S x h1 y hy)
    · rw [nx_out S y hy] at hxy
      exact absurd (hxy ▸ mem x hx) hy
  · by_cases hy : y ∈ S
    · rw [nx_out S x hx] at hxy
      exact absurd (hxy.symm ▸ mem y hy) hx
    · rwa [nx_out S x hx, nx_out S y hy] at hxy

noncomputable def cyc (S : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (nx S) (Finite.injective_iff_bijective.1 (nx_inj S))

lemma cyc_apply (S : Finset (Fin n)) (x : Fin n) : cyc S x = nx S x := rfl

lemma nx_ne (S : Finset (Fin n)) (hS : 2 ≤ S.card) (x : Fin n) (hx : x ∈ S) : nx S x ≠ x := by
  intro e
  by_cases h : (S.filter (fun w => x < w)).Nonempty
  · have a := (nx_up S x hx h).2.1
    rw [e] at a
    exact lt_irrefl _ a
  · have a := (nx_top S x hx h).2
    rw [e] at a
    have : S ⊆ {x} := fun y hy =>
      mem_singleton.2 (le_antisymm (le_of_top S x h y hy) (a y hy))
    have := card_le_card this
    rw [card_singleton] at this
    omega

lemma support_cyc (S : Finset (Fin n)) (hS : 2 ≤ S.card) : (cyc S).support = S := by
  ext x
  rw [Equiv.Perm.mem_support, cyc_apply]
  constructor
  · intro h
    by_contra hx
    exact h (nx_out S x hx)
  · exact nx_ne S hS x

def Pset (M : Finset (Fin n × Fin n)) (e : Fin n × Fin n) : Finset (Equiv.Perm (Fin n)) :=
  (fits (insert e (bd M))).filter (fun σ => σ e.1 = e.2)

def back : Finset (Fin n × Fin n) :=
  univ.filter (fun p => p.2 < p.1)

lemma mem_Pset (M : Finset (Fin n × Fin n)) (e : Fin n × Fin n) (he : e ∈ back)
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ Pset M e ↔ σ e.1 = e.2 ∧ ∀ x, x ≠ e.1 → (x, σ x) ∈ bd M := by
  simp only [Pset, fits, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨h2, fun x hx => ?_⟩
    rcases mem_insert.1 (h x) with h3 | h3
    · exact absurd (congrArg Prod.fst h3) hx
    · exact h3
  · rintro ⟨h2, h⟩
    refine ⟨fun x => ?_, h2⟩
    by_cases hx : x = e.1
    · subst hx
      rw [h2]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (h x hx)

lemma gain_term (M : Finset (Fin n × Fin n)) (hM : M ⊆ up) (e : Fin n × Fin n) :
    (fits (insert e (bd M))).card - (fits (bd M)).card =
      if e ∈ back then (Pset M e).card else 0 := by
  by_cases heB : e ∈ bd M
  · have : e ∉ back := by
      intro h
      simp only [back, mem_filter, mem_univ, true_and] at h
      have := ((mem_bd M e.1 e.2).1 heB).1
      exact absurd h (not_lt.2 this)
    rw [insert_eq_of_mem heB, if_neg this, Nat.sub_self]
  · have h1 : (1 : Equiv.Perm (Fin n)) ∈ fits (bd M) := by
      rw [fits_bd M hM]; exact mem_singleton_self _
    have hsplit : fits (insert e (bd M)) = fits (bd M) ∪ Pset M e := by
      ext σ
      simp only [Pset, fits, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · intro h
        by_cases hs : σ e.1 = e.2
        · exact Or.inr ⟨h, hs⟩
        · refine Or.inl (fun i => ?_)
          rcases mem_insert.1 (h i) with h3 | h3
          · have a : i = e.1 := congrArg Prod.fst h3
            have b : σ i = e.2 := congrArg Prod.snd h3
            exact absurd (a ▸ b) hs
          · exact h3
      · rintro (h | h)
        · exact fun i => mem_insert_of_mem (h i)
        · exact h.1
    have hdisj : Disjoint (fits (bd M)) (Pset M e) := by
      rw [disjoint_left]
      intro σ hσ hP
      simp only [Pset, mem_filter] at hP
      simp only [fits, mem_filter, mem_univ, true_and] at hσ
      have := hσ e.1
      rw [hP.2] at this
      exact heB this
    rw [hsplit, card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
    split_ifs with hb
    · rfl
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro σ hσ
      simp only [Pset, fits, mem_filter, mem_univ, true_and] at hσ
      simp only [back, mem_filter, mem_univ, true_and, not_lt] at hb
      have hle : ∀ i, i ≤ σ i := by
        intro i
        rcases mem_insert.1 (hσ.1 i) with h3 | h3
        · have a : i = e.1 := congrArg Prod.fst h3
          have b : σ i = e.2 := congrArg Prod.snd h3
          rw [b, a]; exact hb
        · exact ((mem_bd M _ _).1 h3).1
      have hone := eq_one_of_le σ hle
      have h2 := hσ.2
      rw [hone, Equiv.Perm.one_apply] at h2
      apply heB
      have : e = (e.1, e.1) := Prod.ext rfl h2.symm
      rw [this, mem_bd]
      refine ⟨le_rfl, fun hi => ?_⟩
      have := hM hi
      simp [up] at this

def bad (M : Finset (Fin n × Fin n)) : Finset (Finset (Fin n)) :=
  M.biUnion K

def big : Finset (Finset (Fin n)) :=
  univ.filter (fun S => 2 ≤ S.card)

lemma gn_eq (M : Finset (Fin n × Fin n)) (hM : M ⊆ up) :
    gn (bd M) = (big \ bad M).card := by
  have h1 : gn (bd M) = ∑ e ∈ back, (Pset M e).card := by
    unfold gn
    rw [sum_congr rfl (fun e _ => gain_term M hM e), sum_ite_mem, univ_inter]
  have hd : (↑(back : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)).PairwiseDisjoint
      (Pset M) := by
    intro e he e' he' hne
    rw [Function.onFun, disjoint_left]
    intro σ h h'
    have he1 := (mem_Pset M e (mem_coe.1 he) σ).1 h
    have he2 := (mem_Pset M e' (mem_coe.1 he') σ).1 h'
    apply hne
    by_cases hx : e'.1 = e.1
    · refine Prod.ext hx.symm ?_
      rw [← he1.1, ← he2.1, hx]
    · have := ((mem_bd M _ _).1 (he1.2 e'.1 hx)).1
      rw [he2.1] at this
      have hb := mem_coe.1 he'
      simp only [back, mem_filter, mem_univ, true_and] at hb
      exact absurd hb (not_lt.2 this)
  rw [h1, ← card_biUnion hd]
  symm
  refine card_bij (fun S _ => cyc S) ?_ ?_ ?_
  · intro S hS
    rw [mem_sdiff] at hS
    have h2 : 2 ≤ S.card := by simpa [big] using hS.1
    have hne : S.Nonempty := card_pos.1 (by omega)
    set j := S.max' hne with hj
    have hjS : j ∈ S := max'_mem _ _
    have htop : ¬ (S.filter (fun y => j < y)).Nonempty := by
      rintro ⟨y, hy⟩
      rw [mem_filter] at hy
      exact absurd hy.2 (not_lt.2 (le_max' _ _ hy.1))
    have hback : (j, nx S j) ∈ back := by
      simp only [back, mem_filter, mem_univ, true_and]
      exact lt_of_le_of_ne (le_max' _ _ (nx_top S j hjS htop).1) (nx_ne S h2 j hjS)
    rw [mem_biUnion]
    refine ⟨(j, nx S j), hback, (mem_Pset M _ hback _).2 ⟨rfl, fun x hx => ?_⟩⟩
    rw [cyc_apply, mem_bd]
    by_cases hxS : x ∈ S
    · have hnon : (S.filter (fun y => x < y)).Nonempty :=
        ⟨j, mem_filter.2 ⟨hjS, lt_of_le_of_ne (le_max' _ _ hxS) hx⟩⟩
      have a := nx_up S x hxS hnon
      refine ⟨a.2.1.le, fun hm => hS.2 ?_⟩
      unfold bad
      rw [mem_biUnion]
      refine ⟨(x, nx S x), hm, ?_⟩
      simp only [K, mem_filter, mem_univ, true_and]
      exact ⟨hxS, a.1, fun y hy hxy hyn => absurd hyn (not_lt.2 (a.2.2 y hy hxy))⟩
    · rw [nx_out S x hxS]
      refine ⟨le_rfl, fun hm => ?_⟩
      have := hM hm
      simp [up] at this
  · intro S hS T hT h
    have a : 2 ≤ S.card := by simpa [big] using (mem_sdiff.1 hS).1
    have b : 2 ≤ T.card := by simpa [big] using (mem_sdiff.1 hT).1
    have := congrArg Equiv.Perm.support h
    rwa [support_cyc S a, support_cyc T b] at this
  · intro σ hσ
    rw [mem_biUnion] at hσ
    obtain ⟨e, he, hP⟩ := hσ
    have hP' := (mem_Pset M e he σ).1 hP
    have heb : e.2 < e.1 := by simpa [back] using he
    set j := e.1 with hj
    have hdown : σ j < j := by rw [hP'.1]; exact heb
    have hup : ∀ x, x ≠ j → x ≤ σ x := fun x hx => ((mem_bd M _ _).1 (hP'.2 x hx)).1
    have honly : ∀ x, σ x < x → x = j := by
      intro x hx
      by_contra hc
      exact absurd hx (not_lt.2 (hup x hc))
    set S := σ.support with hS
    have hmem : ∀ x, x ∈ S ↔ σ x ≠ x := fun x => Equiv.Perm.mem_support
    have himg : ∀ x ∈ S, σ x ∈ S := fun x hx => Equiv.Perm.apply_mem_support.2 hx
    have hjS : j ∈ S := (hmem j).2 (ne_of_lt hdown)
    have h2 : 2 ≤ S.card := by
      have : 1 < S.card := one_lt_card.2 ⟨j, hjS, σ j, himg j hjS, (ne_of_lt hdown).symm⟩
      omega
    have hmax : ∀ y ∈ S, y ≤ j := by
      intro y hy
      have hne : S.Nonempty := ⟨j, hjS⟩
      have hm := max'_mem S hne
      have : S.max' hne = j := by
        apply honly
        exact lt_of_le_of_ne (le_max' _ _ (himg _ hm)) ((hmem _).1 hm)
      rw [← this]
      exact le_max' _ _ hy
    have hstep : ∀ x ∈ S, x ≠ j → x < σ x ∧ ∀ y ∈ S, x < y → σ x ≤ y := by
      intro x hx hxj
      have hlt : x < σ x := lt_of_le_of_ne (hup x hxj) (Ne.symm ((hmem x).1 hx))
      refine ⟨hlt, fun y hy hxy => ?_⟩
      by_contra hc
      have hc' : y < σ x := not_le.1 hc
      by_cases hyj : y = j
      · exact absurd (hmax _ (himg x hx)) (not_le.2 (hyj ▸ hc'))
      · have hylt : y < σ y := lt_of_le_of_ne (hup y hyj) (Ne.symm ((hmem y).1 hy))
        set A := univ.filter (fun z : Fin n => z ≤ y) with hA
        set B := univ.filter (fun z : Fin n => σ z ≤ y) with hB
        have hcard : B.card = A.card := by
          have : B = A.map σ.symm.toEmbedding := by
            ext z
            rw [mem_map_equiv]
            simp [hA, hB]
          rw [this, card_map]
        have h3 : (A \ B).card = (B \ A).card := card_sdiff_comm hcard.symm
        have h4 : 1 < (A \ B).card := by
          refine one_lt_card.2 ⟨x, ?_, y, ?_, ne_of_lt hxy⟩
          · simp only [hA, hB, mem_sdiff, mem_filter, mem_univ, true_and, not_le]
            exact ⟨hxy.le, hc'⟩
          · simp only [hA, hB, mem_sdiff, mem_filter, mem_univ, true_and, not_le]
            exact ⟨le_rfl, hylt⟩
        have h5 : B \ A ⊆ {j} := by
          intro z hz
          simp only [hA, hB, mem_sdiff, mem_filter, mem_univ, true_and, not_le] at hz
          exact mem_singleton.2 (honly z (lt_of_le_of_lt hz.1 hz.2))
        have h6 := card_le_card h5
        rw [card_singleton] at h6
        omega
    have hcyc : cyc S = σ := by
      refine Equiv.ext (fun x => ?_)
      rw [cyc_apply]
      by_cases hx : x ∈ S
      · by_cases hxj : x = j
        · have htop : ¬ (S.filter (fun y => x < y)).Nonempty := by
            rintro ⟨y, hy⟩
            rw [mem_filter] at hy
            exact absurd hy.2 (not_lt.2 (hxj ▸ hmax y hy.1))
          have a := nx_top S x hx htop
          have hne : S.Nonempty := ⟨j, hjS⟩
          have hm := min'_mem S hne
          obtain ⟨z, hz⟩ := σ.surjective (S.min' hne)
          have hzS : z ∈ S := by
            apply Equiv.Perm.apply_mem_support.1
            rw [← hS, hz]; exact hm
          have hzj : z = j := by
            apply honly
            rw [hz]
            exact lt_of_le_of_ne (min'_le _ _ hzS) (hz ▸ (hmem z).1 hzS)
          rw [hzj] at hz
          rw [hxj] at a ⊢
          rw [hz]
          exact le_antisymm (a.2 _ hm) (min'_le _ _ a.1)
        · have s := hstep x hx hxj
          have hnon : (S.filter (fun y => x < y)).Nonempty :=
            ⟨σ x, mem_filter.2 ⟨himg x hx, s.1⟩⟩
          have a := nx_up S x hx hnon
          exact le_antisymm (a.2.2 _ (himg x hx) s.1) (s.2 _ a.1 a.2.1)
      · rw [nx_out S x hx]
        by_contra hc
        exact hx ((hmem x).2 (Ne.symm hc))
    refine ⟨S, ?_, hcyc⟩
    rw [mem_sdiff]
    refine ⟨by simpa [big] using h2, fun hbad => ?_⟩
    unfold bad at hbad
    rw [mem_biUnion] at hbad
    obtain ⟨p, hpM, hpK⟩ := hbad
    simp only [K, mem_filter, mem_univ, true_and] at hpK
    obtain ⟨ha, hb, hbet⟩ := hpK
    have hab : p.1 < p.2 := by simpa [up] using hM hpM
    have haj : p.1 ≠ j := by
      intro h
      exact absurd (hmax _ hb) (not_le.2 (h ▸ hab))
    have s := hstep p.1 ha haj
    have : σ p.1 = p.2 := by
      refine le_antisymm (s.2 _ hb hab) ?_
      by_contra hc
      exact hbet _ (himg _ ha) s.1 (not_le.1 hc)
    have := ((mem_bd M _ _).1 (hP'.2 p.1 haj)).2
    apply this
    rwa [‹σ p.1 = p.2›]

lemma big_card : (big : Finset (Finset (Fin n))).card = 2^n - n - 1 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n))))
    (p := fun S => 2 ≤ S.card)
  have h2 : univ.filter (fun S : Finset (Fin n) => ¬ 2 ≤ S.card) =
      powersetCard 0 univ ∪ powersetCard 1 univ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_powersetCard, subset_univ]
    omega
  have h3 : Disjoint (powersetCard 0 (univ : Finset (Fin n)))
      (powersetCard 1 (univ : Finset (Fin n))) :=
    pairwise_disjoint_powersetCard _ (by decide)
  rw [h2, card_union_of_disjoint h3, card_powersetCard, card_powersetCard] at h
  simp only [card_univ, Fintype.card_fin, Fintype.card_finset, Nat.choose_zero_right,
    Nat.choose_one_right] at h
  unfold big
  omega

lemma bad_sub_big (M : Finset (Fin n × Fin n)) (hM : M ⊆ up) : bad M ⊆ big := by
  intro S hS
  unfold bad at hS
  rw [mem_biUnion] at hS
  obtain ⟨p, hp, hK⟩ := hS
  simp only [K, mem_filter, mem_univ, true_and] at hK
  have hab : p.1 < p.2 := by simpa [up] using hM hp
  have : 1 < S.card := one_lt_card.2 ⟨_, hK.1, _, hK.2.1, ne_of_lt hab⟩
  simp only [big, mem_filter, mem_univ, true_and]
  omega

def depth (p : Fin n × Fin n) : ℕ := p.1.val + (n - 1 - p.2.val)

lemma K_card (p : Fin n × Fin n) (hp : p.1 < p.2) : (K p).card = 2^(depth p) := by
  have hc : (Iio p.1 ∪ Ioi p.2).card = depth p := by
    have : Disjoint (Iio p.1) (Ioi p.2) := by
      rw [disjoint_left]
      intro x hx hy
      rw [mem_Iio] at hx
      rw [mem_Ioi] at hy
      exact lt_irrefl _ (lt_trans (lt_trans hx hp) hy)
    rw [card_union_of_disjoint this, Fin.card_Iio, Fin.card_Ioi]
    rfl
  rw [← hc, ← card_powerset]
  symm
  have out : ∀ T ∈ (Iio p.1 ∪ Ioi p.2).powerset, ∀ x ∈ T, x < p.1 ∨ p.2 < x := by
    intro T hT x hx
    have := mem_powerset.1 hT hx
    simpa using this
  refine card_bij (fun T _ => insert p.1 (insert p.2 T)) ?_ ?_ ?_
  · intro T hT
    simp only [K, mem_filter, mem_univ, true_and]
    refine ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _), ?_⟩
    intro x hx h1 h2
    rcases mem_insert.1 hx with h | h
    · exact lt_irrefl _ (h ▸ h1)
    rcases mem_insert.1 h with h | h
    · exact lt_irrefl _ (h ▸ h2)
    rcases out T hT x h with h' | h'
    · exact lt_irrefl _ (lt_trans h1 h')
    · exact lt_irrefl _ (lt_trans h2 h')
  · intro T hT U hU h
    have key : ∀ V ∈ (Iio p.1 ∪ Ioi p.2).powerset,
        (insert p.1 (insert p.2 V)) ∩ (Iio p.1 ∪ Ioi p.2) = V := by
      intro V hV
      ext x
      constructor
      · intro hx
        rw [mem_inter, mem_insert, mem_insert, mem_union, mem_Iio, mem_Ioi] at hx
        rcases hx with ⟨h1 | h1 | h1, h2⟩
        · rcases h2 with h2 | h2
          · exact absurd (h1 ▸ h2) (lt_irrefl _)
          · exact absurd (lt_trans hp (h1 ▸ h2)) (lt_irrefl _)
        · rcases h2 with h2 | h2
          · exact absurd (lt_trans hp (h1 ▸ h2)) (lt_irrefl _)
          · exact absurd (h1 ▸ h2) (lt_irrefl _)
        · exact h1
      · intro hx
        exact mem_inter.2 ⟨mem_insert_of_mem (mem_insert_of_mem hx), mem_powerset.1 hV hx⟩
    have := congrArg (fun W => W ∩ (Iio p.1 ∪ Ioi p.2)) h
    rwa [key T hT, key U hU] at this
  · intro S hS
    simp only [K, mem_filter, mem_univ, true_and] at hS
    obtain ⟨ha, hb, hbet⟩ := hS
    refine ⟨S ∩ (Iio p.1 ∪ Ioi p.2), mem_powerset.2 inter_subset_right, ?_⟩
    ext x
    rw [mem_insert, mem_insert, mem_inter, mem_union, mem_Iio, mem_Ioi]
    constructor
    · rintro (h | h | h)
      · rwa [h]
      · rwa [h]
      · exact h.1
    · intro hx
      rcases lt_trichotomy x p.1 with h | h | h
      · exact Or.inr (Or.inr ⟨hx, Or.inl h⟩)
      · exact Or.inl h
      rcases lt_trichotomy x p.2 with h' | h' | h'
      · exact (hbet x hx h h').elim
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨hx, Or.inr h'⟩)

lemma shallow_disj (hn : 8 ≤ n) (M : Finset (Fin n × Fin n)) (hM : M ⊆ up)
    (hd : ∀ p ∈ M, depth p ≤ 3) : (bad M).card = ∑ p ∈ M, 2^(depth p) := by
  have hdisj : (↑M : Set (Fin n × Fin n)).PairwiseDisjoint K := by
    intro p hp q hq hne
    rw [Function.onFun, disjoint_left]
    intro S h1 h2
    simp only [K, mem_filter, mem_univ, true_and] at h1 h2
    apply hne
    have dp := hd p (mem_coe.1 hp)
    have dq := hd q (mem_coe.1 hq)
    unfold depth at dp dq
    have pp : p.1 < p.2 := by simpa [up] using hM (mem_coe.1 hp)
    have qq : q.1 < q.2 := by simpa [up] using hM (mem_coe.1 hq)
    have a1 : q.1 < p.2 := by
      have := p.2.isLt
      show q.1.val < p.2.val
      omega
    have a2 : p.1 < q.2 := by
      have := q.2.isLt
      show p.1.val < q.2.val
      omega
    have e1 : p.1 = q.1 := by
      rcases lt_trichotomy p.1 q.1 with h | h | h
      · exact (h1.2.2 _ h2.1 h a1).elim
      · exact h
      · exact (h2.2.2 _ h1.1 h a2).elim
    have e2 : p.2 = q.2 := by
      rcases lt_trichotomy p.2 q.2 with h | h | h
      · exact (h2.2.2 _ h1.2.1 (e1 ▸ pp) h).elim
      · exact h
      · exact (h1.2.2 _ h2.2.1 (e1.symm ▸ qq) h).elim
    exact Prod.ext e1 e2
  unfold bad
  rw [card_biUnion hdisj]
  exact sum_congr rfl (fun p hp => K_card p (by simpa [up] using hM hp))

lemma bad_lower (hn : 8 ≤ n) (M : Finset (Fin n × Fin n)) (hM : M ⊆ up)
    (h6 : M.card = 6) : 17 ≤ (bad M).card := by
  have hlt : ∀ p ∈ M, p.1 < p.2 := fun p hp => by simpa [up] using hM hp
  by_cases hd : ∀ p ∈ M, depth p ≤ 3
  · rw [shallow_disj hn M hM hd]
    have key : ∀ p ∈ M, 4 ≤ 2^(depth p) + (if depth p = 0 then 3 else 0)
        + (if depth p = 1 then 2 else 0) := by
      intro p _
      rcases h : depth p with _ | _ | k
      · simp
      · simp
      · have : 4 ≤ 2^(k+1+1) := by
          have := Nat.one_le_two_pow (n := k)
          rw [pow_succ, pow_succ]
          omega
        omega
    have hs := sum_le_sum key
    rw [sum_add_distrib, sum_add_distrib, sum_const, h6, ← sum_filter, ← sum_filter,
      sum_const, sum_const] at hs
    simp only [smul_eq_mul] at hs
    have c0 : (M.filter (fun p => depth p = 0)).card ≤ 1 := by
      rw [card_le_one]
      intro p hp q hq
      rw [mem_filter] at hp hq
      have a := hp.2
      have b := hq.2
      unfold depth at a b
      have := p.2.isLt
      have := q.2.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have c1 : (M.filter (fun p => depth p = 1)).card ≤ 2 := by
      have z0 : 0 < n := by omega
      have : M.filter (fun p => depth p = 1) ⊆
          {(⟨0, z0⟩, ⟨n-2, by omega⟩), (⟨1, by omega⟩, ⟨n-1, by omega⟩)} := by
        intro p hp
        rw [mem_filter] at hp
        have a := hp.2
        unfold depth at a
        have := p.2.isLt
        rw [mem_insert, mem_singleton]
        rcases Nat.eq_zero_or_pos p.1.val with h | h
        · exact Or.inl (Prod.ext (Fin.ext h) (Fin.ext (show p.2.val = n - 2 by omega)))
        · exact Or.inr (Prod.ext (Fin.ext (show p.1.val = 1 by omega))
            (Fin.ext (show p.2.val = n - 1 by omega)))
      exact le_trans (card_le_card this) card_le_two
    omega
  · push Not at hd
    obtain ⟨p, hp, h4⟩ := hd
    set R := (M.erase p).image (fun q => ({q.1, q.2} : Finset (Fin n))) with hR
    have pair : ∀ q r : Fin n × Fin n, q.1 < q.2 → r.1 < r.2 →
        r.1 ∈ ({q.1, q.2} : Finset (Fin n)) → r.2 ∈ ({q.1, q.2} : Finset (Fin n)) → q = r := by
      intro q r hq hr a b
      rw [mem_insert, mem_singleton] at a b
      rcases a with a | a <;> rcases b with b | b
      · exact absurd hr (by rw [a, b]; exact lt_irrefl _)
      · exact Prod.ext a.symm b.symm
      · rw [a, b] at hr
        exact absurd (lt_trans hq hr) (lt_irrefl _)
      · exact absurd hr (by rw [a, b]; exact lt_irrefl _)
    have hRc : R.card = 5 := by
      rw [hR, card_image_of_injOn, card_erase_of_mem hp, h6]
      intro q hq r hr h
      have hq' := hlt q (mem_of_mem_erase (mem_coe.1 hq))
      have hr' := hlt r (mem_of_mem_erase (mem_coe.1 hr))
      simp only at h
      refine pair q r hq' hr' ?_ ?_
      · rw [h]; exact mem_insert_self _ _
      · rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
    have hdisj : Disjoint (K p) R := by
      rw [disjoint_left]
      intro S h1 h2
      rw [hR, mem_image] at h2
      obtain ⟨q, hq, rfl⟩ := h2
      simp only [K, mem_filter, mem_univ, true_and] at h1
      have := pair q p (hlt q (mem_of_mem_erase hq)) (hlt p hp) h1.1 h1.2.1
      exact (mem_erase.1 hq).1 this
    have hsub : K p ∪ R ⊆ bad M := by
      intro S hS
      unfold bad
      rw [mem_biUnion]
      rcases mem_union.1 hS with h | h
      · exact ⟨p, hp, h⟩
      · rw [hR, mem_image] at h
        obtain ⟨q, hq, rfl⟩ := h
        refine ⟨q, mem_of_mem_erase hq, ?_⟩
        simp only [K, mem_filter, mem_univ, true_and]
        refine ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), ?_⟩
        intro x hx a b
        rw [mem_insert, mem_singleton] at hx
        rcases hx with h | h
        · exact lt_irrefl _ (h ▸ a)
        · exact lt_irrefl _ (h ▸ b)
    have h16 : 16 ≤ (K p).card := by
      rw [K_card p (hlt p hp)]
      exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 4 ≤ depth p by omega))
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hRc] at this
    omega

lemma bad_exists (hn : 8 ≤ n) :
    ∃ M : Finset (Fin n × Fin n), M ⊆ up ∧ M.card = 6 ∧ (bad M).card = 17 := by
  set f : ℕ × ℕ → Fin n × Fin n := fun q =>
    (⟨min q.1 (n-1), by omega⟩, ⟨n - 1 - q.2, by omega⟩) with hf
  set L : Finset (ℕ × ℕ) := {(0,0), (0,1), (1,0), (0,2), (1,1), (2,0)} with hL
  have small : ∀ q ∈ L, q.1 ≤ 2 ∧ q.2 ≤ 2 ∧ q.1 + q.2 ≤ 2 := by
    intro q hq
    simp only [hL, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have v1 : ∀ q ∈ L, (f q).1.val = q.1 := by
    intro q hq
    have := small q hq
    show min q.1 (n-1) = q.1
    omega
  have v2 : ∀ q ∈ L, (f q).2.val = n - 1 - q.2 := fun q _ => rfl
  have inj : Set.InjOn f ↑L := by
    intro q hq r hr h
    have a := congrArg (fun p => p.1.val) h
    have b := congrArg (fun p => p.2.val) h
    rw [v1 q (mem_coe.1 hq), v1 r (mem_coe.1 hr)] at a
    rw [v2 q (mem_coe.1 hq), v2 r (mem_coe.1 hr)] at b
    have := small q (mem_coe.1 hq)
    have := small r (mem_coe.1 hr)
    exact Prod.ext a (by omega)
  have dep : ∀ q ∈ L, depth (f q) = q.1 + q.2 := by
    intro q hq
    unfold depth
    rw [v1 q hq, v2 q hq]
    have := small q hq
    omega
  have hup : L.image f ⊆ up := by
    intro p hp
    rw [mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    simp only [up, mem_filter, mem_univ, true_and]
    show (f q).1.val < (f q).2.val
    rw [v1 q hq, v2 q hq]
    have := small q hq
    omega
  refine ⟨L.image f, hup, ?_, ?_⟩
  · rw [card_image_of_injOn inj, hL]
    decide
  · rw [shallow_disj hn _ hup, sum_image inj, sum_congr rfl (fun q hq => by rw [dep q hq]), hL]
    · decide
    · intro p hp
      rw [mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [dep q hq]
      have := small q hq
      omega

lemma up_card : (up : Finset (Fin n × Fin n)).card = n.choose 2 := by
  have h : (up : Finset (Fin n × Fin n)).card = ∑ b : Fin n, b.val := by
    have : (up : Finset (Fin n × Fin n)) =
        univ.biUnion (fun b : Fin n => (Iio b).image (fun a => (a, b))) := by
      ext ⟨a, b⟩
      simp [up]
    rw [this, card_biUnion]
    · refine sum_congr rfl (fun b _ => ?_)
      rw [card_image_of_injective, Fin.card_Iio]
      intro x y h
      exact congrArg Prod.fst h
    · intro x _ y _ hxy
      rw [Function.onFun, disjoint_left]
      intro p hp hq
      rw [mem_image] at hp hq
      obtain ⟨_, _, rfl⟩ := hp
      obtain ⟨_, _, h⟩ := hq
      exact hxy (congrArg Prod.snd h).symm
  rw [h, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

lemma bd_card (M : Finset (Fin n × Fin n)) (hM : M ⊆ up) :
    (bd M).card + M.card = n + n.choose 2 := by
  have h : bd M = univ.image (fun i : Fin n => (i, i)) ∪ (up \ M) := by
    ext ⟨a, b⟩
    rw [mem_bd, mem_union, mem_image, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with h | h
      · exact Or.inl ⟨a, mem_univ _, by rw [h]⟩
      · exact Or.inr ⟨by simpa [up] using h, h2⟩
    · rintro (⟨i, _, h⟩ | ⟨h1, h2⟩)
      · have x : i = a := congrArg Prod.fst h
        have y : i = b := congrArg Prod.snd h
        subst x
        subst y
        refine ⟨le_rfl, fun hm => ?_⟩
        have := hM hm
        simp [up] at this
      · exact ⟨le_of_lt (by simpa [up] using h1), h2⟩
  have hd : Disjoint (univ.image (fun i : Fin n => (i, i))) (up \ M) := by
    rw [disjoint_left]
    intro p hp hq
    rw [mem_image] at hp
    obtain ⟨i, _, rfl⟩ := hp
    simp [up] at hq
  rw [h, card_union_of_disjoint hd, card_image_of_injective, card_univ, Fintype.card_fin,
    Nat.add_assoc, card_sdiff_add_card_eq_card hM, up_card]
  intro x y e
  exact congrArg Prod.fst e

def mv (r c : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  A.map (r.prodCongr c).toEmbedding

lemma mem_mv (r c : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) (a b : Fin n) :
    (a, b) ∈ mv r c A ↔ (r.symm a, c.symm b) ∈ A := by
  unfold mv
  rw [mem_map_equiv]
  rfl

lemma fits_mv (r c : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) :
    (fits (mv r c A)).card = (fits A).card := by
  symm
  refine card_equiv (Equiv.equivCongr r c) (fun σ => ?_)
  simp only [fits, mem_filter, mem_univ, true_and, mem_mv, Equiv.equivCongr_apply_apply,
    Equiv.symm_apply_apply]
  constructor
  · intro h i
    exact h (r.symm i)
  · intro h i
    have := h (r i)
    rwa [Equiv.symm_apply_apply] at this

lemma gn_mv (r c : Equiv.Perm (Fin n)) (A : Finset (Fin n × Fin n)) :
    gn (mv r c A) = gn A := by
  unfold gn
  symm
  refine Fintype.sum_equiv (r.prodCongr c) _ _ (fun e => ?_)
  have : insert ((r.prodCongr c) e) (mv r c A) = mv r c (insert e A) := by
    unfold mv
    rw [map_insert]
    rfl
  rw [this, fits_mv, fits_mv]

lemma sink (A : Finset (Fin n × Fin n)) (σ0 : Equiv.Perm (Fin n)) (h0 : fits A = {σ0})
    (T : Finset (Fin n)) (hT : T.Nonempty)
    (hs : ∀ x ∈ T, ∃ y ∈ T, x ≠ y ∧ (x, σ0 y) ∈ A) : False := by
  have hf : ∀ x, ∃ y, x ∈ T → y ∈ T ∧ x ≠ y ∧ (x, σ0 y) ∈ A := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨y, hy⟩ := hs x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose f hf using hf
  set F := T.powerset.filter (fun P => P.Nonempty ∧ ∀ x ∈ P, f x ∈ P) with hF
  have hTF : T ∈ F := by
    rw [hF, mem_filter]
    exact ⟨mem_powerset.2 (Subset.refl _), hT, fun x hx => (hf x hx).1⟩
  obtain ⟨P, hPF, hmin⟩ := exists_min_image F card ⟨T, hTF⟩
  rw [hF, mem_filter, mem_powerset] at hPF
  obtain ⟨hPT, hPne, hPc⟩ := hPF
  have hsub : P.image f ⊆ P := by
    intro y hy
    rw [mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hPc x hx
  have himg : P.image f ∈ F := by
    rw [hF, mem_filter, mem_powerset]
    refine ⟨Subset.trans hsub hPT, hPne.image f, fun x hx => ?_⟩
    exact mem_image_of_mem f (hsub hx)
  have heq : (P.image f).card = P.card :=
    le_antisymm (card_le_card hsub) (hmin _ himg)
  have hinj : Set.InjOn f ↑P := card_image_iff.1 heq
  set g : Fin n → Fin n := fun x => if x ∈ P then f x else x with hg
  have ginj : Function.Injective g := by
    intro x y h
    simp only [hg] at h
    split_ifs at h with hx hy hy
    · exact hinj (mem_coe.2 hx) (mem_coe.2 hy) h
    · exact absurd (h ▸ hPc x hx) hy
    · exact absurd (h.symm ▸ hPc y hy) hx
    · exact h
  set π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj) with hπ
  have h0' : σ0 ∈ fits A := by rw [h0]; exact mem_singleton_self _
  simp only [fits, mem_filter, mem_univ, true_and] at h0'
  have hmem : π.trans σ0 ∈ fits A := by
    simp only [fits, mem_filter, mem_univ, true_and]
    intro i
    show (i, σ0 (g i)) ∈ A
    simp only [hg]
    split_ifs with hi
    · exact (hf i (hPT hi)).2.2
    · exact h0' i
  rw [h0, mem_singleton] at hmem
  obtain ⟨x, hx⟩ := hPne
  have := Equiv.congr_fun hmem x
  have h2 : g x = x := σ0.injective this
  simp only [hg, if_pos hx] at h2
  exact (hf x (hPT hx)).2.1 h2.symm

lemma normal (A : Finset (Fin n × Fin n)) (h1 : (fits A).card = 1) :
    ∃ r c : Equiv.Perm (Fin n), ∃ M : Finset (Fin n × Fin n), M ⊆ up ∧ mv r c A = bd M := by
  classical
  obtain ⟨σ0, h0⟩ := card_eq_one.1 h1
  have h0' : σ0 ∈ fits A := by rw [h0]; exact mem_singleton_self _
  simp only [fits, mem_filter, mem_univ, true_and] at h0'
  set R : Fin n → Fin n → Prop := fun x y => x ≠ y ∧ (x, σ0 y) ∈ A with hR
  have acyc : ∀ i, ¬ Relation.TransGen R i i := by
    intro i hi
    set T := univ.filter (fun x => Relation.TransGen R i x ∧ Relation.TransGen R x i) with hT
    refine sink A σ0 h0 T ⟨i, by simp [hT, hi]⟩ (fun x hx => ?_)
    simp only [hT, mem_filter, mem_univ, true_and] at hx
    obtain ⟨y, hxy, hyi⟩ := Relation.TransGen.head'_iff.1 hx.2
    have hiy : Relation.TransGen R i y := hx.1.tail hxy
    refine ⟨y, ?_, hxy⟩
    simp only [hT, mem_filter, mem_univ, true_and]
    refine ⟨hiy, ?_⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hyi with h | h
    · rw [← h]; exact hi
    · exact h
  set reach : Fin n → Finset (Fin n) :=
    fun x => univ.filter (fun y => Relation.TransGen R x y) with hreach
  have mono : ∀ x y, R x y → (reach y).card < (reach x).card := by
    intro x y h
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨y, ?_, ?_⟩
      · simp only [hreach, mem_filter, mem_univ, true_and]
        exact Relation.TransGen.single h
      · simp only [hreach, mem_filter, mem_univ, true_and]
        exact acyc y
    · intro z hz
      simp only [hreach, mem_filter, mem_univ, true_and] at hz ⊢
      exact Relation.TransGen.head h hz
  set key : Fin n → ℕ := fun x => n - (reach x).card with hkey
  set s := Tuple.sort key with hs
  have smono := Tuple.monotone_sort key
  set c : Equiv.Perm (Fin n) := s.trans σ0 with hc
  set B := mv s.symm c.symm A with hB
  have memB : ∀ a b, (a, b) ∈ B ↔ (s a, σ0 (s b)) ∈ A := by
    intro a b
    rw [hB, mem_mv]
    rfl
  have diag : ∀ a, (a, a) ∈ B := fun a => (memB a a).2 (h0' (s a))
  have tri : ∀ a b, (a, b) ∈ B → a ≤ b := by
    intro a b h
    by_cases hab : a = b
    · exact le_of_eq hab
    have hr : R (s a) (s b) := ⟨fun e => hab (s.injective e), (memB a b).1 h⟩
    have h2 := mono _ _ hr
    by_contra hcon
    have h3 : key (s b) ≤ key (s a) := smono (le_of_lt (not_le.1 hcon))
    have h4 : (reach (s a)).card ≤ n := le_trans (card_le_univ _) (by simp)
    simp only [hkey] at h3
    omega
  refine ⟨s.symm, c.symm, up.filter (fun p => p ∉ B), filter_subset _ _, ?_⟩
  rw [← hB]
  ext ⟨a, b⟩
  rw [mem_bd, mem_filter]
  constructor
  · intro h
    exact ⟨tri a b h, fun h' => h'.2 h⟩
  · rintro ⟨h1', h2⟩
    rcases eq_or_lt_of_le h1' with h | h
    · rw [h]; exact diag b
    · by_contra hn
      exact h2 ⟨by simpa [up] using h, hn⟩

lemma main (n : ℕ) (hn : 8 ≤ n) :
    (∀ E : Finset (Fin n × Fin n), E.card + 6 = n + n.choose 2 ∧ (fits E).card = 1 →
        gn E ≤ 2^n - n - 18) ∧
      ∃ E : Finset (Fin n × Fin n),
        (E.card + 6 = n + n.choose 2 ∧ (fits E).card = 1) ∧ gn E = 2^n - n - 18 := by
  have value : ∀ M : Finset (Fin n × Fin n), M ⊆ up →
      gn (bd M) + (bad M).card = 2^n - n - 1 := by
    intro M hM
    rw [gn_eq M hM, card_sdiff_add_card_eq_card (bad_sub_big M hM), big_card]
  constructor
  · rintro E ⟨hc, h1⟩
    obtain ⟨r, c, M, hM, he⟩ := normal E h1
    have hEc : (bd M).card = E.card := by rw [← he]; exact card_map _
    have h6 : M.card = 6 := by
      have := bd_card M hM
      omega
    have hg : gn E = gn (bd M) := by rw [← he, gn_mv]
    have := value M hM
    have := bad_lower hn M hM h6
    omega
  · obtain ⟨M, hM, h6, h17⟩ := bad_exists hn
    refine ⟨bd M, ⟨?_, ?_⟩, ?_⟩
    · have := bd_card M hM
      omega
    · rw [fits_bd M hM, card_singleton]
    · have := value M hM
      omega

end PEqualNP.Outside.L_lib_2436_aux

theorem PEqualNP.Outside.L_lib_2436 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ, 8 ≤ n →
  let V := Fin n
  let count := fun A : Finset (V × V) =>
    ((Finset.univ : Finset (Equiv.Perm V)).filter (fun σ => ∀ i, (i, σ i) ∈ A)).card
  let gain := fun A : Finset (V × V) =>
    ∑ e : V × V, (count (insert e A) - count A)
  let admissible := fun E : Finset (V × V) => E.card + 6 = n + n.choose 2 ∧ count E = 1
  (∀ E, admissible E → gain E ≤ 2^n - n - 18) ∧
    ∃ E, admissible E ∧ gain E = 2^n - n - 18) := by
  intro n hn
  have h := PEqualNP.Outside.L_lib_2436_aux.main n hn
  unfold PEqualNP.Outside.L_lib_2436_aux.gn PEqualNP.Outside.L_lib_2436_aux.fits at h
  convert h
