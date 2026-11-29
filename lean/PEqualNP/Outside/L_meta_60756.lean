import PEqualNP.Defs

open scoped BigOperators

namespace PEqualNP.Outside.L_meta_60756

noncomputable section
open Finset
open scoped Classical

def cylinder {v q : Nat} (U : Finset (Fin v)) (p : Fin v → Fin q) :
    Finset (Fin v → Fin q) :=
  univ.filter fun s => ∀ i ∈ U, s i = p i

lemma mem_cylinder {v q : Nat} {U : Finset (Fin v)} {p s : Fin v → Fin q} :
    s ∈ cylinder U p ↔ ∀ i ∈ U, s i = p i := by
  simp [cylinder]

lemma card_cylinder {v q : Nat} (U : Finset (Fin v)) (p : Fin v → Fin q) :
    (cylinder U p).card = q ^ (v - U.card) := by
  let e : ↥(cylinder U p) ≃ (↥(Uᶜ) → Fin q) :=
    { toFun := fun s i => s.val i.val
      invFun := fun w =>
        ⟨fun i => if hi : i ∈ U then p i else w ⟨i, mem_compl.mpr hi⟩,
          mem_cylinder.mpr fun i hi => dif_pos hi⟩
      left_inv := by
        intro s
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ U
        · simpa only [dif_pos hi] using ((mem_cylinder.mp s.property) i hi).symm
        · simp only [dif_neg hi]
      right_inv := by
        intro w
        funext i
        exact dif_neg (mem_compl.mp i.property) }
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, card_compl]
    using Fintype.card_congr e

lemma weighted_image_le {α β : Type*} [DecidableEq β] (A : Finset α)
    (f : α → β) (w : β → Nat) : ∑ y ∈ A.image f, w y ≤ ∑ x ∈ A, w (f x) := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) (fun x => w (f x))]
  apply sum_le_sum
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have hm : x ∈ A.filter (fun i => f i = f x) := mem_filter.mpr ⟨hx, rfl⟩
  exact single_le_sum (f := fun i => w (f i)) (fun _ _ => Nat.zero_le _) hm

lemma forward {v r q m : Nat} (hq : 2 ≤ q)
    (E : Finset (Finset (Fin v))) (hE : ∀ X ∈ E, X.card = r)
    (enc : (Fin v → Fin q) → Finset (Fin m))
    (henc : ∀ X ∈ E, ∀ p : Fin v → Fin q, ∃ B : Finset (Fin m), B.card ≤ q ∧
      ∀ s : Fin v → Fin q, (∀ i ∈ X, s i = p i) ↔ ¬ Disjoint (enc s) B) :
    ∃ D : Finset (Finset (Fin v)),
      (∀ U ∈ D, U.card = r ∨ U.card = r+1) ∧
      (∀ X ∈ E, ∃ U ∈ D, X ⊆ U) ∧ (∑ U ∈ D, q^U.card) ≤ m := by
  let zero : Fin v → Fin q := fun _ => ⟨0, by omega⟩
  let rows (l : Fin m) : Finset (Fin v → Fin q) := univ.filter fun s => l ∈ enc s
  let center (l : Fin m) : Fin v → Fin q :=
    if h : (rows l).Nonempty then h.choose else zero
  let scope (l : Fin m) : Finset (Fin v) :=
    univ.filter fun i => ∀ s ∈ rows l, s i = center l i
  have hcenter (l : Fin m) (h : (rows l).Nonempty) : center l ∈ rows l := by
    simpa only [center, dif_pos h] using h.choose_spec
  have hrows (l : Fin m) : rows l ⊆ cylinder (scope l) (center l) := by
    intro s hs
    apply mem_cylinder.mpr
    intro i hi
    exact (mem_filter.mp hi).2 s hs
  have hscope (l : Fin m) (X : Finset (Fin v)) (p : Fin v → Fin q)
      (hne : (rows l).Nonempty) (h : rows l ⊆ cylinder X p) : X ⊆ scope l := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _, fun s hs => ?_⟩
    exact (mem_cylinder.mp (h hs) i hi).trans
      (mem_cylinder.mp (h (hcenter l hne)) i hi).symm
  let good (l : Fin m) := (rows l).Nonempty ∧ ((scope l).card = r ∨ (scope l).card = r+1)
  let active (s : Fin v → Fin q) : Finset (Fin m) :=
    univ.filter fun l => good l ∧ s ∈ cylinder (scope l) (center l)
  have hcover (s : Fin v → Fin q) (X : Finset (Fin v)) (hX : X ∈ E) :
      ∃ l ∈ active s, X ⊆ scope l := by
    obtain ⟨B, hB, hmatch⟩ := henc X hX s
    have hsub (l : Fin m) (hl : l ∈ B) : rows l ⊆ cylinder X s := by
      intro t ht
      exact mem_cylinder.mpr ((hmatch t).mpr
        (not_disjoint_iff.mpr ⟨l, (mem_filter.mp ht).2, hl⟩))
    have hxcard := hE X hX
    have hmin (l : Fin m) (hl : l ∈ B) (hne : (rows l).Nonempty) :
        r ≤ (scope l).card := by
      rw [← hxcard]
      exact card_le_card (hscope l X s hne (hsub l hl))
    by_cases hex : ∃ l ∈ B, (rows l).Nonempty ∧ (scope l).card = r
    · obtain ⟨l, hl, hne, hc⟩ := hex
      have hs := hscope l X s hne (hsub l hl)
      have heq : X = scope l := eq_of_subset_of_card_le hs (by omega)
      refine ⟨l, mem_filter.mpr ⟨mem_univ _, ⟨hne, Or.inl hc⟩, ?_⟩, hs⟩
      exact mem_cylinder.mpr (fun i hi =>
        (mem_cylinder.mp (hsub l hl (hcenter l hne)) i (heq ▸ hi)).symm)
    obtain ⟨l, hls, hlB⟩ := not_disjoint_iff.mp ((hmatch s).mp (fun _ _ => rfl))
    have hls' : s ∈ rows l := mem_filter.mpr ⟨mem_univ _, hls⟩
    have hlne : (rows l).Nonempty := ⟨s, hls'⟩
    have hlarge (k : Fin m) (hk : k ∈ B) (hne : (rows k).Nonempty) :
        r+1 ≤ (scope k).card := by
      have := hmin k hk hne
      have : (scope k).card ≠ r := fun h => hex ⟨k, hk, hne, h⟩
      omega
    have hsv (k : Fin m) : (scope k).card ≤ v := by
      simpa using card_le_card (subset_univ (scope k))
    have hc : (scope l).card = r+1 := by
      by_contra hne
      have hlbig := hlarge l hlB hlne
      have hlv := hsv l
      let K := q ^ (v - (r+1))
      have hbound (k : Fin m) (hk : k ∈ B) : (rows k).card ≤ K := by
        by_cases hn : (rows k).Nonempty
        · calc
            (rows k).card ≤ (cylinder (scope k) (center k)).card := card_le_card (hrows k)
            _ = q ^ (v - (scope k).card) := card_cylinder _ _
            _ ≤ K := Nat.pow_le_pow_right (by omega) (by have := hlarge k hk hn; omega)
        · simp [not_nonempty_iff_eq_empty.mp hn]
      have hstrict : (rows l).card < K := by
        calc
          (rows l).card ≤ (cylinder (scope l) (center l)).card := card_le_card (hrows l)
          _ = q ^ (v - (scope l).card) := card_cylinder _ _
          _ < K := Nat.pow_lt_pow_right (by omega) (by omega)
      have hu : cylinder X s ⊆ B.biUnion rows := by
        intro t ht
        obtain ⟨k, hkt, hkB⟩ := not_disjoint_iff.mp ((hmatch t).mp (mem_cylinder.mp ht))
        exact mem_biUnion.mpr ⟨k, hkB, mem_filter.mpr ⟨mem_univ _, hkt⟩⟩
      have hpow : q ^ (v-r) = q * K := by
        have he : v-r = (v-(r+1))+1 := by omega
        rw [he, pow_succ, Nat.mul_comm]
      have hcontr : q * K < q * K := calc
        q * K = (cylinder X s).card := by rw [card_cylinder, hxcard, hpow]
        _ ≤ (B.biUnion rows).card := card_le_card hu
        _ ≤ ∑ k ∈ B, (rows k).card := card_biUnion_le
        _ < ∑ _k ∈ B, K := sum_lt_sum hbound ⟨l, hlB, hstrict⟩
        _ = B.card * K := by simp
        _ ≤ q * K := Nat.mul_le_mul_right _ hB
      exact (Nat.lt_irrefl _) hcontr
    exact ⟨l, mem_filter.mpr ⟨mem_univ _, ⟨hlne, Or.inr hc⟩, hrows l hls'⟩,
      hscope l X s hlne (hsub l hlB)⟩
  let cost (s : Fin v → Fin q) := ∑ l ∈ active s, q^(scope l).card
  have havg : ∑ s : Fin v → Fin q, cost s ≤ ∑ _s : Fin v → Fin q, m := by
    have hcalc : ∑ s : Fin v → Fin q, cost s =
        ∑ l : Fin m, ∑ s : Fin v → Fin q,
          if good l ∧ s ∈ cylinder (scope l) (center l) then q^(scope l).card else 0 := by
      simp only [cost, active, sum_filter]
      exact sum_comm (f := fun s l => if good l ∧ s ∈ cylinder (scope l) (center l) then q^(scope l).card else 0)
    rw [hcalc]
    have hsum (l : Fin m) : (∑ s : Fin v → Fin q,
        if good l ∧ s ∈ cylinder (scope l) (center l) then q^(scope l).card else 0) ≤ q^v := by
      by_cases hg : good l
      · simp only [hg, true_and]
        rw [← sum_filter]
        simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, card_cylinder]
        have hle : (scope l).card ≤ v := by
          simpa using card_le_card (subset_univ (scope l))
        change q ^ (v - (scope l).card) * q ^ (scope l).card ≤ q ^ v
        rw [← pow_add, Nat.sub_add_cancel hle]
      · simp [hg]
    calc
      _ ≤ ∑ _l : Fin m, q^v := sum_le_sum (fun l _ => hsum l)
      _ = ∑ _s : Fin v → Fin q, m := by
        simp [Fintype.card_fun, Nat.mul_comm]
  have hn : (univ : Finset (Fin v → Fin q)).Nonempty := ⟨zero, mem_univ _⟩
  obtain ⟨s, _, hs⟩ := exists_le_of_sum_le hn havg
  refine ⟨(active s).image scope, ?_, ?_, (weighted_image_le (active s) scope _).trans hs⟩
  · intro U hU
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hU
    exact (mem_filter.mp hl).2.1.2
  · intro X hX
    obtain ⟨l, hl, hsub⟩ := hcover s X hX
    exact ⟨scope l, mem_image_of_mem _ hl, hsub⟩

lemma backward {v r q m : Nat} (hq : 2 ≤ q)
    (E : Finset (Finset (Fin v))) (hE : ∀ X ∈ E, X.card = r)
    (D : Finset (Finset (Fin v))) (hD : ∀ U ∈ D, U.card = r ∨ U.card = r+1)
    (hcover : ∀ X ∈ E, ∃ U ∈ D, X ⊆ U) (hbudget : (∑ U ∈ D, q^U.card) ≤ m) :
    ∃ enc : (Fin v → Fin q) → Finset (Fin m),
      ∀ X ∈ E, ∀ p : Fin v → Fin q, ∃ B : Finset (Fin m), B.card ≤ q ∧
        ∀ s : Fin v → Fin q, (∀ i ∈ X, s i = p i) ↔ ¬ Disjoint (enc s) B := by
  let L := Σ U : ↥D, ↥U.val → Fin q
  have hL : Fintype.card L ≤ m := by
    change Fintype.card (Σ U : ↥D, ↥U.val → Fin q) ≤ m
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    simpa only [← sum_attach D (fun U => q^U.card), attach_eq_univ] using hbudget
  let code (l : L) := Fin.castLE hL (Fintype.equivFin L l)
  have hinj : Function.Injective code := by
    intro a b h
    apply (Fintype.equivFin L).injective
    apply Fin.ext
    exact congrArg (fun x : Fin m => x.val) h
  let restrict (U : ↥D) (s : Fin v → Fin q) : L := ⟨U, fun i => s i.val⟩
  let enc (s : Fin v → Fin q) := (univ : Finset ↥D).image fun U => code (restrict U s)
  refine ⟨enc, ?_⟩
  intro X hX p
  obtain ⟨U, hU, hsub⟩ := hcover X hX
  let u : ↥D := ⟨U, hU⟩
  let extend (w : ↥(U \ X) → Fin q) : ↥U → Fin q :=
    fun i => if hi : i.val ∈ X then p i.val else w ⟨i.val, mem_sdiff.mpr ⟨i.property, hi⟩⟩
  let B := (univ : Finset (↥(U \ X) → Fin q)).image fun w => code ⟨u, extend w⟩
  refine ⟨B, ?_, ?_⟩
  · have hcard : (U \ X).card ≤ 1 := by
      rw [card_sdiff_of_subset hsub, hE X hX]
      rcases hD U hU with h | h <;> omega
    calc
      B.card ≤ (univ : Finset (↥(U \ X) → Fin q)).card := card_image_le
      _ = q^(U \ X).card := by simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      _ ≤ q := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q) hcard
  · intro s
    rw [not_disjoint_iff]
    constructor
    · intro hs
      let w : ↥(U \ X) → Fin q := fun i => s i.val
      have he : restrict u s = (⟨u, extend w⟩ : L) := by
        apply congrArg (fun f : ↥U → Fin q => (⟨u, f⟩ : L))
        funext i
        by_cases hi : i.val ∈ X
        · simpa only [extend, dif_pos hi] using hs i.val hi
        · simp only [extend, dif_neg hi, w]
      refine ⟨code (restrict u s), mem_image_of_mem _ (mem_univ u), ?_⟩
      exact mem_image.mpr ⟨w, mem_univ _, congrArg code he.symm⟩
    · rintro ⟨l, hls, hlB⟩ i hi
      obtain ⟨a, _, ha⟩ := mem_image.mp hls
      obtain ⟨w, _, hw⟩ := mem_image.mp hlB
      have he : restrict a s = (⟨u, extend w⟩ : L) := hinj (ha.trans hw.symm)
      have hau : a = u := congrArg Sigma.fst he
      subst a
      have he' : (fun j : ↥U => s j.val) = extend w := by
        exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
      simpa only [extend, dif_pos hi] using congrFun he' ⟨i, hsub hi⟩

end

end PEqualNP.Outside.L_meta_60756

theorem PEqualNP.Outside.L_meta_60756 : ∀ v r q : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  1 ≤ r → r ≤ v → 2 ≤ q →
  let I := Fin v
  ∀ (E : Finset (Finset I)), (∀ X ∈ E, X.card = r) → ∀ m : Nat,
    (∃ enc : (I → Fin q) → Finset (Fin m),
      ∀ X ∈ E, ∀ pat : I → Fin q, ∃ bad : Finset (Fin m), bad.card ≤ q ∧
        ∀ s : I → Fin q, (∀ i ∈ X, s i = pat i) ↔ ¬ Disjoint (enc s) bad) ↔
    ∃ D : Finset (Finset I),
      (∀ U ∈ D, U.card = r ∨ U.card = r+1) ∧
      (∀ X ∈ E, ∃ U ∈ D, X ⊆ U) ∧ (∑ U ∈ D, q^U.card) ≤ m := by
  intro v r q _ _ hq I E hE m
  constructor
  · rintro ⟨enc, henc⟩
    exact L_meta_60756.forward hq E hE enc henc
  · rintro ⟨D, hD, hcover, hbudget⟩
    exact L_meta_60756.backward hq E hE D hD hcover hbudget