import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61142_aux

open Classical

section Main

variable (n m : Nat) (E : Fin m → Fin 3 → Fin n)

def extF (r : Fin m) (_ : Fin 3) : Nat := n + r.val

noncomputable def prevF (h : Fin 3) (r : Fin m) : Nat :=
  let J := Finset.univ.filter (fun s : Fin m => s < r ∧ E s h = E r h)
  if hp : J.Nonempty then n + (J.max' hp).val else (E r h).val

noncomputable def linkF (h : Fin 3) (r : Fin m) (right : Bool) (i : Fin 3) : Nat :=
  if i = h then (if right then n + r.val else prevF n m E h r)
  else n + ((h.val + 3 - i.val) % 3) * m + r.val

noncomputable def BF : Finset (Fin 3 → Nat) :=
  Finset.univ.image (extF n m) ∪ Finset.univ.biUnion
    (fun h => Finset.univ.biUnion (fun r => {linkF n m E h r false, linkF n m E h r true}))

noncomputable def oldF (x : Fin 3 → Finset (Fin n)) (S : Finset (Fin m)) : Prop :=
  ∀ i j, (S.filter (fun s => E s i = j)).card = if j ∈ x i then 1 else 0

def activeF (x : Fin 3 → Finset (Fin n)) (i : Fin 3) (j : Nat) : Prop :=
  (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n + 3 * m)

noncomputable def exactOnF (x : Fin 3 → Finset (Fin n)) (W : Finset (Fin 3 → Nat)) : Prop :=
  ∀ i j, (W.filter (fun t => t i = j)).card = if activeF n m x i j then 1 else 0

noncomputable def liftF (S : Finset (Fin m)) : Finset (Fin 3 → Nat) :=
  S.image (extF n m) ∪ Finset.univ.biUnion
    (fun h => Finset.univ.image (fun r => linkF n m E h r
      (decide (¬∃ s ∈ S, r ≤ s ∧ E s h = E r h))))

private lemma prev_lt (h : Fin 3) (r : Fin m) : prevF n m E h r < n + r.val := by
  unfold prevF
  dsimp only
  split_ifs with hp
  · have hm := Finset.max'_mem _ hp
    rw [Finset.mem_filter] at hm
    have hlt : (Finset.max' _ hp).val < r.val := hm.2.1
    omega
  · have hlt := (E r h).isLt
    omega

private lemma link_at_h_lt (h : Fin 3) (r : Fin m) (b : Bool) :
    linkF n m E h r b h < n + m := by
  unfold linkF
  rw [if_pos rfl]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    have h1 := prev_lt n m E h r
    have h2 := r.isLt
    omega
  · simp only [ite_true]
    have h2 := r.isLt
    omega

private lemma mod3_pos_le {h i : Fin 3} (hne : i ≠ h) :
    1 ≤ (h.val + 3 - i.val) % 3 ∧ (h.val + 3 - i.val) % 3 ≤ 2 := by
  fin_cases h <;> fin_cases i <;> simp_all

private lemma link_ne_h_bounds (h i : Fin 3) (r : Fin m) (b : Bool) (hne : i ≠ h) :
    n + m ≤ linkF n m E h r b i ∧ linkF n m E h r b i < n + 3 * m := by
  unfold linkF
  rw [if_neg hne]
  have ⟨h1, h2⟩ := mod3_pos_le hne
  have hr := r.isLt
  have h1m : 1 * m ≤ ((h.val + 3 - i.val) % 3) * m := Nat.mul_le_mul_right m h1
  have h2m : ((h.val + 3 - i.val) % 3) * m ≤ 2 * m := Nat.mul_le_mul_right m h2
  omega

private lemma other_fin3 (h : Fin 3) : ∃ i : Fin 3, i ≠ h := by
  fin_cases h
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

private lemma ext_ne_link (r1 r2 : Fin m) (h : Fin 3) (b : Bool) :
    extF n m r1 ≠ linkF n m E h r2 b := by
  intro heq
  obtain ⟨i, hi⟩ := other_fin3 h
  have hval := congrFun heq i
  have h1 : extF n m r1 i < n + m := by
    unfold extF
    have := r1.isLt
    omega
  have h2 := (link_ne_h_bounds n m E h i r2 b hi).1
  omega

private lemma ext_inj : Function.Injective (extF n m) := by
  intro r1 r2 heq
  have hval := congrFun heq 0
  unfold extF at hval
  exact Fin.ext (by omega)

private lemma link_inj {h1 h2 : Fin 3} {r1 r2 : Fin m} {b1 b2 : Bool}
    (heq : linkF n m E h1 r1 b1 = linkF n m E h2 r2 b2) :
    h1 = h2 ∧ r1 = r2 ∧ b1 = b2 := by
  have hh : h1 = h2 := by
    by_contra hne
    have hval := congrFun heq h1
    have hlt := link_at_h_lt n m E h1 r1 b1
    have hge := (link_ne_h_bounds n m E h2 h1 r2 b2 hne).1
    omega
  subst hh
  have hr : r1 = r2 := by
    obtain ⟨i, hi⟩ := other_fin3 h1
    have hval := congrFun heq i
    unfold linkF at hval
    rw [if_neg hi, if_neg hi] at hval
    exact Fin.ext (by omega)
  subst hr
  have hb : b1 = b2 := by
    have hval := congrFun heq h1
    unfold linkF at hval
    rw [if_pos rfl, if_pos rfl] at hval
    cases b1 <;> cases b2
    · rfl
    · have hlt := prev_lt n m E h1 r1
      simp only [Bool.false_eq_true, ite_false, ite_true] at hval
      omega
    · have hlt := prev_lt n m E h1 r1
      simp only [Bool.false_eq_true, ite_false, ite_true] at hval
      omega
    · rfl
  exact ⟨rfl, rfl, hb⟩

private lemma prev_lt_n_iff (h : Fin 3) (r : Fin m) :
    prevF n m E h r < n ↔ ∀ s : Fin m, s < r → E s h ≠ E r h := by
  unfold prevF
  dsimp only
  split_ifs with hp
  · constructor
    · intro hlt; omega
    · intro hall
      obtain ⟨s, hs⟩ := hp
      rw [Finset.mem_filter] at hs
      exact False.elim (hall s hs.2.1 hs.2.2)
  · constructor
    · intro _ s hlt heq
      apply hp
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt, heq⟩⟩
    · intro _
      exact (E r h).isLt

private lemma prev_eq_lt_n_iff (h : Fin 3) (r : Fin m) {j : Nat} (hj : j < n) :
    prevF n m E h r = j ↔ (E r h).val = j ∧ ∀ s : Fin m, s < r → E s h ≠ E r h := by
  constructor
  · intro heq
    have hlt : prevF n m E h r < n := by omega
    have hall := (prev_lt_n_iff n m E h r).mp hlt
    unfold prevF at heq
    dsimp only at heq
    split_ifs at heq with hp
    · omega
    · exact ⟨heq, hall⟩
  · rintro ⟨he, hall⟩
    have hne : ¬ (Finset.univ.filter (fun s : Fin m => s < r ∧ E s h = E r h)).Nonempty := by
      rintro ⟨s, hs⟩
      rw [Finset.mem_filter] at hs
      exact hall s hs.2.1 hs.2.2
    unfold prevF
    dsimp only
    rw [dif_neg hne]
    exact he

private lemma prev_eq_n_plus_iff (h : Fin 3) (r s : Fin m) :
    prevF n m E h r = n + s.val ↔
      s < r ∧ E s h = E r h ∧ ∀ u : Fin m, s < u → u < r → E u h ≠ E s h := by
  unfold prevF
  dsimp only
  split_ifs with hp
  · constructor
    · intro heq
      have hs : Finset.max' _ hp = s := Fin.ext (by omega)
      have hmem := Finset.max'_mem _ hp
      rw [hs, Finset.mem_filter] at hmem
      refine ⟨hmem.2.1, hmem.2.2, ?_⟩
      intro u hsu hur hueq
      have hu_mem : u ∈ Finset.univ.filter (fun x : Fin m => x < r ∧ E x h = E r h) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hur, hueq.trans hmem.2.2⟩
      have hle := Finset.le_max' _ u hu_mem
      rw [hs] at hle
      exact not_lt_of_ge hle hsu
    · rintro ⟨hsr, hse, hbet⟩
      have hs_mem : s ∈ Finset.univ.filter (fun x : Fin m => x < r ∧ E x h = E r h) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsr, hse⟩
      have hle : s ≤ Finset.max' _ hp := Finset.le_max' _ s hs_mem
      have hge : Finset.max' _ hp ≤ s := by
        by_contra hlt
        push_neg at hlt
        have hm := Finset.max'_mem _ hp
        rw [Finset.mem_filter] at hm
        exact hbet _ hlt hm.2.1 (hm.2.2.trans hse.symm)
      have heq : Finset.max' _ hp = s := le_antisymm hge hle
      rw [heq]
  · constructor
    · intro heq
      have hlt := (E r h).isLt
      omega
    · rintro ⟨hsr, hse, _⟩
      exact False.elim (hp ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsr, hse⟩⟩)

private lemma prev_unique_lt_n (h : Fin 3) {r1 r2 : Fin m} {j : Nat} (hj : j < n)
    (h1 : prevF n m E h r1 = j) (h2 : prevF n m E h r2 = j) : r1 = r2 := by
  have ⟨e1, m1⟩ := (prev_eq_lt_n_iff n m E h r1 hj).mp h1
  have ⟨e2, m2⟩ := (prev_eq_lt_n_iff n m E h r2 hj).mp h2
  have heq : E r1 h = E r2 h := Fin.ext (e1.trans e2.symm)
  rcases lt_trichotomy r1 r2 with hlt | rfl | hgt
  · exact False.elim (m2 r1 hlt heq)
  · rfl
  · exact False.elim (m1 r2 hgt heq.symm)

private lemma prev_unique_succ (h : Fin 3) {r1 r2 s : Fin m}
    (h1 : prevF n m E h r1 = n + s.val) (h2 : prevF n m E h r2 = n + s.val) : r1 = r2 := by
  have ⟨s1, e1, b1⟩ := (prev_eq_n_plus_iff n m E h r1 s).mp h1
  have ⟨s2, e2, b2⟩ := (prev_eq_n_plus_iff n m E h r2 s).mp h2
  rcases lt_trichotomy r1 r2 with hlt | rfl | hgt
  · exact False.elim (b2 r1 s1 hlt e1.symm)
  · rfl
  · exact False.elim (b1 r2 s2 hgt e2.symm)

private lemma mem_BF_iff (t : Fin 3 → Nat) :
    t ∈ BF n m E ↔ (∃ r : Fin m, t = extF n m r) ∨
      (∃ (h : Fin 3) (r : Fin m) (b : Bool), t = linkF n m E h r b) := by
  unfold BF
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨r, rfl⟩ | ⟨h, r, rfl | rfl⟩)
    · exact Or.inl ⟨r, rfl⟩
    · exact Or.inr ⟨h, r, false, rfl⟩
    · exact Or.inr ⟨h, r, true, rfl⟩
  · rintro (⟨r, rfl⟩ | ⟨h, r, b, rfl⟩)
    · exact Or.inl ⟨r, rfl⟩
    · cases b
      · exact Or.inr ⟨h, r, Or.inl rfl⟩
      · exact Or.inr ⟨h, r, Or.inr rfl⟩

private lemma BF_card : (BF n m E).card = 7 * m := by
  let A : Finset (Fin 3 → Nat) := Finset.univ.image (extF n m)
  let L : Finset (Fin 3 → Nat) :=
    Finset.univ.image (fun p : Fin 3 × Fin m × Bool => linkF n m E p.1 p.2.1 p.2.2)
  have hB : BF n m E = A ∪ L := by
    ext t
    rw [mem_BF_iff, Finset.mem_union]
    simp only [A, L, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro (⟨r, rfl⟩ | ⟨h, r, b, rfl⟩)
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr ⟨h, r, b, rfl⟩
    · rintro (⟨r, rfl⟩ | ⟨h, r, b, rfl⟩)
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr ⟨h, r, b, rfl⟩
  have hdisj : Disjoint A L := by
    rw [Finset.disjoint_left]
    intro t htA htL
    simp only [A, L, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at htA htL
    obtain ⟨r1, rfl⟩ := htA
    obtain ⟨h, r2, b, heq⟩ := htL
    exact ext_ne_link n m E r1 r2 h b heq.symm
  have hA : A.card = m := by
    rw [Finset.card_image_of_injective _ (ext_inj n m), Finset.card_univ, Fintype.card_fin]
  have hLinj : Function.Injective (fun p : Fin 3 × Fin m × Bool => linkF n m E p.1 p.2.1 p.2.2) := by
    rintro ⟨h1, r1, b1⟩ ⟨h2, r2, b2⟩ heq
    obtain ⟨rfl, rfl, rfl⟩ := link_inj n m E heq
    rfl
  have hL : L.card = 6 * m := by
    rw [Finset.card_image_of_injective _ hLinj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    omega
  rw [hB, Finset.card_union_of_disjoint hdisj, hA, hL]
  omega

private lemma BF_bound (t : Fin 3 → Nat) (ht : t ∈ BF n m E) (i : Fin 3) : t i < n + 3 * m := by
  rcases (mem_BF_iff n m E t).mp ht with ⟨r, rfl⟩ | ⟨h, r, b, rfl⟩
  · unfold extF; have := r.isLt; omega
  · by_cases hi : i = h
    · subst hi; have := link_at_h_lt n m E i r b; omega
    · exact (link_ne_h_bounds n m E h i r b hi).2

private lemma mod3_unique_h (i : Fin 3) {c : Nat} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    ∃ h : Fin 3, h ≠ i ∧ (h.val + 3 - i.val) % 3 = c ∧
      ∀ h' : Fin 3, h' ≠ i → (h'.val + 3 - i.val) % 3 = c → h' = h := by
  have hc : c = 1 ∨ c = 2 := by omega
  rcases hc with rfl | rfl
  · fin_cases i
    · exact ⟨1, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩
    · exact ⟨2, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩
    · exact ⟨0, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩
  · fin_cases i
    · exact ⟨2, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩
    · exact ⟨0, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩
    · exact ⟨1, by decide, by decide, fun h' _ hh => by fin_cases h' <;> simp_all⟩

private lemma BF_filter_lt_n {i : Fin 3} {j : Nat} (hj : j < n) (t : Fin 3 → Nat) :
    t ∈ (BF n m E).filter (fun t => t i = j) ↔
      ∃ r : Fin m, prevF n m E i r = j ∧ t = linkF n m E i r false := by
  rw [Finset.mem_filter, mem_BF_iff]
  constructor
  · rintro ⟨⟨r, rfl⟩ | ⟨h, r, b, rfl⟩, hti⟩
    · unfold extF at hti; omega
    · by_cases hh : i = h
      · subst hh
        cases b
        · unfold linkF at hti; rw [if_pos rfl] at hti
          exact ⟨r, hti, rfl⟩
        · unfold linkF at hti; rw [if_pos rfl] at hti; simp at hti; omega
      · have := (link_ne_h_bounds n m E h i r b hh).1; omega
  · rintro ⟨r, hp, rfl⟩
    refine ⟨Or.inr ⟨i, r, false, rfl⟩, ?_⟩
    unfold linkF; rw [if_pos rfl]; exact hp

private lemma BF_filter_mid {i : Fin 3} (r : Fin m) (t : Fin 3 → Nat) :
    t ∈ (BF n m E).filter (fun t => t i = n + r.val) ↔
      t = extF n m r ∨ t = linkF n m E i r true ∨
        ∃ r' : Fin m, prevF n m E i r' = n + r.val ∧ t = linkF n m E i r' false := by
  rw [Finset.mem_filter, mem_BF_iff]
  constructor
  · rintro ⟨⟨r1, rfl⟩ | ⟨h, r1, b, rfl⟩, hti⟩
    · unfold extF at hti
      exact Or.inl (congrArg (extF n m) (Fin.ext (by omega)))
    · by_cases hh : i = h
      · subst hh
        unfold linkF at hti; rw [if_pos rfl] at hti
        cases b
        · simp only [Bool.false_eq_true, ite_false] at hti
          exact Or.inr (Or.inr ⟨r1, hti, rfl⟩)
        · simp only [ite_true] at hti
          exact Or.inr (Or.inl (congrArg (fun x => linkF n m E i x true) (Fin.ext (by omega))))
      · have hge := (link_ne_h_bounds n m E h i r1 b hh).1
        have hr := r.isLt
        omega
  · rintro (rfl | rfl | ⟨r', hp, rfl⟩)
    · exact ⟨Or.inl ⟨r, rfl⟩, rfl⟩
    · exact ⟨Or.inr ⟨i, r, true, rfl⟩, by unfold linkF; rw [if_pos rfl]; rfl⟩
    · exact ⟨Or.inr ⟨i, r', false, rfl⟩, by unfold linkF; rw [if_pos rfl]; exact hp⟩

private lemma BF_filter_high {i : Fin 3} {j : Nat} (hj1 : n + m ≤ j) (hj2 : j < n + 3 * m) :
    ∃ (h : Fin 3) (r : Fin m), h ≠ i ∧
      ∀ t : Fin 3 → Nat, t ∈ (BF n m E).filter (fun t => t i = j) ↔
        t = linkF n m E h r false ∨ t = linkF n m E h r true := by
  have hm_pos : 0 < m := by omega
  let q := (j - n) / m
  let rem := (j - n) % m
  have hq1 : 1 ≤ q := by
    dsimp [q]; exact (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
  have hq2 : q ≤ 2 := by
    dsimp [q]
    have : (j - n) / m < 3 := (Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega)
    omega
  have hrem : rem < m := Nat.mod_lt (j - n) hm_pos
  have hdiv : q * m + rem = j - n := by
    dsimp [q, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod (j - n) m
  obtain ⟨h, hne, hmod, huniq⟩ := mod3_unique_h i hq1 hq2
  let r : Fin m := ⟨rem, hrem⟩
  refine ⟨h, r, hne, ?_⟩
  intro t
  rw [Finset.mem_filter, mem_BF_iff]
  constructor
  · rintro ⟨⟨r1, rfl⟩ | ⟨h1, r1, b, rfl⟩, hti⟩
    · unfold extF at hti; have := r1.isLt; omega
    · by_cases hi : i = h1
      · subst hi; have := link_at_h_lt n m E i r1 b; omega
      · unfold linkF at hti; rw [if_neg hi] at hti
        have ⟨hc1, hc2⟩ := mod3_pos_le hi
        have hr1 := r1.isLt
        have hqeq : (h1.val + 3 - i.val) % 3 = q := by
          have : ((h1.val + 3 - i.val) % 3) * m + r1.val = q * m + rem := by omega
          by_contra hneq
          rcases lt_or_gt_of_ne hneq with hlt | hgt
          · have : ((h1.val + 3 - i.val) % 3 + 1) * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · have : (q + 1) * m ≤ ((h1.val + 3 - i.val) % 3) * m := Nat.mul_le_mul_right m (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hh1 : h1 = h := huniq h1 (Ne.symm hi) hqeq
        subst hh1
        have hreq : r1 = r := Fin.ext (by dsimp [r]; rw [hqeq] at hti; omega)
        subst hreq
        cases b
        · exact Or.inl rfl
        · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inr ⟨h, r, false, rfl⟩, ?_⟩
      unfold linkF; rw [if_neg (Ne.symm hne), hmod]; dsimp [r]; omega
    · refine ⟨Or.inr ⟨h, r, true, rfl⟩, ?_⟩
      unfold linkF; rw [if_neg (Ne.symm hne), hmod]; dsimp [r]; omega

private lemma BF_deg (i : Fin 3) (j : Nat) :
    ((BF n m E).filter (fun t => t i = j)).card ≤ if j < n then 1 else 3 := by
  by_cases hj : j < n
  · rw [if_pos hj]
    rw [Finset.card_le_one]
    intro t1 ht1 t2 ht2
    obtain ⟨r1, hp1, rfl⟩ := (BF_filter_lt_n n m E hj t1).mp ht1
    obtain ⟨r2, hp2, rfl⟩ := (BF_filter_lt_n n m E hj t2).mp ht2
    rw [prev_unique_lt_n n m E i hj hp1 hp2]
  · rw [if_neg hj]
    by_cases hj1 : j < n + m
    · let r : Fin m := ⟨j - n, by omega⟩
      have hjr : j = n + r.val := by dsimp [r]; omega
      rw [hjr]
      by_cases hex : ∃ r' : Fin m, prevF n m E i r' = n + r.val
      · obtain ⟨r', hp'⟩ := hex
        have hsub : (BF n m E).filter (fun t => t i = n + r.val) ⊆
            {extF n m r, linkF n m E i r true, linkF n m E i r' false} := by
          intro t ht
          rcases (BF_filter_mid n m E r t).mp ht with rfl | rfl | ⟨r2, hp2, rfl⟩
          · simp
          · simp
          · rw [prev_unique_succ n m E i hp2 hp']; simp
        calc ((BF n m E).filter (fun t => t i = n + r.val)).card
            ≤ ({extF n m r, linkF n m E i r true, linkF n m E i r' false} : Finset _).card :=
              Finset.card_le_card hsub
          _ ≤ 3 := by
              calc ({extF n m r, linkF n m E i r true, linkF n m E i r' false} : Finset _).card
                  ≤ ({linkF n m E i r true, linkF n m E i r' false} : Finset _).card + 1 := Finset.card_insert_le _ _
                _ ≤ ({linkF n m E i r' false} : Finset _).card + 1 + 1 := by
                    have := Finset.card_insert_le (linkF n m E i r true) {linkF n m E i r' false}; omega
                _ = 3 := by simp
      · have hsub : (BF n m E).filter (fun t => t i = n + r.val) ⊆
            {extF n m r, linkF n m E i r true} := by
          intro t ht
          rcases (BF_filter_mid n m E r t).mp ht with rfl | rfl | ⟨r2, hp2, rfl⟩
          · simp
          · simp
          · exact False.elim (hex ⟨r2, hp2⟩)
        calc ((BF n m E).filter (fun t => t i = n + r.val)).card
            ≤ ({extF n m r, linkF n m E i r true} : Finset _).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
          _ ≤ 3 := by omega
    · by_cases hj2 : j < n + 3 * m
      · obtain ⟨h, r, _, hiff⟩ := BF_filter_high n m E (by omega) hj2
        have hsub : (BF n m E).filter (fun t => t i = j) ⊆
            {linkF n m E h r false, linkF n m E h r true} := by
          intro t ht
          rcases (hiff t).mp ht with rfl | rfl <;> simp
        calc ((BF n m E).filter (fun t => t i = j)).card
            ≤ ({linkF n m E h r false, linkF n m E h r true} : Finset _).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
          _ ≤ 3 := by omega
      · have hempty : (BF n m E).filter (fun t => t i = j) = ∅ := by
          ext t
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro ht hti
          have := BF_bound n m E t ht i
          omega
        rw [hempty, Finset.card_empty]; omega

private lemma lift_subset_and_ext (S : Finset (Fin m)) :
    liftF n m E S ⊆ BF n m E ∧ ∀ r : Fin m, extF n m r ∈ liftF n m E S ↔ r ∈ S := by
  constructor
  · intro t ht
    rw [mem_BF_iff]
    unfold liftF at ht
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨r, _, rfl⟩ | ⟨h, r, rfl⟩
    · exact Or.inl ⟨r, rfl⟩
    · exact Or.inr ⟨h, r, _, rfl⟩
  · intro r
    unfold liftF
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨r1, hr1, heq⟩ | ⟨h, r1, heq⟩)
      · rw [← ext_inj n m heq]; exact hr1
      · exact False.elim (ext_ne_link n m E r r1 h _ heq.symm)
    · intro hr
      exact Or.inl ⟨r, hr, rfl⟩

private lemma mem_lift_link_iff (S : Finset (Fin m)) (h : Fin 3) (r : Fin m) (b : Bool) :
    linkF n m E h r b ∈ liftF n m E S ↔ b = decide (¬∃ s ∈ S, r ≤ s ∧ E s h = E r h) := by
  unfold liftF
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨r1, _, heq⟩ | ⟨h1, r1, heq⟩)
    · exact False.elim (ext_ne_link n m E r1 r h b heq)
    · obtain ⟨rfl, rfl, hb⟩ := link_inj n m E heq
      exact hb.symm
  · intro hb
    subst hb
    exact Or.inr ⟨h, r, rfl⟩

private lemma lift_card (S : Finset (Fin m)) : (liftF n m E S).card = 3 * m + S.card := by
  let A : Finset (Fin 3 → Nat) := S.image (extF n m)
  let L : Finset (Fin 3 → Nat) :=
    Finset.univ.image (fun p : Fin 3 × Fin m =>
      linkF n m E p.1 p.2 (decide (¬∃ s ∈ S, p.2 ≤ s ∧ E s p.1 = E p.2 p.1)))
  have hEq : liftF n m E S = A ∪ L := by
    ext t
    unfold liftF
    simp only [A, L, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Prod.exists]
  have hdisj : Disjoint A L := by
    rw [Finset.disjoint_left]
    intro t htA htL
    simp only [A, L, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at htA htL
    obtain ⟨r1, _, rfl⟩ := htA
    obtain ⟨h, r2, heq⟩ := htL
    exact ext_ne_link n m E r1 r2 h _ heq.symm
  have hA : A.card = S.card := Finset.card_image_of_injective _ (ext_inj n m)
  have hLinj : Function.Injective (fun p : Fin 3 × Fin m =>
      linkF n m E p.1 p.2 (decide (¬∃ s ∈ S, p.2 ≤ s ∧ E s p.1 = E p.2 p.1))) := by
    rintro ⟨h1, r1⟩ ⟨h2, r2⟩ heq
    obtain ⟨rfl, rfl, _⟩ := link_inj n m E heq
    rfl
  have hL : L.card = 3 * m := by
    rw [Finset.card_image_of_injective _ hLinj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hEq, Finset.card_union_of_disjoint hdisj, hA, hL]
  omega

private lemma exists_min_index (h : Fin 3) (a : Fin n) (hex : ∃ s : Fin m, E s h = a) :
    ∃ r0 : Fin m, prevF n m E h r0 = a.val ∧ ∀ s : Fin m, E s h = a → r0 ≤ s := by
  let K := Finset.univ.filter (fun s : Fin m => E s h = a)
  have hK : K.Nonempty := by
    obtain ⟨s, hs⟩ := hex
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  let r0 := K.min' hK
  have hr0_mem : E r0 h = a := (Finset.mem_filter.mp (Finset.min'_mem K hK)).2
  have hr0_min : ∀ s : Fin m, E s h = a → r0 ≤ s := by
    intro s hs
    exact Finset.min'_le K s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
  refine ⟨r0, ?_, hr0_min⟩
  rw [prev_eq_lt_n_iff n m E h r0 a.isLt]
  refine ⟨by rw [hr0_mem], ?_⟩
  intro s hlt heq
  have := hr0_min s (heq.trans hr0_mem)
  exact not_lt_of_ge this hlt

private lemma exists_succ_index (h : Fin 3) (r : Fin m)
    (hex : ∃ s : Fin m, r < s ∧ E s h = E r h) :
    ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧
      ∀ s : Fin m, r < s ∧ E s h = E r h ↔ r' ≤ s ∧ E s h = E r' h := by
  let K := Finset.univ.filter (fun s : Fin m => r < s ∧ E s h = E r h)
  have hK : K.Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := hex
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs1, hs2⟩⟩
  let r' := K.min' hK
  have hm := Finset.mem_filter.mp (Finset.min'_mem K hK)
  have hr'1 : r < r' := hm.2.1
  have hr'2 : E r' h = E r h := hm.2.2
  refine ⟨r', ?_, ?_⟩
  · rw [prev_eq_n_plus_iff]
    refine ⟨hr'1, hr'2.symm, ?_⟩
    intro u hru hur' hueq
    have hu : u ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hru, hueq⟩
    exact not_lt_of_ge (Finset.min'_le K u hu) hur'
  · intro s
    constructor
    · rintro ⟨hrs, hse⟩
      refine ⟨Finset.min'_le K s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hrs, hse⟩),
        hse.trans hr'2.symm⟩
    · rintro ⟨hr's, hse⟩
      exact ⟨lt_of_lt_of_le hr'1 hr's, hse.trans hr'2⟩

private lemma old_implies_exactOn (x : Fin 3 → Finset (Fin n)) (S : Finset (Fin m))
    (hold : oldF n m E x S) : exactOnF n m x (liftF n m E S) := by
  have hsub := (lift_subset_and_ext n m E S).1
  intro i j
  by_cases hj : j < n
  · have hact : activeF n m x i j ↔ ∃ a ∈ x i, a.val = j := by
      unfold activeF
      constructor
      · rintro (h | ⟨hge, _⟩)
        · exact h
        · omega
      · exact Or.inl
    by_cases ha : ∃ a ∈ x i, a.val = j
    · rw [if_pos (hact.mpr ha)]
      obtain ⟨a, hax, rfl⟩ := ha
      have hcard := hold i a
      rw [if_pos hax] at hcard
      obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun s => E s i = a)).card)
      rw [Finset.mem_filter] at hs0
      obtain ⟨r0, hprev0, hmin0⟩ := exists_min_index n m E i a ⟨s0, hs0.2⟩
      have hEr0 : E r0 i = a := Fin.ext ((prev_eq_lt_n_iff n m E i r0 a.isLt).mp hprev0).1
      have hfilt : (liftF n m E S).filter (fun t => t i = a.val) = {linkF n m E i r0 false} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨htL, hti⟩
          have htB : t ∈ (BF n m E).filter (fun t => t i = a.val) :=
            Finset.mem_filter.mpr ⟨hsub htL, hti⟩
          obtain ⟨r1, hprev1, rfl⟩ := (BF_filter_lt_n n m E a.isLt t).mp htB
          rw [prev_unique_lt_n n m E i a.isLt hprev1 hprev0]
        · rintro rfl
          refine ⟨?_, ?_⟩
          · rw [mem_lift_link_iff]
            have : ∃ s ∈ S, r0 ≤ s ∧ E s i = E r0 i :=
              ⟨s0, hs0.1, hmin0 s0 hs0.2, hs0.2.trans hEr0.symm⟩
            simp [this]
          · unfold linkF; rw [if_pos rfl]; exact hprev0
      rw [hfilt, Finset.card_singleton]
    · rw [if_neg (by rwa [hact])]
      have hempty : (liftF n m E S).filter (fun t => t i = j) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro htL hti
        have htB : t ∈ (BF n m E).filter (fun t => t i = j) :=
          Finset.mem_filter.mpr ⟨hsub htL, hti⟩
        obtain ⟨r1, hprev1, rfl⟩ := (BF_filter_lt_n n m E hj t).mp htB
        have hEr1 := ((prev_eq_lt_n_iff n m E i r1 hj).mp hprev1).1
        have hmemL := (mem_lift_link_iff n m E S i r1 false).mp htL
        rw [eq_comm, decide_eq_false_iff_not, not_not] at hmemL
        obtain ⟨s, hsS, _, hsE⟩ := hmemL
        have hcard := hold i (E r1 i)
        have hnotx : E r1 i ∉ x i := fun hmem => ha ⟨E r1 i, hmem, hEr1⟩
        rw [if_neg hnotx] at hcard
        have hs_in : s ∈ S.filter (fun s => E s i = E r1 i) := Finset.mem_filter.mpr ⟨hsS, hsE⟩
        have hpos := Finset.card_pos.mpr ⟨s, hs_in⟩
        omega
      rw [hempty, Finset.card_empty]
  · by_cases hj1 : j < n + m
    · have hact : activeF n m x i j := Or.inr ⟨by omega, by omega⟩
      rw [if_pos hact]
      let r : Fin m := ⟨j - n, by omega⟩
      have hjr : j = n + r.val := by dsimp [r]; omega
      rw [hjr]
      have hAtMostOne : ∀ s1 ∈ S, ∀ s2 ∈ S, E s1 i = E r i → E s2 i = E r i → s1 = s2 := by
        intro s1 hs1 s2 hs2 e1 e2
        have hcard := hold i (E r i)
        have hle1 : (S.filter (fun s => E s i = E r i)).card ≤ 1 := by
          split_ifs at hcard <;> omega
        exact Finset.card_le_one.mp hle1 s1 (Finset.mem_filter.mpr ⟨hs1, e1⟩)
          s2 (Finset.mem_filter.mpr ⟨hs2, e2⟩)
      by_cases hrS : r ∈ S
      · have hfilt : (liftF n m E S).filter (fun t => t i = n + r.val) = {extF n m r} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨htL, hti⟩
            have htB : t ∈ (BF n m E).filter (fun t => t i = n + r.val) :=
              Finset.mem_filter.mpr ⟨hsub htL, hti⟩
            rcases (BF_filter_mid n m E r t).mp htB with rfl | rfl | ⟨r', hp', rfl⟩
            · rfl
            · rw [mem_lift_link_iff, eq_comm, decide_eq_true_eq] at htL
              exact False.elim (htL ⟨r, hrS, le_rfl, rfl⟩)
            · rw [mem_lift_link_iff, eq_comm, decide_eq_false_iff_not, not_not] at htL
              obtain ⟨s, hsS, hr's, hsE⟩ := htL
              have ⟨hrr', hEr'⟩ := (prev_eq_n_plus_iff n m E i r' r).mp hp'
              have heq := hAtMostOne s hsS r hrS (hsE.trans hEr'.1.symm) rfl
              subst heq
              exact False.elim (not_lt_of_ge hr's hrr')
          · rintro rfl
            exact ⟨(lift_subset_and_ext n m E S).2 r |>.mpr hrS, rfl⟩
        rw [hfilt, Finset.card_singleton]
      · by_cases hgt : ∃ s ∈ S, r < s ∧ E s i = E r i
        · obtain ⟨s0, hs0S, hrs0, hs0E⟩ := hgt
          obtain ⟨r', hp', hsucc⟩ := exists_succ_index n m E i r ⟨s0, hrs0, hs0E⟩
          have hfilt : (liftF n m E S).filter (fun t => t i = n + r.val) = {linkF n m E i r' false} := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨htL, hti⟩
              have htB : t ∈ (BF n m E).filter (fun t => t i = n + r.val) :=
                Finset.mem_filter.mpr ⟨hsub htL, hti⟩
              rcases (BF_filter_mid n m E r t).mp htB with rfl | rfl | ⟨r2, hp2, rfl⟩
              · exact False.elim (hrS ((lift_subset_and_ext n m E S).2 r |>.mp htL))
              · rw [mem_lift_link_iff, eq_comm, decide_eq_true_eq] at htL
                exact False.elim (htL ⟨s0, hs0S, le_of_lt hrs0, hs0E⟩)
              · rw [prev_unique_succ n m E i hp2 hp']
            · rintro rfl
              refine ⟨?_, ?_⟩
              · rw [mem_lift_link_iff]
                have hex' : ∃ s ∈ S, r' ≤ s ∧ E s i = E r' i :=
                  ⟨s0, hs0S, (hsucc s0).mp ⟨hrs0, hs0E⟩⟩
                simp [hex']
              · unfold linkF; rw [if_pos rfl]; exact hp'
          rw [hfilt, Finset.card_singleton]
        · have hno : ¬∃ s ∈ S, r ≤ s ∧ E s i = E r i := by
            rintro ⟨s, hsS, hrs, hsE⟩
            rcases eq_or_lt_of_le hrs with rfl | hlt
            · exact hrS hsS
            · exact hgt ⟨s, hsS, hlt, hsE⟩
          have hfilt : (liftF n m E S).filter (fun t => t i = n + r.val) = {linkF n m E i r true} := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨htL, hti⟩
              have htB : t ∈ (BF n m E).filter (fun t => t i = n + r.val) :=
                Finset.mem_filter.mpr ⟨hsub htL, hti⟩
              rcases (BF_filter_mid n m E r t).mp htB with rfl | rfl | ⟨r2, hp2, rfl⟩
              · exact False.elim (hrS ((lift_subset_and_ext n m E S).2 r |>.mp htL))
              · rfl
              · rw [mem_lift_link_iff, eq_comm, decide_eq_false_iff_not, not_not] at htL
                obtain ⟨s, hsS, hr2s, hsE⟩ := htL
                have ⟨hrr2, hEr2, _⟩ := (prev_eq_n_plus_iff n m E i r2 r).mp hp2
                exact False.elim (hgt ⟨s, hsS, lt_of_lt_of_le hrr2 hr2s, hsE.trans hEr2.symm⟩)
            · rintro rfl
              refine ⟨?_, ?_⟩
              · rw [mem_lift_link_iff]; simp [hno]
              · unfold linkF; rw [if_pos rfl]; rfl
          rw [hfilt, Finset.card_singleton]
    · by_cases hj2 : j < n + 3 * m
      · have hact : activeF n m x i j := Or.inr ⟨by omega, hj2⟩
        rw [if_pos hact]
        obtain ⟨h, r, hne, hiff⟩ := BF_filter_high n m E (by omega) hj2
        let b := decide (¬∃ s ∈ S, r ≤ s ∧ E s h = E r h)
        have hfilt : (liftF n m E S).filter (fun t => t i = j) = {linkF n m E h r b} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨htL, hti⟩
            have htB : t ∈ (BF n m E).filter (fun t => t i = j) :=
              Finset.mem_filter.mpr ⟨hsub htL, hti⟩
            rcases (hiff t).mp htB with rfl | rfl
            · have hb := (mem_lift_link_iff n m E S h r false).mp htL
              exact congrArg (linkF n m E h r) hb
            · have hb := (mem_lift_link_iff n m E S h r true).mp htL
              exact congrArg (linkF n m E h r) hb
          · rintro rfl
            refine ⟨(mem_lift_link_iff n m E S h r b).mpr rfl, ?_⟩
            have hmemB : linkF n m E h r b ∈ (BF n m E).filter (fun t => t i = j) := by
              rw [hiff]; cases b <;> simp
            exact (Finset.mem_filter.mp hmemB).2
        rw [hfilt, Finset.card_singleton]
      · have hnact : ¬ activeF n m x i j := by
          rintro (⟨a, _, ha⟩ | ⟨_, hlt⟩)
          · have := a.isLt; omega
          · omega
        rw [if_neg hnact]
        have hempty : (liftF n m E S).filter (fun t => t i = j) = ∅ := by
          ext t
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro htL hti
          have := BF_bound n m E t (hsub htL) i
          omega
        rw [hempty, Finset.card_empty]

private lemma exactOn_exists_unique (x : Fin 3 → Finset (Fin n)) (W : Finset (Fin 3 → Nat))
    (hW : W ⊆ BF n m E) (hex : exactOnF n m x W) :
    ∃! S : Finset (Fin m), oldF n m E x S ∧ liftF n m E S = W := by
  -- Step 1: For every (h, r), exactly one of link h r false / link h r true is in W
  let c : Fin 3 → Fin m → Bool := fun h r => decide (linkF n m E h r true ∈ W)
  have hlink_iff : ∀ (h : Fin 3) (r : Fin m) (b : Bool), linkF n m E h r b ∈ W ↔ b = c h r := by
    intro h r b
    let i : Fin 3 := ⟨(h.val + 2) % 3, by omega⟩
    have hne : h ≠ i := by fin_cases h <;> decide
    have hmod : (h.val + 3 - i.val) % 3 = 1 := by fin_cases h <;> decide
    let j := n + m + r.val
    have hj1 : n + m ≤ j := by dsimp [j]; omega
    have hj2 : j < n + 3 * m := by dsimp [j]; have := r.isLt; omega
    have hcard := hex i j
    have hact : activeF n m x i j := Or.inr ⟨by omega, hj2⟩
    rw [if_pos hact] at hcard
    have hBi : ∀ t, t ∈ (BF n m E).filter (fun t => t i = j) ↔
        t = linkF n m E h r false ∨ t = linkF n m E h r true := by
      obtain ⟨h', r', _, hiff'⟩ := BF_filter_high n m E hj1 hj2
      have hfalse_in : linkF n m E h r false ∈ (BF n m E).filter (fun t => t i = j) := by
        rw [Finset.mem_filter]
        refine ⟨(mem_BF_iff n m E _).mpr (Or.inr ⟨h, r, false, rfl⟩), ?_⟩
        unfold linkF; rw [if_neg (Ne.symm hne), hmod]; dsimp [j]; omega
      rcases (hiff' _).mp hfalse_in with heq | heq
      · obtain ⟨rfl, rfl, _⟩ := link_inj n m E heq; exact hiff'
      · obtain ⟨_, _, hbot⟩ := link_inj n m E heq; exact False.elim (Bool.noConfusion hbot)
    have hWsub : W.filter (fun t => t i = j) ⊆ {linkF n m E h r false, linkF n m E h r true} := by
      intro t ht
      rw [Finset.mem_filter] at ht
      have htB : t ∈ (BF n m E).filter (fun t => t i = j) := Finset.mem_filter.mpr ⟨hW ht.1, ht.2⟩
      rcases (hBi t).mp htB with rfl | rfl <;> simp
    have hne_ft : linkF n m E h r false ≠ linkF n m E h r true := by
      intro heq; exact Bool.noConfusion (link_inj n m E heq).2.2
    have hti_f : linkF n m E h r false i = j := by
      unfold linkF; rw [if_neg (Ne.symm hne), hmod]; dsimp [j]; omega
    have hti_t : linkF n m E h r true i = j := by
      unfold linkF; rw [if_neg (Ne.symm hne), hmod]; dsimp [j]; omega
    have hxor : (linkF n m E h r false ∈ W) ↔ (linkF n m E h r true ∉ W) := by
      constructor
      · intro hf ht
        have h2 : {linkF n m E h r false, linkF n m E h r true} ⊆ W.filter (fun t => t i = j) := by
          intro t ht0
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht0
          rcases ht0 with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hf, hti_f⟩
          · exact Finset.mem_filter.mpr ⟨ht, hti_t⟩
        have hle := Finset.card_le_card h2
        rw [Finset.card_pair hne_ft, hcard] at hle
        omega
      · intro hnt
        obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (fun t => t i = j)).card)
        have ht0 := hWsub ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht0
        rw [Finset.mem_filter] at ht
        rcases ht0 with rfl | rfl
        · exact ht.1
        · exact False.elim (hnt ht.1)
    cases b
    · dsimp [c]
      rw [hxor]
      simp
    · dsimp [c]
      simp
  -- Step 2: Define S and prove backward induction along every chain!
  let S : Finset (Fin m) := Finset.univ.filter (fun r => extF n m r ∈ W)
  have hS_iff : ∀ r : Fin m, r ∈ S ↔ extF n m r ∈ W := by
    intro r; simp [S]
  have hback : ∀ (d : Nat) (h : Fin 3) (r : Fin m), m - r.val ≤ d →
      (S.filter (fun s => r ≤ s ∧ E s h = E r h)).card = if c h r = false then 1 else 0 := by
    intro d
    induction d with
    | zero =>
      intro h r hr
      have := r.isLt; omega
    | succ d ih =>
      intro h r hr
      have hcard := hex h (n + r.val)
      have hact : activeF n m x h (n + r.val) := Or.inr ⟨by omega, by have := r.isLt; omega⟩
      rw [if_pos hact] at hcard
      -- Partition {s ∈ S | r ≤ s ∧ E s h = E r h} into {r} (if r ∈ S) and {s ∈ S | r < s ∧ E s h = E r h}
      let Sge := S.filter (fun s => r ≤ s ∧ E s h = E r h)
      let Sgt := S.filter (fun s => r < s ∧ E s h = E r h)
      have hSgt_card : Sgt.card =
          if ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false then 1 else 0 := by
        by_cases hex_gt : ∃ u : Fin m, r < u ∧ E u h = E r h
        · obtain ⟨r', hp', hsucc⟩ := exists_succ_index n m E h r hex_gt
          have hrr' : r < r' := ((prev_eq_n_plus_iff n m E h r' r).mp hp').1
          have hSgt_eq : Sgt = S.filter (fun s => r' ≤ s ∧ E s h = E r' h) := by
            ext s
            simp only [Sgt, Finset.mem_filter]
            exact and_congr_right (fun _ => hsucc s)
          rw [hSgt_eq, ih h r' (by have : r.val < r'.val := hrr'; omega)]
          have hcond : (∃ r2 : Fin m, prevF n m E h r2 = n + r.val ∧ c h r2 = false) ↔
              c h r' = false := by
            constructor
            · rintro ⟨r2, hp2, hc2⟩
              rwa [prev_unique_succ n m E h hp2 hp'] at hc2
            · intro hc'; exact ⟨r', hp', hc'⟩
          split_ifs with h1 h2 h2
          · rfl
          · exact False.elim (h2 (hcond.mpr h1))
          · exact False.elim (h1 (hcond.mp h2))
          · rfl
        · have hempty : Sgt = ∅ := by
            ext s; simp only [Sgt, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hgt1 hgt2; exact hex_gt ⟨s, hgt1, hgt2⟩
          have hno : ¬∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false := by
            rintro ⟨r', hp', _⟩
            have ⟨h1, h2, _⟩ := (prev_eq_n_plus_iff n m E h r' r).mp hp'
            exact hex_gt ⟨r', h1, h2.symm⟩
          rw [hempty, Finset.card_empty, if_neg hno]
      have hSge_card : Sge.card = (if r ∈ S then 1 else 0) + Sgt.card := by
        by_cases hrS : r ∈ S
        · rw [if_pos hrS]
          have hEq : Sge = insert r Sgt := by
            ext s
            simp only [Sge, Sgt, Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hsS, hrs, hsE⟩
              rcases eq_or_lt_of_le hrs with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨hsS, hlt, hsE⟩
            · rintro (rfl | ⟨hsS, hlt, hsE⟩)
              · exact ⟨hrS, le_rfl, rfl⟩
              · exact ⟨hsS, le_of_lt hlt, hsE⟩
          have hnot : r ∉ Sgt := by simp [Sgt]
          rw [hEq, Finset.card_insert_of_notMem hnot]; omega
        · rw [if_neg hrS, Nat.zero_add]
          congr 1; ext s
          simp only [Sge, Sgt, Finset.mem_filter]
          constructor
          · rintro ⟨hsS, hrs, hsE⟩
            rcases eq_or_lt_of_le hrs with rfl | hlt
            · exact False.elim (hrS hsS)
            · exact ⟨hsS, hlt, hsE⟩
          · rintro ⟨hsS, hlt, hsE⟩
            exact ⟨hsS, le_of_lt hlt, hsE⟩
      -- Count W.filter (fun t => t h = n + r.val) directly in terms of the 3 disjoint candidates!
      let A1 : Finset (Fin 3 → Nat) := if r ∈ S then {extF n m r} else ∅
      let A2 : Finset (Fin 3 → Nat) := if c h r = true then {linkF n m E h r true} else ∅
      let A3 : Finset (Fin 3 → Nat) :=
        if hex' : ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false then
          {linkF n m E h (Classical.choose hex') false}
        else ∅
      have hW_eq : W.filter (fun t => t h = n + r.val) = A1 ∪ (A2 ∪ A3) := by
        ext t
        rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union]
        constructor
        · rintro ⟨htW, hth⟩
          have htB : t ∈ (BF n m E).filter (fun t => t h = n + r.val) :=
            Finset.mem_filter.mpr ⟨hW htW, hth⟩
          rcases (BF_filter_mid n m E r t).mp htB with rfl | rfl | ⟨r2, hp2, rfl⟩
          · left; dsimp [A1]; rw [if_pos ((hS_iff r).mpr htW)]; simp
          · right; left; dsimp [A2]
            have hct : c h r = true := ((hlink_iff h r true).mp htW).symm
            rw [if_pos hct]; simp
          · right; right; dsimp [A3]
            have hcf : c h r2 = false := ((hlink_iff h r2 false).mp htW).symm
            have hex' : ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false := ⟨r2, hp2, hcf⟩
            rw [dif_pos hex', Finset.mem_singleton]
            have hspec := Classical.choose_spec hex'
            rw [prev_unique_succ n m E h hp2 hspec.1]
        · rintro (h1 | h2 | h3)
          · dsimp [A1] at h1; split_ifs at h1 with hrS
            · rw [Finset.mem_singleton] at h1; subst h1
              exact ⟨(hS_iff r).mp hrS, rfl⟩
            · simp at h1
          · dsimp [A2] at h2; split_ifs at h2 with hct
            · rw [Finset.mem_singleton] at h2; subst h2
              exact ⟨(hlink_iff h r true).mpr hct.symm, by unfold linkF; rw [if_pos rfl]; rfl⟩
            · simp at h2
          · dsimp [A3] at h3; split_ifs at h3 with hex'
            · rw [Finset.mem_singleton] at h3; subst h3
              have hspec := Classical.choose_spec hex'
              exact ⟨(hlink_iff h _ false).mpr hspec.2.symm, by unfold linkF; rw [if_pos rfl]; exact hspec.1⟩
            · simp at h3
      have hd23 : Disjoint A2 A3 := by
        rw [Finset.disjoint_left]
        intro t ht2 ht3
        dsimp [A2] at ht2; dsimp [A3] at ht3
        split_ifs at ht2 <;> split_ifs at ht3 <;> try simp at ht2 ht3
        exact Bool.noConfusion (link_inj n m E (ht2.symm.trans ht3)).2.2
      have hd1 : Disjoint A1 (A2 ∪ A3) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht23
        dsimp [A1] at ht1; split_ifs at ht1; swap; simp at ht1
        rw [Finset.mem_singleton] at ht1; subst ht1
        rcases Finset.mem_union.mp ht23 with ht2 | ht3
        · dsimp [A2] at ht2; split_ifs at ht2; swap; simp at ht2
          rw [Finset.mem_singleton] at ht2
          exact ext_ne_link n m E r r h true ht2
        · dsimp [A3] at ht3; split_ifs at ht3; swap; simp at ht3
          rw [Finset.mem_singleton] at ht3
          exact ext_ne_link n m E r _ h false ht3
      have hA1 : A1.card = if r ∈ S then 1 else 0 := by dsimp [A1]; split_ifs <;> simp
      have hA2 : A2.card = if c h r = true then 1 else 0 := by dsimp [A2]; split_ifs <;> simp
      have hA3 : A3.card =
          if ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false then 1 else 0 := by
        dsimp [A3]; split_ifs <;> simp
      rw [hW_eq, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd23,
        hA1, hA2, hA3] at hcard
      change Sge.card = if c h r = false then 1 else 0
      rw [hSge_card, hSgt_card]
      by_cases hrS : r ∈ S <;>
        by_cases hex' : ∃ r' : Fin m, prevF n m E h r' = n + r.val ∧ c h r' = false <;>
        cases hcr : c h r <;> simp [hrS, hex', hcr] at hcard ⊢ <;> omega
  -- Step 3: Deduce lift S = W and old x S and uniqueness!
  have hlift : liftF n m E S = W := by
    ext t
    constructor
    · intro htL
      have htB := (lift_subset_and_ext n m E S).1 htL
      rcases (mem_BF_iff n m E t).mp htB with ⟨r, rfl⟩ | ⟨h, r, b, rfl⟩
      · exact (hS_iff r).mp ((lift_subset_and_ext n m E S).2 r |>.mp htL)
      · rw [mem_lift_link_iff] at htL
        rw [hlink_iff]
        have hbc := hback m h r (by omega)
        rw [htL]
        cases hcr : c h r
        · rw [if_pos hcr] at hbc
          obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun s => r ≤ s ∧ E s h = E r h)).card)
          rw [Finset.mem_filter] at hs
          have : ∃ s ∈ S, r ≤ s ∧ E s h = E r h := ⟨s, hs.1, hs.2⟩
          simp [this]
        · rw [if_neg (by simp [hcr])] at hbc
          have : ¬∃ s ∈ S, r ≤ s ∧ E s h = E r h := by
            rintro ⟨s, hsS, hrs, hsE⟩
            have hpos : 0 < (S.filter (fun s => r ≤ s ∧ E s h = E r h)).card :=
              Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, hrs, hsE⟩⟩
            omega
          simp [this]
    · intro htW
      rcases (mem_BF_iff n m E t).mp (hW htW) with ⟨r, rfl⟩ | ⟨h, r, b, rfl⟩
      · exact (lift_subset_and_ext n m E S).2 r |>.mpr ((hS_iff r).mpr htW)
      · rw [hlink_iff] at htW
        rw [mem_lift_link_iff, htW]
        have hbc := hback m h r (by omega)
        cases hcr : c h r
        · rw [if_pos hcr] at hbc
          obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun s => r ≤ s ∧ E s h = E r h)).card)
          rw [Finset.mem_filter] at hs
          have : ∃ s ∈ S, r ≤ s ∧ E s h = E r h := ⟨s, hs.1, hs.2⟩
          simp [this]
        · rw [if_neg (by simp [hcr])] at hbc
          have : ¬∃ s ∈ S, r ≤ s ∧ E s h = E r h := by
            rintro ⟨s, hsS, hrs, hsE⟩
            have hpos : 0 < (S.filter (fun s => r ≤ s ∧ E s h = E r h)).card :=
              Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, hrs, hsE⟩⟩
            omega
          simp [this]
  have hold : oldF n m E x S := by
    intro h a
    have hcard := hex h a.val
    have hact : activeF n m x h a.val ↔ a ∈ x h := by
      unfold activeF
      constructor
      · rintro (⟨a', ha', heq⟩ | ⟨hge, _⟩)
        · have : a' = a := Fin.ext heq; rwa [← this]
        · have := a.isLt; omega
      · intro ha; exact Or.inl ⟨a, ha, rfl⟩
    by_cases hex_a : ∃ s : Fin m, E s h = a
    · obtain ⟨r0, hp0, hmin0⟩ := exists_min_index n m E h a hex_a
      have hEr0 : E r0 h = a := Fin.ext ((prev_eq_lt_n_iff n m E h r0 a.isLt).mp hp0).1
      have hS_eq : S.filter (fun s => E s h = a) = S.filter (fun s => r0 ≤ s ∧ E s h = E r0 h) := by
        ext s; simp only [Finset.mem_filter, hEr0]
        exact and_congr_right (fun _ => ⟨fun hs => ⟨hmin0 s hs, hs⟩, And.right⟩)
      rw [hS_eq, hback m h r0 (by omega)]
      have hW_eq : W.filter (fun t => t h = a.val) =
          if c h r0 = false then {linkF n m E h r0 false} else ∅ := by
        ext t
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨htW, hth⟩
          have htB : t ∈ (BF n m E).filter (fun t => t h = a.val) :=
            Finset.mem_filter.mpr ⟨hW htW, hth⟩
          obtain ⟨r1, hp1, rfl⟩ := (BF_filter_lt_n n m E a.isLt t).mp htB
          rw [prev_unique_lt_n n m E h a.isLt hp1 hp0] at htW ⊢
          have hcf : c h r0 = false := ((hlink_iff h r0 false).mp htW).symm
          rw [if_pos hcf, Finset.mem_singleton]
        · intro ht0
          split_ifs at ht0 with hcf
          · rw [Finset.mem_singleton] at ht0; subst ht0
            exact ⟨(hlink_iff h r0 false).mpr hcf.symm, by unfold linkF; rw [if_pos rfl]; exact hp0⟩
          · simp at ht0
      rw [hW_eq] at hcard
      split_ifs at hcard with h1 h2 h2
      · rw [if_pos h1, if_pos (hact.mp h2)]
      · simp at hcard
      · simp at hcard
      · rw [if_neg h1, if_neg (fun ha => h2 (hact.mpr ha))]
    · have hemptyS : S.filter (fun s => E s h = a) = ∅ := by
        ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hs; exact hex_a ⟨s, hs⟩
      have hemptyW : W.filter (fun t => t h = a.val) = ∅ := by
        ext t; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro htW hth
        have htB : t ∈ (BF n m E).filter (fun t => t h = a.val) :=
          Finset.mem_filter.mpr ⟨hW htW, hth⟩
        obtain ⟨r1, hp1, _⟩ := (BF_filter_lt_n n m E a.isLt t).mp htB
        have hEr1 := ((prev_eq_lt_n_iff n m E h r1 a.isLt).mp hp1).1
        exact hex_a ⟨r1, Fin.ext hEr1⟩
      rw [hemptyW, Finset.card_empty] at hcard
      have hna : a ∉ x h := by
        intro ha
        rw [if_pos (hact.mpr ha)] at hcard
        omega
      rw [hemptyS, Finset.card_empty, if_neg hna]
  refine ⟨S, ⟨hold, hlift⟩, ?_⟩
  rintro S' ⟨_, hlift'⟩
  ext r
  rw [hS_iff, ← hlift', (lift_subset_and_ext n m E S').2 r]

end Main

theorem main :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n m : Nat) (E : Fin m → Fin 3 → Fin n), Function.Injective E →
      let M := Fin 3 → Finset (Fin n)
      let T := Fin 3 → Nat
      let ext := fun (r : Fin m) (_ : Fin 3) => n+r.val
      let prev := fun (h : Fin 3) (r : Fin m) =>
        let J := Finset.univ.filter (fun s : Fin m => s < r ∧ E s h = E r h)
        if hp : J.Nonempty then n+(J.max' hp).val else (E r h).val
      let link := fun (h : Fin 3) (r : Fin m) (right : Bool) (i : Fin 3) =>
        if i = h then (if right then n+r.val else prev h r)
        else n+((h.val+3-i.val)%3)*m+r.val
      let B : Finset T := Finset.univ.image ext ∪ Finset.univ.biUnion
        (fun h => Finset.univ.biUnion (fun r => {link h r false, link h r true}))
      let old := fun (x : M) (S : Finset (Fin m)) => ∀ i j,
        (S.filter (fun s => E s i = j)).card = if j ∈ x i then 1 else 0
      let active := fun (x : M) (i : Fin 3) (j : Nat) =>
        (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n+3*m)
      let exactOn := fun (x : M) (W : Finset T) => ∀ i j,
        (W.filter (fun t => t i = j)).card = if active x i j then 1 else 0
      let lift := fun (S : Finset (Fin m)) => S.image ext ∪ Finset.univ.biUnion
        (fun h => Finset.univ.image (fun r => link h r
          (decide (¬∃ s ∈ S, r ≤ s ∧ E s h = E r h))))
      B.card = 7*m ∧ (∀ t ∈ B, ∀ i, t i < n+3*m) ∧
        (∀ i j, (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 3) ∧
        (∀ S, lift S ⊆ B ∧ ∀ r, ext r ∈ lift S ↔ r ∈ S) ∧
        ∀ x, (∀ S, old x S → exactOn x (lift S) ∧ (lift S).card = 3*m+S.card) ∧
          ∀ W, W ⊆ B → exactOn x W → ∃! S, old x S ∧ lift S = W := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n m E _
  intro M T ext prev link B old active exactOn lift
  have hprev : prev = prevF n m E := by
    funext h r; dsimp only [prev]; unfold prevF; dsimp only; congr!
  have hlink : link = linkF n m E := by
    funext h r b i; dsimp only [link]; rw [hprev]; unfold linkF; congr!
  have hB : B = BF n m E := by
    dsimp only [B]; unfold BF; rw [hlink]; congr!
  have hlift : ∀ S : Finset (Fin m), lift S = liftF n m E S := by
    intro S; dsimp only [lift]; unfold liftF; rw [hlink]; congr!
  have hold_iff : ∀ (x : M) (S : Finset (Fin m)), old x S ↔ oldF n m E x S := by
    intro x S; dsimp only [old]; unfold oldF; constructor <;> intro h i j <;> convert h i j
  have hexact_iff : ∀ (x : M) (W : Finset T), exactOn x W ↔ exactOnF n m x W := by
    intro x W; dsimp only [exactOn, active]; unfold exactOnF activeF; constructor <;> intro h i j <;> convert h i j
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hB]; exact BF_card n m E
  · rw [hB]; exact BF_bound n m E
  · rw [hB]; intro i j; convert BF_deg n m E i j
  · intro S; rw [hB, hlift S]; exact lift_subset_and_ext n m E S
  · intro x
    refine ⟨?_, ?_⟩
    · intro S hold
      rw [hlift S]
      exact ⟨(hexact_iff x (liftF n m E S)).mpr (old_implies_exactOn n m E x S ((hold_iff x S).mp hold)),
        lift_card n m E S⟩
    · intro W hW hex
      rw [hB] at hW
      obtain ⟨S, ⟨hS1, hS2⟩, huniq⟩ := exactOn_exists_unique n m E x W hW ((hexact_iff x W).mp hex)
      refine ⟨S, ⟨(hold_iff x S).mpr hS1, by rw [hlift S]; exact hS2⟩, ?_⟩
      rintro S' ⟨h1, h2⟩
      rw [hlift S'] at h2
      exact huniq S' ⟨(hold_iff x S').mp h1, h2⟩

end PEqualNP.Outside.L_meta_61142_aux

theorem PEqualNP.Outside.L_meta_61142 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n m : Nat) (E : Fin m → Fin 3 → Fin n), Function.Injective E →
  let M := Fin 3 → Finset (Fin n)
  let T := Fin 3 → Nat
  let ext := fun (r : Fin m) (_ : Fin 3) => n+r.val
  let prev := fun (h : Fin 3) (r : Fin m) =>
    let J := Finset.univ.filter (fun s : Fin m => s < r ∧ E s h = E r h)
    if hp : J.Nonempty then n+(J.max' hp).val else (E r h).val
  let link := fun (h : Fin 3) (r : Fin m) (right : Bool) (i : Fin 3) =>
    if i = h then (if right then n+r.val else prev h r)
    else n+((h.val+3-i.val)%3)*m+r.val
  let B : Finset T := Finset.univ.image ext ∪ Finset.univ.biUnion
    (fun h => Finset.univ.biUnion (fun r => {link h r false, link h r true}))
  let old := fun (x : M) (S : Finset (Fin m)) => ∀ i j,
    (S.filter (fun s => E s i = j)).card = if j ∈ x i then 1 else 0
  let active := fun (x : M) (i : Fin 3) (j : Nat) =>
    (∃ a ∈ x i, a.val = j) ∨ (n ≤ j ∧ j < n+3*m)
  let exactOn := fun (x : M) (W : Finset T) => ∀ i j,
    (W.filter (fun t => t i = j)).card = if active x i j then 1 else 0
  let lift := fun (S : Finset (Fin m)) => S.image ext ∪ Finset.univ.biUnion
    (fun h => Finset.univ.image (fun r => link h r
      (decide (¬∃ s ∈ S, r ≤ s ∧ E s h = E r h))))
  B.card = 7*m ∧ (∀ t ∈ B, ∀ i, t i < n+3*m) ∧
    (∀ i j, (B.filter (fun t => t i = j)).card ≤ if j < n then 1 else 3) ∧
    (∀ S, lift S ⊆ B ∧ ∀ r, ext r ∈ lift S ↔ r ∈ S) ∧
    ∀ x, (∀ S, old x S → exactOn x (lift S) ∧ (lift S).card = 3*m+S.card) ∧
      ∀ W, W ⊆ B → exactOn x W → ∃! S, old x S ∧ lift S = W := PEqualNP.Outside.L_meta_61142_aux.main
