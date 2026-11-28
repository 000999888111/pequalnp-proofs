import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_56939_aux
open Finset
open scoped Classical

variable {n c : ℕ} (color : Fin n → Fin c)

noncomputable def comp (j : Fin c) : Finset (Fin n) := univ.filter (fun i => color i = j)
noncomputable def nm (x : Finset (Fin n)) : Finset (Fin n) :=
  x.filter (fun i => ¬ comp color (color i) ⊆ x)
noncomputable def U (T : Finset (Fin c)) : Finset (Fin n) := univ.filter (fun i => color i ∈ T)
noncomputable def fl (w : Finset (Fin n) → ℕ) (j : Fin c) : ℕ :=
  ∑ x ∈ univ.filter (fun x => Disjoint x (comp color j)), min (w x) (w (x ∪ comp color j))
noncomputable def ms (w : Finset (Fin n) → ℕ) (z : Finset (Fin n)) : ℕ :=
  ∑ x ∈ univ.filter (fun x => nm color x = z), w x
noncomputable def gp (w : Finset (Fin n) → ℕ) (f g : Finset (Fin n) → Bool) : ℕ :=
  ∑ x ∈ univ.filter (fun x => f x ≠ g x), w x
noncomputable def fr (z : Finset (Fin n)) : Finset (Fin c) :=
  univ.filter (fun j => Disjoint z (comp color j))
noncomputable def tt (x : Finset (Fin n)) : Finset (Fin c) := univ.filter (fun j => comp color j ⊆ x)
noncomputable def ps (w : Finset (Fin n) → ℕ) (j : Fin c) : ℕ :=
  ∑ x ∈ univ.filter (fun x => Disjoint x (comp color j)), (w x + w (x ∪ comp color j))

theorem mem_comp {i : Fin n} {j : Fin c} : i ∈ comp color j ↔ color i = j := by simp [comp]

theorem comp_ne (onto : Function.Surjective color) (j : Fin c) : (comp color j).Nonempty := by
  obtain ⟨i, hi⟩ := onto j
  exact ⟨i, (mem_comp color).2 hi⟩

theorem comp_disj {j j' : Fin c} (h : j ≠ j') : Disjoint (comp color j) (comp color j') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [mem_comp] at hi hi'
  exact h (hi.symm.trans hi')

theorem mem_nm {i : Fin n} {x : Finset (Fin n)} :
    i ∈ nm color x ↔ i ∈ x ∧ ¬ comp color (color i) ⊆ x := by simp [nm]

theorem nm_sub (x : Finset (Fin n)) : nm color x ⊆ x := filter_subset _ _

theorem nm_union {x : Finset (Fin n)} {j : Fin c} (h : Disjoint x (comp color j)) :
    nm color (x ∪ comp color j) = nm color x := by
  ext i
  simp only [mem_nm, mem_union]
  constructor
  · rintro ⟨hi, hns⟩
    rcases hi with hi | hi
    · refine ⟨hi, fun hs => hns (hs.trans subset_union_left)⟩
    · exfalso
      apply hns
      rw [(mem_comp color).1 hi]
      exact subset_union_right
  · rintro ⟨hi, hns⟩
    refine ⟨Or.inl hi, fun hs => hns ?_⟩
    have hij : color i ≠ j := by
      intro e
      exact Finset.disjoint_left.1 h hi ((mem_comp color).2 e)
    intro k hk
    rcases mem_union.1 (hs hk) with h1 | h1
    · exact h1
    · exfalso
      exact hij (((mem_comp color).1 hk).symm.trans ((mem_comp color).1 h1))

theorem nm_disj (x : Finset (Fin n)) (j : Fin c) :
    Disjoint (nm color x) (comp color j) ↔ Disjoint x (comp color j) ∨ comp color j ⊆ x := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    obtain ⟨hd, hs⟩ := hn
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨i, hx, hc⟩ := hd
    have hci := (mem_comp color).1 hc
    have : i ∈ nm color x := by
      rw [mem_nm, hci]
      exact ⟨hx, hs⟩
    exact Finset.disjoint_left.1 h this hc
  · rintro (h | h)
    · exact Finset.disjoint_of_subset_left (nm_sub color x) h
    · rw [Finset.disjoint_left]
      intro i hi hc
      rw [mem_nm, (mem_comp color).1 hc] at hi
      exact hi.2 h

theorem dec (x : Finset (Fin n)) : x = nm color x ∪ U color (tt color x) := by
  ext i
  simp only [mem_union, mem_nm, U, tt, mem_filter, mem_univ, true_and]
  constructor
  · intro hi
    by_cases h : comp color (color i) ⊆ x
    · exact Or.inr h
    · exact Or.inl ⟨hi, h⟩
  · rintro (h | h)
    · exact h.1
    · exact h ((mem_comp color).2 rfl)

theorem tt_fr (x : Finset (Fin n)) : tt color x ⊆ fr color (nm color x) := by
  intro j hj
  simp only [tt, fr, mem_filter, mem_univ, true_and] at hj ⊢
  exact (nm_disj color x j).2 (Or.inr hj)

theorem U_insert (j : Fin c) (T : Finset (Fin c)) :
    U color (insert j T) = U color T ∪ comp color j := by
  ext i
  simp [U, comp, or_comm]

theorem U_disj {j : Fin c} {T : Finset (Fin c)} (h : j ∉ T) : Disjoint (U color T) (comp color j) := by
  rw [Finset.disjoint_left]
  intro i hi hc
  simp only [U, mem_filter, mem_univ, true_and] at hi
  rw [(mem_comp color).1 hc] at hi
  exact h hi

theorem U_empty : U color (∅ : Finset (Fin c)) = ∅ := by
  ext i
  simp [U]

theorem path (v : Finset (Fin n) → ℕ) (V : ℕ)
    (hv : ∀ j x, Disjoint x (comp color j) →
      v (x ∪ comp color j) ≤ v x + V ∧ v x ≤ v (x ∪ comp color j) + V)
    (z : Finset (Fin n)) (T : Finset (Fin c)) (hT : T ⊆ fr color z) :
    v (z ∪ U color T) ≤ v z + V * T.card ∧ v z ≤ v (z ∪ U color T) + V * T.card := by
  induction T using Finset.induction_on with
  | empty => simp [U_empty]
  | insert j T hj ih =>
    have hT' : T ⊆ fr color z := (subset_insert _ _).trans hT
    have hjz : Disjoint z (comp color j) := by
      have := hT (mem_insert_self _ _)
      simpa [fr] using this
    have hd : Disjoint (z ∪ U color T) (comp color j) :=
      disjoint_union_left.2 ⟨hjz, U_disj color hj⟩
    have e : z ∪ U color (insert j T) = (z ∪ U color T) ∪ comp color j := by
      rw [U_insert, union_assoc]
    obtain ⟨h1, h2⟩ := ih hT'
    obtain ⟨h3, h4⟩ := hv j _ hd
    rw [e, card_insert_of_notMem hj, mul_add, mul_one]
    constructor <;> omega

theorem nm_orbit (z : Finset (Fin n)) (T : Finset (Fin c)) (hT : T ⊆ fr color z) :
    nm color (z ∪ U color T) = nm color z := by
  induction T using Finset.induction_on with
  | empty => simp [U_empty]
  | insert j T hj ih =>
    have hT' : T ⊆ fr color z := (subset_insert _ _).trans hT
    have hjz : Disjoint z (comp color j) := by
      have := hT (mem_insert_self _ _)
      simpa [fr] using this
    have hd : Disjoint (z ∪ U color T) (comp color j) :=
      disjoint_union_left.2 ⟨hjz, U_disj color hj⟩
    rw [U_insert, ← union_assoc, nm_union color hd, ih hT']

theorem regroup (onto : Function.Surjective color) (j : Fin c) (g : Finset (Fin n) → ℕ) :
    ∑ x, g x = ∑ x ∈ univ.filter (fun x => Disjoint x (comp color j)), (g x + g (x ∪ comp color j)) +
      ∑ x ∈ univ.filter (fun x => ¬ Disjoint x (comp color j) ∧ ¬ comp color j ⊆ x), g x := by
  have ne := comp_ne color onto j
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ (fun x => Disjoint x (comp color j))]
  rw [← sum_filter_add_sum_filter_not (univ.filter (fun x => ¬ Disjoint x (comp color j)))
    (fun x => comp color j ⊆ x), filter_filter, filter_filter]
  have hb : ∑ x ∈ univ.filter (fun x => Disjoint x (comp color j)), g (x ∪ comp color j) =
      ∑ x ∈ univ.filter (fun x => ¬ Disjoint x (comp color j) ∧ comp color j ⊆ x), g x := by
    apply sum_nbij' (fun x => x ∪ comp color j) (fun y => y \ comp color j)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      refine ⟨?_, subset_union_right⟩
      rw [Finset.not_disjoint_iff]
      obtain ⟨i, hi⟩ := ne
      exact ⟨i, mem_union_right _ hi, hi⟩
    · intro y _
      simp only [mem_filter, mem_univ, true_and]
      exact sdiff_disjoint
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      exact union_sdiff_cancel_right hx
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      exact sdiff_union_of_subset hy.2
    · intro x _
      rfl
  rw [hb]
  ring

theorem min_two (a b : ℕ) : 2 * min a b ≤ a + b := by
  rw [min_def]; split_ifs <;> omega

theorem mass_sum (w : Finset (Fin n) → ℕ) (S : Finset (Finset (Fin n))) :
    ∑ z ∈ S, ms color w z = ∑ x ∈ univ.filter (fun x => nm color x ∈ S), w x := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun x => nm color x ∈ S)) (t := S)
    (g := nm color) (fun x hx => (mem_filter.1 hx).2)]
  apply sum_congr rfl
  intro z hz
  unfold ms
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨h ▸ hz, h⟩
  · exact fun h => h.2

theorem ps_eq (onto : Function.Surjective color) (w : Finset (Fin n) → ℕ) (j : Fin c) :
    ps color w j = ∑ z ∈ univ.filter (fun z => Disjoint z (comp color j)), ms color w z := by
  unfold ps
  rw [mass_sum]
  have e := regroup color onto j
    (fun x => if nm color x ∈ univ.filter (fun z => Disjoint z (comp color j)) then w x else 0)
  rw [← sum_filter] at e
  have h0 : ∑ x ∈ univ.filter (fun x => ¬ Disjoint x (comp color j) ∧ ¬ comp color j ⊆ x),
      (if nm color x ∈ univ.filter (fun z => Disjoint z (comp color j)) then w x else 0) = 0 := by
    apply sum_eq_zero
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [if_neg]
    simp only [mem_filter, mem_univ, true_and]
    rw [nm_disj]
    tauto
  rw [e, h0, add_zero]
  apply sum_congr rfl
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  have h1 : Disjoint (nm color x) (comp color j) := (nm_disj color x j).2 (Or.inl hx)
  rw [nm_union color hx]
  simp [h1]

theorem fl_ps (w : Finset (Fin n) → ℕ) (j : Fin c) : 2 * fl color w j ≤ ps color w j := by
  unfold fl ps
  rw [mul_sum]
  exact sum_le_sum (fun x _ => min_two _ _)

def near (v : Finset (Fin n) → ℕ) (j : Fin c) : Prop :=
  ∀ x, Disjoint x (comp color j) → v (x ∪ comp color j) ≤ v x + 1 ∧ v x ≤ v (x ∪ comp color j) + 1

theorem ps_fl (v : Finset (Fin n) → ℕ) (j : Fin c) (h : near color v j) :
    ps color v j ≤ 2 * fl color v j + 2 ^ n := by
  unfold fl ps
  rw [mul_sum]
  have hc : (univ.filter (fun x : Finset (Fin n) => Disjoint x (comp color j))).card ≤ 2 ^ n := by
    have := card_le_univ (univ.filter (fun x : Finset (Fin n) => Disjoint x (comp color j)))
    simpa [Fintype.card_finset] using this
  have hs : ∑ x ∈ univ.filter (fun x => Disjoint x (comp color j)), (v x + v (x ∪ comp color j)) ≤
      ∑ x ∈ univ.filter (fun x => Disjoint x (comp color j)),
        (2 * min (v x) (v (x ∪ comp color j)) + 1) := by
    apply sum_le_sum
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    have := h x hx
    rw [min_def]; split_ifs <;> omega
  have hs2 : ∑ x ∈ univ.filter (fun x => Disjoint x (comp color j)),
      (2 * min (v x) (v (x ∪ comp color j)) + 1) =
      ∑ x ∈ univ.filter (fun x => Disjoint x (comp color j)), 2 * min (v x) (v (x ∪ comp color j)) +
        (univ.filter (fun x : Finset (Fin n) => Disjoint x (comp color j))).card := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  omega

noncomputable def bal (j : Fin c) (v : Finset (Fin n) → ℕ) (x : Finset (Fin n)) : ℕ :=
  if Disjoint x (comp color j) then (v x + v (x ∪ comp color j)) / 2
  else if comp color j ⊆ x then (v (x \ comp color j) + v x + 1) / 2 else v x

theorem bal_lo {j : Fin c} {x : Finset (Fin n)} {v : Finset (Fin n) → ℕ}
    (h : Disjoint x (comp color j)) : bal color j v x = (v x + v (x ∪ comp color j)) / 2 := by
  simp [bal, h]

theorem bal_hi (onto : Function.Surjective color) {j : Fin c} {x : Finset (Fin n)}
    {v : Finset (Fin n) → ℕ} (h : Disjoint x (comp color j)) :
    bal color j v (x ∪ comp color j) = (v x + v (x ∪ comp color j) + 1) / 2 := by
  have h1 : ¬ Disjoint (x ∪ comp color j) (comp color j) := by
    rw [Finset.not_disjoint_iff]
    obtain ⟨i, hi⟩ := comp_ne color onto j
    exact ⟨i, mem_union_right _ hi, hi⟩
  simp only [bal, h1, if_false, subset_union_right, if_true, union_sdiff_cancel_right h]

theorem bal_mid {j : Fin c} {x : Finset (Fin n)} {v : Finset (Fin n) → ℕ}
    (h1 : ¬ Disjoint x (comp color j)) (h2 : ¬ comp color j ⊆ x) : bal color j v x = v x := by
  simp [bal, h1, h2]

theorem bal_ms (onto : Function.Surjective color) (j : Fin c) (v : Finset (Fin n) → ℕ)
    (z : Finset (Fin n)) : ms color (bal color j v) z = ms color v z := by
  unfold ms
  rw [sum_filter, sum_filter, regroup color onto j,
    regroup color onto j (fun x => if nm color x = z then v x else 0)]
  congr 1
  · apply sum_congr rfl
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [nm_union color hx, bal_lo color hx, bal_hi color onto hx]
    split_ifs <;> omega
  · apply sum_congr rfl
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [bal_mid color hx.1 hx.2]

theorem bal_fl (onto : Function.Surjective color) (j j' : Fin c) (v : Finset (Fin n) → ℕ) :
    fl color v j' ≤ fl color (bal color j v) j' := by
  by_cases hjj : j = j'
  · subst hjj
    unfold fl
    apply sum_le_sum
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [bal_lo color hx, bal_hi color onto hx]
    rw [min_def, min_def]
    split_ifs <;> omega
  · unfold fl
    rw [sum_filter, sum_filter,
      regroup color onto j (fun x => if Disjoint x (comp color j') then
        min (v x) (v (x ∪ comp color j')) else 0),
      regroup color onto j (fun x => if Disjoint x (comp color j') then
        min (bal color j v x) (bal color j v (x ∪ comp color j')) else 0)]
    have hd := comp_disj color hjj
    apply add_le_add
    · apply sum_le_sum
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      by_cases h' : Disjoint x (comp color j')
      · have h'' : Disjoint (x ∪ comp color j) (comp color j') := disjoint_union_left.2 ⟨h', hd⟩
        have hx' : Disjoint (x ∪ comp color j') (comp color j) :=
          disjoint_union_left.2 ⟨hx, hd.symm⟩
        have e : x ∪ comp color j ∪ comp color j' = x ∪ comp color j' ∪ comp color j :=
          union_right_comm _ _ _
        simp only [if_pos h', if_pos h'']
        rw [e, bal_lo color hx, bal_hi color onto hx, bal_lo color hx', bal_hi color onto hx']
        generalize v x = a
        generalize v (x ∪ comp color j) = b
        generalize v (x ∪ comp color j') = b'
        generalize v (x ∪ comp color j' ∪ comp color j) = d
        rw [min_def, min_def, min_def, min_def]
        split_ifs <;> omega
      · have h'' : ¬ Disjoint (x ∪ comp color j) (comp color j') :=
          fun hh => h' (Finset.disjoint_of_subset_left subset_union_left hh)
        simp [h', h'']
    · apply le_of_eq
      apply sum_congr rfl
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      split_ifs with h'
      · have hm : ¬ Disjoint (x ∪ comp color j') (comp color j) :=
          fun hh => hx.1 (Finset.disjoint_of_subset_left subset_union_left hh)
        have hm2 : ¬ comp color j ⊆ x ∪ comp color j' := by
          intro hs
          apply hx.2
          intro i hi
          rcases mem_union.1 (hs hi) with h1 | h1
          · exact h1
          · exact absurd h1 (Finset.disjoint_left.1 hd hi)
        rw [bal_mid color hx.1 hx.2, bal_mid color hm hm2]
      · rfl

theorem bal_near_self (onto : Function.Surjective color) (j : Fin c) (v : Finset (Fin n) → ℕ) :
    near color (bal color j v) j := by
  intro x hx
  rw [bal_lo color hx, bal_hi color onto hx]
  constructor <;> omega

theorem bal_near (onto : Function.Surjective color) {j j' : Fin c} (hjj : j' ≠ j)
    {v : Finset (Fin n) → ℕ} (hv : near color v j) : near color (bal color j' v) j := by
  intro x hx
  have hd := comp_disj color hjj
  by_cases h1 : Disjoint x (comp color j')
  · have h2 : Disjoint (x ∪ comp color j) (comp color j') := disjoint_union_left.2 ⟨h1, hd.symm⟩
    have h3 : Disjoint (x ∪ comp color j') (comp color j) := disjoint_union_left.2 ⟨hx, hd⟩
    have e : x ∪ comp color j ∪ comp color j' = x ∪ comp color j' ∪ comp color j :=
      union_right_comm _ _ _
    rw [bal_lo color h1, bal_lo color h2, e]
    have k1 := hv x hx
    have k2 := hv _ h3
    constructor <;> omega
  · by_cases h4 : comp color j' ⊆ x
    · obtain ⟨y, hyd, rfl⟩ : ∃ y, Disjoint y (comp color j') ∧ x = y ∪ comp color j' :=
        ⟨x \ comp color j', sdiff_disjoint, (sdiff_union_of_subset h4).symm⟩
      have hyj : Disjoint y (comp color j) := (disjoint_union_left.1 hx).1
      have hyj' : Disjoint (y ∪ comp color j) (comp color j') :=
        disjoint_union_left.2 ⟨hyd, hd.symm⟩
      have e : y ∪ comp color j' ∪ comp color j = y ∪ comp color j ∪ comp color j' :=
        union_right_comm _ _ _
      have k1 := hv y hyj
      have k2 := hv _ hx
      rw [e] at k2 ⊢
      rw [bal_hi color onto hyd, bal_hi color onto hyj']
      constructor <;> omega
    · have h5 : ¬ Disjoint (x ∪ comp color j) (comp color j') :=
        fun hh => h1 (Finset.disjoint_of_subset_left subset_union_left hh)
      have h6 : ¬ comp color j' ⊆ x ∪ comp color j := by
        intro hs
        apply h4
        intro i hi
        rcases mem_union.1 (hs hi) with k | k
        · exact k
        · exact absurd k (Finset.disjoint_left.1 hd hi)
      rw [bal_mid color h1 h4, bal_mid color h5 h6]
      exact hv x hx

noncomputable def balL : List (Fin c) → (Finset (Fin n) → ℕ) → (Finset (Fin n) → ℕ)
  | [], v => v
  | j :: l, v => bal color j (balL l v)

theorem balL_props (onto : Function.Surjective color) (v : Finset (Fin n) → ℕ) :
    ∀ l : List (Fin c), (∀ z, ms color (balL color l v) z = ms color v z) ∧
      (∀ j, fl color v j ≤ fl color (balL color l v) j) ∧ ∀ j ∈ l, near color (balL color l v) j
  | [] => ⟨fun _ => rfl, fun _ => le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | j :: l => by
    obtain ⟨h1, h2, h3⟩ := balL_props onto v l
    refine ⟨fun z => (bal_ms color onto j _ z).trans (h1 z),
      fun j' => (h2 j').trans (bal_fl color onto j j' _), ?_⟩
    intro j' hj'
    by_cases e : j' = j
    · subst e
      exact bal_near_self color onto _ _
    · exact bal_near color onto (fun h => e h.symm) (h3 j' (List.mem_of_ne_of_mem e hj'))

noncomputable def lift (L : ℕ) (M : Finset (Fin n) → ℕ) (x : Finset (Fin n)) : ℕ :=
  L / 2 ^ (fr color (nm color x)).card * M (nm color x)

theorem lift_pair {L : ℕ} {M : Finset (Fin n) → ℕ} {x : Finset (Fin n)} {j : Fin c}
    (h : Disjoint x (comp color j)) : lift color L M (x ∪ comp color j) = lift color L M x := by
  simp only [lift, nm_union color h]

theorem orbit_card (onto : Function.Surjective color) (z : Finset (Fin n)) (hz : nm color z = z) :
    (univ.filter (fun x => nm color x = z)).card = 2 ^ (fr color z).card := by
  have e : univ.filter (fun x => nm color x = z) =
      (fr color z).powerset.image (fun T => z ∪ U color T) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · intro hx
      refine ⟨tt color x, hx ▸ tt_fr color x, ?_⟩
      rw [← hx]
      exact (dec color x).symm
    · rintro ⟨T, hT, rfl⟩
      rw [nm_orbit color z T hT, hz]
  have key : ∀ S : Finset (Fin c), S ⊆ fr color z → ∀ j, j ∈ S ↔ comp color j ⊆ z ∪ U color S := by
    intro S hS j
    constructor
    · intro hj i hi
      apply mem_union_right
      simp [U, (mem_comp color).1 hi, hj]
    · intro hs
      by_contra hj
      obtain ⟨i, hi⟩ := comp_ne color onto j
      have hsub : comp color j ⊆ z := by
        intro k hk
        rcases mem_union.1 (hs hk) with h1 | h1
        · exact h1
        · simp [U, (mem_comp color).1 hk] at h1
          exact absurd h1 hj
      have hiz : i ∈ nm color z := by rw [hz]; exact hsub hi
      rw [mem_nm, (mem_comp color).1 hi] at hiz
      exact hiz.2 hsub
  rw [e, card_image_of_injOn, card_powerset]
  intro T hT T' hT' h
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hT hT'
  ext j
  rw [key T hT, key T' hT']
  simp only at h
  rw [h]

theorem lift_ms (onto : Function.Surjective color) (M : Finset (Fin n) → ℕ)
    (hM : ∀ z, nm color z ≠ z → M z = 0) (z : Finset (Fin n)) :
    ms color (lift color (2 ^ c) M) z = 2 ^ c * M z := by
  unfold ms lift
  have h : ∀ x ∈ univ.filter (fun x => nm color x = z),
      2 ^ c / 2 ^ (fr color (nm color x)).card * M (nm color x) =
        2 ^ c / 2 ^ (fr color z).card * M z := by
    intro x hx
    rw [(mem_filter.1 hx).2]
  rw [sum_congr rfl h, sum_const, smul_eq_mul]
  by_cases hz : nm color z = z
  · have hle : (fr color z).card ≤ c := by simpa using card_le_univ (fr color z)
    rw [orbit_card color onto z hz, ← mul_assoc, Nat.mul_div_cancel' (pow_dvd_pow 2 hle)]
  · rw [hM z hz]
    simp

def Dep (f : Finset (Fin n) → Bool) : Prop := ∃ j0 : Fin c, ∀ x j, Disjoint x (comp color j) →
  (j = j0 → f x = f ∅ ∧ f (x ∪ comp color j) = f (comp color j)) ∧
  (j ≠ j0 → f (x ∪ comp color j) = f x)

noncomputable def dl (f : Finset (Fin n) → Bool) (j : Fin c) : ℤ :=
  ((f (comp color j)).toNat : ℤ) - ((f ∅).toNat : ℤ)

theorem dl_local {f : Finset (Fin n) → Bool} (hf : Dep color f) {x : Finset (Fin n)} {j : Fin c}
    (h : Disjoint x (comp color j)) :
    dl color f j = ((f (x ∪ comp color j)).toNat : ℤ) - ((f x).toNat : ℤ) := by
  obtain ⟨j0, hj⟩ := hf
  by_cases e : j = j0
  · obtain ⟨h1, h2⟩ := (hj x j h).1 e
    rw [dl, h1, h2]
  · have h1 := (hj x j h).2 e
    have h2 := (hj ∅ j (Finset.disjoint_empty_left _)).2 e
    rw [empty_union] at h2
    rw [dl, h1, h2]
    ring

theorem bool_fact (a0 a1 b0 b1 : Bool) :
    (((a1.toNat : ℤ) - a0.toNat = b1.toNat - b0.toNat) → (a1 = b1 ↔ a0 = b0)) ∧
    (((a1.toNat : ℤ) - a0.toNat ≠ b1.toNat - b0.toNat) → a0 ≠ b0 ∨ a1 ≠ b1) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

theorem same_orbit {f g : Finset (Fin n) → Bool} (hf : Dep color f) (hg : Dep color g)
    (hd : dl color f = dl color g) (x : Finset (Fin n)) :
    (f x = g x ↔ f (nm color x) = g (nm color x)) := by
  let v : Finset (Fin n) → ℕ := fun y => if f y = g y then 0 else 1
  have hv : ∀ j y, Disjoint y (comp color j) →
      v (y ∪ comp color j) ≤ v y + 0 ∧ v y ≤ v (y ∪ comp color j) + 0 := by
    intro j y hy
    have k := (bool_fact (f y) (f (y ∪ comp color j)) (g y) (g (y ∪ comp color j))).1
      (by rw [← dl_local color hf hy, ← dl_local color hg hy, hd])
    by_cases h1 : f y = g y
    · have h2 := k.2 h1
      simp [v, h1, h2]
    · have h2 : ¬ f (y ∪ comp color j) = g (y ∪ comp color j) := fun h => h1 (k.1 h)
      simp [v, h1, h2]
  have p := path color v 0 hv (nm color x) (tt color x) (tt_fr color x)
  rw [← dec color x] at p
  obtain ⟨p1, p2⟩ := p
  by_cases h1 : f x = g x <;> by_cases h2 : f (nm color x) = g (nm color x) <;>
    simp [v, h1, h2] at p1 p2 ⊢

theorem gap_eq {f g : Finset (Fin n) → Bool} (hf : Dep color f) (hg : Dep color g)
    (hd : dl color f = dl color g) (w : Finset (Fin n) → ℕ) :
    gp w f g = ∑ z ∈ univ.filter (fun z => f z ≠ g z), ms color w z := by
  rw [mass_sum]
  unfold gp
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact not_congr (same_orbit color hf hg hd x)

theorem gap_flip (onto : Function.Surjective color) {f g : Finset (Fin n) → Bool}
    (hf : Dep color f) (hg : Dep color g) {j : Fin c} (hne : dl color f j ≠ dl color g j)
    (w : Finset (Fin n) → ℕ) : fl color w j ≤ gp w f g := by
  unfold gp fl
  have e := regroup color onto j (fun x => if f x ≠ g x then w x else 0)
  rw [← sum_filter] at e
  rw [e]
  refine le_trans ?_ (Nat.le_add_right _ _)
  apply sum_le_sum
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  have k := (bool_fact (f x) (f (x ∪ comp color j)) (g x) (g (x ∪ comp color j))).2
    (by rw [← dl_local color hf hx, ← dl_local color hg hx]; exact hne)
  rcases k with k | k
  · simp only [if_pos k]
    exact le_trans (min_le_left _ _) (Nat.le_add_right _ _)
  · simp only [if_pos k]
    exact le_trans (min_le_right _ _) (Nat.le_add_left _ _)

theorem dep_two (f : Finset (Fin n) → Bool) (a b : Fin n) (hab : color a = color b)
    (φ : Bool → Bool → Bool) (hf : ∀ x, f x = φ (decide (a ∈ x)) (decide (b ∈ x))) :
    Dep color f := by
  refine ⟨color a, fun x j h => ⟨fun e => ?_, fun e => ?_⟩⟩
  · subst e
    have ha : a ∈ comp color (color a) := (mem_comp color).2 rfl
    have hb : b ∈ comp color (color a) := (mem_comp color).2 hab.symm
    have ha' : a ∉ x := fun h' => Finset.disjoint_left.1 h h' ha
    have hb' : b ∉ x := fun h' => Finset.disjoint_left.1 h h' hb
    simp [hf, ha, hb, ha', hb']
  · have ha : a ∉ comp color j := fun h' => e ((mem_comp color).1 h').symm
    have hb : b ∉ comp color j := fun h' => e (((mem_comp color).1 h').symm.trans hab.symm)
    simp [hf, ha, hb]

theorem dep_const (hc : 0 < c) (f : Finset (Fin n) → Bool) (b : Bool) (hf : ∀ x, f x = b) :
    Dep color f :=
  ⟨⟨0, hc⟩, fun x j _ => ⟨fun _ => by simp [hf], fun _ => by simp [hf]⟩⟩

theorem lift_le (onto : Function.Surjective color) (M : Finset (Fin n) → ℕ)
    (hM : ∀ z, nm color z ≠ z → M z = 0) (k : ℕ) (v : Finset (Fin n) → ℕ)
    (hv : ∀ j, near color v j) (hms : ∀ z, ms color v z = (k + 2 ^ c) * M z)
    (hk : 2 ^ c * (2 * c) ≤ k) (x : Finset (Fin n)) : lift color (2 ^ c) M x ≤ v x := by
  have hv' : ∀ j y, Disjoint y (comp color j) →
      v (y ∪ comp color j) ≤ v y + 1 ∧ v y ≤ v (y ∪ comp color j) + 1 := fun j y h => hv j y h
  by_cases hMz : M (nm color x) = 0
  · simp [lift, hMz]
  have hz : nm color (nm color x) = nm color x := by
    by_contra h
    exact hMz (hM _ h)
  have hcard : ∀ y : Finset (Fin n), (tt color y).card ≤ c := fun y => by
    simpa using card_le_univ (tt color y)
  have hp : ∀ y ∈ univ.filter (fun y => nm color y = nm color x), v y ≤ v x + 2 * c := by
    intro y hy
    have hy' := (mem_filter.1 hy).2
    have p1 := path color v 1 hv' (nm color y) (tt color y) (tt_fr color y)
    have p2 := path color v 1 hv' (nm color x) (tt color x) (tt_fr color x)
    rw [← dec color y] at p1
    rw [← dec color x] at p2
    rw [hy'] at p1
    have := hcard y
    have := hcard x
    omega
  have hsum := sum_le_card_nsmul _ _ _ hp
  rw [smul_eq_mul, orbit_card color onto _ hz] at hsum
  have hms' := hms (nm color x)
  unfold ms at hms'
  rw [hms'] at hsum
  have hle : (fr color (nm color x)).card ≤ c := by
    simpa using card_le_univ (fr color (nm color x))
  obtain ⟨q, hq⟩ := pow_dvd_pow 2 hle
  have hpos : 0 < 2 ^ (fr color (nm color x)).card := by positivity
  have hqv : 2 ^ c / 2 ^ (fr color (nm color x)).card = q := by
    rw [hq, Nat.mul_div_cancel_left _ hpos]
  unfold lift
  rw [hqv]
  by_contra hlt
  rw [not_le] at hlt
  have h5 : 2 ^ (fr color (nm color x)).card * (2 * c) ≤ 2 ^ c * (2 * c) :=
    Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) ⟨q, hq⟩)
  generalize 2 ^ (fr color (nm color x)).card = s at *
  generalize M (nm color x) = m at *
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hMz
  have h1 : s * (v x + 1) ≤ s * (q * m) := Nat.mul_le_mul_left s hlt
  have h2 : s * (q * m) = 2 ^ c * m := by rw [hq, mul_assoc]
  have h3 : (k + 2 ^ c) * m = k * m + 2 ^ c * m := add_mul _ _ _
  have h4 : s * (v x + 2 * c) + s = s * (v x + 1) + s * (2 * c) := by ring
  have h6 : k ≤ k * m := Nat.le_mul_of_pos_right k hm
  omega

end PEqualNP.Outside.L_meta_56939_aux

namespace PEqualNP.Outside.L_meta_56939_aux
open Finset
open scoped Classical

variable {n c : ℕ} (color : Fin n → Fin c)

theorem fl_lift (L : ℕ) (M : Finset (Fin n) → ℕ) (j : Fin c) :
    2 * fl color (lift color L M) j = ps color (lift color L M) j := by
  unfold fl ps
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  rw [lift_pair color hx, min_self]
  ring

theorem fl_add (w u : Finset (Fin n) → ℕ) (j : Fin c) :
    fl color w j + fl color u j ≤ fl color (fun x => w x + u x) j := by
  unfold fl
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  dsimp only
  rw [min_def, min_def, min_def]
  split_ifs <;> omega

theorem fl_sub (w u v : Finset (Fin n) → ℕ) (hu : ∀ x j, Disjoint x (comp color j) →
    u (x ∪ comp color j) = u x) (h : ∀ x, w x + u x = v x) (j : Fin c) :
    fl color w j + fl color u j = fl color v j := by
  unfold fl
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  rw [hu x j hx, ← h x, ← h (x ∪ comp color j), hu x j hx, min_self, min_add_add_right]

theorem ms_add (w u : Finset (Fin n) → ℕ) (z : Finset (Fin n)) :
    ms color (fun x => w x + u x) z = ms color w z + ms color u z := by
  unfold ms
  rw [sum_add_distrib]

theorem supp_fl (w : Finset (Fin n) → ℕ) (j : Fin c) :
    ((univ.filter (fun u => 0 < w u)).filter (fun u => Disjoint u (comp color j) ∧
      u ∪ comp color j ∈ univ.filter (fun u => 0 < w u))).sum
        (fun u => min (w u) (w (u ∪ comp color j))) = fl color w j := by
  unfold fl
  rw [filter_filter, sum_filter, sum_filter]
  apply sum_congr rfl
  intro x _
  simp only [mem_filter, mem_univ, true_and]
  by_cases h1 : Disjoint x (comp color j)
  · by_cases h2 : 0 < w x
    · by_cases h3 : 0 < w (x ∪ comp color j)
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, Nat.eq_zero_of_not_pos h3]
    · simp [h1, h2, Nat.eq_zero_of_not_pos h2]
  · simp [h1]

theorem supp_gp (w : Finset (Fin n) → ℕ) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ((univ.filter (fun u => 0 < w u)).filter P).sum w = (univ.filter P).sum w := by
  rw [filter_filter, sum_filter, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h2 : 0 < w x
  · simp [h2]
  · simp [h2, Nat.eq_zero_of_not_pos h2]

theorem word_inj {f g : (Fin n → Bool) → Bool}
    (h : PEqualNP.GraphSampleDistance.asWord f = PEqualNP.GraphSampleDistance.asWord g) : f = g := by
  funext y
  have := congrFun h (univ.filter (fun i => y i = true))
  simp only [PEqualNP.GraphSampleDistance.asWord, mem_filter, mem_univ, true_and,
    decide_eq_true_eq] at this
  simpa using this

end PEqualNP.Outside.L_meta_56939_aux

open PEqualNP PEqualNP.Outside.L_meta_56939_aux Finset in
theorem PEqualNP.Outside.L_meta_56939 : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let canonMass := fun (w : W → Nat) (z : W) =>
    (Finset.univ.filter (fun x : W => norm x = z)).sum w
  let comparable := fun (f g : W → Bool) =>
    f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) ∧ delta f = delta g
  let dist := fun (M : W → Nat) (f g : W → Bool) =>
    (Finset.univ.filter (fun z : W => f z ≠ g z)).sum M
  let low := fun j : Fin c => Finset.univ.filter (fun x : W => Disjoint x (comp j))
  let neutral := fun (M : W → Nat) (j : Fin c) => (low j).sum M
  0 < c → ∀ (M : W → Nat), (∀ z, norm z ≠ z → M z = 0) →
    ∀ B : Nat, (∀ j, B ≤ neutral M j) →
    (∀ f g, comparable f g → B ≤ 2*dist M f g) →
    ((∃ j, neutral M j = B) ∨ (∃ f g, comparable f g ∧ 2*dist M f g = B)) →
    let L := 2^c
    let H := 2^n
    let attains := fun k D : Nat => ∃ w : W → Nat, (∀ z, canonMass w z = k*M z) ∧ valid D w
    (∀ k D, attains k D → 2*D ≤ k*B) ∧ attains L (L*B/2) ∧
      ∀ k, H*(n*(H+1)+2) ≤ k → ∀ D, attains (k+L) (D+L*B/2) ↔ attains k D := by
  classical
  intro n c E color sorted onto part
  intro W' bit' neg' same' raw' need' keeps' valid' comp' norm' delta' canonMass' comparable' dist'
    low' neutral' hc M hM B hB1 hB2 hB3
  dsimp only
  have hcol : ∀ e ∈ E, color e.1 = color e.2 := by
    intro e he
    have h := ((part (comp color (color e.1))).2 (fun i j h => by
      simp only [comp, mem_filter, mem_univ, true_and, h])) e he
    have h2 : color e.2 = color e.1 := by simpa [comp] using h
    exact h2.symm
  have hcomp : ∀ j, comp' j = comp color j := by
    intro j
    ext i
    simp [comp', comp]
  have hnorm : ∀ x, norm' x = nm color x := by
    intro x
    ext i
    simp [norm', nm, hcomp]
  have hms : ∀ w z, canonMass' w z = ms color w z := by
    intro w z
    simp only [canonMass', ms]
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp [hnorm]
  have hneu : ∀ (w : W' → ℕ) j,
      neutral' w j = ∑ z ∈ univ.filter (fun z => Disjoint z (comp color j)), w z := by
    intro w j
    simp only [neutral', low']
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp [hcomp]
  have hdist : ∀ (w : W' → ℕ) f g, dist' w f g = ∑ z ∈ univ.filter (fun z => f z ≠ g z), w z := by
    intro w f g
    simp only [dist']
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp
  have hdel : ∀ f, delta' f = dl color f := by
    intro f
    funext j
    simp only [delta', dl, hcomp]
  have hM' : ∀ z, nm color z ≠ z → M z = 0 := fun z h => hM z (by rw [hnorm]; exact h)
  have hdep : ∀ f, (f ∈ need' ∨ f ∈ raw') → Dep color f := by
    intro f hf
    rcases hf with hf | hf
    · simp only [need', mem_union, mem_image, mem_univ, true_and] at hf
      rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · exact dep_two color _ i i rfl (fun p _ => !p) (fun x => by
          by_cases ha : i ∈ x <;> simp [neg', bit', ha])
      · exact dep_two color _ e.1 e.2 (hcol e he) (fun p q => !p && !q) (fun x => by
          by_cases ha : e.1 ∈ x <;> by_cases hb : e.2 ∈ x <;> simp [neg', bit', ha, hb])
      · exact dep_two color _ e.1 e.2 (hcol e he) (fun p q => p && !q) (fun x => by
          by_cases ha : e.1 ∈ x <;> by_cases hb : e.2 ∈ x <;> simp [neg', bit', ha, hb])
      · exact dep_two color _ e.1 e.2 (hcol e he) (fun p q => !p && q) (fun x => by
          by_cases ha : e.1 ∈ x <;> by_cases hb : e.2 ∈ x <;> simp [neg', bit', ha, hb])
    · simp only [raw', mem_union, mem_image, mem_univ, true_and, mem_insert, mem_singleton] at hf
      rcases hf with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · exact dep_const color hc _ false (fun _ => rfl)
      · exact dep_const color hc _ true (fun _ => rfl)
      · exact dep_two color _ i i rfl (fun p _ => p) (fun x => by
          by_cases ha : i ∈ x <;> simp [bit', ha])
      · exact dep_two color _ e.1 e.2 (hcol e he) (fun p q => p == q) (fun x => by
          by_cases ha : e.1 ∈ x <;> by_cases hb : e.2 ∈ x <;> simp [same', bit', ha, hb])
      · exact dep_two color _ e.1 e.2 (hcol e he) (fun p q => !(p == q)) (fun x => by
          by_cases ha : e.1 ∈ x <;> by_cases hb : e.2 ∈ x <;> simp [same', bit', ha, hb])
  have bitEq (i : Fin n) (x : W') : bit' i x = GraphSeedSamples.bit i x := by
    dsimp only [bit', GraphSeedSamples.bit]; congr 1
  have negEq (i : Fin n) : neg' i = GraphSeedSamples.inv i := by
    funext x; by_cases h : i ∈ x <;> simp [neg', bit', GraphSeedSamples.inv, h]
  have sameEq (e : Fin n × Fin n) : same' e = GraphSeedSamples.same e := by
    funext x
    by_cases h : e.1 ∈ x <;> by_cases k : e.2 ∈ x <;> simp [same', bit', GraphSeedSamples.same, h, k]
  have valEq (i : Fin n) (x : W') (dec : Decidable (i ∈ x)) : @decide _ dec = bit' i x := by
    dsimp only [bit']; congr 1
  have valN (i : Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.neg i) =
      (fun x => !bit' i x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.neg]
    simp only [valEq]
  have valZ (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.zz e) =
      (fun x => !bit' e.1 x && !bit' e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.zz]
    simp only [valEq]
  have valO (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.oz e) =
      (fun x => bit' e.1 x && !bit' e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.oz]
    simp only [valEq]
  have valT (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.zo e) =
      (fun x => !bit' e.1 x && bit' e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.zo]
    simp only [valEq]
  have valP (i : Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.pos i) = bit' i := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.pos]
    simp only [valEq]
  have valE (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.eqBit e) =
      same' e := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.eqBit, same']
    simp only [valEq]
    cases bit' e.1 x <;> cases bit' e.2 x <;> simp
  have valX (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.xorBit e) =
      (fun x => !(same' e x)) := by
    funext x
    dsimp only [GraphSampleDistance.asWord, GraphInversionSeeds.xorBit, same']
    simp only [valEq]
    cases bit' e.1 x <;> cases bit' e.2 x <;> simp
  have reqEq : GraphSampleDistance.req E = need' := by
    ext f
    simp only [GraphSampleDistance.req, GraphInversionSeeds.target, Finset.image_union,
      Finset.image_image, Function.comp_def, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, need', neg', valN, valZ, valO, valT]
  have rawEq : (GraphInversionSeeds.raw E).image GraphSampleDistance.asWord = raw' := by
    ext f
    simp only [GraphInversionSeeds.raw, Finset.image_union, Finset.image_image, Function.comp_def,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, raw', valP, valE, valX,
      Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
    rfl
  have keepEq (A : Finset W') : keeps' A ↔ GraphSampleDistance.keeps A E color := by
    unfold keeps' GraphSampleDistance.keeps
    apply forall_congr'; intro S
    apply forall_congr'; intro p
    dsimp only
    generalize hl : Finset.toList _ = actual
    have eq : actual = GraphSampleDistance.wire E S := by
      rw [← hl]
      congr 1
      ext f
      simp only [raw', GraphSeedSamples.bank, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and,
        funext (fun i => funext (bitEq i)), funext negEq, funext sameEq, GraphSeedSamples.cross]
      rfl
    rw [eq]
    simp only [GraphSampleDistance.fitsAt, reqEq, GraphSeedSamples.cover]
    rfl
  have hA : ∀ (d : ℕ) (w : W' → ℕ), valid' (d+1) w ↔ ∀ lost : W' → ℕ,
      (univ.filter (fun u => 0 < w u)).sum lost ≤ d →
        GraphSampleDistance.keeps ((univ.filter (fun u => 0 < w u)).filter
          (fun u => lost u < w u)) E color := by
    intro d w
    constructor
    · intro hv lost hl
      let lost' : W' → ℕ := fun u => if 0 < w u then lost u else 0
      have e2 : ∑ x, lost' x = (univ.filter (fun u => 0 < w u)).sum lost := by
        simp only [lost']
        rw [← sum_filter]
      have h1 := (keepEq _).1 (hv lost' (by omega))
      convert h1 using 1
      ext u
      simp only [mem_filter, mem_univ, true_and, lost']
      split_ifs with h <;> omega
    · intro h lost hl
      have h1 := h lost (le_trans (sum_le_sum_of_subset (filter_subset _ _)) (by omega))
      apply (keepEq _).2
      convert h1 using 1
      ext u
      simp only [mem_filter, mem_univ, true_and]
      omega
  have hvalid : ∀ D (w : W' → ℕ), valid' D w ↔ D = 0 ∨ ((∀ j, D ≤ fl color w j) ∧
      (∀ f ∈ need', ∀ g ∈ need', f ≠ g → D ≤ gp w f g) ∧
      (∀ f ∈ need', ∀ g ∈ raw', D ≤ gp w f g)) := by
    intro D w
    rcases D with _ | d
    · simp only [true_or, iff_true]
      intro lost hl
      omega
    · rw [hA]
      have cr := GraphSampleDistance.criterion n c E color onto sorted part
        (univ.filter (fun u => 0 < w u)) w d (fun u hu => (mem_filter.1 hu).2)
      have cr' : (∀ lost : W' → ℕ, (univ.filter (fun u => 0 < w u)).sum lost ≤ d →
          GraphSampleDistance.keeps ((univ.filter (fun u => 0 < w u)).filter
            (fun u => lost u < w u)) E color) ↔
          ((∀ j, d < ((univ.filter (fun u => 0 < w u)).filter (fun u =>
            Disjoint u (GraphSeedSamples.block color j) ∧
              u ∪ GraphSeedSamples.block color j ∈ univ.filter (fun u => 0 < w u))).sum
                (fun u => min (w u) (w (u ∪ GraphSeedSamples.block color j)))) ∧
          (∀ f ∈ GraphInversionSeeds.target E, ∀ g ∈ GraphInversionSeeds.target E, f ≠ g →
            d < ((univ.filter (fun u => 0 < w u)).filter (fun u =>
              GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u)).sum w) ∧
          ∀ f ∈ GraphInversionSeeds.target E, ∀ g ∈ GraphInversionSeeds.raw E,
            d < ((univ.filter (fun u => 0 < w u)).filter (fun u =>
              GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u)).sum w) := cr
      rw [cr']
      have e1 : ∀ j, ((univ.filter (fun u => 0 < w u)).filter (fun u =>
            Disjoint u (GraphSeedSamples.block color j) ∧
              u ∪ GraphSeedSamples.block color j ∈ univ.filter (fun u => 0 < w u))).sum
                (fun u => min (w u) (w (u ∪ GraphSeedSamples.block color j))) = fl color w j :=
        fun j => supp_fl color w j
      have e2 : ∀ f g : (Fin n → Bool) → Bool, ((univ.filter (fun u => 0 < w u)).filter (fun u =>
          GraphSampleDistance.asWord f u ≠ GraphSampleDistance.asWord g u)).sum w =
            gp w (GraphSampleDistance.asWord f) (GraphSampleDistance.asWord g) :=
        fun f g => supp_gp w _
      simp only [e1, e2]
      have tr1 : (∀ f ∈ GraphInversionSeeds.target E, ∀ g ∈ GraphInversionSeeds.target E, f ≠ g →
          d < gp w (GraphSampleDistance.asWord f) (GraphSampleDistance.asWord g)) ↔
          (∀ f ∈ need', ∀ g ∈ need', f ≠ g → d + 1 ≤ gp w f g) := by
        rw [← reqEq]
        simp only [GraphSampleDistance.req, mem_image]
        constructor
        · rintro h _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ ne
          have := h f hf g hg (fun e => ne (by rw [e]))
          omega
        · intro h f hf g hg ne
          have := h _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ (fun e => ne (word_inj e))
          omega
      have tr2 : (∀ f ∈ GraphInversionSeeds.target E, ∀ g ∈ GraphInversionSeeds.raw E,
          d < gp w (GraphSampleDistance.asWord f) (GraphSampleDistance.asWord g)) ↔
          (∀ f ∈ need', ∀ g ∈ raw', d + 1 ≤ gp w f g) := by
        rw [← reqEq, ← rawEq]
        simp only [GraphSampleDistance.req, mem_image]
        constructor
        · rintro h _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
          have := h f hf g hg
          omega
        · intro h f hf g hg
          have := h _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
          omega
      rw [tr1, tr2]
      have hn0 : d + 1 ≠ 0 := by omega
      simp only [hn0, false_or]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨fun j => by have := a j; omega, b⟩
      · rintro ⟨a, b⟩
        exact ⟨fun j => by have := a j; omega, b⟩
  have hgp : ∀ k (w : W' → ℕ), (∀ z, ms color w z = k * M z) → ∀ f g, comparable' f g →
      gp w f g = k * dist' M f g := by
    intro k w hw f g hfg
    obtain ⟨hf, hg, hd⟩ := hfg
    have df := hdep f (Or.inl hf)
    have dg : Dep color g := by
      rcases hg with hg | hg
      · exact hdep g (Or.inr hg)
      · exact hdep g (Or.inl hg.1)
    rw [gap_eq color df dg (by rw [← hdel, ← hdel]; exact hd), hdist, mul_sum]
    exact sum_congr rfl (fun z _ => hw z)
  have crit : ∀ k (w : W' → ℕ), (∀ z, ms color w z = k * M z) → ∀ D, (valid' D w ↔
      D = 0 ∨ ((∀ j, D ≤ fl color w j) ∧ ∀ f g, comparable' f g → D ≤ k * dist' M f g)) := by
    intro k w hw D
    rw [hvalid]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · right
        refine ⟨h1, fun f g hfg => ?_⟩
        rw [← hgp k w hw f g hfg]
        obtain ⟨hf, hg, _⟩ := hfg
        rcases hg with hg | hg
        · exact h3 f hf g hg
        · exact h2 f hf g hg.1 hg.2
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · right
        have gen : ∀ f g, Dep color f → Dep color g → (delta' f = delta' g → D ≤ gp w f g) →
            D ≤ gp w f g := by
          intro f g df dg hcmp
          by_cases hd : delta' f = delta' g
          · exact hcmp hd
          · rw [hdel, hdel] at hd
            obtain ⟨j, hj⟩ := Function.ne_iff.1 hd
            exact le_trans (h1 j) (gap_flip color onto df dg hj w)
        refine ⟨h1, fun f hf g hg ne => ?_, fun f hf g hg => ?_⟩
        · exact gen f g (hdep f (Or.inl hf)) (hdep g (Or.inl hg)) (fun hd => by
            rw [hgp k w hw f g ⟨hf, Or.inr ⟨hg, ne⟩, hd⟩]
            exact h2 f g ⟨hf, Or.inr ⟨hg, ne⟩, hd⟩)
        · exact gen f g (hdep f (Or.inl hf)) (hdep g (Or.inr hg)) (fun hd => by
            rw [hgp k w hw f g ⟨hf, Or.inl hg, hd⟩]
            exact h2 f g ⟨hf, Or.inl hg, hd⟩)
  have hps : ∀ k (w : W' → ℕ), (∀ z, ms color w z = k * M z) → ∀ j,
      ps color w j = k * neutral' M j := by
    intro k w hw j
    rw [ps_eq color onto, hneu, mul_sum]
    exact sum_congr rfl (fun z _ => hw z)
  simp only [hms]
  have part1 : ∀ k D, (∃ w : W' → ℕ, (∀ z, ms color w z = k * M z) ∧ valid' D w) →
      2 * D ≤ k * B := by
    rintro k D ⟨w, hw, hv⟩
    rcases (crit k w hw D).1 hv with h0 | ⟨hf, hcmp⟩
    · simp [h0]
    · rcases hB3 with ⟨j, hj⟩ | ⟨f, g, hfg, hfgB⟩
      · have h1 := fl_ps color w j
        rw [hps k w hw j, hj] at h1
        have := hf j
        omega
      · have := hcmp f g hfg
        calc 2 * D ≤ 2 * (k * dist' M f g) := by omega
          _ = k * B := by rw [← hfgB]; ring
  let u := lift color (2 ^ c) M
  have hu : ∀ z, ms color u z = 2 ^ c * M z := lift_ms color onto M hM'
  have hcpos : 2 ^ c = 2 * 2 ^ (c - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hLB : 2 * (2 ^ c * B / 2) = 2 ^ c * B := by
    rw [hcpos, mul_assoc]
    omega
  have hufl : ∀ j, 2 * fl color u j = 2 ^ c * neutral' M j := fun j =>
    (fl_lift color (2 ^ c) M j).trans (hps _ u hu j)
  have hudl : ∀ j, 2 ^ c * B / 2 ≤ fl color u j := by
    intro j
    have h1 := hufl j
    have h2 : 2 ^ c * B ≤ 2 ^ c * neutral' M j := Nat.mul_le_mul_left _ (hB1 j)
    omega
  have hudd : ∀ f g, comparable' f g → 2 ^ c * B / 2 ≤ 2 ^ c * dist' M f g := by
    intro f g hfg
    have h2 : 2 ^ c * B ≤ 2 ^ c * (2 * dist' M f g) := Nat.mul_le_mul_left _ (hB2 f g hfg)
    have h3 : 2 ^ c * (2 * dist' M f g) = 2 * (2 ^ c * dist' M f g) := by ring
    omega
  refine ⟨part1, ⟨u, hu, (crit _ u hu _).2 (Or.inr ⟨hudl, hudd⟩)⟩, ?_⟩
  intro k hk D
  have hcn : c ≤ n := by
    simpa using Fintype.card_le_of_surjective color onto
  have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hkH : 2 ^ n * 2 ≤ k := by
    refine le_trans (Nat.mul_le_mul_left _ ?_) hk
    omega
  have hkc : 2 ^ c * (2 * c) ≤ k := by
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hcn)
      (show 2 * c ≤ n * (2 ^ n + 1) + 2 by nlinarith)) hk
  constructor
  · rintro ⟨w', hw', hv'⟩
    have hp1 := part1 _ _ ⟨w', hw', hv'⟩
    obtain ⟨b1, b2, b3⟩ := balL_props color onto w' (List.finRange c)
    set v := balL color (List.finRange c) w'
    have hvn : ∀ j, near color v j := fun j => b3 j (List.mem_finRange j)
    have hvm : ∀ z, ms color v z = (k + 2 ^ c) * M z := fun z => (b1 z).trans (hw' z)
    have hle := lift_le color onto M hM' k v hvn hvm hkc
    let w : W' → ℕ := fun x => v x - u x
    have hwu : ∀ x, w x + u x = v x := fun x => Nat.sub_add_cancel (hle x)
    have hwm : ∀ z, ms color w z = k * M z := by
      intro z
      have h1 := ms_add color w u z
      have h2 : ms color (fun x => w x + u x) z = ms color v z := by
        simp only [hwu]
      rw [h2, hvm, hu, add_mul] at h1
      omega
    have hwf : ∀ j, fl color w j + fl color u j = fl color v j :=
      fl_sub color w u v (fun x j h => lift_pair color h) hwu
    refine ⟨w, hwm, (crit k w hwm D).2 ?_⟩
    rcases (crit _ w' hw' _).1 hv' with h0 | ⟨hf', _⟩
    · left
      omega
    · right
      have hD : 2 * D ≤ k * B := by
        rw [add_mul] at hp1
        omega
      constructor
      · intro j
        have e1 := hwf j
        have e2 := hufl j
        have e3 := b2 j
        have e4 := hf' j
        rcases Nat.eq_or_lt_of_le (hB1 j) with hj | hj
        · rw [← hj] at e2
          omega
        · have e5 := ps_fl color v j (hvn j)
          rw [hps _ v hvm j, add_mul] at e5
          have e6 : k * (B + 1) ≤ k * neutral' M j := Nat.mul_le_mul_left _ hj
          rw [mul_add, mul_one] at e6
          omega
      · intro f g hfg
        have h2 : k * B ≤ k * (2 * dist' M f g) := Nat.mul_le_mul_left _ (hB2 f g hfg)
        have h3 : k * (2 * dist' M f g) = 2 * (k * dist' M f g) := by ring
        omega
  · rintro ⟨w, hw, hv⟩
    have hw' : ∀ z, ms color (fun x => w x + u x) z = (k + 2 ^ c) * M z := by
      intro z
      rw [ms_add, hw, hu, add_mul]
    refine ⟨fun x => w x + u x, hw', (crit _ _ hw' _).2 (Or.inr ?_)⟩
    have ha := fl_add color w u
    rcases (crit k w hw D).1 hv with h0 | ⟨hf, hcmp⟩
    · subst h0
      refine ⟨fun j => ?_, fun f g hfg => ?_⟩
      · have := ha j
        have := hudl j
        omega
      · have := hudd f g hfg
        rw [add_mul]
        omega
    · refine ⟨fun j => ?_, fun f g hfg => ?_⟩
      · have := ha j
        have := hudl j
        have := hf j
        omega
      · have := hudd f g hfg
        have := hcmp f g hfg
        rw [add_mul]
        omega
