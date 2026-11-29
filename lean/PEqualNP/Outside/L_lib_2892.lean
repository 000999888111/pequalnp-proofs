import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2892_aux

def fee {n m : Nat} (a b : Fin m → Fin n) (w : Fin m → Nat) (S : Finset (Fin n)) : Nat :=
  ∑ e : Fin m, if a e ∈ S ∧ b e ∈ S then w e else 0

theorem no_cross {n m : Nat} (a b : Fin m → Fin n) (w : Fin m → Nat)
    (hw : ∀ e, 0 < w e) (X Y : Finset (Fin n))
    (hh : fee a b w (X ∪ Y) + fee a b w (X ∩ Y) ≤ fee a b w X + fee a b w Y)
    (e : Fin m) (haX : a e ∈ X) (haY : a e ∉ Y)
    (hbX : b e ∉ X) (hbY : b e ∈ Y) : False := by
  let charge (S : Finset (Fin n)) (i : Fin m) : Nat :=
    if a i ∈ S ∧ b i ∈ S then w i else 0
  have hle (i : Fin m) :
      charge X i + charge Y i ≤ charge (X ∪ Y) i + charge (X ∩ Y) i := by
    by_cases hax : a i ∈ X <;> by_cases hay : a i ∈ Y <;>
      by_cases hbx : b i ∈ X <;> by_cases hby : b i ∈ Y <;>
      simp [charge, Finset.mem_union, Finset.mem_inter, hax, hay, hbx, hby]
  have hlt : charge X e + charge Y e < charge (X ∪ Y) e + charge (X ∩ Y) e := by
    simpa [charge, Finset.mem_union, Finset.mem_inter, haX, haY, hbX, hbY] using hw e
  have hsum :
      Finset.univ.sum (fun i => charge X i + charge Y i) <
        Finset.univ.sum (fun i => charge (X ∪ Y) i + charge (X ∩ Y) i) :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨e, Finset.mem_univ e, hlt⟩
  exact (not_lt_of_ge hh) (by simpa only [fee, charge, Finset.sum_add_distrib] using hsum)

theorem rank_of_weight {n : Nat} (w : Fin n → Nat) :
    ∃ rank : Equiv.Perm (Fin n), ∀ u v, rank u ≤ rank v → w u ≤ w v := by
  classical
  let key (u : Fin n) : Nat := w u * n + u.val
  have key_lt {u v : Fin n} (h : w u < w v) : key u < key v := by
    have hu := u.isLt
    calc
      key u < w u * n + n := by
        change w u * n + u.val < w u * n + n
        omega
      _ = (w u + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ w v * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
      _ ≤ key v := by
        change w v * n ≤ w v * n + v.val
        omega
  have weight_le {u v : Fin n} (h : key u ≤ key v) : w u ≤ w v :=
    le_of_not_gt (fun hvu => (not_lt_of_ge h) (key_lt hvu))
  have key_injective : Function.Injective key := by
    intro u v h
    have hw : w u = w v :=
      le_antisymm (weight_le (le_of_eq h)) (weight_le (le_of_eq h.symm))
    change w u * n + u.val = w v * n + v.val at h
    rw [hw] at h
    exact Fin.ext (Nat.add_left_cancel h)
  let keys := (Finset.univ : Finset (Fin n)).image key
  have hcard : keys.card = n := by
    change ((Finset.univ : Finset (Fin n)).image key).card = n
    rw [Finset.card_image_of_injective _ key_injective, Finset.card_univ, Fintype.card_fin]
  let intoKeys (u : Fin n) : ↥keys :=
    ⟨key u, Finset.mem_image_of_mem key (Finset.mem_univ u)⟩
  have intoKeys_bijective : Function.Bijective intoKeys := by
    constructor
    · intro u v h
      exact key_injective (congrArg Subtype.val h)
    · intro y
      have hy : y.val ∈ (Finset.univ : Finset (Fin n)).image key := y.property
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hy
      exact ⟨u, Subtype.ext hu⟩
  let e := Equiv.ofBijective intoKeys intoKeys_bijective
  let ord := keys.orderIsoOfFin hcard
  refine ⟨e.trans ord.symm.toEquiv, ?_⟩
  intro u v huv
  change ord.symm (e u) ≤ ord.symm (e v) at huv
  have hk : e u ≤ e v := ord.symm.le_iff_le.mp huv
  change key u ≤ key v at hk
  exact weight_le hk

open scoped BigOperators in
def pay {m n : Nat} (a b : Fin m → Fin n) (rank : Equiv.Perm (Fin n))
    (c : Fin m → Nat) (S : Finset (Fin n)) : Nat :=
  ∑ e : Fin m, if (if rank (a e) ≤ rank (b e) then a e else b e) ∈ S then c e else 0

theorem pay_ge {m n : Nat} (a b : Fin m → Fin n) (rank : Equiv.Perm (Fin n))
    (c : Fin m → Nat) (S : Finset (Fin n)) : fee a b c S ≤ pay a b rank c S := by
  unfold fee pay
  apply Finset.sum_le_sum
  intro e _
  by_cases h : a e ∈ S ∧ b e ∈ S
  · rw [if_pos h]
    by_cases hr : rank (a e) ≤ rank (b e)
    · simp [hr, h.1]
    · simp [hr, h.2]
  · rw [if_neg h]
    exact Nat.zero_le _

theorem pay_modular {m n : Nat} (a b : Fin m → Fin n) (rank : Equiv.Perm (Fin n))
    (c : Fin m → Nat) (X Y : Finset (Fin n)) :
    pay a b rank c (X ∪ Y) + pay a b rank c (X ∩ Y) =
      pay a b rank c X + pay a b rank c Y := by
  simp only [pay, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  let v := if rank (a e) ≤ rank (b e) then a e else b e
  change (if v ∈ X ∪ Y then c e else 0) + (if v ∈ X ∩ Y then c e else 0) =
    (if v ∈ X then c e else 0) + (if v ∈ Y then c e else 0)
  by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;>
    simp [Finset.mem_union, Finset.mem_inter, hx, hy]

private noncomputable def column {n : Nat} (tight : Finset (Fin n) → Prop) (v : Fin n) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter (fun S => tight S ∧ v ∈ S)

private lemma mem_column {n : Nat} (tight : Finset (Fin n) → Prop) (v : Fin n)
    (S : Finset (Fin n)) : S ∈ column tight v ↔ tight S ∧ v ∈ S := by
  classical
  simp [column]

private lemma columns_nested {n m : Nat} (a b : Fin m → Fin n) (w : Fin m → Nat)
    (hw : ∀ e, 0 < w e) (F : Finset (Fin n) → Nat)
    (submodular : ∀ X Y, F (X ∪ Y) + F (X ∩ Y) ≤ F X + F Y)
    (majorizes : ∀ S, fee a b w S ≤ F S) (e : Fin m) :
    let tight := fun S => F S = fee a b w S
    column tight (a e) ⊆ column tight (b e) ∨ column tight (b e) ⊆ column tight (a e) := by
  classical
  let T : Finset (Fin n) → Prop := fun S => F S = fee a b w S
  change column T (a e) ⊆ column T (b e) ∨ column T (b e) ⊆ column T (a e)
  by_cases h : column T (a e) ⊆ column T (b e)
  · exact Or.inl h
  · obtain ⟨X, ha, hb⟩ := Finset.not_subset.mp h
    obtain ⟨htX,hax⟩ := (mem_column T (a e) X).1 ha
    have hbx : b e ∉ X := fun hx => hb ((mem_column T (b e) X).2 ⟨htX,hx⟩)
    apply Or.inr
    intro Y hY
    obtain ⟨htY,hby⟩ := (mem_column T (b e) Y).1 hY
    apply (mem_column T (a e) Y).2
    refine ⟨htY,?_⟩
    by_contra hay
    have hsum : fee a b w (X ∪ Y) + fee a b w (X ∩ Y) ≤ fee a b w X + fee a b w Y := by
      calc
        _ ≤ F (X ∪ Y) + F (X ∩ Y) := Nat.add_le_add (majorizes _) (majorizes _)
        _ ≤ F X + F Y := submodular X Y
        _ = _ := congrArg₂ (· + ·) htX htY
    exact no_cross a b w hw X Y hsum e hax hay hbx hby

private lemma subset_sorted {α : Type} {A B : Finset α} (h : A ⊆ B ∨ B ⊆ A)
    (hc : A.card ≤ B.card) : A ⊆ B := by
  rcases h with h | h
  · exact h
  · rw [Finset.eq_of_subset_of_card_le h hc]

private lemma exact_pay {n m : Nat} (a b : Fin m → Fin n) (w : Fin m → Nat)
    (hw : ∀ e, 0 < w e) (F : Finset (Fin n) → Nat)
    (submodular : ∀ X Y, F (X ∪ Y) + F (X ∩ Y) ≤ F X + F Y)
    (majorizes : ∀ S, fee a b w S ≤ F S) (rank : Equiv.Perm (Fin n))
    (sorted : ∀ u v, rank u ≤ rank v →
      (column (fun S => F S = fee a b w S) u).card ≤ (column (fun S => F S = fee a b w S) v).card)
    (S : Finset (Fin n)) (htS : F S = fee a b w S) (c : Fin m → Nat) :
    pay a b rank c S = fee a b c S := by
  let T : Finset (Fin n) → Prop := fun X => F X = fee a b w X
  unfold pay fee
  apply Finset.sum_congr rfl
  intro e _
  have hn : column T (a e) ⊆ column T (b e) ∨ column T (b e) ⊆ column T (a e) :=
    columns_nested a b w hw F submodular majorizes e
  have ht : (if rank (a e) ≤ rank (b e) then a e else b e) ∈ S ↔ a e ∈ S ∧ b e ∈ S := by
    split_ifs with h
    · have hl := subset_sorted hn (sorted _ _ h)
      exact ⟨fun ha => ⟨ha,((mem_column T (b e) S).1 (hl ((mem_column T (a e) S).2 ⟨htS,ha⟩))).2⟩,
        fun hf => hf.1⟩
    · have hl := subset_sorted hn.symm (sorted _ _ (le_of_not_ge h))
      exact ⟨fun hb => ⟨((mem_column T (a e) S).1 (hl ((mem_column T (b e) S).2 ⟨htS,hb⟩))).2,hb⟩,
        fun hf => hf.2⟩
  simp only [ht]

private lemma priceSolve {n m k : Nat} (a b : Fin m → Fin n) (w : Fin m → Nat) (hw : ∀ e, 0 < w e) :
    (∃ F : Fin k → Finset (Fin n) → Nat,
      (∀ j X Y, F j (X ∪ Y) + F j (X ∩ Y) ≤ F j X + F j Y) ∧
      (∀ j S, fee a b w S ≤ F j S) ∧ ∀ S, ∃ j, F j S = fee a b w S) ↔
    ∃ rank : Fin k → Equiv.Perm (Fin n),
      (∀ c j S, fee a b c S ≤ pay a b (rank j) c S) ∧
      ∀ S, ∃ j, ∀ c, pay a b (rank j) c S = fee a b c S := by
  classical
  constructor
  · rintro ⟨F,hsub,hdom,htight⟩
    choose rank hr using fun j : Fin k =>
      rank_of_weight (fun v : Fin n => (column (fun S => F j S = fee a b w S) v).card)
    refine ⟨rank,fun c j S => pay_ge a b (rank j) c S,?_⟩
    intro S
    obtain ⟨j,hj⟩ := htight S
    exact ⟨j,fun c => exact_pay a b w hw (F j) (hsub j) (hdom j) (rank j) (hr j) S hj c⟩
  · rintro ⟨rank,hdom,htight⟩
    refine ⟨fun j => pay a b (rank j) w,fun j X Y => (pay_modular a b (rank j) w X Y).le,hdom w,?_⟩
    intro S
    obtain ⟨j,hj⟩ := htight S
    exact ⟨j,hj w⟩

end PEqualNP.Outside.L_lib_2892_aux

open PEqualNP.Outside.L_lib_2892_aux in
theorem PEqualNP.Outside.L_lib_2892 : (∀ n m k : Nat, let V := Fin n
  ∀ (a b : Fin m → V) (w : Fin m → Nat), (∀ e, 0 < w e) →
    let fee := fun (c : Fin m → Nat) (S : Finset V) =>
      ∑ e : Fin m, if a e ∈ S ∧ b e ∈ S then c e else 0
    let pay := fun (rank : Equiv.Perm V) (c : Fin m → Nat) (S : Finset V) =>
      ∑ e : Fin m, if (if rank (a e) ≤ rank (b e) then a e else b e) ∈ S then c e else 0
    (∃ F : Fin k → Finset V → Nat,
      (∀ j X Y, F j (X ∪ Y) + F j (X ∩ Y) ≤ F j X + F j Y) ∧
      (∀ j S, fee w S ≤ F j S) ∧ ∀ S, ∃ j, F j S = fee w S) ↔
    ∃ rank : Fin k → Equiv.Perm V,
      (∀ c j S, fee c S ≤ pay (rank j) c S) ∧
      ∀ S, ∃ j, ∀ c, pay (rank j) c S = fee c S) := by
  intro n m k
  dsimp only
  intro a b w hw
  exact @priceSolve n m k a b w hw
