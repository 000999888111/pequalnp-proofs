import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2872_aux

def dig (D a j : ℕ) : Fin 3 :=
  if D ≤ 2 then (if a = 0 then 0 else 1) else if a ≤ j then 0 else if a = j + 1 then 1 else 2

lemma dig0 {D a j : ℕ} (hD : 3 ≤ D) (h : a ≤ j) : dig D a j = 0 := by
  unfold dig; rw [if_neg (by omega), if_pos h]
lemma dig1 {D a j : ℕ} (hD : 3 ≤ D) (h : a = j + 1) : dig D a j = 1 := by
  unfold dig; rw [if_neg (by omega), if_neg (by omega), if_pos h]
lemma dig2 {D a j : ℕ} (hD : 3 ≤ D) (h : j + 1 < a) : dig D a j = 2 := by
  unfold dig; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
lemma digS0 {D j : ℕ} (hD : D ≤ 2) : dig D 0 j = 0 := by
  unfold dig; rw [if_pos hD, if_pos rfl]
lemma digS1 {D a j : ℕ} (hD : D ≤ 2) (ha : a ≠ 0) : dig D a j = 1 := by
  unfold dig; rw [if_pos hD, if_neg ha]

lemma key3 {D p q r : ℕ} (hpq : p < q) (hqr : q < r) (hr : r < D) :
    ∃ j < max 1 (D - 2), dig D p j = 0 ∧ dig D q j = 1 ∧ dig D r j = 2 :=
  ⟨q - 1, by omega, dig0 (by omega) (by omega), dig1 (by omega) (by omega), dig2 (by omega) (by omega)⟩

lemma distinct3 {D a b c : ℕ} (ha : a < D) (hb : b < D) (hc : c < D)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ j < max 1 (D - 2), dig D a j ≠ dig D b j ∧ dig D a j ≠ dig D c j ∧ dig D b j ≠ dig D c j := by
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
  · obtain ⟨j, hj, x, y, z⟩ := key3 h1 h3 hc; exact ⟨j, hj, by simp [x, y, z]⟩
  · obtain ⟨j, hj, x, y, z⟩ := key3 h2 h3 hb; exact ⟨j, hj, by simp [x, y, z]⟩
  · omega
  · obtain ⟨j, hj, x, y, z⟩ := key3 h2 h1 hb; exact ⟨j, hj, by simp [x, y, z]⟩
  · obtain ⟨j, hj, x, y, z⟩ := key3 h1 h2 hc; exact ⟨j, hj, by simp [x, y, z]⟩
  · omega
  · obtain ⟨j, hj, x, y, z⟩ := key3 h3 h2 ha; exact ⟨j, hj, by simp [x, y, z]⟩
  · obtain ⟨j, hj, x, y, z⟩ := key3 h3 h1 ha; exact ⟨j, hj, by simp [x, y, z]⟩

lemma sep1 {D a b : ℕ} (ha : a < D) (hb : b < D) (hab : a ≠ b) :
    ∃ j < max 1 (D - 2), dig D a j ≠ dig D b j := by
  by_cases hD : D ≤ 2
  · refine ⟨0, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; rw [digS0 hD, digS1 hD (by omega)]; decide
    · rw [digS1 hD (by omega)]; have : b = 0 := by omega
      subst this; rw [digS0 hD]; decide
  push_neg at hD
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · by_cases hb' : b ≤ D - 2
    · exact ⟨b - 1, by omega, by rw [dig0 (by omega) (by omega), dig1 (by omega) (by omega)]; decide⟩
    · refine ⟨D - 3, by omega, ?_⟩
      rw [dig2 (by omega) (show D - 3 + 1 < b by omega)]
      by_cases ha' : a ≤ D - 3
      · rw [dig0 (by omega) ha']; decide
      · rw [dig1 (by omega) (by omega)]; decide
  · by_cases ha' : a ≤ D - 2
    · exact ⟨a - 1, by omega, by rw [dig1 (by omega) (by omega), dig0 (by omega) (by omega)]; decide⟩
    · refine ⟨D - 3, by omega, ?_⟩
      rw [dig2 (by omega) (show D - 3 + 1 < a by omega)]
      by_cases hb' : b ≤ D - 3
      · rw [dig0 (by omega) hb']; decide
      · rw [dig1 (by omega) (by omega)]; decide

lemma sep2 {D a c b : ℕ} (ha : a < D) (hc : c < D) (hb : b < D) (hac : a < c)
    (hba : b ≠ a) (hbc : b ≠ c) :
    ∃ j < max 1 (D - 2), dig D a j ≠ dig D b j ∧ dig D c j ≠ dig D b j := by
  rcases Nat.lt_or_gt_of_ne hba with h1 | h1
  ·
    refine ⟨b, by omega, ?_⟩
    rw [dig0 (by omega) le_rfl]
    constructor
    · rcases Nat.lt_or_ge (b + 1) a with h | h
      · rw [dig2 (by omega) h]; decide
      · rw [dig1 (by omega) (by omega)]; decide
    · rw [dig2 (by omega) (by omega)]; decide
  · rcases Nat.lt_or_gt_of_ne hbc with h2 | h2
    ·
      obtain ⟨j, hj, x, y, z⟩ := key3 h1 h2 hc
      exact ⟨j, hj, by simp [x, y, z]⟩
    ·
      by_cases hb' : b ≤ D - 2
      · refine ⟨b - 1, by omega, ?_⟩
        rw [dig1 (a := b) (j := b - 1) (by omega) (by omega), dig0 (a := a) (j := b - 1) (by omega) (by omega),
          dig0 (a := c) (j := b - 1) (by omega) (by omega)]
        decide
      · refine ⟨D - 3, by omega, ?_⟩
        rw [dig2 (a := b) (j := D - 3) (by omega) (show D - 3 + 1 < b by omega),
          dig0 (a := a) (j := D - 3) (by omega) (by omega)]
        refine ⟨by decide, ?_⟩
        by_cases hc' : c ≤ D - 3
        · rw [dig0 (a := c) (j := D - 3) (by omega) hc']; decide
        · rw [dig1 (a := c) (j := D - 3) (by omega) (by omega)]; decide

lemma sep {D b : ℕ} (S : Finset ℕ) (hS : S.card ≤ 2) (hSD : ∀ a ∈ S, a < D) (hb : b < D)
    (hbS : b ∉ S) : ∃ j < max 1 (D - 2), ∀ a ∈ S, dig D a j ≠ dig D b j := by
  rcases Nat.lt_or_ge S.card 2 with h | h
  · rcases Nat.lt_or_ge S.card 1 with h0 | h0
    · refine ⟨0, by omega, fun a ha => ?_⟩
      have : S = ∅ := Finset.card_eq_zero.1 (by omega)
      simp [this] at ha
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.1 h) h0)
      have ha := hSD a (by simp)
      have hab : a ≠ b := by intro e; subst e; simp at hbS
      obtain ⟨j, hj, hne⟩ := sep1 ha hb hab
      exact ⟨j, hj, fun x hx => by simp at hx; subst hx; exact hne⟩
  · obtain ⟨a, c, hac, rfl⟩ := Finset.card_eq_two.1 (le_antisymm hS h)
    have ha := hSD a (by simp); have hc := hSD c (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hbS
    rcases Nat.lt_or_gt_of_ne hac with h1 | h1
    · obtain ⟨j, hj, x, y⟩ := sep2 ha hc hb h1 hbS.1 hbS.2
      exact ⟨j, hj, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption⟩
    · obtain ⟨j, hj, x, y⟩ := sep2 hc ha hb h1 hbS.2 hbS.1
      exact ⟨j, hj, fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption⟩

lemma odd_prod {ι : Type*} [Fintype ι] (g : ι → ℕ) : Odd (∏ i, g i) ↔ ∀ i, Odd (g i) := by
  classical
  have : ∀ s : Finset ι, Odd (∏ i ∈ s, g i) ↔ ∀ i ∈ s, Odd (g i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]
  simpa using this Finset.univ

end PEqualNP.Outside.L_lib_2872_aux

open PEqualNP.Outside.L_lib_2872_aux in
theorem PEqualNP.Outside.L_lib_2872 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n : Nat) (d : Fin n → Nat), (∀ i, 0 < d i) →
    let W := (i : Fin n) → Fin (d i)
    let K := (i : Fin n) → Fin (max 1 (d i - 2)) → Finset (Fin 3)
    let B := ∏ i : Fin n, ((d i + 1) / 2)
    let digit := fun (i : Fin n) (a : Fin (d i)) (j : Fin (max 1 (d i - 2))) =>
      (if d i ≤ 2 then (if a.val = 0 then 0 else 1)
       else if a.val ≤ j.val then 0 else if a.val = j.val + 1 then 1 else 2 : Fin 3)
    let legal := fun (m : K) => ∀ i j, (m i j).card ≤ 2
    let inside := fun (m : K) (x : W) => ∀ i j, digit i (x i) j ∈ m i j
    let box := fun (s : (i : Fin n) → Finset (Fin (d i))) (x : W) => ∀ i, x i ∈ s i
    (∀ m : K, legal m →
      ∃ s : (i : Fin n) → Finset (Fin (d i)), (∀ i, (s i).card ≤ 2) ∧
        ∀ x, (inside m x ↔ box s x)) ∧
    (∀ s : (i : Fin n) → Finset (Fin (d i)), (∀ i, (s i).card ≤ 2) →
      ∃ m : K, legal m ∧ ∀ x, (inside m x ↔ box s x)) ∧
    (∃ partition : Fin B → K, (∀ j, legal (partition j)) ∧
      ∀ x : W, ∃! j, inside (partition j) x) ∧
    ∃ r : Nat, 0 < r ∧ ∃ tests : Fin r → (i : Fin n) → Finset (Fin (d i)),
      (∀ j i, (tests j i).card = 1 ∨ (tests j i = Finset.univ ∧ Odd (d i))) ∧
      ∀ m : K, legal m →
        B * ((Finset.univ : Finset (Fin r)).filter (fun j =>
          Odd (((Finset.univ : Finset W).filter (fun x => inside m x ∧ box (tests j) x)).card))).card ≤ r) := by
  intro n d hd W K B digit legal inside box
  have hdig : ∀ i (a : Fin (d i)) (j : Fin (max 1 (d i - 2))),
      digit i a j = dig (d i) a.val j.val := by
    intro i a j; simp only [digit, dig]; split_ifs <;> rfl
  have part1 : ∀ m : K, legal m → ∃ s : (i : Fin n) → Finset (Fin (d i)), (∀ i, (s i).card ≤ 2) ∧
      ∀ x, (inside m x ↔ box s x) := by
    intro m hm
    refine ⟨fun i => Finset.univ.filter (fun a => ∀ j, digit i a j ∈ m i j), fun i => ?_, fun x => ?_⟩
    · by_contra hc
      obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.1 (not_le.1 hc)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
      obtain ⟨j, hj, h1, h2, h3⟩ := distinct3 a.isLt b.isLt c.isLt (Fin.val_ne_of_ne hab)
        (Fin.val_ne_of_ne hac) (Fin.val_ne_of_ne hbc)
      have hsub : ({digit i a ⟨j, hj⟩, digit i b ⟨j, hj⟩, digit i c ⟨j, hj⟩} : Finset (Fin 3)) ⊆
          m i ⟨j, hj⟩ := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha _
        · exact hb _
        · exact hc' _
      have hcard := Finset.card_le_card hsub
      rw [hdig, hdig, hdig, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] at hcard
      · have := hm i ⟨j, hj⟩; omega
      · simpa using h3
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2⟩
    · simp only [inside, box, Finset.mem_filter, Finset.mem_univ, true_and]
  have part2 : ∀ s : (i : Fin n) → Finset (Fin (d i)), (∀ i, (s i).card ≤ 2) →
      ∃ m : K, legal m ∧ ∀ x, (inside m x ↔ box s x) := by
    intro s hs
    refine ⟨fun i j => (s i).image (fun a => digit i a j),
      fun i j => Finset.card_image_le.trans (hs i), fun x => ⟨fun h => ?_, fun h i j => ?_⟩⟩
    · intro i
      by_contra hx
      have hS : ((s i).image Fin.val).card ≤ 2 := Finset.card_image_le.trans (hs i)
      obtain ⟨j, hj, hsep⟩ := sep ((s i).image Fin.val) hS
        (fun a ha => by obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 ha; exact b.isLt) (x i).isLt
        (fun hm => hx (by obtain ⟨b, hb, he⟩ := Finset.mem_image.1 hm; rwa [Fin.ext he] at hb))
      obtain ⟨a, ha, he⟩ := Finset.mem_image.1 (h i ⟨j, hj⟩)
      exact hsep a.val (Finset.mem_image_of_mem _ ha) (by rw [hdig, hdig] at he; exact he)
    · exact Finset.mem_image_of_mem _ (h i)
  have hcB : Fintype.card ((i : Fin n) → Fin ((d i + 1) / 2)) = B := by simp [B, Fintype.card_pi]
  let e := Fintype.equivFinOfCardEq hcB
  let blk : ((i : Fin n) → Fin ((d i + 1) / 2)) → (i : Fin n) → Finset (Fin (d i)) :=
    fun k i => Finset.univ.filter (fun a : Fin (d i) => a.val / 2 = (k i).val)
  have hblk : ∀ k i, (blk k i).card ≤ 2 := by
    intro k i
    have := Finset.card_le_card_of_injOn (fun a : Fin (d i) => a.val % 2) (t := Finset.range 2)
      (s := blk k i) (fun a _ => by simp only [Finset.coe_range, Set.mem_Iio]; omega)
      (fun a ha b hb hab => by
        simp only [blk, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
        simp only at hab
        exact Fin.ext (by have := Nat.div_add_mod a.val 2; have := Nat.div_add_mod b.val 2; omega))
    simpa using this
  refine ⟨part1, part2, ?_, ?_⟩
  · refine ⟨fun j => Classical.choose (part2 (blk (e.symm j)) (hblk _)),
      fun j => (Classical.choose_spec (part2 _ (hblk (e.symm j)))).1, fun x => ?_⟩
    have hin : ∀ j, inside (Classical.choose (part2 _ (hblk (e.symm j)))) x ↔
        ∀ i, (x i).val / 2 = (e.symm j i).val := by
      intro j
      rw [(Classical.choose_spec (part2 _ (hblk (e.symm j)))).2 x]
      simp [box, blk]
    refine ⟨e (fun i => ⟨(x i).val / 2, by have := (x i).isLt; omega⟩),
      (hin _).2 (fun i => by simp), fun j hj => ?_⟩
    have := (hin j).1 hj
    rw [← e.apply_symm_apply j]
    congr 1
    funext i
    exact Fin.ext (this i).symm
  · classical
    let o : Fin n → ℕ := fun i => d i + d i % 2
    have hco : Fintype.card ((i : Fin n) → Fin (o i)) = ∏ i, o i := by simp [Fintype.card_pi]
    let e' := Fintype.equivFinOfCardEq hco
    let T : (i : Fin n) → Fin (o i) → Finset (Fin (d i)) :=
      fun i t => if h : t.val < d i then {⟨t.val, h⟩} else Finset.univ
    refine ⟨∏ i, o i, Finset.prod_pos (fun i _ => by have := hd i; simp only [o]; omega),
      fun j i => T i (e'.symm j i), fun j i => ?_, fun m hm => ?_⟩
    · simp only [T]
      split_ifs with h
      · left; exact Finset.card_singleton _
      · right
        refine ⟨rfl, ?_⟩
        have : (e'.symm j i).val < d i + d i % 2 := (e'.symm j i).isLt
        rw [Nat.odd_iff]; omega
    · obtain ⟨s, hs, hsx⟩ := part1 m hm
      have hcount : ∀ j, (Finset.univ.filter (fun x => inside m x ∧
          box (fun i => T i (e'.symm j i)) x)).card = ∏ i, (s i ∩ T i (e'.symm j i)).card := by
        intro j
        rw [← Fintype.card_piFinset]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsx, box]
        rw [Fintype.mem_piFinset]
        simp only [Finset.mem_inter, forall_and]
      let G : (i : Fin n) → Finset (Fin (o i)) :=
        fun i => Finset.univ.filter (fun t => Odd (s i ∩ T i t).card)
      have hgood : (Finset.univ.filter (fun j : Fin (∏ i, o i) => Odd (Finset.univ.filter
          (fun x => inside m x ∧ box (fun i => T i (e'.symm j i)) x)).card)).card =
          ∏ i, (G i).card := by
        rw [← Fintype.card_piFinset]
        refine Finset.card_equiv e'.symm (fun j => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, G, hcount,
          odd_prod]
      have hG : ∀ i, (d i + 1) / 2 * (G i).card ≤ o i := by
        intro i
        have hle : d i ≤ o i := by simp only [o]; omega
        have hmem : ∀ t ∈ G i, (∃ a ∈ s i, Fin.castLE hle a = t) ∨
            (d i ≤ t.val ∧ Odd (s i).card) := by
          intro t ht
          simp only [G, T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          split_ifs at ht with h
          · left
            by_cases hm : (⟨t.val, h⟩ : Fin (d i)) ∈ s i
            · exact ⟨_, hm, Fin.ext rfl⟩
            · rw [Finset.inter_singleton_of_notMem hm] at ht; simp at ht
          · right; rw [Finset.inter_univ] at ht; exact ⟨not_lt.1 h, ht⟩
        have hF : (Finset.univ.filter (fun t : Fin (o i) => d i ≤ t.val)).card ≤ 1 := by
          refine Finset.card_le_one.2 (fun a ha b hb => Fin.ext ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have ha' : a.val < d i + d i % 2 := a.isLt
          have hb' : b.val < d i + d i % 2 := b.isLt
          omega
        have himg : ((s i).image (Fin.castLE hle)).card ≤ (s i).card := Finset.card_image_le
        have hGc : (G i).card ≤ 2 := by
          by_cases hodd : Odd (s i).card
          · have h1 : (s i).card = 1 := by have := hs i; rw [Nat.odd_iff] at hodd; omega
            have hsub : G i ⊆ (s i).image (Fin.castLE hle) ∪
                Finset.univ.filter (fun t : Fin (o i) => d i ≤ t.val) := by
              intro t ht
              rcases hmem t ht with ⟨a, ha, rfl⟩ | ⟨h, _⟩
              · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
              · exact Finset.mem_union_right _ (by simp [h])
            have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            omega
          · have hsub : G i ⊆ (s i).image (Fin.castLE hle) := by
              intro t ht
              rcases hmem t ht with ⟨a, ha, rfl⟩ | ⟨_, h⟩
              · exact Finset.mem_image_of_mem _ ha
              · exact absurd h hodd
            have := Finset.card_le_card hsub
            have := hs i
            omega
        calc (d i + 1) / 2 * (G i).card ≤ (d i + 1) / 2 * 2 := Nat.mul_le_mul_left _ hGc
          _ ≤ o i := by simp only [o]; omega
      have key : B * (Finset.univ.filter (fun j : Fin (∏ i, o i) => Odd (Finset.univ.filter
          (fun x => inside m x ∧ box (fun i => T i (e'.symm j i)) x)).card)).card ≤ ∏ i, o i := by
        rw [hgood]
        calc B * ∏ i, (G i).card = ∏ i, ((d i + 1) / 2 * (G i).card) := by
              simp only [B]; rw [Finset.prod_mul_distrib]
          _ ≤ ∏ i, o i := Finset.prod_le_prod (fun i _ => hG i)
      convert key
