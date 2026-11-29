import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PEqualNP.Outside.L_lib_3138

def DependsOn {q alphabet : ℕ} (S : Finset (Fin q)) (f : (Fin q → Fin alphabet) → ℕ) : Prop :=
  ∀ x y, (∀ b ∈ S, x b = y b) → f x = f y

lemma dependsOn_const {q alphabet : ℕ} (S : Finset (Fin q)) (c : ℕ) :
    DependsOn S (fun (_ : Fin q → Fin alphabet) => c) :=
  fun _ _ _ => rfl

lemma dependsOn_mono {q alphabet : ℕ} {S T : Finset (Fin q)} {f : (Fin q → Fin alphabet) → ℕ}
    (hST : S ⊆ T) (hf : DependsOn S f) : DependsOn T f :=
  fun x y h => hf x y (fun b hb => h b (hST hb))

lemma dependsOn_add {q alphabet : ℕ} {S : Finset (Fin q)} {f g : (Fin q → Fin alphabet) → ℕ}
    (hf : DependsOn S f) (hg : DependsOn S g) : DependsOn S (fun x => f x + g x) :=
  fun x y h => by dsimp only; rw [hf x y h, hg x y h]

lemma dependsOn_mul {q alphabet : ℕ} {S : Finset (Fin q)} {f g : (Fin q → Fin alphabet) → ℕ}
    (hf : DependsOn S f) (hg : DependsOn S g) : DependsOn S (fun x => f x * g x) :=
  fun x y h => by dsimp only; rw [hf x y h, hg x y h]

lemma dependsOn_sum {q alphabet : ℕ} {ι : Type*} (I : Finset ι)
    {S : Finset (Fin q)} {f : ι → (Fin q → Fin alphabet) → ℕ}
    (hf : ∀ i ∈ I, DependsOn S (f i)) :
    DependsOn S (fun x => ∑ i ∈ I, f i x) :=
  fun x y h => Finset.sum_congr rfl (fun i hi => hf i hi x y h)

lemma dependsOn_to_side_pin {q alphabet : ℕ} {C side : Finset (Fin q)}
    {f : (Fin q → Fin alphabet) → ℕ} (hf : DependsOn C f) :
    ∀ x y, (∀ b, b ∉ side ∨ b ∈ side ∩ C → x b = y b) → f x = f y := by
  intro x y hxy
  apply hf x y
  intro b hbC
  apply hxy b
  by_cases hbs : b ∈ side
  · exact Or.inr (Finset.mem_inter.mpr ⟨hbs, hbC⟩)
  · exact Or.inl hbs

lemma pad_balanced {q d : ℕ} (hq : 3 ≤ q) (S V C : Finset (Fin q))
    (hSV : S ⊆ V) (hS_small : 3 * S.card ≤ 2 * q)
    (hV_large : 2 * q < 3 * V.card) (hVC : (V ∩ C).card ≤ d) :
    ∃ side : Finset (Fin q),
      q ≤ 3 * side.card ∧ q ≤ 3 * (q - side.card) ∧
      S ⊆ side ∧ (side ∩ C).card ≤ d := by
  classical
  let t : ℕ := (q + 2) / 3
  have ht_ge : q ≤ 3 * t := by omega
  have ht_le : 3 * t ≤ 2 * q := by omega
  have ht_le_q : t ≤ q := by omega
  by_cases hSt : t ≤ S.card
  · refine ⟨S, by omega, by omega, Finset.Subset.refl S, ?_⟩
    exact (Finset.card_le_card (Finset.inter_subset_inter_right hSV)).trans hVC
  · let need : ℕ := t - S.card
    let Avail : Finset (Fin q) := (Finset.univ \ C) \ S
    by_cases hAv : need ≤ Avail.card
    · obtain ⟨T, hTAv, hTcard⟩ := Finset.exists_subset_card_eq hAv
      have hdisjS : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro b hbS hbT
        exact (Finset.mem_sdiff.mp (hTAv hbT)).2 hbS
      have hdisjC : Disjoint T C := by
        rw [Finset.disjoint_left]
        intro b hbT hbC
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hTAv hbT)).1).2 hbC
      let side := S ∪ T
      have hside_card : side.card = t := by
        rw [Finset.card_union_of_disjoint hdisjS, hTcard]; omega
      have hinter : side ∩ C = S ∩ C := by
        ext b
        simp only [side, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hbS | hbT, hbC⟩
          · exact ⟨hbS, hbC⟩
          · exact absurd hbC (Finset.disjoint_left.mp hdisjC hbT)
        · rintro ⟨hbS, hbC⟩
          exact ⟨Or.inl hbS, hbC⟩
      refine ⟨side, by omega, by omega, Finset.subset_union_left, ?_⟩
      rw [hinter]
      exact (Finset.card_le_card (Finset.inter_subset_inter_right hSV)).trans hVC
    · have hS_le_q : S.card ≤ q := (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
      have hcompl_card : (Finset.univ \ S).card = q - S.card := by
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        have hu : (Finset.univ : Finset (Fin q)).card = q := by rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ S) (n := need) (by omega)
      have hdisjS : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro b hbS hbT
        exact (Finset.mem_sdiff.mp (hTsub hbT)).2 hbS
      let side := S ∪ T
      have hside_card : side.card = t := by
        rw [Finset.card_union_of_disjoint hdisjS, hTcard]; omega
      have hC_compl_lt : (Finset.univ \ C).card < t := by
        have hsub_av : Finset.univ \ C ⊆ Avail ∪ S := by
          intro b hb
          by_cases hbs : b ∈ S
          · exact Finset.mem_union_right _ hbs
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb, hbs⟩)
        have hle := (Finset.card_le_card hsub_av).trans (Finset.card_union_le Avail S)
        omega
      have hC_card_ge : q - C.card < t := by
        have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
        have hu : (Finset.univ : Finset (Fin q)).card = q := by rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hC_le_q : C.card ≤ q := (Finset.card_le_univ C).trans (by rw [Fintype.card_fin])
      have hunion_le : (V ∪ C).card ≤ q := (Finset.card_le_univ (V ∪ C)).trans (by rw [Fintype.card_fin])
      have hie : (V ∪ C).card + (V ∩ C).card = V.card + C.card := Finset.card_union_add_card_inter V C
      have ht_le_d : t ≤ d := by omega
      have hpin_le : (side ∩ C).card ≤ d :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
      exact ⟨side, by omega, by omega, Finset.subset_union_left, hpin_le⟩

lemma pad_trivial {q : ℕ} (hq : 3 ≤ q) (S : Finset (Fin q)) (hS_small : 3 * S.card ≤ 2 * q) :
    ∃ side : Finset (Fin q),
      q ≤ 3 * side.card ∧ q ≤ 3 * (q - side.card) ∧ S ⊆ side := by
  classical
  obtain ⟨side, h1, h2, h3, _⟩ := @pad_balanced q 0 hq S Finset.univ ∅ (Finset.subset_univ S) hS_small
    (by rw [Finset.card_univ, Fintype.card_fin]; omega) (by simp)
  exact ⟨side, h1, h2, h3⟩

section Main

variable {q alphabet n d : ℕ}

lemma value_dependsOn_scope
    (op : Fin n → Fin q ⊕ (Bool × (Fin n × Fin n)))
    (scope : Fin n → Finset (Fin q))
    (leaf : Fin n → Fin alphabet → ℕ)
    (value : Fin n → (Fin q → Fin alphabet) → ℕ)
    (hleaf : ∀ i b, op i = Sum.inl b → scope i = {b})
    (hgate : ∀ i add j k, op i = Sum.inr (add, (j, k)) →
      j.val < i.val ∧ k.val < i.val ∧ scope i = scope j ∪ scope k)
    (hval : ∀ i x, value i x = (op i).elim (fun b => leaf i (x b))
      (fun z => if z.1 then value z.2.1 x + value z.2.2 x
        else value z.2.1 x * value z.2.2 x)) :
    ∀ i : Fin n, DependsOn (scope i) (value i) := by
  intro i
  induction hm : i.val using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    intro x y hxy
    rw [hval i x, hval i y]
    cases hop : op i with
    | inl b =>
      dsimp [Sum.elim]
      have hsb := hleaf i b hop
      have hb : b ∈ scope i := by rw [hsb]; exact Finset.mem_singleton_self b
      rw [hxy b hb]
    | inr z =>
      rcases z with ⟨add, j, k⟩
      dsimp [Sum.elim]
      obtain ⟨hj, hk, hsc⟩ := hgate i add j k hop
      have hdep_j : DependsOn (scope j) (value j) := ih j.val (by omega) j rfl
      have hdep_k : DependsOn (scope k) (value k) := ih k.val (by omega) k rfl
      have hxj : value j x = value j y :=
        hdep_j x y (fun b hb => hxy b (by rw [hsc]; exact Finset.mem_union_left _ hb))
      have hxk : value k x = value k y :=
        hdep_k x y (fun b hb => hxy b (by rw [hsc]; exact Finset.mem_union_right _ hb))
      rw [hxj, hxk]

abbrev isLarge (q : ℕ) (scope : Fin n → Finset (Fin q)) (i : Fin n) : Prop :=
  2 * q < 3 * (scope i).card

def wire
    (q : ℕ)
    (op : Fin n → Fin q ⊕ (Bool × (Fin n × Fin n)))
    (scope : Fin n → Finset (Fin q))
    (value : Fin n → (Fin q → Fin alphabet) → ℕ)
    (v : Fin n) (slot : Fin 2) : Option (Fin n × ((Fin q → Fin alphabet) → ℕ)) :=
  if isLarge q scope v then
    match op v with
    | Sum.inl _ => none
    | Sum.inr (true, (j, k)) =>
      if slot.val = 0 then some (j, fun _ => 1) else some (k, fun _ => 1)
    | Sum.inr (false, (j, k)) =>
      if slot.val = 0 then
        if (scope k).card ≤ (scope j).card then some (j, value k) else some (k, value j)
      else none
  else none

lemma wire_lt
    (op : Fin n → Fin q ⊕ (Bool × (Fin n × Fin n)))
    (scope : Fin n → Finset (Fin q))
    (value : Fin n → (Fin q → Fin alphabet) → ℕ)
    (hgate : ∀ i add j k, op i = Sum.inr (add, (j, k)) → j.val < i.val ∧ k.val < i.val)
    {v : Fin n} {slot : Fin 2} {g : Fin n} {w : (Fin q → Fin alphabet) → ℕ}
    (hw : wire q op scope value v slot = some (g, w)) :
    isLarge q scope v ∧ g.val < v.val := by
  unfold wire at hw
  by_cases hL : isLarge q scope v
  · rw [if_pos hL] at hw
    refine ⟨hL, ?_⟩
    cases hop : op v with
    | inl b => rw [hop] at hw; simp at hw
    | inr z =>
      rcases z with ⟨add, j, k⟩
      rw [hop] at hw
      obtain ⟨hj, hk⟩ := hgate v add j k hop
      cases add
      · dsimp only at hw
        by_cases hs : slot.val = 0
        · rw [if_pos hs] at hw
          by_cases hkj : (scope k).card ≤ (scope j).card
          · rw [if_pos hkj] at hw; cases hw; exact hj
          · rw [if_neg hkj] at hw; cases hw; exact hk
        · rw [if_neg hs] at hw; cases hw
      · dsimp only at hw
        by_cases hs : slot.val = 0
        · rw [if_pos hs] at hw; cases hw; exact hj
        · rw [if_neg hs] at hw; cases hw; exact hk
  · rw [if_neg hL] at hw; cases hw

lemma wire_expand
    (hq : 3 ≤ q)
    (op : Fin n → Fin q ⊕ (Bool × (Fin n × Fin n)))
    (scope : Fin n → Finset (Fin q))
    (leaf : Fin n → Fin alphabet → ℕ)
    (value : Fin n → (Fin q → Fin alphabet) → ℕ)
    (hleaf : ∀ i b, op i = Sum.inl b → scope i = {b})
    (hval : ∀ i x, value i x = (op i).elim (fun b => leaf i (x b))
      (fun z => if z.1 then value z.2.1 x + value z.2.2 x
        else value z.2.1 x * value z.2.2 x))
    (v : Fin n) (x : Fin q → Fin alphabet) :
    (∑ slot : Fin 2,
      match wire q op scope value v slot with
      | some (g, w) => value g x * w x
      | none => 0) =
    if isLarge q scope v then value v x else 0 := by
  classical
  rw [Fin.sum_univ_two]
  unfold wire
  by_cases hL : isLarge q scope v
  · rw [if_pos hL, if_pos hL, if_pos hL]
    cases hop : op v with
    | inl b =>
      exfalso
      have hsb := hleaf v b hop
      have hcard : (scope v).card = 1 := by rw [hsb, Finset.card_singleton]
      unfold isLarge at hL; omega
    | inr z =>
      rcases z with ⟨add, j, k⟩
      rw [hval v x, hop]
      cases add
      · dsimp [Sum.elim]
        split_ifs <;> simp [Nat.mul_comm]
      · dsimp [Sum.elim]
        simp
  · rw [if_neg hL, if_neg hL, if_neg hL]
    simp

noncomputable def multP
    (q : ℕ)
    (op : Fin n → Fin q ⊕ (Bool × (Fin n × Fin n)))
    (out : Fin n)
    (scope : Fin n → Finset (Fin q))
    (value : Fin n → (Fin q → Fin alphabet) → ℕ) :
    (k : ℕ) → (i : Fin n) → (x : Fin q → Fin alphabet) → ℕ
  | 0, _, _ => 0
  | k + 1, i, x =>
    (if i = out then 1 else 0) +
    ∑ v : Fin n, ∑ slot : Fin 2,
      if i.val < v.val then
        match wire q op scope value v slot with
        | some (g, w) => if g = i then multP q op out scope value k v x * w x else 0
        | none => 0
      else 0

lemma multP_indep
    (op : Fin n → Fin q ⊕ (Bool × (Fin n × Fin n)))
    (out : Fin n)
    (scope : Fin n → Finset (Fin q))
    (value : Fin n → (Fin q → Fin alphabet) → ℕ) :
    ∀ k1 k2 : ℕ, ∀ i : Fin n, ∀ x,
      n - i.val ≤ k1 → n - i.val ≤ k2 →
      multP q op out scope value k1 i x = multP q op out scope value k2 i x := by
  intro k1
  induction k1 with
  | zero =>
    intro k2 i _ h1 _
    have := i.isLt; omega
  | succ k1 ih =>
    intro k2 i x h1 h2
    cases k2 with
    | zero => have := i.isLt; omega
    | succ k2 =>
      unfold multP
      congr 1
      refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun slot _ => ?_))
      by_cases hlt : i.val < v.val
      · rw [if_pos hlt, if_pos hlt]
        cases wire q op scope value v slot with
        | none => rfl
        | some gw =>
          rcases gw with ⟨g, w⟩
          dsimp only
          by_cases hgi : g = i
          · rw [if_pos hgi, if_pos hgi, ih k2 v x (by omega) (by omega)]
          · rw [if_neg hgi, if_neg hgi]
      · rw [if_neg hlt, if_neg hlt]

noncomputable def P
    (q : ℕ)
    (op : Fin n → Fin q ⊕ (Bool × (Fin n × Fin n)))
    (out : Fin n)
    (scope : Fin n → Finset (Fin q))
    (value : Fin n → (Fin q → Fin alphabet) → ℕ)
    (i : Fin n) (x : Fin q → Fin alphabet) : ℕ :=
  multP q op out scope value n i x

lemma P_eq
    (op : Fin n → Fin q ⊕ (Bool × (Fin n × Fin n)))
    (out : Fin n)
    (scope : Fin n → Finset (Fin q))
    (value : Fin n → (Fin q → Fin alphabet) → ℕ)
    (hgate : ∀ i add j k, op i = Sum.inr (add, (j, k)) → j.val < i.val ∧ k.val < i.val)
    (i : Fin n) (x : Fin q → Fin alphabet) :
    P q op out scope value i x =
      (if i = out then 1 else 0) +
      ∑ v : Fin n, ∑ slot : Fin 2,
        match wire q op scope value v slot with
        | some (g, w) => if g = i then P q op out scope value v x * w x else 0
        | none => 0 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hstep : P q op out scope value i x = multP q op out scope value (n - 1 + 1) i x := by
    unfold P; congr 1; omega
  rw [hstep]
  unfold multP
  congr 1
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun slot _ => ?_))
  cases hw : wire q op scope value v slot with
  | none =>
    dsimp only
    split_ifs <;> rfl
  | some gw =>
    rcases gw with ⟨g, w⟩
    dsimp only
    by_cases hgi : g = i
    · subst hgi
      have hlt : g.val < v.val := (wire_lt op scope value hgate hw).2
      rw [if_pos hlt, if_pos rfl, if_pos rfl]
      congr 1
      exact multP_indep op out scope value (n - 1) n v x (by omega) (by omega)
    · by_cases hlt : i.val < v.val
      · rw [if_pos hlt, if_neg hgi, if_neg hgi]
      · rw [if_neg hlt, if_neg hgi]

lemma P_dependsOn_ctx
    (op : Fin n → Fin q ⊕ (Bool × (Fin n × Fin n)))
    (out : Fin n)
    (scope ctx : Fin n → Finset (Fin q))
    (leaf : Fin n → Fin alphabet → ℕ)
    (value : Fin n → (Fin q → Fin alphabet) → ℕ)
    (hleaf : ∀ i b, op i = Sum.inl b → scope i = {b})
    (hgate : ∀ i add j k, op i = Sum.inr (add, (j, k)) →
      j.val < i.val ∧ k.val < i.val ∧ scope i = scope j ∪ scope k ∧
      (if add then ctx i ⊆ ctx j ∧ ctx i ⊆ ctx k else
        if (scope k).card ≤ (scope j).card then ctx i ∪ scope k ⊆ ctx j
        else ctx i ∪ scope j ⊆ ctx k))
    (hval : ∀ i x, value i x = (op i).elim (fun b => leaf i (x b))
      (fun z => if z.1 then value z.2.1 x + value z.2.2 x
        else value z.2.1 x * value z.2.2 x)) :
    ∀ i : Fin n, DependsOn (ctx i) (P q op out scope value i) := by
  classical
  have hgate_lt : ∀ i add j k, op i = Sum.inr (add, (j, k)) → j.val < i.val ∧ k.val < i.val :=
    fun i add j k h => ⟨(hgate i add j k h).1, (hgate i add j k h).2.1⟩
  have hval_dep := value_dependsOn_scope op scope leaf value hleaf
    (fun i add j k h => ⟨(hgate i add j k h).1, (hgate i add j k h).2.1, (hgate i add j k h).2.2.1⟩) hval
  intro i
  induction hm : n - i.val using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    intro x y hxy
    rw [P_eq op out scope value hgate_lt i x, P_eq op out scope value hgate_lt i y]
    congr 1
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun slot _ => ?_))
    cases hw : wire q op scope value v slot with
    | none => rfl
    | some gw =>
      rcases gw with ⟨g, w⟩
      dsimp only
      by_cases hgi : g = i
      · subst hgi
        rw [if_pos rfl, if_pos rfl]
        have hlt : g.val < v.val := (wire_lt op scope value hgate_lt hw).2
        have hPv : DependsOn (ctx v) (P q op out scope value v) := ih (n - v.val) (by omega) v rfl
        have hvL : isLarge q scope v := (wire_lt op scope value hgate_lt hw).1
        unfold wire at hw
        rw [if_pos hvL] at hw
        cases hop : op v with
        | inl b => rw [hop] at hw; simp at hw
        | inr z =>
          rcases z with ⟨add, j, k⟩
          rw [hop] at hw
          have hg := (hgate v add j k hop).2.2.2
          cases add
          · dsimp only at hw hg
            by_cases hs0 : slot.val = 0
            · rw [if_pos hs0] at hw
              by_cases hkj : (scope k).card ≤ (scope j).card
              · rw [if_pos hkj] at hw; cases hw
                rw [if_pos hkj] at hg
                have hPeq : P q op out scope value v x = P q op out scope value v y :=
                  hPv x y (fun b hb => hxy b (hg (Finset.mem_union_left _ hb)))
                have hkeq : value k x = value k y :=
                  hval_dep k x y (fun b hb => hxy b (hg (Finset.mem_union_right _ hb)))
                rw [hPeq, hkeq]
              · rw [if_neg hkj] at hw; cases hw
                rw [if_neg hkj] at hg
                have hPeq : P q op out scope value v x = P q op out scope value v y :=
                  hPv x y (fun b hb => hxy b (hg (Finset.mem_union_left _ hb)))
                have hjeq : value j x = value j y :=
                  hval_dep j x y (fun b hb => hxy b (hg (Finset.mem_union_right _ hb)))
                rw [hPeq, hjeq]
            · rw [if_neg hs0] at hw; cases hw
          · dsimp only at hw hg
            by_cases hs0 : slot.val = 0
            · rw [if_pos hs0] at hw; cases hw
              have hPeq : P q op out scope value v x = P q op out scope value v y :=
                hPv x y (fun b hb => hxy b (hg.1 hb))
              rw [hPeq]
            · rw [if_neg hs0] at hw; cases hw
              have hPeq : P q op out scope value v x = P q op out scope value v y :=
                hPv x y (fun b hb => hxy b (hg.2 hb))
              rw [hPeq]
      · rw [if_neg hgi, if_neg hgi]

lemma telescope_exit_sum
    (hq : 3 ≤ q)
    (op : Fin n → Fin q ⊕ (Bool × (Fin n × Fin n)))
    (out : Fin n)
    (scope : Fin n → Finset (Fin q))
    (leaf : Fin n → Fin alphabet → ℕ)
    (value : Fin n → (Fin q → Fin alphabet) → ℕ)
    (hleaf : ∀ i b, op i = Sum.inl b → scope i = {b})
    (hgate_lt : ∀ i add j k, op i = Sum.inr (add, (j, k)) → j.val < i.val ∧ k.val < i.val)
    (hval : ∀ i x, value i x = (op i).elim (fun b => leaf i (x b))
      (fun z => if z.1 then value z.2.1 x + value z.2.2 x
        else value z.2.1 x * value z.2.2 x))
    (hout_large : isLarge q scope out)
    (x : Fin q → Fin alphabet) :
    value out x =
      ∑ v : Fin n, ∑ slot : Fin 2,
        match wire q op scope value v slot with
        | some (g, w) => if ¬ isLarge q scope g then value g x * (P q op out scope value v x * w x) else 0
        | none => 0 := by
  classical
  have hLHS : ∑ i : Fin n, P q op out scope value i x * value i x =
      value out x + ∑ v : Fin n, if isLarge q scope v then P q op out scope value v x * value v x else 0 := by
    have hstep1 : ∑ i : Fin n, P q op out scope value i x * value i x =
        (∑ i : Fin n, (if i = out then 1 else 0) * value i x) +
        ∑ i : Fin n, (∑ v : Fin n, ∑ slot : Fin 2,
          match wire q op scope value v slot with
          | some (g, w) => if g = i then P q op out scope value v x * w x else 0
          | none => 0) * value i x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [P_eq op out scope value hgate_lt i x, Nat.add_mul]
    rw [hstep1]
    have hterm1 : ∑ i : Fin n, (if i = out then 1 else 0) * value i x = value out x := by
      simp
    rw [hterm1]
    congr 1
    have hmul_in : ∑ i : Fin n, (∑ v : Fin n, ∑ slot : Fin 2,
          match wire q op scope value v slot with
          | some (g, w) => if g = i then P q op out scope value v x * w x else 0
          | none => 0) * value i x =
        ∑ i : Fin n, ∑ v : Fin n, ∑ slot : Fin 2,
          match wire q op scope value v slot with
          | some (g, w) => if g = i then P q op out scope value v x * (value g x * w x) else 0
          | none => 0 := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun slot _ => ?_)
      cases wire q op scope value v slot with
      | none => simp
      | some gw =>
        rcases gw with ⟨g, w⟩
        dsimp only
        by_cases hgi : g = i
        · subst hgi; rw [if_pos rfl, if_pos rfl, Nat.mul_assoc, Nat.mul_comm (w x) (value g x)]
        · rw [if_neg hgi, if_neg hgi, Nat.zero_mul]
    rw [hmul_in, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_comm]
    have hinner : ∀ slot : Fin 2,
        (∑ i : Fin n,
          match wire q op scope value v slot with
          | some (g, w) => if g = i then P q op out scope value v x * (value g x * w x) else 0
          | none => 0) =
        P q op out scope value v x *
          match wire q op scope value v slot with
          | some (g, w) => value g x * w x
          | none => 0 := by
      intro slot
      cases wire q op scope value v slot with
      | none => simp
      | some gw =>
        rcases gw with ⟨g, w⟩
        simp
    simp_rw [hinner, ← Finset.mul_sum, wire_expand hq op scope leaf value hleaf hval v x]
    split_ifs <;> simp
  have hsplit : ∑ i : Fin n, P q op out scope value i x * value i x =
      (∑ i : Fin n, if isLarge q scope i then P q op out scope value i x * value i x else 0) +
      (∑ i : Fin n, if ¬ isLarge q scope i then P q op out scope value i x * value i x else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hL : isLarge q scope i
    · rw [if_pos hL, if_neg (not_not.mpr hL), Nat.add_zero]
    · rw [if_neg hL, if_pos hL, Nat.zero_add]
  have hsmall_eq : value out x =
      ∑ i : Fin n, if ¬ isLarge q scope i then P q op out scope value i x * value i x else 0 := by
    omega
  rw [hsmall_eq]
  have hsmall_expand : (∑ i : Fin n, if ¬ isLarge q scope i then P q op out scope value i x * value i x else 0) =
      ∑ i : Fin n, ∑ v : Fin n, ∑ slot : Fin 2,
        match wire q op scope value v slot with
        | some (g, w) => if g = i ∧ ¬ isLarge q scope i then value g x * (P q op out scope value v x * w x) else 0
        | none => 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hL : isLarge q scope i
    · rw [if_neg (not_not.mpr hL)]
      symm
      refine Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun slot _ => ?_))
      cases wire q op scope value v slot with
      | none => rfl
      | some gw => simp [hL]
    · rw [if_pos hL, P_eq op out scope value hgate_lt i x]
      have hne_out : i ≠ out := fun h => hL (h ▸ hout_large)
      rw [if_neg hne_out, Nat.zero_add, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun slot _ => ?_)
      cases wire q op scope value v slot with
      | none => simp
      | some gw =>
        rcases gw with ⟨g, w⟩
        dsimp only
        by_cases hgi : g = i
        · subst hgi; rw [if_pos rfl, if_pos ⟨rfl, hL⟩, Nat.mul_comm]
        · rw [if_neg hgi, if_neg (fun h => hgi h.1), Nat.zero_mul]
  rw [hsmall_expand, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun slot _ => ?_)
  cases wire q op scope value v slot with
  | none => simp
  | some gw =>
    rcases gw with ⟨g, w⟩
    dsimp only
    have hsum_single : (∑ i : Fin n, if g = i ∧ ¬ isLarge q scope i then
          value g x * (P q op out scope value v x * w x) else 0) =
        if ¬ isLarge q scope g then value g x * (P q op out scope value v x * w x) else 0 := by
      have h1 : ∀ i : Fin n,
          (if g = i ∧ ¬ isLarge q scope i then value g x * (P q op out scope value v x * w x) else 0) =
          if g = i then (if ¬ isLarge q scope g then value g x * (P q op out scope value v x * w x) else 0) else 0 := by
        intro i
        by_cases hgi : g = i
        · subst hgi; simp
        · simp [hgi]
      simp_rw [h1]
      simp
    exact hsum_single

theorem main_proof (q alphabet n d : ℕ) (hq : 3 ≤ q) (_halph : 0 < alphabet)
    (op : Fin n → Fin q ⊕ (Bool × (Fin n × Fin n))) (out : Fin n)
    (scope ctx : Fin n → Finset (Fin q)) (leaf : Fin n → Fin alphabet → ℕ)
    (value : Fin n → (Fin q → Fin alphabet) → ℕ)
    (hleaf : ∀ i b, op i = Sum.inl b → scope i = {b})
    (hgate : ∀ i add j k, op i = Sum.inr (add, (j, k)) →
      j.val < i.val ∧ k.val < i.val ∧ scope i = scope j ∪ scope k ∧
      (if add then ctx i ⊆ ctx j ∧ ctx i ⊆ ctx k else
        if (scope k).card ≤ (scope j).card then ctx i ∪ scope k ⊆ ctx j
        else ctx i ∪ scope j ⊆ ctx k))
    (hcap : ∀ i, (scope i ∩ ctx i).card ≤ d)
    (hval : ∀ i x, value i x = (op i).elim (fun b => leaf i (x b))
      (fun z => if z.1 then value z.2.1 x + value z.2.2 x
        else value z.2.1 x * value z.2.2 x)) :
    ∃ count : ℕ, count ≤ 2 * n + 1 ∧
      ∃ (gate : Fin count → Fin n) (side pin : Fin count → Finset (Fin q))
        (factor : Fin count → (Fin q → Fin alphabet) → ℕ),
        (∀ u, q ≤ 3 * (side u).card ∧ q ≤ 3 * (q - (side u).card) ∧ scope (gate u) ⊆ side u ∧
          pin u ⊆ side u ∧ (pin u).card ≤ d) ∧
        (∀ u x y, (∀ b, b ∉ side u ∨ b ∈ pin u → x b = y b) → factor u x = factor u y) ∧
        ∀ x, value out x = ∑ u : Fin count, value (gate u) x * factor u x := by
  classical
  have hgate_lt : ∀ i add j k, op i = Sum.inr (add, (j, k)) → j.val < i.val ∧ k.val < i.val :=
    fun i add j k h => ⟨(hgate i add j k h).1, (hgate i add j k h).2.1⟩
  have hval_dep := value_dependsOn_scope op scope leaf value hleaf
    (fun i add j k h => ⟨(hgate i add j k h).1, (hgate i add j k h).2.1, (hgate i add j k h).2.2.1⟩) hval
  have hP_dep := P_dependsOn_ctx op out scope ctx leaf value hleaf hgate hval
  by_cases houtL : isLarge q scope out
  · have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) out.isLt
    let z0 : Fin n := ⟨0, hn_pos⟩
    have hz0_small : 3 * (scope z0).card ≤ 2 * q := by
      cases hop0 : op z0 with
      | inl b =>
        have hsb := hleaf z0 b hop0
        rw [hsb, Finset.card_singleton]; omega
      | inr z =>
        rcases z with ⟨add, j, k⟩
        have hlt := (hgate z0 add j k hop0).1
        dsimp [z0] at hlt; omega
    obtain ⟨side0, hs0_1, hs0_2, hs0_sub⟩ := pad_trivial hq (scope z0) hz0_small
    have hslot_spec : ∀ u : Fin (2 * n),
        ∃ (g : Fin n) (sd pn : Finset (Fin q)) (fac : (Fin q → Fin alphabet) → ℕ),
          (q ≤ 3 * sd.card ∧ q ≤ 3 * (q - sd.card) ∧ scope g ⊆ sd ∧ pn ⊆ sd ∧ pn.card ≤ d) ∧
          (∀ x y, (∀ b, b ∉ sd ∨ b ∈ pn → x b = y b) → fac x = fac y) ∧
          ∀ x, value g x * fac x =
            match wire q op scope value ⟨u.val / 2, by omega⟩ ⟨u.val % 2, Nat.mod_lt _ (by omega)⟩ with
            | some (g', w) => if ¬ isLarge q scope g' then value g' x * (P q op out scope value ⟨u.val / 2, by omega⟩ x * w x) else 0
            | none => 0 := by
      intro u
      let v : Fin n := ⟨u.val / 2, by omega⟩
      let slot : Fin 2 := ⟨u.val % 2, Nat.mod_lt _ (by omega)⟩
      cases hw : wire q op scope value v slot with
      | none =>
        refine ⟨z0, side0, ∅, fun _ => 0,
          ⟨hs0_1, hs0_2, hs0_sub, Finset.empty_subset _, by simp⟩,
          fun _ _ _ => rfl, fun _ => by simp⟩
      | some gw =>
        rcases gw with ⟨g, w⟩
        by_cases hgL : isLarge q scope g
        · refine ⟨z0, side0, ∅, fun _ => 0,
            ⟨hs0_1, hs0_2, hs0_sub, Finset.empty_subset _, by simp⟩,
            fun _ _ _ => rfl, fun _ => by simp [hgL]⟩
        · have hvL : isLarge q scope v := (wire_lt op scope value hgate_lt hw).1
          have hg_small : 3 * (scope g).card ≤ 2 * q := by unfold isLarge at hgL; omega
          have hw' := hw
          unfold wire at hw'
          rw [if_pos hvL] at hw'
          cases hop : op v with
          | inl b => rw [hop] at hw'; simp at hw'
          | inr z =>
            rcases z with ⟨add, j, k⟩
            rw [hop] at hw'
            obtain ⟨_, _, hsc_eq, hctx_cond⟩ := hgate v add j k hop
            cases add
            · dsimp at hw' hctx_cond
              have hsc_le : (scope v).card ≤ (scope j).card + (scope k).card := by
                rw [hsc_eq]; exact Finset.card_union_le _ _
              split_ifs at hw' with hs0 hkj
              · cases hw'
                rw [if_pos hkj] at hctx_cond
                have hg_ge : q ≤ 3 * (scope g).card := by unfold isLarge at hvL; omega
                have hg_card_le : (scope g).card ≤ q := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
                have hfac_dep : DependsOn (ctx g) (fun x => P q op out scope value v x * value k x) :=
                  dependsOn_mul
                    (dependsOn_mono (Finset.subset_union_left.trans hctx_cond) (hP_dep v))
                    (dependsOn_mono (Finset.subset_union_right.trans hctx_cond) (hval_dep k))
                refine ⟨g, scope g, scope g ∩ ctx g, fun x => P q op out scope value v x * value k x,
                  ⟨hg_ge, by omega, Finset.Subset.refl _, Finset.inter_subset_left, hcap g⟩,
                  dependsOn_to_side_pin hfac_dep, fun x => by dsimp only [v]; rw [if_pos hgL]⟩
              · cases hw'
                rw [if_neg hkj] at hctx_cond
                have hg_ge : q ≤ 3 * (scope g).card := by unfold isLarge at hvL; omega
                have hg_card_le : (scope g).card ≤ q := (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
                have hfac_dep : DependsOn (ctx g) (fun x => P q op out scope value v x * value j x) :=
                  dependsOn_mul
                    (dependsOn_mono (Finset.subset_union_left.trans hctx_cond) (hP_dep v))
                    (dependsOn_mono (Finset.subset_union_right.trans hctx_cond) (hval_dep j))
                refine ⟨g, scope g, scope g ∩ ctx g, fun x => P q op out scope value v x * value j x,
                  ⟨hg_ge, by omega, Finset.Subset.refl _, Finset.inter_subset_left, hcap g⟩,
                  dependsOn_to_side_pin hfac_dep, fun x => by dsimp only [v]; rw [if_pos hgL]⟩
            · dsimp at hw' hctx_cond
              have hsub_v : scope g ⊆ scope v := by
                rw [hsc_eq]
                split_ifs at hw'
                · cases hw'; exact Finset.subset_union_left
                · cases hw'; exact Finset.subset_union_right
              have hw_eq : w = fun _ => 1 := by
                split_ifs at hw' <;> (cases hw'; rfl)
              subst hw_eq
              obtain ⟨sd, hsd1, hsd2, hsd_sub, hpin_le⟩ :=
                pad_balanced hq (scope g) (scope v) (ctx v) hsub_v hg_small hvL (hcap v)
              have hfac_dep : DependsOn (ctx v) (fun x => P q op out scope value v x * 1) := by
                simpa using hP_dep v
              refine ⟨g, sd, sd ∩ ctx v, fun x => P q op out scope value v x * 1,
                ⟨hsd1, hsd2, hsd_sub, Finset.inter_subset_left, hpin_le⟩,
                dependsOn_to_side_pin hfac_dep, fun x => by dsimp only [v]; rw [if_pos hgL]⟩
    choose gate side pin factor hcond hdep hterm using hslot_spec
    refine ⟨2 * n, by omega, gate, side, pin, factor, hcond, hdep, ?_⟩
    intro x
    rw [telescope_exit_sum hq op out scope leaf value hleaf hgate_lt hval houtL x]
    have hbij : (∑ u : Fin (2 * n), value (gate u) x * factor u x) =
        ∑ p : Fin n × Fin 2,
          match wire q op scope value p.1 p.2 with
          | some (g, w) => if ¬ isLarge q scope g then value g x * (P q op out scope value p.1 x * w x) else 0
          | none => 0 := by
      refine Finset.sum_bij (fun (u : Fin (2 * n)) _ =>
        ((⟨u.val / 2, by omega⟩ : Fin n), (⟨u.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u1 _ u2 _ h
        have h1 := congrArg (fun p : Fin n × Fin 2 => p.1.val) h
        have h2 := congrArg (fun p : Fin n × Fin 2 => p.2.val) h
        dsimp at h1 h2
        exact Fin.ext (by omega)
      · intro ⟨v, slot⟩ _
        refine ⟨⟨v.val * 2 + slot.val, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · exact Fin.ext (by dsimp; omega)
        · exact Fin.ext (by dsimp; omega)
      · intro u _; exact hterm u x
    rw [hbij, Fintype.sum_prod_type]
  · have hout_small : 3 * (scope out).card ≤ 2 * q := by unfold isLarge at houtL; omega
    obtain ⟨sd, hsd1, hsd2, hsd_sub⟩ := pad_trivial hq (scope out) hout_small
    refine ⟨1, by omega, fun _ => out, fun _ => sd, fun _ => ∅, fun _ _ => 1,
      fun _ => ⟨hsd1, hsd2, hsd_sub, Finset.empty_subset _, by simp⟩,
      fun _ _ _ _ => rfl, fun x => by simp⟩

end Main

end PEqualNP.Outside.L_lib_3138

theorem PEqualNP.Outside.L_lib_3138 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q alphabet n d : ℕ, 3 ≤ q → 0 < alphabet →
  let B := Fin q
  let A := Fin alphabet
  let X := B → A
  let Q := Fin n
  ∀ (op : Q → B ⊕ (Bool × (Q × Q))) (out : Q)
    (scope ctx : Q → Finset B) (leaf : Q → A → ℕ) (value : Q → X → ℕ),
    ((∀ i b, op i = Sum.inl b → scope i = {b}) ∧
    (∀ i add j k, op i = Sum.inr (add,(j,k)) →
      j.val < i.val ∧ k.val < i.val ∧ scope i = scope j ∪ scope k ∧
      (if add then ctx i ⊆ ctx j ∧ ctx i ⊆ ctx k else
        if (scope k).card ≤ (scope j).card then ctx i ∪ scope k ⊆ ctx j
        else ctx i ∪ scope j ⊆ ctx k)) ∧
    (∀ i, (scope i ∩ ctx i).card ≤ d)) →
    (∀ i x, value i x = (op i).elim (fun b => leaf i (x b))
      (fun z => if z.1 then value z.2.1 x + value z.2.2 x
          else value z.2.1 x * value z.2.2 x)) →
    ∃ count : ℕ, count ≤ 2*n+1 ∧
      ∃ (gate : Fin count → Q) (side pin : Fin count → Finset B)
        (factor : Fin count → X → ℕ),
        (∀ u, q ≤ 3*(side u).card ∧ q ≤ 3*(q-(side u).card) ∧ scope (gate u) ⊆ side u ∧
          pin u ⊆ side u ∧ (pin u).card ≤ d) ∧
        (∀ u x y, (∀ b, b ∉ side u ∨ b ∈ pin u → x b = y b) → factor u x = factor u y) ∧
        ∀ x, value out x = ∑ u : Fin count, value (gate u) x * factor u x
) := by
  intro q alphabet n d hq halph
  dsimp only
  intro op out scope ctx leaf value hstruct hval
  have hdecQ : (fun a b : Fin q => Classical.propDecidable (a = b)) = instDecidableEqFin q :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  have hgate' : ∀ i add j k, op i = Sum.inr (add, (j, k)) →
      j.val < i.val ∧ k.val < i.val ∧ scope i = scope j ∪ scope k ∧
      (if add then ctx i ⊆ ctx j ∧ ctx i ⊆ ctx k else
        if (scope k).card ≤ (scope j).card then ctx i ∪ scope k ⊆ ctx j
        else ctx i ∪ scope j ⊆ ctx k) := by
    intro i add j k hop
    have h := hstruct.2.1 i add j k hop
    rw [hdecQ] at h
    cases add
    · by_cases hkj : (scope k).card ≤ (scope j).card <;> simpa [hkj] using h
    · simpa using h
  have hcap' : ∀ i, (scope i ∩ ctx i).card ≤ d := by
    intro i
    have h := hstruct.2.2 i
    rwa [hdecQ] at h
  have hval' : ∀ i x, value i x = (op i).elim (fun b => leaf i (x b))
      (fun z => if z.1 then value z.2.1 x + value z.2.2 x
        else value z.2.1 x * value z.2.2 x) := by
    intro i x
    have h := hval i x
    cases hop : op i with
    | inl b => simpa [hop] using h
    | inr z => cases hz : z.1 <;> simpa [hop, hz] using h
  exact PEqualNP.Outside.L_lib_3138.main_proof q alphabet n d hq halph op out scope ctx leaf value
    hstruct.1 hgate' hcap' hval'
