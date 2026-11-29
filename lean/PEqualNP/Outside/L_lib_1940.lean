import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1940_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def lvOf (m : Nat) (gs : List (Gate × Nat)) (w : Nat) : Nat :=
  if w < m then 0 else (gs.getD (w - m) (⟨GateOp.or, []⟩, 0)).2

private def GoodCirc (m h : Nat) (gs : List (Gate × Nat)) : Prop :=
  ∀ j : Nat, (hj : j < gs.length) →
    (gs[j]).1.op = GateOp.or ∧
    (∃ a b : Nat, (gs[j]).1.inputs = [a, b] ∧
      a < m + j ∧ b < m + j ∧
      lvOf m gs a < (gs[j]).2 ∧ lvOf m gs b < (gs[j]).2) ∧
    (gs[j]).2 ≤ h

private def wiresOf (gs : List Gate) (x : List Bool) : List Bool :=
  (Circuit.mk gs 0).wires x

private lemma wiresOf_nil (x : List Bool) : wiresOf [] x = x := rfl

private lemma wiresOf_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    wiresOf (gs₁ ++ gs₂) x = wiresOf gs₂ (wiresOf gs₁ x) := by
  simp [wiresOf, Circuit.wires, List.foldl_append]

private lemma wiresOf_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresOf (gs ++ [g]) x =
      wiresOf gs x ++ [g.op.eval (g.inputs.map fun i => (wiresOf gs x).getD i false)] := by
  simp [wiresOf, Circuit.wires, List.foldl_append]

private lemma wiresOf_length (gs : List Gate) (x : List Bool) :
    (wiresOf gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wiresOf_nil]
  | cons g tl ih =>
    have h1 : wiresOf (g :: tl) x = wiresOf tl (wiresOf [g] x) := by
      simpa using wiresOf_append [g] tl x
    rw [h1, ih]
    have h2 : (wiresOf [g] x).length = x.length + 1 := by
      simp [wiresOf, Circuit.wires]
    simp [List.length_cons]
    omega

private lemma wiresOf_prefix_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    wiresOf gs₁ x <+: wiresOf (gs₁ ++ gs₂) x := by
  rw [wiresOf_append]
  induction gs₂ generalizing gs₁ x with
  | nil => simp [wiresOf_nil]
  | cons g tl ih =>
    have hstep : wiresOf gs₁ x <+: wiresOf [g] (wiresOf gs₁ x) := by
      simp [wiresOf, Circuit.wires]
    have h1 : wiresOf (g :: tl) (wiresOf gs₁ x) = wiresOf tl (wiresOf [g] (wiresOf gs₁ x)) := by
      simpa using wiresOf_append [g] tl (wiresOf gs₁ x)
    rw [h1]
    have h2 := ih (gs₁ ++ [g]) x
    rw [wiresOf_append] at h2
    exact hstep.trans h2

private lemma getD_of_prefix {α : Type*} {l₁ l₂ : List α} (hp : l₁ <+: l₂)
    {i : Nat} (hi : i < l₁.length) (d : α) :
    l₂.getD i d = l₁.getD i d := by
  rcases hp with ⟨t, rfl⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma lvOf_prefix {m : Nat} {gs₁ gs₂ : List (Gate × Nat)} (hp : gs₁ <+: gs₂)
    {w : Nat} (hw : w < m + gs₁.length) :
    lvOf m gs₂ w = lvOf m gs₁ w := by
  unfold lvOf
  split_ifs with h
  · rfl
  · have hlt : w - m < gs₁.length := by omega
    exact getD_of_prefix hp hlt (⟨GateOp.or, []⟩, 0) |> congrArg Prod.snd

private lemma wiresOf_getD_prefix {gs₁ gs₂ : List (Gate × Nat)} (hp : gs₁ <+: gs₂)
    (x : List Bool) {w : Nat} (hw : w < x.length + gs₁.length) :
    (wiresOf (gs₂.map Prod.fst) x).getD w false =
      (wiresOf (gs₁.map Prod.fst) x).getD w false := by
  rcases hp with ⟨t, rfl⟩
  rw [List.map_append]
  have hpre := wiresOf_prefix_append (gs₁.map Prod.fst) (t.map Prod.fst) x
  have hlen : w < (wiresOf (gs₁.map Prod.fst) x).length := by
    rw [wiresOf_length, List.length_map]
    exact hw
  exact getD_of_prefix hpre hlen false

private lemma goodCirc_snoc {m h : Nat} {gs : List (Gate × Nat)}
    (hg : GoodCirc m h gs) {a b lv : Nat}
    (ha : a < m + gs.length) (hb : b < m + gs.length)
    (hla : lvOf m gs a < lv) (hlb : lvOf m gs b < lv) (hlv : lv ≤ h) :
    GoodCirc m h (gs ++ [(⟨GateOp.or, [a, b]⟩, lv)]) := by
  intro j hj
  have hp : gs <+: gs ++ [(⟨GateOp.or, [a, b]⟩, lv)] := List.prefix_append gs _
  rw [List.length_append, List.length_singleton] at hj
  by_cases hlt : j < gs.length
  · have hget : (gs ++ [(⟨GateOp.or, [a, b]⟩, lv)])[j] = gs[j] :=
      List.getElem_append_left hlt
    rw [hget]
    obtain ⟨hop, ⟨x, y, hin, hx, hy, hlx, hly⟩, hle⟩ := hg j hlt
    refine ⟨hop, ⟨x, y, hin, hx, hy, ?_, ?_⟩, hle⟩
    · rw [lvOf_prefix hp (by omega)]; exact hlx
    · rw [lvOf_prefix hp (by omega)]; exact hly
  · have hjeq : j = gs.length := by omega
    subst hjeq
    have hget : (gs ++ [(⟨GateOp.or, [a, b]⟩, lv)])[gs.length] = (⟨GateOp.or, [a, b]⟩, lv) := by
      simp
    rw [hget]
    refine ⟨rfl, ⟨a, b, rfl, ha, hb, ?_, ?_⟩, hlv⟩
    · rw [lvOf_prefix hp ha]; exact hla
    · rw [lvOf_prefix hp hb]; exact hlb

private lemma build_or_tree {m h : Nat} :
    ∀ (k : Nat), k ≤ h →
    ∀ (gs : List (Gate × Nat)), GoodCirc m h gs →
    ∀ (S : Finset (Fin m)), S.Nonempty → S.card ≤ 2 ^ k →
      ∃ gs' : List (Gate × Nat), gs <+: gs' ∧ GoodCirc m h gs' ∧
        ∃ w < m + gs'.length, lvOf m gs' w ≤ k ∧
          ∀ l : Fin m,
            (wiresOf (gs'.map Prod.fst) (List.ofFn fun idx : Fin m => decide (idx = l))).getD w false =
              decide (l ∈ S) := by
  intro k
  induction k with
  | zero =>
    intro _ gs hg S hne hcard
    have hc1 : S.card = 1 := le_antisymm hcard (Finset.one_le_card.mpr hne)
    obtain ⟨l₀, rfl⟩ := Finset.card_eq_one.mp hc1
    refine ⟨gs, List.prefix_refl gs, hg, l₀.val, by omega, ?_, ?_⟩
    · simp [lvOf, l₀.isLt]
    · intro l
      have hpre := wiresOf_prefix_append [] (gs.map Prod.fst)
        (List.ofFn fun idx : Fin m => decide (idx = l))
      simp only [List.nil_append, wiresOf_nil] at hpre
      have hlen : l₀.val < (List.ofFn fun idx : Fin m => decide (idx = l)).length := by
        simp [l₀.isLt]
      rw [getD_of_prefix hpre hlen false]
      simp [List.getD_eq_getElem?_getD, l₀.isLt, eq_comm]
  | succ k ih =>
    intro hkh gs hg S hne hcard
    by_cases hsmall : S.card ≤ 2 ^ k
    · obtain ⟨gs', hp, hg', w, hw, hlv, hev⟩ := ih (by omega) gs hg S hne hsmall
      exact ⟨gs', hp, hg', w, hw, by omega, hev⟩
    · have hgt : 2 ^ k < S.card := by omega
      obtain ⟨S₁, hS₁sub, hS₁card⟩ := Finset.exists_subset_card_eq (le_of_lt hgt)
      let S₂ := S \ S₁
      have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [hS₁card]; exact Nat.two_pow_pos k)
      have hS₂card : S₂.card = S.card - S₁.card := by
        have hsd : S₂.card + S₁.card = S.card := Finset.card_sdiff_add_card_eq_card hS₁sub
        omega
      have hS₂ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
      have hS₂le : S₂.card ≤ 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      obtain ⟨gs₁, hp₁, hg₁, w₁, hw₁, hlv₁, hev₁⟩ := ih (by omega) gs hg S₁ hS₁ne (le_of_eq hS₁card)
      obtain ⟨gs₂, hp₂, hg₂, w₂, hw₂, hlv₂, hev₂⟩ := ih (by omega) gs₁ hg₁ S₂ hS₂ne hS₂le
      have hlen₁₂ : gs₁.length ≤ gs₂.length := hp₂.length_le
      have hw₁' : w₁ < m + gs₂.length := by omega
      have hlv₁' : lvOf m gs₂ w₁ ≤ k := by
        rw [lvOf_prefix hp₂ hw₁]
        exact hlv₁
      let gnew : Gate × Nat := (⟨GateOp.or, [w₁, w₂]⟩, k + 1)
      let gs₃ := gs₂ ++ [gnew]
      have hp₃ : gs₂ <+: gs₃ := List.prefix_append gs₂ [gnew]
      have hg₃ : GoodCirc m h gs₃ :=
        goodCirc_snoc hg₂ hw₁' hw₂ (by omega) (by omega) hkh
      refine ⟨gs₃, (hp₁.trans hp₂).trans hp₃, hg₃, m + gs₂.length, ?_, ?_, ?_⟩
      · simp [gs₃]
      · simp [lvOf, gs₃, gnew]
      · intro l
        let x := List.ofFn fun idx : Fin m => decide (idx = l)
        have hxlen : x.length = m := by simp [x]
        have hsnoc : wiresOf (gs₃.map Prod.fst) x =
            wiresOf (gs₂.map Prod.fst) x ++
              [GateOp.or.eval (([w₁, w₂]).map fun i => (wiresOf (gs₂.map Prod.fst) x).getD i false)] := by
          simp [gs₃, gnew, List.map_append, wiresOf_snoc]
        rw [hsnoc]
        have hlen₂ : (wiresOf (gs₂.map Prod.fst) x).length = m + gs₂.length := by
          rw [wiresOf_length, hxlen, List.length_map]
        have hidx : (wiresOf (gs₂.map Prod.fst) x ++
            [GateOp.or.eval (([w₁, w₂]).map fun i => (wiresOf (gs₂.map Prod.fst) x).getD i false)]).getD
              (m + gs₂.length) false =
            GateOp.or.eval (([w₁, w₂]).map fun i => (wiresOf (gs₂.map Prod.fst) x).getD i false) := by
          rw [← hlen₂]
          simp [List.getD_eq_getElem?_getD]
        rw [hidx]
        simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq,
          Bool.or_false]
        have hev₁' : (wiresOf (gs₂.map Prod.fst) x).getD w₁ false = decide (l ∈ S₁) := by
          rw [wiresOf_getD_prefix hp₂ x (by omega)]
          exact hev₁ l
        rw [hev₁', hev₂ l]
        have hunion : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS₁sub
        by_cases h1 : l ∈ S₁ <;> by_cases h2 : l ∈ S₂
        · have : l ∈ S := by rw [← hunion]; exact Finset.mem_union_left S₂ h1
          simp [h1, h2, this]
        · have : l ∈ S := by rw [← hunion]; exact Finset.mem_union_left S₂ h1
          simp [h1, h2, this]
        · have : l ∈ S := by rw [← hunion]; exact Finset.mem_union_right S₁ h2
          simp [h1, h2, this]
        · have : l ∉ S := by
            intro hl
            rw [← hunion] at hl
            rcases Finset.mem_union.mp hl with h | h
            · exact h1 h
            · exact h2 h
          simp [h1, h2, this]

private lemma build_all_targets {m h : Nat} (targets : List (Finset (Fin m)))
    (ht : ∀ S ∈ targets, S.Nonempty ∧ S.card ≤ 2 ^ h) :
    ∃ gs : List (Gate × Nat), GoodCirc m h gs ∧
      ∀ S ∈ targets, ∃ w < m + gs.length,
        ∀ l : Fin m,
          (wiresOf (gs.map Prod.fst) (List.ofFn fun idx : Fin m => decide (idx = l))).getD w false =
            decide (l ∈ S) := by
  induction targets with
  | nil =>
    refine ⟨[], ?_, by simp⟩
    intro j hj
    simp at hj
  | cons S tl ih =>
    have htl : ∀ T ∈ tl, T.Nonempty ∧ T.card ≤ 2 ^ h := fun T hT => ht T (List.mem_cons_of_mem S hT)
    obtain ⟨gs₁, hg₁, hprev⟩ := ih htl
    obtain ⟨hSne, hScard⟩ := ht S (List.mem_cons_self ..)
    obtain ⟨gs₂, hp, hg₂, wS, hwS, _, hevS⟩ := build_or_tree h (le_refl h) gs₁ hg₁ S hSne hScard
    refine ⟨gs₂, hg₂, ?_⟩
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hTtl
    · exact ⟨wS, hwS, hevS⟩
    · obtain ⟨w, hw, hev⟩ := hprev T hTtl
      have hlen := hp.length_le
      refine ⟨w, by omega, fun l => ?_⟩
      rw [wiresOf_getD_prefix hp _ (by simp; omega)]
      exact hev l

private lemma exists_shallow_or_circuit {n d h : Nat} (hdh : d + 1 ≤ 2 ^ h)
    (M : Bool → Fin n → Finset (Fin n))
    (hM : ∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1) :
    ∃ C : Circuit,
      NestedCover.ReadsBack (2 * n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∀ b i, ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
        (C.wires (List.ofFn fun idx : Fin (2 * n) => decide (idx = l))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2 * j.val + (if j = i then 1 else 0))) ∧
      (∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
        ∀ j < C.size, level (2 * n + j) ≤ h ∧
          ∀ w ∈ (NestedCover.gateAt C j).inputs, level w < level (2 * n + j)) := by
  let enc : Fin n → Fin n → Fin (2 * n) := fun i j =>
    ⟨2 * j.val + (if j = i then 1 else 0), by
      have hj := j.isLt
      split_ifs <;> omega⟩
  let tgt : Bool → Fin n → Finset (Fin (2 * n)) := fun b i => (M b i).image (enc i)
  let targets : List (Finset (Fin (2 * n))) :=
    (List.finRange n).flatMap fun i => [tgt false i, tgt true i]
  have htgt : ∀ S ∈ targets, S.Nonempty ∧ S.card ≤ 2 ^ h := by
    intro S hS
    simp only [targets, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hS
    obtain ⟨i, rfl | rfl⟩ := hS
    · refine ⟨⟨enc i i, Finset.mem_image_of_mem _ (hM false i).1⟩, ?_⟩
      exact le_trans Finset.card_image_le (le_trans (hM false i).2 hdh)
    · refine ⟨⟨enc i i, Finset.mem_image_of_mem _ (hM true i).1⟩, ?_⟩
      exact le_trans Finset.card_image_le (le_trans (hM true i).2 hdh)
  obtain ⟨gs, hgood, hall⟩ := build_all_targets targets htgt
  let C : Circuit := ⟨gs.map Prod.fst, 0⟩
  have hCsize : C.size = gs.length := by simp [C, Circuit.size]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro j hj i hi
    have hj' : j < gs.length := by simpa [C] using hj
    obtain ⟨_, ⟨a, b, hin, ha, hb, _, _⟩, _⟩ := hgood j hj'
    have hgat : NestedCover.gateAt C j = (gs[j]).1 := by
      simp [NestedCover.gateAt, C, List.getD_eq_getElem?_getD, hj']
    rw [hgat, hin] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption
  · intro g hg
    simp only [C, List.mem_map] at hg
    obtain ⟨⟨g', lv⟩, hmem, rfl⟩ := hg
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
    obtain ⟨hop, ⟨a, b, hin, _⟩, _⟩ := hgood j hj
    rw [← hjeq]
    exact ⟨hop, by simp [hin]⟩
  · intro b i
    have hmem : tgt b i ∈ targets := by
      simp only [targets, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false]
      cases b
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr rfl⟩
    obtain ⟨w, hw, hev⟩ := hall (tgt b i) hmem
    refine ⟨w, by omega, fun l => ?_⟩
    have h1 := hev l
    change (C.wires (List.ofFn fun idx : Fin (2 * n) => decide (idx = l))).getD w false =
      decide (l ∈ tgt b i) at h1
    rw [h1]
    congr 1
    simp only [tgt, Finset.mem_image, enc, Fin.ext_iff, eq_comm]
  · refine ⟨lvOf (2 * n) gs, ?_, ?_⟩
    · intro w hw
      simp [lvOf, hw]
    · intro j hj
      have hj' : j < gs.length := by omega
      obtain ⟨_, ⟨a, b, hin, ha, hb, hla, hlb⟩, hle⟩ := hgood j hj'
      have hlvj : lvOf (2 * n) gs (2 * n + j) = (gs[j]).2 := by
        have hnot : ¬ (2 * n + j < 2 * n) := by omega
        simp [lvOf, hnot, List.getD_eq_getElem?_getD, hj']
      have hgat : NestedCover.gateAt C j = (gs[j]).1 := by
        simp [NestedCover.gateAt, C, List.getD_eq_getElem?_getD, hj']
      rw [hlvj, hgat, hin]
      refine ⟨hle, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> assumption

private def Fits {n : Nat} (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)

private def ValidComb {n : Nat} (d : Nat) (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d + 1) ∧ Fits M

private def Mat {n : Nat} (d : Nat) (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i, A i i = false) ∧
  (∀ i, (Finset.univ.filter fun j => A i j = true).card = d) ∧
  (∀ j, (Finset.univ.filter fun i => A i j = true).card = d)

private def toMat {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (i j : Fin n) : Bool :=
  decide (i ≠ j ∧ j ∈ M false i)

private def ofMat {n : Nat} (A : Fin n → Fin n → Bool) : Bool → Fin n → Finset (Fin n)
  | false, i => insert i (Finset.univ.filter fun j => A i j = true)
  | true, j => insert j (Finset.univ.filter fun i => i ≠ j ∧ A i j = false)

private lemma fits_iff_cover {n : Nat} (M : Bool → Fin n → Finset (Fin n))
    (hdiag : ∀ b i, i ∈ M b i) :
    Fits M ↔ ∀ i z : Fin n, i ≠ z → z ∈ M false i ∨ i ∈ M true z := by
  constructor
  · intro h i z hne
    obtain ⟨j, hjf, hjt, hiff⟩ := h i z hne
    by_cases hji : j = i
    · subst hji
      exact Or.inr hjt
    · have hjz : j = z := by
        by_contra hne'
        exact hji (hiff.mpr hne')
      subst hjz
      exact Or.inl hjf
  · intro h i z hne
    rcases h i z hne with hzf | hit
    · exact ⟨z, hzf, hdiag true z, by simp [hne.symm]⟩
    · exact ⟨i, hdiag false i, hit, by simp [hne]⟩

private lemma validComb_exact {n d : Nat} (hn : n = 2 * d + 1)
    {M : Bool → Fin n → Finset (Fin n)} (hM : ValidComb d M) :
    (∀ i z : Fin n, i ≠ z → (z ∈ M false i ↔ i ∉ M true z)) ∧
    (∀ i : Fin n, ((M false i).erase i).card = d) ∧
    (∀ z : Fin n, ((M true z).erase z).card = d) := by
  have hdiag : ∀ b i, i ∈ M b i := fun b i => (hM.1 b i).1
  have hcover := (fits_iff_cover M hdiag).mp hM.2
  have hle_f : ∀ i : Fin n, ((M false i).erase i).card ≤ d := by
    intro i
    have h1 := Finset.card_erase_of_mem (hM.1 false i).1
    have h2 := (hM.1 false i).2
    omega
  have hle_t : ∀ z : Fin n, ((M true z).erase z).card ≤ d := by
    intro z
    have h1 := Finset.card_erase_of_mem (hM.1 true z).1
    have h2 := (hM.1 true z).2
    omega
  let offDiag : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  let P₁ : Finset (Fin n × Fin n) := offDiag.filter fun p => p.2 ∈ M false p.1
  let P₂ : Finset (Fin n × Fin n) := offDiag.filter fun p => p.1 ∈ M true p.2
  have hoff_card : offDiag.card = n * (2 * d) := by
    have h1 : offDiag.card = ∑ i : Fin n, ((Finset.univ : Finset (Fin n)).erase i).card := by
      have hbi : offDiag = Finset.univ.biUnion fun i : Fin n =>
          ((Finset.univ : Finset (Fin n)).erase i).image fun j => (i, j) := by
        ext ⟨i, j⟩
        simp [offDiag, ne_comm]
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).2
      · intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, heq⟩ := hp2
        exact hne (Prod.mk.inj heq).1.symm
    rw [h1]
    simp [Finset.card_erase_of_mem, hn]
  have hP₁_card : P₁.card = ∑ i : Fin n, ((M false i).erase i).card := by
    have hbi : P₁ = Finset.univ.biUnion fun i : Fin n =>
        ((M false i).erase i).image fun j => (i, j) := by
      ext ⟨i, j⟩
      simp [P₁, offDiag, ne_comm, and_comm]
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).2
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  have hP₂_card : P₂.card = ∑ z : Fin n, ((M true z).erase z).card := by
    have hbi : P₂ = Finset.univ.biUnion fun z : Fin n =>
        ((M true z).erase z).image fun i => (i, z) := by
      ext ⟨i, z⟩
      simp [P₂, offDiag, and_comm]
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun z _ => ?_
      exact Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).1
    · intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).2.symm
  have hunion : P₁ ∪ P₂ = offDiag := by
    ext ⟨i, z⟩
    simp only [Finset.mem_union, P₁, P₂, offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hne
      rcases hcover i z hne with h1 | h2
      · exact Or.inl ⟨hne, h1⟩
      · exact Or.inr ⟨hne, h2⟩
  have hP₁_le : P₁.card ≤ n * d := by
    rw [hP₁_card]
    calc ∑ i : Fin n, ((M false i).erase i).card
        ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hle_f i
      _ = n * d := by simp
  have hP₂_le : P₂.card ≤ n * d := by
    rw [hP₂_card]
    calc ∑ z : Fin n, ((M true z).erase z).card
        ≤ ∑ _z : Fin n, d := Finset.sum_le_sum fun z _ => hle_t z
      _ = n * d := by simp
  have hadd := Finset.card_union_add_card_inter P₁ P₂
  have hmul : n * (2 * d) = n * d + n * d := by ring
  rw [hunion, hoff_card, hmul] at hadd
  have hinter0 : (P₁ ∩ P₂).card = 0 := by omega
  have hP₁_eq : P₁.card = n * d := by omega
  have hP₂_eq : P₂.card = n * d := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro i z hne
    constructor
    · intro hzf hit
      have hmem : (i, z) ∈ P₁ ∩ P₂ := by
        simp [P₁, P₂, offDiag, hne, hzf, hit]
      have := Finset.card_pos.mpr ⟨(i, z), hmem⟩
      omega
    · intro hnot
      rcases hcover i z hne with h1 | h2
      · exact h1
      · exact False.elim (hnot h2)
  · intro i
    have hsum : ∑ k : Fin n, ((M false k).erase k).card = ∑ _k : Fin n, d := by
      rw [← hP₁_card, hP₁_eq]; simp
    by_contra hne
    have hlt : ((M false i).erase i).card < d := Nat.lt_of_le_of_ne (hle_f i) hne
    have hstrict : ∑ k : Fin n, ((M false k).erase k).card < ∑ _k : Fin n, d :=
      Finset.sum_lt_sum (fun k _ => hle_f k) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  · intro z
    have hsum : ∑ k : Fin n, ((M true k).erase k).card = ∑ _k : Fin n, d := by
      rw [← hP₂_card, hP₂_eq]; simp
    by_contra hne
    have hlt : ((M true z).erase z).card < d := Nat.lt_of_le_of_ne (hle_t z) hne
    have hstrict : ∑ k : Fin n, ((M true k).erase k).card < ∑ _k : Fin n, d :=
      Finset.sum_lt_sum (fun k _ => hle_t k) ⟨z, Finset.mem_univ z, hlt⟩
    omega

private lemma toMat_mat {n d : Nat} (hn : n = 2 * d + 1)
    {M : Bool → Fin n → Finset (Fin n)} (hM : ValidComb d M) :
    Mat d (toMat M) := by
  obtain ⟨hcomp, hrf, hrt⟩ := validComb_exact hn hM
  refine ⟨?_, ?_, ?_⟩
  · intro i; simp [toMat]
  · intro i
    have heq : (Finset.univ.filter fun j : Fin n => toMat M i j = true) = (M false i).erase i := by
      ext j
      simp [toMat, ne_comm]
    rw [heq, hrf i]
  · intro j
    let S₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => toMat M i j = true
    let S₂ : Finset (Fin n) := (M true j).erase j
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, toMat, decide_eq_true_eq] at hi1
      simp only [S₂, Finset.mem_erase] at hi2
      exact (hcomp i j hi1.1).mp hi1.2 hi2.2
    have hunion : S₁ ∪ S₂ = (Finset.univ : Finset (Fin n)).erase j := by
      ext i
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        toMat, decide_eq_true_eq, Finset.mem_erase]
      constructor
      · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
      · intro hne
        by_cases h : i ∈ M true j
        · exact Or.inr ⟨hne, h⟩
        · exact Or.inl ⟨hne, (hcomp i j hne).mpr h⟩
    have hcard : S₁.card + S₂.card = ((Finset.univ : Finset (Fin n)).erase j).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have her : ((Finset.univ : Finset (Fin n)).erase j).card = 2 * d := by
      simp [Finset.card_erase_of_mem, hn]
    have hs2 : S₂.card = d := hrt j
    change S₁.card = d
    omega

private lemma ofMat_toMat {n d : Nat} (hn : n = 2 * d + 1)
    {M : Bool → Fin n → Finset (Fin n)} (hM : ValidComb d M) :
    ofMat (toMat M) = M := by
  obtain ⟨hcomp, _, _⟩ := validComb_exact hn hM
  funext b i
  cases b
  · ext j
    simp only [ofMat, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, toMat,
      decide_eq_true_eq]
    by_cases hji : j = i
    · subst hji; simp [(hM.1 false j).1]
    · simp [hji, Ne.symm hji]
  · ext k
    simp only [ofMat, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, toMat,
      decide_eq_false_iff_not, not_and]
    by_cases hki : k = i
    · subst hki; simp [(hM.1 true k).1]
    · constructor
      · rintro (rfl | ⟨_, hnot⟩)
        · exact (hM.1 true k).1
        · by_contra hnt
          exact hnot hki ((hcomp k i hki).mpr hnt)
      · intro hk
        exact Or.inr ⟨hki, fun _ hkf => (hcomp k i hki).mp hkf hk⟩

private lemma ofMat_validComb {n d : Nat} (hn : n = 2 * d + 1)
    {A : Fin n → Fin n → Bool} (hA : Mat d A) :
    ValidComb d (ofMat A) := by
  refine ⟨?_, ?_⟩
  · intro b i
    cases b
    · refine ⟨Finset.mem_insert_self .., ?_⟩
      calc (insert i (Finset.univ.filter fun j => A i j = true)).card
          ≤ (Finset.univ.filter fun j => A i j = true).card + 1 := Finset.card_insert_le _ _
        _ = d + 1 := by rw [hA.2.1 i]
    · refine ⟨Finset.mem_insert_self .., ?_⟩
      let S₁ : Finset (Fin n) := Finset.univ.filter fun k => A k i = true
      let S₂ : Finset (Fin n) := Finset.univ.filter fun k => k ≠ i ∧ A k i = false
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        rw [hk1] at hk2
        exact Bool.false_ne_true hk2.2.symm
      have hunion : S₁ ∪ S₂ = (Finset.univ : Finset (Fin n)).erase i := by
        ext k
        simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          Finset.mem_erase]
        constructor
        · rintro (h1 | ⟨hne, _⟩)
          · intro rfl; rw [hA.1 k] at h1; exact Bool.false_ne_true h1
          · exact hne
        · intro hne
          cases h : A k i
          · exact Or.inr ⟨hne, rfl⟩
          · exact Or.inl rfl
      have hcard : S₁.card + S₂.card = 2 * d := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
        simp [Finset.card_erase_of_mem, hn]
      have hs1 : S₁.card = d := hA.2.2 i
      have hs2 : S₂.card = d := by omega
      calc (insert i S₂).card ≤ S₂.card + 1 := Finset.card_insert_le _ _
        _ = d + 1 := by rw [hs2]
  · rw [fits_iff_cover (ofMat A) (fun b i => by cases b <;> exact Finset.mem_insert_self ..)]
    intro i z hne
    cases h : A i z
    · exact Or.inr (Finset.mem_insert_of_mem (by simp [hne, h]))
    · exact Or.inl (Finset.mem_insert_of_mem (by simp [h]))

private lemma toMat_ofMat {n d : Nat} {A : Fin n → Fin n → Bool} (hA : Mat d A) :
    toMat (ofMat A) = A := by
  funext i j
  simp only [toMat, ofMat, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hji : i = j
  · subst hji; simp [hA.1 i]
  · have hne : j ≠ i := Ne.symm hji
    simp [hji, hne]

private def lostVal {n : Nat} (M B : Bool → Fin n → Finset (Fin n)) : Nat :=
  Finset.univ.sum fun i : Fin n =>
    (M false i \ B false i).card + (M true i \ B true i).card

private def dMinus {n : Nat} (A₁ A₂ : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => A₁ p.1 p.2 = true ∧ A₂ p.1 p.2 = false

private def dPlus {n : Nat} (A₁ A₂ : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => A₁ p.1 p.2 = false ∧ A₂ p.1 p.2 = true

private lemma lostVal_eq_dMinus_add_dPlus {n d : Nat} (hn : n = 2 * d + 1)
    {M B : Bool → Fin n → Finset (Fin n)} (hM : ValidComb d M) (hB : ValidComb d B) :
    lostVal M B = (dMinus (toMat M) (toMat B)).card + (dPlus (toMat M) (toMat B)).card := by
  obtain ⟨hcompM, _, _⟩ := validComb_exact hn hM
  obtain ⟨hcompB, _, _⟩ := validComb_exact hn hB
  unfold lostVal
  rw [Finset.sum_add_distrib]
  congr 1
  · have hbi : dMinus (toMat M) (toMat B) = Finset.univ.biUnion fun i : Fin n =>
        (M false i \ B false i).image fun j => (i, j) := by
      ext ⟨i, j⟩
      simp only [dMinus, Finset.mem_filter, Finset.mem_univ, true_and, toMat, decide_eq_true_eq,
        decide_eq_false_iff_not, not_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hne, h1⟩, h2⟩
        exact ⟨i, j, ⟨h1, h2 hne⟩, rfl, rfl⟩
      · rintro ⟨i', j', ⟨h1, h2⟩, rfl, rfl⟩
        have hne : i' ≠ j' := by
          intro heq; subst heq; exact h2 (hB.1 false i').1
        exact ⟨⟨hne, h1⟩, fun _ => h2⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact (Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).2).symm
    · intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  · have hbi : dPlus (toMat M) (toMat B) = Finset.univ.biUnion fun z : Fin n =>
        (M true z \ B true z).image fun i => (i, z) := by
      ext ⟨i, z⟩
      simp only [dPlus, Finset.mem_filter, Finset.mem_univ, true_and, toMat, decide_eq_true_eq,
        decide_eq_false_iff_not, not_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h1, ⟨hne, h2⟩⟩
        have hm : i ∈ M true z := by
          by_contra hnt; exact h1 hne ((hcompM i z hne).mpr hnt)
        have hb : i ∉ B true z := (hcompB i z hne).mp h2
        exact ⟨z, i, ⟨hm, hb⟩, rfl, rfl⟩
      · rintro ⟨z', i', ⟨hm, hb⟩, rfl, rfl⟩
        have hne : i' ≠ z' := by
          intro heq; subst heq; exact hb (hB.1 true i').1
        exact ⟨fun _ hmf => (hcompM i' z' hne).mp hmf hm, ⟨hne, (hcompB i' z' hne).mpr hb⟩⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun z _ => ?_
      exact (Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).1).symm
    · intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).2.symm

private lemma row_balance {n d : Nat} {A₁ A₂ : Fin n → Fin n → Bool}
    (h1 : Mat d A₁) (h2 : Mat d A₂) (i : Fin n) :
    (Finset.univ.filter fun j => A₁ i j = true ∧ A₂ i j = false).card =
    (Finset.univ.filter fun j => A₁ i j = false ∧ A₂ i j = true).card := by
  let S10 := Finset.univ.filter fun j : Fin n => A₁ i j = true ∧ A₂ i j = false
  let S01 := Finset.univ.filter fun j : Fin n => A₁ i j = false ∧ A₂ i j = true
  let S11 := Finset.univ.filter fun j : Fin n => A₁ i j = true ∧ A₂ i j = true
  have h1eq : S10 ∪ S11 = Finset.univ.filter fun j => A₁ i j = true := by
    ext j; simp only [S10, S11, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases A₂ i j <;> simp
  have h2eq : S01 ∪ S11 = Finset.univ.filter fun j => A₂ i j = true := by
    ext j; simp only [S01, S11, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases A₁ i j <;> simp
  have hd1 : Disjoint S10 S11 := by
    rw [Finset.disjoint_left]; intro j ha hb
    simp only [S10, S11, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha.2] at hb; exact Bool.false_ne_true hb.2
  have hd2 : Disjoint S01 S11 := by
    rw [Finset.disjoint_left]; intro j ha hb
    simp only [S01, S11, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha.1] at hb; exact Bool.false_ne_true hb.1
  have hc1 : S10.card + S11.card = d := by
    rw [← Finset.card_union_of_disjoint hd1, h1eq, h1.2.1 i]
  have hc2 : S01.card + S11.card = d := by
    rw [← Finset.card_union_of_disjoint hd2, h2eq, h2.2.1 i]
  change S10.card = S01.card
  omega

private lemma col_balance {n d : Nat} {A₁ A₂ : Fin n → Fin n → Bool}
    (h1 : Mat d A₁) (h2 : Mat d A₂) (j : Fin n) :
    (Finset.univ.filter fun i => A₁ i j = true ∧ A₂ i j = false).card =
    (Finset.univ.filter fun i => A₁ i j = false ∧ A₂ i j = true).card := by
  let S10 := Finset.univ.filter fun i : Fin n => A₁ i j = true ∧ A₂ i j = false
  let S01 := Finset.univ.filter fun i : Fin n => A₁ i j = false ∧ A₂ i j = true
  let S11 := Finset.univ.filter fun i : Fin n => A₁ i j = true ∧ A₂ i j = true
  have h1eq : S10 ∪ S11 = Finset.univ.filter fun i => A₁ i j = true := by
    ext i; simp only [S10, S11, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases A₂ i j <;> simp
  have h2eq : S01 ∪ S11 = Finset.univ.filter fun i => A₂ i j = true := by
    ext i; simp only [S01, S11, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases A₁ i j <;> simp
  have hd1 : Disjoint S10 S11 := by
    rw [Finset.disjoint_left]; intro i ha hb
    simp only [S10, S11, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha.2] at hb; exact Bool.false_ne_true hb.2
  have hd2 : Disjoint S01 S11 := by
    rw [Finset.disjoint_left]; intro i ha hb
    simp only [S01, S11, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha.1] at hb; exact Bool.false_ne_true hb.1
  have hc1 : S10.card + S11.card = d := by
    rw [← Finset.card_union_of_disjoint hd1, h1eq, h1.2.2 j]
  have hc2 : S01.card + S11.card = d := by
    rw [← Finset.card_union_of_disjoint hd2, h2eq, h2.2.2 j]
  change S10.card = S01.card
  omega

private lemma dMinus_card_eq_dPlus_card {n d : Nat} {A₁ A₂ : Fin n → Fin n → Bool}
    (h1 : Mat d A₁) (h2 : Mat d A₂) :
    (dMinus A₁ A₂).card = (dPlus A₁ A₂).card := by
  have hbi1 : dMinus A₁ A₂ = Finset.univ.biUnion fun i : Fin n =>
      (Finset.univ.filter fun j => A₁ i j = true ∧ A₂ i j = false).image fun j => (i, j) := by
    ext ⟨i, j⟩; simp [dMinus]
  have hbi2 : dPlus A₁ A₂ = Finset.univ.biUnion fun i : Fin n =>
      (Finset.univ.filter fun j => A₁ i j = false ∧ A₂ i j = true).image fun j => (i, j) := by
    ext ⟨i, j⟩; simp [dPlus]
  rw [hbi1, hbi2, Finset.card_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).2,
        Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).2]
    exact row_balance h1 h2 i
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq⟩ := hp2
    exact hne (Prod.mk.inj heq).1.symm
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq⟩ := hp2
    exact hne (Prod.mk.inj heq).1.symm

private lemma mat_diff_ge_four {n d : Nat} {A₁ A₂ : Fin n → Fin n → Bool}
    (h1 : Mat d A₁) (h2 : Mat d A₂) (hne : A₁ ≠ A₂) :
    4 ≤ (dMinus A₁ A₂).card + (dPlus A₁ A₂).card := by
  have hbal := dMinus_card_eq_dPlus_card h1 h2
  have hne_dm : (dMinus A₁ A₂).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdm0 : (dMinus A₁ A₂).card = 0 := by simp [hemp]
    have hdp0 : (dPlus A₁ A₂).card = 0 := by omega
    apply hne
    funext i j
    cases ha : A₁ i j <;> cases hb : A₂ i j
    · rfl
    · have : (i, j) ∈ dPlus A₁ A₂ := by simp [dPlus, ha, hb]
      have := Finset.card_pos.mpr ⟨(i, j), this⟩
      omega
    · have : (i, j) ∈ dMinus A₁ A₂ := by simp [dMinus, ha, hb]
      have := Finset.card_pos.mpr ⟨(i, j), this⟩
      omega
    · rfl
  obtain ⟨⟨i₁, j₁⟩, h11⟩ := hne_dm
  simp only [dMinus, Finset.mem_filter, Finset.mem_univ, true_and] at h11
  have hr1 : 0 < (Finset.univ.filter fun j => A₁ i₁ j = false ∧ A₂ i₁ j = true).card := by
    rw [← row_balance h1 h2 i₁]
    exact Finset.card_pos.mpr ⟨j₁, by simp [h11]⟩
  obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp hr1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₂
  have hc1 : 0 < (Finset.univ.filter fun i => A₁ i j₁ = false ∧ A₂ i j₁ = true).card := by
    rw [← col_balance h1 h2 j₁]
    exact Finset.card_pos.mpr ⟨i₁, by simp [h11]⟩
  obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp hc1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₂
  have hi12 : i₁ ≠ i₂ := by
    intro heq; subst heq; rw [h11.1] at hi₂; exact Bool.false_ne_true hi₂.1.symm
  have hr2 : 0 < (Finset.univ.filter fun j => A₁ i₂ j = true ∧ A₂ i₂ j = false).card := by
    rw [row_balance h1 h2 i₂]
    exact Finset.card_pos.mpr ⟨j₁, by simp [hi₂]⟩
  obtain ⟨j₃, hj₃⟩ := Finset.card_pos.mp hr2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₃
  have hdm2 : 2 ≤ (dMinus A₁ A₂).card := by
    have hsub : ({(i₁, j₁), (i₂, j₃)} : Finset (Fin n × Fin n)) ⊆ dMinus A₁ A₂ := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [dMinus, h11, hj₃]
    have hpair : ({(i₁, j₁), (i₂, j₃)} : Finset (Fin n × Fin n)).card = 2 := by
      rw [Finset.card_pair]
      intro heq
      exact hi12 (Prod.mk.inj heq).1
    calc 2 = ({(i₁, j₁), (i₂, j₃)} : Finset (Fin n × Fin n)).card := hpair.symm
      _ ≤ (dMinus A₁ A₂).card := Finset.card_le_card hsub
  omega

private def rectFlip {n : Nat} (A : Fin n → Fin n → Bool) (i₁ i₂ j₁ j₂ : Fin n)
    (i j : Fin n) : Bool :=
  if (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂) then false
  else if (i = i₁ ∧ j = j₂) ∨ (i = i₂ ∧ j = j₁) then true
  else A i j

private lemma rectFlip_swap {n : Nat} (A : Fin n → Fin n → Bool) (i₁ i₂ j₁ j₂ : Fin n) :
    rectFlip A i₁ i₂ j₁ j₂ = rectFlip A i₂ i₁ j₂ j₁ := by
  funext i j
  simp only [rectFlip]
  by_cases h1 : (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)
  · have h1' : (i = i₂ ∧ j = j₂) ∨ (i = i₁ ∧ j = j₁) := h1.symm
    simp [h1, h1']
  · have h1' : ¬ ((i = i₂ ∧ j = j₂) ∨ (i = i₁ ∧ j = j₁)) := fun h => h1 h.symm
    by_cases h2 : (i = i₁ ∧ j = j₂) ∨ (i = i₂ ∧ j = j₁)
    · have h2' : (i = i₂ ∧ j = j₁) ∨ (i = i₁ ∧ j = j₂) := h2.symm
      simp [h1, h1', h2, h2']
    · have h2' : ¬ ((i = i₂ ∧ j = j₁) ∨ (i = i₁ ∧ j = j₂)) := fun h => h2 h.symm
      simp [h1, h1', h2, h2']

private lemma rectFlip_mat_and_diff {n d : Nat} {A : Fin n → Fin n → Bool}
    (hA : Mat d A) {i₁ i₂ j₁ j₂ : Fin n}
    (hi : i₁ ≠ i₂)
    (hj1i1 : j₁ ≠ i₁) (hj1i2 : j₁ ≠ i₂) (hj2i1 : j₂ ≠ i₁) (hj2i2 : j₂ ≠ i₂)
    (h11 : A i₁ j₁ = true) (h21 : A i₂ j₁ = false)
    (h22 : A i₂ j₂ = true) (h12 : A i₁ j₂ = false) :
    Mat d (rectFlip A i₁ i₂ j₁ j₂) ∧
    dMinus A (rectFlip A i₁ i₂ j₁ j₂) = {(i₁, j₁), (i₂, j₂)} ∧
    dPlus A (rectFlip A i₁ i₂ j₁ j₂) = {(i₁, j₂), (i₂, j₁)} := by
  have hj : j₁ ≠ j₂ := by
    intro heq; subst heq; rw [h11] at h12; exact Bool.false_ne_true h12.symm
  let A' := rectFlip A i₁ i₂ j₁ j₂
  have hdm : dMinus A A' = {(i₁, j₁), (i₂, j₂)} := by
    ext ⟨i, j⟩
    simp only [dMinus, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, A', rectFlip]
    by_cases h1 : (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h11, h22]
    · by_cases h2 : (i = i₁ ∧ j = j₂) ∨ (i = i₂ ∧ j = j₁)
      · simp [h1, h2]
      · simp [h1, h2]
  have hdp : dPlus A A' = {(i₁, j₂), (i₂, j₁)} := by
    ext ⟨i, j⟩
    simp only [dPlus, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, A', rectFlip]
    by_cases h1 : (i = i₁ ∧ j = j₁) ∨ (i = i₂ ∧ j = j₂)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hj, hi]
      · simp [hj.symm, hi.symm]
    · by_cases h2 : (i = i₁ ∧ j = j₂) ∨ (i = i₂ ∧ j = j₁)
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [h12, hj.symm, hi]
        · simp [h21, hi.symm, hj]
      · simp [h1, h2]
  refine ⟨⟨?_, ?_, ?_⟩, hdm, hdp⟩
  · intro i
    simp only [rectFlip]
    split_ifs with h1 h2
    · rfl
    · rcases h2 with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact False.elim (hj2i1 h.symm)
      · exact False.elim (hj1i2 h.symm)
    · exact hA.1 i
  · intro i
    by_cases h1 : i = i₁
    · subst h1
      have heq : (Finset.univ.filter fun j => A' i j = true) =
          insert j₂ ((Finset.univ.filter fun j => A i j = true).erase j₁) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, A', rectFlip]
        by_cases hj1 : j = j₁
        · subst hj1; simp [hi, hj]
        · by_cases hj2 : j = j₂
          · subst hj2; simp [hi, hj.symm]
          · simp [hi, hj1, hj2]
      rw [heq]
      have hnotmem : j₂ ∉ (Finset.univ.filter fun j => A i j = true).erase j₁ := by
        simp [h12]
      have hmem : j₁ ∈ Finset.univ.filter fun j => A i j = true := by simp [h11]
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hmem, hA.2.1 i]
      have hpos : 0 < d := by
        rw [← hA.2.1 i]
        exact Finset.card_pos.mpr ⟨j₁, hmem⟩
      omega
    · by_cases h2 : i = i₂
      · subst h2
        have heq : (Finset.univ.filter fun j => A' i j = true) =
            insert j₁ ((Finset.univ.filter fun j => A i j = true).erase j₂) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, A', rectFlip]
          by_cases hj2 : j = j₂
          · subst hj2; simp [hi.symm, hj.symm]
          · by_cases hj1 : j = j₁
            · subst hj1; simp [hi.symm, hj]
            · simp [hi.symm, hj1, hj2]
        rw [heq]
        have hnotmem : j₁ ∉ (Finset.univ.filter fun j => A i j = true).erase j₂ := by
          simp [h21]
        have hmem : j₂ ∈ Finset.univ.filter fun j => A i j = true := by simp [h22]
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hmem, hA.2.1 i]
        have hpos : 0 < d := by
          rw [← hA.2.1 i]
          exact Finset.card_pos.mpr ⟨j₂, hmem⟩
        omega
      · have heq : (Finset.univ.filter fun j => A' i j = true) =
            Finset.univ.filter fun j => A i j = true := by
          ext j; simp [A', rectFlip, h1, h2]
        rw [heq, hA.2.1 i]
  · intro j
    by_cases h1 : j = j₁
    · subst h1
      have heq : (Finset.univ.filter fun i => A' i j = true) =
          insert i₂ ((Finset.univ.filter fun i => A i j = true).erase i₁) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, A', rectFlip]
        by_cases hi1 : i = i₁
        · subst hi1; simp [hi, hj]
        · by_cases hi2 : i = i₂
          · subst hi2; simp [hi.symm, hj]
          · simp [hi1, hi2, hj]
      rw [heq]
      have hnotmem : i₂ ∉ (Finset.univ.filter fun i => A i j = true).erase i₁ := by
        simp [h21]
      have hmem : i₁ ∈ Finset.univ.filter fun i => A i j = true := by simp [h11]
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hmem, hA.2.2 j]
      have hpos : 0 < d := by
        rw [← hA.2.2 j]
        exact Finset.card_pos.mpr ⟨i₁, hmem⟩
      omega
    · by_cases h2 : j = j₂
      · subst h2
        have heq : (Finset.univ.filter fun i => A' i j = true) =
            insert i₁ ((Finset.univ.filter fun i => A i j = true).erase i₂) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, A', rectFlip]
          by_cases hi2 : i = i₂
          · subst hi2; simp [hi.symm, hj.symm]
          · by_cases hi1 : i = i₁
            · subst hi1; simp [hi, hj.symm]
            · simp [hi1, hi2, hj.symm]
        rw [heq]
        have hnotmem : i₁ ∉ (Finset.univ.filter fun i => A i j = true).erase i₂ := by
          simp [h12]
        have hmem : i₂ ∈ Finset.univ.filter fun i => A i j = true := by simp [h22]
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hmem, hA.2.2 j]
        have hpos : 0 < d := by
          rw [← hA.2.2 j]
          exact Finset.card_pos.mpr ⟨i₂, hmem⟩
        omega
      · have heq : (Finset.univ.filter fun i => A' i j = true) =
            Finset.univ.filter fun i => A i j = true := by
          ext i; simp [A', rectFlip, h1, h2]
        rw [heq, hA.2.2 j]

private lemma mat_diff_eq_four_rect {n d : Nat} {A₁ A₂ : Fin n → Fin n → Bool}
    (h1 : Mat d A₁) (h2 : Mat d A₂)
    (h4 : (dMinus A₁ A₂).card + (dPlus A₁ A₂).card = 4) :
    ∃ i₁ i₂ j₁ j₂ : Fin n, i₁ < i₂ ∧
      j₁ ≠ i₁ ∧ j₁ ≠ i₂ ∧ j₂ ≠ i₁ ∧ j₂ ≠ i₂ ∧
      A₁ i₁ j₁ = true ∧ A₁ i₂ j₁ = false ∧
      A₁ i₂ j₂ = true ∧ A₁ i₁ j₂ = false ∧
      A₂ = rectFlip A₁ i₁ i₂ j₁ j₂ := by
  have hbal := dMinus_card_eq_dPlus_card h1 h2
  have hdm2 : (dMinus A₁ A₂).card = 2 := by omega
  have hdp2 : (dPlus A₁ A₂).card = 2 := by omega
  obtain ⟨⟨r₁, c₁⟩, h11⟩ := Finset.card_pos.mp (by omega : 0 < (dMinus A₁ A₂).card)
  simp only [dMinus, Finset.mem_filter, Finset.mem_univ, true_and] at h11
  have hr1 : 0 < (Finset.univ.filter fun j => A₁ r₁ j = false ∧ A₂ r₁ j = true).card := by
    rw [← row_balance h1 h2 r₁]
    exact Finset.card_pos.mpr ⟨c₁, by simp [h11]⟩
  obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp hr1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₂
  have hc1 : 0 < (Finset.univ.filter fun i => A₁ i c₁ = false ∧ A₂ i c₁ = true).card := by
    rw [← col_balance h1 h2 c₁]
    exact Finset.card_pos.mpr ⟨r₁, by simp [h11]⟩
  obtain ⟨r₂, hr₂⟩ := Finset.card_pos.mp hc1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₂
  have hr12 : r₁ ≠ r₂ := by
    intro heq; subst heq; rw [h11.1] at hr₂; exact Bool.false_ne_true hr₂.1.symm
  have hc12 : c₁ ≠ c₂ := by
    intro heq; subst heq; rw [h11.1] at hc₂; exact Bool.false_ne_true hc₂.1.symm
  have hdp_eq : dPlus A₁ A₂ = {(r₁, c₂), (r₂, c₁)} := by
    have hsub : ({(r₁, c₂), (r₂, c₁)} : Finset (Fin n × Fin n)) ⊆ dPlus A₁ A₂ := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [dPlus, hc₂, hr₂]
    have hcard : ({(r₁, c₂), (r₂, c₁)} : Finset (Fin n × Fin n)).card = 2 := by
      rw [Finset.card_pair]; intro heq; exact hr12 (Prod.mk.inj heq).1
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hr2m : 0 < (Finset.univ.filter fun j => A₁ r₂ j = true ∧ A₂ r₂ j = false).card := by
    rw [row_balance h1 h2 r₂]
    exact Finset.card_pos.mpr ⟨c₁, by simp [hr₂]⟩
  obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp hr2m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₃
  have hdm_eq : dMinus A₁ A₂ = {(r₁, c₁), (r₂, c₃)} := by
    have hsub : ({(r₁, c₁), (r₂, c₃)} : Finset (Fin n × Fin n)) ⊆ dMinus A₁ A₂ := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [dMinus, h11, hc₃]
    have hcard : ({(r₁, c₁), (r₂, c₃)} : Finset (Fin n × Fin n)).card = 2 := by
      rw [Finset.card_pair]; intro heq; exact hr12 (Prod.mk.inj heq).1
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hcol2 : 0 < (Finset.univ.filter fun i => A₁ i c₂ = true ∧ A₂ i c₂ = false).card := by
    rw [col_balance h1 h2 c₂]
    exact Finset.card_pos.mpr ⟨r₁, by simp [hc₂]⟩
  obtain ⟨r₃, hr₃⟩ := Finset.card_pos.mp hcol2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₃
  have hr3_mem : (r₃, c₂) ∈ dMinus A₁ A₂ := by simp [dMinus, hr₃]
  rw [hdm_eq] at hr3_mem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hr3_mem
  have hc32 : c₃ = c₂ := by
    rcases hr3_mem with ⟨_, h⟩ | ⟨_, h⟩
    · exact False.elim (hc12 h.symm)
    · exact h.symm
  subst c₃
  have hc1r1 : c₁ ≠ r₁ := by
    intro heq; subst heq; rw [h1.1 c₁] at h11; exact Bool.false_ne_true h11.1
  have hc1r2 : c₁ ≠ r₂ := by
    intro heq; subst heq; rw [h2.1 c₁] at hr₂; exact Bool.false_ne_true hr₂.2
  have hc2r1 : c₂ ≠ r₁ := by
    intro heq; subst heq; rw [h2.1 c₂] at hc₂; exact Bool.false_ne_true hc₂.2
  have hc2r2 : c₂ ≠ r₂ := by
    intro heq; subst heq; rw [h1.1 c₂] at hc₃; exact Bool.false_ne_true hc₃.1
  have hA2_eq : A₂ = rectFlip A₁ r₁ r₂ c₁ c₂ := by
    funext i j
    simp only [rectFlip]
    by_cases h1f : (i = r₁ ∧ j = c₁) ∨ (i = r₂ ∧ j = c₂)
    · rcases h1f with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [h11.2]
      · simp [hc₃.2]
    · by_cases h2f : (i = r₁ ∧ j = c₂) ∨ (i = r₂ ∧ j = c₁)
      · rcases h2f with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hc₂.2, hc12.symm, hr12]
        · simp [hr₂.2, hr12.symm, hc12]
      · simp only [h1f, h2f, ↓reduceIte]
        cases ha : A₁ i j <;> cases hb : A₂ i j
        · rfl
        · have hmem : (i, j) ∈ dPlus A₁ A₂ := by simp [dPlus, ha, hb]
          rw [hdp_eq] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          exact False.elim (h2f hmem)
        · have hmem : (i, j) ∈ dMinus A₁ A₂ := by simp [dMinus, ha, hb]
          rw [hdm_eq] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
          exact False.elim (h1f hmem)
        · rfl
  rcases lt_or_gt_of_ne hr12 with hlt | hgt
  · exact ⟨r₁, r₂, c₁, c₂, hlt, hc1r1, hc1r2, hc2r1, hc2r2, h11.1, hr₂.1, hc₃.1, hc₂.1, hA2_eq⟩
  · refine ⟨r₂, r₁, c₂, c₁, hgt, hc2r2, hc2r1, hc1r2, hc1r1, hc₃.1, hc₂.1, h11.1, hr₂.1, ?_⟩
    rw [hA2_eq, rectFlip_swap]

private def swapBank {n : Nat} (M : Bool → Fin n → Finset (Fin n)) (b : Bool) (i : Fin n) :
    Finset (Fin n) := M (!b) i

private lemma swapBank_invol {n : Nat} (M : Bool → Fin n → Finset (Fin n)) :
    swapBank (swapBank M) = M := by
  funext b i; simp [swapBank]

private lemma swapBank_validComb {n d : Nat} {M : Bool → Fin n → Finset (Fin n)}
    (hM : ValidComb d M) : ValidComb d (swapBank M) := by
  refine ⟨fun b i => hM.1 (!b) i, ?_⟩
  rw [fits_iff_cover (swapBank M) (fun b i => (hM.1 (!b) i).1)]
  have hcov := (fits_iff_cover M (fun b i => (hM.1 b i).1)).mp hM.2
  intro i z hne
  simpa [swapBank, or_comm] using hcov z i hne.symm

private lemma swapBank_lostVal {n : Nat} (M B : Bool → Fin n → Finset (Fin n)) :
    lostVal (swapBank M) (swapBank B) = lostVal M B := by
  unfold lostVal swapBank
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Nat.add_comm]

private lemma count_switches_false {n d : Nat} (hd : 2 ≤ d) (hn : n = 2 * d + 1)
    {M : Bool → Fin n → Finset (Fin n)} (hM : ValidComb d M)
    (F : Finset (Bool → Fin n → Finset (Fin n)))
    (hF : ∀ B, B ∈ F ↔ ValidComb d B ∧ lostVal M B = 4)
    {i j : Fin n} (hij : j ∈ (M false i).erase i) :
    d - 1 ≤ (F.filter fun B => j ∉ B false i).card := by
  classical
  let A := toMat M
  have hA : Mat d A := toMat_mat hn hM
  have hji : j ≠ i := (Finset.mem_erase.mp hij).1
  have hjM : j ∈ M false i := (Finset.mem_erase.mp hij).2
  have hAij : A i j = true := by simp [A, toMat, hji.symm, hjM]
  let R : Finset (Fin n) := Finset.univ.filter fun i' => i' ≠ j ∧ A i' j = false
  let C_lose : Finset (Fin n) := Finset.univ.filter fun j' => j' ≠ i ∧ A i j' = false
  let C_win_other : Finset (Fin n) := (Finset.univ.filter fun j' => A i j' = true).erase j
  have hR_card : R.card = d := by
    let S1 := Finset.univ.filter fun i' : Fin n => A i' j = true
    have hdisj : Disjoint S1 R := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [S1, R, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      rw [hk1] at hk2; exact Bool.false_ne_true hk2.2.symm
    have hunion : S1 ∪ R = (Finset.univ : Finset (Fin n)).erase j := by
      ext k
      simp only [Finset.mem_union, S1, R, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
        Finset.mem_erase]
      constructor
      · rintro (h1 | ⟨hne, _⟩)
        · intro rfl; rw [hA.1 k] at h1; exact Bool.false_ne_true h1
        · exact hne
      · intro hne
        cases h : A k j
        · exact Or.inr ⟨hne, rfl⟩
        · exact Or.inl rfl
    have hcard : S1.card + R.card = 2 * d := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      simp [Finset.card_erase_of_mem, hn]
    have hs1 : S1.card = d := hA.2.2 j
    omega
  have hCw_card : C_win_other.card = d - 1 := by
    have hmem : j ∈ Finset.univ.filter fun j' => A i j' = true := by simp [hAij]
    rw [Finset.card_erase_of_mem hmem, hA.2.1 i]
  have hi_not_R : i ∉ R := by simp [R, hAij]
  let All : Finset (Fin n × Fin n) := (R ×ˢ Finset.univ).filter fun p => A p.1 p.2 = true
  let T : Finset (Fin n × Fin n) := (R ×ˢ C_lose).filter fun p => A p.1 p.2 = true
  let P_i : Finset (Fin n × Fin n) := (R ×ˢ {i}).filter fun p => A p.1 p.2 = true
  let P_w : Finset (Fin n × Fin n) := (R ×ˢ C_win_other).filter fun p => A p.1 p.2 = true
  have hAll_card : All.card = d * d := by
    have hbi : All = R.biUnion fun i' =>
        (Finset.univ.filter fun j' => A i' j' = true).image fun j' => (i', j') := by
      ext ⟨i', j'⟩
      simp [All]
    rw [hbi, Finset.card_biUnion]
    · have hsum : ∑ i' ∈ R, ((Finset.univ.filter fun j' => A i' j' = true).image fun j' => (i', j')).card =
          ∑ _i' ∈ R, d := by
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).2]
        exact hA.2.1 i'
      rw [hsum]
      simp [hR_card]
    · intro a _ b _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  have hAll_sub : All ⊆ P_i ∪ P_w ∪ T := by
    intro ⟨i', j'⟩ hp
    simp only [All, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    rcases hp with ⟨hi'R, hAi'j'⟩
    have hj'ne : j' ≠ j := by
      intro heq; subst heq
      have := (Finset.mem_filter.mp hi'R).2.2
      rw [this] at hAi'j'
      exact Bool.false_ne_true hAi'j'
    by_cases hj'i : j' = i
    · subst hj'i
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [P_i, hi'R, hAi'j']))
    · cases hcol : A i j'
      · exact Finset.mem_union_right _ (by simp [T, C_lose, hi'R, hj'i, hcol, hAi'j'])
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (by simp [P_w, C_win_other, hi'R, hj'ne, hcol, hAi'j']))
  have hPi_le : P_i.card ≤ d := by
    calc P_i.card ≤ (R ×ˢ ({i} : Finset (Fin n))).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = d := by simp [hR_card]
  have hPw_le : P_w.card ≤ (d - 1) * (d - 1) := by
    have hbi : P_w = C_win_other.biUnion fun j' =>
        (R.filter fun i' => A i' j' = true).image fun i' => (i', j') := by
      ext ⟨i', j'⟩
      simp [P_w, and_comm, and_left_comm]
    rw [hbi, Finset.card_biUnion]
    · calc ∑ j' ∈ C_win_other, ((R.filter fun i' => A i' j' = true).image fun i' => (i', j')).card
          ≤ ∑ _j' ∈ C_win_other, (d - 1) := by
            refine Finset.sum_le_sum fun j' hj' => ?_
            rw [Finset.card_image_of_injective _ fun a b hab => (Prod.mk.inj hab).1]
            have hsub : (R.filter fun i' => A i' j' = true) ⊆
                (Finset.univ.filter fun i' => A i' j' = true).erase i := by
              intro i' hi'
              simp only [Finset.mem_filter] at hi'
              have hne : i' ≠ i := fun heq => hi_not_R (heq ▸ hi'.1)
              simp [hne, hi'.2]
            have himem : i ∈ Finset.univ.filter fun i' => A i' j' = true := by
              simp only [C_win_other, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
                true_and] at hj'
              simp [hj'.2]
            calc (R.filter fun i' => A i' j' = true).card
                ≤ ((Finset.univ.filter fun i' => A i' j' = true).erase i).card :=
                  Finset.card_le_card hsub
              _ = d - 1 := by rw [Finset.card_erase_of_mem himem, hA.2.2 j']
        _ = (d - 1) * (d - 1) := by simp [hCw_card]
    · intro a _ b _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).2.symm
  have hT_ge : d - 1 ≤ T.card := by
    have hc := Finset.card_le_card hAll_sub
    have h1 := Finset.card_union_le (P_i ∪ P_w) T
    have h2 := Finset.card_union_le P_i P_w
    have hsub : d = (d - 1) + 1 := by omega
    have hsq : d * d = (d - 1) * (d - 1) + 2 * (d - 1) + 1 := by
      conv_lhs => rw [hsub]
      ring
    omega
  let pairToB : Fin n × Fin n → (Bool → Fin n → Finset (Fin n)) :=
    fun p => ofMat (rectFlip A i p.1 j p.2)
  have hmem_F : ∀ p ∈ T, pairToB p ∈ F.filter fun B => j ∉ B false i := by
    intro ⟨i', j'⟩ hp
    simp only [T, R, C_lose, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hp
    obtain ⟨⟨⟨hi'j, hAi'j⟩, ⟨hj'i, hAij'⟩⟩, hAi'j'⟩ := hp
    have hii' : i ≠ i' := by
      intro heq; subst heq; rw [hAij] at hAi'j; exact Bool.false_ne_true hAi'j.symm
    have hj'i' : j' ≠ i' := by
      intro heq; subst heq; rw [hA.1 j'] at hAi'j'; exact Bool.false_ne_true hAi'j'
    obtain ⟨hmat', hdm', hdp'⟩ :=
      rectFlip_mat_and_diff hA hii' hji hi'j.symm hj'i hj'i' hAij hAi'j hAi'j' hAij'
    have hvc' : ValidComb d (pairToB (i', j')) := ofMat_validComb hn hmat'
    have hto : toMat (pairToB (i', j')) = rectFlip A i i' j j' := toMat_ofMat hmat'
    have hlost : lostVal M (pairToB (i', j')) = 4 := by
      rw [lostVal_eq_dMinus_add_dPlus hn hM hvc', hto]
      change (dMinus A (rectFlip A i i' j j')).card + (dPlus A (rectFlip A i i' j j')).card = 4
      rw [hdm', hdp', Finset.card_pair, Finset.card_pair]
      · intro heq; exact hii' (Prod.mk.inj heq).1
      · intro heq; exact hii' (Prod.mk.inj heq).1
    have hnot : j ∉ pairToB (i', j') false i := by
      simp [pairToB, ofMat, rectFlip, hji]
    exact Finset.mem_filter.mpr ⟨(hF _).mpr ⟨hvc', hlost⟩, hnot⟩
  have hinj : Set.InjOn pairToB (T : Set (Fin n × Fin n)) := by
    intro ⟨i1, j1⟩ hp1 ⟨i2, j2⟩ hp2 heq
    have hp1' := hp1
    have hp2' := hp2
    simp only [Finset.mem_coe, T, R, C_lose, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and] at hp1' hp2'
    obtain ⟨⟨⟨hi1j, hAi1j⟩, ⟨hj1i, hAij1⟩⟩, hAi1j1⟩ := hp1'
    obtain ⟨⟨⟨hi2j, hAi2j⟩, ⟨hj2i, hAij2⟩⟩, hAi2j2⟩ := hp2'
    have hii1 : i ≠ i1 := by
      intro h; subst h; rw [hAij] at hAi1j; exact Bool.false_ne_true hAi1j.symm
    have hii2 : i ≠ i2 := by
      intro h; subst h; rw [hAij] at hAi2j; exact Bool.false_ne_true hAi2j.symm
    have hj1i1 : j1 ≠ i1 := by
      intro h; subst h; rw [hA.1 j1] at hAi1j1; exact Bool.false_ne_true hAi1j1
    have hj2i2 : j2 ≠ i2 := by
      intro h; subst h; rw [hA.1 j2] at hAi2j2; exact Bool.false_ne_true hAi2j2
    obtain ⟨hm1, hdm1, _⟩ :=
      rectFlip_mat_and_diff hA hii1 hji hi1j.symm hj1i hj1i1 hAij hAi1j hAi1j1 hAij1
    obtain ⟨hm2, hdm2, _⟩ :=
      rectFlip_mat_and_diff hA hii2 hji hi2j.symm hj2i hj2i2 hAij hAi2j hAi2j2 hAij2
    have hmat_eq : rectFlip A i i1 j j1 = rectFlip A i i2 j j2 := by
      have h1 := toMat_ofMat hm1
      have h2 := toMat_ofMat hm2
      rw [← h1, ← h2]
      exact congrArg toMat heq
    have hset_eq : ({(i, j), (i1, j1)} : Finset (Fin n × Fin n)) = {(i, j), (i2, j2)} := by
      rw [← hdm1, ← hdm2, hmat_eq]
    have hmem : (i1, j1) ∈ ({(i, j), (i2, j2)} : Finset (Fin n × Fin n)) := by
      rw [← hset_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h, _⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hii1 h.symm)
    · rfl
  calc d - 1 ≤ T.card := hT_ge
    _ = (T.image pairToB).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (F.filter fun B => j ∉ B false i).card := by
      refine Finset.card_le_card ?_
      intro B hB
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hB
      exact hmem_F p hp

private lemma main_comb {n d h : Nat} (hd : 2 ≤ d) (hn : n = 2 * d + 1) (_hdh : d + 1 ≤ 2 ^ h)
    (M : Bool → Fin n → Finset (Fin n)) (hM : ValidComb d M) :
    (∀ B, ValidComb d B → lostVal M B < 4 → B = M) ∧
    ∃ F : Finset (Bool → Fin n → Finset (Fin n)),
      (∀ B, B ∈ F ↔ ValidComb d B ∧ lostVal M B = 4) ∧
      F.card = ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).sum
        (fun p =>
          ((((M false p.1).erase p.1 \ (M false p.2).erase p.2).erase p.2)).card *
          ((((M false p.2).erase p.2 \ (M false p.1).erase p.1).erase p.1)).card) ∧
      ∀ b i j, j ∈ (M b i).erase i → d - 1 ≤ (F.filter fun B => j ∉ B b i).card := by
  classical
  have hA : Mat d (toMat M) := toMat_mat hn hM
  have hpart1 : ∀ B, ValidComb d B → lostVal M B < 4 → B = M := by
    intro B hB hlt
    rw [lostVal_eq_dMinus_add_dPlus hn hM hB] at hlt
    have hAB : toMat M = toMat B := by
      by_contra hne
      have hge := mat_diff_ge_four hA (toMat_mat hn hB) hne
      omega
    rw [← ofMat_toMat hn hB, ← ofMat_toMat hn hM, hAB]
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let S_M : Fin n → Fin n → Finset (Fin n) := fun i j =>
    (((M false i).erase i \ (M false j).erase j).erase j)
  have hSM_mem : ∀ i j k : Fin n, i ≠ j →
      (k ∈ S_M i j ↔ k ≠ i ∧ k ≠ j ∧ toMat M i k = true ∧ toMat M j k = false) := by
    intro i j k hij
    simp only [S_M, Finset.mem_erase, Finset.mem_sdiff, toMat, decide_eq_true_eq,
      decide_eq_false_iff_not, not_and]
    constructor
    · rintro ⟨hkj, ⟨hki, hkMi⟩, hnot⟩
      refine ⟨hki, hkj, ⟨hki.symm, hkMi⟩, fun _ hkMj => hnot hkj hkMj⟩
    · rintro ⟨hki, hkj, ⟨_, hkMi⟩, hnot⟩
      exact ⟨hkj, ⟨hki, hkMi⟩, fun _ hkMj => hnot hkj.symm hkMj⟩
  let Rects : Finset (Σ _ : Fin n × Fin n, Fin n × Fin n) :=
    pairs.sigma fun p => S_M p.1 p.2 ×ˢ S_M p.2 p.1
  let mkB : (Σ _ : Fin n × Fin n, Fin n × Fin n) → (Bool → Fin n → Finset (Fin n)) :=
    fun r => ofMat (rectFlip (toMat M) r.1.1 r.1.2 r.2.1 r.2.2)
  let F : Finset (Bool → Fin n → Finset (Fin n)) := Rects.image mkB
  have hRect_valid : ∀ r ∈ Rects, ValidComb d (mkB r) ∧ lostVal M (mkB r) = 4 := by
    rintro ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ hr
    simp only [Rects, pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at hr
    obtain ⟨hlt, hj1, hj2⟩ := hr
    have hi : i₁ ≠ i₂ := ne_of_lt hlt
    obtain ⟨hj1i1, hj1i2, h11, h21⟩ := (hSM_mem i₁ i₂ j₁ hi).mp hj1
    obtain ⟨hj2i2, hj2i1, h22, h12⟩ := (hSM_mem i₂ i₁ j₂ hi.symm).mp hj2
    obtain ⟨hmat', hdm', hdp'⟩ :=
      rectFlip_mat_and_diff hA hi hj1i1 hj1i2 hj2i1 hj2i2 h11 h21 h22 h12
    have hvc' : ValidComb d (mkB ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩) := ofMat_validComb hn hmat'
    refine ⟨hvc', ?_⟩
    rw [lostVal_eq_dMinus_add_dPlus hn hM hvc']
    have hto : toMat (mkB ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩) = rectFlip (toMat M) i₁ i₂ j₁ j₂ :=
      toMat_ofMat hmat'
    rw [hto, hdm', hdp', Finset.card_pair, Finset.card_pair]
    · intro heq; exact hi (Prod.mk.inj heq).1
    · intro heq; exact hi (Prod.mk.inj heq).1
  have hF_iff : ∀ B, B ∈ F ↔ ValidComb d B ∧ lostVal M B = 4 := by
    intro B
    constructor
    · intro hB
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hB
      exact hRect_valid r hr
    · rintro ⟨hB, hlost⟩
      rw [lostVal_eq_dMinus_add_dPlus hn hM hB] at hlost
      obtain ⟨i₁, i₂, j₁, j₂, hlt, hj1i1, hj1i2, hj2i1, hj2i2, h11, h21, h22, h12, hBeq⟩ :=
        mat_diff_eq_four_rect hA (toMat_mat hn hB) hlost
      have hi : i₁ ≠ i₂ := ne_of_lt hlt
      have hr : (⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ : Σ _ : Fin n × Fin n, Fin n × Fin n) ∈ Rects := by
        simp only [Rects, pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product]
        exact ⟨hlt, (hSM_mem i₁ i₂ j₁ hi).mpr ⟨hj1i1, hj1i2, h11, h21⟩,
          (hSM_mem i₂ i₁ j₂ hi.symm).mpr ⟨hj2i2, hj2i1, h22, h12⟩⟩
      refine Finset.mem_image.mpr ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩, hr, ?_⟩
      change ofMat (rectFlip (toMat M) i₁ i₂ j₁ j₂) = B
      rw [← hBeq, ofMat_toMat hn hB]
  have hinj : Set.InjOn mkB (Rects : Set (Σ _ : Fin n × Fin n, Fin n × Fin n)) := by
    rintro ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩ hr1 ⟨⟨i₁', i₂'⟩, ⟨j₁', j₂'⟩⟩ hr2 heq
    simp only [Finset.mem_coe, Rects, pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product] at hr1 hr2
    obtain ⟨hlt1, hj1, hj2⟩ := hr1
    obtain ⟨hlt2, hj1', hj2'⟩ := hr2
    have hi1 : i₁ ≠ i₂ := ne_of_lt hlt1
    have hi2 : i₁' ≠ i₂' := ne_of_lt hlt2
    obtain ⟨a1, a2, a3, a4⟩ := (hSM_mem i₁ i₂ j₁ hi1).mp hj1
    obtain ⟨b1, b2, b3, b4⟩ := (hSM_mem i₂ i₁ j₂ hi1.symm).mp hj2
    obtain ⟨c1, c2, c3, c4⟩ := (hSM_mem i₁' i₂' j₁' hi2).mp hj1'
    obtain ⟨d1, d2, d3, d4⟩ := (hSM_mem i₂' i₁' j₂' hi2.symm).mp hj2'
    obtain ⟨hm1, hdm1, _⟩ := rectFlip_mat_and_diff hA hi1 a1 a2 b2 b1 a3 a4 b3 b4
    obtain ⟨hm2, hdm2, _⟩ := rectFlip_mat_and_diff hA hi2 c1 c2 d2 d1 c3 c4 d3 d4
    have hmeq : rectFlip (toMat M) i₁ i₂ j₁ j₂ = rectFlip (toMat M) i₁' i₂' j₁' j₂' := by
      have h1 := toMat_ofMat hm1
      have h2 := toMat_ofMat hm2
      rw [← h1, ← h2]
      exact congrArg toMat heq
    have hset : ({(i₁, j₁), (i₂, j₂)} : Finset (Fin n × Fin n)) = {(i₁', j₁'), (i₂', j₂')} := by
      rw [← hdm1, ← hdm2, hmeq]
    have hm1' : (i₁, j₁) ∈ ({(i₁', j₁'), (i₂', j₂')} : Finset (Fin n × Fin n)) := by
      rw [← hset]; simp
    have hm2' : (i₂, j₂) ∈ ({(i₁', j₁'), (i₂', j₂')} : Finset (Fin n × Fin n)) := by
      rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1' hm2'
    rcases hm1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hm2' with ⟨h, _⟩ | ⟨rfl, rfl⟩
      · exact False.elim (hi1 h.symm)
      · rfl
    · rcases hm2' with ⟨rfl, rfl⟩ | ⟨h, _⟩
      · exact False.elim (lt_asymm hlt1 hlt2)
      · exact False.elim (hi1 h.symm)
  have hF_card : F.card = pairs.sum fun p => (S_M p.1 p.2).card * (S_M p.2 p.1).card := by
    rw [Finset.card_image_of_injOn hinj]
    simp [Rects, Finset.card_sigma, Finset.card_product]
  refine ⟨hpart1, F, hF_iff, hF_card, ?_⟩
  intro b i j hij
  cases b
  · exact count_switches_false hd hn hM F hF_iff hij
  · let F' : Finset (Bool → Fin n → Finset (Fin n)) := F.image swapBank
    have hF'_iff : ∀ B, B ∈ F' ↔ ValidComb d B ∧ lostVal (swapBank M) B = 4 := by
      intro B
      constructor
      · intro hB
        obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨hvc₀, hl₀⟩ := (hF_iff B₀).mp hB₀
        exact ⟨swapBank_validComb hvc₀, by rw [swapBank_lostVal]; exact hl₀⟩
      · rintro ⟨hB, hl⟩
        refine Finset.mem_image.mpr ⟨swapBank B, ?_, swapBank_invol B⟩
        refine (hF_iff (swapBank B)).mpr ⟨swapBank_validComb hB, ?_⟩
        rw [← swapBank_lostVal M (swapBank B), swapBank_invol]
        exact hl
    have hge := count_switches_false hd hn (swapBank_validComb hM) F' hF'_iff (by simpa [swapBank] using hij)
    have hfilt_eq : F'.filter (fun B => j ∉ B false i) =
        (F.filter fun B => j ∉ B true i).image swapBank := by
      ext B
      simp only [F', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨B₀, hB₀, rfl⟩, hnot⟩
        exact ⟨B₀, ⟨hB₀, by simpa [swapBank] using hnot⟩, rfl⟩
      · rintro ⟨B₀, ⟨hB₀, hnot⟩, rfl⟩
        exact ⟨⟨B₀, hB₀, rfl⟩, by simpa [swapBank] using hnot⟩
    have hswap_inj : Function.Injective (swapBank (n := n)) :=
      Function.LeftInverse.injective swapBank_invol
    rw [hfilt_eq, Finset.card_image_of_injective _ hswap_inj] at hge
    exact hge

end PEqualNP.Outside.L_lib_1940_aux

theorem PEqualNP.Outside.L_lib_1940 : ∀ n : Nat, 1 ≤ n →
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
  ∀ d h : Nat, 2 ≤ d → n = 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
    let a := fun (M : Bool → Fin n → Finset (Fin n)) (i j : Fin n) =>
      ((((M false i).erase i \ (M false j).erase j).erase j)).card
    ∀ M, valid M →
      (∀ B, valid B → lost M B < 4 → B = M) ∧
      ∃ F, near M F ∧ F.card = pairs.sum (fun p => a M p.1 p.2 * a M p.2 p.1) ∧
        ∀ b i j, j ∈ (M b i).erase i → d-1 ≤ (F.filter (fun B => j ∉ B b i)).card := by
  intro n _hn fits makes shallow d h hd hn hdh valid lost near pairs a M hMvalid
  have hvalid_iff : ∀ B : Bool → Fin n → Finset (Fin n),
      valid B ↔ PEqualNP.Outside.L_lib_1940_aux.ValidComb d B := by
    intro B
    constructor
    · rintro ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨C, hrb, hop, hwire, hsh⟩ :=
        PEqualNP.Outside.L_lib_1940_aux.exists_shallow_or_circuit hdh B h1
      exact ⟨h1, h2, C, ⟨hrb, hop, hwire⟩, hsh⟩
  have hMcomb : PEqualNP.Outside.L_lib_1940_aux.ValidComb d M := (hvalid_iff M).mp hMvalid
  obtain ⟨hp1, F, hFiff, hFcard, hFcnt⟩ :=
    PEqualNP.Outside.L_lib_1940_aux.main_comb hd hn hdh M hMcomb
  refine ⟨?_, F, ?_, hFcard, hFcnt⟩
  · intro B hB hlt
    exact hp1 B ((hvalid_iff B).mp hB) hlt
  · intro B
    rw [hFiff B, ← hvalid_iff B]
    rfl
