import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Minimal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.L_pcx_523_aux

private def pcx523_signedCell {Row Col : Type}
    (positive : Row → Col → Prop) (f : Row → Col) (i : Row) (j : Col) : Prop :=
  (positive i j ∧ f i = j) ∨ (¬ positive i j ∧ f i ≠ j)

private theorem pcx523_endpoint_rows {Row Col : Type}
    {positive : Row → Col → Prop} {lower upper f : Row → Col}
    (lo : ∀ i j, pcx523_signedCell positive lower i j →
      pcx523_signedCell positive f i j)
    (hi : ∀ i j, pcx523_signedCell positive f i j →
      pcx523_signedCell positive upper i j)
    (i : Row) : f i = lower i ∨ f i = upper i := by
  classical
  by_cases hp : positive i (f i)
  · have h := hi i (f i) (Or.inl ⟨hp, rfl⟩)
    rcases h with h | h
    · exact Or.inr h.2.symm
    · exact (h.1 hp).elim
  · by_cases hl : lower i = f i
    · exact Or.inl hl.symm
    · have h := lo i (f i) (Or.inr ⟨hp, hl⟩)
      rcases h with h | h
      · exact (hp h.1).elim
      · exact (h.2 rfl).elim

private theorem pcx523_pivot_positive {Row Col : Type}
    {positive : Row → Col → Prop} {lower upper : Row → Col}
    (ordered : ∀ i j, pcx523_signedCell positive lower i j →
      pcx523_signedCell positive upper i j)
    {i : Row} (changes : lower i ≠ upper i) : positive i (upper i) := by
  apply Classical.byContradiction
  intro h
  have hu := ordered i (upper i) (Or.inr ⟨h, changes⟩)
  exact hu.elim (fun h' => h h'.1) (fun h' => h'.2 rfl)

private theorem pcx523_pivot_cell {Row Col : Type}
    {positive : Row → Col → Prop} {upper f : Row → Col}
    {i : Row} (hp : positive i (upper i)) :
    pcx523_signedCell positive f i (upper i) ↔ f i = upper i := by
  constructor
  · intro h
    exact h.elim And.right (fun h' => (h'.1 hp).elim)
  · exact fun h => Or.inl ⟨hp, h⟩

private theorem pcx523_implication_family {Row : Type}
    (family : (Row → Prop) → Prop)
    (empty : family (fun _ => False))
    (full : family (fun _ => True))
    (union : ∀ A B, family A → family B → family (fun i => A i ∨ B i))
    (inter : ∀ A B, family A → family B → family (fun i => A i ∧ B i))
    (rows : List Row) (covers : ∀ i, i ∈ rows)
    (ideal : Row → Prop)
    (downward : ∀ i j, ideal i →
      (∀ A, family A → A i → A j) → ideal j) :
    family ideal := by
  classical
  have sep : ∀ j, ¬ ideal j → ∀ work : List Row,
      ∃ A, family A ∧ ¬ A j ∧ (∀ i ∈ work, ideal i → A i) := by
    intro j hj work
    induction work with
    | nil => exact ⟨_, empty, id, by simp⟩
    | cons k work ih =>
      obtain ⟨A, hA, hAj, hAw⟩ := ih
      by_cases hk : ideal k
      · have diff : ¬ (∀ B, family B → B k → B j) :=
          fun hb => hj (downward k j hk hb)
        have witness : ∃ B, family B ∧ B k ∧ ¬ B j := by
          apply Classical.byContradiction
          intro h
          apply diff
          intro B hB hBk
          exact Classical.byContradiction (fun hBj => h ⟨B, hB, hBk, hBj⟩)
        obtain ⟨B, hB, hBk, hBj⟩ := witness
        refine ⟨_, union A B hA hB, ?_, ?_⟩
        · exact fun h => h.elim hAj hBj
        · intro i hi his
          rcases List.mem_cons.mp hi with rfl | hi
          · exact Or.inr hBk
          · exact Or.inl (hAw i hi his)
      · refine ⟨A, hA, hAj, ?_⟩
        intro i hi his
        rcases List.mem_cons.mp hi with rfl | hi
        · exact (hk his).elim
        · exact hAw i hi his
  have build : ∀ work : List Row, ∃ A, family A ∧ (∀ i, ideal i → A i) ∧
      (∀ i ∈ work, A i → ideal i) := by
    intro work
    induction work with
    | nil => exact ⟨_, full, fun _ _ => trivial, by simp⟩
    | cons j work ih =>
      obtain ⟨A, hA, hAi, hAw⟩ := ih
      by_cases hj : ideal j
      · refine ⟨A, hA, hAi, ?_⟩
        intro i hi hiA
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hj
        · exact hAw i hi hiA
      · obtain ⟨B, hB, hBj, hBi⟩ := sep j hj rows
        refine ⟨_, inter A B hA hB, ?_, ?_⟩
        · exact fun i hi => ⟨hAi i hi, hBi i (covers i) hi⟩
        · intro i hi hiAB
          rcases List.mem_cons.mp hi with rfl | hi
          · exact (hBj hiAB.2).elim
          · exact hAw i hi hiAB.1
  obtain ⟨A, hA, hAi, hAs⟩ := build rows
  have hEq : A = ideal := funext fun i => propext ⟨hAs i (covers i), hAi i⟩
  exact hEq ▸ hA

private theorem pcx523_no_single_change {Row Col : Type}
    {first second : Row → Col} {u : Row}
    (injective : ∀ ⦃i j⦄, first i = first j → i = j)
    (surjective : ∀ x, ∃ i, second i = x)
    (outside : ∀ i, i ≠ u → first i = second i) :
    first u = second u := by
  obtain ⟨i, hi⟩ := surjective (first u)
  by_cases hiu : i = u
  · exact hiu ▸ hi.symm
  · exact (hiu (injective ((outside i hiu).trans hi))).elim

private theorem pcx523_single_swap {Row Col : Type}
    {first second : Row → Col} {u v : Row}
    (injective : ∀ ⦃i j⦄, first i = first j → i = j)
    (surjective : ∀ x, ∃ i, second i = x)
    (outside : ∀ i, i ≠ u → i ≠ v → first i = second i)
    (changedU : first u ≠ second u) (changedV : first v ≠ second v) :
    first u = second v ∧ first v = second u := by
  have off : ∀ i j, (i ≠ u → i ≠ v → i ≠ j) →
      second i = first j → i = u ∨ i = v := by
    intro i j hne hij
    by_cases hiu : i = u
    · exact Or.inl hiu
    · by_cases hiv : i = v
      · exact Or.inr hiv
      · exact (hne hiu hiv (injective ((outside i hiu hiv).trans hij))).elim
  obtain ⟨i, hi⟩ := surjective (first u)
  obtain ⟨j, hj⟩ := surjective (first v)
  constructor
  · rcases off i u (fun h _ => h) hi with rfl | rfl
    · exact (changedU hi.symm).elim
    · exact hi.symm
  · rcases off j v (fun _ h => h) hj with rfl | rfl
    · exact hj.symm
    · exact (changedV hj.symm).elim

private theorem pcx523_chain_bound (length : Nat) :
    ∃ a b h : Nat, a + b ≤ 1 ∧ 2*a + 4*b + 3*h ≤ 2*length ∧
      length + 1 ≤ 2^(a+h) * 3^b := by
  induction length using Nat.strongRecOn with
  | ind length ih =>
    cases length with
    | zero => exact ⟨0, 0, 0, by decide, by decide, by decide⟩
    | succ length =>
      cases length with
      | zero => exact ⟨1, 0, 0, by decide, by decide, by decide⟩
      | succ length =>
        cases length with
        | zero => exact ⟨0, 1, 0, by decide, by decide, by decide⟩
        | succ length =>
          obtain ⟨a, b, h, hs, hr, hc⟩ := ih length (by omega)
          refine ⟨a, b, h+2, hs, by omega, ?_⟩
          rw [show a + (h+2) = a+h+2 by omega, Nat.pow_add]
          calc
            _ ≤ 4 * (length + 1) := by omega
            _ ≤ 4 * (2^(a+h) * 3^b) := Nat.mul_le_mul_left 4 hc
            _ = _ := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem pcx523_chains_bound (lengths : List Nat) (heavy : Nat) :
    ∃ a b h : Nat, a+b ≤ lengths.length ∧
      2*a + 4*b + 3*h ≤ 2*lengths.sum + 3*heavy ∧
      2^heavy * (lengths.map (· + 1)).prod ≤ 2^(a+h) * 3^b := by
  induction lengths with
  | nil => exact ⟨0, 0, heavy, by simp, by simp, by simp⟩
  | cons length lengths ih =>
    obtain ⟨a, b, h, hs, hr, hc⟩ := pcx523_chain_bound length
    obtain ⟨a', b', h', hs', hr', hc'⟩ := ih
    refine ⟨a+a', b+b', h+h', ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.sum_cons]
      omega
    · simp only [List.map_cons, List.prod_cons]
      calc
        _ = (length+1) * (2^heavy * (lengths.map (· + 1)).prod) := by simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ ≤ (2^(a+h) * 3^b) * (2^(a'+h') * 3^b') := Nat.mul_le_mul hc hc'
        _ = _ := by
          rw [show a+a'+(h+h') = (a+h)+(a'+h') by omega,
            Nat.pow_add 2 (a+h) (a'+h'), Nat.pow_add 3 b b']
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private def pcx523_pair (i : Nat) : Nat :=
  2*(i/2) + (1-i%2)

private def pcx523_triple (i : Nat) : Nat :=
  3*(i/3) + ((i%3+1)%3)

private def pcx523_tripleBack (i : Nat) : Nat :=
  3*(i/3) + ((i%3+2)%3)

private theorem pcx523_pair_block (i : Nat) :
    pcx523_pair i / 2 = i / 2 := by
  unfold pcx523_pair
  omega

private theorem pcx523_pair_involution (i : Nat) :
    pcx523_pair (pcx523_pair i) = i := by
  unfold pcx523_pair
  omega

private theorem pcx523_triple_block (i : Nat) :
    pcx523_triple i / 3 = i / 3 := by
  unfold pcx523_triple
  omega

private theorem pcx523_triple_back_block (i : Nat) :
    pcx523_tripleBack i / 3 = i / 3 := by
  unfold pcx523_tripleBack
  omega

private theorem pcx523_triple_left (i : Nat) :
    pcx523_tripleBack (pcx523_triple i) = i := by
  unfold pcx523_tripleBack
  rw [pcx523_triple_block]
  unfold pcx523_triple
  omega

private theorem pcx523_triple_right (i : Nat) :
    pcx523_triple (pcx523_tripleBack i) = i := by
  unfold pcx523_triple
  rw [pcx523_triple_back_block]
  unfold pcx523_tripleBack
  omega

private theorem pcx523_block_change (i : Nat) :
    pcx523_pair i ≠ i ∧ pcx523_triple i ≠ i := by
  unfold pcx523_pair pcx523_triple
  omega

private def pcx523_blockMap (pairCount tripleCount : Nat)
    (enabled : Nat → Bool) (back : Bool) (i : Nat) : Nat :=
  if i < 2*pairCount then
    if enabled (i/2) then pcx523_pair i else i
  else
    let offset := i-2*pairCount
    if offset < 3*tripleCount ∧ enabled (pairCount+offset/3) = true then
      2*pairCount + (if back then pcx523_tripleBack offset else pcx523_triple offset)
    else i
private def pcx523_rotate (back : Bool) (i : Nat) : Nat :=
  if back then pcx523_tripleBack i else pcx523_triple i

private theorem pcx523_rotate_block (back : Bool) (i : Nat) :
    pcx523_rotate back i / 3 = i / 3 := by
  cases back
  · exact pcx523_triple_block i
  · exact pcx523_triple_back_block i

private theorem pcx523_rotate_inverse (back : Bool) (i : Nat) :
    pcx523_rotate (!back) (pcx523_rotate back i) = i := by
  cases back
  · exact pcx523_triple_left i
  · exact pcx523_triple_right i

private theorem pcx523_blockMap_inverse (pairCount tripleCount : Nat) (enabled : Nat → Bool)
    (back : Bool) (i : Nat) :
    pcx523_blockMap pairCount tripleCount enabled (!back)
        (pcx523_blockMap pairCount tripleCount enabled back i) = i := by
  by_cases hpair : i < 2*pairCount
  · by_cases hactive : enabled (i/2) = true
    · have hblock := pcx523_pair_block i
      have hpair' : pcx523_pair i < 2*pairCount := by omega
      simp [pcx523_blockMap, hpair, hpair', hactive, hblock, pcx523_pair_involution]
    · simp [pcx523_blockMap, hpair, hactive]
  · let offset := i-2*pairCount
    have hoff : i = 2*pairCount+offset := by dsimp [offset]; omega
    by_cases hactive : offset < 3*tripleCount ∧ enabled (pairCount+offset/3) = true
    · have hblock := pcx523_rotate_block back offset
      have htriple' : pcx523_rotate back offset < 3*tripleCount := by
        have := hactive.1
        omega
      have hout : ¬ 2*pairCount+pcx523_rotate back offset < 2*pairCount := by omega
      have hcancel : 2*pairCount+pcx523_rotate back offset-2*pairCount =
          pcx523_rotate back offset := by omega
      have hsinner : pcx523_blockMap pairCount tripleCount enabled back i =
          2*pairCount+pcx523_rotate back offset := by
        exact ite_eq_right hpair |>.trans (ite_eq_left hactive)
      rw [hsinner]
      unfold pcx523_blockMap
      rw [ite_eq_right hout]
      dsimp only
      rw [hcancel]
      rw [ite_eq_left ⟨htriple', by rw [hblock]; exact hactive.2⟩]
      change 2*pairCount+pcx523_rotate (!back) (pcx523_rotate back offset) = i
      rw [pcx523_rotate_inverse]
      exact hoff.symm
    · have hsinner : pcx523_blockMap pairCount tripleCount enabled back i = i := by
        exact ite_eq_right hpair |>.trans (ite_eq_right hactive)
      rw [hsinner]
      exact ite_eq_right hpair |>.trans (ite_eq_right hactive)
private theorem pcx523_blockMap_bounded {pairCount tripleCount n i : Nat}
    (enabled : Nat → Bool) (back : Bool)
    (size : 2*pairCount+3*tripleCount ≤ n) (inside : i<n) :
    pcx523_blockMap pairCount tripleCount enabled back i < n := by
  by_cases hp : i < 2*pairCount
  · rw [pcx523_blockMap, ite_eq_left hp]
    split
    · have := pcx523_pair_block i
      omega
    · exact inside
  · let offset := i-2*pairCount
    by_cases ht : offset < 3*tripleCount ∧ enabled (pairCount+offset/3) = true
    · have hmap : pcx523_blockMap pairCount tripleCount enabled back i =
          2*pairCount+pcx523_rotate back offset :=
        ite_eq_right hp |>.trans (ite_eq_left ht)
      rw [hmap]
      have := pcx523_rotate_block back offset
      have := ht.1
      omega
    · have hmap : pcx523_blockMap pairCount tripleCount enabled back i = i :=
        ite_eq_right hp |>.trans (ite_eq_right ht)
      rw [hmap]
      exact inside

private def pcx523_stageSwitch (stage : Fin 3) (half : Fin 2) : Bool :=
  decide (half.val < stage.val)

private theorem pcx523_stage_meet (s t : Fin 3) (half : Fin 2) :
    pcx523_stageSwitch (min s t) half =
      (pcx523_stageSwitch s half && pcx523_stageSwitch t half) := by
  apply Bool.eq_iff_iff.mpr
  simp [pcx523_stageSwitch] <;> omega

private theorem pcx523_stage_join (s t : Fin 3) (half : Fin 2) :
    pcx523_stageSwitch (max s t) half =
      (pcx523_stageSwitch s half || pcx523_stageSwitch t half) := by
  apply Bool.eq_iff_iff.mpr
  simp [pcx523_stageSwitch] <;> omega

private theorem pcx523_stage_injective {s t : Fin 3}
    (h : ∀ half : Fin 2, pcx523_stageSwitch s half = pcx523_stageSwitch t half) :
    s = t := by
  have h₀ := Bool.eq_iff_iff.mp (h (0 : Fin 2))
  have h₁ := Bool.eq_iff_iff.mp (h (1 : Fin 2))
  simp [pcx523_stageSwitch] at h₀ h₁
  apply Fin.eq_of_val_eq
  omega

private theorem pcx523_stage_forbidden (s : Fin 3) :
    pcx523_stageSwitch s (1 : Fin 2) = true →
      pcx523_stageSwitch s (0 : Fin 2) = true := by
  simp [pcx523_stageSwitch] <;> omega
private def pcx523_states {a b h : Nat} (single : Fin a → Bool)
    (nested : Fin b → Fin 3) (triple : Fin h → Bool) (tag : Nat) : Bool :=
  if ha : tag < a then single ⟨tag, ha⟩
  else if hb : tag < a+2*b then
    pcx523_stageSwitch (nested ⟨(tag-a)/2, by omega⟩) ⟨(tag-a)%2, by omega⟩
  else if hh : tag < a+2*b+h then triple ⟨tag-(a+2*b), by omega⟩
  else false

private theorem pcx523_states_single {a b h : Nat} (single : Fin a → Bool)
    (nested : Fin b → Fin 3) (triple : Fin h → Bool) (tag : Fin a) :
    pcx523_states single nested triple tag.val = single tag := by
  simp [pcx523_states, tag.isLt]

private theorem pcx523_states_nested {a b h : Nat} (single : Fin a → Bool)
    (nested : Fin b → Fin 3) (triple : Fin h → Bool) (tag : Fin b) (half : Fin 2) :
    pcx523_states single nested triple (a+2*tag.val+half.val) =
      pcx523_stageSwitch (nested tag) half := by
  have hlo : ¬ a+2*tag.val+half.val < a := by omega
  have hup : a+2*tag.val+half.val < a+2*b := by omega
  simp only [pcx523_states, hlo, hup, dite_false, dite_true]
  congr 2
  · apply Fin.eq_of_val_eq
    change (a+2*tag.val+half.val-a)/2 = tag.val
    omega
  · omega

private theorem pcx523_states_triple {a b h : Nat} (single : Fin a → Bool)
    (nested : Fin b → Fin 3) (triple : Fin h → Bool) (tag : Fin h) :
    pcx523_states single nested triple (a+2*b+tag.val) = triple tag := by
  have h0 : ¬ a+2*b+tag.val < a := by omega
  have h1 : ¬ a+2*b+tag.val < a+2*b := by omega
  have h2 : a+2*b+tag.val < a+2*b+h := by omega
  simp [pcx523_states, h0, h1, h2]

private theorem pcx523_states_meet {a b h : Nat} (s s' : Fin a → Bool)
    (n n' : Fin b → Fin 3) (t t' : Fin h → Bool) (tag : Nat) :
    pcx523_states (fun i => s i && s' i) (fun i => min (n i) (n' i))
      (fun i => t i && t' i) tag =
    (pcx523_states s n t tag && pcx523_states s' n' t' tag) := by
  by_cases ha : tag < a
  · simp [pcx523_states, ha]
  · by_cases hb : tag < a+2*b
    · simp [pcx523_states, ha, hb, pcx523_stage_meet]
    · by_cases hh : tag < a+2*b+h <;> simp [pcx523_states, ha, hb, hh]

private theorem pcx523_states_join {a b h : Nat} (s s' : Fin a → Bool)
    (n n' : Fin b → Fin 3) (t t' : Fin h → Bool) (tag : Nat) :
    pcx523_states (fun i => s i || s' i) (fun i => max (n i) (n' i))
      (fun i => t i || t' i) tag =
    (pcx523_states s n t tag || pcx523_states s' n' t' tag) := by
  by_cases ha : tag < a
  · simp [pcx523_states, ha]
  · by_cases hb : tag < a+2*b
    · simp [pcx523_states, ha, hb, pcx523_stage_join]
    · by_cases hh : tag < a+2*b+h <;> simp [pcx523_states, ha, hb, hh]
private theorem pcx523_states_injective {a b h : Nat} {s s' : Fin a → Bool}
    {n n' : Fin b → Fin 3} {t t' : Fin h → Bool}
    (same : ∀ tag < a+2*b+h, pcx523_states s n t tag = pcx523_states s' n' t' tag) :
    s = s' ∧ n = n' ∧ t = t' := by
  refine ⟨funext ?_, funext ?_, funext ?_⟩
  · intro i
    have hread := same i.val (by omega)
    simpa [pcx523_states_single] using hread
  · intro i
    apply pcx523_stage_injective
    intro half
    have hread := same (a+2*i.val+half.val) (by omega)
    simpa [pcx523_states_nested] using hread
  · intro i
    have hread := same (a+2*b+i.val) (by omega)
    simpa [pcx523_states_triple] using hread

private theorem pcx523_signed_block {Col : Type} [DecidableEq Col]
    (base alternate target : Col) (enabled : Bool)
    (changes : base ≠ alternate) :
    let out := if enabled then alternate else base
    ((target ≠ base ∧ out = target) ∨ (¬ (target ≠ base) ∧ out ≠ target)) ↔
      enabled = true ∧ (target = base ∨ target = alternate) := by
  cases enabled
  · by_cases hb : target = base <;> simp [hb, Ne.symm, eq_comm]
  · by_cases hb : target = base
    · simp [hb, Ne.symm changes, changes]
    · simp [hb, eq_comm]

private theorem pcx523_pair_diff {pairs triples i : Nat}
    (first second : Nat → Bool) (inside : i<2*pairs) :
    pcx523_blockMap pairs triples first false i ≠
      pcx523_blockMap pairs triples second false i ↔ first (i/2) ≠ second (i/2) := by
  have hchange := (pcx523_block_change i).1
  cases he : first (i/2) <;> cases he' : second (i/2) <;>
    simp [pcx523_blockMap, inside, he, he', hchange, Ne.symm hchange]

private theorem pcx523_triple_diff {pairs triples i : Nat}
    (first second : Nat → Bool) (outside : ¬ i<2*pairs) (inside : i-2*pairs<3*triples) :
    pcx523_blockMap pairs triples first false i ≠ pcx523_blockMap pairs triples second false i ↔
      first (pairs+(i-2*pairs)/3) ≠ second (pairs+(i-2*pairs)/3) := by
  have hchange := (pcx523_block_change (i-2*pairs)).2
  have hne : 2*pairs+pcx523_triple (i-2*pairs) ≠ i := by omega
  cases he : first (pairs+(i-2*pairs)/3) <;> cases he' : second (pairs+(i-2*pairs)/3) <;>
    simp [pcx523_blockMap, outside, inside, he, he', hne, Ne.symm hne]

private theorem pcx523_pair_exhausts {pairs triples n u v : Nat}
    (first second : Nat → Bool)
    (size : 2*pairs+3*triples ≤ n)
    (changed : pcx523_blockMap pairs triples first false u ≠
      pcx523_blockMap pairs triples second false u)
    (outside : ∀ i < n, i ≠ u → i ≠ v →
      pcx523_blockMap pairs triples first false i = pcx523_blockMap pairs triples second false i) :
    u < 2*pairs ∧ u/2 = v/2 := by
  classical
  have confined : ∀ i < n,
      pcx523_blockMap pairs triples first false i ≠ pcx523_blockMap pairs triples second false i →
      i = u ∨ i = v := by
    intro i hn hd
    by_cases hu : i = u
    · exact Or.inl hu
    · exact Or.inr (Classical.byContradiction fun hv => hd (outside i hn hu hv))
  by_cases hp : u < 2*pairs
  · have hb := (pcx523_pair_diff first second hp).mp changed
    let i := 2*(u/2)
    let j := i+1
    have hi : i/2 = u/2 := by dsimp [i]; omega
    have hj : j/2 = u/2 := by dsimp [j,i]; omega
    have hpi : i < 2*pairs := by omega
    have hpj : j < 2*pairs := by omega
    have hci := confined i (by omega) ((pcx523_pair_diff first second hpi).mpr (hi ▸ hb))
    have hcj := confined j (by omega) ((pcx523_pair_diff first second hpj).mpr (hj ▸ hb))
    refine ⟨hp, ?_⟩
    rcases hci with he | he <;> rcases hcj with hf | hf <;> omega
  · by_cases ht : u-2*pairs < 3*triples
    · let q := (u-2*pairs)/3
      have hq : q<triples := by dsimp [q]; omega
      have hb := (pcx523_triple_diff first second hp ht).mp changed
      have hc : ∀ z < 3, 2*pairs+3*q+z = u ∨ 2*pairs+3*q+z = v := by
        intro z hz
        let w := 2*pairs+3*q+z
        have hw : (w-2*pairs)/3 = q := by dsimp [w]; omega
        have hnt : ¬ w<2*pairs := by dsimp [w]; omega
        have hyt : w-2*pairs<3*triples := by dsimp [w]; omega
        have hn : w < n := by dsimp [w]; omega
        apply confined w hn
        exact (pcx523_triple_diff first second hnt hyt).mpr (hw ▸ hb)
      have hc₀ := hc 0 (by decide)
      have hc₁ := hc 1 (by decide)
      have hc₂ := hc 2 (by decide)
      rcases hc₀ with he | he <;> rcases hc₁ with hf | hf <;>
        rcases hc₂ with hg | hg <;> omega
    · exact (changed (by simp [pcx523_blockMap, hp, ht])).elim

private def pcx523_slot (single tag : Nat) : Nat :=
  if tag < single then tag else single+(tag-single)/2

private theorem pcx523_slot_bounded {a b tag : Nat} (h : tag<a+2*b) :
    pcx523_slot a tag < a+b := by
  unfold pcx523_slot
  split <;> omega

private theorem pcx523_cube_slot_injective {a b h k : Nat} (axis : Fin k → Nat)
    (inside : ∀ i, axis i < a+2*b)
    (view : ∀ assigned : Fin k → Bool,
      ∃ (s : Fin a → Bool) (n : Fin b → Fin 3) (t : Fin h → Bool),
        ∀ i, pcx523_states s n t (axis i) = assigned i) :
    ∀ i j, pcx523_slot a (axis i) = pcx523_slot a (axis j) → i = j := by
  intro i j hslot
  by_cases he : i = j
  · exact he
  · exfalso
    have hpattern : ∀ u v : Fin k, u ≠ v →
        ∃ (s : Fin a → Bool) (n : Fin b → Fin 3) (t : Fin h → Bool),
          pcx523_states s n t (axis u) = false ∧
          pcx523_states s n t (axis v) = true := by
      intro u v huv
      obtain ⟨s, n, t, hs⟩ := view (fun x => decide (x = v))
      exact ⟨s, n, t, by simpa [huv] using hs u, by simpa using hs v⟩
    have htag : axis i ≠ axis j := by
      intro hs
      obtain ⟨s, n, t, h0, h1⟩ := hpattern i j he
      rw [hs, h1] at h0
      contradiction
    have hsinglei : ¬ axis i < a := by
      by_cases hi : axis i < a
      · by_cases hj : axis j < a
        · exact (htag (by simpa [pcx523_slot, hi, hj] using hslot)).elim
        · simp [pcx523_slot, hi, hj] at hslot
          omega
      · exact hi
    have hsinglej : ¬ axis j < a := by
      intro hj
      simp [pcx523_slot, hsinglei, hj] at hslot
      omega
    simp [pcx523_slot, hsinglei, hsinglej] at hslot
    let q : Fin b := ⟨(axis i-a)/2, by have := inside i; omega⟩
    have hit : axis i = a+2*q.val ∨ axis j = a+2*q.val := by
      dsimp [q]
      omega
    have conflict : ∀ lo hi : Fin k, lo ≠ hi →
        axis lo = a+2*q.val → axis hi = a+2*q.val+1 → False := by
      intro lo hi hne hlo hhi
      obtain ⟨s, n, t, h0, h1⟩ := hpattern lo hi hne
      rw [hlo] at h0
      rw [hhi] at h1
      have h0' := pcx523_states_nested s n t q (0 : Fin 2)
      have h1' := pcx523_states_nested s n t q (1 : Fin 2)
      simp only [Fin.val_zero, Nat.add_zero] at h0'
      change pcx523_states s n t (a+2*q.val+1) =
        pcx523_stageSwitch (n q) (1 : Fin 2) at h1'
      rw [h0'] at h0
      rw [h1'] at h1
      rw [pcx523_stage_forbidden (n q) h1] at h0
      contradiction
    rcases hit with hi | hj
    · refine conflict i j he hi ?_
      dsimp [q] at hi ⊢
      omega
    · refine conflict j i (Ne.symm he) hj ?_
      dsimp [q] at hj ⊢
      omega

private theorem pcx523_realized_cube {a b h rows k : Nat}
    (size : 2*(a+2*b)+3*h ≤ rows)
    (p : Fin k × Bool → Fin rows)
    (pInj : ∀ x y, p x = p y → x = y)
    (base : Fin rows → Nat)
    (baseInj : ∀ x y, base x = base y → x = y)
    (realize : ∀ selected : Fin k → Bool,
      ∃ (s : Fin a → Bool) (n : Fin b → Fin 3) (t : Fin h → Bool),
        let assignment := pcx523_states s n t
        (∀ i, (∀ z, p z ≠ i) →
          pcx523_blockMap (a+2*b) h assignment false i.val = base i) ∧
        ∀ axis u, pcx523_blockMap (a+2*b) h assignment false (p (axis,u)).val =
          base (p (axis, if selected axis then !u else u))) :
    ∃ pick : Fin k → Fin (a+b), ∀ i j, pick i = pick j → i = j := by
  classical
  obtain ⟨s₀, n₀, t₀, off₀, on₀⟩ := realize (fun _ => false)
  let init := pcx523_states s₀ n₀ t₀
  let map := fun state => pcx523_blockMap (a+2*b) h state false
  have onBase : ∀ axis u, map init (p (axis,u)).val = base (p (axis,u)) := by
    intro axis u
    exact on₀ axis u
  let tag : Fin k → Nat := fun axis => (p (axis,false)).val / 2
  have group : ∀ axis, (p (axis,false)).val < 2*(a+2*b) := by
    intro axis
    let selected : Fin k → Bool := fun other => decide (other = axis)
    obtain ⟨s, n, t, off, on⟩ := realize selected
    let state := pcx523_states s n t
    let u := (p (axis,false)).val
    let v := (p (axis,true)).val
    have hu : map state u = base (p (axis,true)) := by
      simpa [map, state, u, selected] using on axis false
    have changed : map init u ≠ map state u := by
      rw [hu, onBase axis false]
      intro bad
      have he : (axis,false) = (axis,true) := pInj _ _ (baseInj _ _ bad)
      exact Bool.noConfusion (congrArg Prod.snd he)
    have outside : ∀ i < rows, i ≠ u → i ≠ v → map init i = map state i := by
      intro i hi hiu hiv
      let r : Fin rows := ⟨i, hi⟩
      by_cases inAxes : ∃ z, p z = r
      · obtain ⟨⟨other, flag⟩, he⟩ := inAxes
        have hn : other ≠ axis := by
          intro hbad
          subst other
          cases flag
          · exact hiu (congrArg Fin.val he.symm)
          · exact hiv (congrArg Fin.val he.symm)
        have onOther : map state (p (other,flag)).val = base (p (other,flag)) := by
          simpa [map, state, selected, hn] using on other flag
        have same := (onBase other flag).trans onOther.symm
        simpa [he,r] using same
      · exact (off₀ r (fun z hz => inAxes ⟨z,hz⟩)).trans
          (off r (fun z hz => inAxes ⟨z,hz⟩)).symm
    exact (pcx523_pair_exhausts init state size changed outside).1
  have inside : ∀ axis, tag axis < a+2*b := by
    intro axis
    have := group axis
    dsimp [tag]
    omega
  have view : ∀ requested : Fin k → Bool,
      ∃ (s : Fin a → Bool) (n : Fin b → Fin 3) (t : Fin h → Bool), ∀ axis, pcx523_states s n t (tag axis) = requested axis := by
    intro requested
    let selected : Fin k → Bool := fun axis => decide (init (tag axis) ≠ requested axis)
    obtain ⟨s, n, t, _, on⟩ := realize selected
    refine ⟨s, n, t, ?_⟩
    intro axis
    let state := pcx523_states s n t
    have hmate : base (p (axis,false)) ≠ base (p (axis,true)) := by
      intro bad
      have he : (axis,false) = (axis,true) := pInj _ _ (baseInj _ _ bad)
      exact Bool.noConfusion (congrArg Prod.snd he)
    have difference : (init (tag axis) ≠ state (tag axis)) ↔ selected axis = true := by
      have hbit := pcx523_pair_diff (triples := h) init state (group axis)
      rw [← hbit]
      change (map init (p (axis,false)).val ≠ map state (p (axis,false)).val) ↔ _
      rw [onBase axis false]
      have hOn : map state (p (axis,false)).val =
          base (p (axis, if selected axis then true else false)) := on axis false
      rw [hOn]
      cases hs : selected axis <;> simp [hmate]
    change state (tag axis) = requested axis
    simp only [selected, decide_eq_true_eq] at difference
    cases hI : init (tag axis) <;> cases hS : state (tag axis) <;>
      cases hR : requested axis <;> simp [hI, hS, hR] at difference ⊢
  refine ⟨fun axis => ⟨pcx523_slot a (tag axis), pcx523_slot_bounded (inside axis)⟩, ?_⟩
  intro i j same
  exact pcx523_cube_slot_injective tag inside view i j (congrArg Fin.val same)

private def pcx523_signedLe {Row Col : Type} (positive : Row → Col → Prop)
    (f g : Row → Col) : Prop :=
  ∀ i j, pcx523_signedCell positive f i j → pcx523_signedCell positive g i j

private theorem pcx523_finite_endpoints {Row Col : Type}
    (positive : Row → Col → Prop) (family : (Row → Col) → Prop)
    (base : Row → Col) (baseMem : family base)
    (join : ∀ f g, family f → family g →
      ∃ h, family h ∧ ∀ i j, pcx523_signedCell positive h i j ↔
        pcx523_signedCell positive f i j ∨ pcx523_signedCell positive g i j)
    (meet : ∀ f g, family f → family g →
      ∃ h, family h ∧ ∀ i j, pcx523_signedCell positive h i j ↔
        pcx523_signedCell positive f i j ∧ pcx523_signedCell positive g i j)
    (enumeration : List (Row → Col))
    (covered : ∀ f, family f → f ∈ enumeration) :
    ∃ lo hi, family lo ∧ family hi ∧
      ∀ f, family f → pcx523_signedLe positive lo f ∧ pcx523_signedLe positive f hi := by
  have sup : ∀ l : List (Row → Col), ∃ hi, family hi ∧
      ∀ f ∈ l, family f → pcx523_signedLe positive f hi := by
    intro l
    induction l with
    | nil => exact ⟨base, baseMem, by simp⟩
    | cons f l ih =>
      obtain ⟨hi, hmem, h⟩ := ih
      refine ?_
      by_cases hf : family f
      · obtain ⟨out, hout, spec⟩ := join f hi hf hmem
        refine ⟨out, hout, ?_⟩
        intro g hg hgmem i j hcell
        rcases List.mem_cons.mp hg with rfl | hg
        · exact (spec i j).mpr (Or.inl hcell)
        · exact (spec i j).mpr (Or.inr (h g hg hgmem i j hcell))
      · refine ⟨hi, hmem, ?_⟩
        intro g hg hgmem
        rcases List.mem_cons.mp hg with rfl | hg
        · exact (hf hgmem).elim
        · exact h g hg hgmem
  have inf : ∀ l : List (Row → Col), ∃ lo, family lo ∧
      ∀ f ∈ l, family f → pcx523_signedLe positive lo f := by
    intro l
    induction l with
    | nil => exact ⟨base, baseMem, by simp⟩
    | cons f l ih =>
      obtain ⟨lo, hmem, h⟩ := ih
      by_cases hf : family f
      · obtain ⟨out, hout, spec⟩ := meet f lo hf hmem
        refine ⟨out, hout, ?_⟩
        intro g hg hgmem i j hcell
        obtain ⟨hfcell, hlocell⟩ := (spec i j).mp hcell
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hfcell
        · exact h g hg hgmem i j hlocell
      · refine ⟨lo, hmem, ?_⟩
        intro g hg hgmem
        rcases List.mem_cons.mp hg with rfl | hg
        · exact (hf hgmem).elim
        · exact h g hg hgmem
  obtain ⟨lo, hlo, loSpec⟩ := inf enumeration
  obtain ⟨hi, hhi, hiSpec⟩ := sup enumeration
  exact ⟨lo, hi, hlo, hhi, fun f hf =>
    ⟨loSpec f (covered f hf) hf, hiSpec f (covered f hf) hf⟩⟩

private def pcx523_switchFamily {Row Col : Type} (family : (Row → Col) → Prop)
    (lo hi : Row → Col) (S : {i : Row // lo i ≠ hi i} → Prop) : Prop :=
  ∃ f, family f ∧ ∀ i, S i ↔ f i.val = hi i.val

private theorem pcx523_switch_closed {Row Col : Type}
    (positive : Row → Col → Prop) (family : (Row → Col) → Prop)
    (lo hi : Row → Col) (loMem : family lo) (hiMem : family hi)
    (ordered : pcx523_signedLe positive lo hi)
    (join : ∀ f g, family f → family g →
      ∃ h, family h ∧ ∀ i j, pcx523_signedCell positive h i j ↔
        pcx523_signedCell positive f i j ∨ pcx523_signedCell positive g i j)
    (meet : ∀ f g, family f → family g →
      ∃ h, family h ∧ ∀ i j, pcx523_signedCell positive h i j ↔
        pcx523_signedCell positive f i j ∧ pcx523_signedCell positive g i j) :
    let good := pcx523_switchFamily family lo hi
    good (fun _ => False) ∧ good (fun _ => True) ∧
    (∀ A B, good A → good B → good (fun i => A i ∨ B i)) ∧
    (∀ A B, good A → good B → good (fun i => A i ∧ B i)) := by
  refine ⟨⟨lo, loMem, fun i => iff_false_intro i.property |>.symm⟩,
    ⟨hi, hiMem, by simp⟩, ?_, ?_⟩
  · rintro A B ⟨f, hf, hfA⟩ ⟨g, hg, hgB⟩
    obtain ⟨w, hw, spec⟩ := join f g hf hg
    refine ⟨w, hw, ?_⟩
    intro i
    have hp := pcx523_pivot_positive ordered i.property
    rw [← pcx523_pivot_cell hp]
    rw [spec]
    rw [pcx523_pivot_cell hp, pcx523_pivot_cell hp]
    exact or_congr (hfA i) (hgB i)
  · rintro A B ⟨f, hf, hfA⟩ ⟨g, hg, hgB⟩
    obtain ⟨w, hw, spec⟩ := meet f g hf hg
    refine ⟨w, hw, ?_⟩
    intro i
    have hp := pcx523_pivot_positive ordered i.property
    rw [← pcx523_pivot_cell hp]
    rw [spec]
    rw [pcx523_pivot_cell hp, pcx523_pivot_cell hp]
    exact and_congr (hfA i) (hgB i)

private def pcx523_cubeIdeal {R : Type} {k : Nat} (below : R → R → Prop)
    (axis : Fin k → R) (choice : Fin k → Bool) (i : R) : Prop :=
  ∃ j, below i (axis j) ∧ (¬ below (axis j) i ∨ choice j = true)

private theorem pcx523_cube_ideal_downward {R : Type} {k : Nat}
    {below : R → R → Prop} {axis : Fin k → R} {choice : Fin k → Bool}
    (trans : ∀ {i j l}, below i j → below j l → below i l)
    {i j : R} (hi : pcx523_cubeIdeal below axis choice i) (hji : below j i) :
    pcx523_cubeIdeal below axis choice j := by
  obtain ⟨u, hui, strictOrSelected⟩ := hi
  refine ⟨u, trans hji hui, ?_⟩
  exact strictOrSelected.elim (fun hs => Or.inl (fun huj => hs (trans huj hji))) Or.inr

private theorem pcx523_cube_ideal_axis {R : Type} {k : Nat}
    {below : R → R → Prop} {axis : Fin k → R} {choice : Fin k → Bool}
    (trans : ∀ {i j l}, below i j → below j l → below i l)
    (independent : ∀ a b, below (axis a) (axis b) → a = b)
    {i : R} {u : Fin k} (low : below i (axis u)) (high : below (axis u) i) :
    pcx523_cubeIdeal below axis choice i ↔ choice u = true := by
  constructor
  · rintro ⟨v, hv, hs⟩
    have eq : u = v := independent u v (trans high hv)
    subst v
    exact hs.resolve_left (fun hn => hn high)
  · intro hs
    exact ⟨u, low, Or.inr hs⟩

private theorem pcx523_cube_ideal_off {R : Type} {k : Nat}
    {below : R → R → Prop} {axis : Fin k → R} {choice next : Fin k → Bool}
    {i : R} (outside : ∀ u, below i (axis u) → ¬ below (axis u) i) :
    pcx523_cubeIdeal below axis choice i ↔ pcx523_cubeIdeal below axis next i := by
  constructor <;> rintro ⟨u, hu, _⟩ <;> exact ⟨u, hu, Or.inl (outside u hu)⟩

private def pcx523_impBelow {R : Type} (family : (R → Prop) → Prop) (i j : R) : Prop :=
  ∀ S, family S → S j → S i

private theorem pcx523_imp_trans {R : Type} {family : (R → Prop) → Prop} {i j k : R}
    (hij : pcx523_impBelow family i j) (hjk : pcx523_impBelow family j k) :
    pcx523_impBelow family i k :=
  fun S hS hk => hij S hS (hjk S hS hk)

private theorem pcx523_eq_of_flags {Col : Type} {lo hi before after : Col}
    (beforeEndpoint : before = lo ∨ before = hi)
    (afterEndpoint : after = lo ∨ after = hi)
    (flags : before = hi ↔ after = hi) : before = after := by
  rcases beforeEndpoint with hb | hb
  · rcases afterEndpoint with ha | ha
    · exact hb.trans ha.symm
    · exact (flags.mpr ha).trans ha.symm
  · exact hb.trans (flags.mp hb).symm

private theorem pcx523_antichain_cube {Row Col : Type} {k : Nat}
    (family : (Row → Col) → Prop) (lo hi : Row → Col)
    (rows : List {i : Row // lo i ≠ hi i}) (covers : ∀ i, i ∈ rows)
    (endpoints : ∀ f, family f → ∀ i, f i = lo i ∨ f i = hi i)
    (injective : ∀ f, family f → ∀ ⦃i j⦄, f i = f j → i = j)
    (surjective : ∀ f, family f → ∀ y, ∃ i, f i = y)
    (p : Fin k → Bool → Row) (changing : ∀ axis u, lo (p axis u) ≠ hi (p axis u))
    (laws : let good := pcx523_switchFamily family lo hi
      good (fun _ => False) ∧ good (fun _ => True) ∧
      (∀ A B, good A → good B → good (fun i => A i ∨ B i)) ∧
      (∀ A B, good A → good B → good (fun i => A i ∧ B i)))
    (geometry : let good := pcx523_switchFamily family lo hi
      let below := pcx523_impBelow good
      let axis := fun z => (⟨p z false, changing z false⟩ : {i : Row // lo i ≠ hi i})
      (∀ a b, below (axis a) (axis b) → a = b) ∧
      (∀ z u, below ⟨p z u, changing z u⟩ (axis z) ∧
        below (axis z) ⟨p z u, changing z u⟩) ∧
      (∀ i z, below i (axis z) → below (axis z) i → ∃ u, p z u = i.val)) :
    ∃ base, family base ∧ ∀ selected : Fin k → Bool, ∃ f, family f ∧
      (∀ i, (∀ z u, p z u ≠ i) → f i = base i) ∧
      ∀ z u, f (p z u) = base (p z (if selected z then !u else u)) := by
  classical
  let good := pcx523_switchFamily family lo hi
  let below := pcx523_impBelow good
  let axis := fun z => (⟨p z false, changing z false⟩ : {i : Row // lo i ≠ hi i})
  let ideal := pcx523_cubeIdeal below axis
  obtain ⟨empty, full, union, inter⟩ := laws
  obtain ⟨independent, onGeom, confined⟩ := geometry
  have trans : ∀ {i j l}, below i j → below j l → below i l := fun h₁ h₂ =>
    pcx523_imp_trans (family := good) h₁ h₂
  have witnesses : ∀ b, ∃ f, family f ∧
      ∀ i : {i : Row // lo i ≠ hi i}, ideal b i ↔ f i.val = hi i.val := by
    intro b
    apply pcx523_implication_family good empty full union inter rows covers
    intro i j h₀ h₁
    exact pcx523_cube_ideal_downward (below := below) (axis := axis) (choice := b) trans h₀ h₁
  let f := fun b => Classical.choose (witnesses b)
  have fMem : ∀ b, family (f b) := fun b => (Classical.choose_spec (witnesses b)).1
  have flags : ∀ b (i : {i : Row // lo i ≠ hi i}), ideal b i ↔ f b i.val = hi i.val :=
    fun b => (Classical.choose_spec (witnesses b)).2
  have on : ∀ b z u, f b (p z u) = if b z then hi (p z u) else lo (p z u) := by
    intro b z u
    have hpair := onGeom z u
    have hideal := pcx523_cube_ideal_axis
      (below := below) (axis := axis) (choice := b) trans independent hpair.1 hpair.2
    have hOn := (flags b ⟨p z u, changing z u⟩).symm.trans hideal
    by_cases hb : b z = true
    · simpa [hb] using hOn.mpr hb
    · rcases endpoints (f b) (fMem b) (p z u) with h | h
      · simpa [hb] using h
      · exact (hb (hOn.mp h)).elim
  let init : Fin k → Bool := fun _ => false
  have off : ∀ b i, (∀ z u, p z u ≠ i) → f b i = f init i := by
    intro b i hout
    by_cases hm : lo i ≠ hi i
    · let j := (⟨i, hm⟩ : {i : Row // lo i ≠ hi i})
      have hout' : ∀ u, below j (axis u) → ¬ below (axis u) j := by
        intro u hu huv
        obtain ⟨flag, hf⟩ := confined j u hu huv
        exact hout u flag hf
      have hsame := pcx523_cube_ideal_off (below := below) (axis := axis) (choice := b) (next := init) hout'
      apply pcx523_eq_of_flags (endpoints (f b) (fMem b) i) (endpoints (f init) (fMem init) i)
      exact (flags b j).symm.trans (hsame.trans (flags init j))
    · have same : lo i = hi i := Classical.byContradiction hm
      apply pcx523_eq_of_flags (endpoints (f b) (fMem b) i) (endpoints (f init) (fMem init) i)
      have hAll : ∀ g, family g → g i = hi i := by
        intro g hg
        exact (endpoints g hg i).elim (fun h => h.trans same) id
      exact ⟨fun _ => hAll (f init) (fMem init), fun _ => hAll (f b) (fMem b)⟩
  have swap : ∀ z u, hi (p z u) = lo (p z (!u)) := by
    intro z u
    let b : Fin k → Bool := fun y => decide (y = z)
    have eqOff : ∀ i, i ≠ p z false → i ≠ p z true → f init i = f b i := by
      intro i h0 h1
      by_cases hm : ∃ y flag, p y flag = i
      · obtain ⟨y, flag, he⟩ := hm
        have hy : y ≠ z := by
          intro hy
          subst y
          cases flag
          · exact h0 he.symm
          · exact h1 he.symm
        have hBack : f b (p y flag) = lo (p y flag) := by simpa [b, hy] using on b y flag
        have hForward : f init (p y flag) = lo (p y flag) := on init y flag
        exact he ▸ hForward.trans hBack.symm
      · exact (off b i (fun y flag he => hm ⟨y,flag,he⟩)).symm
    have hOn : ∀ flag, f b (p z flag) = hi (p z flag) := by
      intro flag
      simpa [b] using on b z flag
    have hInit : ∀ flag, f init (p z flag) = lo (p z flag) := on init z
    have changed : ∀ flag, f init (p z flag) ≠ f b (p z flag) := by
      intro flag
      rw [hInit flag, hOn flag]
      exact changing z flag
    obtain ⟨h0, h1⟩ := pcx523_single_swap (injective (f init) (fMem init))
      (surjective (f b) (fMem b)) eqOff (changed false) (changed true)
    cases u
    · exact (hOn false).symm.trans (h1.symm.trans (hInit true))
    · exact (hOn true).symm.trans (h0.symm.trans (hInit false))
  refine ⟨f init, fMem init, fun b => ⟨f b, fMem b, off b, ?_⟩⟩
  intro z u
  rw [on, on]
  by_cases hb : b z = true
  · simpa [hb, init] using swap z u
  · simp [hb, init]
private theorem pcx523_class_partner {Row Col : Type}
    (family : (Row → Col) → Prop) (lo hi : Row → Col)
    (rows : List {i : Row // lo i ≠ hi i}) (covers : ∀ i, i ∈ rows)
    (endpoints : ∀ f, family f → ∀ i, f i = lo i ∨ f i = hi i)
    (injective : ∀ f, family f → ∀ ⦃i j⦄, f i = f j → i = j)
    (surjective : ∀ f, family f → ∀ y, ∃ i, f i = y)
    (laws : let good := pcx523_switchFamily family lo hi
      good (fun _ => False) ∧ good (fun _ => True) ∧
      (∀ A B, good A → good B → good (fun i => A i ∨ B i)) ∧
      (∀ A B, good A → good B → good (fun i => A i ∧ B i)))
    (u : {i : Row // lo i ≠ hi i}) :
    let below := pcx523_impBelow (pcx523_switchFamily family lo hi)
    ∃ v : {i : Row // lo i ≠ hi i}, v ≠ u ∧ below v u ∧ below u v := by
  classical
  let good := pcx523_switchFamily family lo hi
  let below := pcx523_impBelow good
  let axis := fun _ : Fin 1 => u
  let ideal := pcx523_cubeIdeal below axis
  obtain ⟨empty, full, union, inter⟩ := laws
  have trans : ∀ {i j l}, below i j → below j l → below i l := fun h₁ h₂ =>
    pcx523_imp_trans (family := good) h₁ h₂
  have witnesses : ∀ b, ∃ f, family f ∧
      ∀ i : {i : Row // lo i ≠ hi i}, ideal b i ↔ f i.val = hi i.val := by
    intro b
    apply pcx523_implication_family good empty full union inter rows covers
    intro i j h₀ h₁
    exact pcx523_cube_ideal_downward (below := below) (axis := axis) (choice := b) trans h₀ h₁
  let no : Fin 1 → Bool := fun _ => false
  let yes : Fin 1 → Bool := fun _ => true
  obtain ⟨f, hf, fFlags⟩ := witnesses no
  obtain ⟨g, hg, gFlags⟩ := witnesses yes
  have refl : below u u := fun S hS hu => hu
  have only : ∀ i j : Fin 1, below (axis i) (axis j) → i = j := by
    intro i j _
    apply Fin.eq_of_val_eq
    omega
  have loChoice := (fFlags u).symm.trans (pcx523_cube_ideal_axis
    (below := below) (axis := axis) (choice := no) (u := 0) trans only refl refl)
  have hiChoice := (gFlags u).symm.trans (pcx523_cube_ideal_axis
    (below := below) (axis := axis) (choice := yes) (u := 0) trans only refl refl)
  have cannot : f u.val ≠ g u.val := by
    have gHi : g u.val = hi u.val := hiChoice.mpr rfl
    intro he
    exact Bool.noConfusion (loChoice.mp (he.trans gHi))
  apply Classical.byContradiction
  intro hAbs
  exact cannot (pcx523_no_single_change (injective f hf) (surjective g hg) (by
    intro i hiu
    by_cases hmove : lo i ≠ hi i
    · let v : {i : Row // lo i ≠ hi i} := ⟨i, hmove⟩
      have hn : v ≠ u := fun h => hiu (congrArg Subtype.val h)
      have other : ∀ x, below v (axis x) → ¬ below (axis x) v := by
        intro x hx hxu
        exact hAbs ⟨v, hn, hx, hxu⟩
      have equiv := pcx523_cube_ideal_off (below := below) (axis := axis)
        (choice := no) (next := yes) other
      exact pcx523_eq_of_flags (endpoints f hf i) (endpoints g hg i)
        ((fFlags v).symm.trans (equiv.trans (gFlags v)))
    · have h := Classical.byContradiction hmove
      exact ((endpoints f hf i).elim id (fun h' => h'.trans h.symm)).trans
        ((endpoints g hg i).elim id (fun h' => h'.trans h.symm)).symm))

private def pcx523_blockTag (pairs triples i : Nat) : Option Nat :=
  if i < 2*pairs then some (i/2)
  else if i-2*pairs < 3*triples then some (pairs+(i-2*pairs)/3)
  else none

private def pcx523_blockAlt (pairs i : Nat) : Nat :=
  if i < 2*pairs then pcx523_pair i else 2*pairs+pcx523_triple (i-2*pairs)

private theorem pcx523_blockMap_formula (pairs triples i : Nat) (enabled : Nat → Bool) :
    pcx523_blockMap pairs triples enabled false i =
      if ((pcx523_blockTag pairs triples i).map enabled).getD false then
        pcx523_blockAlt pairs i else i := by
  by_cases hp : i<2*pairs
  · simp [pcx523_blockMap, pcx523_blockTag, pcx523_blockAlt, hp]
  · by_cases ht : i-2*pairs<3*triples
    · simp [pcx523_blockMap, pcx523_blockTag, pcx523_blockAlt, hp, ht]
    · simp [pcx523_blockMap, pcx523_blockTag, hp, ht]

private theorem pcx523_blockAlt_ne (pairs i : Nat) : i ≠ pcx523_blockAlt pairs i := by
  by_cases hp : i<2*pairs
  · simpa [pcx523_blockAlt, hp] using Ne.symm (pcx523_block_change i).1
  · have h := (pcx523_block_change (i-2*pairs)).2
    simp only [pcx523_blockAlt, ite_eq_right hp]
    omega

private theorem pcx523_blockMap_signed (pairs triples i j : Nat) (enabled : Nat → Bool) :
    pcx523_signedCell (fun r c => c ≠ r) (pcx523_blockMap pairs triples enabled false) i j ↔
      ((pcx523_blockTag pairs triples i).map enabled).getD false = true ∧
      (j = i ∨ j = pcx523_blockAlt pairs i) := by
  unfold pcx523_signedCell
  rw [pcx523_blockMap_formula]
  exact pcx523_signed_block i (pcx523_blockAlt pairs i) j
    (((pcx523_blockTag pairs triples i).map enabled).getD false)
    (pcx523_blockAlt_ne pairs i)

private theorem pcx523_blockMap_union (pairs triples i j : Nat) (s t : Nat → Bool) :
    pcx523_signedCell (fun r c => c ≠ r) (pcx523_blockMap pairs triples (fun q => s q || t q) false) i j ↔
      pcx523_signedCell (fun r c => c ≠ r) (pcx523_blockMap pairs triples s false) i j ∨
      pcx523_signedCell (fun r c => c ≠ r) (pcx523_blockMap pairs triples t false) i j := by
  simp only [pcx523_blockMap_signed]
  cases ht : pcx523_blockTag pairs triples i
  · simp
  · simp
    exact or_and_right

private theorem pcx523_blockMap_inter (pairs triples i j : Nat) (s t : Nat → Bool) :
    pcx523_signedCell (fun r c => c ≠ r) (pcx523_blockMap pairs triples (fun q => s q && t q) false) i j ↔
      pcx523_signedCell (fun r c => c ≠ r) (pcx523_blockMap pairs triples s false) i j ∧
      pcx523_signedCell (fun r c => c ≠ r) (pcx523_blockMap pairs triples t false) i j := by
  simp only [pcx523_blockMap_signed]
  cases ht : pcx523_blockTag pairs triples i
  · simp
  · simp
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩, fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩⟩

private theorem pcx523_blockMap_reads {pairs triples n : Nat}
    (size : 2*pairs+3*triples ≤ n) {s t : Nat → Bool}
    (same : ∀ i < n,
      pcx523_blockMap pairs triples s false i = pcx523_blockMap pairs triples t false i) :
    ∀ tag < pairs+triples, s tag = t tag := by
  intro q hq
  classical
  apply Classical.byContradiction
  intro hne
  by_cases hp : q<pairs
  · let i := 2*q
    have hi : i < 2*pairs := by dsimp [i]; omega
    have hd : i/2 = q := by dsimp [i]; omega
    have h := (pcx523_pair_diff (triples := triples) s t hi).mpr (hd ▸ hne)
    exact h (same i (by omega))
  · let i := 2*pairs+3*(q-pairs)
    have ho : ¬ i<2*pairs := by dsimp [i]; omega
    have hi : i-2*pairs<3*triples := by dsimp [i]; omega
    have hd : pairs+(i-2*pairs)/3 = q := by dsimp [i]; omega
    have hn : i < n := by dsimp [i]; omega
    have h := (pcx523_triple_diff s t ho hi).mpr (hd ▸ hne)
    exact h (same i hn)


private def pcx523_graph {n : Nat} (f : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q => f q.1 = q.2

private theorem pcx523_mem_graph {n : Nat} (f : Fin n → Fin n) (i j : Fin n) :
    (i,j) ∈ pcx523_graph f ↔ f i = j := by
  simp [pcx523_graph]

private theorem pcx523_graph_injective {n : Nat} :
    Function.Injective (@pcx523_graph n) := by
  intro f g h
  funext i
  have hmem := (pcx523_mem_graph f i (f i)).mpr rfl
  rw [h] at hmem
  exact ((pcx523_mem_graph g i (f i)).mp hmem).symm

private def pcx523_mark {n : Nat} (P X : Finset (Fin n × Fin n)) (cell : Fin n × Fin n) :
    Prop :=
  (cell ∉ P ∧ cell ∈ X) ∨ (cell ∈ P ∧ cell ∉ X)

private theorem pcx523_mark_injective {n : Nat} (P : Finset (Fin n × Fin n)) :
    Function.Injective (pcx523_mark P) := by
  classical
  intro X Y h
  ext cell
  have hm := Iff.of_eq (congrFun h cell)
  by_cases hp : cell ∈ P
  · have hneg : cell ∉ X ↔ cell ∉ Y := by simpa [pcx523_mark, hp] using hm
    simpa only [not_not] using not_congr hneg
  · simpa [pcx523_mark, hp] using hm

private theorem pcx523_mark_join {n : Nat} (P X Y : Finset (Fin n × Fin n))
    (cell : Fin n × Fin n) :
    pcx523_mark P (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) cell ↔
      pcx523_mark P X cell ∨ pcx523_mark P Y cell := by
  classical
  by_cases hp : cell ∈ P <;>
    simp [pcx523_mark, hp, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] <;> tauto

private theorem pcx523_mark_meet {n : Nat} (P X Y : Finset (Fin n × Fin n))
    (cell : Fin n × Fin n) :
    pcx523_mark P (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) cell ↔
      pcx523_mark P X cell ∧ pcx523_mark P Y cell := by
  classical
  by_cases hp : cell ∈ P <;>
    simp [pcx523_mark, hp, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]

private def pcx523_realizePerm {a b h rows : Nat} (size : 2*(a+2*b)+3*h ≤ rows)
    (x : (Fin a → Bool) × (Fin b → Fin 3) × (Fin h → Bool)) : Equiv.Perm (Fin rows) where
  toFun i := ⟨pcx523_blockMap (a+2*b) h (pcx523_states x.1 x.2.1 x.2.2) false i.val,
    pcx523_blockMap_bounded _ _ size i.isLt⟩
  invFun i := ⟨pcx523_blockMap (a+2*b) h (pcx523_states x.1 x.2.1 x.2.2) true i.val,
    pcx523_blockMap_bounded _ _ size i.isLt⟩
  left_inv i := Fin.eq_of_val_eq (pcx523_blockMap_inverse _ _ _ false i.val)
  right_inv i := Fin.eq_of_val_eq (pcx523_blockMap_inverse _ _ _ true i.val)

private theorem pcx523_realize_injective {a b h rows : Nat} (size : 2*(a+2*b)+3*h ≤ rows) :
    Function.Injective (fun x => pcx523_graph (pcx523_realizePerm (a := a) (b := b) (h := h) size x)) := by
  intro x y eqs
  have hf := pcx523_graph_injective eqs
  have hval : ∀ i < rows, pcx523_blockMap (a+2*b) h (pcx523_states x.1 x.2.1 x.2.2) false i =
      pcx523_blockMap (a+2*b) h (pcx523_states y.1 y.2.1 y.2.2) false i := by
    intro i hi
    exact congrArg Fin.val (congrFun hf ⟨i,hi⟩)
  obtain ⟨e₁,e₂,e₃⟩ := pcx523_states_injective (pcx523_blockMap_reads size hval)
  exact Prod.ext e₁ (Prod.ext e₂ e₃)

private theorem pcx523_marked_pair {a b h rows : Nat} (size : 2*(a+2*b)+3*h ≤ rows)
    (x : (Fin a → Bool) × (Fin b → Fin 3) × (Fin h → Bool)) (i j : Fin rows) :
    pcx523_mark (pcx523_graph id) (pcx523_graph (pcx523_realizePerm size x)) (i,j) ↔
      pcx523_signedCell (fun r c : Nat => c ≠ r)
        (pcx523_blockMap (a+2*b) h (pcx523_states x.1 x.2.1 x.2.2) false) i.val j.val := by
  have hj : i = j ↔ j.val = i.val := ⟨fun h => congrArg Fin.val h.symm, fun h =>
    Fin.eq_of_val_eq h.symm⟩
  have hread : pcx523_realizePerm size x i = j ↔
      pcx523_blockMap (a+2*b) h (pcx523_states x.1 x.2.1 x.2.2) false i.val = j.val :=
    ⟨congrArg Fin.val, fun he => by apply Fin.eq_of_val_eq; exact he⟩
  simp only [pcx523_mark, pcx523_signedCell, pcx523_mem_graph, id_eq, hread, hj]
  tauto

private theorem pcx523_lower (rows bound threshold a b h : Nat)
    (limits : a+b ≤ bound ∧ 2*a+4*b+3*h ≤ rows ∧ threshold ≤ 2^(a+h)*3^b) :
    ∃ (P : Finset (Fin rows × Fin rows)) (F : Finset (Finset (Fin rows × Fin rows))),
      F.Nonempty ∧ threshold ≤ F.card ∧
      (∀ X ∈ F, ∃ σ : Equiv.Perm (Fin rows), ∀ i j, (i,j) ∈ X ↔ σ i = j) ∧
      (¬ ∃ (σ : Equiv.Perm (Fin rows)) (e : (Fin (bound+1) × Bool) ↪ Fin rows),
        ∀ c : Fin (bound+1) → Bool, ∃ X ∈ F,
          (∀ i, (∀ z, e z ≠ i) → ∀ j, (i,j) ∈ X ↔ σ i = j) ∧
          ∀ q u j, (e (q,u),j) ∈ X ↔ σ (e (q, if c q then !u else u)) = j) ∧
      ∀ X ∈ F, ∀ Y ∈ F,
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F := by
  classical
  have size : 2*(a+2*b)+3*h ≤ rows := by have := limits.2.1; omega
  let Code := (Fin a → Bool) × (Fin b → Fin 3) × (Fin h → Bool)
  let sys := pcx523_realizePerm (a := a) (b := b) (h := h) size
  let matrix : Code → Finset (Fin rows × Fin rows) := fun c => pcx523_graph (sys c)
  let F := Finset.univ.image matrix
  let P : Finset (Fin rows × Fin rows) := pcx523_graph id
  have mem : ∀ X, X ∈ F ↔ ∃ c, matrix c = X := by
    intro X
    simp [F]
  refine ⟨P, F, ?_, ?_, ?_, ?_, ?_⟩
  · let c₀ : Code := ⟨fun _ => false, fun _ => 0, fun _ => false⟩
    exact ⟨matrix c₀, (mem _).mpr ⟨c₀, rfl⟩⟩
  · have card : F.card = 2^(a+h)*3^b := by
      unfold F
      rw [Finset.card_image_of_injective _ (pcx523_realize_injective size), Finset.card_univ]
      simp only [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin,
        Fintype.card_bool, Nat.pow_add]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [card]
    exact limits.2.2
  · intro X hX
    obtain ⟨c, rfl⟩ := (mem X).mp hX
    exact ⟨sys c, pcx523_mem_graph _⟩
  · intro hCube
    obtain ⟨σ,e,all⟩ := hCube
    have realizable : ∀ selected : Fin (bound+1) → Bool,
        ∃ (s : Fin a → Bool) (n : Fin b → Fin 3) (t : Fin h → Bool),
          let assignment := pcx523_states s n t
          (∀ i, (∀ z, e z ≠ i) →
            pcx523_blockMap (a+2*b) h assignment false i.val = (σ i).val) ∧
          ∀ axis u, pcx523_blockMap (a+2*b) h assignment false (e (axis,u)).val =
            (σ (e (axis, if selected axis then !u else u))).val := by
      intro selected
      obtain ⟨X,hX,off,on⟩ := all selected
      obtain ⟨⟨s,n,t⟩, rfl⟩ := (mem X).mp hX
      refine ⟨s,n,t, ?_, ?_⟩
      · intro i hi
        have hmem := (off i hi (σ i)).mpr rfl
        exact congrArg Fin.val ((pcx523_mem_graph _ _ _).mp hmem)
      · intro q u
        have hmem := (on q u (σ (e (q, if selected q then !u else u)))).mpr rfl
        exact congrArg Fin.val ((pcx523_mem_graph _ _ _).mp hmem)
    obtain ⟨pick,hinj⟩ := pcx523_realized_cube size e (fun _ _ he => e.injective he)
      (fun i => (σ i).val) (fun _ _ he => σ.injective (Fin.eq_of_val_eq he)) realizable
    have hcards := Fintype.card_le_of_injective pick (fun {_ _} => hinj _ _)
    simp only [Fintype.card_fin] at hcards
    omega
  · intro X hX Y hY
    obtain ⟨x, rfl⟩ := (mem X).mp hX
    obtain ⟨y, rfl⟩ := (mem Y).mp hY
    let s_m : Code :=
      ⟨fun i => x.1 i && y.1 i, fun i => min (x.2.1 i) (y.2.1 i),
        fun i => x.2.2 i && y.2.2 i⟩
    let s_j : Code :=
      ⟨fun i => x.1 i || y.1 i, fun i => max (x.2.1 i) (y.2.1 i),
        fun i => x.2.2 i || y.2.2 i⟩
    constructor
    · apply (mem _).mpr
      refine ⟨s_m, pcx523_mark_injective P ?_⟩
      funext cell
      obtain ⟨i,j⟩ := cell
      apply propext
      rw [pcx523_mark_meet]
      change pcx523_mark (pcx523_graph id) (pcx523_graph (pcx523_realizePerm size s_m)) (i,j) ↔ _
      rw [pcx523_marked_pair]
      change _ ↔
        pcx523_mark (pcx523_graph id) (pcx523_graph (pcx523_realizePerm size x)) (i,j) ∧
        pcx523_mark (pcx523_graph id) (pcx523_graph (pcx523_realizePerm size y)) (i,j)
      rw [pcx523_marked_pair, pcx523_marked_pair]
      have he : pcx523_states s_m.1 s_m.2.1 s_m.2.2 =
          fun tag => pcx523_states x.1 x.2.1 x.2.2 tag && pcx523_states y.1 y.2.1 y.2.2 tag :=
        funext (pcx523_states_meet x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2)
      rw [he]
      exact pcx523_blockMap_inter _ _ _ _ _ _
    · apply (mem _).mpr
      refine ⟨s_j, pcx523_mark_injective P ?_⟩
      funext cell
      obtain ⟨i,j⟩ := cell
      apply propext
      rw [pcx523_mark_join]
      change pcx523_mark (pcx523_graph id) (pcx523_graph (pcx523_realizePerm size s_j)) (i,j) ↔ _
      rw [pcx523_marked_pair]
      change _ ↔
        pcx523_mark (pcx523_graph id) (pcx523_graph (pcx523_realizePerm size x)) (i,j) ∨
        pcx523_mark (pcx523_graph id) (pcx523_graph (pcx523_realizePerm size y)) (i,j)
      rw [pcx523_marked_pair, pcx523_marked_pair]
      have he : pcx523_states s_j.1 s_j.2.1 s_j.2.2 =
          fun tag => pcx523_states x.1 x.2.1 x.2.2 tag || pcx523_states y.1 y.2.1 y.2.2 tag :=
        funext (pcx523_states_join x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2)
      rw [he]
      exact pcx523_blockMap_union _ _ _ _ _ _

private def pcx523_antichain {α : Type} [LE α] (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y

private theorem pcx523_cover_antichain {α : Type} [PartialOrder α] {s A : Finset α}
    (hA : A ⊆ s) (anti : pcx523_antichain A)
    (largest : ∀ B ⊆ s, pcx523_antichain B → B.card ≤ A.card) :
    ∀ x ∈ s, ∃ a ∈ A, x ≤ a ∨ a ≤ x := by
  classical
  intro x hx
  apply Classical.byContradiction
  intro escape
  have notIn : x ∉ A := fun he => escape ⟨x,he,Or.inl le_rfl⟩
  have sub : insert x A ⊆ s := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hx
    · exact hA hv
  have anti' : pcx523_antichain (insert x A) := by
    intro u hu v hv huv
    have hu' := Finset.mem_insert.mp hu
    have hv' := Finset.mem_insert.mp hv
    rcases hu' with hu' | hu' <;> rcases hv' with hv' | hv'
    · exact hu'.trans hv'.symm
    · exact (escape ⟨v,hv',Or.inl (hu' ▸ huv)⟩).elim
    · exact (escape ⟨u,hu',Or.inr (hv' ▸ huv)⟩).elim
    · exact anti u hu' v hv' huv
  have hbad := largest _ sub anti'
  rw [Finset.card_insert_of_notMem notIn] at hbad
  omega

private theorem pcx523_max_card_antichain {α : Type} [PartialOrder α] (s : Finset α) :
    ∃ A ⊆ s, pcx523_antichain A ∧
      ∀ B ⊆ s, pcx523_antichain B → B.card ≤ A.card := by
  classical
  let candidates := s.powerset.filter pcx523_antichain
  have hempty : (∅ : Finset α) ∈ candidates := by
    simp [candidates, pcx523_antichain]
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨∅,hempty⟩
  obtain ⟨hsub, hanti⟩ := Finset.mem_filter.mp hA
  refine ⟨A, Finset.mem_powerset.mp hsub, hanti, ?_⟩
  intro B hB hBi
  exact hmax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB,hBi⟩)

private theorem pcx523_color_antichain {α : Type} [PartialOrder α] {s A : Finset α}
    (hA : A ⊆ s) (anti : pcx523_antichain A)
    (color : {x // x ∈ s} → Fin A.card)
    (ordered : ∀ x y, color x = color y → x.val ≤ y.val ∨ y.val ≤ x.val) :
    Function.Bijective (fun x : {x // x ∈ A} => color ⟨x.val,hA x.property⟩) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro x y eqs
  apply Subtype.ext
  rcases ordered ⟨x.val,hA x.property⟩ ⟨y.val,hA y.property⟩ eqs with h | h
  · exact anti _ x.property _ y.property h
  · exact (anti _ y.property _ x.property h).symm

private theorem pcx523_split_colors {α : Type} [PartialOrder α] (s A : Finset α)
    (sub : A ⊆ s) (anti : pcx523_antichain A)
    (cover : ∀ x ∈ s, ∃ a ∈ A, x ≤ a ∨ a ≤ x)
    (D U : Finset α)
    (down : ∀ x, x ∈ D ↔ x ∈ s ∧ ∃ a ∈ A, x ≤ a)
    (up : ∀ x, x ∈ U ↔ x ∈ s ∧ ∃ a ∈ A, a ≤ x)
    (d : {x // x ∈ D} → Fin A.card)
    (u : {x // x ∈ U} → Fin A.card)
    (dChain : ∀ x y, d x = d y → x.val ≤ y.val ∨ y.val ≤ x.val)
    (uChain : ∀ x y, u x = u y → x.val ≤ y.val ∨ y.val ≤ x.val) :
    ∃ color : {x // x ∈ s} → Fin A.card,
      ∀ x y, color x = color y → x.val ≤ y.val ∨ y.val ≤ x.val := by
  classical
  have AD : A ⊆ D := fun x hx => (down x).mpr ⟨sub hx, x, hx, le_rfl⟩
  have AU : A ⊆ U := fun x hx => (up x).mpr ⟨sub hx, x, hx, le_rfl⟩
  let dA : {x // x ∈ A} ≃ Fin A.card := Equiv.ofBijective
    (fun x => d ⟨x.val,AD x.property⟩) (pcx523_color_antichain AD anti d dChain)
  let uA : {x // x ∈ A} ≃ Fin A.card := Equiv.ofBijective
    (fun x => u ⟨x.val,AU x.property⟩) (pcx523_color_antichain AU anti u uChain)
  have cu : ∀ x : {x // x ∈ s}, ¬ x.val ∈ D → x.val ∈ U := by
    intro x hno
    obtain ⟨a,ha,he⟩ := cover x.val x.property
    exact he.elim (fun h => (hno ((down _).mpr ⟨x.property,a,ha,h⟩)).elim)
      (fun h => (up _).mpr ⟨x.property,a,ha,h⟩)
  let color : {x // x ∈ s} → Fin A.card := fun x =>
    if hx : x.val ∈ D then d ⟨x.val,hx⟩ else dA (uA.symm (u ⟨x.val,cu x hx⟩))
  have downOrder : ∀ x : {x // x ∈ D}, x.val ≤ (dA.symm (d x)).val := by
    intro x
    let pivot := dA.symm (d x)
    have hsame : d x = d ⟨pivot.val,AD pivot.property⟩ := (dA.apply_symm_apply _).symm
    rcases dChain x ⟨pivot.val,AD pivot.property⟩ hsame with h | h
    · exact h
    · obtain ⟨_, a, hA, hx⟩ := (down _).mp x.property
      have hp : pivot.val = a := anti _ pivot.property _ hA (h.trans hx)
      exact hp ▸ hx
  have upOrder : ∀ x : {x // x ∈ U}, (uA.symm (u x)).val ≤ x.val := by
    intro x
    let pivot := uA.symm (u x)
    have hsame : u x = u ⟨pivot.val,AU pivot.property⟩ := (uA.apply_symm_apply _).symm
    rcases uChain x ⟨pivot.val,AU pivot.property⟩ hsame with h | h
    · obtain ⟨_, a, hA, hx⟩ := (up _).mp x.property
      have hp : a = pivot.val := anti _ hA _ pivot.property (hx.trans h)
      exact hp ▸ hx
    · exact h
  have cross : ∀ (x : {x // x ∈ D}) (y : {y // y ∈ U}),
      d x = dA (uA.symm (u y)) → x.val ≤ y.val := by
    intro x y h
    have same : dA.symm (d x) = uA.symm (u y) := by rw [h, dA.symm_apply_apply]
    exact (show x.val ≤ (uA.symm (u y)).val by rw [← same]; exact downOrder x).trans (upOrder y)
  refine ⟨color, ?_⟩
  intro x y same
  by_cases hx : x.val ∈ D <;> by_cases hy : y.val ∈ D
  · exact dChain ⟨_,hx⟩ ⟨_,hy⟩ (by simpa only [color,hx,hy,dite_true] using same)
  · exact Or.inl (cross ⟨_,hx⟩ ⟨_,cu y hy⟩
      (by simpa only [color,hx,hy,dite_true,dite_false] using same))
  · exact Or.inr (cross ⟨_,hy⟩ ⟨_,cu x hx⟩
      (by simpa only [color,hx,hy,dite_true,dite_false] using same.symm))
  · exact uChain ⟨_,cu x hx⟩ ⟨_,cu y hy⟩ (uA.symm.injective (dA.injective
      (by simpa only [color,hx,hy,dite_false] using same)))

private theorem pcx523_dilworth {α : Type} [PartialOrder α] [Finite α] (s : Finset α)
    (k : Nat) (bound : ∀ A ⊆ s, pcx523_antichain A → A.card ≤ k) :
    ∃ color : {x // x ∈ s} → Fin k,
      ∀ x y, color x = color y → x.val ≤ y.val ∨ y.val ≤ x.val := by
  classical
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    by_cases snon : s.Nonempty
    · obtain ⟨A,hA,ha,largest⟩ := pcx523_max_card_antichain s
      let under := fun B : Finset α => s.filter (fun x => ∃ a ∈ B, x ≤ a)
      let above := fun B : Finset α => s.filter (fun x => ∃ a ∈ B, a ≤ x)
      have hunder : ∀ B x, x ∈ under B ↔ x ∈ s ∧ ∃ a ∈ B, x ≤ a :=
        fun _ _ => Finset.mem_filter
      have habove : ∀ B x, x ∈ above B ↔ x ∈ s ∧ ∃ a ∈ B, a ≤ x :=
        fun _ _ => Finset.mem_filter
      have underSub : ∀ B, under B ⊆ s := fun _ => Finset.filter_subset _ _
      have aboveSub : ∀ B, above B ⊆ s := fun _ => Finset.filter_subset _ _
      have small : A.card ≤ k := bound A hA ha
      have positive : 0 < A.card := by
        obtain ⟨x,hx⟩ := snon
        have hcard := largest {x} (Finset.singleton_subset_iff.mpr hx)
          (by simp [pcx523_antichain])
        simpa using hcard
      suffices works : ∃ color : {x // x ∈ s} → Fin A.card,
          ∀ x y, color x = color y → x.val ≤ y.val ∨ y.val ≤ x.val by
        obtain ⟨color,hcol⟩ := works
        refine ⟨fun x => ⟨(color x).val, (color x).isLt.trans_le small⟩, ?_⟩
        intro x y same
        exact hcol x y (Fin.eq_of_val_eq (congrArg (fun z : Fin k => z.val) same))
      by_cases split : ∃ B ⊆ s, pcx523_antichain B ∧ B.card = A.card ∧
          under B ⊂ s ∧ above B ⊂ s
      · obtain ⟨B,hB,hBi,hsame,hunderLt,haboveLt⟩ := split
        have hbmax : ∀ C ⊆ s, pcx523_antichain C → C.card ≤ B.card := by
          intro C hC hCi
          rw [hsame]
          exact largest C hC hCi
        obtain ⟨d,hd⟩ := ih (under B) hunderLt B.card (fun C hC => hbmax C (hC.trans (underSub B)))
        obtain ⟨u,hu⟩ := ih (above B) haboveLt B.card (fun C hC => hbmax C (hC.trans (aboveSub B)))
        rw [← hsame]
        exact pcx523_split_colors s B hB hBi (pcx523_cover_antichain hB hBi hbmax)
          (under B) (above B) (hunder B) (habove B) d u hd hu
      · letI : WellFoundedLT α := Finite.wellFounded_of_trans_of_irrefl (· < ·)
        letI : WellFoundedGT α := Finite.wellFounded_of_trans_of_irrefl (· > ·)
        obtain ⟨x, hx⟩ := exists_minimal_of_wellFoundedLT (fun x => x ∈ s) snon
        obtain ⟨y,hxy,hy⟩ := exists_maximal_ge_of_wellFoundedGT (fun y => y ∈ s) x hx.prop
        let rest := (s.erase x).erase y
        have sub : rest ⊆ s := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have avoidX : x ∉ rest := fun he => (Finset.notMem_erase x s) (Finset.mem_erase.mp he).2
        have avoidY : y ∉ rest := Finset.notMem_erase _ _
        have hr : rest ⊂ s := Finset.ssubset_iff_exists_subset_erase.mpr
          ⟨x,hx.prop,Finset.erase_subset _ _⟩
        have narrower : ∀ B ⊆ rest, pcx523_antichain B → B.card ≤ A.card-1 := by
          intro B hB hBi
          have hlarge := largest B (hB.trans sub) hBi
          have hneq : B.card ≠ A.card := by
            intro same
            have saturates : under B = s ∨ above B = s := by
              by_cases hd : under B = s
              · exact Or.inl hd
              · by_cases hu : above B = s
                · exact Or.inr hu
                · exact (split ⟨B,hB.trans sub,hBi,same,
                    lt_of_le_of_ne (underSub B) hd, lt_of_le_of_ne (aboveSub B) hu⟩).elim
            rcases saturates with hd | hu
            · obtain ⟨_,a,ha',hya⟩ := (hunder B y).mp (hd.symm ▸ hy.prop)
              have hya' : y = a := le_antisymm hya (hy.2 (sub (hB ha')) hya)
              exact avoidY (hya'.symm ▸ hB ha')
            · obtain ⟨_,a,ha',hax⟩ := (habove B x).mp (hu.symm ▸ hx.prop)
              have hax' : a = x := le_antisymm hax (hx.2 (sub (hB ha')) hax)
              exact avoidX (hax' ▸ hB ha')
          omega
        obtain ⟨old,oldOrdered⟩ := ih rest hr (A.card-1) narrower
        let color : {x // x ∈ s} → Fin A.card := fun z =>
          if hz : z.val ∈ rest then ⟨(old ⟨z.val,hz⟩).val, by
            have := (old ⟨z.val,hz⟩).isLt
            omega⟩
          else ⟨A.card-1, by omega⟩
        have endpoints : ∀ z : {x // x ∈ s}, z.val ∉ rest → z.val = x ∨ z.val = y := by
          intro z hz
          by_cases hzx : z.val = x
          · exact Or.inl hzx
          · by_cases hzy : z.val = y
            · exact Or.inr hzy
            · exact (hz (Finset.mem_erase.mpr ⟨hzy,Finset.mem_erase.mpr ⟨hzx,z.property⟩⟩)).elim
        refine ⟨color, ?_⟩
        intro z w same
        have heq := congrArg Fin.val same
        by_cases hz : z.val ∈ rest <;> by_cases hw : w.val ∈ rest
        · exact oldOrdered ⟨_,hz⟩ ⟨_,hw⟩ (Fin.eq_of_val_eq
            (by simpa only [color,hz,hw,dite_true] using heq))
        · have h := (old ⟨z.val,hz⟩).isLt
          simp only [color,hz,hw,dite_true,dite_false] at heq
          omega
        · have h := (old ⟨w.val,hw⟩).isLt
          simp only [color,hz,hw,dite_true,dite_false] at heq
          omega
        · rcases endpoints z hz with hze | hze <;> rcases endpoints w hw with hwe | hwe
          · exact Or.inl (by rw [hze,hwe])
          · exact Or.inl (by rw [hze,hwe]; exact hxy)
          · exact Or.inr (by rw [hze,hwe]; exact hxy)
          · exact Or.inl (by rw [hze,hwe])
    · exact ⟨fun x => (snon ⟨x.val,x.property⟩).elim,
        fun x _ _ => (snon ⟨x.val,x.property⟩).elim⟩
private theorem pcx523_count_ideals {C D : Type} [Fintype C] [Fintype D] [PartialOrder C] [DecidableEq C]
    (light : Finset C) (bound : Nat) (flag : D → C → Prop)
    (downward : ∀ d x y, x ≤ y → flag d y → flag d x)
    (inj : Function.Injective flag)
    (width : ∀ A ⊆ light, pcx523_antichain A → A.card ≤ bound) :
    ∃ lengths : List Nat, lengths.length = bound ∧ lengths.sum = light.card ∧
      Fintype.card D ≤ 2^((Finset.univ \ light).card) * (lengths.map (· + 1)).prod := by
  classical
  obtain ⟨color, chain⟩ := pcx523_dilworth light bound width
  let Light := {x : C // x ∈ light}
  let Heavy := {x : C // x ∉ light}
  let group : Fin bound → Finset Light := fun q => Finset.univ.filter (fun x => color x = q)
  let size : Fin bound → Nat := fun q => (group q).card
  let lengths := List.ofFn size
  have sumSize : lengths.sum = light.card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset Light)) (t := (Finset.univ : Finset (Fin bound)))
      (f := color) (fun _ _ => Finset.mem_univ _)
    rw [List.sum_ofFn]
    change (∑ i, (group i).card) = light.card
    exact h.symm.trans (by simp [Light])
  let active := fun (d : D) q => (group q).filter (fun c => flag d c.val)
  let measure : D → (∀ q : Fin bound, Fin (size q + 1)) × (Heavy → Bool) :=
    fun d => ⟨fun q => ⟨(active d q).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩,
      fun c => decide (flag d c.val)⟩
  have comparable : ∀ d e q, active d q ⊆ active e q ∨ active e q ⊆ active d q := by
    intro d e q
    by_cases h : active d q ⊆ active e q
    · exact Or.inl h
    · refine Or.inr ?_
      intro v hv
      obtain ⟨u,hu,hu'⟩ := Finset.not_subset.mp h
      obtain ⟨ug,uf⟩ := Finset.mem_filter.mp hu
      obtain ⟨vg,vf⟩ := Finset.mem_filter.mp hv
      have hu'' : ¬ flag e u.val := fun bad => hu' (Finset.mem_filter.mpr ⟨ug,bad⟩)
      have hc : color u = color v := (Finset.mem_filter.mp ug).2.trans (Finset.mem_filter.mp vg).2.symm
      rcases chain u v hc with huv | hvu
      · exact (hu'' (downward e u.val v.val huv vf)).elim
      · exact Finset.mem_filter.mpr ⟨vg, downward d v.val u.val hvu uf⟩
  have injective : Function.Injective measure := by
    intro d e heq
    apply inj
    funext c
    apply propext
    by_cases hc : c ∈ light
    · let r : Light := ⟨c,hc⟩
      let q := color r
      have hnum : (active d q).card = (active e q).card :=
        congrArg (fun codes => (codes.1 q).val) heq
      have hs : active d q = active e q :=
        (comparable d e q).elim
          (fun h => Finset.eq_of_subset_of_card_le h (Nat.le_of_eq hnum.symm))
          (fun h => (Finset.eq_of_subset_of_card_le h (Nat.le_of_eq hnum)).symm)
      have hr : r ∈ group q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      have left : r ∈ active d q ↔ flag d c := by simp [active, hr, r]
      have right : r ∈ active e q ↔ flag e c := by simp [active, hr, r]
      exact left.symm.trans ((Iff.of_eq (congrArg (fun f => r ∈ f) hs)).trans right)
    · let r : Heavy := ⟨c,hc⟩
      have hdec : decide (flag d c) = decide (flag e c) := congrArg (fun codes => codes.2 r) heq
      simpa using Bool.eq_iff_iff.mp hdec
  refine ⟨lengths, List.length_ofFn, sumSize, ?_⟩
  have h := Fintype.card_le_of_injective measure injective
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun] at h
  simp only [Fintype.card_fin, Fintype.card_bool] at h
  have hHeavy : Fintype.card Heavy = (Finset.univ \ light).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr {
      toFun := fun x => ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.property⟩⟩
      invFun := fun x => ⟨x.val, (Finset.mem_sdiff.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  rw [hHeavy] at h
  unfold lengths
  rw [List.map_ofFn, List.prod_ofFn]
  simpa only [Nat.mul_comm, Function.comp_apply] using h
private theorem pcx523_weight_budget {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]
    (label : R → C) (pairBound : ∀ c, 2 ≤ (Finset.univ.filter (fun i => label i = c)).card) :
    let weight := fun c => (Finset.univ.filter (fun i => label i = c)).card
    let light := Finset.univ.filter (fun c => weight c = 2)
    2*light.card+3*(Finset.univ \ light).card ≤ Fintype.card R := by
  classical
  let weight := fun c => (Finset.univ.filter (fun i => label i = c)).card
  let light := Finset.univ.filter (fun c => weight c = 2)
  let heavy := Finset.univ \ light
  change 2*light.card+3*heavy.card ≤ Fintype.card R
  have total : Fintype.card R = ∑ c, weight c := by
    exact Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset R)) (t := (Finset.univ : Finset C))
      (f := label) (fun _ _ => Finset.mem_univ _)
  have lightCount : (∑ c ∈ light, weight c) = light.card*2 :=
    Finset.sum_const_nat (fun _ hc => (Finset.mem_filter.mp hc).2)
  have heavyCount : heavy.card*3 ≤ ∑ c ∈ heavy, weight c := by
    rw [← Finset.sum_const_nat (f := fun _ : C => 3) (fun _ _ => rfl)]
    apply Finset.sum_le_sum
    intro c hc
    have hnot : weight c ≠ 2 := fun hw => (Finset.mem_sdiff.mp hc).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)
    have := pairBound c
    change 2 ≤ weight c at this
    omega
  have hsplit : (∑ c ∈ heavy, weight c) + (∑ c ∈ light, weight c) = ∑ c, weight c :=
    Finset.sum_sdiff (f := weight) (Finset.subset_univ light)
  omega

private theorem pcx523_graph_mark {n : Nat} (P : Finset (Fin n × Fin n))
    (f : Fin n → Fin n) (i j : Fin n) :
    pcx523_mark P (pcx523_graph f) (i,j) ↔
      pcx523_signedCell (fun i j => (i,j) ∉ P) f i j := by
  classical
  by_cases hp : (i,j) ∈ P <;>
    simp [pcx523_mark, pcx523_signedCell, pcx523_mem_graph, hp]

private theorem pcx523_graph_of_legal {n : Nat} {X : Finset (Fin n × Fin n)}
    {σ : Equiv.Perm (Fin n)} (h : ∀ i j, (i,j) ∈ X ↔ σ i = j) :
    pcx523_graph σ = X := by
  ext q
  obtain ⟨i,j⟩ := q
  exact (pcx523_mem_graph σ i j).trans (h i j).symm

private theorem pcx523_upper (rows bound threshold : Nat)
    (P : Finset (Fin rows × Fin rows)) (F : Finset (Finset (Fin rows × Fin rows)))
    (non : F.Nonempty) (count : threshold ≤ F.card)
    (legal : ∀ X ∈ F, ∃ σ : Equiv.Perm (Fin rows), ∀ i j, (i,j) ∈ X ↔ σ i = j)
    (cube : ¬ ∃ (σ : Equiv.Perm (Fin rows)) (e : (Fin (bound+1) × Bool) ↪ Fin rows),
        ∀ c : Fin (bound+1) → Bool, ∃ X ∈ F,
          (∀ i, (∀ z, e z ≠ i) → ∀ j, (i,j) ∈ X ↔ σ i = j) ∧
          ∀ q u j, (e (q,u),j) ∈ X ↔ σ (e (q, if c q then !u else u)) = j)
    (closed : ∀ X ∈ F, ∀ Y ∈ F,
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) :
    ∃ a b h : Nat, a+b ≤ bound ∧ 2*a+4*b+3*h ≤ rows ∧ threshold ≤ 2^(a+h)*3^b := by
  classical
  let positive := fun i j : Fin rows => (i,j) ∉ P
  let family := fun f : Fin rows → Fin rows => pcx523_graph f ∈ F
  have legalFamily : ∀ f, family f → ∃ σ : Equiv.Perm (Fin rows), (σ : Fin rows → Fin rows) = f := by
    intro f hf
    obtain ⟨σ,hσ⟩ := legal (pcx523_graph f) hf
    exact ⟨σ, pcx523_graph_injective (pcx523_graph_of_legal hσ)⟩
  have injective : ∀ f, family f → ∀ ⦃i j⦄, f i = f j → i = j := by
    intro f hf i j h
    obtain ⟨σ,hσ⟩ := legalFamily f hf
    exact σ.injective (by simpa [hσ] using h)
  have surjective : ∀ f, family f → ∀ y, ∃ i, f i = y := by
    intro f hf y
    obtain ⟨σ,hσ⟩ := legalFamily f hf
    exact hσ ▸ σ.surjective y
  have join : ∀ f g, family f → family g →
      ∃ h, family h ∧ ∀ i j, pcx523_signedCell positive h i j ↔
        pcx523_signedCell positive f i j ∨ pcx523_signedCell positive g i j := by
    intro f g hf hg
    let X := pcx523_graph f
    let Y := pcx523_graph g
    let J := ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)
    have hJ : J ∈ F := (closed X hf Y hg).2
    obtain ⟨σ,hσ⟩ := legal J hJ
    have e := pcx523_graph_of_legal hσ
    refine ⟨σ, show pcx523_graph σ ∈ F from e.symm ▸ hJ, ?_⟩
    intro i j
    change pcx523_signedCell (fun i j => (i,j) ∉ P) _ _ _ ↔
      pcx523_signedCell (fun i j => (i,j) ∉ P) _ _ _ ∨
        pcx523_signedCell (fun i j => (i,j) ∉ P) _ _ _
    rw [← pcx523_graph_mark, ← pcx523_graph_mark, ← pcx523_graph_mark, e]
    exact pcx523_mark_join P X Y (i,j)
  have meet : ∀ f g, family f → family g →
      ∃ h, family h ∧ ∀ i j, pcx523_signedCell positive h i j ↔
        pcx523_signedCell positive f i j ∧ pcx523_signedCell positive g i j := by
    intro f g hf hg
    let X := pcx523_graph f
    let Y := pcx523_graph g
    let M := ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)
    have hM : M ∈ F := (closed X hf Y hg).1
    obtain ⟨σ,hσ⟩ := legal M hM
    have e := pcx523_graph_of_legal hσ
    refine ⟨σ, show pcx523_graph σ ∈ F from e.symm ▸ hM, ?_⟩
    intro i j
    change pcx523_signedCell (fun i j => (i,j) ∉ P) _ _ _ ↔
      pcx523_signedCell (fun i j => (i,j) ∉ P) _ _ _ ∧
        pcx523_signedCell (fun i j => (i,j) ∉ P) _ _ _
    rw [← pcx523_graph_mark, ← pcx523_graph_mark, ← pcx523_graph_mark, e]
    exact pcx523_mark_meet P X Y (i,j)
  obtain ⟨baseX,baseMem⟩ := non
  obtain ⟨baseσ,baseLegal⟩ := legal baseX baseMem
  have baseGood : family baseσ := show pcx523_graph baseσ ∈ F from
    (pcx523_graph_of_legal baseLegal).symm ▸ baseMem
  obtain ⟨lo,hi,loMem,hiMem,sandwich⟩ := pcx523_finite_endpoints positive family baseσ baseGood
    join meet Finset.univ.toList (by intro f _; simp)
  have endpoints : ∀ f, family f → ∀ i, f i = lo i ∨ f i = hi i := by
    intro f hf i
    exact pcx523_endpoint_rows (sandwich f hf).1 (sandwich f hf).2 i
  let R := {i : Fin rows // lo i ≠ hi i}
  let good := pcx523_switchFamily family lo hi
  let below := pcx523_impBelow good
  let list : List R := Finset.univ.toList
  have covers : ∀ i : R, i ∈ list := by intro i; simp [list]
  have laws := pcx523_switch_closed positive family lo hi loMem hiMem
    (sandwich hi hiMem).1 join meet
  let tag : R → Set (R → Prop) := fun i => {S | good S ∧ ¬ S i}
  let tags : Finset (Set (R → Prop)) := Finset.univ.image tag
  let C := {x // x ∈ tags}
  let label : R → C := fun i => ⟨tag i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have cmp : ∀ i j, label i ≤ label j ↔ below i j := by
    intro i j
    constructor
    · intro h S hS hj
      apply Classical.byContradiction
      intro hi'
      exact (show good S ∧ ¬ S j from h (show S ∈ tag i from ⟨hS,hi'⟩)).2 hj
    · intro h S hS
      have hh : good S ∧ ¬ S i := hS
      exact ⟨hh.1, fun hx => hh.2 (h S hh.1 hx)⟩
  have repr_exists : ∀ x : C, ∃ r, label r = x := by
    intro x
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp x.property
    exact ⟨r,Subtype.ext hr⟩
  let repr := fun x => Classical.choose (repr_exists x)
  have reprLabel : ∀ x, label (repr x) = x := fun x => Classical.choose_spec (repr_exists x)
  let fiber : C → Finset R := fun c => Finset.univ.filter (fun r => label r = c)
  let light := Finset.univ.filter (fun c => (fiber c).card = 2)
  have memFiber : ∀ r c, r ∈ fiber c ↔ label r = c := by intro r c; simp [fiber]
  have pairBound : ∀ c : C, 2 ≤ (fiber c).card := by
    intro c
    obtain ⟨v,hv,down,up⟩ := pcx523_class_partner family lo hi list covers endpoints
      injective surjective laws (repr c)
    have he : label v = label (repr c) := le_antisymm ((cmp _ _).mpr down) ((cmp _ _).mpr up)
    have prev : repr c ∈ fiber c := (memFiber _ _).mpr (reprLabel c)
    have later : v ∈ fiber c := (memFiber _ _).mpr (he.trans (reprLabel c))
    exact Finset.one_lt_card.mpr ⟨v,later,repr c,prev,hv⟩
  have width : ∀ A ⊆ light, pcx523_antichain A → A.card ≤ bound := by
    intro A hA anti
    apply Classical.byContradiction
    intro tooMany
    have can : Fintype.card (Fin (bound+1)) ≤ Fintype.card {c // c ∈ A} := by
      simp only [Fintype.card_fin, Fintype.card_coe]
      omega
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le can
    let axis : Fin (bound+1) → C := fun u => (emb u).val
    have axisMem : ∀ u, axis u ∈ A := fun u => (emb u).property
    have axisInj : ∀ u v, axis u = axis v → u = v := fun _ _ he => emb.injective (Subtype.ext he)
    have sides : ∀ u, ∃ l r : R, l ≠ r ∧ fiber (axis u) = {l,r} := by
      intro u
      exact Finset.card_eq_two.mp (Finset.mem_filter.mp (hA (axisMem u))).2
    let first := fun a => Classical.choose (sides a)
    let second := fun a => Classical.choose (Classical.choose_spec (sides a))
    have pairSpec : ∀ a, first a ≠ second a ∧ fiber (axis a) = {first a,second a} :=
      fun a => Classical.choose_spec (Classical.choose_spec (sides a))
    let rPick : Fin (bound+1) → Bool → R := fun a u => if u then second a else first a
    let p : Fin (bound+1) → Bool → Fin rows := fun a u => (rPick a u).val
    have moving : ∀ a u, lo (p a u) ≠ hi (p a u) := fun a u => (rPick a u).property
    have onAxis : ∀ a u, label (rPick a u) = axis a := by
      intro a u
      apply (memFiber _ _).mp
      rw [(pairSpec a).2]
      cases u <;> simp [rPick]
    have geometry :
        let axisR := fun a => (⟨p a false, moving a false⟩ : R)
        (∀ a b, below (axisR a) (axisR b) → a = b) ∧
        (∀ a u, below ⟨p a u, moving a u⟩ (axisR a) ∧
          below (axisR a) ⟨p a u, moving a u⟩) ∧
        (∀ i a, below i (axisR a) → below (axisR a) i → ∃ u, p a u = i.val) := by
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro a b leq
        have he := (cmp _ _).mpr leq
        change label (rPick a false) ≤ label (rPick b false) at he
        rw [onAxis,onAxis] at he
        exact axisInj a b (anti _ (axisMem _) _ (axisMem _) he)
      · intro a u
        have h1 := onAxis a u
        have h2 := onAxis a false
        exact ⟨(cmp _ _).mp (le_of_eq (h1.trans h2.symm)),
          (cmp _ _).mp (le_of_eq (h2.trans h1.symm))⟩
      · intro i a hd hu
        have he := le_antisymm ((cmp _ _).mpr hd) ((cmp _ _).mpr hu)
        have hf : i ∈ fiber (axis a) := (memFiber _ _).mpr (he.trans (onAxis a false))
        rw [(pairSpec a).2] at hf
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        exact hf.elim (fun h => ⟨false,congrArg Subtype.val h.symm⟩)
          (fun h => ⟨true,congrArg Subtype.val h.symm⟩)
    let e : (Fin (bound+1) × Bool) ↪ Fin rows := {
      toFun := fun z => p z.1 z.2
      inj' := by
        rintro ⟨a,u⟩ ⟨b,v⟩ same
        have sameR : rPick a u = rPick b v := Subtype.ext same
        have sameAxis : a = b :=
          axisInj a b ((onAxis a u).symm.trans ((congrArg label sameR).trans (onAxis b v)))
        subst b
        have sameU : u = v := by
          cases u <;> cases v
          · rfl
          · exact ((pairSpec a).1 sameR).elim
          · exact ((pairSpec a).1 sameR.symm).elim
          · rfl
        exact congrArg (Prod.mk a) sameU
    }
    obtain ⟨base,hBase,witnesses⟩ := pcx523_antichain_cube family lo hi list covers
      endpoints injective surjective p moving laws geometry
    obtain ⟨σ,hσ⟩ := legalFamily base hBase
    apply cube
    refine ⟨σ,e, ?_⟩
    intro selected
    obtain ⟨f,hf,hoff,hon⟩ := witnesses selected
    refine ⟨pcx523_graph f,hf, ?_, ?_⟩
    · intro i hi' j
      rw [pcx523_mem_graph, hoff i (fun a u => hi' (a,u))]
      rw [hσ]
    · intro a u j
      rw [pcx523_mem_graph]
      change f (p a u) = j ↔ σ (p a (if selected a then !u else u)) = j
      rw [hon, hσ]
  let D := {X // X ∈ F}
  let perm : D → Equiv.Perm (Fin rows) := fun x => Classical.choose (legal x.val x.property)
  let f : D → Fin rows → Fin rows := fun x => perm x
  have fGraph : ∀ x : D, pcx523_graph (f x) = x.val :=
    fun x => pcx523_graph_of_legal (Classical.choose_spec (legal x.val x.property))
  have fMem : ∀ x, family (f x) := fun x => show pcx523_graph (f x) ∈ F from
    (fGraph x).symm ▸ x.property
  let flags := fun (x : D) (c : C) => f x (repr c).val = hi (repr c).val
  have isGood : ∀ x : D, good (fun r => f x r.val = hi r.val) :=
    fun x => ⟨f x, fMem x, fun _ => Iff.rfl⟩
  have downward : ∀ x c d, c ≤ d → flags x d → flags x c := by
    intro x c d hcd hd
    have htag : label (repr c) ≤ label (repr d) := by
      rw [reprLabel,reprLabel]
      exact hcd
    exact (cmp _ _).mp htag _ (isGood x) hd
  have reprFlag : ∀ x r, flags x (label r) ↔ f x r.val = hi r.val := by
    intro x r
    have h := reprLabel (label r)
    exact ⟨(cmp _ _).mp (le_of_eq h.symm) _ (isGood x),
      (cmp _ _).mp (le_of_eq h) _ (isGood x)⟩
  have flagsInj : Function.Injective flags := by
    intro x y he
    apply Subtype.ext
    have hf : f x = f y := by
      funext i
      have hx := endpoints (f x) (fMem x) i
      have hy := endpoints (f y) (fMem y) i
      by_cases h : lo i = hi i
      · exact (hx.elim (fun e => e.trans h) id).trans (hy.elim (fun e => e.trans h) id).symm
      · let r : R := ⟨i,h⟩
        have same := Iff.of_eq (congrFun he (label r))
        exact pcx523_eq_of_flags hx hy
          ((reprFlag x r).symm.trans (same.trans (reprFlag y r)))
    rw [← fGraph x,← fGraph y,hf]
  obtain ⟨lengths,hlen,hsum,hcount⟩ := pcx523_count_ideals light bound flags downward flagsInj width
  let heavies := (Finset.univ \ light).card
  obtain ⟨a,b,h,hs,hr,hc⟩ := pcx523_chains_bound lengths heavies
  refine ⟨a,b,h,hs.trans_eq hlen, ?_, ?_⟩
  · have hweights := pcx523_weight_budget label pairBound
    change 2*light.card+3*heavies ≤ Fintype.card R at hweights
    have hrows := Fintype.card_le_of_injective (Subtype.val : R → Fin rows) Subtype.val_injective
    rw [Fintype.card_fin] at hrows
    rw [hsum] at hr
    exact hr.trans (hweights.trans hrows)
  · have hm : threshold ≤ Fintype.card D := by simpa [D] using count
    exact hm.trans (hcount.trans hc)

private theorem pcx523_classical_bool_ite (b u : Bool) :
    @ite Bool (b = true) (Classical.propDecidable (b = true)) (!u) u =
      (if b then !u else u) :=
  congrArg (fun d => @ite Bool (b = true) d (!u) u) (Subsingleton.elim _ _)

private theorem pcx523_closure_congr {n : Nat} (d e : DecidableEq (Fin n × Fin n))
    (P : Finset (Fin n × Fin n)) (F : Finset (Finset (Fin n × Fin n))) :
    (letI := d
      ∀ X ∈ F, ∀ Y ∈ F,
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) ↔
    (letI := e
      ∀ X ∈ F, ∀ Y ∈ F,
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) := by
  have same : d = e := by
    funext a b
    exact Subsingleton.elim _ _
  subst e
  rfl

end PEqualNP.Outside.L_pcx_523_aux

theorem PEqualNP.Outside.L_pcx_523 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n t m : Nat,
  let V := Fin n
  let Cell := V × V
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
  let hasCube := fun (F : Finset (Finset Cell)) =>
    ∃ (σ : Equiv.Perm V) (a : (Fin (t+1) × Bool) ↪ V),
      ∀ b : Fin (t+1) → Bool, ∃ X ∈ F,
        (∀ i, (∀ z, a z ≠ i) → ∀ j, (i,j) ∈ X ↔ σ i = j) ∧
        ∀ h u j, (a (h,u),j) ∈ X ↔ σ (a (h, if b h then !u else u)) = j
  (∃ (P : Finset Cell) (F : Finset (Finset Cell)),
    F.Nonempty ∧ m ≤ F.card ∧ (∀ X ∈ F, legal X) ∧ ¬hasCube F ∧
    ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) ↔
    ∃ a b h : Nat, a+b ≤ t ∧ 2*a+4*b+3*h ≤ n ∧ m ≤ 2^(a+h)*3^b) := by
  classical
  dsimp only
  intro n t m
  simp only [PEqualNP.Outside.L_pcx_523_aux.pcx523_classical_bool_ite]
  have hc := PEqualNP.Outside.L_pcx_523_aux.pcx523_closure_congr
    (fun a b : Fin n × Fin n => Classical.propDecidable (a = b)) instDecidableEqProd
  constructor
  · rintro ⟨P,F,hne,hcard,hlegal,hcube,hclose⟩
    exact PEqualNP.Outside.L_pcx_523_aux.pcx523_upper n t m P F hne hcard hlegal hcube
      ((hc P F).mp hclose)
  · rintro ⟨a,b,h,hwidth,hrows,hcount⟩
    obtain ⟨P,F,hne,hcard,hlegal,hcube,hclose⟩ :=
      PEqualNP.Outside.L_pcx_523_aux.pcx523_lower n t m a b h ⟨hwidth,hrows,hcount⟩
    exact ⟨P,F,hne,hcard,hlegal,hcube,(hc P F).mpr hclose⟩
