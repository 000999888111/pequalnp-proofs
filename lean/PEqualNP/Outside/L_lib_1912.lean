import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1912

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

-- The wire evaluation helpers adapt L_lib_1573.lean at pin 9c7322bd345366631ed479102e0d3c0e0fbc0723.
private abbrev wireValue (C : Circuit) (x : List Bool) (w : Nat) := (C.wires x).getD w false

private def wireStep (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem wirePrefix (gs : List Gate) (w : List Bool) : w <+: gs.foldl wireStep w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => exact (List.prefix_append w _).trans (ih (wireStep w g))

private theorem wireLength (gs : List Gate) (w : List Bool) :
    (gs.foldl wireStep w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => simp [List.foldl_cons, ih, wireStep]; omega

private theorem wireGetPrefix {p q : List Bool} (h : p <+: q) (i : Nat) (hi : i < p.length) :
    q.getD i false = p.getD i false := by
  obtain ⟨r, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem gateIndex {C : Circuit} {j : Nat} (hj : j < C.size) :
    gateAt C j = C.gates[j]'hj := by
  change j < C.gates.length at hj
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

private theorem wireGate (C : Circuit) (x : List Bool) {N j : Nat} (hx : x.length = N)
    (hj : j < C.size) (hb : ReadsBack N C) :
    wireValue C x (N+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (wireValue C x)) := by
  change j < C.gates.length at hj
  let p := (C.gates.take j).foldl wireStep x
  have hp : p.length = N + j := by simp [p, wireLength, hx, Nat.min_eq_left (le_of_lt hj)]
  have he : C.wires x = (C.gates.drop (j+1)).foldl wireStep (wireStep p (gateAt C j)) := by
    change C.gates.foldl wireStep x = _
    conv_lhs => rw [show C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j+1) by simp]
    rw [List.foldl_append, List.foldl_cons, gateIndex hj]
  have hs : wireStep p (gateAt C j) <+: C.wires x := he ▸ wirePrefix _ _
  have hsp : p <+: C.wires x := (List.prefix_append p _).trans hs
  have hget : wireValue C x (N+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => p.getD i false) := by
    unfold wireValue
    rw [wireGetPrefix hs _ (by simp [wireStep, hp])]
    simp [wireStep, ← hp]
  rw [hget]
  congr 1
  exact List.map_congr_left fun i hi => (wireGetPrefix hsp i (hp ▸ hb j hj i hi)).symm

private def wireSupport (N : Nat) (C : Circuit) (w : Nat) : Finset (Fin N) :=
  Finset.univ.filter fun l => wireValue C (List.ofFn fun z : Fin N => decide (z = l)) w = true

private theorem wireSupport_mem (N : Nat) (C : Circuit) (w : Nat) (l : Fin N) :
    l ∈ wireSupport N C w ↔ wireValue C (List.ofFn fun z : Fin N => decide (z = l)) w = true := by
  simp [wireSupport]

private theorem support_bound {N : Nat} {C : Circuit} {level : Nat → Nat}
    (hb : ReadsBack N C) (ho : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (hi : ∀ w < N, level w = 0)
    (hl : ∀ j < C.size, ∀ w ∈ (gateAt C j).inputs, level w < level (N+j)) :
    ∀ w < N+C.size, (wireSupport N C w).card ≤ 2 ^ level w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hin : w < N
    · let v : Fin N := ⟨w, hin⟩
      have hsub : wireSupport N C w ⊆ {v} := by
        intro l hm
        have hv : wireValue C (List.ofFn (fun z : Fin N => decide (z = l))) w = decide (v = l) := by
          have hx : w < (List.ofFn (fun z : Fin N => decide (z = l))).length := by simpa using hin
          change (C.gates.foldl wireStep (List.ofFn (fun z : Fin N => decide (z = l)))).getD w false = _
          rw [wireGetPrefix (wirePrefix C.gates _) w hx]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, v]
        rw [wireSupport_mem, hv, decide_eq_true_eq] at hm
        simpa using hm.symm
      simpa [hi w hin] using Finset.card_le_card hsub
    · let j := w - N
      have hj : j < C.size := by dsimp [j]; omega
      have hwj : w = N+j := by dsimp [j]; omega
      have hgate : gateAt C j ∈ C.gates := by rw [gateIndex hj]; exact List.getElem_mem _
      obtain ⟨hop, hlen⟩ := ho _ hgate
      obtain ⟨a, b, hab⟩ : ∃ a b, (gateAt C j).inputs = [a, b] := by
        cases he : (gateAt C j).inputs with
        | nil => simp [he] at hlen
        | cons a t =>
          cases ht : t with
          | nil => simp [he, ht] at hlen
          | cons b u =>
            have hu : u = [] := List.length_eq_zero_iff.mp (by simpa [he, ht] using hlen)
            exact ⟨a, b, by simp [hu]⟩
      have ha : a ∈ (gateAt C j).inputs := by simp [hab]
      have hb' : b ∈ (gateAt C j).inputs := by simp [hab]
      have haw : a < w := by simpa only [hwj] using hb j hj a ha
      have hbw : b < w := by simpa only [hwj] using hb j hj b hb'
      have hal : level a < level w := by simpa only [hwj] using hl j hj a ha
      have hbl : level b < level w := by simpa only [hwj] using hl j hj b hb'
      have heq : wireSupport N C w = wireSupport N C a ∪ wireSupport N C b := by
        ext l
        simp only [Finset.mem_union, wireSupport_mem]
        conv_lhs => rw [hwj, wireGate C _ (by simp) hj hb, hop, hab]
        simp [GateOp.eval]
      rw [heq]
      have ha' := ih a haw (lt_trans haw hw)
      have hb'' := ih b hbw (lt_trans hbw hw)
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : level w ≠ 0)
      have hap : (2 : Nat)^level a ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
      have hbp : (2 : Nat)^level b ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
      calc
        _ ≤ (wireSupport N C a).card + (wireSupport N C b).card := Finset.card_union_le _ _
        _ ≤ 2^t + 2^t := Nat.add_le_add (ha'.trans hap) (hb''.trans hbp)
        _ = _ := by rw [ht, pow_succ]; omega

private def wordIndex {n : Nat} (i j : Fin n) : Fin (2*n) :=
  ⟨2*j.val + (if j = i then 1 else 0), by split <;> have := j.isLt <;> omega⟩

private theorem wordIndex_injective {n : Nat} (i : Fin n) : Function.Injective (wordIndex i) := by
  intro j k h
  have he := congrArg Fin.val h
  change 2*j.val + (if j = i then 1 else 0) = 2*k.val + (if k = i then 1 else 0) at he
  apply Fin.ext
  split at he <;> split at he <;> omega

private theorem words_card {n : Nat} (d : Bool → Fin n → Nat) (M : Bool → Fin n → Finset (Fin n))
    (C : Circuit) (hb : ReadsBack (2*n) C)
    (ho : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (level : Nat → Nat) (hi : ∀ w < 2*n, level w = 0)
    (hl : ∀ j < C.size, ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j))
    (hout : ∀ b i, ∃ w < 2*n+C.size, level w ≤ d b i ∧ ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun z : Fin (2*n) => decide (z = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))) :
    ∀ b i, (M b i).card ≤ 2 ^ d b i := by
  classical
  intro b i
  obtain ⟨w, hw, hd, he⟩ := hout b i
  have hsub : (M b i).image (wordIndex i) ⊆ wireSupport (2*n) C w := by
    intro l hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    rw [wireSupport_mem]
    unfold wireValue
    rw [he, decide_eq_true_eq]
    exact ⟨j, hj, rfl⟩
  calc
    (M b i).card = ((M b i).image (wordIndex i)).card :=
      (Finset.card_image_of_injective _ (wordIndex_injective i)).symm
    _ ≤ (wireSupport (2*n) C w).card := Finset.card_le_card hsub
    _ ≤ 2 ^ level w := support_bound hb ho hi hl w hw
    _ ≤ 2 ^ d b i := Nat.pow_le_pow_right (by decide) hd

private theorem fits_endpoints {n : Nat} (M : Bool → Fin n → Finset (Fin n))
    (hs : ∀ b i, i ∈ M b i) :
    (∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)) ↔
    (∀ i z, i ≠ z → z ∈ M false i ∨ i ∈ M true z) := by
  constructor
  · intro h i z hn
    obtain ⟨j, hrow, hcol, hj⟩ := h i z hn
    by_cases hji : j = i
    · exact Or.inr (hji ▸ hcol)
    · have hjz : j = z := by by_contra h; exact hji (hj.mpr h)
      exact Or.inl (hjz ▸ hrow)
  · intro h i z hn
    rcases h i z hn with hr | hc
    · exact ⟨z, hr, hs true z, by simp [Ne.symm hn]⟩
    · exact ⟨i, hs false i, hc, by simp [hn]⟩

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover (ReadsBack gateAt)

private def compileInput {N : Nat} (l : Fin N) : List Bool :=
  List.ofFn (fun z : Fin N => decide (z = l))

private def compileVal {N : Nat} (C : Circuit) (w : Nat) (l : Fin N) : Bool :=
  (C.wires (compileInput l)).getD w false

private def compileGood (N : Nat) (C : Circuit) (L : Nat → Nat) : Prop :=
  ReadsBack N C ∧
    (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
    (∀ w < N, L w = 0) ∧
    ∀ j < C.size, ∀ w ∈ (gateAt C j).inputs, L w < L (N + j)

private def compileExt (N : Nat) (C D : Circuit) (L K : Nat → Nat) : Prop :=
  C.size ≤ D.size ∧
    ∀ w < N + C.size, K w = L w ∧ ∀ l : Fin N, compileVal D w l = compileVal C w l

private def compileHas (N : Nat) (C : Circuit) (L : Nat → Nat) (d : Nat)
    (f : Fin N → Bool) : Prop :=
  ∃ w < N + C.size, L w ≤ d ∧ ∀ l, compileVal C w l = f l

private theorem compileExtTrans {N : Nat} {C D E : Circuit} {L K H : Nat → Nat}
    (hCD : compileExt N C D L K) (hDE : compileExt N D E K H) :
    compileExt N C E L H := by
  have hs := hCD.1
  refine ⟨hs.trans hDE.1, ?_⟩
  intro w hw
  obtain ⟨hl, hv⟩ := hCD.2 w hw
  obtain ⟨hl', hv'⟩ := hDE.2 w (by omega)
  exact ⟨hl'.trans hl, fun l => (hv' l).trans (hv l)⟩

private theorem compileExtHas {N d : Nat} {C D : Circuit} {L K : Nat → Nat}
    {f : Fin N → Bool} (h : compileExt N C D L K) (hf : compileHas N C L d f) :
    compileHas N D K d f := by
  obtain ⟨w, hw, hd, hv⟩ := hf
  have hs := h.1
  obtain ⟨hl, hv'⟩ := h.2 w hw
  exact ⟨w, by omega, by simpa only [hl] using hd, fun l => (hv' l).trans (hv l)⟩

-- Wire-list inductions adapted from the pinned L_clb_050.lean
-- (9c7322bd345366631ed479102e0d3c0e0fbc0723).
private theorem compileWiresLength (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  unfold Circuit.wires Circuit.size
  induction C.gates generalizing x with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem compileWiresPrefix (C : Circuit) (x : List Bool) (w : Nat)
    (hw : w < x.length) : (C.wires x).getD w false = x.getD w false := by
  unfold Circuit.wires
  induction C.gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by simp only [List.length_append, List.length_singleton]; omega)]
    exact List.getD_append _ _ _ _ hw

private theorem compileInputVal {N : Nat} (C : Circuit) (p l : Fin N) :
    compileVal C p.val l = decide (p = l) := by
  unfold compileVal
  have hp : p.val < (compileInput l).length := by simpa [compileInput] using p.isLt
  rw [compileWiresPrefix C _ _ hp, List.getD_eq_getElem _ _ hp]
  simp [compileInput]

private theorem compileAppendOr {N : Nat} {C : Circuit} {L : Nat → Nat}
    (hgood : compileGood N C L) {a b : Nat} (ha : a < N + C.size) (hb : b < N + C.size) :
    ∃ D K, compileGood N D K ∧ compileExt N C D L K ∧
      compileHas N D K (max (L a) (L b) + 1) (fun l => compileVal C a l || compileVal C b l) := by
  obtain ⟨hback, hgate, hzero, hlevel⟩ := hgood
  let k := N + C.size
  let g : Gate := ⟨GateOp.or, [a, b]⟩
  let D : Circuit := ⟨C.gates ++ [g], C.output⟩
  let K : Nat → Nat := fun w => if w = k then max (L a) (L b) + 1 else L w
  have hsize : D.size = C.size + 1 := by simp [D, Circuit.size]
  have hkeep (w : Nat) (hw : w < k) : K w = L w :=
    if_neg (Nat.ne_of_lt hw)
  have hnew : K k = max (L a) (L b) + 1 := if_pos rfl
  have holdGate (j : Nat) (hj : j < C.size) : gateAt D j = gateAt C j := by
    change (C.gates ++ [g]).getD j _ = C.gates.getD j _
    exact List.getD_append _ _ _ _ hj
  have hnewGate : gateAt D C.size = g := by
    change (C.gates ++ [g]).getD C.gates.length _ = g
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp
  have horInputs (w : Nat) (hw : w ∈ g.inputs) : w = a ∨ w = b := by
    simpa [g] using hw
  have hread (w : Nat) (hw : w ∈ g.inputs) : w < k := by
    rcases horInputs w hw with rfl | rfl
    · exact ha
    · exact hb
  have hwires (l : Fin N) : D.wires (compileInput l) = C.wires (compileInput l) ++
      [compileVal C a l || compileVal C b l] := by
    simp [D, g, compileVal, Circuit.wires, List.foldl_append, GateOp.eval]
  have hlen (l : Fin N) : (C.wires (compileInput l)).length = k := by
    simp [compileWiresLength, compileInput, k]
  refine ⟨D, K, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj w hw
      change j < D.size at hj
      by_cases h : j < C.size
      · rw [holdGate j h] at hw
        exact hback j h w hw
      · have he : j = C.size := by omega
        subst j
        rw [hnewGate] at hw
        exact hread w hw
    · intro z hz
      change z ∈ C.gates ++ [g] at hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hgate z hz
      · rw [List.mem_singleton.mp hz]
        exact ⟨rfl, rfl⟩
    · intro w hw
      rw [hkeep w (by dsimp [k]; omega)]
      exact hzero w hw
    · intro j hj w hw
      by_cases h : j < C.size
      · rw [holdGate j h] at hw
        have hlt : w < N + j := hback j h w hw
        rw [hkeep w (by dsimp [k]; omega), hkeep (N + j) (by dsimp [k]; omega)]
        exact hlevel j h w hw
      · have he : j = C.size := by omega
        subst j
        rw [hnewGate] at hw
        change K w < K k
        rw [hkeep w (hread w hw), hnew]
        have hmax : L w ≤ max (L a) (L b) := by
          rcases horInputs w hw with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        omega
  · refine ⟨by omega, fun w hw => ⟨hkeep w hw, ?_⟩⟩
    intro l
    unfold compileVal
    rw [hwires l, List.getD_append _ _ _ _ (by rw [hlen l]; exact hw)]
  · refine ⟨k, by dsimp [k]; omega, hnew.le, ?_⟩
    intro l
    unfold compileVal
    rw [hwires l, List.getD_append_right _ _ _ _ (hlen l).le]
    simp [hlen l, compileVal]

-- Split only when the word does not already fit at the preceding depth.
private theorem compileList {N : Nat} {α : Type} (f : α → Fin N) (d : Nat)
    (C : Circuit) (L : Nat → Nat) (hg : compileGood N C L)
    (xs : List α) (hx : 0 < xs.length) (hb : xs.length ≤ 2 ^ d) :
    ∃ D K, compileGood N D K ∧ compileExt N C D L K ∧
      compileHas N D K d (fun l => xs.any (fun a => decide (f a = l))) := by
  induction d generalizing C L xs with
  | zero =>
    cases xs with
    | nil => simp at hx
    | cons a as =>
      simp only [List.length_cons, pow_zero] at hb
      have he : as.length = 0 := by omega
      have he' : as = [] := by simpa using he
      subst as
      refine ⟨C, L, hg, ⟨le_rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩, (f a).val, ?_, ?_, ?_⟩
      · have ha := (f a).isLt
        omega
      · exact (hg.2.2.1 _ (f a).isLt).le
      · intro l
        simpa only [List.any_cons, List.any_nil, Bool.or_false] using compileInputVal C (f a) l
  | succ d ih =>
    by_cases hs : xs.length ≤ 2 ^ d
    · obtain ⟨D, K, hg', he, w, hw, hl, hv⟩ := ih C L hg xs hx hs
      exact ⟨D, K, hg', he, w, hw, by omega, hv⟩
    · have hpow : xs.length ≤ 2 ^ d * 2 := by simpa only [pow_succ] using hb
      have hp : 0 < (2 : Nat) ^ d := by positivity
      obtain ⟨D, K, hgD, heCD, hleft⟩ := ih C L hg (xs.take (2 ^ d))
        (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
      obtain ⟨E, H, hgE, heDE, b, hb, hbl, hbv⟩ := ih D K hgD (xs.drop (2 ^ d))
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      obtain ⟨a, ha, hal, hav⟩ := compileExtHas heDE hleft
      obtain ⟨F, Q, hgF, heEF, w, hw, hwl, hwv⟩ := compileAppendOr hgE ha hb
      have hmax : max (H a) (H b) ≤ d := max_le hal hbl
      refine ⟨F, Q, hgF, compileExtTrans (compileExtTrans heCD heDE) heEF,
        w, hw, by omega, ?_⟩
      intro l
      rw [hwv l]
      change (compileVal E a l || compileVal E b l) = xs.any (fun x => decide (f x = l))
      rw [hav l, hbv l]
      dsimp only
      rw [← List.any_append, List.take_append_drop]

private def compileLeaf {n : Nat} (i j : Fin n) : Fin (2 * n) :=
  ⟨2 * j.val + (if j = i then 1 else 0), by
    have hj := j.isLt
    split <;> omega⟩

theorem compile_words {n : Nat} (d : Bool → Fin n → Nat) (M : Bool → Fin n → Finset (Fin n))
    (hne : ∀ b i, (M b i).Nonempty) (hc : ∀ b i, (M b i).card ≤ 2 ^ d b i) :
    ∃ C : Circuit, ReadsBack (2*n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
        (∀ j < C.size, ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j)) ∧
        ∀ b i, ∃ w < 2*n+C.size, level w ≤ d b i ∧ ∀ l : Fin (2*n),
          (C.wires (List.ofFn (fun z : Fin (2*n) => decide (z = l)))).getD w false =
            decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0)) := by
  classical
  have build (s : Finset (Bool × Fin n)) : ∃ C L, compileGood (2*n) C L ∧
      ∀ p ∈ s, compileHas (2*n) C L (d p.1 p.2)
        (fun l => (M p.1 p.2).toList.any (fun j => decide (compileLeaf p.2 j = l))) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⟨[], 0⟩, fun _ => 0, ?_, by simp⟩
      simp [compileGood, ReadsBack, Circuit.size]
    | @insert p s hp ih =>
      obtain ⟨C, L, hg, hh⟩ := ih
      have hlen : 0 < (M p.1 p.2).toList.length := by
        simpa only [Finset.length_toList] using (hne p.1 p.2).card_pos
      have hbound : (M p.1 p.2).toList.length ≤ 2 ^ d p.1 p.2 := by
        simpa only [Finset.length_toList] using hc p.1 p.2
      obtain ⟨D, K, hg', he, hi⟩ := compileList (compileLeaf p.2) _ C L hg _ hlen hbound
      refine ⟨D, K, hg', ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hi
      · exact compileExtHas he (hh q hq)
  obtain ⟨C, L, ⟨hr, ho, hz, hl⟩, hh⟩ := build Finset.univ
  refine ⟨C, hr, ho, L, hz, hl, ?_⟩
  intro b i
  obtain ⟨w, hw, hd, hv⟩ := hh (b, i) (Finset.mem_univ _)
  refine ⟨w, hw, hd, ?_⟩
  intro l
  change compileVal C w l = _
  rw [hv l]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Finset.mem_toList, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨j, hj, (congrArg Fin.val he).symm⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨j, hj, Fin.ext he.symm⟩

private def slotFree {n : Nat} (F : Bool → Fin n → Finset (Fin n))
    (I J : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (I ×ˢ J).filter (fun p => p.1 ≠ p.2 ∧ p.2 ∉ F false p.1 ∧ p.1 ∉ F true p.2)

private theorem mem_slotFree {n : Nat} {F : Bool → Fin n → Finset (Fin n)}
    {I J : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ slotFree F I J ↔
      p.1 ∈ I ∧ p.2 ∈ J ∧ p.1 ≠ p.2 ∧ p.2 ∉ F false p.1 ∧ p.1 ∉ F true p.2 := by
  simp only [slotFree, Finset.mem_filter, Finset.mem_product, and_assoc]

private def slotFibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (T : α → Finset β) : Finset (α × β) :=
  s.biUnion fun i => ({i} : Finset α) ×ˢ T i

private theorem mem_slotFibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {T : α → Finset β} {p : α × β} :
    p ∈ slotFibers s T ↔ p.1 ∈ s ∧ p.2 ∈ T p.1 := by
  simp only [slotFibers, Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, he, hj⟩
    exact ⟨by simpa only [he] using hi, by simpa only [he] using hj⟩
  · rintro ⟨hi, hj⟩
    exact ⟨p.1, hi, rfl, hj⟩

private theorem card_slotFibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (T : α → Finset β) :
    (slotFibers s T).card = s.sum (fun i => (T i).card) := by
  have hd : (s : Set α).PairwiseDisjoint (fun i => ({i} : Finset α) ×ˢ T i) := by
    intro i _ j _ hne
    change Disjoint (({i} : Finset α) ×ˢ T i) (({j} : Finset α) ×ˢ T j)
    rw [Finset.disjoint_left]
    intro p hi hj
    exact hne ((Finset.mem_singleton.mp (Finset.mem_product.mp hi).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hj).1))
  unfold slotFibers
  rw [Finset.card_biUnion hd]
  simp only [Finset.card_product, Finset.card_singleton, one_mul]

private noncomputable def slotFill {α β : Type*} [Fintype α]
    {D : Finset (α × α)} (f : D → β) (cell : α → α × α) (tag : Nat → β)
    (c : Nat) : Finset α := by
  classical
  exact Finset.univ.filter fun z => ∃ p : D, p.val = cell z ∧ ∃ q < c, f p = tag q

private theorem mem_slotFill {α β : Type*} [Fintype α]
    {D : Finset (α × α)} {f : D → β} {cell : α → α × α} {tag : Nat → β}
    {c : Nat} {z : α} :
    z ∈ slotFill f cell tag c ↔ ∃ p : D, p.val = cell z ∧ ∃ q < c, f p = tag q := by
  simp [slotFill]

private theorem card_slotFill {α β : Type*} [Fintype α]
    {D : Finset (α × α)} {f : D → β} {cell : α → α × α} {tag : Nat → β}
    {c : Nat} (hf : Function.Injective f) (hcell : Function.Injective cell) :
    (slotFill f cell tag c).card ≤ c := by
  classical
  let A := slotFill f cell tag c
  have hm (z : A) : ∃ q : Nat, q < c ∧ ∃ p : D, p.val = cell z.val ∧ f p = tag q := by
    obtain ⟨p, hp, q, hq, he⟩ := mem_slotFill.mp z.property
    exact ⟨q, hq, p, hp, he⟩
  choose q hq using hm
  let g (z : A) : ↥(Finset.range c) := ⟨q z, Finset.mem_range.mpr (hq z).1⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have he : q x = q y := congrArg Subtype.val hxy
    obtain ⟨p, hp, hfp⟩ := (hq x).2
    obtain ⟨p', hp', hfp'⟩ := (hq y).2
    have hpp : p = p' := hf (by rw [hfp, hfp', he])
    exact Subtype.ext (hcell (hp.symm.trans ((congrArg Subtype.val hpp).trans hp')))
  calc
    A.card ≤ (Finset.range c).card := Finset.card_le_card_of_injective hg
    _ = c := Finset.card_range c

/-- The uncovered, off-diagonal cells can each use a row or a column slot
precisely when every rectangle fits within the two banks' combined capacity. -/
theorem slot_equiv {n : Nat} (F : Bool → Fin n → Finset (Fin n))
    (k : Bool → Fin n → Nat) (hF : ∀ b i, i ∉ F b i) :
    (∃ M : Bool → Fin n → Finset (Fin n),
      (∀ b i, i ∈ M b i ∧ F b i ⊆ M b i) ∧
      (∀ i z, i ≠ z → z ∈ M false i ∨ i ∈ M true z) ∧
      (∀ b i, (M b i).card ≤ k b i + 1)) ↔
    ∀ I J : Finset (Fin n),
      I.sum (fun i => (F false i).card) + J.sum (fun j => (F true j).card) +
        ((I.product J).filter (fun ij => ij.1 ≠ ij.2 ∧
          ij.2 ∉ F false ij.1 ∧ ij.1 ∉ F true ij.2)).card ≤ I.sum (k false) + J.sum (k true) := by
  classical
  change _ ↔ ∀ I J : Finset (Fin n),
    I.sum (fun i => (F false i).card) + J.sum (fun j => (F true j).card) +
      (slotFree F I J).card ≤ I.sum (k false) + J.sum (k true)
  constructor
  · rintro ⟨M, hM, hcover, hbound⟩ I J
    let extra (b : Bool) (i : Fin n) := (M b i).erase i \ F b i
    have hbase (b : Bool) (i : Fin n) : F b i ⊆ (M b i).erase i := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun h => hF b i (h ▸ hz), (hM b i).2 hz⟩
    have hcost (b : Bool) (i : Fin n) : (F b i).card + (extra b i).card ≤ k b i := by
      have hs := Finset.card_le_card (hbase b i)
      have he := Finset.card_erase_of_mem (hM b i).1
      have hb := hbound b i
      have hx : (extra b i).card = ((M b i).erase i).card - (F b i).card :=
        Finset.card_sdiff_of_subset (hbase b i)
      omega
    have hsum (b : Bool) (T : Finset (Fin n)) :
        T.sum (fun i => (F b i).card) + T.sum (fun i => (extra b i).card) ≤ T.sum (k b) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hcost b i
    let R := (slotFibers I (extra false)).disjSum (slotFibers J (extra true))
    let assign (p : Fin n × Fin n) : Sum (Fin n × Fin n) (Fin n × Fin n) :=
      if p.2 ∈ M false p.1 then Sum.inl p else Sum.inr p.swap
    have hfree : (slotFree F I J).card ≤ R.card := by
      apply Finset.card_le_card_of_injOn assign
      · intro p hp
        change p ∈ slotFree F I J at hp
        obtain ⟨hi, hj, hd, hr, hc⟩ := mem_slotFree.mp hp
        change assign p ∈ R
        by_cases hm : p.2 ∈ M false p.1
        · simp only [assign, if_pos hm]
          exact Finset.inl_mem_disjSum.mpr (mem_slotFibers.mpr ⟨hi,
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hd, hm⟩, hr⟩⟩)
        · have hn := (hcover p.1 p.2 hd).resolve_left hm
          simp only [assign, if_neg hm]
          exact Finset.inr_mem_disjSum.mpr (mem_slotFibers.mpr ⟨hj,
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hd, hn⟩, hc⟩⟩)
      · intro p _ q _ he
        dsimp only [assign] at he
        split_ifs at he
        · exact Sum.inl.inj he
        · exact Prod.swap_injective (Sum.inr.inj he)
    simp only [R, Finset.card_disjSum, card_slotFibers] at hfree
    have hr := hsum false I
    have hc := hsum true J
    omega
  · intro h
    have hcap (b : Bool) (i : Fin n) : (F b i).card ≤ k b i := by
      cases b with
      | false => simpa [slotFree] using h {i} ∅
      | true => simpa [slotFree] using h ∅ {i}
    let r (b : Bool) (i : Fin n) := k b i - (F b i).card
    have hcost (b : Bool) (i : Fin n) : (F b i).card + r b i = k b i := by
      change (F b i).card + (k b i - (F b i).card) = k b i
      have hi := hcap b i
      omega
    have hsum (b : Bool) (T : Finset (Fin n)) :
        T.sum (k b) = T.sum (fun i => (F b i).card) + T.sum (r b) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (hcost b i).symm
    have hrect (I J : Finset (Fin n)) : (slotFree F I J).card ≤ I.sum (r false) + J.sum (r true) := by
      have hIJ := h I J
      rw [hsum false I, hsum true J] at hIJ
      omega
    let D := slotFree F Finset.univ Finset.univ
    let N (p : D) : Finset (Sum (Fin n × Nat) (Fin n × Nat)) :=
      (slotFibers {p.val.1} (fun i => Finset.range (r false i))).disjSum
        (slotFibers {p.val.2} (fun j => Finset.range (r true j)))
    have hall (s : Finset D) : s.card ≤ (s.biUnion N).card := by
      let I := s.image fun p => p.val.1
      let J := s.image fun p => p.val.2
      have hsub : s.image (fun p => p.val) ⊆ slotFree F I J := by
        intro ij hij
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hij
        obtain ⟨_, _, hd, hr, hc⟩ := mem_slotFree.mp p.property
        exact mem_slotFree.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp, hd, hr, hc⟩
      let R := (slotFibers I (fun i => Finset.range (r false i))).disjSum
        (slotFibers J (fun j => Finset.range (r true j)))
      have hslots : R ⊆ s.biUnion N := by
        intro x hx
        cases x with
        | inl a =>
          obtain ⟨ha, hq⟩ := mem_slotFibers.mp (Finset.inl_mem_disjSum.mp hx)
          obtain ⟨p, hp, he⟩ := Finset.mem_image.mp ha
          exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.inl_mem_disjSum.mpr
            (mem_slotFibers.mpr ⟨Finset.mem_singleton.mpr he.symm, hq⟩)⟩
        | inr a =>
          obtain ⟨ha, hq⟩ := mem_slotFibers.mp (Finset.inr_mem_disjSum.mp hx)
          obtain ⟨p, hp, he⟩ := Finset.mem_image.mp ha
          exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.inr_mem_disjSum.mpr
            (mem_slotFibers.mpr ⟨Finset.mem_singleton.mpr he.symm, hq⟩)⟩
      calc
        s.card = (s.image (fun p => p.val)).card :=
          (Finset.card_image_of_injective s Subtype.val_injective).symm
        _ ≤ (slotFree F I J).card := Finset.card_le_card hsub
        _ ≤ I.sum (r false) + J.sum (r true) := hrect I J
        _ = R.card := by simp only [R, Finset.card_disjSum, card_slotFibers, Finset.card_range]
        _ ≤ (s.biUnion N).card := Finset.card_le_card hslots
    obtain ⟨f, hf, hmatch⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    let A (b : Bool) (i : Fin n) : Finset (Fin n) := match b with
      | false => slotFill f (Prod.mk i) (fun q => Sum.inl (i, q)) (r false i)
      | true => slotFill f (fun z => (z, i)) (fun q => Sum.inr (i, q)) (r true i)
    have hA (b : Bool) (i : Fin n) : (A b i).card ≤ r b i := by
      cases b with
      | false => exact card_slotFill hf (Prod.mk_right_injective i)
      | true => exact card_slotFill hf (Prod.mk_left_injective i)
    refine ⟨fun b i => insert i (F b i ∪ A b i), ?_, ?_, ?_⟩
    · intro b i
      exact ⟨Finset.mem_insert_self _ _, fun _ hz => Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)⟩
    · intro i z hiz
      by_cases hr : z ∈ F false i
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hr))
      by_cases hc : i ∈ F true z
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_left _ hc))
      let p : D := ⟨(i, z), mem_slotFree.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hiz, hr, hc⟩⟩
      have hm := hmatch p
      cases he : f p with
      | inl a =>
        rw [he] at hm
        obtain ⟨ha, hq⟩ := mem_slotFibers.mp (Finset.inl_mem_disjSum.mp hm)
        have hi : a.1 = i := Finset.mem_singleton.mp ha
        have hq' : a.2 < r false i := by simpa only [hi] using Finset.mem_range.mp hq
        have he' : f p = Sum.inl (i, a.2) := he.trans (congrArg Sum.inl (Prod.ext hi rfl))
        have hAz : z ∈ A false i := mem_slotFill.mpr ⟨p, rfl, a.2, hq', he'⟩
        exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ hAz))
      | inr a =>
        rw [he] at hm
        obtain ⟨ha, hq⟩ := mem_slotFibers.mp (Finset.inr_mem_disjSum.mp hm)
        have hi : a.1 = z := Finset.mem_singleton.mp ha
        have hq' : a.2 < r true z := by simpa only [hi] using Finset.mem_range.mp hq
        have he' : f p = Sum.inr (z, a.2) := he.trans (congrArg Sum.inr (Prod.ext hi rfl))
        have hAi : i ∈ A true z := mem_slotFill.mpr ⟨p, rfl, a.2, hq', he'⟩
        exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_right _ hAi))
    · intro b i
      calc
        (insert i (F b i ∪ A b i)).card ≤ (F b i ∪ A b i).card + 1 := Finset.card_insert_le _ _
        _ ≤ (F b i).card + (A b i).card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (F b i).card + r b i + 1 := Nat.add_le_add_right (Nat.add_le_add_left (hA b i) _) _
        _ = k b i + 1 := congrArg (· + 1) (hcost b i)

end PEqualNP.Outside.L_lib_1912

theorem PEqualNP.Outside.L_lib_1912 :
    ∀ n : Nat, 1 ≤ n →
      let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
        ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
      let supplies := fun (D : Bool → Fin n → Nat) (M : Bool → Fin n → Finset (Fin n)) =>
        ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
          (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
          ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
            (∀ j < C.size, ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs,
              level w < level (2*n+j)) ∧
            ∀ b i, ∃ w < 2*n+C.size, level w ≤ D b i ∧ ∀ l : Fin (2*n),
              (C.wires (List.ofFn (fun z : Fin (2*n) => decide (z = l)))).getD w false =
                decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
      ∀ (P : Bool → Fin n → Finset (Fin n)) (d : Bool → Fin n → Nat),
        let F := fun b i => (P b i).erase i
        (∃ M : Bool → Fin n → Finset (Fin n), (∀ b i, i ∈ M b i ∧ F b i ⊆ M b i) ∧
          fits M ∧ supplies d M) ↔
        ∀ I J : Finset (Fin n),
          I.sum (fun i => (F false i).card) + J.sum (fun j => (F true j).card) +
            ((I.product J).filter (fun ij => ij.1 ≠ ij.2 ∧
              ij.2 ∉ F false ij.1 ∧ ij.1 ∉ F true ij.2)).card ≤
          I.sum (fun i => 2^(d false i)-1) + J.sum (fun j => 2^(d true j)-1) := by
  intro n _
  dsimp only
  intro P d
  let F : Bool → Fin n → Finset (Fin n) := fun b i => (P b i).erase i
  let k : Bool → Fin n → Nat := fun b i => 2 ^ d b i - 1
  have hk : ∀ b i, k b i + 1 = 2 ^ d b i := by
    intro b i
    dsimp [k]
    have hp : 0 < (2 : Nat) ^ d b i := pow_pos (by decide) _
    omega
  have hF : ∀ b i, i ∉ F b i := by simp [F]
  constructor
  · rintro ⟨M, hM, hf, C, hb, ho, level, hi, hl, hout⟩
    apply (PEqualNP.Outside.L_lib_1912.slot_equiv F k hF).mp
    refine ⟨M, hM, (PEqualNP.Outside.L_lib_1912.fits_endpoints M fun b i => (hM b i).1).mp hf, ?_⟩
    intro b i
    rw [hk]
    exact PEqualNP.Outside.L_lib_1912.words_card d M C hb ho level hi hl hout b i
  · intro h
    obtain ⟨M, hM, he, hc⟩ := (PEqualNP.Outside.L_lib_1912.slot_equiv F k hF).mpr h
    have hd : ∀ b i, i ∈ M b i := fun b i => (hM b i).1
    refine ⟨M, hM, (PEqualNP.Outside.L_lib_1912.fits_endpoints M hd).mpr he, ?_⟩
    exact PEqualNP.Outside.L_lib_1912.compile_words d M (fun b i => ⟨i, hd b i⟩)
      (fun b i => hk b i ▸ hc b i)
