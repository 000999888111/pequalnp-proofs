import PEqualNP.Defs
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.Outside.L_lib_7452

open PEqualNP.UniformTemplate

private def tuple {n : ℕ} (x y z : Fin n) : ℕ :=
  x.val + n * (y.val + n * z.val)

private lemma tuple_lt {n : ℕ} (x y z : Fin n) : tuple x y z < n ^ 3 := by
  have h₁ : y.val + n * z.val < n * n := by
    calc
      y.val + n * z.val < n + n * z.val := Nat.add_lt_add_right y.isLt _
      _ = n * (z.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ n * n := Nat.mul_le_mul_left _ z.isLt
  calc
    tuple x y z < n + n * (y.val + n * z.val) := Nat.add_lt_add_right x.isLt _
    _ = n * (y.val + n * z.val + 1) := by
      rw [Nat.mul_add n (y.val + n * z.val) 1, Nat.mul_one, Nat.add_comm n]
    _ ≤ n * (n * n) := Nat.mul_le_mul_left _ h₁
    _ = n ^ 3 := by rw [pow_succ, pow_succ, pow_one, Nat.mul_assoc]

private lemma tuple_exists {n t : ℕ} (hn : 0 < n) (ht : t < n ^ 3) :
    ∃ x y z : Fin n, t = tuple x y z := by
  have hz : t / n / n < n := by
    apply (Nat.div_lt_iff_lt_mul hn).2
    apply (Nat.div_lt_iff_lt_mul hn).2
    simpa only [pow_succ n 2, pow_two n] using ht
  refine ⟨⟨t % n, Nat.mod_lt _ hn⟩, ⟨(t / n) % n, Nat.mod_lt _ hn⟩,
    ⟨t / n / n, hz⟩, ?_⟩
  exact (Nat.mod_add_div t n).symm.trans
    (congrArg (fun q => t % n + n * q) (Nat.mod_add_div (t / n) n).symm)

private lemma tuple_div {n : ℕ} (x y z : Fin n) :
    tuple x y z / n = y.val + n * z.val := by
  rw [tuple, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.isLt), Nat.div_eq_of_lt x.isLt,
    Nat.zero_add]

private lemma dig_first {n : ℕ} (x y z : Fin n) : dig n (tuple x y z) 1 = x.val := by
  simp only [dig, Nat.sub_self, pow_zero, Nat.div_one, tuple, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt x.isLt]

private lemma dig_second {n : ℕ} (x y z : Fin n) : dig n (tuple x y z) 2 = y.val := by
  change (tuple x y z / (n ^ 1)) % n = y.val
  rw [pow_one, tuple_div, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]

private lemma dig_third {n : ℕ} (x y z : Fin n) : dig n (tuple x y z) 3 = z.val := by
  change (tuple x y z / (n ^ 2)) % n = z.val
  rw [pow_two, ← Nat.div_div_eq_div_mul, tuple_div,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt y.isLt), Nat.div_eq_of_lt y.isLt,
    Nat.zero_add, Nat.mod_eq_of_lt z.isLt]

private lemma set_first {n : ℕ} (x y z v : Fin n) :
    setDig n (tuple x y z) 1 v.val = tuple v y z := by
  rw [setDig, dig_first]
  simp only [Nat.sub_self, pow_zero, Nat.mul_one, tuple]
  omega

private lemma set_second {n : ℕ} (x y z v : Fin n) :
    setDig n (tuple x y z) 2 v.val = tuple x v z := by
  rw [setDig, dig_second]
  change tuple x y z - y.val * n ^ 1 + v.val * n ^ 1 = tuple x v z
  simp only [pow_one, tuple, Nat.mul_add, Nat.mul_comm _ n]
  omega

private lemma set_third {n : ℕ} (x y z v : Fin n) :
    setDig n (tuple x y z) 3 v.val = tuple x y v := by
  rw [setDig, dig_third]
  change tuple x y z - z.val * n ^ 2 + v.val * n ^ 2 = tuple x y v
  simp only [pow_two, tuple, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm _ (n * n)]
  omega

private lemma fold_bits (p : ℕ → Bool) (xs : List ℕ) (acc t : ℕ) :
    ((xs.foldl (fun acc i => if p i then acc ||| (1 <<< i) else acc) acc).testBit t = true)
      ↔ acc.testBit t = true ∨ (t ∈ xs ∧ p t = true) := by
  induction xs generalizing acc with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    have hpow : (1 <<< i).testBit t = true ↔ t = i := by
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
    by_cases hp : p i = true
    · simp only [hp, if_true, Nat.testBit_or, Bool.or_eq_true, hpow]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl rfl, hp⟩
        · exact Or.inr ⟨Or.inr h.1, h.2⟩
      · rintro (h | ⟨h | h, hpt⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨h, hpt⟩
    · simp only [hp, if_false]
      constructor
      · rintro (h | ⟨h, hpt⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h, hpt⟩
      · rintro (h | ⟨h | h, hpt⟩)
        · exact Or.inl h
        · subst t
          exact False.elim (hp hpt)
        · exact Or.inr ⟨h, hpt⟩

private lemma mask_bits (N : ℕ) (p : ℕ → Bool) (t : ℕ) :
    (maskOf N p).testBit t = true ↔ t < N ∧ p t = true := by
  simp only [maskOf, fold_bits, Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]

private lemma full_bits (N t : ℕ) :
    (2 ^ N - 1).testBit t = true ↔ t < N := by
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private abbrev Rel (n : ℕ) := Fin n → Fin n → Fin n → Prop

private def emptyRel (n : ℕ) : Rel n := fun _ _ _ => False

private def readRel {n : ℕ} (s : List (Rel n)) (i : ℕ) : Rel n :=
  s.getD (i - 1) (emptyRel n)

/-- The three coordinates describe every in-range bit, and the other bits vanish. -/
private structure Tracks (n w : ℕ) (p : Rel n) : Prop where
  inside : ∀ x y z, w.testBit (tuple x y z) = true ↔ p x y z
  outside : ∀ t, n ^ 3 ≤ t → w.testBit t = false

private lemma zero_tracks (n : ℕ) : Tracks n 0 (emptyRel n) := by
  constructor <;> simp [emptyRel]

private lemma mask_tracks {n : ℕ} (b : ℕ → Bool) (p : Rel n)
    (h : ∀ x y z, b (tuple x y z) = true ↔ p x y z) :
    Tracks n (maskOf (n ^ 3) b) p := by
  constructor
  · intro x y z
    rw [mask_bits, and_iff_right (tuple_lt x y z), h]
  · intro t ht
    apply Bool.eq_false_iff.mpr
    intro hb
    exact (Nat.not_lt_of_ge ht) ((mask_bits _ _ _).1 hb).1

private lemma getD_tracks {n : ℕ} {s : List ℕ} {p : List (Rel n)}
    (h : List.Forall₂ (Tracks n) s p) (i : ℕ) :
    Tracks n (s.getD i 0) (p.getD i (emptyRel n)) := by
  induction h generalizing i with
  | nil => exact zero_tracks n
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ i => exact ih i

private def picked {n : ℕ} (a : ℕ) (x y z : Fin n) : Fin n :=
  if a = 1 then x else if a = 2 then y else z

private def propEx {n : ℕ} (a : ℕ) (p : Rel n) : Rel n :=
  if a = 1 then fun _ y z => ∃ v, p v y z
  else if a = 2 then fun x _ z => ∃ v, p x v z
  else fun x y _ => ∃ v, p x y v

private lemma picked_one {n : ℕ} (x y z : Fin n) : picked 1 x y z = x := rfl

private lemma picked_two {n : ℕ} (x y z : Fin n) : picked 2 x y z = y := rfl

private lemma picked_three {n : ℕ} (x y z : Fin n) : picked 3 x y z = z := rfl

private lemma ex_one {n : ℕ} (p : Rel n) : propEx 1 p = (fun _ y z => ∃ v, p v y z) := rfl

private lemma ex_two {n : ℕ} (p : Rel n) : propEx 2 p = (fun x _ z => ∃ v, p x v z) := rfl

private lemma ex_three {n : ℕ} (p : Rel n) : propEx 3 p = (fun x y _ => ∃ v, p x y v) := rfl

private def propRule {n : ℕ} (m : ℕ) (prv cur : List (Rel n)) : Rule → Rel n
  | .E a b => fun x y z => adj m (picked a x y z).val (picked b x y z).val = true
  | .eq a b => fun x y z => picked a x y z = picked b x y z
  | .lt a b => fun x y z => picked a x y z < picked b x y z
  | .and i k => fun x y z => readRel cur i x y z ∧ readRel cur k x y z
  | .or i k => fun x y z => readRel cur i x y z ∨ readRel cur k x y z
  | .not i => fun x y z => ¬readRel cur i x y z
  | .ex a i => propEx a (readRel cur i)
  | .prev i => readRel prv i

private def pushProp {n : ℕ} (m : ℕ) (prv cur : List (Rel n)) (rl : Rule) :
    List (Rel n) :=
  cur ++ [propRule m prv cur rl]

private def propRound {n : ℕ} (m : ℕ) (rs : List Rule) (prv : List (Rel n)) :
    List (Rel n) :=
  rs.foldl (pushProp m prv) []

private def variableOK (a : ℕ) : Prop := a = 1 ∨ a = 2 ∨ a = 3

private def ruleOK : Rule → Prop
  | .E a b | .eq a b | .lt a b => variableOK a ∧ variableOK b
  | .ex a _ => variableOK a
  | _ => True

private lemma pick_dig {n a : ℕ} (ha : variableOK a) (x y z : Fin n) :
    dig n (tuple x y z) a = (picked a x y z).val := by
  rcases ha with rfl | rfl | rfl
  · simpa [picked] using dig_first x y z
  · simpa [picked] using dig_second x y z
  · simpa [picked] using dig_third x y z

private lemma range_exists {n : ℕ} (b : ℕ → Bool) (p : Fin n → Prop)
    (h : ∀ v : Fin n, b v.val = true ↔ p v) :
    (List.range n).any b = true ↔ ∃ v, p v := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hb⟩
    exact ⟨⟨v, List.mem_range.1 hv⟩, (h _).1 hb⟩
  · rintro ⟨v, hv⟩
    exact ⟨v.val, List.mem_range.2 v.isLt, (h v).2 hv⟩

private lemma exists_tracks {n w a : ℕ} {p : Rel n} (ha : variableOK a)
    (h : Tracks n w p) :
    Tracks n (maskOf (n ^ 3) fun t => (List.range n).any
      fun v => w.testBit (setDig n t a v)) (propEx a p) := by
  apply mask_tracks
  intro x y z
  rcases ha with rfl | rfl | rfl
  · change (List.range n).any (fun v => w.testBit (setDig n (tuple x y z) 1 v)) =
      true ↔ ∃ v, p v y z
    apply range_exists
    intro v
    rw [set_first, h.inside]
  · change (List.range n).any (fun v => w.testBit (setDig n (tuple x y z) 2 v)) =
      true ↔ ∃ v, p x v z
    apply range_exists
    intro v
    rw [set_second, h.inside]
  · change (List.range n).any (fun v => w.testBit (setDig n (tuple x y z) 3 v)) =
      true ↔ ∃ v, p x y v
    apply range_exists
    intro v
    rw [set_third, h.inside]

private lemma eval_tracks {n m : ℕ} {prv cur : List ℕ}
    {p q : List (Rel n)} (hp : List.Forall₂ (Tracks n) prv p)
    (hq : List.Forall₂ (Tracks n) cur q) (rl : Rule) (hr : ruleOK rl) :
    Tracks n (evalRule n 3 m prv cur rl) (propRule m p q rl) := by
  have hc (i : ℕ) : Tracks n (getRel cur i) (readRel q i) := getD_tracks hq (i - 1)
  cases rl with
  | E a b =>
    apply mask_tracks
    intro x y z
    rw [pick_dig hr.1, pick_dig hr.2]
    rfl
  | eq a b =>
    apply mask_tracks
    intro x y z
    rw [pick_dig hr.1, pick_dig hr.2, beq_iff_eq]
    exact Fin.ext_iff.symm
  | lt a b =>
    apply mask_tracks
    intro x y z
    rw [pick_dig hr.1, pick_dig hr.2, decide_eq_true_eq]
    rfl
  | and i j =>
    constructor
    · intro x y z
      rw [evalRule, Nat.testBit_and, Bool.and_eq_true, (hc i).inside, (hc j).inside]
      rfl
    · intro t ht
      rw [evalRule, Nat.testBit_and, (hc i).outside t ht, (hc j).outside t ht]
      rfl
  | or i j =>
    constructor
    · intro x y z
      rw [evalRule, Nat.testBit_or, Bool.or_eq_true, (hc i).inside, (hc j).inside]
      rfl
    · intro t ht
      rw [evalRule, Nat.testBit_or, (hc i).outside t ht, (hc j).outside t ht]
      rfl
  | not i =>
    constructor
    · intro x y z
      have ht := (full_bits (n ^ 3) (tuple x y z)).2 (tuple_lt x y z)
      rw [evalRule, Nat.testBit_xor, ht]
      change _ = true ↔ ¬readRel q i x y z
      rw [← (hc i).inside x y z]
      cases (getRel cur i).testBit (tuple x y z) <;> decide
    · intro t ht
      have hf : (2 ^ (n ^ 3) - 1).testBit t = false :=
        Bool.eq_false_iff.mpr (fun h => (Nat.not_lt_of_ge ht) ((full_bits _ _).1 h))
      rw [evalRule, Nat.testBit_xor, hf, (hc i).outside t ht]
      rfl
  | ex a i => exact exists_tracks hr (hc i)
  | prev i => exact getD_tracks hp (i - 1)

private lemma round_tracks {n m : ℕ} {rs : List Rule} {s : List ℕ}
    {p : List (Rel n)} (h : List.Forall₂ (Tracks n) s p)
    (hrs : ∀ r ∈ rs, ruleOK r) :
    List.Forall₂ (Tracks n) (PEqualNP.UniformTemplate.round n 3 m rs s) (propRound m rs p) := by
  unfold PEqualNP.UniformTemplate.round propRound pushProp
  suffices ∀ {u : List ℕ} {v : List (Rel n)}, List.Forall₂ (Tracks n) u v →
      List.Forall₂ (Tracks n)
        (rs.foldl (fun cur rl => cur ++ [evalRule n 3 m s cur rl]) u)
        (rs.foldl (fun cur rl => cur ++ [propRule m p cur rl]) v) from this .nil
  induction rs with
  | nil => exact fun h => h
  | cons rl rs ih =>
    intro u v huv
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun r hr => hrs r (List.mem_cons_of_mem rl hr))
    apply List.rel_append huv
    exact .cons (eval_tracks h huv rl (hrs rl (List.mem_cons_self))) .nil

private def rules : List Rule :=
  [.prev 30, .prev 34, .prev 44, .prev 88, .prev 89, .prev 90, .prev 91,
    .eq 1 2, .eq 2 3, .eq 1 3, .lt 2 1, .lt 3 2, .E 1 2,
    .not 1, .and 8 14, .ex 1 15, .not 3, .and 13 16, .and 18 17, .ex 2 19,
    .not 20, .and 14 21, .ex 1 22, .and 8 22, .ex 1 24, .and 11 25, .ex 2 26,
    .not 27, .and 22 28, .or 1 29, .and 8 1, .ex 1 31, .and 29 32, .or 2 33,
    .and 9 19, .ex 2 35, .and 12 36, .ex 3 37, .not 38, .and 14 19, .and 40 39,
    .or 3 41, .not 23, .and 43 42, .ex 1 14, .not 45, .or 4 5, .or 47 6,
    .not 48, .and 8 48, .ex 1 50, .not 51, .and 9 2, .ex 2 53, .and 8 54,
    .ex 1 55, .and 10 56, .ex 3 57, .and 46 49, .and 58 52, .ex 2 60, .not 61,
    .and 59 62, .and 8 4, .ex 1 64, .and 13 65, .ex 2 66, .and 8 5, .ex 1 68,
    .and 13 69, .ex 2 70, .and 8 6, .ex 1 72, .and 13 73, .ex 2 74, .not 67,
    .not 71, .not 75, .and 67 71, .and 63 76, .and 67 77, .and 63 81, .and 79 78,
    .and 63 83, .and 79 75, .and 63 85, .ex 1 86, .or 4 80, .or 5 82, .or 6 84,
    .or 7 87, .not 91]

private structure State (n : ℕ) where
  removed : Fin n → Prop
  -- The second vertex was removed before the first.
  prior : Fin n → Fin n → Prop
  marked : Fin n → Fin n → Prop
  color₀ : Fin n → Prop
  color₁ : Fin n → Prop
  color₂ : Fin n → Prop

private def initial (n : ℕ) : State n :=
  ⟨fun _ => False, fun _ _ => False, fun _ _ => False,
    fun _ => False, fun _ => False, fun _ => False⟩

private def edge {n : ℕ} (m : ℕ) (x y : Fin n) : Prop :=
  adj m x.val y.val = true

private def remainingNeighbor {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) : Prop :=
  edge m x y ∧ ¬s.removed y

private def residual {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) : Prop :=
  remainingNeighbor m s x y ∧ ¬s.marked x y

private def ready {n : ℕ} (m : ℕ) (s : State n) (x : Fin n) : Prop :=
  ¬s.removed x ∧ ¬∃ y, residual m s x y

private def peel {n : ℕ} (m : ℕ) (s : State n) (x : Fin n) : Prop :=
  ready m s x ∧ ¬∃ y, y < x ∧ ready m s y

private def firstResidual {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) : Prop :=
  residual m s x y ∧ ¬∃ z, z < y ∧ residual m s x z

private def colored {n : ℕ} (s : State n) (x : Fin n) : Prop :=
  (s.color₀ x ∨ s.color₁ x) ∨ s.color₂ x

private def selected {n : ℕ} (s : State n) (x : Fin n) : Prop :=
  (¬∃ v, ¬s.removed v) ∧ (¬colored s x) ∧ ¬∃ y, s.prior y x ∧ ¬colored s y

private def sees {n : ℕ} (m : ℕ) (c : Fin n → Prop) (x : Fin n) : Prop :=
  ∃ y, edge m x y ∧ c y

private def step {n : ℕ} (m : ℕ) (s : State n) : State n where
  removed x := s.removed x ∨ peel m s x
  prior x y := s.prior x y ∨ peel m s x ∧ s.removed y
  marked x y := (¬∃ v, ready m s v) ∧
    (s.marked x y ∨ (¬s.removed x ∧ residual m s x y) ∧
      ¬∃ z, z < y ∧ residual m s x z)
  color₀ x := s.color₀ x ∨ selected s x ∧ ¬sees m s.color₀ x
  color₁ x := s.color₁ x ∨ selected s x ∧ sees m s.color₀ x ∧ ¬sees m s.color₁ x
  color₂ x := s.color₂ x ∨ selected s x ∧ (sees m s.color₀ x ∧ sees m s.color₁ x) ∧
    ¬sees m s.color₂ x

private def fails {n : ℕ} (m : ℕ) (s : State n) : Prop :=
  ∃ x, selected s x ∧ (sees m s.color₀ x ∧ sees m s.color₁ x) ∧ sees m s.color₂ x

private noncomputable def vertices {n : ℕ} (p : Fin n → Prop) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter p

private lemma mem_vertices {n : ℕ} {p : Fin n → Prop} {x : Fin n} :
    x ∈ vertices p ↔ p x := by
  classical
  unfold vertices
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

private def lowDegree {n : ℕ} (m : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S,
    (S.filter (fun u : Fin n => adj m v.val u.val = true)).card ≤ 2

private def laterNeighbor {n : ℕ} (m : ℕ) (s : State n) (x y : Fin n) : Prop :=
  edge m x y ∧ ¬s.prior x y

/-- Marks count the rounds since the last removal. The degree bound for a removed vertex
keeps only neighbors that were still present when that vertex was removed. -/
private structure Invariant {n : ℕ} (m : ℕ) (s : State n) : Prop where
  marks : ∃ k ≤ 2, ∀ x, ¬s.removed x →
    (vertices (s.marked x)).card = k ∧
      vertices (s.marked x) ⊆ vertices (remainingNeighbor m s x)
  later_degree : ∀ x, s.removed x → (vertices (laterNeighbor m s x)).card ≤ 2
  colors_removed : ∀ x, colored s x → ∀ v, s.removed v
  order : ∀ x y, ¬colored s x → colored s y → ¬s.prior x y
  disjoint : ∀ x, (s.color₀ x → ¬s.color₁ x) ∧ (s.color₀ x → ¬s.color₂ x) ∧
    (s.color₁ x → ¬s.color₂ x)

private lemma vertices_empty {n : ℕ} {p : Fin n → Prop} (h : ∀ x, ¬p x) :
    vertices p = ∅ := by
  ext x
  simp only [mem_vertices, Finset.notMem_empty]
  exact iff_false_intro (h x)

private lemma initial_invariant (n m : ℕ) : Invariant m (initial n) := by
  constructor
  · refine ⟨0, Nat.zero_le _, fun x _ => ?_⟩
    have hzero : vertices ((initial n).marked x) = ∅ := vertices_empty (fun _ h => h)
    rw [hzero]
    exact ⟨rfl, Finset.empty_subset _⟩
  · exact fun _ h => h.elim
  · intro x h
    simp [colored, initial] at h
  · exact fun _ _ _ _ h => h
  · exact fun _ => ⟨fun h => h.elim, fun h => h.elim, fun h => h.elim⟩

private lemma ready_degree {n m : ℕ} {s : State n} (h : Invariant m s)
    {x : Fin n} (hx : ready m s x) :
    (vertices (remainingNeighbor m s x)).card ≤ 2 := by
  obtain ⟨k, hk, hmk⟩ := h.marks
  have hsub : vertices (remainingNeighbor m s x) ⊆ vertices (s.marked x) := by
    intro y hy
    apply mem_vertices.2
    by_contra hy'
    exact hx.2 ⟨y, mem_vertices.1 hy, hy'⟩
  exact (Finset.card_le_card hsub).trans ((hmk x hx.1).1.trans_le hk)

private lemma residual_first_exists {n m : ℕ} {s : State n} {x : Fin n}
    (h : ∃ y, residual m s x y) : ∃ y, firstResidual m s x y := by
  obtain ⟨y, hy⟩ := h
  let S := vertices (residual m s x)
  have hS : S.Nonempty := ⟨y, mem_vertices.2 hy⟩
  refine ⟨S.min' hS, mem_vertices.1 (S.min'_mem hS), ?_⟩
  rintro ⟨z, hz, hres⟩
  exact (not_lt_of_ge (S.min'_le z (mem_vertices.2 hres))) hz

private lemma firstResidual_unique {n m : ℕ} {s : State n} {x y z : Fin n}
    (hy : firstResidual m s x y) (hz : firstResidual m s x z) : y = z :=
  le_antisymm (le_of_not_gt (fun h => hy.2 ⟨z, h, hz.1⟩))
    (le_of_not_gt (fun h => hz.2 ⟨y, h, hy.1⟩))

private lemma marks_grow {n m : ℕ} {s : State n} {x : Fin n}
    (hnone : ¬∃ v, ready m s v) (hx : ¬s.removed x)
    (hsub : vertices (s.marked x) ⊆ vertices (remainingNeighbor m s x)) :
    (vertices ((step m s).marked x)).card = (vertices (s.marked x)).card + 1 ∧
      vertices ((step m s).marked x) ⊆ vertices (remainingNeighbor m s x) := by
  classical
  have ex : ∃ y, residual m s x y := by
    by_contra h
    exact hnone ⟨x, hx, h⟩
  obtain ⟨y, hy⟩ := residual_first_exists ex
  have hins : vertices ((step m s).marked x) = insert y (vertices (s.marked x)) := by
    ext z
    simp only [mem_vertices, Finset.mem_insert, step]
    constructor
    · rintro ⟨_, h | ⟨⟨_, hz⟩, hmin⟩⟩
      · exact Or.inr h
      · exact Or.inl (firstResidual_unique ⟨hz, hmin⟩ hy)
    · rintro (rfl | hz)
      · exact ⟨hnone, Or.inr ⟨⟨hx, hy.1⟩, hy.2⟩⟩
      · exact ⟨hnone, Or.inl hz⟩
  rw [hins, Finset.card_insert_of_notMem (fun h => hy.1.2 (mem_vertices.1 h))]
  refine ⟨rfl, ?_⟩
  intro z hz
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact mem_vertices.2 hy.1.1
  · exact hsub hz

private lemma degree_on_remaining {n m : ℕ} {s : State n} {x : Fin n} :
    (vertices (¬s.removed ·)).filter (fun y => adj m x.val y.val = true) =
      vertices (remainingNeighbor m s x) := by
  ext y
  simp only [Finset.mem_filter, mem_vertices, remainingNeighbor, edge, and_comm]

private lemma step_marks {n m : ℕ} {s : State n} (hd : lowDegree (n := n) m)
    (h : Invariant m s) :
    ∃ k ≤ 2, ∀ x, ¬(step m s).removed x →
      (vertices ((step m s).marked x)).card = k ∧
      vertices ((step m s).marked x) ⊆ vertices (remainingNeighbor m (step m s) x) := by
  classical
  by_cases hr : ∃ x, ready m s x
  · have hzero (x : Fin n) : vertices ((step m s).marked x) = ∅ :=
      vertices_empty (fun _ hm => hm.1 hr)
    exact ⟨0, Nat.zero_le _, fun x _ => by rw [hzero]; exact ⟨rfl, Finset.empty_subset _⟩⟩
  · have removed_iff (x : Fin n) : (step m s).removed x ↔ s.removed x :=
      ⟨fun hm => hm.elim id (fun hp => (hr ⟨x, hp.1⟩).elim), Or.inl⟩
    by_cases hne : (vertices (¬s.removed ·)).Nonempty
    · obtain ⟨k, _, hmarks⟩ := h.marks
      have grow (x : Fin n) (hx : ¬s.removed x) :
          (vertices ((step m s).marked x)).card = k + 1 ∧
            vertices ((step m s).marked x) ⊆ vertices (remainingNeighbor m s x) := by
        have hg := marks_grow hr hx (hmarks x hx).2
        rw [(hmarks x hx).1] at hg
        exact hg
      obtain ⟨v, hv, hdeg⟩ := hd _ hne
      rw [degree_on_remaining] at hdeg
      have hg := grow v (mem_vertices.1 hv)
      have hbound : k + 1 ≤ 2 := hg.1.symm.trans_le ((Finset.card_le_card hg.2).trans hdeg)
      refine ⟨k + 1, hbound, fun x hx => ?_⟩
      obtain ⟨hc, hs⟩ := grow x (fun hp => hx (Or.inl hp))
      refine ⟨hc, fun y hy => ?_⟩
      obtain ⟨he, hyold⟩ := mem_vertices.1 (hs hy)
      exact mem_vertices.2 ⟨he, fun hynew => hyold ((removed_iff y).1 hynew)⟩
    · refine ⟨0, Nat.zero_le _, fun x hx => ?_⟩
      exact (hne ⟨x, mem_vertices.2 (fun hxold => hx (Or.inl hxold))⟩).elim

private lemma step_later_degree {n m : ℕ} {s : State n} (h : Invariant m s)
    (x : Fin n) (hx : (step m s).removed x) :
    (vertices (laterNeighbor m (step m s) x)).card ≤ 2 := by
  classical
  rcases hx with hx | hx
  · refine (Finset.card_le_card ?_).trans (h.later_degree x hx)
    intro y hy
    obtain ⟨he, hp⟩ := mem_vertices.1 hy
    exact mem_vertices.2 ⟨he, fun hold => hp (Or.inl hold)⟩
  · refine (Finset.card_le_card ?_).trans (ready_degree h hx.1)
    intro y hy
    obtain ⟨he, hp⟩ := mem_vertices.1 hy
    exact mem_vertices.2 ⟨he, fun hold => hp (Or.inr ⟨hx, hold⟩)⟩

private lemma colored_persists {n m : ℕ} {s : State n} {x : Fin n}
    (h : colored s x) : colored (step m s) x := by
  rcases h with (h | h) | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)

private lemma colored_before_or_selected {n m : ℕ} {s : State n} {x : Fin n}
    (h : colored (step m s) x) : colored s x ∨ selected s x := by
  rcases h with ((h | h) | (h | h)) | (h | h)
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inr h.1
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inr h.1
  · exact Or.inl (Or.inr h)
  · exact Or.inr h.1

private lemma step_color_order {n m : ℕ} {s : State n} (h : Invariant m s)
    (x y : Fin n) (hx : ¬colored (step m s) x) (hy : colored (step m s) y) :
    ¬(step m s).prior x y := by
  have hxold : ¬colored s x := fun hc => hx (colored_persists hc)
  intro hp
  rcases hp with hp | ⟨hp, _⟩
  · rcases colored_before_or_selected hy with hy | hy
    · exact h.order x y hxold hy hp
    · exact hy.2.2 ⟨x, hp, hxold⟩
  · rcases colored_before_or_selected hy with hy | hy
    · exact hp.1.1 (h.colors_removed y hy x)
    · exact hy.1 ⟨x, hp.1.1⟩

private lemma step_color_disjoint {n m : ℕ} {s : State n} (h : Invariant m s)
    (x : Fin n) :
    ((step m s).color₀ x → ¬(step m s).color₁ x) ∧
      ((step m s).color₀ x → ¬(step m s).color₂ x) ∧
      ((step m s).color₁ x → ¬(step m s).color₂ x) := by
  have hdis := h.disjoint x
  have hun : selected s x → ¬((s.color₀ x ∨ s.color₁ x) ∨ s.color₂ x) :=
    fun hs => hs.2.1
  simp only [step]
  tauto

private lemma step_invariant {n m : ℕ} {s : State n}
    (hd : lowDegree (n := n) m) (h : Invariant m s) :
    Invariant m (step m s) where
  marks := step_marks hd h
  later_degree := step_later_degree h
  colors_removed x hx v := Or.inl (by
    rcases colored_before_or_selected hx with hx | hx
    · exact h.colors_removed x hx v
    · by_contra hv
      exact hx.1 ⟨v, hv⟩)
  order := step_color_order h
  disjoint := step_color_disjoint h

private lemma no_failure {n m : ℕ} {s : State n}
    (h : Invariant m s) : ¬fails m s := by
  classical
  rintro ⟨x, hs, ⟨⟨a, ha, ha₀⟩, ⟨b, hb, hb₁⟩⟩, c, hc, hc₂⟩
  have hrem : s.removed x := by
    by_contra hx
    exact hs.1 ⟨x, hx⟩
  have member (v : Fin n) (hev : edge m x v) (hcol : colored s v) :
      v ∈ vertices (laterNeighbor m s x) :=
    mem_vertices.2 ⟨hev, h.order x v hs.2.1 hcol⟩
  have hab : a ≠ b := fun hab => (h.disjoint b).1 (hab ▸ ha₀) hb₁
  have hac : a ≠ c := fun hac => (h.disjoint c).2.1 (hac ▸ ha₀) hc₂
  have hbc : b ≠ c := fun hbc => (h.disjoint c).2.2 (hbc ▸ hb₁) hc₂
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ vertices (laterNeighbor m s x) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact member _ ha (Or.inl (Or.inl ha₀))
    · exact member _ hb (Or.inl (Or.inr hb₁))
    · exact member _ hc (Or.inr hc₂)
  have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, hbc, not_false_eq_true]
    · simp only [Finset.mem_insert, Finset.mem_singleton, hab, hac, or_self, not_false_eq_true]
  have hle := (Finset.card_le_card hsub).trans (h.later_degree x hrem)
  omega

private def readsBefore (k : ℕ) : Rule → Prop
  | .and i j | .or i j => i - 1 < k ∧ j - 1 < k
  | .not i | .ex _ i => i - 1 < k
  | _ => True

private lemma prop_extends {n : ℕ} (m : ℕ) (p : List (Rel n))
    (rs : List Rule) (cur : List (Rel n)) :
    ∃ tail, rs.foldl (pushProp m p) cur = cur ++ tail := by
  induction rs generalizing cur with
  | nil => exact ⟨[], by simp⟩
  | cons rl rs ih =>
    obtain ⟨tail, ht⟩ := ih (pushProp m p cur rl)
    refine ⟨propRule m p cur rl :: tail, ?_⟩
    simpa only [List.foldl_cons, pushProp, List.append_assoc, List.singleton_append] using ht

private lemma prop_unaffected {n m : ℕ} {p cur tail : List (Rel n)}
    {rl : Rule} (h : readsBefore cur.length rl) :
    propRule m p (cur ++ tail) rl = propRule m p cur rl := by
  have read_old (i : ℕ) (hi : i - 1 < cur.length) :
      readRel (cur ++ tail) i = readRel cur i :=
    List.getD_append _ _ _ _ hi
  cases rl with
  | E | eq | lt | prev => rfl
  | and i j =>
    exact congrArg₂ (fun u v x y z => u x y z ∧ v x y z)
      (read_old i h.1) (read_old j h.2)
  | or i j =>
    exact congrArg₂ (fun u v x y z => u x y z ∨ v x y z)
      (read_old i h.1) (read_old j h.2)
  | not i =>
    exact congrArg (fun u x y z => ¬u x y z) (read_old i h)
  | ex a i =>
    exact congrArg (propEx a) (read_old i h)

/-- Later rules preserve every already-written relation, so a rule may be read with the
completed round as its current table. -/
private lemma fold_at {n m : ℕ} {p : List (Rel n)} (rs : List Rule) (cur : List (Rel n))
    {j : ℕ} {rl : Rule} (hj : rs[j]? = some rl) (hb : readsBefore (cur.length + j) rl) :
    (rs.foldl (pushProp m p) cur).getD (cur.length + j) (emptyRel n) =
      propRule m p (rs.foldl (pushProp m p) cur) rl := by
  induction rs generalizing cur j with
  | nil => simp at hj
  | cons r rs ih =>
    cases j with
    | zero =>
      have hrr : r = rl := by simpa using hj
      subst r
      have hb' : readsBefore cur.length rl := by simpa only [Nat.add_zero] using hb
      obtain ⟨tail, ht⟩ := prop_extends m p rs (pushProp m p cur rl)
      rw [List.foldl_cons, Nat.add_zero, ht, pushProp, List.append_assoc,
        prop_unaffected hb', List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
      rfl
    | succ j =>
      have hlen : (pushProp m p cur r).length + j = cur.length + (j + 1) := by
        simp only [pushProp, List.length_append, List.length_singleton]
        omega
      rw [List.foldl_cons, ← hlen]
      apply ih (cur := pushProp m p cur r) (j := j) hj
      rwa [hlen]

private lemma projection {n : ℕ} (m : ℕ) (p : List (Rel n)) (i : ℕ) (rl : Rule)
    (hi : rules[i - 1]? = some rl := by rfl)
    (hb : readsBefore (i - 1) rl := by simp [readsBefore]) :
    readRel (propRound m rules p) i = propRule m p (propRound m rules p) rl := by
  have h : readsBefore (([] : List (Rel n)).length + (i - 1)) rl := by
    simpa only [List.length_nil, Nat.zero_add] using hb
  simpa only [propRound, readRel, List.length_nil, Nat.zero_add] using
    (fold_at (m := m) (p := p) rules [] hi h)

private structure Represents {n : ℕ} (p : List (Rel n)) (s : State n) : Prop where
  removed : ∀ x y z, readRel p 30 x y z ↔ s.removed x
  prior : ∀ x y z, readRel p 34 x y z ↔ s.prior x y
  marked : ∀ x y z, readRel p 44 x y z ↔ s.marked x y
  color₀ : ∀ x y z, readRel p 88 x y z ↔ s.color₀ x
  color₁ : ∀ x y z, readRel p 89 x y z ↔ s.color₁ x
  color₂ : ∀ x y z, readRel p 90 x y z ↔ s.color₂ x
  noFail : ∀ x y z, readRel p 91 x y z ↔ False

private lemma round_residual {n m : ℕ} {p : List (Rel n)} {s : State n}
    (h : Represents p s) (x y z : Fin n) :
    readRel (propRound m rules p) 19 x y z ↔ residual m s x y := by
  simp only [projection m p 19 (.and 18 17), projection m p 18 (.and 13 16),
    projection m p 17 (.not 3), projection m p 16 (.ex 1 15), projection m p 15 (.and 8 14),
    projection m p 14 (.not 1), projection m p 13 (.E 1 2), projection m p 8 (.eq 1 2),
    projection m p 3 (.prev 44), projection m p 1 (.prev 30), propRule, ex_one, picked_one,
    picked_two, h.removed, h.marked, exists_eq_left, residual, remainingNeighbor, edge]

private lemma round_ready {n m : ℕ} {p : List (Rel n)} {s : State n}
    (h : Represents p s) (x y z : Fin n) :
    readRel (propRound m rules p) 22 x y z ↔ ready m s x := by
  simp only [projection m p 22 (.and 14 21), projection m p 21 (.not 20),
    projection m p 20 (.ex 2 19), projection m p 14 (.not 1), projection m p 1 (.prev 30),
    propRule, ex_two, h.removed, round_residual h, ready]

private lemma round_peel {n m : ℕ} {p : List (Rel n)} {s : State n}
    (h : Represents p s) (x y z : Fin n) :
    readRel (propRound m rules p) 29 x y z ↔ peel m s x := by
  simp only [projection m p 29 (.and 22 28), projection m p 28 (.not 27),
    projection m p 27 (.ex 2 26), projection m p 26 (.and 11 25), projection m p 25 (.ex 1 24),
    projection m p 24 (.and 8 22), projection m p 11 (.lt 2 1), projection m p 8 (.eq 1 2),
    propRule, ex_one, ex_two, picked_one, picked_two, round_ready h, exists_eq_left, peel]

private lemma round_selected {n m : ℕ} {p : List (Rel n)} {s : State n}
    (h : Represents p s) (x y z : Fin n) :
    readRel (propRound m rules p) 63 x y z ↔ selected s x := by
  have at_vertex (v : Fin n) : (∃ w, x = w ∧ s.prior v w) ↔ s.prior v x := by
    constructor
    · rintro ⟨w, rfl, hw⟩
      exact hw
    · exact fun hv => ⟨x, rfl, hv⟩
  simp only [projection m p 63 (.and 59 62), projection m p 62 (.not 61),
    projection m p 61 (.ex 2 60), projection m p 60 (.and 58 52), projection m p 59 (.and 46 49),
    projection m p 58 (.ex 3 57), projection m p 57 (.and 10 56), projection m p 56 (.ex 1 55),
    projection m p 55 (.and 8 54), projection m p 54 (.ex 2 53), projection m p 53 (.and 9 2),
    projection m p 52 (.not 51), projection m p 51 (.ex 1 50), projection m p 50 (.and 8 48),
    projection m p 49 (.not 48), projection m p 48 (.or 47 6), projection m p 47 (.or 4 5),
    projection m p 46 (.not 45), projection m p 45 (.ex 1 14), projection m p 14 (.not 1),
    projection m p 10 (.eq 1 3), projection m p 9 (.eq 2 3), projection m p 8 (.eq 1 2),
    projection m p 6 (.prev 90), projection m p 5 (.prev 89), projection m p 4 (.prev 88),
    projection m p 2 (.prev 34), projection m p 1 (.prev 30), propRule, ex_one, ex_two, ex_three,
    picked_one, picked_two, picked_three, h.removed, h.prior, h.color₀, h.color₁, h.color₂,
    exists_eq_left, at_vertex, selected, colored, and_assoc]

private lemma round_sees₀ {n m : ℕ} {p : List (Rel n)} {s : State n}
    (h : Represents p s) (x y z : Fin n) :
    readRel (propRound m rules p) 67 x y z ↔ sees m s.color₀ x := by
  simp only [projection m p 67 (.ex 2 66), projection m p 66 (.and 13 65),
    projection m p 65 (.ex 1 64), projection m p 64 (.and 8 4), projection m p 13 (.E 1 2),
    projection m p 8 (.eq 1 2), projection m p 4 (.prev 88), propRule, ex_one, ex_two, picked_one,
    picked_two, h.color₀, exists_eq_left, sees, edge]

private lemma round_sees₁ {n m : ℕ} {p : List (Rel n)} {s : State n}
    (h : Represents p s) (x y z : Fin n) :
    readRel (propRound m rules p) 71 x y z ↔ sees m s.color₁ x := by
  simp only [projection m p 71 (.ex 2 70), projection m p 70 (.and 13 69),
    projection m p 69 (.ex 1 68), projection m p 68 (.and 8 5), projection m p 13 (.E 1 2),
    projection m p 8 (.eq 1 2), projection m p 5 (.prev 89), propRule, ex_one, ex_two, picked_one,
    picked_two, h.color₁, exists_eq_left, sees, edge]

private lemma round_sees₂ {n m : ℕ} {p : List (Rel n)} {s : State n}
    (h : Represents p s) (x y z : Fin n) :
    readRel (propRound m rules p) 75 x y z ↔ sees m s.color₂ x := by
  simp only [projection m p 75 (.ex 2 74), projection m p 74 (.and 13 73),
    projection m p 73 (.ex 1 72), projection m p 72 (.and 8 6), projection m p 13 (.E 1 2),
    projection m p 8 (.eq 1 2), projection m p 6 (.prev 90), propRule, ex_one, ex_two, picked_one,
    picked_two, h.color₂, exists_eq_left, sees, edge]

private lemma round_represents {n m : ℕ} {p : List (Rel n)} {s : State n}
    (h : Represents p s) (hi : Invariant m s) :
    Represents (propRound m rules p) (step m s) := by
  constructor
  · intro x y z
    simp only [projection m p 30 (.or 1 29), projection m p 1 (.prev 30), propRule, h.removed,
      round_peel h, step]
  · intro x y z
    simp only [projection m p 34 (.or 2 33), projection m p 33 (.and 29 32),
      projection m p 32 (.ex 1 31), projection m p 31 (.and 8 1), projection m p 8 (.eq 1 2),
      projection m p 2 (.prev 34), projection m p 1 (.prev 30), propRule, ex_one, picked_one,
      picked_two, h.prior, h.removed, round_peel h, exists_eq_left, step]
  · intro x y z
    simp only [projection m p 44 (.and 43 42), projection m p 43 (.not 23),
      projection m p 42 (.or 3 41), projection m p 41 (.and 40 39), projection m p 40 (.and 14 19),
      projection m p 39 (.not 38), projection m p 38 (.ex 3 37), projection m p 37 (.and 12 36),
      projection m p 36 (.ex 2 35), projection m p 35 (.and 9 19), projection m p 23 (.ex 1 22),
      projection m p 14 (.not 1), projection m p 12 (.lt 3 2), projection m p 9 (.eq 2 3),
      projection m p 3 (.prev 44), projection m p 1 (.prev 30), propRule, ex_one, ex_two, ex_three,
      picked_two, picked_three, round_ready h, h.marked, h.removed, round_residual h,
      exists_eq_left, step]
  · intro x y z
    simp only [projection m p 88 (.or 4 80), projection m p 80 (.and 63 76),
      projection m p 76 (.not 67), projection m p 4 (.prev 88), propRule, h.color₀,
      round_selected h, round_sees₀ h, step]
  · intro x y z
    simp only [projection m p 89 (.or 5 82), projection m p 82 (.and 63 81),
      projection m p 81 (.and 67 77), projection m p 77 (.not 71), projection m p 5 (.prev 89),
      propRule, h.color₁, round_selected h, round_sees₀ h, round_sees₁ h, step]
  · intro x y z
    simp only [projection m p 90 (.or 6 84), projection m p 84 (.and 63 83),
      projection m p 83 (.and 79 78), projection m p 79 (.and 67 71),
      projection m p 78 (.not 75), projection m p 6 (.prev 90), propRule, h.color₂,
      round_selected h, round_sees₀ h, round_sees₁ h, round_sees₂ h, step]
  · intro x y z
    simp only [projection m p 91 (.or 7 87), projection m p 87 (.ex 1 86),
      projection m p 86 (.and 63 85), projection m p 85 (.and 79 75),
      projection m p 79 (.and 67 71), projection m p 7 (.prev 91), propRule, ex_one, h.noFail,
      false_or, round_selected h, round_sees₀ h, round_sees₁ h, round_sees₂ h]
    exact iff_false_intro (no_failure hi)

private lemma rules_ok : ∀ rl ∈ rules, ruleOK rl := by
  simp [rules, List.forall_mem_cons, ruleOK, variableOK]

private lemma initial_tracks (n : ℕ) (rs : List Rule) :
    List.Forall₂ (Tracks n) (rs.map fun _ => 0) (rs.map fun _ => emptyRel n) := by
  induction rs with
  | nil => exact .nil
  | cons rl rs ih => exact .cons (zero_tracks n) ih

private lemma initial_represents (n : ℕ) :
    Represents (rules.map fun _ => emptyRel n) (initial n) := by
  constructor <;> intros <;> rfl

private lemma full_of_tracks {n w : ℕ} {q : Rel n} (hn : 0 < n) (h : Tracks n w q)
    (hq : ∀ x y z, q x y z) : w = 2 ^ (n ^ 3) - 1 := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < n ^ 3
  · obtain ⟨x, y, z, rfl⟩ := tuple_exists hn ht
    rw [(h.inside x y z).2 (hq x y z), (full_bits _ _).2 ht]
  · rw [h.outside t (Nat.le_of_not_gt ht)]
    exact (Bool.eq_false_iff.mpr fun hb => ht ((full_bits _ _).1 hb)).symm

private lemma accepts_after {n m : ℕ} (hn : 0 < n) (hd : lowDegree (n := n) m)
    (k : ℕ) {w : List ℕ} {p : List (Rel n)} {s : State n}
    (ht : List.Forall₂ (Tracks n) w p) (hr : Represents p s) (hi : Invariant m s) :
    getRel (iter n 3 m rules (k + 1) w) 92 = 2 ^ (n ^ 3) - 1 := by
  induction k generalizing w p s with
  | zero =>
    have ht' := round_tracks (m := m) ht rules_ok
    have hr' := round_represents hr hi
    have hfinal : Tracks n (getRel (PEqualNP.UniformTemplate.round n 3 m rules w) 92)
        (readRel (propRound m rules p) 92) := getD_tracks ht' 91
    apply full_of_tracks hn hfinal
    intro x y z
    simp only [projection m p 92 (.not 91), propRule]
    exact (hr'.noFail x y z).1
  | succ k ih =>
    exact ih (round_tracks ht rules_ok) (round_represents hr hi) (step_invariant hd hi)

private lemma prove_answer {n m : ℕ} (hn : 0 < n) (hd : lowDegree (n := n) m) :
    answer n 3 m rules = true := by
  have hpos : 0 < rules.length * n ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos hn)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  unfold answer
  rw [hk]
  change (getRel (iter n 3 m rules (k + 1) (rules.map fun _ => 0)) 92 ==
    2 ^ (n ^ 3) - 1) = true
  rw [accepts_after hn hd k (initial_tracks n rules) (initial_represents n)
    (initial_invariant n m)]
  exact beq_self_eq_true _

end PEqualNP.Outside.L_lib_7452

theorem PEqualNP.Outside.L_lib_7452 : let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 30, PEqualNP.UniformTemplate.Rule.prev 34, PEqualNP.UniformTemplate.Rule.prev 44, PEqualNP.UniformTemplate.Rule.prev 88, PEqualNP.UniformTemplate.Rule.prev 89, PEqualNP.UniformTemplate.Rule.prev 90, PEqualNP.UniformTemplate.Rule.prev 91, PEqualNP.UniformTemplate.Rule.eq 1 2, PEqualNP.UniformTemplate.Rule.eq 2 3, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.lt 3 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.and 8 14, PEqualNP.UniformTemplate.Rule.ex 1 15, PEqualNP.UniformTemplate.Rule.not 3, PEqualNP.UniformTemplate.Rule.and 13 16, PEqualNP.UniformTemplate.Rule.and 18 17, PEqualNP.UniformTemplate.Rule.ex 2 19, PEqualNP.UniformTemplate.Rule.not 20, PEqualNP.UniformTemplate.Rule.and 14 21, PEqualNP.UniformTemplate.Rule.ex 1 22, PEqualNP.UniformTemplate.Rule.and 8 22, PEqualNP.UniformTemplate.Rule.ex 1 24, PEqualNP.UniformTemplate.Rule.and 11 25, PEqualNP.UniformTemplate.Rule.ex 2 26, PEqualNP.UniformTemplate.Rule.not 27, PEqualNP.UniformTemplate.Rule.and 22 28, PEqualNP.UniformTemplate.Rule.or 1 29, PEqualNP.UniformTemplate.Rule.and 8 1, PEqualNP.UniformTemplate.Rule.ex 1 31, PEqualNP.UniformTemplate.Rule.and 29 32, PEqualNP.UniformTemplate.Rule.or 2 33, PEqualNP.UniformTemplate.Rule.and 9 19, PEqualNP.UniformTemplate.Rule.ex 2 35, PEqualNP.UniformTemplate.Rule.and 12 36, PEqualNP.UniformTemplate.Rule.ex 3 37, PEqualNP.UniformTemplate.Rule.not 38, PEqualNP.UniformTemplate.Rule.and 14 19, PEqualNP.UniformTemplate.Rule.and 40 39, PEqualNP.UniformTemplate.Rule.or 3 41, PEqualNP.UniformTemplate.Rule.not 23, PEqualNP.UniformTemplate.Rule.and 43 42, PEqualNP.UniformTemplate.Rule.ex 1 14, PEqualNP.UniformTemplate.Rule.not 45, PEqualNP.UniformTemplate.Rule.or 4 5, PEqualNP.UniformTemplate.Rule.or 47 6, PEqualNP.UniformTemplate.Rule.not 48, PEqualNP.UniformTemplate.Rule.and 8 48, PEqualNP.UniformTemplate.Rule.ex 1 50, PEqualNP.UniformTemplate.Rule.not 51, PEqualNP.UniformTemplate.Rule.and 9 2, PEqualNP.UniformTemplate.Rule.ex 2 53, PEqualNP.UniformTemplate.Rule.and 8 54, PEqualNP.UniformTemplate.Rule.ex 1 55, PEqualNP.UniformTemplate.Rule.and 10 56, PEqualNP.UniformTemplate.Rule.ex 3 57, PEqualNP.UniformTemplate.Rule.and 46 49, PEqualNP.UniformTemplate.Rule.and 58 52, PEqualNP.UniformTemplate.Rule.ex 2 60, PEqualNP.UniformTemplate.Rule.not 61, PEqualNP.UniformTemplate.Rule.and 59 62, PEqualNP.UniformTemplate.Rule.and 8 4, PEqualNP.UniformTemplate.Rule.ex 1 64, PEqualNP.UniformTemplate.Rule.and 13 65, PEqualNP.UniformTemplate.Rule.ex 2 66, PEqualNP.UniformTemplate.Rule.and 8 5, PEqualNP.UniformTemplate.Rule.ex 1 68, PEqualNP.UniformTemplate.Rule.and 13 69, PEqualNP.UniformTemplate.Rule.ex 2 70, PEqualNP.UniformTemplate.Rule.and 8 6, PEqualNP.UniformTemplate.Rule.ex 1 72, PEqualNP.UniformTemplate.Rule.and 13 73, PEqualNP.UniformTemplate.Rule.ex 2 74, PEqualNP.UniformTemplate.Rule.not 67, PEqualNP.UniformTemplate.Rule.not 71, PEqualNP.UniformTemplate.Rule.not 75, PEqualNP.UniformTemplate.Rule.and 67 71, PEqualNP.UniformTemplate.Rule.and 63 76, PEqualNP.UniformTemplate.Rule.and 67 77, PEqualNP.UniformTemplate.Rule.and 63 81, PEqualNP.UniformTemplate.Rule.and 79 78, PEqualNP.UniformTemplate.Rule.and 63 83, PEqualNP.UniformTemplate.Rule.and 79 75, PEqualNP.UniformTemplate.Rule.and 63 85, PEqualNP.UniformTemplate.Rule.ex 1 86, PEqualNP.UniformTemplate.Rule.or 4 80, PEqualNP.UniformTemplate.Rule.or 5 82, PEqualNP.UniformTemplate.Rule.or 6 84, PEqualNP.UniformTemplate.Rule.or 7 87, PEqualNP.UniformTemplate.Rule.not 91]; PEqualNP.UniformTemplate.WellFormed 3 true T = true ∧ ∀ n m : ℕ, 1 ≤ n → (∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, (S.filter (fun u : Fin n => PEqualNP.UniformTemplate.adj m v.val u.val = true)).card ≤ 2) → PEqualNP.UniformTemplate.answer n 3 m T = true := by
  constructor
  · decide
  · intro n m hn hd
    exact PEqualNP.Outside.L_lib_7452.prove_answer hn hd
