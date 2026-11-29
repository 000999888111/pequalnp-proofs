import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_160

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev W := BitVec 16
abbrev V := BitVec 9

def a : V := 238
def b : V := 273
def raw : List W := [15, 240, 3840, 61440, 4369, 8738, 17476, 34952]
def core : List V := [7, 56, 448, 73, 146, 292]
def base : Finset V := core.toFinset

def fullBit (k : Fin 16) (w : W) : Bool := w.getLsbD k.val
def coreIdx (k : Fin 9) : Nat := 4 * (k.val / 3) + k.val % 3

def project (w : W) : V :=
  ((w &&& 7) ||| ((w >>> 1) &&& 56) ||| ((w >>> 2) &&& 448)).setWidth 9

lemma project_bit (w : W) (i : Fin 9) : (project w).getLsbD i.val = w.getLsbD (coreIdx i) := by
  fin_cases i <;> simp [project, coreIdx, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]

lemma project_and (x y : W) : project (x &&& y) = project x &&& project y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [← BitVec.getLsbD_eq_getElem hi, project_bit _ ⟨i, hi⟩, BitVec.getLsbD_and]

lemma project_or (x y : W) : project (x ||| y) = project x ||| project y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [← BitVec.getLsbD_eq_getElem hi, project_bit _ ⟨i, hi⟩, BitVec.getLsbD_or]

def operation (x y z : V) : Prop := z = x &&& y ∨ z = x ||| y

def Made : ℕ → Finset V → Prop
  | 0, av => av = base
  | n+1, av => ∃ t x y z, Made n t ∧ x ∈ t ∧ y ∈ t ∧ operation x y z ∧ av = insert z t

def source (q : Fin 2) : Nat := if q = 0 then 12 else 3
def dest (q : Fin 2) : Nat := if q = 0 then 4 else 1

def Safe (s : Finset (Fin 2)) (w : W) : Prop :=
  ∀ q ∉ s, w.getLsbD (source q) ≤ w.getLsbD (dest q)

def Has (av : Finset V) (z : V) : Prop := z = 0 ∨ z = BitVec.allOnes 9 ∨ z ∈ av

def Good (s : Finset (Fin 2)) (av : Finset V) (w : W) : Prop :=
  (Safe s w ∧ Has av (project w)) ∨
    (project w = 0 ∧ ∃ e : Finset (Fin 2), e.card ≤ 1 ∧ Safe (s ∪ e) w)

lemma safe_grow {s t : Finset (Fin 2)} {w : W} (hs : Safe s w) (h : s ⊆ t) : Safe t w :=
  fun q hq => hs q (fun h' => hq (h h'))

lemma good_grow {s t : Finset (Fin 2)} {av av' : Finset V} {w : W}
    (h : Good s av w) (hs : s ⊆ t) (hav : av ⊆ av') : Good t av' w := by
  rcases h with ⟨h, hz⟩ | ⟨hz, e, he, h⟩
  · exact .inl ⟨safe_grow h hs, hz.imp_right (Or.imp_right (hav ·))⟩
  · exact .inr ⟨hz, e, he, safe_grow h (Finset.union_subset_union hs (by rfl))⟩

def bop (c : Bool) (x y : W) : W := if c then x &&& y else x ||| y
def smallBop (c : Bool) (x y : V) : V := if c then x &&& y else x ||| y

lemma bop_comm (c : Bool) (x y : W) : bop c x y = bop c y x := by
  cases c <;> simp [bop, BitVec.and_comm, BitVec.or_comm]

lemma project_bop (c : Bool) (x y : W) : project (bop c x y) = smallBop c (project x) (project y) := by
  cases c <;> simp [bop, smallBop, project_and, project_or]

lemma bool_gate_mono : ∀ x y x' y' : Bool, x ≤ x' → y ≤ y' →
    (x && y) ≤ (x' && y') ∧ (x || y) ≤ (x' || y') := by decide

lemma safe_bop {s : Finset (Fin 2)} {x y : W} (c : Bool) (hx : Safe s x) (hy : Safe s y) :
    Safe s (bop c x y) := by
  intro q hq
  have h := bool_gate_mono _ _ _ _ (hx q hq) (hy q hq)
  cases c
  · simpa [bop, BitVec.getLsbD_or] using h.2
  · simpa [bop, BitVec.getLsbD_and] using h.1

lemma classify {av : Finset V} {x y : V} (c : Bool) (hx : Has av x) (hy : Has av y) :
    Has av (smallBop c x y) ∨ ∃ u ∈ av, ∃ v ∈ av, operation u v (smallBop c x y) := by
  rcases hx with rfl | rfl | hx
  · cases c
    · exact .inl (by simpa [smallBop] using hy)
    · exact .inl (by simp [smallBop, Has])
  · cases c
    · exact .inl (.inr (.inl (by simpa only [smallBop, Bool.false_eq_true, ↓reduceIte] using
        (BitVec.allOnes_or : BitVec.allOnes 9 ||| y = BitVec.allOnes 9))))
    · exact .inl (by simpa only [smallBop, ↓reduceIte, BitVec.allOnes_and] using hy)
  · rcases hy with rfl | rfl | hy
    · cases c <;> simp [smallBop, Has, hx]
    · cases c
      · exact .inl (.inr (.inl (by simpa only [smallBop, Bool.false_eq_true, ↓reduceIte] using
          (BitVec.or_allOnes : x ||| BitVec.allOnes 9 = BitVec.allOnes 9))))
      · exact .inl (.inr (.inr (by simpa only [smallBop, ↓reduceIte, BitVec.and_allOnes] using hx)))
    · exact .inr ⟨x, hx, y, hy, by cases c <;> simp [smallBop, operation]⟩

-- The ghost accounting is adapted from L_meta_26027.lean at pin
-- 70e61d41a3952b19d3181f9f8249d1e7edd17787, with masks and a joint availability pool.
lemma absorb_ghost {s : Finset (Fin 2)} {av : Finset V} {x y : W}
    (c : Bool) (e : Finset (Fin 2)) (hx0 : project x = 0) (hx : Safe (s ∪ e) x)
    (hy : Good s av y) : Good (s ∪ e) av (bop c x y) := by
  rw [Good]
  rcases hy with ⟨hy, hyav⟩ | ⟨hy0, f, hf, hy⟩
  · have hs := safe_bop c hx (safe_grow hy Finset.subset_union_left)
    rw [project_bop, hx0]
    cases c
    · exact .inl ⟨hs, by simpa [smallBop] using hyav⟩
    · exact .inr ⟨by simp [smallBop], ∅, by simp, by simpa using hs⟩
  · refine .inr ⟨by rw [project_bop, hx0, hy0]; cases c <;> simp [smallBop], f, hf, ?_⟩
    exact safe_bop c (safe_grow hx Finset.subset_union_left)
      (safe_grow hy (by intro q hq; simp only [Finset.mem_union] at *; tauto))

lemma good_op {s : Finset (Fin 2)} {av : Finset V} {n : ℕ} {x y : W}
    (c : Bool) (hm : Made n av) (hx : Good s av x) (hy : Good s av y) :
    ∃ t av' n', s ⊆ t ∧ av ⊆ av' ∧ n' + t.card ≤ n + s.card + 1 ∧
      Made n' av' ∧ Good t av' (bop c x y) := by
  rcases hx with hx | ⟨hx0, e, he, hx⟩
  · rcases hy with hy | ⟨hy0, e, he, hy⟩
    · have hs := safe_bop c hx.1 hy.1
      rcases classify c hx.2 hy.2 with hz | ⟨u, hu, v, hv, hz⟩
      · exact ⟨s, av, n, by rfl, by rfl, by omega, hm,
          .inl ⟨hs, by rwa [project_bop]⟩⟩
      · let z := project (bop c x y)
        exact ⟨s, insert z av, n+1, by rfl, Finset.subset_insert _ _, by omega,
          ⟨av, u, v, z, hm, hu, hv, by simpa [z, project_bop] using hz, rfl⟩,
          .inl ⟨hs, .inr (.inr (Finset.mem_insert_self _ _))⟩⟩
    · have hb := Finset.card_union_le s e
      exact ⟨s ∪ e, av, n, Finset.subset_union_left, by rfl, by omega, hm,
        by rw [bop_comm]; exact absorb_ghost c e hy0 hy (.inl hx)⟩
  · have hb := Finset.card_union_le s e
    exact ⟨s ∪ e, av, n, Finset.subset_union_left, by rfl, by omega, hm,
      absorb_ghost c e hx0 hx hy⟩

-- The truth-table simulation follows L_meta_6158.lean at the same pin,
-- but retains both outputs and the two directed constraints for removed inputs.
def tapeStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma table_read (w : List W) (k : Fin 16) (i : ℕ) :
    (w.map (fullBit k)).getD i false = fullBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), fullBit]

lemma read_mem (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

lemma const_good (s : Finset (Fin 2)) (av : Finset V) :
    Good s av 0 ∧ Good s av (BitVec.allOnes 16) := by
  constructor
  · exact .inl ⟨fun q _ => (by decide : ∀ q : Fin 2,
      (0 : W).getLsbD (source q) ≤ (0 : W).getLsbD (dest q)) q, .inl (by decide)⟩
  · exact .inl ⟨fun q _ => (by decide : ∀ q : Fin 2,
      (BitVec.allOnes 16).getLsbD (source q) ≤ (BitVec.allOnes 16).getLsbD (dest q)) q,
      .inr (.inl (by decide))⟩

lemma input_good : ∀ (i : Fin 8), Good ∅ base (raw.getD i.val 0) := by
  intro i
  fin_cases i
  all_goals first
    | apply Or.inl
      constructor
      · unfold Safe; decide
      · exact Or.inr (Or.inr (by decide))
    | exact Or.inr ⟨by decide, {0}, by decide, by unfold Safe; decide⟩
    | exact Or.inr ⟨by decide, {1}, by decide, by unfold Safe; decide⟩

lemma all_input_good : ∀ w ∈ raw, Good ∅ base w := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using input_good ⟨i, hi⟩

def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma compile_one (g : Gate) (hg : legal g) (w : List W)
    (s : Finset (Fin 2)) (av : Finset V) (n : ℕ) (hm : Made n av)
    (hw : ∀ x ∈ w, Good s av x) :
    ∃ (z : W) (t : Finset (Fin 2)) (av' : Finset V) (n' : ℕ),
      s ⊆ t ∧ av ⊆ av' ∧ n' + t.card ≤ n + s.card + 1 ∧ Made n' av' ∧ Good t av' z ∧
      ∀ k, tapeStep (w.map (fullBit k)) g = (w ++ [z]).map (fullBit k) := by
  have read (i : ℕ) : Good s av (w.getD i 0) := by
    rcases read_mem w i with h | h
    · rw [h]; exact (const_good s av).1
    · exact hw _ h
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨_, s, av, n, by rfl, by rfl, by omega, hm, (const_good s av).2,
        by
          intro k
          have h := (by decide : ∀ k : Fin 16, fullBit k (BitVec.allOnes 16) = true) k
          simpa [tapeStep, GateOp.eval] using h⟩
    · exact ⟨_, s, av, n, by rfl, by rfl, by omega, hm, (const_good s av).1,
        by intro k; simp [tapeStep, GateOp.eval, fullBit]⟩
  | cons i args =>
    cases args with
    | nil =>
      rcases hop with rfl | rfl <;> exact ⟨_, s, av, n, by rfl, by rfl, by omega, hm, read i,
        by
          intro k
          simp only [tapeStep, List.map_append, List.map_cons, List.map_nil, table_read]
          simp [GateOp.eval]⟩
    | cons j args =>
      cases args with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · obtain ⟨t, av', n', hs, ha, hc, hm', hz⟩ := good_op true hm (read i) (read j)
          exact ⟨_, t, av', n', hs, ha, hc, hm', hz,
            by
              intro k
              simp only [tapeStep, List.map_append, List.map_cons, List.map_nil, table_read]
              simp [GateOp.eval, bop, fullBit]⟩
        · obtain ⟨t, av', n', hs, ha, hc, hm', hz⟩ := good_op false hm (read i) (read j)
          exact ⟨_, t, av', n', hs, ha, hc, hm', hz,
            by
              intro k
              simp only [tapeStep, List.map_append, List.map_cons, List.map_nil, table_read]
              simp [GateOp.eval, bop, fullBit]⟩

lemma compile (gs : List Gate) (hg : ∀ g ∈ gs, legal g) :
    ∃ (w : List W) (s : Finset (Fin 2)) (av : Finset V) (n : ℕ),
      n + s.card ≤ gs.length ∧ Made n av ∧ (∀ z ∈ w, Good s av z) ∧
      ∀ k, gs.foldl tapeStep (raw.map (fullBit k)) = w.map (fullBit k) := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨raw, ∅, base, 0, by simp, rfl, all_input_good, by simp⟩
  | append_singleton gs g ih =>
    obtain ⟨w, s, av, n, h, hm, hw, ht⟩ := ih (fun g' hg' => hg g' (by simp [hg']))
    obtain ⟨z, t, av', n', hs, ha, h', hm', hz, ht'⟩ :=
      compile_one g (hg g (by simp)) w s av n hm hw
    refine ⟨w ++ [z], t, av', n', ?_, hm', ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact good_grow (hw _ hx) hs ha
      · exact (List.mem_singleton.mp hx).symm ▸ hz
    · intro k
      simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil, ht] using ht' k

def row (i : Fin 16) : Fin 4 := ⟨i.val / 4, by omega⟩
def col (i : Fin 16) : Fin 4 := ⟨i.val % 4, by omega⟩

lemma raw_samples : ∀ i : Fin 16, raw.map (fullBit i) = oneEach (row i) (col i) := by decide
lemma a_samples : ∀ i : Fin 16, fullBit i (854 : W) = (854 : ℕ).testBit (4*(row i).val+(col i).val) := by decide
lemma b_samples : ∀ i : Fin 16, fullBit i (64681 : W) = !((854 : ℕ).testBit (4*(row i).val+(col i).val)) := by decide

lemma good_output {w : List W} {s : Finset (Fin 2)} {av : Finset V}
    (hw : ∀ z ∈ w, Good s av z) (i : ℕ) : Good s av (w.getD i 0) := by
  rcases read_mem w i with h | h
  · rw [h]; exact (const_good s av).1
  · exact hw _ h

lemma compile_pair (C : Circuit) (j : ℕ) (hm : Monotone2 C)
    (hA : Represents (fun u v : Fin 4 => (854 : ℕ).testBit (4*u.val+v.val)) C)
    (hB : Represents (fun u v : Fin 4 => !((854 : ℕ).testBit (4*u.val+v.val))) { C with output := j }) :
    ∃ n av, n + 2 ≤ C.size ∧ Made n av ∧ a ∈ av ∧ b ∈ av := by
  obtain ⟨w, s, av, n, hc, hm', hw, ht⟩ := compile C.gates hm
  have tapeA : w.getD C.output 0 = (854 : W) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    let k : Fin 16 := ⟨i, hi⟩
    have h := hA (row k) (col k)
    change (C.gates.foldl tapeStep (oneEach (row k) (col k))).getD C.output false =
      (854 : ℕ).testBit (4*(row k).val+(col k).val) at h
    rw [← raw_samples k, ht, table_read, ← a_samples k] at h
    simpa [fullBit, k, BitVec.getLsbD_eq_getElem hi] using h
  have tapeB : w.getD j 0 = (64681 : W) := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    let k : Fin 16 := ⟨i, hi⟩
    have h := hB (row k) (col k)
    change (C.gates.foldl tapeStep (oneEach (row k) (col k))).getD j false =
      !((854 : ℕ).testBit (4*(row k).val+(col k).val)) at h
    rw [← raw_samples k, ht, table_read, ← b_samples k] at h
    simpa [fullBit, k, BitVec.getLsbD_eq_getElem hi] using h
  have h₁ := good_output hw C.output
  have h₂ := good_output hw j
  rw [tapeA] at h₁
  rw [tapeB] at h₂
  have real_out (z : W) (hz : project z ≠ 0) (hy : project z ≠ BitVec.allOnes 9)
      (h : Good s av z) : Safe s z ∧ project z ∈ av := by
    rcases h with ⟨hs, h | h | h⟩ | ⟨h, _⟩
    · exact (hz h).elim
    · exact (hy h).elim
    · exact ⟨hs, h⟩
    · exact (hz h).elim
  obtain ⟨_, ha⟩ := real_out (854 : W) (by decide) (by decide) h₁
  obtain ⟨hs, hb⟩ := real_out (64681 : W) (by decide) (by decide) h₂
  have hfull : s = Finset.univ := Finset.eq_univ_of_forall fun q => by
    by_contra hq
    exact (by decide : ∀ q : Fin 2, ¬ (64681 : W).getLsbD (source q) ≤ (64681 : W).getLsbD (dest q)) q (hs q hq)
  have card : s.card = 2 := by simp [hfull]
  exact ⟨n, av, by simpa [Circuit.size, card] using hc, hm', ha, hb⟩

def goals : Finset V := {a, b}

def Live : ℕ → Finset V → Prop
  | 0, s => s = goals
  | k+1, s => Live k s ∨ ∃ x y z r, x ≠ y ∧ operation x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ Live k (insert z r)

lemma live_pad {k l : ℕ} {s : Finset V} (h : Live k s) (hle : k ≤ l) : Live l s := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma live_first {k : ℕ} {s : Finset V} (h : Live (k+1) s) :
    s = goals ∨ ∃ x y z r, x ≠ y ∧ operation x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ Live k (insert z r) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with h | h
    · rcases ih h with h | ⟨x, y, z, r, hxy, hop, hz, hs, hl⟩
      · exact .inl h
      · exact .inr ⟨x, y, z, r, hxy, hop, hz, hs, .inl hl⟩
    · exact .inr h

lemma live_card {k : ℕ} {s : Finset V} (h : Live k s) : s.card ≤ k+2 := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    decide
  | succ k ih =>
    rcases h with h | ⟨x, y, z, r, _, _, hz, rfl, h⟩
    · have := ih h
      omega
    · have hzr : z ∉ r := fun hz' => hz (by simp [hz'])
      have h' := ih h
      rw [Finset.card_insert_of_notMem hzr] at h'
      have h₁ := Finset.card_insert_le x (insert y r)
      have h₂ := Finset.card_insert_le y r
      omega

lemma compress {n k : ℕ} {av t : Finset V} (hm : Made n av) (ht : t ⊆ av) (hl : Live k t) :
    ∃ s ⊆ base, Live (n+k) s := by
  induction n generalizing k av t with
  | zero =>
    change av = base at hm
    exact ⟨t, hm ▸ ht, by simpa using hl⟩
  | succ n ih =>
    obtain ⟨p, x, y, z, hp, hx, hy, hop, rfl⟩ := hm
    by_cases hsub : t ⊆ p
    · obtain ⟨s, hs, h⟩ := ih hp hsub hl
      exact ⟨s, hs, live_pad h (by omega)⟩
    have hz : z ∈ t := by
      by_contra hz
      exact hsub (fun u hu => (Finset.mem_insert.mp (ht hu)).resolve_left (fun e => hz (e ▸ hu)))
    have hzp : z ∉ p := fun h => hsub (by simpa [Finset.insert_eq_of_mem h] using ht)
    have hxy : x ≠ y := by
      rintro rfl
      rcases hop with h | h <;> exact hzp (by simpa [h] using hx)
    let r := t.erase z
    have hr : r ⊆ p := fun u hu =>
      (Finset.mem_insert.mp (ht (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    have hu : insert x (insert y r) ⊆ p := Finset.insert_subset hx (Finset.insert_subset hy hr)
    have htail : Live k (insert z r) := by simpa [r, Finset.insert_erase hz] using hl
    have hstep : Live (k+1) (insert x (insert y r)) :=
      .inr ⟨x, y, z, r, hxy, hop, fun h => hzp (hu h), rfl, htail⟩
    obtain ⟨s, hs, h⟩ := ih hp hu hstep
    exact ⟨s, hs, by rwa [show n+1+k = n+(k+1) by omega]⟩

def Separates (u v : Fin 9) (x : V) : Prop :=
  x.getLsbD u.val = true ∧ x.getLsbD v.val = false

lemma op_separates {u v : Fin 9} {x y z : V} (ho : operation x y z) (h : Separates u v z) :
    Separates u v x ∨ Separates u v y := by
  rcases ho with rfl | rfl <;> revert h <;>
    simp only [Separates, BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases x.getLsbD u.val <;> cases x.getLsbD v.val <;>
    cases y.getLsbD u.val <;> cases y.getLsbD v.val <;> simp

lemma live_separates {k : ℕ} {s : Finset V} (u v : Fin 9)
    (g : Separates u v a ∨ Separates u v b) (h : Live k s) : ∃ z ∈ s, Separates u v z := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    rcases g with h | h
    · exact ⟨a, by simp [goals], h⟩
    · exact ⟨b, by simp [goals], h⟩
  | succ k ih =>
    rcases h with h | ⟨x, y, z, r, _, ho, _, rfl, h⟩
    · exact ih h
    · obtain ⟨q, hq, hsep⟩ := ih h
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rcases op_separates ho hsep with hx | hy
        · exact ⟨x, by simp, hx⟩
        · exact ⟨y, by simp, hy⟩
      · exact ⟨q, by simp [hq], hsep⟩

lemma forced_input (x : V) (hx : x ∈ base) :
    ∃ u v, (Separates u v a ∨ Separates u v b) ∧
      ∀ z ∈ base, Separates u v z → z = x := by
  have aux (u v : Fin 9) (x : V)
      (h : ∀ i : Fin 6, Separates u v (core.getD i.val 0) → core.getD i.val 0 = x) :
      ∀ z ∈ base, Separates u v z → z = x := by
    intro z hz hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      using h ⟨i, hi⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hs)
  simp only [base, core, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 4, by unfold Separates; decide, aux 1 4 _ (by unfold Separates; decide)⟩
  · exact ⟨3, 0, by unfold Separates; decide, aux 3 0 _ (by unfold Separates; decide)⟩
  · exact ⟨6, 0, by unfold Separates; decide, aux 6 0 _ (by unfold Separates; decide)⟩
  · exact ⟨3, 4, by unfold Separates; decide, aux 3 4 _ (by unfold Separates; decide)⟩
  · exact ⟨1, 0, by unfold Separates; decide, aux 1 0 _ (by unfold Separates; decide)⟩
  · exact ⟨2, 0, by unfold Separates; decide, aux 2 0 _ (by unfold Separates; decide)⟩

lemma live_from_core {k : ℕ} {s : Finset V} (hs : s ⊆ base) (h : Live k s) : Live k base := by
  suffices s = base by rwa [this] at h
  apply Finset.Subset.antisymm hs
  intro x hx
  obtain ⟨u, v, g, hu⟩ := forced_input x hx
  obtain ⟨z, hz, hv⟩ := live_separates u v g h
  exact (hu z (hs hz) hv) ▸ hz

def cutUV (i : Fin 36) : Fin 9 × Fin 9 :=
  let x := ([1, 2, 3, 5, 6, 7] : List (Fin 9)).getD ((i.val % 18) / 3) 0
  let y : Fin 9 := ⟨4 * (i.val % 3), by omega⟩
  if i.val < 18 then (x,y) else (y,x)

def spreadPos (x : BitVec 36) : BitVec 36 :=
  let p := ((x >>> 1) &&& 1) ||| ((x <<< 1) &&& 8) |||
    ((x <<< 3) &&& 64) ||| ((x <<< 4) &&& 512) |||
    ((x <<< 6) &&& 4096) ||| ((x <<< 8) &&& 32768)
  p ||| (p <<< 1) ||| (p <<< 2)

def cutCode (x : V) : BitVec 36 :=
  let y : BitVec 36 := x.setWidth 36
  let p := spreadPos y
  let t := (y &&& 1) ||| ((y >>> 3) &&& 2) ||| ((y >>> 6) &&& 4)
  let n := t ||| (t <<< 3) ||| (t <<< 6) ||| (t <<< 9) ||| (t <<< 12) ||| (t <<< 15)
  (p &&& ~~~n) ||| ((n &&& ~~~p) <<< 18)

set_option maxHeartbeats 3000000 in
lemma cutCode_spec : ∀ (x : V) (i : Fin 36),
    (cutCode x).getLsbD i.val = true ↔ Separates (cutUV i).1 (cutUV i).2 x := by
  intro x i
  fin_cases i <;> simp [cutCode, spreadPos, cutUV, Separates]

lemma cut_goals : ∀ i : Fin 36, Separates (cutUV i).1 (cutUV i).2 a ∨
    Separates (cutUV i).1 (cutUV i).2 b := by unfold Separates; decide

def cuts (xs : List V) : BitVec 36 := xs.foldr (fun x s => cutCode x ||| s) 0

lemma cuts_bit (xs : List V) (i : Fin 36) : (cuts xs).getLsbD i.val = true ↔
    ∃ x ∈ xs, Separates (cutUV i).1 (cutUV i).2 x := by
  induction xs with
  | nil => simp [cuts]
  | cons x xs ih =>
    change (cutCode x ||| cuts xs).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, cutCode_spec, ih]
    simp only [List.mem_cons]
    grind

lemma cuts_full {k : ℕ} {xs : List V} (h : Live k xs.toFinset) : cuts xs = BitVec.allOnes 36 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have w := live_separates (cutUV ⟨i,hi⟩).1 (cutUV ⟨i,hi⟩).2 (cut_goals ⟨i,hi⟩) h
  simpa only [BitVec.getElem_allOnes, BitVec.getLsbD_eq_getElem hi]
    using (cuts_bit xs ⟨i,hi⟩).mpr (by simpa using w)

-- The live pool search adapts L_meta_6158.lean at the same pin for two outputs.
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (singles xs).map (fun (y, ys) => (y, x :: ys))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | x :: xs => (singles xs).map (fun (y, ys) => (x, y, ys)) ++
      (pairs xs).map (fun (y, z, ys) => (y, z, x :: ys))

lemma pick_one {α : Type} {x : α} {xs : List α} (hx : x ∈ xs) :
    ∃ r, (x, r) ∈ singles xs ∧ xs.Perm (x :: r) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨ys, by simp [singles], .refl _⟩
    · obtain ⟨r, hm, hp⟩ := ih h
      exact ⟨y :: r, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(x,r), hm, rfl⟩),
        (hp.cons y).trans (.swap _ _ _)⟩

lemma pick_two {α : Type} {x y : α} {xs : List α} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    ∃ r, ((x,y,r) ∈ pairs xs ∨ (y,x,r) ∈ pairs xs) ∧ xs.Perm (x :: y :: r) := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    rcases List.mem_cons.mp hx with h | hx
    · subst z
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hy).resolve_left hne.symm)
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(y,r), hm, rfl⟩)), hp.cons x⟩
    · rcases List.mem_cons.mp hy with h | hy
      · subst z
        obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hx).resolve_left hne)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(x,r), hm, rfl⟩)),
          (hp.cons y).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih hx hy
        refine ⟨z :: r, ?_,
          (hp.cons z).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons x))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(x,y,r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(y,x,r), hm, rfl⟩))

def keeps (x y : V) (r : List V) : List (List V) := [r, x :: r, y :: r, x :: y :: r]

lemma recover {xs r : List V} {x y : V} {s : Finset V}
    (hp : xs.Perm (x :: y :: r)) (hn : xs.Nodup) (hs : xs.toFinset = insert x (insert y s)) :
    ∃ t ∈ keeps x y r, t.Nodup ∧ t.toFinset = s := by
  have hnd := hp.nodup_iff.mp hn
  have hbase : xs.toFinset = insert x (insert y r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have hm : ∀ v, v ∈ r ↔ v ∈ s ∧ v ≠ x ∧ v ≠ y := by
    intro v
    have he : (v ∈ insert x (insert y r.toFinset)) ↔ (v ∈ insert x (insert y s)) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    grind
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · refine ⟨x :: y :: r, by simp [keeps], hnd, ?_⟩
    ext v; simp [hm]; grind
  · refine ⟨x :: r, by simp [keeps], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [hm]; grind
  · refine ⟨y :: r, by simp [keeps], (List.nodup_cons.mp hnd).2, ?_⟩
    ext v; simp [hm]; grind
  · refine ⟨r, by simp [keeps], (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2, ?_⟩
    ext v; simp [hm]; grind

def terminal (xs : List V) : Bool := xs.contains a && xs.contains b

def leafGate (xs : List V) : Bool :=
  let test := fun (x,y,_) => ((x &&& y) == a || (x ||| y) == a) && xs.contains b ||
                            ((x &&& y) == b || (x ||| y) == b) && xs.contains a
  (pairs xs).any test

def branches (n : ℕ) (xs : List V) : List (List V) :=
  (pairs xs).flatMap fun (x, y, r) =>
    let d := cuts r
    [x &&& y, x ||| y].flatMap fun z =>
      if z == 0 || z == BitVec.allOnes 9 || xs.contains z then [] else
      let c := d ||| cutCode z
      let cx := cutCode x
      let cy := cutCode y
      let t := z :: r
      let ok := fun (l : ℕ) (mask : BitVec 36) => l ≤ n + 2 && mask == BitVec.allOnes 36
      (if ok t.length c then [t] else []) ++
      (if ok (t.length+1) (c ||| cx) then [z :: x :: r] else []) ++
      (if ok (t.length+1) (c ||| cy) then [z :: y :: r] else []) ++
      (if ok (t.length+2) (c ||| cx ||| cy) then [z :: x :: y :: r] else [])

lemma live_no_const {n : ℕ} {s : Finset V} (h : Live n s) :
    (0 : V) ∉ s ∧ BitVec.allOnes 9 ∉ s := by
  induction n generalizing s with
  | zero =>
    change s = goals at h
    subst s
    decide
  | succ n ih =>
    rcases h with h | ⟨x,y,z,r,_,ho,hz,rfl,ht⟩
    · exact ih h
    · have plain (u v w : V) (ho : operation u v w)
          (h : u = 0 ∨ u = BitVec.allOnes 9) : w = u ∨ w = v := by
        rcases h with rfl | rfl
        · rcases ho with rfl | rfl
          · left; simp
          · right; simp
        · rcases ho with rfl | rfl
          · exact .inr BitVec.allOnes_and
          · exact .inl BitVec.allOnes_or
      have hx : x ≠ 0 ∧ x ≠ BitVec.allOnes 9 := by
        constructor <;> intro h <;> apply hz
        · rcases plain x y z ho (.inl h) with rfl | rfl <;> simp
        · rcases plain x y z ho (.inr h) with rfl | rfl <;> simp
      have hy : y ≠ 0 ∧ y ≠ BitVec.allOnes 9 := by
        have hr : operation y x z := by
          simpa only [operation, BitVec.and_comm y x, BitVec.or_comm y x] using ho
        constructor <;> intro h <;> apply hz
        · rcases plain y x z hr (.inl h) with rfl | rfl <;> simp
        · rcases plain y x z hr (.inr h) with rfl | rfl <;> simp
      have hr := ih ht
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_insert, not_or] at *
        exact ⟨Ne.symm hx.1, Ne.symm hy.1, hr.1.2⟩
      · simp only [Finset.mem_insert, not_or] at *
        exact ⟨Ne.symm hx.2, Ne.symm hy.2, hr.2.2⟩

lemma operation_comm {x y z : V} (h : operation x y z) : operation y x z := by
  simpa only [operation, BitVec.and_comm y x, BitVec.or_comm y x] using h

lemma terminal_complete {xs : List V} (h : xs.toFinset = goals) : terminal xs = true := by
  simp only [terminal, Bool.and_eq_true, List.contains_iff_mem, ← List.mem_toFinset, h, goals]
  simp

lemma leaf_complete {xs : List V} (h : Live 1 xs.toFinset) : (terminal xs || leafGate xs) = true := by
  rcases live_first h with h | ⟨x,y,z,r,hxy,hz,hn,hs,ht⟩
  · simp [terminal_complete h]
  change insert z r = goals at ht
  have hmem : z = a ∨ z = b := by
    have : z ∈ goals := ht ▸ Finset.mem_insert_self z r
    simpa [goals] using this
  have hsub : r ⊆ xs.toFinset := by
    rw [hs]; intro v hv; simp [hv]
  have hpair (u v : V) (ho : operation u v z) {rem : List V} (hp : (u,v,rem) ∈ pairs xs) :
      leafGate xs = true := by
    have hab : a ≠ b := by decide
    have aux (q : V) (hq : q ∈ goals) (hn : q ≠ z) : q ∈ xs := by
      apply List.mem_toFinset.mp
      have hr : q ∈ insert z r := ht.symm ▸ hq
      exact hsub ((Finset.mem_insert.mp hr).resolve_left hn)
    apply List.any_eq_true.mpr
    refine ⟨(u,v,rem), hp, ?_⟩
    rcases hmem with rfl | rfl
    · have hb : b ∈ xs := aux b (by simp [goals]) hab.symm
      have ha : u &&& v = a ∨ u ||| v = a := ho.imp Eq.symm Eq.symm
      simp [leafGate, hb, ha, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem]
    · have ha : a ∈ xs := aux a (by simp [goals]) hab
      have hb : u &&& v = b ∨ u ||| v = b := ho.imp Eq.symm Eq.symm
      simp [leafGate, ha, hb, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem]
  obtain ⟨rem, hp, _⟩ := pick_two (List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self x _))
    (List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y r))) hxy
  rw [Bool.or_eq_true]
  exact .inr (hp.elim (hpair x y hz) (hpair y x (operation_comm hz)))

lemma branches_complete {k : ℕ} {xs : List V} (hn : xs.Nodup) (h : Live (k+1) xs.toFinset) :
    terminal xs = true ∨ ∃ t ∈ branches k xs, t.Nodup ∧ Live k t.toFinset := by
  rcases live_first h with h | ⟨x,y,z,s,hxy,ho,hz,hs,ht⟩
  · exact .inl (terminal_complete h)
  have hx : x ∈ xs := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self x _)
  have hy : y ∈ xs := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y s))
  obtain ⟨r, hp, hperm⟩ := pick_two hx hy hxy
  have hz' : z ∉ xs := fun h' => hz (List.mem_toFinset.mpr h')
  have hc := live_no_const ht
  have h0 : z ≠ 0 := fun e => hc.1 (e ▸ Finset.mem_insert_self z s)
  have h1 : z ≠ BitVec.allOnes 9 := fun e => hc.2 (e ▸ Finset.mem_insert_self z s)
  have hguard : (z == 0 || z == BitVec.allOnes 9 || xs.contains z) = false := by
    have hz0 : (z == 0) = false := beq_eq_false_iff_ne.mpr h0
    have hz1 : (z == BitVec.allOnes 9) = false := beq_eq_false_iff_ne.mpr h1
    simp only [hz0, hz1, Bool.false_or]
    cases h : xs.contains z
    · rfl
    · exact (hz' (List.contains_iff_mem.mp h)).elim
  have aux (u v : V) (hm : (u,v,r) ∈ pairs xs) (hh : operation u v z)
      (hs : xs.toFinset = insert u (insert v s)) (hp : xs.Perm (u :: v :: r)) :
      ∃ t ∈ branches k xs, t.Nodup ∧ Live k t.toFinset := by
    obtain ⟨t, hkeep, hnd, he⟩ := recover hp hn hs
    have hzt : z ∉ t := fun h' => hz (hs.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (he ▸ List.mem_toFinset.mpr h')))
    have hnd' : (z :: t).Nodup := List.nodup_cons.mpr ⟨hzt,hnd⟩
    have ht' : Live k (z :: t).toFinset := by simpa [he] using ht
    have hlen := live_card ht'
    rw [List.toFinset_card_of_nodup hnd'] at hlen
    have hcuts := cuts_full ht'
    refine ⟨z :: t, ?_, hnd', ht'⟩
    simp only [branches, List.mem_flatMap]
    refine ⟨(u,v,r), hm, z, ?_, ?_⟩
    · simpa [operation] using hh
    simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    simp only [keeps, List.mem_cons, List.not_mem_nil, or_false] at hkeep
    have inIf (l : ℕ) (c : BitVec 36) (w : List V) (hl : l ≤ k+2)
        (hc : c = BitVec.allOnes 36) :
        w ∈ (if (decide (l ≤ k+2) && c == BitVec.allOnes 36) then [w] else []) := by
      have h : (decide (l ≤ k+2) && c == BitVec.allOnes 36) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hl, beq_iff_eq.mpr hc⟩
      rw [if_pos h]; exact List.mem_cons_self
    rcases hkeep with h | h | h | h <;> subst t <;>
      simp only [List.mem_append] <;> simp only [List.length_cons] at hlen
    · left; left; left
      apply inIf _ _ _ (by simpa only [List.length_cons] using hlen)
      change cutCode z ||| cuts r = _ at hcuts
      simpa only [BitVec.or_comm _ (cutCode z)] using hcuts
    · left; left; right
      apply inIf _ _ _ (by simpa only [List.length_cons] using hlen)
      change cutCode z ||| (cutCode u ||| cuts r) = _ at hcuts
      convert hcuts using 1 <;> ac_rfl
    · left; right
      apply inIf _ _ _ (by simpa only [List.length_cons] using hlen)
      change cutCode z ||| (cutCode v ||| cuts r) = _ at hcuts
      convert hcuts using 1 <;> ac_rfl
    · right
      apply inIf _ _ _ (by simpa only [List.length_cons, Nat.add_assoc] using hlen)
      change cutCode z ||| (cutCode u ||| (cutCode v ||| cuts r)) = _ at hcuts
      convert hcuts using 1 <;> ac_rfl
  refine .inr (hp.elim (fun h => aux x y h ho hs hperm) (fun h => aux y x h (operation_comm ho) ?_ ?_))
  · rwa [Finset.insert_comm]
  · exact hperm.trans (.swap _ _ _)


abbrev Cut := BitVec 36

def selected (p : Cut) (i : Fin 36) : Prop := p.getLsbD i.val = true

def Owned (s : Finset V) (x : V) (p : Cut) : Prop :=
  x ∈ s ∧ ∀ i, selected p i → ∀ y ∈ s,
    Separates (cutUV i).1 (cutUV i).2 y ↔ y = x

def Mixed (p : Cut) : Prop :=
  (∃ i : Fin 36, i.val < 18 ∧ selected p i) ∧
  (∃ i : Fin 36, 18 ≤ i.val ∧ selected p i)

def Clash (p q : Cut) : Prop :=
  ∃ i j, selected p i ∧ selected q j ∧
    ((cutUV i).1 = (cutUV j).2 ∨ (cutUV j).1 = (cutUV i).2)

lemma clash_symm {p q : Cut} (h : Clash p q) : Clash q p := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  exact ⟨j,i,hj,hi,he.symm⟩

lemma clash_distinct {s : Finset V} {p q : Cut} {x y : V}
    (hp : Owned s x p) (hq : Owned s y q) (hc : Clash p q) : x ≠ y := by
  rintro rfl
  obtain ⟨i,j,hi,hj,hij⟩ := hc
  have h₁ := (hp.2 i hi x hp.1).mpr rfl
  have h₂ := (hq.2 j hj x hq.1).mpr rfl
  rcases hij with h | h
  · exact Bool.noConfusion (h₁.1.symm.trans (h ▸ h₂.2))
  · exact Bool.noConfusion (h₂.1.symm.trans (h ▸ h₁.2))

lemma half_a : ∀ i : Fin 36, 18 ≤ i.val → ¬ Separates (cutUV i).1 (cutUV i).2 a := by
  unfold Separates; decide
lemma half_b : ∀ i : Fin 36, i.val < 18 → ¬ Separates (cutUV i).1 (cutUV i).2 b := by
  unfold Separates; decide

lemma mixed_at_goals {p : Cut} {x : V} (ho : Owned goals x p) (hm : Mixed p) : False := by
  obtain ⟨⟨i,hi,hi'⟩,j,hj,hj'⟩ := hm
  have h : x = a ∨ x = b := by simpa [goals] using ho.1
  rcases h with rfl | rfl
  · exact half_a j hj ((ho.2 j hj' a ho.1).mpr rfl)
  · exact half_b i hi ((ho.2 i hi' b ho.1).mpr rfl)

lemma next_owner {k : ℕ} {x y z w : V} {r : Finset V} {p : Cut}
    (op : operation x y z) (ht : Live k (insert z r))
    (ho : Owned (insert x (insert y r)) w p)
    (keep : w ∉ ({x,y} : Finset V) ∩ r) : ∃ q, Owned (insert z r) q p := by
  have hsub : r ⊆ insert x (insert y r) := by intro q hq; simp [hq]
  have haz (i : Fin 36) (hi : selected p i) (hz : Separates (cutUV i).1 (cutUV i).2 z) :
      w ∈ ({x,y} : Finset V) := by
    rcases op_separates op hz with hz | hz
    · have he := (ho.2 i hi x (by simp)).mp hz
      simp [← he]
    · have he := (ho.2 i hi y (by simp)).mp hz
      simp [← he]
  by_cases hw : w ∈ r
  · refine ⟨w, by simp [hw], fun i hi q hq => ?_⟩
    have he : ¬ Separates (cutUV i).1 (cutUV i).2 z := fun hz =>
      keep (Finset.mem_inter.mpr ⟨haz i hi hz, hw⟩)
    rcases Finset.mem_insert.mp hq with eq | hq
    · rw [eq]
      constructor
      · exact fun h => (he h).elim
      · intro h
        exact (he ((ho.2 i hi z (h ▸ ho.1)).mpr h)).elim
    · exact ho.2 i hi q (hsub hq)
  · refine ⟨z, by simp, fun i hi q hq => ?_⟩
    have hs : Separates (cutUV i).1 (cutUV i).2 z := by
      obtain ⟨v,hv,hs⟩ := live_separates _ _ (cut_goals i) ht
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hs
      · exact (hw (((ho.2 i hi v (hsub hv)).mp hs) ▸ hv)).elim
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp [hs]
    · constructor
      · intro hs'
        exact (hw (((ho.2 i hi q (hsub hq)).mp hs') ▸ hq)).elim
      · intro e
        exact e ▸ hs

lemma fanout_bound {n : ℕ} {s : Finset V} (h : Live n s) (f : Finset Cut)
    (hc : (↑f : Set Cut).Pairwise Clash)
    (hm : ∀ p ∈ f, Mixed p ∧ ∃ x, Owned s x p) : s.card + f.card ≤ n+2 := by
  classical
  induction n generalizing s f with
  | zero =>
    change s = goals at h
    subst s
    have he : f = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨h₁,x,h₂⟩ := hm p hp
      exact mixed_at_goals h₂ h₁
    rw [he]
    decide
  | succ n ih =>
    rcases h with h | ⟨x,y,z,r,hxy,ho,hz,rfl,ht⟩
    · have := ih h f hc hm
      omega
    · let own : Cut → V := fun p => if hp : p ∈ f then (hm p hp).2.choose else 0
      have own_ok (p : Cut) (hp : p ∈ f) : Owned (insert x (insert y r)) (own p) p := by
        simpa only [own, dif_pos hp] using (hm p hp).2.choose_spec
      let keepers := ({x,y} : Finset V) ∩ r
      let pass := f.filter fun p => own p ∉ keepers
      let pay := f.filter fun p => own p ∈ keepers
      have hpay : pay.card ≤ keepers.card := by
        refine Finset.card_le_card_of_injOn own (fun p hp => (Finset.mem_filter.mp hp).2)
          (fun p hp q hq e => ?_)
        have hp' : p ∈ f := (Finset.mem_filter.mp hp).1
        have hq' : q ∈ f := (Finset.mem_filter.mp hq).1
        by_contra hn
        exact clash_distinct (own_ok p hp') (own_ok q hq') (hc hp' hq' hn) e
      have hparts : pay.card + pass.card = f.card := by
        exact Finset.card_filter_add_card_filter_not (s := f) (fun p => own p ∈ keepers)
      have hnext := ih ht pass
        (fun p hp q hq hn => hc (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hn)
        (fun p hp => by
          obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
          exact ⟨(hm p hp).1, next_owner ho ht (own_ok p hp) hp'⟩)
      have hsize : (insert x (insert y r)).card + keepers.card = r.card+2 := by
        have h := Finset.card_union_add_card_inter ({x,y} : Finset V) r
        simpa [keepers, hxy, Nat.add_comm] using h
      have hzr : z ∉ r := fun h => hz (by simp [h])
      rw [Finset.card_insert_of_notMem hzr] at hnext
      omega

lemma nonzero_bit {m : ℕ} {x : BitVec m} (h : x ≠ 0) :
    ∃ i : Fin m, x.getLsbD i.val = true := by
  by_contra h'
  push_neg at h'
  apply h
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change x[i] = (BitVec.ofNat m 0)[i]
  rw [BitVec.getElem_zero hi, ← BitVec.getLsbD_eq_getElem hi]
  simpa only [Bool.not_eq_true] using h' ⟨i,hi⟩

def low : Cut := 262143
def high : Cut := 68719214592

def mixedCheck (p : Cut) : Bool := (p &&& low) != 0 && (p &&& high) != 0

lemma low_bit : ∀ i : Fin 36, low.getLsbD i.val = decide (i.val < 18) := by decide
lemma high_bit : ∀ i : Fin 36, high.getLsbD i.val = decide (18 ≤ i.val) := by decide

lemma mixed_sound {p : Cut} (h : mixedCheck p = true) : Mixed p := by
  simp only [mixedCheck, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨i,hi⟩ := nonzero_bit h.1
  obtain ⟨j,hj⟩ := nonzero_bit h.2
  simp only [BitVec.getLsbD_and, Bool.and_eq_true, low_bit, high_bit, decide_eq_true_eq] at hi hj
  exact ⟨⟨i,hi.2,hi.1⟩,j,hj.2,hj.1⟩

def srcMask (u : Fin 9) : Cut :=
  ([9817030656,7,56,448,19634061312,3584,28672,229376,39268122624] : List Cut).getD u.val 0

def dstMask (u : Fin 9) : Cut :=
  ([37449,1835008,14680064,117440512,74898,939524096,7516192768,60129542144,149796] : List Cut).getD u.val 0

set_option maxRecDepth 8000 in
lemma src_mask_bit : ∀ (u : Fin 9) (i : Fin 36),
    (srcMask u).getLsbD i.val = decide ((cutUV i).1 = u) := by decide

set_option maxRecDepth 8000 in
lemma dst_mask_bit : ∀ (u : Fin 9) (i : Fin 36),
    (dstMask u).getLsbD i.val = decide ((cutUV i).2 = u) := by decide

def oneClash (p q : Cut) : Bool := (List.finRange 9).any fun u =>
  (p &&& srcMask u) != 0 && (q &&& dstMask u) != 0

def clashCheck (p q : Cut) : Bool := oneClash p q || oneClash q p

lemma one_clash_sound {p q : Cut} (h : oneClash p q = true) : Clash p q := by
  obtain ⟨u,_,hu⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, bne_iff_ne] at hu
  obtain ⟨i,hi⟩ := nonzero_bit hu.1
  obtain ⟨j,hj⟩ := nonzero_bit hu.2
  simp only [BitVec.getLsbD_and, Bool.and_eq_true, src_mask_bit, dst_mask_bit, decide_eq_true_eq] at hi hj
  exact ⟨i,j,hi.1,hj.1,.inl (hi.2.trans hj.2.symm)⟩

lemma clash_sound {p q : Cut} (h : clashCheck p q = true) : Clash p q :=
  (Bool.or_eq_true_iff.mp h).elim one_clash_sound (fun h => clash_symm (one_clash_sound h))

def suffixes {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x,xs) :: suffixes xs

lemma suffix_mem {α : Type} {x : α} {xs r : List α} (h : (x,r) ∈ suffixes xs) :
    x ∈ xs ∧ r ⊆ xs := by
  induction xs with
  | nil => simp [suffixes] at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact ⟨by simp, fun z hz => List.mem_cons_of_mem _ hz⟩
    · have hh := ih h
      exact ⟨List.mem_cons_of_mem _ hh.1, fun z hz => List.mem_cons_of_mem _ (hh.2 hz)⟩

def hasClique : ℕ → List Cut → Bool
  | 0, _ => true
  | n+1, ps => (n+1 ≤ ps.length) && (suffixes ps).any (fun (p,r) =>
      hasClique n (r.filter (clashCheck p)))

lemma has_clique_sound {n : ℕ} {ps : List Cut} (h : hasClique n ps = true)
    (hself : ∀ p ∈ ps, ¬ Clash p p) :
    ∃ f : Finset Cut, f.card = n ∧ (↑f : Set Cut).Pairwise Clash ∧ ∀ p ∈ f, p ∈ ps := by
  induction n generalizing ps with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ n ih =>
    simp only [hasClique, Bool.and_eq_true] at h
    obtain ⟨⟨p,r⟩,hr,hc⟩ := List.any_eq_true.mp h.2
    obtain ⟨hp,hsub⟩ := suffix_mem hr
    have hfit (q : Cut) (hq : q ∈ List.filter (clashCheck p) r) : q ∈ ps ∧ Clash p q :=
      ⟨hsub (List.mem_filter.mp hq).1, clash_sound (List.mem_filter.mp hq).2⟩
    obtain ⟨f,hn,hf,hs⟩ := ih hc (fun q hq => hself q (hfit q hq).1)
    have hpf : p ∉ f := fun h' => hself p hp (hfit p (hs p h')).2
    refine ⟨insert p f, by simp [Finset.card_insert_of_notMem hpf, hn], ?_, ?_⟩
    · intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with eq | hU
      · subst u
        exact (hfit _ (hs _ ((Finset.mem_insert.mp hv).resolve_left hne.symm))).2
      · rcases Finset.mem_insert.mp hv with eq | hV
        · subst v
          exact clash_symm (hfit _ (hs _ hU)).2
        · exact hf hU hV hne
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hp
      · exact (hfit _ (hs _ hu)).1

lemma single_perm {α : Type} {xs r : List α} {x : α} (h : (x,r) ∈ singles xs) :
    xs.Perm (x :: r) := by
  induction xs generalizing r with
  | nil => simp [singles] at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with he | h
    · cases he
      rfl
    · obtain ⟨⟨z,t⟩,ht,he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ((ih ht).cons y).trans (.swap _ _ _)

def uniquePool (xs : List V) : List Cut :=
  ((singles xs).map fun (x,r) => cutCode x &&& ~~~cuts r).filter mixedCheck

lemma unique_pool_sound {xs : List V} {p : Cut} (hp : p ∈ uniquePool xs) :
    Mixed p ∧ ∃ x, Owned xs.toFinset x p := by
  obtain ⟨hm,hc⟩ := List.mem_filter.mp hp
  obtain ⟨⟨x,r⟩,hr,rfl⟩ := List.mem_map.mp hm
  have hperm := single_perm hr
  refine ⟨mixed_sound hc, x, List.mem_toFinset.mpr (hperm.mem_iff.mpr (by simp)), ?_⟩
  intro i hi y hy
  have bit : (cutCode x).getLsbD i.val = true ∧ (cuts r).getLsbD i.val = false := by
    simpa [selected, i.isLt] using hi
  have hsep := (cutCode_spec x i).mp bit.1
  constructor
  · intro h
    rcases List.mem_cons.mp (hperm.mem_iff.mp (List.mem_toFinset.mp hy)) with h' | h'
    · exact h'
    · exact Bool.noConfusion (bit.2.symm.trans ((cuts_bit r i).mpr ⟨y,h',h⟩))
  · rintro rfl
    exact hsep

def tooFew (n : ℕ) (xs : List V) : Bool :=
  (n+2 < xs.length) || hasClique (n+2-xs.length+1) (uniquePool xs)

lemma too_few_sound {n : ℕ} {xs : List V} (nd : xs.Nodup) (h : tooFew n xs = true) :
    ¬ Live n xs.toFinset := by
  intro hl
  have hsize := live_card hl
  rw [List.toFinset_card_of_nodup nd] at hsize
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have : n + 2 < xs.length := of_decide_eq_true h
    omega
  · have hs (p : Cut) (hp : p ∈ uniquePool xs) : ¬ Clash p p := by
      obtain ⟨_,x,hx⟩ := unique_pool_sound hp
      exact fun hc => clash_distinct hx hx hc rfl
    obtain ⟨f,hc,hp,hmem⟩ := has_clique_sound h hs
    have hb := fanout_bound hl f hp (fun p h => unique_pool_sound (hmem p h))
    rw [List.toFinset_card_of_nodup nd, hc] at hb
    omega

def transpose (x : V) : V :=
  (x &&& 273) ||| ((x &&& 34) <<< 2) ||| ((x &&& 136) >>> 2) |||
  ((x &&& 4) <<< 4) ||| ((x &&& 64) >>> 4)

def flipMatch (x : V) : V :=
  (x &&& 256) ||| ((x &&& 1) <<< 4) ||| ((x &&& 16) >>> 4) |||
  ((x &&& 2) <<< 2) ||| ((x &&& 8) >>> 2) |||
  ((x &&& 4) <<< 3) ||| ((x &&& 32) >>> 3) |||
  ((x &&& 64) <<< 1) ||| ((x &&& 128) >>> 1)

def rotateMatch (x : V) : V :=
  ((x &&& 27) <<< 4) ||| ((x &&& 36) <<< 1) ||| ((x &&& 192) >>> 5) ||| ((x &&& 256) >>> 8)

def reindex (perm : List (Fin 9)) (i : Fin 9) : Fin 9 := perm.getD i.val 0
def trIdx := reindex [0,3,6,1,4,7,2,5,8]
def flIdx := reindex [4,3,5,1,0,2,7,6,8]
def roIdx := reindex [8,6,7,2,0,1,5,3,4]

lemma transpose_bit (x : V) (i : Fin 9) :
    (transpose x).getLsbD i.val = x.getLsbD (trIdx i).val := by
  fin_cases i <;> simp [transpose,trIdx,reindex]

lemma flip_bit (x : V) (i : Fin 9) :
    (flipMatch x).getLsbD i.val = x.getLsbD (flIdx i).val := by
  fin_cases i <;> simp [flipMatch,flIdx,reindex]

lemma rotate_bit (x : V) (i : Fin 9) :
    (rotateMatch x).getLsbD i.val = x.getLsbD (roIdx i).val := by
  fin_cases i <;> simp [rotateMatch,roIdx,reindex]

def Ren (f : V → V) : Prop :=
  Function.Injective f ∧ f a = a ∧ f b = b ∧
  (∀ x y, f (x &&& y) = f x &&& f y) ∧ (∀ x y, f (x ||| y) = f x ||| f y)

lemma ren_from_idx (f : V → V) (g : Fin 9 → Fin 9) (h : Function.Surjective g)
    (hb : ∀ x i, (f x).getLsbD i.val = x.getLsbD (g i).val)
    (ha : f a = a) (hc : f b = b) : Ren f := by
  refine ⟨?_,ha,hc,?_,?_⟩
  · intro x y he
    apply BitVec.eq_of_getElem_eq
    intro i hi
    obtain ⟨j,hj⟩ := h ⟨i,hi⟩
    have e := congrArg (fun w : V => w.getLsbD j.val) he
    simpa only [hb, hj, BitVec.getLsbD_eq_getElem hi] using e
  · intro x y
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [← BitVec.getLsbD_eq_getElem hi, hb _ ⟨i,hi⟩, BitVec.getLsbD_and]
  · intro x y
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [← BitVec.getLsbD_eq_getElem hi, hb _ ⟨i,hi⟩, BitVec.getLsbD_or]

lemma tr_ren : Ren transpose :=
  ren_from_idx _ _ (by unfold Function.Surjective; decide) transpose_bit (by decide) (by decide)
lemma fl_ren : Ren flipMatch :=
  ren_from_idx _ _ (by unfold Function.Surjective; decide) flip_bit (by decide) (by decide)
lemma ro_ren : Ren rotateMatch :=
  ren_from_idx _ _ (by unfold Function.Surjective; decide) rotate_bit (by decide) (by decide)

lemma ren_id : Ren id := ⟨fun _ _ h => h, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma ren_comp {f g : V → V} (hf : Ren f) (hg : Ren g) : Ren (f ∘ g) :=
  ⟨hf.1.comp hg.1, by simp [hf.2.1,hg.2.1], by simp [hf.2.2.1,hg.2.2.1],
    by intro x y; simp [hf.2.2.2.1,hg.2.2.2.1],
    by intro x y; simp [hf.2.2.2.2,hg.2.2.2.2]⟩

def cycleRen : List (V → V) := [id, rotateMatch, rotateMatch ∘ rotateMatch]
def labelRen : List (V → V) := cycleRen ++ cycleRen.map (flipMatch ∘ ·)
def allRen : List (V → V) := labelRen ++ labelRen.map (transpose ∘ ·)

lemma valid_all_ren (f : V → V) (h : f ∈ allRen) : Ren f := by
  have hc (g : V → V) (h : g ∈ cycleRen) : Ren g := by
    simp only [cycleRen, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ren_id
    · exact ro_ren
    · exact ren_comp ro_ren ro_ren
  have hl (g : V → V) (h : g ∈ labelRen) : Ren g := by
    rcases List.mem_append.mp h with h | h
    · exact hc _ h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact ren_comp fl_ren (hc _ hu)
  rcases List.mem_append.mp h with h | h
  · exact hl _ h
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    exact ren_comp tr_ren (hl _ hg)

lemma live_rename {f : V → V} (hf : Ren f) {k : ℕ} {s : Finset V} (h : Live k s) :
    Live k (s.image f) := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    change goals.image f = goals
    simp [goals, hf.2.1, hf.2.2.1]
  | succ k ih =>
    rcases h with h | ⟨x,y,z,r,hxy,ho,hz,rfl,ht⟩
    · exact .inl (ih h)
    · refine .inr ⟨f x,f y,f z,r.image f,fun eq => hxy (hf.1 eq),?_,?_,by simp,?_⟩
      · rcases ho with rfl | rfl
        · exact .inl (hf.2.2.2.1 _ _)
        · exact .inr (hf.2.2.2.2 _ _)
      · intro bad
        obtain ⟨u,hu,e⟩ := Finset.mem_image.mp bad
        exact hz (hf.1 e ▸ hu)
      · simpa only [Finset.image_insert] using ih ht

def pack (xs : List V) : ℕ := xs.foldr (fun x key => (1 <<< x.toNat) ||| key) 0

lemma pack_bit (xs : List V) (x : V) : (pack xs).testBit x.toNat = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [pack]
  | cons y ys ih =>
    change ((1 <<< y.toNat) ||| pack ys).testBit x.toNat = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    simp [List.mem_cons, BitVec.toNat_inj, eq_comm]

lemma pack_eq {xs ys : List V} (h : pack xs = pack ys) : xs.toFinset = ys.toFinset := by
  ext x
  simp only [List.mem_toFinset, ← pack_bit, h]

def index (xs : List (List V)) : Std.TreeSet ℕ :=
  match xs with
  | [] => ∅
  | x :: r => (index r).insert (pack x)

lemma indexed {xs : List (List V)} {key : ℕ} (h : key ∈ index xs) :
    ∃ t ∈ xs, pack t = key := by
  induction xs with
  | nil => exact (Std.TreeSet.not_mem_emptyc h).elim
  | cons t r ih =>
    rw [index, Std.TreeSet.mem_insert] at h
    rcases h with h | h
    · exact ⟨t, by simp, by simpa using h⟩
    · obtain ⟨u,hu,hkey⟩ := ih h
      exact ⟨u, by simp [hu], hkey⟩

def hits (t : Std.TreeSet ℕ) (xs : List V) : Bool :=
  allRen.any fun f => t.contains (pack (xs.map f))

lemma hit_sound {n : ℕ} {xs : List V} {tbl : List (List V)}
    (hh : hits (index tbl) xs = true) (h : Live n xs.toFinset) :
    ∃ t ∈ tbl, Live n t.toFinset := by
  obtain ⟨f,hf,ht⟩ := List.any_eq_true.mp hh
  obtain ⟨t,hm,hk⟩ := indexed (Std.TreeSet.contains_iff_mem.mp ht)
  have he := pack_eq hk
  have hl := live_rename (valid_all_ren f hf) h
  have hmap : (xs.map f).toFinset = xs.toFinset.image f := by ext x; simp
  exact ⟨t,hm,by rw [he,hmap]; exact hl⟩

def rejects (k : ℕ) (t : Std.TreeSet ℕ) (xs : List V) : Bool :=
  tooFew k xs ||
    match k with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | _+2 => hits t xs

def stable (n : ℕ) (prev states : List (List V)) : Bool :=
  let t := index prev
  states.all fun xs => decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs && (branches (k+1) xs).all (rejects (k+1) t)

lemma reject_sound {k : ℕ} {prev : List (List V)} {xs : List V}
    (nd : xs.Nodup) (h : rejects k (index prev) xs = true)
    (hs : ∀ t ∈ prev, ¬ Live k t.toFinset) : ¬ Live k xs.toFinset := by
  intro hl
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact too_few_sound nd h hl
  · cases k with
    | zero =>
      change xs.toFinset = goals at hl
      have hn : (!terminal xs) = true := h
      rw [terminal_complete hl] at hn
      contradiction
    | succ k =>
      cases k with
      | zero =>
        have h' : (!(terminal xs || leafGate xs)) = true := h
        rw [leaf_complete hl] at h'
        contradiction
      | succ k =>
        obtain ⟨t,ht,hl⟩ := hit_sound h hl
        exact hs t ht hl

lemma stable_sound {n : ℕ} {prev states : List (List V)}
    (h : stable n prev states = true)
    (hp : ∀ t ∈ prev, ¬ Live (n-1) t.toFinset) : ∀ t ∈ states, ¬ Live n t.toFinset := by
  intro xs hxs hl
  have h' := List.all_eq_true.mp h _ hxs
  obtain ⟨nd, hnext⟩ := Bool.and_eq_true_iff.mp h'
  have nd' : xs.Nodup := of_decide_eq_true nd
  cases n with
  | zero =>
    change xs.toFinset = goals at hl
    have hn : (!terminal xs) = true := hnext
    rw [terminal_complete hl] at hn
    contradiction
  | succ n =>
    cases n with
    | zero =>
      have hn : (!(terminal xs || leafGate xs)) = true := hnext
      rw [leaf_complete hl] at hn
      contradiction
    | succ k =>
      obtain ⟨hterm, hon⟩ := Bool.and_eq_true_iff.mp hnext
      rcases branches_complete nd' hl with hterm' | ⟨t, ht, hn, hl⟩
      · rw [hterm'] at hterm
        contradiction
      · exact reject_sound hn (List.all_eq_true.mp hon t ht) hp hl

-- The rows are proposed exclusions, grouped by the remaining gate count.
-- Each proposed exclusion is checked against every admissible next pool.
set_option maxRecDepth 12000 in
def certTable : List (List (List V)) := [
    [],
    [],
    [
      [79,186,273,484]
    ],
    [
      [79,186,273,484], [1,79,186,272,484], [1,79,186,273,484], [7,73,186,273,484], [7,79,186,273,484], [7,121,146,273,492], [17,79,186,257,484], [17,79,186,273,484],
      [79,121,186,273,484], [79,186,279,345,484], [79,186,311,473,484]
    ],
    [
      [1,79,186,272,484], [7,73,186,273,484], [1,7,73,186,272,484], [1,7,73,186,273,484], [1,7,79,186,272,484], [1,16,79,186,256,484], [1,16,79,186,257,484], [1,56,79,146,272,484],
      [1,56,79,146,273,484], [1,56,79,186,272,484], [1,56,207,272,292,466], [1,79,186,272,316,484], [1,79,186,308,464,484], [1,79,186,308,466,484], [1,79,186,316,466,484], [1,79,186,316,467,484],
      [2,56,73,151,273,484], [7,17,73,186,257,484], [7,17,73,186,272,484], [7,17,73,186,273,484], [7,56,73,146,273,484], [7,56,73,186,273,484], [7,56,201,273,292,466], [7,73,79,186,272,484],
      [7,73,121,186,273,484], [7,73,186,272,273,484], [7,73,186,273,316,484], [7,73,186,279,345,484], [7,73,186,309,465,484], [7,73,186,311,473,484], [7,73,186,317,467,484], [7,79,89,186,272,484],
      [7,79,121,186,272,484], [7,79,186,272,345,484], [7,79,186,308,473,484]
    ],
    [
      [7,73,186,272,484], [1,7,73,186,272,484], [1,16,79,186,256,484], [1,56,79,146,272,484], [1,56,207,292,316,466], [1,79,186,316,466,484], [7,23,73,186,272,484], [7,56,73,146,273,484],
      [7,73,79,186,272,484], [7,73,121,186,272,484], [7,73,186,272,279,484], [7,73,186,308,473,484], [121,151,295,316,457,466], [1,7,16,73,186,256,484], [1,7,16,73,186,257,484], [1,7,16,73,186,272,484],
      [1,7,16,79,186,256,484], [1,7,56,73,146,272,484], [1,7,56,73,146,273,484], [1,7,56,73,186,272,484], [1,7,56,79,146,272,484], [1,7,56,201,272,292,466], [1,7,73,186,272,316,484], [1,7,73,186,308,464,484],
      [1,7,73,186,308,466,484], [1,7,73,186,316,466,484], [1,7,73,186,316,467,484], [1,7,79,186,316,466,484], [1,16,79,186,257,292,448], [1,16,79,186,292,448,484], [1,16,79,186,292,449,484], [1,16,79,186,292,457,484],
      [1,17,79,186,292,448,484], [1,32,79,146,272,316,448], [1,56,79,146,272,292,448], [1,56,79,146,272,292,484], [1,56,79,146,272,316,484], [1,56,79,146,273,292,448], [1,56,79,146,308,464,484], [1,56,79,146,308,466,484],
      [1,56,79,146,312,402,484], [1,56,79,146,312,466,484], [1,56,79,146,316,466,484], [1,56,79,146,316,467,484], [1,56,79,186,292,402,484], [1,56,79,186,292,466,484], [1,56,79,186,292,467,484], [1,56,79,186,293,466,484],
      [1,56,79,186,316,466,484], [2,56,73,151,273,292,448], [7,17,56,73,146,257,484], [7,17,56,73,146,273,484], [7,17,73,186,272,292,448], [7,17,73,186,273,292,448], [7,17,73,186,292,448,484], [7,17,73,186,292,449,484],
      [7,17,73,186,292,457,484], [7,17,73,186,292,464,484], [7,17,73,186,292,465,484], [7,17,73,186,292,466,484], [7,17,79,186,292,448,484], [7,17,121,146,264,292,448], [7,17,121,146,292,448,492], [7,17,121,146,292,456,492],
      [7,23,73,186,292,473,484], [7,56,73,121,146,273,484], [7,56,73,146,273,292,448], [7,56,73,146,273,292,484], [7,56,73,146,273,295,484], [7,56,73,146,279,345,484], [7,56,73,146,309,465,484], [7,56,73,146,311,473,484],
      [7,56,73,146,377,407,484], [7,56,73,186,293,467,484], [7,56,79,186,329,402,484], [7,57,73,186,293,466,484], [7,57,79,186,292,466,484], [7,73,79,186,272,316,484], [7,73,79,186,308,464,484], [7,73,79,186,308,466,484],
      [7,79,121,186,316,466,484], [7,121,146,293,316,457,466], [7,121,151,295,316,457,466]
    ],
    [
      [1,56,207,292,466], [7,73,186,272,484], [1,16,79,186,292,448], [1,17,79,186,292,448], [7,17,73,186,292,448], [7,17,79,186,292,448], [7,17,121,146,292,456], [7,73,186,272,316,484],
      [7,73,186,308,464,484], [7,73,186,308,466,484], [1,7,16,73,186,256,484], [1,7,56,73,146,272,484], [1,7,56,201,292,316,466], [1,7,73,186,316,466,484], [1,16,79,186,292,293,448], [1,16,79,186,292,295,448],
      [1,16,79,186,292,448,484], [1,32,79,146,316,448,466], [1,56,79,146,272,292,448], [1,56,79,146,292,402,484], [1,56,79,146,292,464,484], [1,56,79,146,292,466,484], [1,56,79,146,292,467,484], [1,56,79,146,293,466,484],
      [1,56,79,146,316,466,484], [1,56,79,186,292,466,484], [1,56,111,146,292,448,466], [7,17,73,186,292,293,448], [7,17,73,186,292,295,448], [7,17,73,186,292,308,448], [7,17,73,186,292,309,448], [7,17,73,186,292,316,448],
      [7,17,73,186,292,448,484], [7,17,121,146,292,300,448], [7,17,121,186,292,448,457], [7,23,73,186,292,448,473], [7,23,73,186,292,464,484], [7,33,73,146,316,448,466], [7,56,73,146,273,292,448], [7,56,73,146,293,467,484],
      [7,56,73,186,293,466,484], [7,56,73,186,295,464,484], [7,56,73,207,292,316,466], [7,56,89,151,292,457,466], [7,56,105,151,292,457,466], [7,56,201,207,292,316,466], [7,73,79,186,316,466,484], [7,73,121,151,316,466,484],
      [7,73,121,186,316,466,484], [7,79,121,186,292,466,484], [7,121,146,295,316,457,466], [1,7,16,56,73,146,256,484], [1,7,16,56,73,146,257,484], [1,7,16,56,73,186,256,484], [1,7,16,73,186,257,292,448], [1,7,16,73,186,272,292,448],
      [1,7,16,73,186,292,448,484], [1,7,16,73,186,292,449,484], [1,7,16,73,186,292,457,484], [1,7,16,73,186,292,464,484], [1,7,16,73,186,292,466,484], [1,7,16,79,186,292,448,484], [1,7,17,73,186,292,448,484], [1,7,32,73,146,272,316,448],
      [1,7,56,73,146,272,292,448], [1,7,56,73,146,272,292,484], [1,7,56,73,146,272,316,484], [1,7,56,73,146,273,292,448], [1,7,56,73,146,308,464,484], [1,7,56,73,146,308,466,484], [1,7,56,73,146,312,402,484], [1,7,56,73,146,312,466,484],
      [1,7,56,73,146,316,466,484], [1,7,56,73,146,316,467,484], [1,7,56,73,186,292,402,484], [1,7,56,73,186,292,466,484], [1,7,56,73,186,292,467,484], [1,7,56,73,186,293,466,484], [1,7,56,73,186,316,466,484], [1,7,56,79,146,272,292,448],
      [1,7,56,79,146,316,466,484], [1,7,56,79,186,292,466,484], [1,7,121,146,292,316,457,466], [1,17,56,79,146,292,448,484], [1,56,57,79,146,292,466,484], [1,56,79,121,146,292,466,484], [1,56,79,146,186,292,448,484], [1,56,79,146,186,292,449,484],
      [1,56,79,146,186,292,457,484], [1,56,79,146,186,292,466,484], [1,56,79,146,272,292,316,448], [1,56,79,146,292,308,448,464], [1,56,79,146,292,308,448,466], [1,56,79,146,292,316,448,466], [1,56,79,146,292,316,448,467], [1,56,79,146,292,316,449,466],
      [1,56,79,146,292,316,457,466], [1,56,79,146,292,316,466,484], [2,17,56,73,151,292,448,484], [7,17,56,73,146,257,292,448], [7,17,56,73,146,273,292,448], [7,17,56,73,146,292,448,484], [7,17,56,73,146,292,449,484], [7,17,56,73,146,292,457,484],
      [7,17,56,73,146,292,465,484], [7,17,56,73,186,292,448,484], [7,17,73,121,186,292,448,484], [7,17,121,146,292,316,448,457], [7,23,56,73,146,292,473,484], [7,23,56,73,146,308,457,484], [7,23,56,73,186,292,457,484], [7,23,73,89,186,292,448,484],
      [7,23,73,121,186,292,448,484], [7,23,121,146,292,316,448,457], [7,56,73,79,146,308,464,484], [7,56,73,79,146,308,466,484], [7,56,73,79,186,292,402,484], [7,56,73,79,186,316,466,484], [7,56,73,121,146,273,292,448], [7,56,73,121,146,293,466,484],
      [7,56,73,146,279,292,345,448], [7,56,73,146,292,311,448,473], [7,56,73,146,292,311,457,464], [7,56,73,146,293,316,449,466], [7,56,73,146,293,316,457,466], [7,56,73,147,186,292,449,484], [7,56,73,147,186,292,457,484], [7,56,73,147,186,293,448,484],
      [7,56,73,147,292,316,449,466], [7,56,73,147,292,316,457,466], [7,56,73,147,293,316,448,466], [7,56,73,151,186,295,457,484], [7,56,73,151,295,316,457,466], [7,56,73,151,316,457,466,484], [7,56,73,186,295,457,466,484], [7,56,79,121,186,292,466,484],
      [7,56,79,186,292,457,466,484], [7,56,121,151,292,295,457,466], [7,56,121,151,292,457,466,484]
    ],
    [
      [1,7,56,201,292,466], [1,16,79,186,292,448], [1,32,79,146,316,448], [1,56,111,146,292,448], [7,17,73,186,292,448], [7,33,73,146,316,448], [7,56,73,207,292,466], [7,56,201,207,292,466],
      [7,56,201,292,316,466], [7,73,186,316,466,484], [1,7,16,73,186,292,448], [1,7,16,79,186,292,448], [1,7,17,73,186,292,448], [1,17,56,79,146,292,448], [1,56,79,146,186,292,448], [1,56,79,146,292,308,448],
      [1,56,79,146,292,316,448], [1,56,79,146,292,317,448], [1,56,79,146,292,449,466], [1,56,79,146,292,449,484], [1,56,79,146,292,457,466], [1,56,79,146,292,457,484], [1,56,79,146,292,466,484], [2,17,56,73,151,292,448],
      [7,17,56,73,146,292,448], [7,17,56,73,186,292,448], [7,17,73,121,186,292,448], [7,23,73,89,186,292,448], [7,23,73,121,186,292,448], [7,23,73,186,292,448,464], [7,39,73,146,316,448,466], [7,56,73,146,292,457,486],
      [7,56,73,146,293,449,484], [7,56,73,146,293,457,484], [7,56,73,146,293,466,484], [7,56,73,146,294,457,484], [7,56,73,146,294,457,486], [7,56,73,147,292,449,466], [7,56,73,147,292,457,466], [7,56,73,150,292,457,466],
      [7,56,73,151,300,448,466], [7,56,73,151,316,466,484], [7,56,73,186,292,402,484], [7,56,73,186,295,466,484], [7,56,73,186,316,466,484], [7,56,121,151,292,457,466], [1,7,16,56,73,146,256,484], [1,7,16,73,186,292,293,448],
      [1,7,16,73,186,292,295,448], [1,7,16,73,186,292,308,448], [1,7,16,73,186,292,316,448], [1,7,16,73,186,292,448,484], [1,7,32,73,146,316,448,466], [1,7,56,73,146,272,292,448], [1,7,56,73,146,292,402,484], [1,7,56,73,146,292,464,484],
      [1,7,56,73,146,292,466,484], [1,7,56,73,146,292,467,484], [1,7,56,73,146,293,466,484], [1,7,56,73,146,316,466,484], [1,7,56,73,186,292,466,484], [1,7,56,79,146,292,466,484], [1,7,56,79,146,316,448,484], [1,7,56,105,146,292,448,466],
      [1,7,56,121,146,292,457,466], [1,32,56,79,146,292,448,466], [1,56,57,79,146,292,448,466], [1,56,57,79,146,292,448,484], [1,56,79,121,146,292,448,466], [1,56,79,121,146,292,448,484], [1,56,79,146,186,292,316,448], [1,56,79,146,186,292,448,484],
      [1,56,79,146,292,316,448,466], [2,7,121,146,292,316,448,457], [2,56,73,121,151,292,448,484], [7,17,56,73,146,292,293,448], [7,17,56,73,146,292,295,448], [7,17,56,73,146,292,309,448], [7,17,56,73,146,292,448,484], [7,17,56,73,151,292,448,466],
      [7,20,56,73,146,292,448,457], [7,23,56,73,146,292,448,473], [7,23,56,73,146,292,457,464], [7,23,56,73,146,292,457,484], [7,23,56,73,146,292,464,484], [7,23,56,73,146,308,448,484], [7,23,56,73,146,316,448,484], [7,23,56,73,186,292,448,457],
      [7,23,56,73,186,292,448,484], [7,23,56,89,146,292,448,457], [7,23,56,121,146,292,448,457], [7,23,73,121,146,292,316,448], [7,39,56,73,146,292,457,466], [7,56,73,79,146,292,464,484], [7,56,73,79,146,316,466,484], [7,56,73,79,186,292,466,484],
      [7,56,73,111,146,292,448,466], [7,56,73,121,146,292,450,484], [7,56,73,121,146,292,450,486], [7,56,73,121,146,292,464,484], [7,56,73,121,146,295,457,484], [7,56,73,121,146,295,466,484], [7,56,73,121,147,292,448,466], [7,56,73,121,150,292,448,466],
      [7,56,73,121,151,292,402,448], [7,56,73,121,151,292,457,466], [7,56,73,121,151,292,466,484], [7,56,73,121,186,292,466,484], [7,56,73,146,295,316,457,466], [7,56,73,146,295,316,457,484], [7,56,73,151,186,292,457,466], [7,56,73,151,186,292,457,484],
      [7,56,73,151,186,292,466,484], [7,56,73,151,186,295,448,484], [7,56,73,151,186,316,448,484], [7,56,73,151,292,316,457,466], [7,56,73,151,295,316,448,466], [7,56,73,151,316,448,466,484], [1,7,16,56,73,146,256,292,448], [1,7,16,56,73,146,256,292,484],
      [1,7,16,56,73,146,257,292,448], [1,7,16,56,73,146,292,448,484], [1,7,16,56,73,146,292,449,484], [1,7,16,56,73,146,292,457,484], [1,7,16,56,73,186,292,448,484], [1,7,17,56,73,146,292,448,484], [1,7,56,57,73,146,292,466,484], [1,7,56,73,121,146,292,466,484],
      [1,7,56,73,146,186,292,448,484], [1,7,56,73,146,186,292,449,484], [1,7,56,73,146,186,292,457,484], [1,7,56,73,146,186,292,466,484], [1,7,56,73,146,272,292,316,448], [1,7,56,73,146,292,308,448,464], [1,7,56,73,146,292,308,448,466], [1,7,56,73,146,292,316,448,466],
      [1,7,56,73,146,292,316,448,467], [1,7,56,73,146,292,316,449,466], [1,7,56,73,146,292,316,457,466], [1,7,56,73,146,292,316,466,484], [1,7,56,79,146,186,292,448,484], [1,7,56,79,146,292,316,448,466], [7,17,56,73,121,146,292,448,484], [7,23,56,73,89,146,292,448,484],
      [7,23,56,73,121,146,292,448,484], [7,23,56,73,146,292,308,448,457], [7,23,56,73,146,292,316,448,457], [7,56,73,79,121,146,292,466,484], [7,56,73,79,146,186,292,457,484], [7,56,73,79,146,292,316,457,466], [7,56,73,79,146,292,316,466,484], [7,56,73,121,146,151,292,457,484],
      [7,56,73,121,146,292,295,457,466], [7,56,73,121,146,292,295,466,484], [7,56,73,121,151,292,316,448,466]
    ],
    [
      [7,56,201,292,466], [1,56,79,146,292,448], [7,39,73,146,316,448], [1,7,16,73,186,292,448], [1,7,32,73,146,316,448], [1,7,56,105,146,292,448], [1,32,56,79,146,292,448], [1,56,57,79,146,292,448],
      [1,56,79,121,146,292,448], [1,56,79,146,186,292,448], [1,56,79,146,292,316,448], [2,56,73,121,151,292,448], [2,56,73,151,292,448,484], [7,17,56,73,146,292,448], [7,20,56,73,146,292,448], [7,23,56,73,186,292,448],
      [7,56,73,111,146,292,448], [7,56,73,121,146,292,450], [7,56,73,121,150,292,448], [7,56,73,146,292,449,466], [7,56,73,146,292,449,484], [7,56,73,146,292,450,457], [7,56,73,146,292,450,484], [7,56,73,146,292,450,486],
      [7,56,73,146,295,457,484], [7,56,73,146,295,466,484], [7,56,73,151,292,457,466], [7,56,73,151,292,466,484], [7,56,73,186,292,466,484], [1,7,16,56,73,146,292,448], [1,7,16,56,73,186,292,448], [1,7,17,56,73,146,292,448],
      [1,7,56,73,146,186,292,448], [1,7,56,73,146,292,308,448], [1,7,56,73,146,292,316,448], [1,7,56,73,146,292,317,448], [1,7,56,73,146,292,449,466], [1,7,56,73,146,292,449,484], [1,7,56,73,146,292,457,466], [1,7,56,73,146,292,457,484],
      [1,7,56,73,146,292,466,484], [1,7,56,79,146,186,292,448], [1,7,56,79,146,292,316,448], [1,7,56,121,146,292,448,457], [2,7,56,73,146,292,457,484], [2,7,56,121,146,292,448,457], [7,17,56,73,121,146,292,448], [7,23,56,73,89,146,292,448],
      [7,23,56,73,121,146,292,448], [7,23,56,73,146,292,308,448], [7,23,56,73,146,292,316,448], [7,23,56,73,146,292,448,457], [7,23,56,73,146,292,448,464], [7,23,56,73,146,292,448,484], [7,39,56,73,146,292,448,457], [7,39,56,73,146,292,448,466],
      [7,56,73,79,146,292,457,466], [7,56,73,79,146,292,457,484], [7,56,73,79,146,292,466,484], [7,56,73,121,146,292,457,466], [7,56,73,121,146,292,457,484], [7,56,73,121,146,292,466,484], [7,56,73,121,151,186,292,448], [7,56,73,121,151,292,448,466],
      [7,56,73,121,186,292,448,466], [7,56,73,146,292,457,466,484], [1,7,16,56,73,146,256,292,448], [1,7,16,56,73,146,292,293,448], [1,7,16,56,73,146,292,295,448], [1,7,16,56,73,146,292,448,484], [1,7,32,56,73,146,292,448,466], [1,7,56,57,73,146,292,448,466],
      [1,7,56,57,73,146,292,448,484], [1,7,56,73,121,146,292,448,466], [1,7,56,73,121,146,292,448,484], [1,7,56,73,146,186,292,316,448], [1,7,56,73,146,186,292,448,484], [1,7,56,73,146,292,316,448,466], [2,7,56,73,121,146,292,448,484], [2,7,56,73,146,292,316,448,457],
      [7,56,73,79,121,146,292,448,466], [7,56,73,79,121,146,292,448,484], [7,56,73,79,146,186,292,448,484], [7,56,73,79,146,292,316,448,466], [7,56,73,121,146,151,292,295,448], [7,56,73,121,146,292,295,448,466]
    ],
    [
      [1,56,79,146,292,448], [2,56,73,151,292,448], [7,56,73,146,292,450], [1,7,56,73,146,292,448], [1,7,56,79,146,292,448], [7,23,56,73,146,292,448], [7,39,56,73,146,292,448], [7,56,73,146,292,457,466],
      [7,56,73,146,292,457,484], [1,7,16,56,73,146,292,448], [1,7,32,56,73,146,292,448], [1,7,56,57,73,146,292,448], [1,7,56,73,121,146,292,448], [1,7,56,73,146,186,292,448], [1,7,56,73,146,292,316,448], [2,7,56,73,121,146,292,448],
      [2,7,56,73,146,292,316,448], [2,7,56,73,146,292,448,484], [7,56,73,79,121,146,292,448], [7,56,73,79,146,186,292,448], [7,56,73,79,146,292,316,448], [7,56,73,121,146,151,292,448], [7,56,73,121,146,292,295,448], [7,56,73,121,146,292,316,448]
    ],
    [
      [1,7,56,73,146,292,448], [2,7,56,73,146,292,448], [7,56,73,79,146,292,448], [7,56,73,121,146,292,448]
    ],
    [
      [7,56,73,146,292,448]
    ]
  ]

def layer (k : ℕ) : List (List V) := certTable.getD k []

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_0 : stable 0 (layer 0) (layer 0) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_1 : stable 1 (layer 0) (layer 1) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_2 : stable 2 (layer 1) (layer 2) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_3 : stable 3 (layer 2) (layer 3) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_4 : stable 4 (layer 3) (layer 4) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_5 : stable 5 (layer 4) (layer 5) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_6 : stable 6 (layer 5) (layer 6) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_7 : stable 7 (layer 6) (layer 7) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_8 : stable 8 (layer 7) (layer 8) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_9 : stable 9 (layer 8) (layer 9) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_10 : stable 10 (layer 9) (layer 10) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma layer_11 : stable 11 (layer 10) (layer 11) = true := by decide +kernel

lemma layers_stable : ∀ i : Fin 12, stable i.val (layer (i.val-1)) (layer i.val) = true := by
  intro i
  fin_cases i
  · exact layer_0
  · exact layer_1
  · exact layer_2
  · exact layer_3
  · exact layer_4
  · exact layer_5
  · exact layer_6
  · exact layer_7
  · exact layer_8
  · exact layer_9
  · exact layer_10
  · exact layer_11

lemma exclusions (n : ℕ) (hn : n ≤ 11) : ∀ xs ∈ layer n, ¬ Live n xs.toFinset := by
  induction n with
  | zero => simp [layer, certTable]
  | succ n ih =>
    exact stable_sound (layers_stable ⟨n+1, by omega⟩) (ih (by omega))

lemma core_no : ¬ Live 11 base := by
  have h := exclusions 11 (by decide) [7,56,73,146,292,448] (by decide)
  have e : ([7,56,73,146,292,448] : List V).toFinset = base := by decide
  exact e ▸ h

end PEqualNP.Outside.L_clb_160

theorem PEqualNP.Outside.L_clb_160 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 13 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (854 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((854 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) := by
  rintro ⟨C, hm, hs, _, j, _, hA, hB⟩
  obtain ⟨n,av,hcost,hMade,ha,hb⟩ := PEqualNP.Outside.L_clb_160.compile_pair C j hm hA hB
  have hgoals : PEqualNP.Outside.L_clb_160.goals ⊆ av := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  obtain ⟨s, hsub, hl⟩ := PEqualNP.Outside.L_clb_160.compress hMade hgoals (show PEqualNP.Outside.L_clb_160.Live 0 _ from rfl)
  exact PEqualNP.Outside.L_clb_160.core_no (PEqualNP.Outside.L_clb_160.live_from_core hsub
    (PEqualNP.Outside.L_clb_160.live_pad hl (by omega)))
