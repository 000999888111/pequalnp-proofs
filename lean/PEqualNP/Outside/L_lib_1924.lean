import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1924_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover

abbrev RawVec (t k : Nat) (j : Fin k) : List Bool :=
  List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false, true]

def Legal (n : Nat) (C : Circuit) : Prop :=
  FanInTwo C ∧ ReadsBack n C

def Joined (t k : Nat) (x y : Fin k → Bool) : Prop :=
  ∃ C : Circuit, Legal (t + 2) C ∧ C.size ≤ t ∧ ∃ a b : Fin (t + 2 + C.size), ∀ r : Fin k,
    let w := C.wires (RawVec t k r)
    w.getD a.val false = x r ∧ w.getD b.val false = y r

def EligibleAt (t k : Nat) (v : Fin k) : Prop :=
  (∃ i : Fin t, v.val.testBit i.val = false) ∧
  (∀ i : Fin t, Nat.xor v.val (2 ^ i.val) < k)

def Eligible (t k : Nat) (x : Fin k → Bool) : Prop :=
  ∃ v : Fin k, EligibleAt t k v ∧ ∀ j : Fin k, x j = decide (j = v)

def deltaFn {k : Nat} (v : Fin k) : Fin k → Bool :=
  fun j => decide (j = v)

def Computes (t k : Nat) (C : Circuit) : Prop :=
  Legal (2 * k) C ∧ ∀ x y : Fin k → Bool,
    C.eval (List.ofFn x ++ List.ofFn y) =
      @decide (Eligible t k x ∧ Joined t k x y) (Classical.propDecidable _)

lemma testBit_eq_mod_two (n j : Nat) : n.testBit j = decide ((n / 2 ^ j) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hcases : (n / 2 ^ j) % 2 = 0 ∨ (n / 2 ^ j) % 2 = 1 := by omega
  rcases hcases with h | h <;> simp [h]

lemma testBit_eq_false_of_lt_pow {n m i : Nat} (hn : n < 2 ^ m) (hi : m ≤ i) :
    n.testBit i = false := by
  rw [testBit_eq_mod_two]
  have hpow : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  have hdiv : n / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hn hpow)
  simp [hdiv]

lemma testBit_xor_two_pow (v i j : Nat) :
    (Nat.xor v (2 ^ i)).testBit j = if i = j then !(v.testBit j) else v.testBit j := by
  change (v ^^^ 2 ^ i).testBit j = _
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma eq_of_testBit_lt {t a b : Nat} (ha : a < 2 ^ t) (hb : b < 2 ^ t)
    (h : ∀ i : Fin t, a.testBit i.val = b.testBit i.val) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < t
  · exact h ⟨j, hj⟩
  · rw [testBit_eq_false_of_lt_pow ha (by omega), testBit_eq_false_of_lt_pow hb (by omega)]

lemma testBit_mul_pow_add {u r d j : Nat} (hr : r < 2 ^ d) :
    (u * 2 ^ d + r).testBit j = if j < d then r.testBit j else u.testBit (j - d) := by
  rw [testBit_eq_mod_two]
  split_ifs with hj
  · rw [testBit_eq_mod_two]
    have hsplit : 2 ^ d = 2 ^ j * (2 * 2 ^ (d - 1 - j)) := by
      have he : d = j + (1 + (d - 1 - j)) := by omega
      conv_lhs => rw [he, pow_add, pow_add, pow_one]
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hdiv : (u * 2 ^ d + r) / 2 ^ j = u * (2 * 2 ^ (d - 1 - j)) + r / 2 ^ j := by
      have hrew : u * 2 ^ d + r = r + 2 ^ j * (u * (2 * 2 ^ (d - 1 - j))) := by
        rw [hsplit]; ring
      rw [hrew, Nat.add_mul_div_left _ _ hpos, add_comm]
    rw [hdiv]
    have hmod : (u * (2 * 2 ^ (d - 1 - j)) + r / 2 ^ j) % 2 = (r / 2 ^ j) % 2 := by
      have hrew : u * (2 * 2 ^ (d - 1 - j)) + r / 2 ^ j = r / 2 ^ j + 2 * (u * 2 ^ (d - 1 - j)) := by
        ring
      rw [hrew, Nat.add_mul_mod_self_left]
    rw [hmod]
  · rw [testBit_eq_mod_two]
    have hsplit : 2 ^ j = 2 ^ d * 2 ^ (j - d) := by
      have he : j = d + (j - d) := by omega
      conv_lhs => rw [he, pow_add]
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    have hdiv1 : (u * 2 ^ d + r) / 2 ^ d = u := by
      rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr, zero_add]
    rw [hsplit, ← Nat.div_div_eq_div_mul, hdiv1]

lemma mod_pow_succ_eq (v d : Nat) :
    v % 2 ^ (d + 1) = (if v.testBit d then 1 else 0) * 2 ^ d + v % 2 ^ d := by
  have h1 : v % 2 ^ (d + 1) < 2 ^ (d + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : (if v.testBit d then 1 else 0) * 2 ^ d + v % 2 ^ d < 2 ^ (d + 1) := by
    have hlt := Nat.mod_lt v (Nat.two_pow_pos d)
    rw [pow_succ']
    cases v.testBit d <;> simp <;> omega
  apply eq_of_testBit_lt (t := d + 1) h1 h2
  intro i
  rw [testBit_mul_pow_add (Nat.mod_lt v (Nat.two_pow_pos d))]
  have hv_mod : ∀ (m j : Nat), (v % 2 ^ m).testBit j = if j < m then v.testBit j else false := by
    intro m j
    have hq := Nat.div_add_mod v (2 ^ m)
    have hlt := Nat.mod_lt v (Nat.two_pow_pos m)
    by_cases hjm : j < m
    · rw [if_pos hjm]
      have htb := testBit_mul_pow_add (u := v / 2 ^ m) (r := v % 2 ^ m) (d := m) (j := j) hlt
      rw [mul_comm (v / 2 ^ m), hq, if_pos hjm] at htb
      exact htb.symm
    · rw [if_neg hjm]
      exact testBit_eq_false_of_lt_pow hlt (by omega)
  rw [hv_mod (d + 1) i.val, if_pos i.isLt]
  by_cases hi : i.val < d
  · rw [if_pos hi, hv_mod d i.val, if_pos hi]
  · have hieq : i.val = d := by omega
    rw [if_neg hi, hieq, Nat.sub_self]
    cases hvd : v.testBit d <;> simp

lemma swap_index_eq_xor (v d : Nat) :
    (2 * (v / 2 ^ (d + 1)) + if v.testBit d then 0 else 1) * 2 ^ d + v % 2 ^ d =
      Nat.xor v (2 ^ d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_mul_pow_add (Nat.mod_lt v (Nat.two_pow_pos d)), testBit_xor_two_pow]
  by_cases hj : j < d
  · rw [if_pos hj, if_neg (by omega : d ≠ j)]
    have hq := Nat.div_add_mod v (2 ^ d)
    have htb := testBit_mul_pow_add (u := v / 2 ^ d) (r := v % 2 ^ d) (d := d) (j := j)
      (Nat.mod_lt v (Nat.two_pow_pos d))
    rw [mul_comm (v / 2 ^ d), hq, if_pos hj] at htb
    exact htb.symm
  · rw [if_neg hj]
    by_cases hjd : d = j
    · subst hjd
      rw [if_pos rfl, Nat.sub_self]
      rw [testBit_eq_mod_two, pow_zero, Nat.div_one]
      cases hvd : v.testBit d <;> simp [Nat.mul_add_mod]
    · rw [if_neg hjd]
      have hpos : 1 ≤ j - d := by omega
      have htb1 : (2 * (v / 2 ^ (d + 1)) + if v.testBit d then 0 else 1).testBit (j - d) =
          (v / 2 ^ (d + 1)).testBit (j - d - 1) := by
        have hlt1 : (if v.testBit d then 0 else 1) < 2 ^ 1 := by cases v.testBit d <;> simp
        have hrew : 2 * (v / 2 ^ (d + 1)) + (if v.testBit d then 0 else 1) =
            (v / 2 ^ (d + 1)) * 2 ^ 1 + (if v.testBit d then 0 else 1) := by ring
        rw [hrew, testBit_mul_pow_add hlt1, if_neg (by omega)]
      rw [htb1]
      have hq := Nat.div_add_mod v (2 ^ (d + 1))
      have htb2 := testBit_mul_pow_add (u := v / 2 ^ (d + 1)) (r := v % 2 ^ (d + 1))
        (d := d + 1) (j := j) (Nat.mod_lt v (Nat.two_pow_pos (d + 1)))
      rw [mul_comm (v / 2 ^ (d + 1)), hq, if_neg (by omega)] at htb2
      have hsub : j - (d + 1) = j - d - 1 := by omega
      rw [hsub] at htb2
      exact htb2.symm

lemma zero_eligibleAt {t k : Nat} (ht : 2 ≤ t) (hk1 : 2 ^ (t - 1) < k) :
    EligibleAt t k ⟨0, Nat.zero_lt_of_lt hk1⟩ := by
  refine ⟨⟨⟨0, by omega⟩, by simp⟩, fun i => ?_⟩
  have hxor : Nat.xor 0 (2 ^ i.val) = 2 ^ i.val := by
    change 0 ^^^ 2 ^ i.val = 2 ^ i.val
    simp
  rw [hxor]
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : i.val ≤ t - 1)) hk1

lemma rawVec_length (t k : Nat) (r : Fin k) : (RawVec t k r).length = t + 2 := by
  simp [RawVec]

lemma rawVec_getD_lt (t k : Nat) (r : Fin k) {i : Nat} (hi : i < t) :
    (RawVec t k r).getD i false = r.val.testBit i := by
  simp only [RawVec, List.getD_eq_getElem?_getD]
  have hlen : (List.ofFn (fun j : Fin t => r.val.testBit j.val)).length = t := List.length_ofFn
  rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem_ofFn, Option.getD_some]

lemma rawVec_getD_false (t k : Nat) (r : Fin k) : (RawVec t k r).getD t false = false := by
  simp only [RawVec, List.getD_eq_getElem?_getD]
  have hlen : (List.ofFn (fun j : Fin t => r.val.testBit j.val)).length = t := List.length_ofFn
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

lemma rawVec_getD_true (t k : Nat) (r : Fin k) : (RawVec t k r).getD (t + 1) false = true := by
  simp only [RawVec, List.getD_eq_getElem?_getD]
  have hlen : (List.ofFn (fun j : Fin t => r.val.testBit j.val)).length = t := List.length_ofFn
  rw [List.getElem?_append_right (by omega), hlen]
  have hsub : t + 1 - t = 1 := by omega
  rw [hsub]
  rfl

def stepWires (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

def stepDepths (d : List Nat) (g : Gate) : List Nat :=
  d ++ [(g.inputs.map (fun i => d.getD i 0)).foldr max 0 + 1]

lemma foldl_stepWires_len_prefix (gs : List Gate) :
    ∀ w : List Bool, (gs.foldl stepWires w).length = w.length + gs.length ∧
      ∀ i < w.length, (gs.foldl stepWires w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w; exact ⟨by simp, fun _ _ => rfl⟩
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons, List.length_cons]
    rcases ih (stepWires w g) with ⟨hlen, hpref⟩
    have hstep : (stepWires w g).length = w.length + 1 := by simp [stepWires]
    refine ⟨by omega, fun i hi => ?_⟩
    rw [hpref i (by omega)]
    simp only [stepWires, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma foldl_stepDepths_len_prefix (gs : List Gate) :
    ∀ d : List Nat, (gs.foldl stepDepths d).length = d.length + gs.length ∧
      ∀ i < d.length, (gs.foldl stepDepths d).getD i 0 = d.getD i 0 := by
  induction gs with
  | nil => intro d; exact ⟨by simp, fun _ _ => rfl⟩
  | cons g gs ih =>
    intro d
    simp only [List.foldl_cons, List.length_cons]
    rcases ih (stepDepths d g) with ⟨hlen, hpref⟩
    have hstep : (stepDepths d g).length = d.length + 1 := by simp [stepDepths]
    refine ⟨by omega, fun i hi => ?_⟩
    rw [hpref i (by omega)]
    simp only [stepDepths, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma wires_len (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size :=
  (foldl_stepWires_len_prefix C.gates x).1

lemma wires_getD_input (C : Circuit) (x : List Bool) {i : Nat} (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false :=
  (foldl_stepWires_len_prefix C.gates x).2 i hi

lemma depths_len (C : Circuit) (n : Nat) :
    (C.depths n).length = n + C.size := by
  have h := (foldl_stepDepths_len_prefix C.gates (List.replicate n 0)).1
  change (C.gates.foldl stepDepths (List.replicate n 0)).length = n + C.gates.length
  simpa using h

lemma depths_getD_input (C : Circuit) (n : Nat) {i : Nat} (hi : i < n) :
    (C.depths n).getD i 0 = 0 := by
  have h := (foldl_stepDepths_len_prefix C.gates (List.replicate n 0)).2 i (by simp [hi])
  change (C.depths n).getD i 0 = (List.replicate n 0).getD i 0 at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]),
    List.getElem_replicate, Option.getD_some]

lemma list_split_at {α : Type} (l : List α) {j : Nat} (hj : j < l.length) :
    l = l.take j ++ l[j]'hj :: l.drop (j + 1) := by
  have h1 : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  have h2 : l.drop j = l[j]'hj :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
  rw [h2] at h1
  exact h1

lemma gateAt_eq_getElem (C : Circuit) {j : Nat} (hj : j < C.gates.length) :
    gateAt C j = C.gates[j]'hj := by
  simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

lemma wires_getD_gate (C : Circuit) (n : Nat) (x : List Bool) (hx : x.length = n)
    (hrb : ReadsBack n C) {j : Nat} (hj : j < C.size) :
    (C.wires x).getD (n + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map (fun i => (C.wires x).getD i false)) := by
  have hj' : j < C.gates.length := hj
  set g := C.gates[j]'hj'
  have hg : gateAt C j = g := gateAt_eq_getElem C hj'
  rw [hg]
  have hsplit := list_split_at C.gates hj'
  have hw_eq : C.wires x = (C.gates.drop (j + 1)).foldl stepWires
      (stepWires ((C.gates.take j).foldl stepWires x) g) := by
    change C.gates.foldl stepWires x = _
    conv_lhs => rw [hsplit, List.foldl_append, List.foldl_cons]
  set w0 := (C.gates.take j).foldl stepWires x
  have hw0_len : w0.length = n + j := by
    have h1 : w0.length = x.length + (C.gates.take j).length :=
      (foldl_stepWires_len_prefix (C.gates.take j) x).1
    have h2 : (C.gates.take j).length = j := List.length_take_of_le (by omega)
    omega
  have hpref0 : ∀ i < n + j, (C.wires x).getD i false = w0.getD i false := by
    intro i hi
    rw [hw_eq]
    have h1 := (foldl_stepWires_len_prefix (C.gates.drop (j + 1)) (stepWires w0 g)).2 i
      (by simp [stepWires]; omega)
    rw [h1]
    simp only [stepWires, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : i < w0.length)]
  have hmap : g.inputs.map (fun i => (C.wires x).getD i false) =
      g.inputs.map (fun i => w0.getD i false) := by
    apply List.map_congr_left
    intro i hi
    have hirb : i < n + j := hrb j hj' i (by rw [hg]; exact hi)
    exact hpref0 i hirb
  rw [hmap, hw_eq]
  have h1 := (foldl_stepWires_len_prefix (C.gates.drop (j + 1)) (stepWires w0 g)).2 (n + j)
    (by simp [stepWires]; omega)
  rw [h1]
  simp only [stepWires, List.getD_eq_getElem?_getD]
  rw [← hw0_len, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

lemma depths_getD_gate (C : Circuit) (n : Nat) (hrb : ReadsBack n C)
    {j : Nat} (hj : j < C.size) :
    (C.depths n).getD (n + j) 0 =
      ((gateAt C j).inputs.map (fun i => (C.depths n).getD i 0)).foldr max 0 + 1 := by
  have hj' : j < C.gates.length := hj
  set g := C.gates[j]'hj'
  have hg : gateAt C j = g := gateAt_eq_getElem C hj'
  rw [hg]
  have hsplit := list_split_at C.gates hj'
  have hd_eq : C.depths n = (C.gates.drop (j + 1)).foldl stepDepths
      (stepDepths ((C.gates.take j).foldl stepDepths (List.replicate n 0)) g) := by
    change C.gates.foldl stepDepths (List.replicate n 0) = _
    conv_lhs => rw [hsplit, List.foldl_append, List.foldl_cons]
  set d0 := (C.gates.take j).foldl stepDepths (List.replicate n 0)
  have hd0_len : d0.length = n + j := by
    have h1 : d0.length = (List.replicate n 0).length + (C.gates.take j).length :=
      (foldl_stepDepths_len_prefix (C.gates.take j) (List.replicate n 0)).1
    have h2 : (C.gates.take j).length = j := List.length_take_of_le (by omega)
    have h3 : (List.replicate n 0).length = n := List.length_replicate
    omega
  have hpref0 : ∀ i < n + j, (C.depths n).getD i 0 = d0.getD i 0 := by
    intro i hi
    rw [hd_eq]
    have h1 := (foldl_stepDepths_len_prefix (C.gates.drop (j + 1)) (stepDepths d0 g)).2 i
      (by simp [stepDepths]; omega)
    rw [h1]
    simp only [stepDepths, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : i < d0.length)]
  have hmap : g.inputs.map (fun i => (C.depths n).getD i 0) =
      g.inputs.map (fun i => d0.getD i 0) := by
    apply List.map_congr_left
    intro i hi
    have hirb : i < n + j := hrb j hj' i (by rw [hg]; exact hi)
    exact hpref0 i hirb
  rw [hmap, hd_eq]
  have h1 := (foldl_stepDepths_len_prefix (C.gates.drop (j + 1)) (stepDepths d0 g)).2 (n + j)
    (by simp [stepDepths]; omega)
  rw [h1]
  simp only [stepDepths, List.getD_eq_getElem?_getD]
  rw [← hd0_len, List.getElem?_append_right (le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

lemma le_foldr_max {l : List Nat} {x : Nat} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

lemma foldr_max_le {l : List Nat} {B : Nat} (hl : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (hl a (by simp)) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))

def form1 (t k : Nat) (v : Fin k) (S : Finset (Fin t)) (y : Fin k → Bool) : Prop :=
  (∀ i ∈ S, v.val.testBit i.val = false) ∧
  ∀ r : Fin k, y r = decide (∃ i ∈ S, r.val.testBit i.val = true)

def form2 (t k : Nat) (v : Fin k) (T : Finset (Fin t)) (y : Fin k → Bool) : Prop :=
  (∀ i ∈ T, v.val.testBit i.val = true) ∧
  ∀ r : Fin k, y r = decide (∀ i ∈ T, r.val.testBit i.val = true)

def form3 (t k : Nat) (v : Fin k) (T : Finset (Fin t)) (y : Fin k → Bool) : Prop :=
  (∀ i ∈ T, v.val.testBit i.val = true) ∧
  ∀ r : Fin k, y r =
    decide ((∀ i : Fin t, v.val.testBit i.val = false → r.val.testBit i.val = false) ∧
      (∀ i ∈ T, r.val.testBit i.val = true))

def TightForm (t k : Nat) (v : Fin k) (y : Fin k → Bool) : Prop :=
  (∃ S : Finset (Fin t), form1 t k v S y) ∨
  (∃ T : Finset (Fin t), form2 t k v T y) ∨
  (∃ T : Finset (Fin t), form3 t k v T y)

def wfVal (t k : Nat) (C : Circuit) (w : Nat) (r : Fin k) : Bool :=
  (C.wires (RawVec t k r)).getD w false

def actCh (t k : Nat) (C : Circuit) (v : Fin k) (w : Nat) : Finset Nat :=
  if h : t + 2 ≤ w ∧ w < t + 2 + C.size then
    let g := gateAt C (w - (t + 2))
    let rawCh : Finset Nat :=
      match g.op, g.inputs with
      | GateOp.not, [] => ∅
      | GateOp.not, u :: _ => {u}
      | GateOp.and, [] => ∅
      | GateOp.and, [u] => {u}
      | GateOp.and, [u1, u2] =>
          if u1 = u2 then {u1}
          else if wfVal t k C u1 v = false then {u1}
          else if wfVal t k C u2 v = false then {u2}
          else {u1, u2}
      | GateOp.or, [] => ∅
      | GateOp.or, [u] => {u}
      | GateOp.or, [u1, u2] =>
          if u1 = u2 then {u1}
          else if wfVal t k C u1 v = true then {u1}
          else if wfVal t k C u2 v = true then {u2}
          else {u1, u2}
      | _, _ => ∅
    rawCh.filter (· < w)
  else ∅

lemma actCh_lt (t k : Nat) (C : Circuit) (v : Fin k) {w u : Nat}
    (hu : u ∈ actCh t k C v w) : u < w := by
  unfold actCh at hu
  split_ifs at hu with h
  · exact (Finset.mem_filter.mp hu).2
  · simp at hu

lemma actCh_of_lt (t k : Nat) (C : Circuit) (v : Fin k) {w : Nat} (hw : w < t + 2) :
    actCh t k C v w = ∅ := by
  unfold actCh
  rw [dif_neg (by omega)]

def reachAct (t k : Nat) (C : Circuit) (v : Fin k) (w : Nat) : Finset Nat :=
  insert w ((actCh t k C v w).attach.biUnion (fun u =>
    reachAct t k C v u.1))
termination_by w
decreasing_by exact actCh_lt t k C v u.2

lemma reachAct_eq (t k : Nat) (C : Circuit) (v : Fin k) (w : Nat) :
    reachAct t k C v w = insert w ((actCh t k C v w).biUnion (reachAct t k C v)) := by
  rw [reachAct]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, exists_prop]

lemma mem_reachAct_self (t k : Nat) (C : Circuit) (v : Fin k) (w : Nat) :
    w ∈ reachAct t k C v w := by
  rw [reachAct_eq]; exact Finset.mem_insert_self _ _

lemma reachAct_le (t k : Nat) (C : Circuit) (v : Fin k) :
    ∀ w x, x ∈ reachAct t k C v w → x ≤ w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro x hx
    rw [reachAct_eq, Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨u, hu, hxu⟩
    · exact le_refl _
    · have hlt := actCh_lt t k C v hu
      exact le_trans (ih u hlt x hxu) (le_of_lt hlt)

lemma reachAct_trans (t k : Nat) (C : Circuit) (v : Fin k) :
    ∀ w u x, u ∈ reachAct t k C v w → x ∈ reachAct t k C v u → x ∈ reachAct t k C v w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro u x hu hx
    rw [reachAct_eq, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, huc⟩
    · exact hx
    · rw [reachAct_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, ih c (actCh_lt t k C v hc) u x huc hx⟩)

lemma reachAct_closed (t k : Nat) (C : Circuit) (v : Fin k) {w x u : Nat}
    (hx : x ∈ reachAct t k C v w) (hu : u ∈ actCh t k C v x) : u ∈ reachAct t k C v w := by
  apply reachAct_trans t k C v w x u hx
  rw [reachAct_eq]
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, mem_reachAct_self t k C v u⟩)

lemma reachAct_parent (t k : Nat) (C : Circuit) (v : Fin k) :
    ∀ w x, x ∈ reachAct t k C v w →
      x = w ∨ ∃ p ∈ reachAct t k C v w, x ∈ actCh t k C v p := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro x hx
    rw [reachAct_eq, Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨u, hu, hxu⟩
    · exact Or.inl rfl
    · rcases ih u (actCh_lt t k C v hu) x hxu with rfl | ⟨p, hp, hxp⟩
      · exact Or.inr ⟨w, mem_reachAct_self t k C v w, hu⟩
      · exact Or.inr ⟨p, reachAct_trans t k C v w u p
          (reachAct_closed t k C v (mem_reachAct_self t k C v w) hu) hp, hxp⟩

lemma actCh_props {t k : Nat} {C : Circuit} {v : Fin k} (hLeg : Legal (t + 2) C)
    {w : Nat} (hw1 : t + 2 ≤ w) (hw2 : w < t + 2 + C.size) :
    let g := gateAt C (w - (t + 2))
    (actCh t k C v w).card ≤ 2 ∧
    ((actCh t k C v w).card = 2 →
      ((g.op = GateOp.and ∧ ∃ u1 u2, g.inputs = [u1, u2] ∧ u1 ≠ u2 ∧
          wfVal t k C u1 v = true ∧ wfVal t k C u2 v = true ∧ actCh t k C v w = {u1, u2}) ∨
       (g.op = GateOp.or ∧ ∃ u1 u2, g.inputs = [u1, u2] ∧ u1 ≠ u2 ∧
          wfVal t k C u1 v = false ∧ wfVal t k C u2 v = false ∧ actCh t k C v w = {u1, u2}))) ∧
    (g.op ≠ GateOp.not → ∀ u ∈ actCh t k C v w, wfVal t k C u v = wfVal t k C w v) ∧
    (g.op = GateOp.not → (actCh t k C v w).card ≤ 1 ∧
      (∀ u ∈ actCh t k C v w, ∀ r : Fin k, wfVal t k C w r = !(wfVal t k C u r))) ∧
    (∀ r : Fin k, wfVal t k C w v ≠ wfVal t k C w r →
      ∃ u ∈ actCh t k C v w, wfVal t k C u v ≠ wfVal t k C u r) := by
  have hj : w - (t + 2) < C.size := by omega
  have hwg : ∀ r : Fin k, wfVal t k C w r =
      (gateAt C (w - (t + 2))).op.eval
        ((gateAt C (w - (t + 2))).inputs.map (fun i => wfVal t k C i r)) := by
    intro r
    have heq : (t + 2) + (w - (t + 2)) = w := by omega
    unfold wfVal
    conv_lhs => rw [← heq]
    exact wires_getD_gate C (t + 2) (RawVec t k r) (rawVec_length t k r) hLeg.2 hj
  have hrb : ∀ i ∈ (gateAt C (w - (t + 2))).inputs, i < w := by
    intro i hi
    have := hLeg.2 (w - (t + 2)) hj i hi
    omega
  have hfit := hLeg.1 (gateAt C (w - (t + 2))) (by
    rw [gateAt_eq_getElem C hj]; exact List.getElem_mem hj)
  have hact : actCh t k C v w =
      ((match (gateAt C (w - (t + 2))).op, (gateAt C (w - (t + 2))).inputs with
      | GateOp.not, [] => ∅
      | GateOp.not, u :: _ => {u}
      | GateOp.and, [] => ∅
      | GateOp.and, [u] => {u}
      | GateOp.and, [u1, u2] =>
          if u1 = u2 then {u1}
          else if wfVal t k C u1 v = false then {u1}
          else if wfVal t k C u2 v = false then {u2}
          else {u1, u2}
      | GateOp.or, [] => ∅
      | GateOp.or, [u] => {u}
      | GateOp.or, [u1, u2] =>
          if u1 = u2 then {u1}
          else if wfVal t k C u1 v = true then {u1}
          else if wfVal t k C u2 v = true then {u2}
          else {u1, u2}
      | _, _ => ∅) : Finset Nat).filter (· < w) := by
    unfold actCh; rw [dif_pos ⟨hw1, hw2⟩]
  have hop : (gateAt C (w - (t + 2))).op = GateOp.and ∨
      (gateAt C (w - (t + 2))).op = GateOp.or ∨
      (gateAt C (w - (t + 2))).op = GateOp.not := by
    rcases hfit.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hlen : (gateAt C (w - (t + 2))).inputs.length ≤ 2 := hfit.2
  have hfilt1 : ∀ u, u < w → ({u} : Finset Nat).filter (· < w) = {u} := by
    intro u hu; ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hu⟩⟩
  have hfilt2 : ∀ u1 u2, u1 < w → u2 < w → ({u1, u2} : Finset Nat).filter (· < w) = {u1, u2} := by
    intro u1 u2 h1 h2; ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
  dsimp only
  rcases hop with hop | hop | hop
  · match hin : (gateAt C (w - (t + 2))).inputs with
    | [] =>
      rw [hop, hin] at hact; dsimp only at hact
      simp only [Finset.filter_empty] at hact
      refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
        fun _ u hu => (by rw [hact] at hu; simp at hu),
        fun h => (by rw [hop] at h; cases h), fun r hr => ?_⟩
      exfalso; apply hr; rw [hwg v, hwg r, hop, hin]; rfl
    | [u] =>
      have hu : u < w := hrb u (by rw [hin]; simp)
      rw [hop, hin] at hact; dsimp only at hact; rw [hfilt1 u hu] at hact
      have hval : ∀ r, wfVal t k C w r = wfVal t k C u r := fun r => by
        rw [hwg r, hop, hin]; simp [GateOp.eval]
      refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
        fun _ x hx => (by rw [hact, Finset.mem_singleton] at hx; subst hx; exact (hval v).symm),
        fun h => (by rw [hop] at h; cases h), fun r hr => ⟨u, by rw [hact]; simp, by simpa [hval] using hr⟩⟩
    | [u1, u2] =>
      have h1 : u1 < w := hrb u1 (by rw [hin]; simp)
      have h2 : u2 < w := hrb u2 (by rw [hin]; simp)
      have hval : ∀ r, wfVal t k C w r = (wfVal t k C u1 r && wfVal t k C u2 r) := fun r => by
        rw [hwg r, hop, hin]; simp [GateOp.eval]
      rw [hop, hin] at hact; dsimp only at hact
      by_cases heq : u1 = u2
      · rw [if_pos heq, hfilt1 u1 h1] at hact
        refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
          fun _ x hx => (by
            rw [hact, Finset.mem_singleton] at hx; subst hx
            rw [hval v, heq, Bool.and_self]),
          fun h => (by rw [hop] at h; cases h), fun r hr => ?_⟩
        refine ⟨u1, by rw [hact]; simp, ?_⟩
        rw [hval v, hval r, heq, Bool.and_self, Bool.and_self] at hr
        rw [heq]; exact hr
      · rw [if_neg heq] at hact
        by_cases hf1 : wfVal t k C u1 v = false
        · rw [if_pos hf1, hfilt1 u1 h1] at hact
          refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
            fun _ x hx => (by
              rw [hact, Finset.mem_singleton] at hx; subst hx
              rw [hval v, hf1]; rfl),
            fun h => (by rw [hop] at h; cases h), fun r hr => ?_⟩
          refine ⟨u1, by rw [hact]; simp, ?_⟩
          rw [hval v, hval r, hf1, Bool.false_and] at hr
          intro hcontra; rw [← hcontra, hf1, Bool.false_and] at hr; exact hr rfl
        · rw [if_neg hf1] at hact
          have ht1 : wfVal t k C u1 v = true := Bool.eq_true_of_not_eq_false hf1
          by_cases hf2 : wfVal t k C u2 v = false
          · rw [if_pos hf2, hfilt1 u2 h2] at hact
            refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
              fun _ x hx => (by
                rw [hact, Finset.mem_singleton] at hx; subst hx
                rw [hval v, hf2, Bool.and_false]),
              fun h => (by rw [hop] at h; cases h), fun r hr => ?_⟩
            refine ⟨u2, by rw [hact]; simp, ?_⟩
            rw [hval v, hval r, hf2, Bool.and_false] at hr
            intro hcontra; rw [← hcontra, hf2, Bool.and_false] at hr; exact hr rfl
          · rw [if_neg hf2, hfilt2 u1 u2 h1 h2] at hact
            have ht2 : wfVal t k C u2 v = true := Bool.eq_true_of_not_eq_false hf2
            refine ⟨by rw [hact]; exact Finset.card_le_two,
              fun _ => Or.inl ⟨hop, u1, u2, rfl, heq, ht1, ht2, hact⟩,
              fun _ x hx => (by
                rw [hact, Finset.mem_insert, Finset.mem_singleton] at hx
                rw [hval v, ht1, ht2]
                rcases hx with rfl | rfl <;> simp [ht1, ht2]),
              fun h => (by rw [hop] at h; cases h), fun r hr => ?_⟩
            rw [hval v, hval r, ht1, ht2, Bool.true_and] at hr
            by_cases hr1 : wfVal t k C u1 r = true
            · refine ⟨u2, by rw [hact]; simp, ?_⟩
              rw [hr1, Bool.true_and] at hr; rw [ht2]; exact hr
            · refine ⟨u1, by rw [hact]; simp, ?_⟩
              rw [ht1]; exact fun h => hr1 h.symm
    | _ :: _ :: _ :: _ => rw [hin] at hlen; simp at hlen
  · match hin : (gateAt C (w - (t + 2))).inputs with
    | [] =>
      rw [hop, hin] at hact; dsimp only at hact
      simp only [Finset.filter_empty] at hact
      refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
        fun _ u hu => (by rw [hact] at hu; simp at hu),
        fun h => (by rw [hop] at h; cases h), fun r hr => ?_⟩
      exfalso; apply hr; rw [hwg v, hwg r, hop, hin]; rfl
    | [u] =>
      have hu : u < w := hrb u (by rw [hin]; simp)
      rw [hop, hin] at hact; dsimp only at hact; rw [hfilt1 u hu] at hact
      have hval : ∀ r, wfVal t k C w r = wfVal t k C u r := fun r => by
        rw [hwg r, hop, hin]; simp [GateOp.eval]
      refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
        fun _ x hx => (by rw [hact, Finset.mem_singleton] at hx; subst hx; exact (hval v).symm),
        fun h => (by rw [hop] at h; cases h), fun r hr => ⟨u, by rw [hact]; simp, by simpa [hval] using hr⟩⟩
    | [u1, u2] =>
      have h1 : u1 < w := hrb u1 (by rw [hin]; simp)
      have h2 : u2 < w := hrb u2 (by rw [hin]; simp)
      have hval : ∀ r, wfVal t k C w r = (wfVal t k C u1 r || wfVal t k C u2 r) := fun r => by
        rw [hwg r, hop, hin]; simp [GateOp.eval]
      rw [hop, hin] at hact; dsimp only at hact
      by_cases heq : u1 = u2
      · rw [if_pos heq, hfilt1 u1 h1] at hact
        refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
          fun _ x hx => (by
            rw [hact, Finset.mem_singleton] at hx; subst hx
            rw [hval v, heq, Bool.or_self]),
          fun h => (by rw [hop] at h; cases h), fun r hr => ?_⟩
        refine ⟨u1, by rw [hact]; simp, ?_⟩
        rw [hval v, hval r, heq, Bool.or_self, Bool.or_self] at hr
        rw [heq]; exact hr
      · rw [if_neg heq] at hact
        by_cases ht1 : wfVal t k C u1 v = true
        · rw [if_pos ht1, hfilt1 u1 h1] at hact
          refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
            fun _ x hx => (by
              rw [hact, Finset.mem_singleton] at hx; subst hx
              rw [hval v, ht1]; rfl),
            fun h => (by rw [hop] at h; cases h), fun r hr => ?_⟩
          refine ⟨u1, by rw [hact]; simp, ?_⟩
          rw [hval v, hval r, ht1, Bool.true_or] at hr
          intro hcontra; rw [← hcontra, ht1, Bool.true_or] at hr; exact hr rfl
        · rw [if_neg ht1] at hact
          have hf1 : wfVal t k C u1 v = false := Bool.eq_false_of_not_eq_true ht1
          by_cases ht2 : wfVal t k C u2 v = true
          · rw [if_pos ht2, hfilt1 u2 h2] at hact
            refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
              fun _ x hx => (by
                rw [hact, Finset.mem_singleton] at hx; subst hx
                rw [hval v, ht2, Bool.or_true]),
              fun h => (by rw [hop] at h; cases h), fun r hr => ?_⟩
            refine ⟨u2, by rw [hact]; simp, ?_⟩
            rw [hval v, hval r, ht2, Bool.or_true] at hr
            intro hcontra; rw [← hcontra, ht2, Bool.or_true] at hr; exact hr rfl
          · rw [if_neg ht2, hfilt2 u1 u2 h1 h2] at hact
            have hf2 : wfVal t k C u2 v = false := Bool.eq_false_of_not_eq_true ht2
            refine ⟨by rw [hact]; exact Finset.card_le_two,
              fun _ => Or.inr ⟨hop, u1, u2, rfl, heq, hf1, hf2, hact⟩,
              fun _ x hx => (by
                rw [hact, Finset.mem_insert, Finset.mem_singleton] at hx
                rw [hval v, hf1, hf2]
                rcases hx with rfl | rfl <;> simp [hf1, hf2]),
              fun h => (by rw [hop] at h; cases h), fun r hr => ?_⟩
            rw [hval v, hval r, hf1, hf2, Bool.false_or] at hr
            by_cases hr1 : wfVal t k C u1 r = false
            · refine ⟨u2, by rw [hact]; simp, ?_⟩
              rw [hr1, Bool.false_or] at hr; rw [hf2]; exact hr
            · refine ⟨u1, by rw [hact]; simp, ?_⟩
              rw [hf1]; exact fun h => hr1 h.symm
    | _ :: _ :: _ :: _ => rw [hin] at hlen; simp at hlen
  · match hin : (gateAt C (w - (t + 2))).inputs with
    | [] =>
      rw [hop, hin] at hact; dsimp only at hact
      simp only [Finset.filter_empty] at hact
      refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
        fun h => absurd hop h,
        fun _ => ⟨by rw [hact]; simp, fun u hu => (by rw [hact] at hu; simp at hu)⟩,
        fun r hr => ?_⟩
      exfalso; apply hr; rw [hwg v, hwg r, hop, hin]; rfl
    | u :: rest =>
      have hu : u < w := hrb u (by rw [hin]; simp)
      rw [hop, hin] at hact; dsimp only at hact; rw [hfilt1 u hu] at hact
      have hval : ∀ r, wfVal t k C w r = !(wfVal t k C u r) := fun r => by
        rw [hwg r, hop, hin]; simp [GateOp.eval]
      refine ⟨by rw [hact]; simp, fun hc => (by rw [hact] at hc; simp at hc),
        fun h => absurd hop h,
        fun _ => ⟨by rw [hact]; simp, fun x hx r => (by
          rw [hact, Finset.mem_singleton] at hx; subst hx; exact hval r)⟩,
        fun r hr => ⟨u, by rw [hact]; simp, fun h => hr (by rw [hval v, hval r, h])⟩⟩

lemma reachAct_contains_sens {t k : Nat} {C : Circuit} {v : Fin k} (hLeg : Legal (t + 2) C)
    (hv : EligibleAt t k v) :
    ∀ w < t + 2 + C.size, ∀ i : Fin t,
      wfVal t k C w v ≠ wfVal t k C w ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩ →
      i.val ∈ reachAct t k C v w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw i hne
    by_cases hlt : w < t + 2
    · by_cases hwt : w < t
      · have hv1 : wfVal t k C w v = v.val.testBit w := by
          unfold wfVal
          rw [wires_getD_input C _ (by rw [rawVec_length]; omega), rawVec_getD_lt t k v hwt]
        have hv2 : wfVal t k C w ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩ =
            (Nat.xor v.val (2 ^ i.val)).testBit w := by
          unfold wfVal
          rw [wires_getD_input C _ (by rw [rawVec_length]; omega), rawVec_getD_lt t k _ hwt]
        rw [hv1, hv2, testBit_xor_two_pow] at hne
        have heq : i.val = w := by
          by_contra hneq; rw [if_neg hneq] at hne; exact hne rfl
        rw [heq]; exact mem_reachAct_self t k C v w
      · exfalso
        have hwcase : w = t ∨ w = t + 1 := by omega
        rcases hwcase with rfl | rfl
        · apply hne; unfold wfVal
          rw [wires_getD_input C _ (by rw [rawVec_length]; omega),
              wires_getD_input C _ (by rw [rawVec_length]; omega),
              rawVec_getD_false, rawVec_getD_false]
        · apply hne; unfold wfVal
          rw [wires_getD_input C _ (by rw [rawVec_length]; omega),
              wires_getD_input C _ (by rw [rawVec_length]; omega),
              rawVec_getD_true, rawVec_getD_true]
    · have hprops := actCh_props (v := v) hLeg (by omega : t + 2 ≤ w) hw
      rcases hprops.2.2.2.2 ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩ hne with ⟨u, hu, hune⟩
      have hult := actCh_lt t k C v hu
      have hiu := ih u hult (by omega) i hune
      exact reachAct_trans t k C v w u i.val
        (reachAct_closed t k C v (mem_reachAct_self t k C v w) hu) hiu

lemma joined_imp_tightForm {t k : Nat} (ht : 2 ≤ t) (hk2 : k ≤ 2 ^ t)
    {v : Fin k} (hv : EligibleAt t k v) {y : Fin k → Bool}
    (hJ : Joined t k (deltaFn v) y) : TightForm t k v y := by
  rcases hJ with ⟨C, hLeg, hSize, a, b, hEval⟩
  have hfa : ∀ r : Fin k, wfVal t k C a.val r = decide (r = v) := fun r => (hEval r).1
  have hfb : ∀ r : Fin k, wfVal t k C b.val r = y r := fun r => (hEval r).2
  set H := reachAct t k C v a.val
  have hH_le : ∀ w ∈ H, w < t + 2 + C.size := fun w hw =>
    lt_of_le_of_lt (reachAct_le t k C v a.val w hw) a.isLt
  have hRangeSub : Finset.range t ⊆ H := by
    intro w hw
    have hwt : w < t := Finset.mem_range.mp hw
    apply reachAct_contains_sens hLeg hv a.val a.isLt ⟨w, hwt⟩
    rw [hfa v, hfa ⟨Nat.xor v.val (2 ^ w), hv.2 ⟨w, hwt⟩⟩]
    have hne : (⟨Nat.xor v.val (2 ^ w), hv.2 ⟨w, hwt⟩⟩ : Fin k) ≠ v := by
      intro heq
      have hval : Nat.xor v.val (2 ^ w) = v.val := congrArg Fin.val heq
      have hbit := congrArg (fun n => n.testBit w) hval
      rw [testBit_xor_two_pow, if_pos rfl] at hbit
      cases h : v.val.testBit w <;> simp [h] at hbit
    rw [decide_eq_true rfl, decide_eq_false hne]
    decide
  set Hg := H.filter (fun w => t + 2 ≤ w)
  have hHg_sub : Hg ⊆ (Finset.range C.size).image (fun j => t + 2 + j) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwH, hwge⟩
    have hwlt := hH_le w hwH
    exact Finset.mem_image.mpr ⟨w - (t + 2), Finset.mem_range.mpr (by omega), by omega⟩
  have hHg_card_le : Hg.card ≤ C.size := by
    calc Hg.card ≤ ((Finset.range C.size).image (fun j => t + 2 + j)).card :=
          Finset.card_le_card hHg_sub
      _ ≤ (Finset.range C.size).card := Finset.card_image_le
      _ = C.size := Finset.card_range C.size
  have hHasNot : ∃ gStar ∈ Hg, (gateAt C (gStar - (t + 2))).op = GateOp.not := by
    by_contra hNoNot
    push_neg at hNoNot
    have hPol : ∀ w ∈ H, ∀ x ∈ reachAct t k C v w, wfVal t k C x v = wfVal t k C w v := by
      intro w
      induction w using Nat.strongRecOn with
      | ind w ih =>
        intro hwH x hx
        rw [reachAct_eq, Finset.mem_insert, Finset.mem_biUnion] at hx
        rcases hx with rfl | ⟨u, hu, hxu⟩
        · rfl
        · have huH : u ∈ H := reachAct_closed t k C v hwH hu
          have hult := actCh_lt t k C v hu
          have hxu_eq := ih u hult huH x hxu
          have hwge : t + 2 ≤ w := by
            by_contra hlt
            rw [actCh_of_lt t k C v (by omega)] at hu
            simp at hu
          have hnot := hNoNot w (Finset.mem_filter.mpr ⟨hwH, hwge⟩)
          have hprop := (actCh_props hLeg hwge (hH_le w hwH)).2.2.1 hnot u hu
          rw [hxu_eq, hprop]
    rcases hv.1 with ⟨i0, hi0⟩
    have hi0H : i0.val ∈ H := hRangeSub (Finset.mem_range.mpr i0.isLt)
    have h1 := hPol a.val (mem_reachAct_self t k C v a.val) i0.val hi0H
    have h2 : wfVal t k C i0.val v = false := by
      unfold wfVal
      rw [wires_getD_input C _ (by rw [rawVec_length]; omega), rawVec_getD_lt t k v i0.isLt, hi0]
    have h3 : wfVal t k C a.val v = true := by rw [hfa v]; simp
    rw [h2, h3] at h1
    cases h1
  rcases hHasNot with ⟨gStar, hgStarHg, hgStarOp⟩
  set Hm := Hg.filter (fun w => (actCh t k C v w).card = 2)
  set Hn := Hg.filter (fun w => (actCh t k C v w).card ≤ 1)
  have hHg_part : Hg.card = Hm.card + Hn.card := by
    have hdisj : Disjoint Hm Hn := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 := (Finset.mem_filter.mp hw1).2
      have h2 := (Finset.mem_filter.mp hw2).2
      omega
    have hunion : Hg = Hm ∪ Hn := by
      ext w
      simp only [Hm, Hn, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw
        rcases Finset.mem_filter.mp hw with ⟨hwH, hwge⟩
        have hle := (actCh_props (v := v) hLeg hwge (hH_le w hwH)).1
        by_cases h2 : (actCh t k C v w).card = 2
        · exact Or.inl ⟨hw, h2⟩
        · exact Or.inr ⟨hw, by omega⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hgStarHn : gStar ∈ Hn := by
    refine Finset.mem_filter.mpr ⟨hgStarHg, ?_⟩
    rcases Finset.mem_filter.mp hgStarHg with ⟨h1, h2⟩
    exact ((actCh_props hLeg h2 (hH_le gStar h1)).2.2.2.1 hgStarOp).1
  have hHn_pos : 1 ≤ Hn.card := Finset.card_pos.mpr ⟨gStar, hgStarHn⟩
  have hDisjRH : Disjoint (Finset.range t) Hg := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := Finset.mem_range.mp hw1
    have h2 := (Finset.mem_filter.mp hw2).2
    omega
  have hH_card_ge : t + Hg.card ≤ H.card := by
    have hsub : Finset.range t ∪ Hg ⊆ H := Finset.union_subset hRangeSub (Finset.filter_subset _ _)
    calc t + Hg.card = (Finset.range t).card + Hg.card := by rw [Finset.card_range]
      _ = (Finset.range t ∪ Hg).card := (Finset.card_union_of_disjoint hDisjRH).symm
      _ ≤ H.card := Finset.card_le_card hsub
  have hEraseSub : H.erase a.val ⊆ Hg.biUnion (actCh t k C v) := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hne, hxH⟩
    rcases reachAct_parent t k C v a.val x hxH with rfl | ⟨p, hpH, hxp⟩
    · exact absurd rfl hne
    · have hpge : t + 2 ≤ p := by
        by_contra hlt
        rw [actCh_of_lt t k C v (by omega)] at hxp
        simp at hxp
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpH, hpge⟩, hxp⟩
  have hSum_act : ∑ p ∈ Hg, (actCh t k C v p).card =
      2 * Hm.card + ∑ p ∈ Hn, (actCh t k C v p).card := by
    have hdisj : Disjoint Hm Hn := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : Hg = Hm ∪ Hn := by
      ext w; simp only [Hm, Hn, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hw; rcases Finset.mem_filter.mp hw with ⟨hwH, hwge⟩
        have hle := (actCh_props (v := v) hLeg hwge (hH_le w hwH)).1
        by_cases h2 : (actCh t k C v w).card = 2
        · exact Or.inl ⟨hw, h2⟩
        · exact Or.inr ⟨hw, by omega⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    rw [hunion, Finset.sum_union hdisj]
    have hsumM : ∑ p ∈ Hm, (actCh t k C v p).card = 2 * Hm.card := by
      calc ∑ p ∈ Hm, (actCh t k C v p).card = ∑ _p ∈ Hm, 2 :=
            Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2)
        _ = Hm.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * Hm.card := mul_comm _ _
    rw [hsumM]
  have hSum_Hn_le : ∑ p ∈ Hn, (actCh t k C v p).card ≤ Hn.card := by
    calc ∑ p ∈ Hn, (actCh t k C v p).card ≤ ∑ _p ∈ Hn, 1 :=
          Finset.sum_le_sum (fun p hp => (Finset.mem_filter.mp hp).2)
      _ = Hn.card := by simp
  have hBiUnion_le : (H.erase a.val).card ≤ ∑ p ∈ Hg, (actCh t k C v p).card :=
    le_trans (Finset.card_le_card hEraseSub) Finset.card_biUnion_le
  have hErase_card : (H.erase a.val).card = H.card - 1 :=
    Finset.card_erase_of_mem (mem_reachAct_self t k C v a.val)
  have hHn_eq_one : Hn.card = 1 := by omega
  have hHm_eq : Hm.card = t - 1 := by omega
  have hHg_eq : Hg.card = t := by omega
  have hCsize_eq : C.size = t := by omega
  have hH_card_eq : H.card = 2 * t := by omega
  have hHn_singleton : Hn = {gStar} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hgStarHn, fun x hx => ?_⟩
    by_contra hne
    have h2 : 2 ≤ Hn.card := by
      have hsub : ({x, gStar} : Finset Nat) ⊆ Hn := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      calc 2 = ({x, gStar} : Finset Nat).card := (Finset.card_pair hne).symm
        _ ≤ Hn.card := Finset.card_le_card hsub
    omega
  have hgStar_card : (actCh t k C v gStar).card = 1 := by
    have hle1 : (actCh t k C v gStar).card ≤ 1 := (Finset.mem_filter.mp hgStarHn).2
    rw [hHn_singleton, Finset.sum_singleton] at hSum_act
    omega
  have hHg_all : ∀ j < C.size, t + 2 + j ∈ Hg := by
    have heq : Hg = (Finset.range C.size).image (fun j => t + 2 + j) := by
      apply Finset.eq_of_subset_of_card_le hHg_sub
      have hinj : Function.Injective (fun j : Nat => t + 2 + j) := fun j1 j2 h => by dsimp only at h; omega
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      omega
    intro j hj
    rw [heq]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have hH_eq_union : H = Finset.range t ∪ Hg := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hRangeSub (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint hDisjRH, Finset.card_range]
    omega
  have hNot_gStar_merge : ∀ w ∈ Hg, w ≠ gStar → w ∈ Hm := by
    intro w hwHg hwne
    have hw_not_Hn : w ∉ Hn := by rw [hHn_singleton, Finset.mem_singleton]; exact hwne
    have hw_props := actCh_props (v := v) hLeg (Finset.mem_filter.mp hwHg).2 (hH_le w (Finset.mem_filter.mp hwHg).1)
    have hle := hw_props.1
    by_cases h2 : (actCh t k C v w).card = 2
    · exact Finset.mem_filter.mpr ⟨hwHg, h2⟩
    · exfalso; exact hw_not_Hn (Finset.mem_filter.mpr ⟨hwHg, by omega⟩)
  have hOp_ne_not : ∀ w ∈ Hg, w ≠ gStar → (gateAt C (w - (t + 2))).op ≠ GateOp.not := by
    intro w hwHg hwne hop
    have hwHn : w ∈ Hn := by
      refine Finset.mem_filter.mpr ⟨hwHg, ?_⟩
      rcases Finset.mem_filter.mp hwHg with ⟨h1, h2⟩
      exact ((actCh_props hLeg h2 (hH_le w h1)).2.2.2.1 hop).1
    rw [hHn_singleton, Finset.mem_singleton] at hwHn
    exact hwne hwHn
  have hAbove_gStar : ∀ w ∈ H, gStar ∈ reachAct t k C v w → wfVal t k C w v = wfVal t k C gStar v := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hwH hgmem
      by_cases hwg : w = gStar
      · rw [hwg]
      · rw [reachAct_eq, Finset.mem_insert, Finset.mem_biUnion] at hgmem
        rcases hgmem with hEq | ⟨u, hu, hgu⟩
        · exact absurd hEq.symm hwg
        · have hwge : t + 2 ≤ w := by
            by_contra hlt; rw [actCh_of_lt t k C v (by omega)] at hu; simp at hu
          have hwHg : w ∈ Hg := Finset.mem_filter.mpr ⟨hwH, hwge⟩
          have hnot := hOp_ne_not w hwHg hwg
          have hpol := (actCh_props hLeg hwge (hH_le w hwH)).2.2.1 hnot u hu
          have huH : u ∈ H := reachAct_closed t k C v hwH hu
          rw [← hpol, ih u (actCh_lt t k C v hu) huH hgu]
  have hgStar_val : wfVal t k C gStar v = true := by
    have h1 := hAbove_gStar a.val (mem_reachAct_self t k C v a.val) (Finset.mem_filter.mp hgStarHg).1
    have h2 : wfVal t k C a.val v = true := by rw [hfa v]; simp
    rw [h2] at h1
    exact h1.symm
  rcases Finset.card_eq_one.mp hgStar_card with ⟨uStar, huStar_eq⟩
  have huStar_mem : uStar ∈ actCh t k C v gStar := by rw [huStar_eq]; simp
  have huStar_H : uStar ∈ H := reachAct_closed t k C v (Finset.mem_filter.mp hgStarHg).1 huStar_mem
  have huStar_lt : uStar < gStar := actCh_lt t k C v huStar_mem
  have hgStar_eval : ∀ r : Fin k, wfVal t k C gStar r = !(wfVal t k C uStar r) := by
    rcases Finset.mem_filter.mp hgStarHg with ⟨h1, h2⟩
    exact ((actCh_props hLeg h2 (hH_le gStar h1)).2.2.2.1 hgStarOp).2 uStar huStar_mem
  have huStar_val : wfVal t k C uStar v = false := by
    have h := hgStar_eval v
    rw [hgStar_val] at h
    cases hu : wfVal t k C uStar v <;> simp [hu] at h ⊢
  have hFalse_no_gStar : ∀ w ∈ H, wfVal t k C w v = false → gStar ∉ reachAct t k C v w := by
    intro w hwH hwf hmem
    have h1 := hAbove_gStar w hwH hmem
    rw [hwf, hgStar_val] at h1
    cases h1
  have hZero_in_uStar : ∀ i : Fin t, v.val.testBit i.val = false → i.val ∈ reachAct t k C v uStar := by
    intro i hi
    have haux : ∀ w ∈ H, i.val ∈ reachAct t k C v w → wfVal t k C w v = true →
        i.val ∈ reachAct t k C v uStar := by
      intro w
      induction w using Nat.strongRecOn with
      | ind w ih =>
        intro hwH hiw hwt
        by_cases hwg : w = gStar
        · subst hwg
          rw [reachAct_eq, Finset.mem_insert, Finset.mem_biUnion] at hiw
          rcases hiw with hEq | ⟨u, hu, hiu⟩
          · have hge := (Finset.mem_filter.mp hgStarHg).2
            omega
          · rw [huStar_eq, Finset.mem_singleton] at hu
            subst hu; exact hiu
        · rw [reachAct_eq, Finset.mem_insert, Finset.mem_biUnion] at hiw
          rcases hiw with hEq | ⟨u, hu, hiu⟩
          · subst hEq
            have hfv : wfVal t k C i.val v = false := by
              unfold wfVal
              rw [wires_getD_input C _ (by rw [rawVec_length]; omega), rawVec_getD_lt t k v i.isLt, hi]
            rw [hfv] at hwt; cases hwt
          · have hwge : t + 2 ≤ w := by
              by_contra hlt; rw [actCh_of_lt t k C v (by omega)] at hu; simp at hu
            have hwHg : w ∈ Hg := Finset.mem_filter.mpr ⟨hwH, hwge⟩
            have hpol := (actCh_props hLeg hwge (hH_le w hwH)).2.2.1 (hOp_ne_not w hwHg hwg) u hu
            rw [hwt] at hpol
            exact ih u (actCh_lt t k C v hu) (reachAct_closed t k C v hwH hu) hiu hpol
    exact haux a.val (mem_reachAct_self t k C v a.val)
      (hRangeSub (Finset.mem_range.mpr i.isLt)) (by rw [hfa v]; simp)
  have hClassify : ∀ w ∈ H,
      (wfVal t k C w v = false →
        form1 t k v (Finset.univ.filter (fun i : Fin t => i.val ∈ reachAct t k C v w)) (wfVal t k C w)) ∧
      (wfVal t k C w v = true →
        (∃ T : Finset (Fin t), form2 t k v T (wfVal t k C w)) ∨
        (∃ T : Finset (Fin t), form3 t k v T (wfVal t k C w))) := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hwH
      by_cases hlt : w < t + 2
      · have hwt : w < t := by
          rw [hH_eq_union, Finset.mem_union] at hwH
          rcases hwH with h1 | h2
          · exact Finset.mem_range.mp h1
          · have := (Finset.mem_filter.mp h2).2; omega
        have hval : ∀ r : Fin k, wfVal t k C w r = r.val.testBit w := fun r => by
          unfold wfVal
          rw [wires_getD_input C _ (by rw [rawVec_length]; omega), rawVec_getD_lt t k r hwt]
        have hreach : reachAct t k C v w = {w} := by
          rw [reachAct_eq, actCh_of_lt t k C v hlt]; simp
        have hleaf : Finset.univ.filter (fun i : Fin t => i.val ∈ reachAct t k C v w) = {⟨w, hwt⟩} := by
          ext i; simp only [hreach, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        refine ⟨fun hwf => ?_, fun hwtv => ?_⟩
        · rw [hleaf]
          refine ⟨fun i hi => by
              rw [Finset.mem_singleton] at hi; subst hi; rw [← hval v]; exact hwf,
            fun r => by rw [hval r]; simp⟩
        · left
          refine ⟨{⟨w, hwt⟩}, fun i hi => by
              rw [Finset.mem_singleton] at hi; subst hi; rw [← hval v]; exact hwtv,
            fun r => by rw [hval r]; simp⟩
      · have hwge : t + 2 ≤ w := by omega
        have hwHg : w ∈ Hg := Finset.mem_filter.mpr ⟨hwH, hwge⟩
        by_cases hwg : w = gStar
        · subst hwg
          refine ⟨fun hwf => (by rw [hgStar_val] at hwf; cases hwf), fun _ => ?_⟩
          right
          refine ⟨∅, by simp, fun r => ?_⟩
          have hu1 := (ih uStar huStar_lt huStar_H).1 huStar_val
          have hSetEq : Finset.univ.filter (fun i : Fin t => i.val ∈ reachAct t k C v uStar) =
              Finset.univ.filter (fun i : Fin t => v.val.testBit i.val = false) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => hu1.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩),
              fun h => hZero_in_uStar i h⟩
          rw [hgStar_eval r, hu1.2 r, hSetEq]
          by_cases hEx : ∃ i ∈ Finset.univ.filter (fun i : Fin t => v.val.testBit i.val = false),
              r.val.testBit i.val = true
          · rw [decide_eq_true hEx]
            simp only [Bool.not_true]
            symm
            rw [decide_eq_false_iff_not]
            intro hall
            rcases hEx with ⟨i, hi, hri⟩
            have hvi := (Finset.mem_filter.mp hi).2
            have := hall.1 i hvi
            rw [this] at hri; cases hri
          · rw [decide_eq_false hEx]
            simp only [Bool.not_false]
            symm
            rw [decide_eq_true_iff]
            refine ⟨fun i hvi => ?_, by simp⟩
            by_contra hnt
            have hrt : r.val.testBit i.val = true := Bool.eq_true_of_not_eq_false hnt
            exact hEx ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩, hrt⟩
        · have hwHm : w ∈ Hm := hNot_gStar_merge w hwHg hwg
          have hcard2 : (actCh t k C v w).card = 2 := (Finset.mem_filter.mp hwHm).2
          have hprops := actCh_props (v := v) hLeg hwge (hH_le w hwH)
          rcases hprops.2.1 hcard2 with
            ⟨hop, u1, u2, hin, hne, ht1, ht2, hact⟩ |
            ⟨hop, u1, u2, hin, hne, hf1, hf2, hact⟩
          · have hu1mem : u1 ∈ actCh t k C v w := by rw [hact]; simp
            have hu2mem : u2 ∈ actCh t k C v w := by rw [hact]; simp
            have hu1lt := actCh_lt t k C v hu1mem
            have hu2lt := actCh_lt t k C v hu2mem
            have hu1H := reachAct_closed t k C v hwH hu1mem
            have hu2H := reachAct_closed t k C v hwH hu2mem
            have hval : ∀ r : Fin k, wfVal t k C w r = (wfVal t k C u1 r && wfVal t k C u2 r) := by
              intro r
              have hj : w - (t + 2) < C.size := by have := hH_le w hwH; omega
              have heq : (t + 2) + (w - (t + 2)) = w := by omega
              unfold wfVal
              conv_lhs => rw [← heq]
              rw [wires_getD_gate C (t + 2) (RawVec t k r) (rawVec_length t k r) hLeg.2 hj, hop, hin]
              simp [GateOp.eval]
            have hwv : wfVal t k C w v = true := by rw [hval v, ht1, ht2]; rfl
            refine ⟨fun hwf => (by rw [hwv] at hwf; cases hwf), fun _ => ?_⟩
            rcases (ih u1 hu1lt hu1H).2 ht1 with ⟨T1, hT1⟩ | ⟨T1, hT1⟩ <;>
            rcases (ih u2 hu2lt hu2H).2 ht2 with ⟨T2, hT2⟩ | ⟨T2, hT2⟩
            · left
              refine ⟨T1 ∪ T2, fun i hi => ?_, fun r => ?_⟩
              · rcases Finset.mem_union.mp hi with h1 | h2
                · exact hT1.1 i h1
                · exact hT2.1 i h2
              · rw [hval r, hT1.2 r, hT2.2 r]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_union, or_imp, forall_and]
            · right
              refine ⟨T1 ∪ T2, fun i hi => ?_, fun r => ?_⟩
              · rcases Finset.mem_union.mp hi with h1 | h2
                · exact hT1.1 i h1
                · exact hT2.1 i h2
              · rw [hval r, hT1.2 r, hT2.2 r]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_union, or_imp, forall_and]
                exact ⟨fun ⟨h1, hz, h2⟩ => ⟨hz, h1, h2⟩, fun ⟨hz, h1, h2⟩ => ⟨h1, hz, h2⟩⟩
            · right
              refine ⟨T1 ∪ T2, fun i hi => ?_, fun r => ?_⟩
              · rcases Finset.mem_union.mp hi with h1 | h2
                · exact hT1.1 i h1
                · exact hT2.1 i h2
              · rw [hval r, hT1.2 r, hT2.2 r]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_union, or_imp, forall_and]
                exact ⟨fun ⟨⟨hz, h1⟩, h2⟩ => ⟨hz, h1, h2⟩, fun ⟨hz, h1, h2⟩ => ⟨⟨hz, h1⟩, h2⟩⟩
            · right
              refine ⟨T1 ∪ T2, fun i hi => ?_, fun r => ?_⟩
              · rcases Finset.mem_union.mp hi with h1 | h2
                · exact hT1.1 i h1
                · exact hT2.1 i h2
              · rw [hval r, hT1.2 r, hT2.2 r]
                apply Bool.eq_iff_iff.mpr
                simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_union, or_imp, forall_and]
                exact ⟨fun ⟨⟨hz, h1⟩, _, h2⟩ => ⟨hz, h1, h2⟩, fun ⟨hz, h1, h2⟩ => ⟨⟨hz, h1⟩, hz, h2⟩⟩
          · have hu1mem : u1 ∈ actCh t k C v w := by rw [hact]; simp
            have hu2mem : u2 ∈ actCh t k C v w := by rw [hact]; simp
            have hu1lt := actCh_lt t k C v hu1mem
            have hu2lt := actCh_lt t k C v hu2mem
            have hu1H := reachAct_closed t k C v hwH hu1mem
            have hu2H := reachAct_closed t k C v hwH hu2mem
            have hval : ∀ r : Fin k, wfVal t k C w r = (wfVal t k C u1 r || wfVal t k C u2 r) := by
              intro r
              have hj : w - (t + 2) < C.size := by have := hH_le w hwH; omega
              have heq : (t + 2) + (w - (t + 2)) = w := by omega
              unfold wfVal
              conv_lhs => rw [← heq]
              rw [wires_getD_gate C (t + 2) (RawVec t k r) (rawVec_length t k r) hLeg.2 hj, hop, hin]
              simp [GateOp.eval]
            have hwv : wfVal t k C w v = false := by rw [hval v, hf1, hf2]; rfl
            refine ⟨fun _ => ?_, fun hwtv => (by rw [hwv] at hwtv; cases hwtv)⟩
            have hS1 := (ih u1 hu1lt hu1H).1 hf1
            have hS2 := (ih u2 hu2lt hu2H).1 hf2
            have hLeafEq :
                Finset.univ.filter (fun i : Fin t => i.val ∈ reachAct t k C v w) =
                Finset.univ.filter (fun i : Fin t => i.val ∈ reachAct t k C v u1) ∪
                Finset.univ.filter (fun i : Fin t => i.val ∈ reachAct t k C v u2) := by
              ext i
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [reachAct_eq, hact]
              simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton]
              constructor
              · rintro (hEq | ⟨c, rfl | rfl, hic⟩)
                · omega
                · exact Or.inl hic
                · exact Or.inr hic
              · rintro (h1 | h2)
                · exact Or.inr ⟨u1, Or.inl rfl, h1⟩
                · exact Or.inr ⟨u2, Or.inr rfl, h2⟩
            rw [hLeafEq]
            refine ⟨fun i hi => ?_, fun r => ?_⟩
            · rcases Finset.mem_union.mp hi with h1 | h2
              · exact hS1.1 i h1
              · exact hS2.1 i h2
            · rw [hval r, hS1.2 r, hS2.2 r]
              by_cases h1 : ∃ i ∈ Finset.univ.filter (fun i : Fin t => i.val ∈ reachAct t k C v u1),
                  r.val.testBit i.val = true <;>
              by_cases h2 : ∃ i ∈ Finset.univ.filter (fun i : Fin t => i.val ∈ reachAct t k C v u2),
                  r.val.testBit i.val = true <;>
              simp [h1, h2, Finset.mem_union, or_and_right, exists_or]
  have hy_eq : wfVal t k C b.val = y := funext hfb
  rw [← hy_eq]
  by_cases hbt : b.val = t
  · left
    refine ⟨∅, by simp, fun r => ?_⟩
    rw [hbt]; unfold wfVal
    rw [wires_getD_input C _ (by rw [rawVec_length]; omega), rawVec_getD_false]
    simp
  · by_cases hbt1 : b.val = t + 1
    · right; left
      refine ⟨∅, by simp, fun r => ?_⟩
      rw [hbt1]; unfold wfVal
      rw [wires_getD_input C _ (by rw [rawVec_length]; omega), rawVec_getD_true]
      simp
    · have hbH : b.val ∈ H := by
        rw [hH_eq_union, Finset.mem_union]
        by_cases hlt : b.val < t
        · exact Or.inl (Finset.mem_range.mpr hlt)
        · have hbge : t + 2 ≤ b.val := by omega
          have hj : b.val - (t + 2) < C.size := by omega
          have hmem := hHg_all (b.val - (t + 2)) hj
          have heq : t + 2 + (b.val - (t + 2)) = b.val := by omega
          rw [heq] at hmem
          exact Or.inr hmem
      cases hbv : wfVal t k C b.val v
      · exact Or.inl ⟨_, (hClassify b.val hbH).1 hbv⟩
      · exact Or.inr ((hClassify b.val hbH).2 hbv)

def ValidCB (N : Nat) (gs : List Gate) : Prop :=
  FanInTwo ⟨gs, 0⟩ ∧ ReadsBack N ⟨gs, 0⟩

def evalW (gs : List Gate) (x : List Bool) (w : Nat) : Bool :=
  (gs.foldl stepWires x).getD w false

def depthW (N : Nat) (gs : List Gate) (w : Nat) : Nat :=
  (gs.foldl stepDepths (List.replicate N 0)).getD w 0

def Extends (N : Nat) (gs gs' : List Gate) : Prop :=
  ValidCB N gs' ∧ gs.length ≤ gs'.length ∧
  (∀ (x : List Bool), x.length = N → ∀ w < N + gs.length, evalW gs' x w = evalW gs x w) ∧
  (∀ w < N + gs.length, depthW N gs' w = depthW N gs w)

lemma Extends.refl {N : Nat} {gs : List Gate} (hv : ValidCB N gs) : Extends N gs gs :=
  ⟨hv, le_refl _, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

lemma Extends.trans {N : Nat} {gs1 gs2 gs3 : List Gate}
    (h12 : Extends N gs1 gs2) (h23 : Extends N gs2 gs3) : Extends N gs1 gs3 :=
  ⟨h23.1, le_trans h12.2.1 h23.2.1,
    fun x hx w hw => (h23.2.2.1 x hx w (by have := h12.2.1; omega)).trans (h12.2.2.1 x hx w hw),
    fun w hw => (h23.2.2.2 w (by have := h12.2.1; omega)).trans (h12.2.2.2 w hw)⟩

lemma validCB_nil (N : Nat) : ValidCB N [] :=
  ⟨fun _ hg => by simp at hg, fun _ hj => by simp at hj⟩

lemma evalW_input (N : Nat) (gs : List Gate) (x : List Bool) (hx : x.length = N)
    {w : Nat} (hw : w < N) : evalW gs x w = x.getD w false :=
  (foldl_stepWires_len_prefix gs x).2 w (by omega)

lemma depthW_input (N : Nat) (gs : List Gate) {w : Nat} (hw : w < N) :
    depthW N gs w = 0 := by
  have h := (foldl_stepDepths_len_prefix gs (List.replicate N 0)).2 w (by simp [hw])
  unfold depthW
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hw]),
    List.getElem_replicate, Option.getD_some]

def cbPush (N : Nat) (gs : List Gate) (g : Gate) : List Gate × Nat :=
  (gs ++ [g], N + gs.length)

lemma cbPush_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (g : Gate)
    (hfit : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hrb : ∀ w ∈ g.inputs, w < N + gs.length) :
    let r := cbPush N gs g
    Extends N gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < N + r.1.length ∧
    (∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 = g.op.eval (g.inputs.map (fun i => evalW gs x i))) ∧
    depthW N r.1 r.2 = (g.inputs.map (fun i => depthW N gs i)).foldr max 0 + 1 := by
  dsimp only [cbPush]
  have hv' : ValidCB N (gs ++ [g]) := by
    refine ⟨?_, ?_⟩
    · intro g' hg'
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with h1 | rfl
      · exact hv.1 g' h1
      · exact hfit
    · intro j hj v hv_in
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < gs.length
      · have hgat : gateAt ⟨gs ++ [g], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        rw [hgat] at hv_in
        exact hv.2 j hlt v hv_in
      · have hjeq : j = gs.length := by omega
        subst hjeq
        have hgat : gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hgat] at hv_in
        exact hrb v hv_in
  refine ⟨⟨hv', by simp, fun x hx w hw => ?_, fun w hw => ?_⟩, by simp, by simp,
    fun x hx => ?_, ?_⟩
  · unfold evalW
    rw [List.foldl_append]; dsimp only [List.foldl, stepWires]
    have hlen : (gs.foldl stepWires x).length = N + gs.length := by
      rw [(foldl_stepWires_len_prefix gs x).1, hx]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : w < (gs.foldl stepWires x).length)]
  · unfold depthW
    rw [List.foldl_append]; dsimp only [List.foldl, stepDepths]
    have hlen : (gs.foldl stepDepths (List.replicate N 0)).length = N + gs.length := by
      rw [(foldl_stepDepths_len_prefix gs (List.replicate N 0)).1, List.length_replicate]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : w < (gs.foldl stepDepths (List.replicate N 0)).length)]
  · unfold evalW
    rw [List.foldl_append]; dsimp only [List.foldl, stepWires]
    have hlen : (gs.foldl stepWires x).length = N + gs.length := by
      rw [(foldl_stepWires_len_prefix gs x).1, hx]
    rw [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · unfold depthW
    rw [List.foldl_append]; dsimp only [List.foldl, stepDepths]
    have hlen : (gs.foldl stepDepths (List.replicate N 0)).length = N + gs.length := by
      rw [(foldl_stepDepths_len_prefix gs (List.replicate N 0)).1, List.length_replicate]
    rw [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

def cbConstFalse (N : Nat) (gs : List Gate) : List Gate × Nat :=
  cbPush N gs ⟨GateOp.or, []⟩

def cbConstTrue (N : Nat) (gs : List Gate) : List Gate × Nat :=
  cbPush N gs ⟨GateOp.and, []⟩

def cbAnd (N : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  cbPush N gs ⟨GateOp.and, [a, b]⟩

def cbOr (N : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  cbPush N gs ⟨GateOp.or, [a, b]⟩

def cbNot (N : Nat) (gs : List Gate) (a : Nat) : List Gate × Nat :=
  cbPush N gs ⟨GateOp.not, [a]⟩

lemma cbConstFalse_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) :
    let r := cbConstFalse N gs
    Extends N gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < N + r.1.length ∧
    (∀ (x : List Bool), x.length = N → evalW r.1 x r.2 = false) ∧
    depthW N r.1 r.2 = 1 := by
  have h := cbPush_spec N gs hv ⟨GateOp.or, []⟩ (by simp) (by simp)
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_, ?_⟩
  · dsimp only [cbConstFalse]; rw [h.2.2.2.1 x hx]; rfl
  · dsimp only [cbConstFalse]; rw [h.2.2.2.2]; simp

lemma cbConstTrue_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) :
    let r := cbConstTrue N gs
    Extends N gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < N + r.1.length ∧
    (∀ (x : List Bool), x.length = N → evalW r.1 x r.2 = true) ∧
    depthW N r.1 r.2 = 1 := by
  have h := cbPush_spec N gs hv ⟨GateOp.and, []⟩ (by simp) (by simp)
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_, ?_⟩
  · dsimp only [cbConstTrue]; rw [h.2.2.2.1 x hx]; rfl
  · dsimp only [cbConstTrue]; rw [h.2.2.2.2]; simp

lemma cbAnd_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (a b : Nat)
    (ha : a < N + gs.length) (hb : b < N + gs.length) :
    let r := cbAnd N gs a b
    Extends N gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < N + r.1.length ∧
    (∀ (x : List Bool), x.length = N → evalW r.1 x r.2 = (evalW gs x a && evalW gs x b)) ∧
    depthW N r.1 r.2 = max (depthW N gs a) (depthW N gs b) + 1 := by
  have h := cbPush_spec N gs hv ⟨GateOp.and, [a, b]⟩ (by simp) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption)
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_, ?_⟩
  · dsimp only [cbAnd]; rw [h.2.2.2.1 x hx]; simp [GateOp.eval]
  · dsimp only [cbAnd]; rw [h.2.2.2.2]; simp

lemma cbOr_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (a b : Nat)
    (ha : a < N + gs.length) (hb : b < N + gs.length) :
    let r := cbOr N gs a b
    Extends N gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < N + r.1.length ∧
    (∀ (x : List Bool), x.length = N → evalW r.1 x r.2 = (evalW gs x a || evalW gs x b)) ∧
    depthW N r.1 r.2 = max (depthW N gs a) (depthW N gs b) + 1 := by
  have h := cbPush_spec N gs hv ⟨GateOp.or, [a, b]⟩ (by simp) (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption)
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_, ?_⟩
  · dsimp only [cbOr]; rw [h.2.2.2.1 x hx]; simp [GateOp.eval]
  · dsimp only [cbOr]; rw [h.2.2.2.2]; simp

lemma cbNot_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (a : Nat)
    (ha : a < N + gs.length) :
    let r := cbNot N gs a
    Extends N gs r.1 ∧ r.1.length = gs.length + 1 ∧ r.2 < N + r.1.length ∧
    (∀ (x : List Bool), x.length = N → evalW r.1 x r.2 = !(evalW gs x a)) ∧
    depthW N r.1 r.2 = depthW N gs a + 1 := by
  have h := cbPush_spec N gs hv ⟨GateOp.not, [a]⟩ (by simp) (by
    intro w hw; simp only [List.mem_singleton] at hw; subst hw; exact ha)
  refine ⟨h.1, h.2.1, h.2.2.1, fun x hx => ?_, ?_⟩
  · dsimp only [cbNot]; rw [h.2.2.2.1 x hx]; simp [GateOp.eval]
  · dsimp only [cbNot]; rw [h.2.2.2.2]; simp

def cbOrFold (N : Nat) : List Gate → Nat → List Nat → List Gate × Nat
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
    let r1 := cbOr N gs acc w
    cbOrFold N r1.1 r1.2 ws

lemma cbOrFold_spec (N : Nat) : ∀ (ws : List Nat) (gs : List Gate) (acc : Nat),
    ValidCB N gs → acc < N + gs.length → (∀ w ∈ ws, w < N + gs.length) →
    let r := cbOrFold N gs acc ws
    Extends N gs r.1 ∧ r.1.length = gs.length + ws.length ∧ r.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 = (evalW gs x acc || ws.any (fun w => evalW gs x w)) := by
  intro ws
  induction ws with
  | nil =>
    intro gs acc hv hacc _
    exact ⟨Extends.refl hv, by simp [cbOrFold], hacc, fun x _ => by simp [cbOrFold]⟩
  | cons w ws ih =>
    intro gs acc hv hacc hws
    dsimp only [cbOrFold]
    have hw : w < N + gs.length := hws w (by simp)
    rcases cbOr_spec N gs hv acc w hacc hw with ⟨e1, l1, w1, ev1, _⟩
    set r1 := cbOr N gs acc w
    rcases ih r1.1 r1.2 e1.1 w1 (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega) with
      ⟨e2, l2, w2, ev2⟩
    refine ⟨e1.trans e2, by simp [l2, l1]; omega, w2, fun x hx => ?_⟩
    rw [ev2 x hx, ev1 x hx]
    have hmap : ws.any (fun u => evalW r1.1 x u) = ws.any (fun u => evalW gs x u) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨u, hu, hev⟩
        rw [e1.2.2.1 x hx u (hws u (List.mem_cons_of_mem _ hu))] at hev
        exact ⟨u, hu, hev⟩
      · rintro ⟨u, hu, hev⟩
        refine ⟨u, hu, ?_⟩
        rw [e1.2.2.1 x hx u (hws u (List.mem_cons_of_mem _ hu))]
        exact hev
    rw [hmap, List.any_cons, Bool.or_assoc]

def cbAndFold (N : Nat) : List Gate → Nat → List Nat → List Gate × Nat
  | gs, acc, [] => (gs, acc)
  | gs, acc, w :: ws =>
    let r1 := cbAnd N gs acc w
    cbAndFold N r1.1 r1.2 ws

lemma cbAndFold_spec (N : Nat) : ∀ (ws : List Nat) (gs : List Gate) (acc : Nat),
    ValidCB N gs → acc < N + gs.length → (∀ w ∈ ws, w < N + gs.length) →
    let r := cbAndFold N gs acc ws
    Extends N gs r.1 ∧ r.1.length = gs.length + ws.length ∧ r.2 < N + r.1.length ∧
    ∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 = (evalW gs x acc && ws.all (fun w => evalW gs x w)) := by
  intro ws
  induction ws with
  | nil =>
    intro gs acc hv hacc _
    exact ⟨Extends.refl hv, by simp [cbAndFold], hacc, fun x _ => by simp [cbAndFold]⟩
  | cons w ws ih =>
    intro gs acc hv hacc hws
    dsimp only [cbAndFold]
    have hw : w < N + gs.length := hws w (by simp)
    rcases cbAnd_spec N gs hv acc w hacc hw with ⟨e1, l1, w1, ev1, _⟩
    set r1 := cbAnd N gs acc w
    rcases ih r1.1 r1.2 e1.1 w1 (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega) with
      ⟨e2, l2, w2, ev2⟩
    refine ⟨e1.trans e2, by simp [l2, l1]; omega, w2, fun x hx => ?_⟩
    rw [ev2 x hx, ev1 x hx]
    have hmap : ws.all (fun u => evalW r1.1 x u) = ws.all (fun u => evalW gs x u) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor
      · intro hall u hu
        have hev := hall u hu
        rwa [e1.2.2.1 x hx u (hws u (List.mem_cons_of_mem _ hu))] at hev
      · intro hall u hu
        rw [e1.2.2.1 x hx u (hws u (List.mem_cons_of_mem _ hu))]
        exact hall u hu
    rw [hmap, List.all_cons, Bool.and_assoc]

lemma list_any_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

lemma list_all_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a (by simp), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

lemma list_filter_partition_len {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

lemma tightForm_imp_joined {t k : Nat} (hk2 : k ≤ 2 ^ t)
    {v : Fin k} (hv : EligibleAt t k v) {y : Fin k → Bool}
    (hT : TightForm t k v y) : Joined t k (deltaFn v) y := by
  let Zl : List (Fin t) := (List.finRange t).filter (fun i => !v.val.testBit i.val)
  let Ol : List (Fin t) := (List.finRange t).filter (fun i => v.val.testBit i.val)
  have hZO_len : Zl.length + Ol.length = t := by
    have h := list_filter_partition_len (List.finRange t) (fun i : Fin t => v.val.testBit i.val)
    rw [List.length_finRange] at h
    dsimp only [Zl, Ol]
    omega
  have hZl_ne : Zl ≠ [] := by
    rcases hv.1 with ⟨i0, hi0⟩
    intro hemp
    have hmem : i0 ∈ Zl := List.mem_filter.mpr ⟨List.mem_finRange i0, by simp [hi0]⟩
    rw [hemp] at hmem; simp at hmem
  have hmem_Zl : ∀ i : Fin t, i ∈ Zl ↔ v.val.testBit i.val = false := by
    intro i; simp [Zl, List.mem_finRange]
  have hmem_Ol : ∀ i : Fin t, i ∈ Ol ↔ v.val.testBit i.val = true := by
    intro i; simp [Ol, List.mem_finRange]
  have hdelta_char : ∀ r : Fin k,
      (!(Zl.any (fun i => r.val.testBit i.val)) && Ol.all (fun i => r.val.testBit i.val)) =
        deltaFn v r := by
    intro r
    unfold deltaFn
    by_cases hrv : r = v
    · subst hrv; simp only [decide_true]
      have h1 : Zl.any (fun i => r.val.testBit i.val) = false := by
        rw [List.any_eq_false]; intro i hi
        rw [hmem_Zl] at hi; simp [hi]
      have h2 : Ol.all (fun i => r.val.testBit i.val) = true := by
        rw [List.all_eq_true]; intro i hi
        rw [hmem_Ol] at hi; exact hi
      rw [h1, h2]; rfl
    · simp only [decide_eq_false hrv]
      by_contra hnt
      have hboth : !(Zl.any (fun i => r.val.testBit i.val)) = true ∧
          Ol.all (fun i => r.val.testBit i.val) = true := by
        cases h1 : Zl.any (fun i => r.val.testBit i.val) <;>
        cases h2 : Ol.all (fun i => r.val.testBit i.val) <;> simp [h1, h2] at hnt ⊢
      have hz0 : Zl.any (fun i => r.val.testBit i.val) = false := by
        cases h1 : Zl.any (fun i => r.val.testBit i.val) <;> simp [h1] at hboth ⊢
      apply hrv
      apply Fin.ext
      apply eq_of_testBit_lt (t := t) (lt_of_lt_of_le r.isLt hk2) (lt_of_lt_of_le v.isLt hk2)
      intro i
      cases hvi : v.val.testBit i.val
      · have hiZ : i ∈ Zl := (hmem_Zl i).mpr hvi
        have hri : r.val.testBit i.val ≠ true := List.any_eq_false.mp hz0 i hiZ
        exact Bool.eq_false_of_not_eq_true hri
      · have hiO : i ∈ Ol := (hmem_Ol i).mpr hvi
        exact List.all_eq_true.mp hboth.2 i hiO
  have hval_in : ∀ (r : Fin k) (l : List (Fin t)),
      (l.map Fin.val).any (fun w => evalW [] (RawVec t k r) w) =
        l.any (fun i => r.val.testBit i.val) := by
    intro r l
    induction l with
    | nil => rfl
    | cons i ls ih =>
      simp only [List.map_cons, List.any_cons, ih]
      rw [evalW_input (t + 2) [] _ (rawVec_length t k r) (by omega), rawVec_getD_lt t k r i.isLt]
  have hval_all : ∀ (r : Fin k) (l : List (Fin t)),
      (l.map Fin.val).all (fun w => evalW [] (RawVec t k r) w) =
        l.all (fun i => r.val.testBit i.val) := by
    intro r l
    induction l with
    | nil => rfl
    | cons i ls ih =>
      simp only [List.map_cons, List.all_cons, ih]
      rw [evalW_input (t + 2) [] _ (rawVec_length t k r) (by omega), rawVec_getD_lt t k r i.isLt]
  have hlt_map : ∀ (l : List (Fin t)), ∀ w ∈ l.map Fin.val, w < t + 2 := by
    intro l w hw
    rcases List.mem_map.mp hw with ⟨i, _, rfl⟩
    omega
  rcases hT with ⟨S, hS1, hS2⟩ | ⟨T, hT1, hT2⟩ | ⟨T, hT1, hT2⟩
  · let Sl : List (Fin t) := Zl.filter (fun i => decide (i ∈ S))
    let Zml : List (Fin t) := Zl.filter (fun i => !(decide (i ∈ S)))
    have hSl_len : Sl.length + Zml.length = Zl.length :=
      list_filter_partition_len Zl (fun i => decide (i ∈ S))
    have hSl_mem : ∀ i : Fin t, i ∈ Sl ↔ i ∈ S := by
      intro i; simp only [Sl, List.mem_filter, hmem_Zl, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hS1 i h, h⟩⟩
    cases hSl : Sl with
    | nil =>
      cases hZl : Zl with
      | nil => exact absurd hZl hZl_ne
      | cons z0 zs =>
        have hz0_lt : z0.val < t + 2 := by omega
        rcases cbOrFold_spec (t + 2) (zs.map Fin.val) [] z0.val (validCB_nil (t + 2))
          (by simpa using hz0_lt) (fun w hw => by simpa using hlt_map zs w hw) with ⟨e1, l1, w1, ev1⟩
        set r1 := cbOrFold (t + 2) [] z0.val (zs.map Fin.val)
        rcases cbNot_spec (t + 2) r1.1 e1.1 r1.2 w1 with ⟨e2, l2, w2, ev2, _⟩
        set r2 := cbNot (t + 2) r1.1 r1.2
        rcases cbAndFold_spec (t + 2) (Ol.map Fin.val) r2.1 r2.2 e2.1 w2
          (fun w hw => by have := hlt_map Ol w hw; omega) with ⟨e3, l3, w3, ev3⟩
        set r3 := cbAndFold (t + 2) r2.1 r2.2 (Ol.map Fin.val)
        have hlen3 : r3.1.length = t := by
          simp only [List.length_nil, List.length_map] at l1 l3
          rw [hZl, List.length_cons] at hZO_len
          omega
        refine ⟨⟨r3.1, 0⟩, (e1.trans (e2.trans e3)).1, by simp [Circuit.size, hlen3],
          ⟨r3.2, by simpa [Circuit.size] using w3⟩, ⟨t, by omega⟩, fun r => ?_⟩
        refine ⟨?_, ?_⟩
        · change evalW r3.1 (RawVec t k r) r3.2 = deltaFn v r
          rw [ev3 _ (rawVec_length t k r), ev2 _ (rawVec_length t k r), ev1 _ (rawVec_length t k r)]
          have he12 := e1.trans e2
          have hall : (Ol.map Fin.val).all (fun w => evalW r2.1 (RawVec t k r) w) =
              Ol.all (fun i => r.val.testBit i.val) := by
            rw [← hval_all r Ol]
            apply list_all_congr
            intro w hw; exact he12.2.2.1 _ (rawVec_length t k r) w (by simpa using hlt_map Ol w hw)
          have hZeq : (r.val.testBit z0.val || zs.any (fun i => r.val.testBit i.val)) =
              Zl.any (fun i => r.val.testBit i.val) := by rw [hZl, List.any_cons]
          rw [hall, evalW_input (t + 2) [] _ (rawVec_length t k r) hz0_lt,
            rawVec_getD_lt t k r z0.isLt, hval_in r zs, hZeq, hdelta_char r]
        · change evalW r3.1 (RawVec t k r) t = y r
          rw [evalW_input (t + 2) r3.1 _ (rawVec_length t k r) (by omega), rawVec_getD_false, hS2 r]
          symm; rw [decide_eq_false_iff_not]; rintro ⟨i, hi, _⟩
          have hmem := (hSl_mem i).mpr hi
          rw [hSl] at hmem; simp at hmem
    | cons s0 ss =>
      have hs0_lt : s0.val < t + 2 := by omega
      rcases cbOrFold_spec (t + 2) (ss.map Fin.val) [] s0.val (validCB_nil (t + 2))
        (by simpa using hs0_lt) (fun w hw => by simpa using hlt_map ss w hw) with ⟨e1, l1, w1, ev1⟩
      set r1 := cbOrFold (t + 2) [] s0.val (ss.map Fin.val)
      rcases cbOrFold_spec (t + 2) (Zml.map Fin.val) r1.1 r1.2 e1.1 w1
        (fun w hw => by have := hlt_map Zml w hw; omega) with ⟨e2, l2, w2, ev2⟩
      set r2 := cbOrFold (t + 2) r1.1 r1.2 (Zml.map Fin.val)
      rcases cbNot_spec (t + 2) r2.1 e2.1 r2.2 w2 with ⟨e3, l3, w3, ev3, _⟩
      set r3 := cbNot (t + 2) r2.1 r2.2
      rcases cbAndFold_spec (t + 2) (Ol.map Fin.val) r3.1 r3.2 e3.1 w3
        (fun w hw => by have := hlt_map Ol w hw; omega) with ⟨e4, l4, w4, ev4⟩
      set r4 := cbAndFold (t + 2) r3.1 r3.2 (Ol.map Fin.val)
      have hlen4 : r4.1.length = t := by
        simp only [List.length_nil, List.length_map] at l1 l2 l4
        rw [hSl, List.length_cons] at hSl_len
        omega
      have he14 := e1.trans (e2.trans (e3.trans e4))
      have he24 := e2.trans (e3.trans e4)
      have he13 := e1.trans (e2.trans e3)
      refine ⟨⟨r4.1, 0⟩, he14.1, by simp [Circuit.size, hlen4],
        ⟨r4.2, by simpa [Circuit.size] using w4⟩,
        ⟨r1.2, by have := he24.2.1; simp [Circuit.size]; omega⟩, fun r => ?_⟩
      have hSl_eval : evalW r1.1 (RawVec t k r) r1.2 = Sl.any (fun i => r.val.testBit i.val) := by
        have hSeq : (r.val.testBit s0.val || ss.any (fun i => r.val.testBit i.val)) =
            Sl.any (fun i => r.val.testBit i.val) := by rw [hSl, List.any_cons]
        rw [ev1 _ (rawVec_length t k r), evalW_input (t + 2) [] _ (rawVec_length t k r) hs0_lt,
          rawVec_getD_lt t k r s0.isLt, hval_in r ss, hSeq]
      refine ⟨?_, ?_⟩
      · change evalW r4.1 (RawVec t k r) r4.2 = deltaFn v r
        rw [ev4 _ (rawVec_length t k r), ev3 _ (rawVec_length t k r), ev2 _ (rawVec_length t k r),
          hSl_eval]
        have hZml_ev : (Zml.map Fin.val).any (fun w => evalW r1.1 (RawVec t k r) w) =
            Zml.any (fun i => r.val.testBit i.val) := by
          rw [← hval_in r Zml]
          apply list_any_congr
          intro w hw; exact e1.2.2.1 _ (rawVec_length t k r) w (by simpa using hlt_map Zml w hw)
        have hOl_ev : (Ol.map Fin.val).all (fun w => evalW r3.1 (RawVec t k r) w) =
            Ol.all (fun i => r.val.testBit i.val) := by
          rw [← hval_all r Ol]
          apply list_all_congr
          intro w hw; exact he13.2.2.1 _ (rawVec_length t k r) w (by simpa using hlt_map Ol w hw)
        have hZl_or : (Sl.any (fun i => r.val.testBit i.val) || Zml.any (fun i => r.val.testBit i.val)) =
            Zl.any (fun i => r.val.testBit i.val) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, List.any_eq_true, Sl, Zml, List.mem_filter]
          constructor
          · rintro (⟨i, ⟨hi, _⟩, hr⟩ | ⟨i, ⟨hi, _⟩, hr⟩) <;> exact ⟨i, hi, hr⟩
          · rintro ⟨i, hi, hr⟩
            by_cases hiS : i ∈ S
            · exact Or.inl ⟨i, ⟨hi, by simp [hiS]⟩, hr⟩
            · exact Or.inr ⟨i, ⟨hi, by simp [hiS]⟩, hr⟩
        rw [hZml_ev, hOl_ev, hZl_or, hdelta_char r]
      · change evalW r4.1 (RawVec t k r) r1.2 = y r
        rw [he24.2.2.1 _ (rawVec_length t k r) r1.2 w1, hSl_eval, hS2 r]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, decide_eq_true_eq, hSl_mem]
  · let Tl : List (Fin t) := Ol.filter (fun i => decide (i ∈ T))
    let Oml : List (Fin t) := Ol.filter (fun i => !(decide (i ∈ T)))
    have hTl_len : Tl.length + Oml.length = Ol.length :=
      list_filter_partition_len Ol (fun i => decide (i ∈ T))
    have hTl_mem : ∀ i : Fin t, i ∈ Tl ↔ i ∈ T := by
      intro i; simp only [Tl, List.mem_filter, hmem_Ol, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hT1 i h, h⟩⟩
    cases hZl : Zl with
    | nil => exact absurd hZl hZl_ne
    | cons z0 zs =>
      have hz0_lt : z0.val < t + 2 := by omega
      rcases cbOrFold_spec (t + 2) (zs.map Fin.val) [] z0.val (validCB_nil (t + 2))
        (by simpa using hz0_lt) (fun w hw => by simpa using hlt_map zs w hw) with ⟨e1, l1, w1, ev1⟩
      set r1 := cbOrFold (t + 2) [] z0.val (zs.map Fin.val)
      rcases cbNot_spec (t + 2) r1.1 e1.1 r1.2 w1 with ⟨e2, l2, w2, ev2, _⟩
      set r2 := cbNot (t + 2) r1.1 r1.2
      have he12 := e1.trans e2
      have hgStar_ev : ∀ r : Fin k, evalW r2.1 (RawVec t k r) r2.2 = !(Zl.any (fun i => r.val.testBit i.val)) := by
        intro r
        have hZeq : (r.val.testBit z0.val || zs.any (fun i => r.val.testBit i.val)) =
            Zl.any (fun i => r.val.testBit i.val) := by rw [hZl, List.any_cons]
        rw [ev2 _ (rawVec_length t k r), ev1 _ (rawVec_length t k r),
          evalW_input (t + 2) [] _ (rawVec_length t k r) hz0_lt,
          rawVec_getD_lt t k r z0.isLt, hval_in r zs, hZeq]
      cases hTl : Tl with
      | nil =>
        rcases cbAndFold_spec (t + 2) (Ol.map Fin.val) r2.1 r2.2 e2.1 w2
          (fun w hw => by have := hlt_map Ol w hw; omega) with ⟨e3, l3, w3, ev3⟩
        set r3 := cbAndFold (t + 2) r2.1 r2.2 (Ol.map Fin.val)
        have hlen3 : r3.1.length = t := by
          simp only [List.length_nil, List.length_map] at l1 l3
          rw [hZl, List.length_cons] at hZO_len
          omega
        refine ⟨⟨r3.1, 0⟩, (he12.trans e3).1, by simp [Circuit.size, hlen3],
          ⟨r3.2, by simpa [Circuit.size] using w3⟩, ⟨t + 1, by omega⟩, fun r => ?_⟩
        refine ⟨?_, ?_⟩
        · change evalW r3.1 (RawVec t k r) r3.2 = deltaFn v r
          rw [ev3 _ (rawVec_length t k r), hgStar_ev r]
          have hOl_ev : (Ol.map Fin.val).all (fun w => evalW r2.1 (RawVec t k r) w) =
              Ol.all (fun i => r.val.testBit i.val) := by
            rw [← hval_all r Ol]
            apply list_all_congr
            intro w hw; exact he12.2.2.1 _ (rawVec_length t k r) w (by simpa using hlt_map Ol w hw)
          rw [hOl_ev, hdelta_char r]
        · change evalW r3.1 (RawVec t k r) (t + 1) = y r
          rw [evalW_input (t + 2) r3.1 _ (rawVec_length t k r) (by omega), rawVec_getD_true, hT2 r]
          symm; rw [decide_eq_true_iff]; intro i hi
          have hmem := (hTl_mem i).mpr hi; rw [hTl] at hmem; simp at hmem
      | cons t0 ts =>
        have ht0_lt : t0.val < t + 2 := by omega
        rcases cbAndFold_spec (t + 2) (ts.map Fin.val) r2.1 t0.val e2.1
          (by omega) (fun w hw => by have := hlt_map ts w hw; omega) with ⟨e3, l3, w3, ev3⟩
        set r3 := cbAndFold (t + 2) r2.1 t0.val (ts.map Fin.val)
        rcases cbAnd_spec (t + 2) r3.1 e3.1 r2.2 r3.2 (by have := e3.2.1; omega) w3 with ⟨e4, l4, w4, ev4, _⟩
        set r4 := cbAnd (t + 2) r3.1 r2.2 r3.2
        rcases cbAndFold_spec (t + 2) (Oml.map Fin.val) r4.1 r4.2 e4.1 w4
          (fun w hw => by have := hlt_map Oml w hw; omega) with ⟨e5, l5, w5, ev5⟩
        set r5 := cbAndFold (t + 2) r4.1 r4.2 (Oml.map Fin.val)
        have hlen5 : r5.1.length = t := by
          simp only [List.length_nil, List.length_map] at l1 l3 l5
          rw [hZl, List.length_cons] at hZO_len
          rw [hTl, List.length_cons] at hTl_len
          omega
        have he15 := he12.trans (e3.trans (e4.trans e5))
        have he45 := e4.trans e5
        have he14 := he12.trans (e3.trans e4)
        have hTl_eval : ∀ r : Fin k, evalW r3.1 (RawVec t k r) r3.2 = Tl.all (fun i => r.val.testBit i.val) := by
          intro r
          rw [ev3 _ (rawVec_length t k r),
            he12.2.2.1 _ (rawVec_length t k r) t0.val (by omega),
            evalW_input (t + 2) [] _ (rawVec_length t k r) ht0_lt, rawVec_getD_lt t k r t0.isLt]
          have hts_ev : (ts.map Fin.val).all (fun w => evalW r2.1 (RawVec t k r) w) =
              ts.all (fun i => r.val.testBit i.val) := by
            rw [← hval_all r ts]
            apply list_all_congr
            intro w hw; exact he12.2.2.1 _ (rawVec_length t k r) w (by simpa using hlt_map ts w hw)
          have hTeq : (r.val.testBit t0.val && ts.all (fun i => r.val.testBit i.val)) =
              Tl.all (fun i => r.val.testBit i.val) := by rw [hTl, List.all_cons]
          rw [hts_ev, hTeq]
        refine ⟨⟨r5.1, 0⟩, he15.1, by simp [Circuit.size, hlen5],
          ⟨r5.2, by simpa [Circuit.size] using w5⟩,
          ⟨r3.2, by have := he45.2.1; simp [Circuit.size]; omega⟩, fun r => ?_⟩
        refine ⟨?_, ?_⟩
        · change evalW r5.1 (RawVec t k r) r5.2 = deltaFn v r
          rw [ev5 _ (rawVec_length t k r), ev4 _ (rawVec_length t k r),
            e3.2.2.1 _ (rawVec_length t k r) r2.2 w2, hgStar_ev r, hTl_eval r]
          have hOml_ev : (Oml.map Fin.val).all (fun w => evalW r4.1 (RawVec t k r) w) =
              Oml.all (fun i => r.val.testBit i.val) := by
            rw [← hval_all r Oml]
            apply list_all_congr
            intro w hw; exact he14.2.2.1 _ (rawVec_length t k r) w (by simpa using hlt_map Oml w hw)
          have hOl_and : (Tl.all (fun i => r.val.testBit i.val) && Oml.all (fun i => r.val.testBit i.val)) =
              Ol.all (fun i => r.val.testBit i.val) := by
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.and_eq_true, List.all_eq_true, Tl, Oml, List.mem_filter]
            constructor
            · rintro ⟨h1, h2⟩ i hi
              by_cases hiT : i ∈ T
              · exact h1 i ⟨hi, by simp [hiT]⟩
              · exact h2 i ⟨hi, by simp [hiT]⟩
            · intro h; exact ⟨fun i hi => h i hi.1, fun i hi => h i hi.1⟩
          rw [hOml_ev, Bool.and_assoc, hOl_and, hdelta_char r]
        · change evalW r5.1 (RawVec t k r) r3.2 = y r
          rw [he45.2.2.1 _ (rawVec_length t k r) r3.2 w3, hTl_eval r, hT2 r]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true, decide_eq_true_eq, hTl_mem]
  · let Tl : List (Fin t) := Ol.filter (fun i => decide (i ∈ T))
    let Oml : List (Fin t) := Ol.filter (fun i => !(decide (i ∈ T)))
    have hTl_len : Tl.length + Oml.length = Ol.length :=
      list_filter_partition_len Ol (fun i => decide (i ∈ T))
    have hTl_mem : ∀ i : Fin t, i ∈ Tl ↔ i ∈ T := by
      intro i; simp only [Tl, List.mem_filter, hmem_Ol, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hT1 i h, h⟩⟩
    cases hZl : Zl with
    | nil => exact absurd hZl hZl_ne
    | cons z0 zs =>
      have hz0_lt : z0.val < t + 2 := by omega
      rcases cbOrFold_spec (t + 2) (zs.map Fin.val) [] z0.val (validCB_nil (t + 2))
        (by simpa using hz0_lt) (fun w hw => by simpa using hlt_map zs w hw) with ⟨e1, l1, w1, ev1⟩
      set r1 := cbOrFold (t + 2) [] z0.val (zs.map Fin.val)
      rcases cbNot_spec (t + 2) r1.1 e1.1 r1.2 w1 with ⟨e2, l2, w2, ev2, _⟩
      set r2 := cbNot (t + 2) r1.1 r1.2
      have he12 := e1.trans e2
      have hgStar_ev : ∀ r : Fin k, evalW r2.1 (RawVec t k r) r2.2 = !(Zl.any (fun i => r.val.testBit i.val)) := by
        intro r
        have hZeq : (r.val.testBit z0.val || zs.any (fun i => r.val.testBit i.val)) =
            Zl.any (fun i => r.val.testBit i.val) := by rw [hZl, List.any_cons]
        rw [ev2 _ (rawVec_length t k r), ev1 _ (rawVec_length t k r),
          evalW_input (t + 2) [] _ (rawVec_length t k r) hz0_lt,
          rawVec_getD_lt t k r z0.isLt, hval_in r zs, hZeq]
      rcases cbAndFold_spec (t + 2) (Tl.map Fin.val) r2.1 r2.2 e2.1 w2
        (fun w hw => by have := hlt_map Tl w hw; omega) with ⟨e3, l3, w3, ev3⟩
      set r3 := cbAndFold (t + 2) r2.1 r2.2 (Tl.map Fin.val)
      rcases cbAndFold_spec (t + 2) (Oml.map Fin.val) r3.1 r3.2 e3.1 w3
        (fun w hw => by have := hlt_map Oml w hw; omega) with ⟨e4, l4, w4, ev4⟩
      set r4 := cbAndFold (t + 2) r3.1 r3.2 (Oml.map Fin.val)
      have hlen4 : r4.1.length = t := by
        simp only [List.length_nil, List.length_map] at l1 l3 l4
        rw [hZl, List.length_cons] at hZO_len
        omega
      have he13 := he12.trans e3
      have he14 := he13.trans e4
      have hr3_ev : ∀ r : Fin k, evalW r3.1 (RawVec t k r) r3.2 =
          (!(Zl.any (fun i => r.val.testBit i.val)) && Tl.all (fun i => r.val.testBit i.val)) := by
        intro r
        rw [ev3 _ (rawVec_length t k r), hgStar_ev r]
        have hTl_ev : (Tl.map Fin.val).all (fun w => evalW r2.1 (RawVec t k r) w) =
            Tl.all (fun i => r.val.testBit i.val) := by
          rw [← hval_all r Tl]
          apply list_all_congr
          intro w hw; exact he12.2.2.1 _ (rawVec_length t k r) w (by simpa using hlt_map Tl w hw)
        rw [hTl_ev]
      refine ⟨⟨r4.1, 0⟩, he14.1, by simp [Circuit.size, hlen4],
        ⟨r4.2, by simpa [Circuit.size] using w4⟩,
        ⟨r3.2, by have := e4.2.1; simp [Circuit.size]; omega⟩, fun r => ?_⟩
      refine ⟨?_, ?_⟩
      · change evalW r4.1 (RawVec t k r) r4.2 = deltaFn v r
        rw [ev4 _ (rawVec_length t k r), hr3_ev r]
        have hOml_ev : (Oml.map Fin.val).all (fun w => evalW r3.1 (RawVec t k r) w) =
            Oml.all (fun i => r.val.testBit i.val) := by
          rw [← hval_all r Oml]
          apply list_all_congr
          intro w hw; exact he13.2.2.1 _ (rawVec_length t k r) w (by simpa using hlt_map Oml w hw)
        have hOl_and : (Tl.all (fun i => r.val.testBit i.val) && Oml.all (fun i => r.val.testBit i.val)) =
            Ol.all (fun i => r.val.testBit i.val) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, List.all_eq_true, Tl, Oml, List.mem_filter]
          constructor
          · rintro ⟨h1, h2⟩ i hi
            by_cases hiT : i ∈ T
            · exact h1 i ⟨hi, by simp [hiT]⟩
            · exact h2 i ⟨hi, by simp [hiT]⟩
          · intro h; exact ⟨fun i hi => h i hi.1, fun i hi => h i hi.1⟩
        rw [hOml_ev, Bool.and_assoc, hOl_and, hdelta_char r]
      · change evalW r4.1 (RawVec t k r) r3.2 = y r
        rw [e4.2.2.1 _ (rawVec_length t k r) r3.2 w3, hr3_ev r, hT2 r]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true,
          decide_eq_true_eq, hmem_Zl, hTl_mem]
        constructor
        · rintro ⟨hz, ht⟩
          exact ⟨fun i hvi => Bool.eq_false_of_not_eq_true (hz i hvi), ht⟩
        · rintro ⟨hz, ht⟩
          exact ⟨fun i hvi hrt => (by rw [hz i hvi] at hrt; cases hrt), ht⟩

def candS (t k : Nat) (v : Fin k) (hv : EligibleAt t k v) (y : Fin k → Bool) : Finset (Fin t) :=
  Finset.univ.filter (fun i : Fin t =>
    v.val.testBit i.val = false ∧ y ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩ = true)

def candT (t k : Nat) (v : Fin k) (hv : EligibleAt t k v) (y : Fin k → Bool) : Finset (Fin t) :=
  Finset.univ.filter (fun i : Fin t =>
    v.val.testBit i.val = true ∧ y ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩ = false)

lemma form1_eq_candS {t k : Nat} {v : Fin k} (hv : EligibleAt t k v)
    {S : Finset (Fin t)} {y : Fin k → Bool} (h : form1 t k v S y) :
    S = candS t k v hv y := by
  ext i
  simp only [candS, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    refine ⟨h.1 i hi, ?_⟩
    rw [h.2 ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩, decide_eq_true_iff]
    refine ⟨i, hi, ?_⟩
    rw [testBit_xor_two_pow, if_pos rfl, h.1 i hi]; rfl
  · rintro ⟨hvi, hyi⟩
    rw [h.2 ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩, decide_eq_true_iff] at hyi
    rcases hyi with ⟨j, hj, hbit⟩
    rw [testBit_xor_two_pow] at hbit
    by_cases hij : i.val = j.val
    · have : i = j := Fin.ext hij; rwa [this]
    · rw [if_neg hij, h.1 j hj] at hbit; cases hbit

lemma form2_eq_candT {t k : Nat} {v : Fin k} (hv : EligibleAt t k v)
    {T : Finset (Fin t)} {y : Fin k → Bool} (h : form2 t k v T y) :
    T = candT t k v hv y := by
  ext i
  simp only [candT, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    refine ⟨h.1 i hi, ?_⟩
    rw [h.2 ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩, decide_eq_false_iff_not]
    intro hall
    have hbit := hall i hi
    rw [testBit_xor_two_pow, if_pos rfl, h.1 i hi] at hbit; cases hbit
  · rintro ⟨hvi, hyi⟩
    rw [h.2 ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩, decide_eq_false_iff_not] at hyi
    by_contra hiT
    apply hyi
    intro j hj
    rw [testBit_xor_two_pow]
    have hij : i.val ≠ j.val := fun heq => hiT (Fin.ext heq ▸ hj)
    rw [if_neg hij, h.1 j hj]

lemma form3_eq_candT {t k : Nat} {v : Fin k} (hv : EligibleAt t k v)
    {T : Finset (Fin t)} {y : Fin k → Bool} (h : form3 t k v T y) :
    T = candT t k v hv y := by
  ext i
  simp only [candT, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    refine ⟨h.1 i hi, ?_⟩
    rw [h.2 ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩, decide_eq_false_iff_not]
    intro hall
    have hbit := hall.2 i hi
    rw [testBit_xor_two_pow, if_pos rfl, h.1 i hi] at hbit; cases hbit
  · rintro ⟨hvi, hyi⟩
    rw [h.2 ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩, decide_eq_false_iff_not] at hyi
    by_contra hiT
    apply hyi
    refine ⟨fun j hvj => ?_, fun j hj => ?_⟩
    · rw [testBit_xor_two_pow]
      have hij : i.val ≠ j.val := fun heq => by rw [← heq, hvi] at hvj; cases hvj
      rw [if_neg hij, hvj]
    · rw [testBit_xor_two_pow]
      have hij : i.val ≠ j.val := fun heq => hiT (Fin.ext heq ▸ hj)
      rw [if_neg hij, h.1 j hj]

lemma tightForm_iff_cands {t k : Nat} {v : Fin k} (hv : EligibleAt t k v) (y : Fin k → Bool) :
    TightForm t k v y ↔
      form1 t k v (candS t k v hv y) y ∨
      form2 t k v (candT t k v hv y) y ∨
      form3 t k v (candT t k v hv y) y := by
  constructor
  · rintro (⟨S, hS⟩ | ⟨T, hT⟩ | ⟨T, hT⟩)
    · rw [form1_eq_candS hv hS] at hS; exact Or.inl hS
    · rw [form2_eq_candT hv hT] at hT; exact Or.inr (Or.inl hT)
    · rw [form3_eq_candT hv hT] at hT; exact Or.inr (Or.inr hT)
  · rintro (h1 | h2 | h3)
    · exact Or.inl ⟨_, h1⟩
    · exact Or.inr (Or.inl ⟨_, h2⟩)
    · exact Or.inr (Or.inr ⟨_, h3⟩)

def gateCh (C : Circuit) (n w : Nat) : Finset Nat :=
  if h : n ≤ w ∧ w < n + C.size then
    ((gateAt C (w - n)).inputs.filter (· < w)).toFinset
  else ∅

lemma gateCh_lt (C : Circuit) (n : Nat) {w u : Nat} (hu : u ∈ gateCh C n w) : u < w := by
  unfold gateCh at hu
  split_ifs at hu with h
  · exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hu)).2
  · simp at hu

lemma gateCh_of_lt (C : Circuit) (n : Nat) {w : Nat} (hw : w < n) : gateCh C n w = ∅ := by
  unfold gateCh; rw [dif_neg (by omega)]

lemma gateCh_card_le (C : Circuit) (n : Nat) (hFit : FanInTwo C) (w : Nat) :
    (gateCh C n w).card ≤ 2 := by
  unfold gateCh
  split_ifs with h
  · have hj : w - n < C.gates.length := by have := h.2; simp [Circuit.size] at this; omega
    have hlen := (hFit (gateAt C (w - n)) (by rw [gateAt_eq_getElem C hj]; exact List.getElem_mem hj)).2
    calc ((gateAt C (w - n)).inputs.filter (· < w)).toFinset.card
        ≤ ((gateAt C (w - n)).inputs.filter (· < w)).length := List.toFinset_card_le _
      _ ≤ (gateAt C (w - n)).inputs.length := List.length_filter_le _ _
      _ ≤ 2 := hlen
  · simp

def depWires (C : Circuit) (n w : Nat) : Finset Nat :=
  insert w ((gateCh C n w).attach.biUnion (fun u => depWires C n u.1))
termination_by w
decreasing_by exact gateCh_lt C n u.2

lemma depWires_eq (C : Circuit) (n w : Nat) :
    depWires C n w = insert w ((gateCh C n w).biUnion (depWires C n)) := by
  rw [depWires]
  congr 1; ext x
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, exists_prop]

lemma mem_depWires_self (C : Circuit) (n w : Nat) : w ∈ depWires C n w := by
  rw [depWires_eq]; exact Finset.mem_insert_self _ _

lemma depWires_le (C : Circuit) (n : Nat) : ∀ w x, x ∈ depWires C n w → x ≤ w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro x hx
    rw [depWires_eq, Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨u, hu, hxu⟩
    · exact le_refl _
    · exact le_trans (ih u (gateCh_lt C n hu) x hxu) (le_of_lt (gateCh_lt C n hu))

lemma depWires_trans (C : Circuit) (n : Nat) :
    ∀ w u x, u ∈ depWires C n w → x ∈ depWires C n u → x ∈ depWires C n w := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro u x hu hx
    rw [depWires_eq, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨c, hc, huc⟩
    · exact hx
    · rw [depWires_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hc, ih c (gateCh_lt C n hc) u x huc hx⟩)

lemma depWires_parent (C : Circuit) (n : Nat) :
    ∀ w x, x ∈ depWires C n w → x = w ∨ ∃ p ∈ depWires C n w, x ∈ gateCh C n p := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro x hx
    rw [depWires_eq, Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨u, hu, hxu⟩
    · exact Or.inl rfl
    · rcases ih u (gateCh_lt C n hu) x hxu with rfl | ⟨p, hp, hxp⟩
      · exact Or.inr ⟨w, mem_depWires_self C n w, hu⟩
      · have huw : u ∈ depWires C n w := by
          rw [depWires_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, hu, mem_depWires_self C n u⟩)
        exact Or.inr ⟨p, depWires_trans C n w u p huw hp, hxp⟩

lemma wires_agree_of_depWires (C : Circuit) (n : Nat) (hrb : ReadsBack n C)
    (x x' : List Bool) (hx : x.length = n) (hx' : x'.length = n) :
    ∀ w < n + C.size,
      (∀ i ∈ depWires C n w, i < n → x.getD i false = x'.getD i false) →
      (C.wires x).getD w false = (C.wires x').getD w false := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw hagree
    by_cases hlt : w < n
    · rw [wires_getD_input C x (by omega), wires_getD_input C x' (by omega)]
      exact hagree w (mem_depWires_self C n w) hlt
    · have hj : w - n < C.size := by omega
      have heq : n + (w - n) = w := by omega
      rw [← heq, wires_getD_gate C n x hx hrb hj, wires_getD_gate C n x' hx' hrb hj]
      apply congrArg (gateAt C (w - n)).op.eval
      apply List.map_congr_left
      intro u hu
      have hult : u < w := by have := hrb (w - n) hj u hu; omega
      have humem : u ∈ gateCh C n w := by
        unfold gateCh
        rw [dif_pos ⟨by omega, hw⟩, List.mem_toFinset, List.mem_filter]
        exact ⟨hu, decide_eq_true hult⟩
      apply ih u hult (by omega)
      intro i hi hin
      apply hagree i _ hin
      rw [depWires_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u, humem, hi⟩)

lemma depInputs_card_le_two_pow_depth (C : Circuit) (n : Nat) (hLeg : Legal n C) :
    ∀ w < n + C.size,
      (depWires C n w ∩ Finset.range n).card ≤ 2 ^ ((C.depths n).getD w 0) := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hlt : w < n
    · rw [depths_getD_input C n hlt, pow_zero, depWires_eq, gateCh_of_lt C n hlt]
      have hsub : ({w} ∩ Finset.range n : Finset Nat) ⊆ {w} := Finset.inter_subset_left
      simpa using Finset.card_le_card hsub
    · have hj : w - n < C.size := by omega
      have heq : n + (w - n) = w := by omega
      have hdw : (C.depths n).getD w 0 =
          ((gateAt C (w - n)).inputs.map (fun i => (C.depths n).getD i 0)).foldr max 0 + 1 := by
        conv_lhs => rw [← heq]
        exact depths_getD_gate C n hLeg.2 hj
      have hsub : depWires C n w ∩ Finset.range n ⊆
          (gateCh C n w).biUnion (fun u => depWires C n u ∩ Finset.range n) := by
        intro i hi
        rcases Finset.mem_inter.mp hi with ⟨hiw, hir⟩
        have hin : i < n := Finset.mem_range.mp hir
        rw [depWires_eq, Finset.mem_insert, Finset.mem_biUnion] at hiw
        rcases hiw with rfl | ⟨u, hu, hiu⟩
        · omega
        · exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_inter.mpr ⟨hiu, hir⟩⟩
      have hstep : ∀ u ∈ gateCh C n w,
          (depWires C n u ∩ Finset.range n).card ≤
            2 ^ (((gateAt C (w - n)).inputs.map (fun i => (C.depths n).getD i 0)).foldr max 0) := by
        intro u hu
        have hult := gateCh_lt C n hu
        have h1 := ih u hult (by omega)
        have humem : u ∈ (gateAt C (w - n)).inputs := by
          unfold gateCh at hu
          rw [dif_pos ⟨by omega, hw⟩, List.mem_toFinset, List.mem_filter] at hu
          exact hu.1
        have hle_d : (C.depths n).getD u 0 ≤
            ((gateAt C (w - n)).inputs.map (fun i => (C.depths n).getD i 0)).foldr max 0 :=
          le_foldr_max (List.mem_map.mpr ⟨u, humem, rfl⟩)
        exact le_trans h1 (Nat.pow_le_pow_right (by omega) hle_d)
      calc (depWires C n w ∩ Finset.range n).card
          ≤ ((gateCh C n w).biUnion (fun u => depWires C n u ∩ Finset.range n)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ u ∈ gateCh C n w, (depWires C n u ∩ Finset.range n).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ gateCh C n w,
              2 ^ (((gateAt C (w - n)).inputs.map (fun i => (C.depths n).getD i 0)).foldr max 0) :=
            Finset.sum_le_sum hstep
        _ = (gateCh C n w).card *
              2 ^ (((gateAt C (w - n)).inputs.map (fun i => (C.depths n).getD i 0)).foldr max 0) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 * 2 ^ (((gateAt C (w - n)).inputs.map (fun i => (C.depths n).getD i 0)).foldr max 0) :=
            Nat.mul_le_mul_right _ (gateCh_card_le C n hLeg.1 w)
        _ = 2 ^ ((C.depths n).getD w 0) := by rw [hdw, pow_succ']

lemma lower_bounds_of_all_sensitive {n : Nat} (hn : 1 ≤ n) {C : Circuit} (hLeg : Legal n C)
    (hSens : ∀ p < n, ∃ x x' : List Bool, x.length = n ∧ x'.length = n ∧
      (∀ i < n, i ≠ p → x.getD i false = x'.getD i false) ∧ C.eval x ≠ C.eval x') :
    n ≤ C.size + 1 ∧ n ≤ 2 ^ (C.depth n) := by
  have hout_lt : C.output < n + C.size := by
    by_contra hge
    rcases hSens 0 (by omega) with ⟨x, x', hx, hx', _, hne⟩
    apply hne
    unfold Circuit.eval
    have h1 : (C.wires x).length = n + C.size := by rw [wires_len, hx]
    have h2 : (C.wires x').length = n + C.size := by rw [wires_len, hx']
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : (C.wires x).length ≤ C.output),
      List.getElem?_eq_none (by omega : (C.wires x').length ≤ C.output)]
  have hRangeSub : Finset.range n ⊆ depWires C n C.output := by
    intro p hp
    have hpn : p < n := Finset.mem_range.mp hp
    by_contra hnot
    rcases hSens p hpn with ⟨x, x', hx, hx', hagree, hne⟩
    apply hne
    apply wires_agree_of_depWires C n hLeg.2 x x' hx hx' C.output hout_lt
    intro i hi hin
    exact hagree i hin (fun hEq => hnot (hEq ▸ hi))
  refine ⟨?_, ?_⟩
  · set R := depWires C n C.output
    set Rg := R.filter (fun w => n ≤ w)
    have hRg_sub : Rg ⊆ (Finset.range C.size).image (fun j => n + j) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwR, hwge⟩
      have hwlt : w < n + C.size := lt_of_le_of_lt (depWires_le C n C.output w hwR) hout_lt
      exact Finset.mem_image.mpr ⟨w - n, Finset.mem_range.mpr (by omega), by omega⟩
    have hRg_le : Rg.card ≤ C.size := by
      calc Rg.card ≤ ((Finset.range C.size).image (fun j => n + j)).card := Finset.card_le_card hRg_sub
        _ ≤ (Finset.range C.size).card := Finset.card_image_le
        _ = C.size := Finset.card_range C.size
    have hDisj : Disjoint (Finset.range n) Rg := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have := Finset.mem_range.mp h1; have := (Finset.mem_filter.mp h2).2; omega
    have hR_ge : n + Rg.card ≤ R.card := by
      have hsub := Finset.union_subset hRangeSub (Finset.filter_subset (fun w => n ≤ w) R)
      calc n + Rg.card = (Finset.range n).card + Rg.card := by rw [Finset.card_range]
        _ = (Finset.range n ∪ Rg).card := (Finset.card_union_of_disjoint hDisj).symm
        _ ≤ R.card := Finset.card_le_card hsub
    have hEraseSub : R.erase C.output ⊆ Rg.biUnion (gateCh C n) := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hne, hxR⟩
      rcases depWires_parent C n C.output x hxR with rfl | ⟨p, hpR, hxp⟩
      · exact absurd rfl hne
      · have hpge : n ≤ p := by
          by_contra hlt; rw [gateCh_of_lt C n (by omega)] at hxp; simp at hxp
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpR, hpge⟩, hxp⟩
    have hErase_le : (R.erase C.output).card ≤ 2 * Rg.card := by
      calc (R.erase C.output).card
          ≤ (Rg.biUnion (gateCh C n)).card := Finset.card_le_card hEraseSub
        _ ≤ ∑ p ∈ Rg, (gateCh C n p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ Rg, 2 := Finset.sum_le_sum (fun p _ => gateCh_card_le C n hLeg.1 p)
        _ = Rg.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * Rg.card := mul_comm _ _
    have hErase_card : (R.erase C.output).card = R.card - 1 :=
      Finset.card_erase_of_mem (mem_depWires_self C n C.output)
    omega
  · have h1 := depInputs_card_le_two_pow_depth C n hLeg C.output hout_lt
    have hsub : Finset.range n ⊆ depWires C n C.output ∩ Finset.range n :=
      Finset.subset_inter hRangeSub (Finset.Subset.refl _)
    have h2 : n ≤ (depWires C n C.output ∩ Finset.range n).card := by
      simpa using Finset.card_le_card hsub
    exact le_trans h2 h1

lemma ofFn_append_getD_left {k : Nat} (x y : Fin k → Bool) {i : Nat} (hi : i < k) :
    (List.ofFn x ++ List.ofFn y).getD i false = x ⟨i, hi⟩ := by
  simp only [List.getD_eq_getElem?_getD]
  have hlen : (List.ofFn x).length = k := List.length_ofFn
  rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem_ofFn, Option.getD_some]

lemma ofFn_append_getD_right {k : Nat} (x y : Fin k → Bool) {i : Nat} (hi : i < k) :
    (List.ofFn x ++ List.ofFn y).getD (k + i) false = y ⟨i, hi⟩ := by
  simp only [List.getD_eq_getElem?_getD]
  have hlen : (List.ofFn x).length = k := List.length_ofFn
  rw [List.getElem?_append_right (by omega), hlen]
  have hsub : k + i - k = i := by omega
  rw [hsub, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi),
    List.getElem_ofFn, Option.getD_some]

lemma computes_lower_bounds {t k : Nat} (ht : 2 ≤ t) (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t)
    {C : Circuit} (hComp : Computes t k C) :
    2 * k ≤ C.size + 1 ∧ 2 * k ≤ 2 ^ (C.depth (2 * k)) := by
  have hk3 : 3 ≤ k := by
    have : 2 ≤ 2 ^ (t - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let v0 : Fin k := ⟨0, by omega⟩
  have hv0 : EligibleAt t k v0 := zero_eligibleAt ht hk1
  have hElig0 : Eligible t k (deltaFn v0) := ⟨v0, hv0, fun _ => rfl⟩
  apply lower_bounds_of_all_sensitive (by omega) hComp.1
  intro p hp
  by_cases hpk : p < k
  · let x := deltaFn v0
    let y : Fin k → Bool := fun _ => false
    let x' : Fin k → Bool := fun j => if j.val = p then !(x j) else x j
    refine ⟨List.ofFn x ++ List.ofFn y, List.ofFn x' ++ List.ofFn y,
      by simp; omega, by simp; omega, ?_, ?_⟩
    · intro i hi hne
      by_cases hik : i < k
      · rw [ofFn_append_getD_left x y hik, ofFn_append_getD_left x' y hik]
        simp [x', hne]
      · have hsub : i = k + (i - k) := by omega
        rw [hsub, ofFn_append_getD_right x y (by omega), ofFn_append_getD_right x' y (by omega)]
    · rw [hComp.2 x y, hComp.2 x' y]
      have hJ : Joined t k x y := tightForm_imp_joined hk2 hv0 (Or.inl ⟨∅, by simp, fun r => by simp [y]⟩)
      have hTrue : @decide (Eligible t k x ∧ Joined t k x y) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) ⟨hElig0, hJ⟩
      have hNotElig : ¬ Eligible t k x' := by
        rintro ⟨v, _, hxv⟩
        by_cases hp0 : p = 0
        · have hv0' := hxv v
          have hfalse : x' v = false := by
            dsimp only [x', x, deltaFn]
            by_cases hvv : v.val = 0
            · have hv_eq : v = v0 := Fin.ext hvv
              rw [if_pos (by omega), decide_eq_true hv_eq]; rfl
            · have hv_ne : v ≠ v0 := fun h => hvv (congrArg Fin.val h)
              rw [if_neg (by omega), decide_eq_false hv_ne]
          rw [hfalse] at hv0'; simp at hv0'
        · have h1 := hxv v0
          have h2 := hxv ⟨p, hpk⟩
          have hx1 : x' v0 = true := by
            have h0ne : (0 : Nat) ≠ p := fun h => hp0 h.symm
            simp [x', v0, h0ne, x, deltaFn]
          have hx2 : x' ⟨p, hpk⟩ = true := by
            have hpne : (⟨p, hpk⟩ : Fin k) ≠ v0 := fun h => hp0 (congrArg Fin.val h)
            simp [x', hpne, x, deltaFn]
          rw [hx1] at h1; rw [hx2] at h2
          have e1 : v0 = v := of_decide_eq_true h1.symm
          have e2 : (⟨p, hpk⟩ : Fin k) = v := of_decide_eq_true h2.symm
          exact hp0 (congrArg Fin.val (e2.trans e1.symm))
      have hFalse : @decide (Eligible t k x' ∧ Joined t k x' y) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) (fun h => hNotElig h.1)
      rw [hTrue, hFalse]; decide
  · let q := p - k
    have hqk : q < k := by omega
    by_cases hq0 : q = 0
    · let x := deltaFn v0
      let y : Fin k → Bool := fun r => r.val.testBit 0
      let y' : Fin k → Bool := fun r => if r.val = 0 then !(y r) else y r
      refine ⟨List.ofFn x ++ List.ofFn y, List.ofFn x ++ List.ofFn y',
        by simp; omega, by simp; omega, ?_, ?_⟩
      · intro i hi hne
        by_cases hik : i < k
        · rw [ofFn_append_getD_left x y hik, ofFn_append_getD_left x y' hik]
        · have hsub : i = k + (i - k) := by omega
          rw [hsub, ofFn_append_getD_right x y (by omega), ofFn_append_getD_right x y' (by omega)]
          have : i - k ≠ 0 := by omega
          simp [y', this]
      · rw [hComp.2 x y, hComp.2 x y']
        have hJ : Joined t k x y := tightForm_imp_joined hk2 hv0
          (Or.inl ⟨{⟨0, by omega⟩}, by simp [v0], fun r => by simp [y]⟩)
        have hTrue : @decide (Eligible t k x ∧ Joined t k x y) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) ⟨hElig0, hJ⟩
        have hNotJ : ¬ Joined t k x y' := by
          intro hJ'
          rcases joined_imp_tightForm ht hk2 hv0 hJ' with ⟨S, _, hS2⟩ | ⟨T, hT1, hT2⟩ | ⟨T, hT1, hT2⟩
          · have h0 := hS2 v0
            have hy0 : y' v0 = true := by simp [y', y, v0]
            rw [hy0] at h0; simp [v0] at h0
          · have hT0 : T = ∅ := by
              ext i; simp only [Finset.notMem_empty, iff_false]
              intro hi; have := hT1 i hi; simp [v0] at this
            have h2 := hT2 ⟨2, by omega⟩
            have hy2 : y' ⟨2, by omega⟩ = false := by
              change (if (2 : Nat) = 0 then !((2 : Nat).testBit 0) else (2 : Nat).testBit 0) = false
              decide
            rw [hy2, hT0] at h2; simp at h2
          · have h1 := hT2 ⟨1, by omega⟩
            have hy1 : y' ⟨1, by omega⟩ = true := by
              change (if (1 : Nat) = 0 then !((1 : Nat).testBit 0) else (1 : Nat).testBit 0) = true
              decide
            rw [hy1] at h1
            have hall := of_decide_eq_true h1.symm
            have hbit := hall.1 ⟨0, by omega⟩ (by simp [v0])
            have h10 : (1 : Nat).testBit 0 = true := by decide
            rw [h10] at hbit; cases hbit
        have hFalse : @decide (Eligible t k x ∧ Joined t k x y') (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) (fun h => hNotJ h.2)
        rw [hTrue, hFalse]; decide
    · let x := deltaFn v0
      let y : Fin k → Bool := fun _ => true
      let y' : Fin k → Bool := fun r => if r.val = q then !(y r) else y r
      refine ⟨List.ofFn x ++ List.ofFn y, List.ofFn x ++ List.ofFn y',
        by simp; omega, by simp; omega, ?_, ?_⟩
      · intro i hi hne
        by_cases hik : i < k
        · rw [ofFn_append_getD_left x y hik, ofFn_append_getD_left x y' hik]
        · have hsub : i = k + (i - k) := by omega
          rw [hsub, ofFn_append_getD_right x y (by omega), ofFn_append_getD_right x y' (by omega)]
          have : i - k ≠ q := by omega
          simp [y', this]
      · rw [hComp.2 x y, hComp.2 x y']
        have hJ : Joined t k x y := tightForm_imp_joined hk2 hv0
          (Or.inr (Or.inl ⟨∅, by simp, fun r => by simp [y]⟩))
        have hTrue : @decide (Eligible t k x ∧ Joined t k x y) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) ⟨hElig0, hJ⟩
        have hNotJ : ¬ Joined t k x y' := by
          intro hJ'
          rcases joined_imp_tightForm ht hk2 hv0 hJ' with ⟨S, _, hS2⟩ | ⟨T, hT1, hT2⟩ | ⟨T, hT1, hT2⟩
          · have h0 := hS2 v0
            have hy0 : y' v0 = true := by
              have : (0 : Nat) ≠ q := fun h => hq0 h.symm
              simp [y', y, v0, this]
            rw [hy0] at h0; simp [v0] at h0
          · have hT0 : T = ∅ := by
              ext i; simp only [Finset.notMem_empty, iff_false]
              intro hi; have := hT1 i hi; simp [v0] at this
            have hq_ev := hT2 ⟨q, hqk⟩
            have hyq : y' ⟨q, hqk⟩ = false := by simp [y', y]
            rw [hyq, hT0] at hq_ev; simp at hq_ev
          · by_cases hq1 : q = 1
            · have h2 := hT2 ⟨2, by omega⟩
              have hy2 : y' ⟨2, by omega⟩ = true := by simp [y', y, hq1]
              rw [hy2] at h2
              have hall := of_decide_eq_true h2.symm
              have hbit := hall.1 ⟨1, by omega⟩ (by simp [v0])
              have h21 : (2 : Nat).testBit 1 = true := by decide
              rw [h21] at hbit; cases hbit
            · have h1 := hT2 ⟨1, by omega⟩
              have hy1 : y' ⟨1, by omega⟩ = true := by
                have : (1 : Nat) ≠ q := fun h => hq1 h.symm
                simp [y', y, this]
              rw [hy1] at h1
              have hall := of_decide_eq_true h1.symm
              have hbit := hall.1 ⟨0, by omega⟩ (by simp [v0])
              have h10 : (1 : Nat).testBit 0 = true := by decide
              rw [h10] at hbit; cases hbit
        have hFalse : @decide (Eligible t k x ∧ Joined t k x y') (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) (fun h => hNotJ h.2)
        rw [hTrue, hFalse]; decide

def cbMux (N : Nat) (gs : List Gate) (s ns a b : Nat) : List Gate × Nat :=
  let r1 := cbAnd N gs s a
  let r2 := cbAnd N r1.1 ns b
  cbOr N r2.1 r1.2 r2.2

lemma cbMux_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (s ns a b : Nat)
    (hs : s < N + gs.length) (hns : ns < N + gs.length)
    (ha : a < N + gs.length) (hb : b < N + gs.length) :
    let r := cbMux N gs s ns a b
    Extends N gs r.1 ∧ r.1.length = gs.length + 3 ∧ r.2 < N + r.1.length ∧
    (∀ (x : List Bool), x.length = N → evalW gs x ns = !(evalW gs x s) →
      evalW r.1 x r.2 = if evalW gs x s then evalW gs x a else evalW gs x b) ∧
    depthW N r.1 r.2 =
      max (max (depthW N gs s) (depthW N gs a)) (max (depthW N gs ns) (depthW N gs b)) + 2 := by
  dsimp only [cbMux]
  rcases cbAnd_spec N gs hv s a hs ha with ⟨e1, l1, w1, ev1, d1⟩
  set r1 := cbAnd N gs s a
  rcases cbAnd_spec N r1.1 e1.1 ns b (by omega) (by omega) with ⟨e2, l2, w2, ev2, d2⟩
  set r2 := cbAnd N r1.1 ns b
  rcases cbOr_spec N r2.1 e2.1 r1.2 r2.2 (by omega) w2 with ⟨e3, l3, w3, ev3, d3⟩
  refine ⟨e1.trans (e2.trans e3), by omega, w3, fun x hx hneg => ?_, ?_⟩
  · rw [ev3 x hx, e2.2.2.1 x hx r1.2 w1, ev1 x hx, ev2 x hx,
      e1.2.2.1 x hx ns hns, e1.2.2.1 x hx b hb, hneg]
    cases evalW gs x s <;> cases evalW gs x a <;> cases evalW gs x b <;> rfl
  · rw [d3, e2.2.2.2 r1.2 w1, d1, d2, e1.2.2.2 ns hns, e1.2.2.2 b hb]
    omega

def cbXnor (N : Nat) (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  let r1 := cbNot N gs a
  let r2 := cbNot N r1.1 b
  let r3 := cbAnd N r2.1 a b
  let r4 := cbAnd N r3.1 r1.2 r2.2
  cbOr N r4.1 r3.2 r4.2

lemma cbXnor_spec (N : Nat) (gs : List Gate) (hv : ValidCB N gs) (a b : Nat)
    (ha : a < N + gs.length) (hb : b < N + gs.length) :
    let r := cbXnor N gs a b
    Extends N gs r.1 ∧ r.1.length = gs.length + 5 ∧ r.2 < N + r.1.length ∧
    (∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 = (evalW gs x a == evalW gs x b)) ∧
    depthW N r.1 r.2 ≤ max (depthW N gs a) (depthW N gs b) + 3 := by
  dsimp only [cbXnor]
  rcases cbNot_spec N gs hv a ha with ⟨e1, l1, w1, ev1, d1⟩
  set r1 := cbNot N gs a
  rcases cbNot_spec N r1.1 e1.1 b (by omega) with ⟨e2, l2, w2, ev2, d2⟩
  set r2 := cbNot N r1.1 b
  rcases cbAnd_spec N r2.1 e2.1 a b (by omega) (by omega) with ⟨e3, l3, w3, ev3, d3⟩
  set r3 := cbAnd N r2.1 a b
  rcases cbAnd_spec N r3.1 e3.1 r1.2 r2.2 (by omega) (by omega) with ⟨e4, l4, w4, ev4, d4⟩
  set r4 := cbAnd N r3.1 r1.2 r2.2
  rcases cbOr_spec N r4.1 e4.1 r3.2 r4.2 (by omega) w4 with ⟨e5, l5, w5, ev5, d5⟩
  have e12 := e1.trans e2
  have e23 := e2.trans e3
  refine ⟨e12.trans (e3.trans (e4.trans e5)), by omega, w5, fun x hx => ?_, ?_⟩
  · rw [ev5 x hx, e4.2.2.1 x hx r3.2 w3, ev3 x hx, e12.2.2.1 x hx a ha, e12.2.2.1 x hx b hb,
      ev4 x hx, e23.2.2.1 x hx r1.2 w1, e3.2.2.1 x hx r2.2 w2, ev1 x hx, ev2 x hx, e1.2.2.1 x hx b hb]
    cases evalW gs x a <;> cases evalW gs x b <;> rfl
  · rw [d5, e4.2.2.2 r3.2 w3, d3, e12.2.2.2 a ha, e12.2.2.2 b hb,
      d4, e23.2.2.2 r1.2 w1, e3.2.2.2 r2.2 w2, d1, d2, e1.2.2.2 b hb]
    omega

def cbOrTree (N : Nat) : Nat → List Gate → (Nat → Nat) → List Gate × Nat
  | 0, gs, leaf => (gs, leaf 0)
  | d + 1, gs, leaf =>
    let rL := cbOrTree N d gs (fun u => leaf u)
    let rR := cbOrTree N d rL.1 (fun u => leaf (u + 2 ^ d))
    cbOr N rR.1 rL.2 rR.2

lemma cbOrTree_spec (N : Nat) : ∀ (d : Nat) (gs : List Gate) (leaf : Nat → Nat) (D : Nat),
    ValidCB N gs → (∀ u < 2 ^ d, leaf u < N + gs.length ∧ depthW N gs (leaf u) ≤ D) →
    let r := cbOrTree N d gs leaf
    Extends N gs r.1 ∧ r.1.length = gs.length + (2 ^ d - 1) ∧ r.2 < N + r.1.length ∧
    depthW N r.1 r.2 ≤ D + d ∧
    ∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 = decide (∃ u < 2 ^ d, evalW gs x (leaf u) = true) := by
  intro d
  induction d with
  | zero =>
    intro gs leaf D hv hleaf
    rcases hleaf 0 (by simp) with ⟨h0lt, h0d⟩
    refine ⟨Extends.refl hv, by simp [cbOrTree], h0lt, by simpa [cbOrTree] using h0d, fun x _ => ?_⟩
    dsimp only [cbOrTree]
    apply Bool.eq_iff_iff.mpr
    simp only [pow_zero, Nat.lt_one_iff, exists_eq_left, decide_eq_true_eq]
  | succ d ih =>
    intro gs leaf D hv hleaf
    dsimp only [cbOrTree]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
    have hL : ∀ u < 2 ^ d, leaf u < N + gs.length ∧ depthW N gs (leaf u) ≤ D :=
      fun u hu => hleaf u (by omega)
    rcases ih gs leaf D hv hL with ⟨e1, l1, w1, d1, ev1⟩
    set rL := cbOrTree N d gs leaf
    have hR : ∀ u < 2 ^ d, leaf (u + 2 ^ d) < N + rL.1.length ∧ depthW N rL.1 (leaf (u + 2 ^ d)) ≤ D := by
      intro u hu
      rcases hleaf (u + 2 ^ d) (by omega) with ⟨hlt, hdep⟩
      exact ⟨by have := e1.2.1; omega, by rw [e1.2.2.2 _ hlt]; exact hdep⟩
    rcases ih rL.1 (fun u => leaf (u + 2 ^ d)) D e1.1 hR with ⟨e2, l2, w2, d2, ev2⟩
    set rR := cbOrTree N d rL.1 (fun u => leaf (u + 2 ^ d))
    rcases cbOr_spec N rR.1 e2.1 rL.2 rR.2 (by have := e2.2.1; omega) w2 with ⟨e3, l3, w3, ev3, d3⟩
    have h1pow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    refine ⟨e1.trans (e2.trans e3), by omega, w3, ?_, fun x hx => ?_⟩
    · rw [d3, e2.2.2.2 rL.2 w1]; omega
    · rw [ev3 x hx, e2.2.2.1 x hx rL.2 w1, ev1 x hx, ev2 x hx]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨u, hu, hev⟩ | ⟨u, hu, hev⟩)
        · exact ⟨u, by omega, hev⟩
        · have hlt := (hleaf (u + 2 ^ d) (by omega)).1
          rw [e1.2.2.1 x hx _ hlt] at hev
          exact ⟨u + 2 ^ d, by omega, hev⟩
      · rintro ⟨u, hu, hev⟩
        by_cases hlt : u < 2 ^ d
        · exact Or.inl ⟨u, hlt, hev⟩
        · right
          refine ⟨u - 2 ^ d, by omega, ?_⟩
          have hadd : u - 2 ^ d + 2 ^ d = u := by omega
          rw [hadd, e1.2.2.1 x hx _ (hleaf u hu).1]
          exact hev

def cbAndTree (N : Nat) : Nat → List Gate → (Nat → Nat) → List Gate × Nat
  | 0, gs, leaf => (gs, leaf 0)
  | d + 1, gs, leaf =>
    let rL := cbAndTree N d gs (fun u => leaf u)
    let rR := cbAndTree N d rL.1 (fun u => leaf (u + 2 ^ d))
    cbAnd N rR.1 rL.2 rR.2

lemma cbAndTree_spec (N : Nat) : ∀ (d : Nat) (gs : List Gate) (leaf : Nat → Nat) (D : Nat),
    ValidCB N gs → (∀ u < 2 ^ d, leaf u < N + gs.length ∧ depthW N gs (leaf u) ≤ D) →
    let r := cbAndTree N d gs leaf
    Extends N gs r.1 ∧ r.1.length = gs.length + (2 ^ d - 1) ∧ r.2 < N + r.1.length ∧
    depthW N r.1 r.2 ≤ D + d ∧
    ∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 = decide (∀ u < 2 ^ d, evalW gs x (leaf u) = true) := by
  intro d
  induction d with
  | zero =>
    intro gs leaf D hv hleaf
    rcases hleaf 0 (by simp) with ⟨h0lt, h0d⟩
    refine ⟨Extends.refl hv, by simp [cbAndTree], h0lt, by simpa [cbAndTree] using h0d, fun x _ => ?_⟩
    dsimp only [cbAndTree]
    apply Bool.eq_iff_iff.mpr
    simp only [pow_zero, Nat.lt_one_iff, forall_eq, decide_eq_true_eq]
  | succ d ih =>
    intro gs leaf D hv hleaf
    dsimp only [cbAndTree]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
    have hL : ∀ u < 2 ^ d, leaf u < N + gs.length ∧ depthW N gs (leaf u) ≤ D :=
      fun u hu => hleaf u (by omega)
    rcases ih gs leaf D hv hL with ⟨e1, l1, w1, d1, ev1⟩
    set rL := cbAndTree N d gs leaf
    have hR : ∀ u < 2 ^ d, leaf (u + 2 ^ d) < N + rL.1.length ∧ depthW N rL.1 (leaf (u + 2 ^ d)) ≤ D := by
      intro u hu
      rcases hleaf (u + 2 ^ d) (by omega) with ⟨hlt, hdep⟩
      exact ⟨by have := e1.2.1; omega, by rw [e1.2.2.2 _ hlt]; exact hdep⟩
    rcases ih rL.1 (fun u => leaf (u + 2 ^ d)) D e1.1 hR with ⟨e2, l2, w2, d2, ev2⟩
    set rR := cbAndTree N d rL.1 (fun u => leaf (u + 2 ^ d))
    rcases cbAnd_spec N rR.1 e2.1 rL.2 rR.2 (by have := e2.2.1; omega) w2 with ⟨e3, l3, w3, ev3, d3⟩
    have h1pow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    refine ⟨e1.trans (e2.trans e3), by omega, w3, ?_, fun x hx => ?_⟩
    · rw [d3, e2.2.2.2 rL.2 w1]; omega
    · rw [ev3 x hx, e2.2.2.1 x hx rL.2 w1, ev1 x hx, ev2 x hx]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩ u hu
        by_cases hlt : u < 2 ^ d
        · exact h1 u hlt
        · have h := h2 (u - 2 ^ d) (by omega)
          have hadd : u - 2 ^ d + 2 ^ d = u := by omega
          rw [hadd, e1.2.2.1 x hx _ (hleaf u hu).1] at h
          exact h
      · intro hall
        refine ⟨fun u hu => hall u (by omega), fun u hu => ?_⟩
        rw [e1.2.2.1 x hx _ (hleaf (u + 2 ^ d) (by omega)).1]
        exact hall (u + 2 ^ d) (by omega)

lemma list_getD_cons_succ {α : Type} (a : α) (l : List α) (i : Nat) (d : α) :
    (a :: l).getD (i + 1) d = l.getD i d := rfl

lemma list_getD_cons_zero {α : Type} (a : α) (l : List α) (d : α) :
    (a :: l).getD 0 d = a := rfl

lemma list_getD_mem {α : Type} {l : List α} {i : Nat} {d : α} (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

lemma list_getD_of_mem_all {l : List Nat} {P : Nat → Prop} {i d : Nat}
    (hl : ∀ w ∈ l, P w) (hi : i < l.length) : P (l.getD i d) :=
  hl _ (list_getD_mem hi)

def cbOccStep (N : Nat) : List Gate → List Nat → List Nat →
    List Gate × List Nat × List Nat × List Nat
  | gs, o0 :: o1 :: os, t0 :: t1 :: ts =>
    let rO := cbOr N gs o0 o1
    let rT1 := cbOr N rO.1 t0 t1
    let rT2 := cbAnd N rT1.1 o0 o1
    let rT := cbOr N rT2.1 rT1.2 rT2.2
    let rest := cbOccStep N rT.1 os ts
    (rest.1, rO.2 :: rest.2.1, rT.2 :: rest.2.2.1, o1 :: rest.2.2.2)
  | gs, _, _ => (gs, [], [], [])

lemma cbOccStep_spec (N w0 : Nat) :
    ∀ (m : Nat) (gs : List Gate) (occ two : List Nat) (D_occ D_two : Nat),
      ValidCB N gs → occ.length = 2 * m → two.length = 2 * m → D_occ ≤ D_two →
      (∀ w ∈ occ, w < N + gs.length ∧ depthW N gs w ≤ D_occ) →
      (∀ w ∈ two, w < N + gs.length ∧ depthW N gs w ≤ D_two) →
      let r := cbOccStep N gs occ two
      Extends N gs r.1 ∧ r.1.length = gs.length + 4 * m ∧
      r.2.1.length = m ∧ r.2.2.1.length = m ∧ r.2.2.2.length = m ∧
      (∀ w ∈ r.2.1, w < N + r.1.length ∧ depthW N r.1 w ≤ D_occ + 1) ∧
      (∀ w ∈ r.2.2.1, w < N + r.1.length ∧ depthW N r.1 w ≤ D_two + 2) ∧
      (∀ w ∈ r.2.2.2, w < N + r.1.length ∧ depthW N r.1 w ≤ D_occ) ∧
      ∀ (x : List Bool), x.length = N → ∀ u < m,
        evalW r.1 x (r.2.1.getD u w0) = (evalW gs x (occ.getD (2 * u) w0) || evalW gs x (occ.getD (2 * u + 1) w0)) ∧
        evalW r.1 x (r.2.2.1.getD u w0) =
          ((evalW gs x (two.getD (2 * u) w0) || evalW gs x (two.getD (2 * u + 1) w0)) ||
            (evalW gs x (occ.getD (2 * u) w0) && evalW gs x (occ.getD (2 * u + 1) w0))) ∧
        evalW r.1 x (r.2.2.2.getD u w0) = evalW gs x (occ.getD (2 * u + 1) w0) := by
  intro m
  induction m with
  | zero =>
    intro gs occ two D_occ D_two hv hlo hlt _ _ _
    have ho : occ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ht : two = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ho; subst ht
    refine ⟨Extends.refl hv, by simp [cbOccStep], by simp [cbOccStep], by simp [cbOccStep],
      by simp [cbOccStep], by simp [cbOccStep], by simp [cbOccStep], by simp [cbOccStep],
      fun _ _ u hu => by omega⟩
  | succ m ih =>
    intro gs occ two D_occ D_two hv hlo hlt hD ho_b ht_b
    rcases occ with _ | ⟨o0, _ | ⟨o1, os⟩⟩
    · simp at hlo
    · simp at hlo; omega
    rcases two with _ | ⟨t0, _ | ⟨t1, ts⟩⟩
    · simp at hlt
    · simp at hlt; omega
    dsimp only [cbOccStep]
    rcases ho_b o0 (by simp) with ⟨ho0_lt, ho0_d⟩
    rcases ho_b o1 (by simp) with ⟨ho1_lt, ho1_d⟩
    rcases ht_b t0 (by simp) with ⟨ht0_lt, ht0_d⟩
    rcases ht_b t1 (by simp) with ⟨ht1_lt, ht1_d⟩
    rcases cbOr_spec N gs hv o0 o1 ho0_lt ho1_lt with ⟨eO, lO, wO, evO, dO⟩
    set rO := cbOr N gs o0 o1
    rcases cbOr_spec N rO.1 eO.1 t0 t1 (by omega) (by omega) with ⟨eT1, lT1, wT1, evT1, dT1⟩
    set rT1 := cbOr N rO.1 t0 t1
    rcases cbAnd_spec N rT1.1 eT1.1 o0 o1 (by omega) (by omega) with ⟨eT2, lT2, wT2, evT2, dT2⟩
    set rT2 := cbAnd N rT1.1 o0 o1
    rcases cbOr_spec N rT2.1 eT2.1 rT1.2 rT2.2 (by omega) wT2 with ⟨eT, lT, wT, evT, dT⟩
    set rT := cbOr N rT2.1 rT1.2 rT2.2
    have eStep := eO.trans (eT1.trans (eT2.trans eT))
    have eT1T := eT1.trans (eT2.trans eT)
    have eOT1 := eO.trans eT1
    have hrest := ih rT.1 os ts D_occ D_two eStep.1
      (by simp at hlo; omega) (by simp at hlt; omega) hD
      (fun w hw => by
        rcases ho_b w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) with ⟨hltw, hdw⟩
        exact ⟨by have := eStep.2.1; omega, by rw [eStep.2.2.2 w hltw]; exact hdw⟩)
      (fun w hw => by
        rcases ht_b w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) with ⟨hltw, hdw⟩
        exact ⟨by have := eStep.2.1; omega, by rw [eStep.2.2.2 w hltw]; exact hdw⟩)
    rcases hrest with ⟨eR, lR, lR1, lR2, lR3, bR1, bR2, bR3, evR⟩
    set rest := cbOccStep N rT.1 os ts
    have eAll := eStep.trans eR
    have hO_dep : depthW N rT.1 rO.2 ≤ D_occ + 1 := by
      rw [eT1T.2.2.2 rO.2 wO, dO]; omega
    have hT_dep : depthW N rT.1 rT.2 ≤ D_two + 2 := by
      rw [dT, eT2.2.2.2 rT1.2 wT1, dT1, eO.2.2.2 t0 ht0_lt, eO.2.2.2 t1 ht1_lt,
        dT2, eOT1.2.2.2 o0 ho0_lt, eOT1.2.2.2 o1 ho1_lt]
      omega
    refine ⟨eAll, by omega, by simp [lR1], by simp [lR2], by simp [lR3], ?_, ?_, ?_, fun x hx u hu => ?_⟩
    · intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨by have := eR.2.1; have := eT1T.2.1; omega,
          by rw [eR.2.2.2 rO.2 (by have := eT1T.2.1; omega)]; exact hO_dep⟩
      · exact bR1 w hw
    · intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨by have := eR.2.1; omega, by rw [eR.2.2.2 rT.2 wT]; exact hT_dep⟩
      · exact bR2 w hw
    · intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨by have := eAll.2.1; omega, by have hd := eAll.2.2.2 w ho1_lt; omega⟩
      · exact bR3 w hw
    · cases u with
      | zero =>
        simp only [Nat.mul_zero, zero_add, list_getD_cons_zero, list_getD_cons_succ]
        refine ⟨?_, ?_, ?_⟩
        · rw [eR.2.2.1 x hx rO.2 (by have := eT1T.2.1; omega),
            eT1T.2.2.1 x hx rO.2 wO, evO x hx]
        · rw [eR.2.2.1 x hx rT.2 wT, evT x hx, eT2.2.2.1 x hx rT1.2 wT1, evT1 x hx,
            eO.2.2.1 x hx t0 ht0_lt, eO.2.2.1 x hx t1 ht1_lt,
            evT2 x hx, eOT1.2.2.1 x hx o0 ho0_lt, eOT1.2.2.1 x hx o1 ho1_lt]
        · exact eAll.2.2.1 x hx o1 ho1_lt
      | succ u =>
        simp only [list_getD_cons_succ]
        have hu' : u < m := by omega
        rcases evR x hx u hu' with ⟨h1, h2, h3⟩
        have h2u_eq : 2 * (u + 1) = (2 * u + 1) + 1 := by omega
        have ho_lt1 : os.getD (2 * u) w0 < N + gs.length :=
          (list_getD_of_mem_all (fun w hw => ho_b w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
            (i := 2 * u) (d := w0) (by simp at hlo; omega)).1
        have ho_lt2 : os.getD (2 * u + 1) w0 < N + gs.length :=
          (list_getD_of_mem_all (fun w hw => ho_b w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
            (i := 2 * u + 1) (d := w0) (by simp at hlo; omega)).1
        have ht_lt1 : ts.getD (2 * u) w0 < N + gs.length :=
          (list_getD_of_mem_all (fun w hw => ht_b w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
            (i := 2 * u) (d := w0) (by simp at hlt; omega)).1
        have ht_lt2 : ts.getD (2 * u + 1) w0 < N + gs.length :=
          (list_getD_of_mem_all (fun w hw => ht_b w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
            (i := 2 * u + 1) (d := w0) (by simp at hlt; omega)).1
        rw [h2u_eq]
        simp only [list_getD_cons_succ]
        rw [h1, h2, h3, eStep.2.2.1 x hx _ ho_lt1, eStep.2.2.1 x hx _ ho_lt2,
          eStep.2.2.1 x hx _ ht_lt1, eStep.2.2.1 x hx _ ht_lt2]
        exact ⟨rfl, rfl, rfl⟩

def cbOccLevels (N w0 : Nat) : Nat → List Gate → List Nat → List Nat →
    List Gate × List (List Nat) × List Nat × Nat × Nat
  | 0, gs, occ, two => (gs, [], [], occ.getD 0 w0, two.getD 0 w0)
  | s + 1, gs, occ, two =>
    let rSt := cbOccStep N gs occ two
    let rV := cbOrTree N s rSt.1 (fun u => rSt.2.2.2.getD u w0)
    let rRec := cbOccLevels N w0 s rV.1 rSt.2.1 rSt.2.2.1
    (rRec.1, rSt.2.1 :: rRec.2.1, rV.2 :: rRec.2.2.1, rRec.2.2.2.1, rRec.2.2.2.2)

lemma cbOccLevels_spec (N w0 : Nat) :
    ∀ (rem d : Nat) (gs : List Gate) (occ two : List Nat) (D_occ D_two : Nat) (X : List Bool → Nat → Bool),
      ValidCB N gs → occ.length = 2 ^ rem → two.length = 2 ^ rem → D_occ ≤ D_two →
      (∀ w ∈ occ, w < N + gs.length ∧ depthW N gs w ≤ D_occ) →
      (∀ w ∈ two, w < N + gs.length ∧ depthW N gs w ≤ D_two) →
      (∀ (x : List Bool), x.length = N → ∀ u < 2 ^ rem,
        evalW gs x (occ.getD u w0) = decide (∃ r < 2 ^ d, X x (u * 2 ^ d + r) = true) ∧
        evalW gs x (two.getD u w0) =
          decide (∃ r1 < 2 ^ d, ∃ r2 < 2 ^ d, r1 < r2 ∧
            X x (u * 2 ^ d + r1) = true ∧ X x (u * 2 ^ d + r2) = true)) →
      let r := cbOccLevels N w0 rem gs occ two
      Extends N gs r.1 ∧ r.1.length ≤ gs.length + 5 * (2 ^ rem - 1) ∧
      r.2.1.length = rem ∧ r.2.2.1.length = rem ∧
      (∀ j < rem,
        (r.2.1.getD j []).length = 2 ^ (rem - 1 - j) ∧
        (∀ w ∈ r.2.1.getD j [], w < N + r.1.length ∧ depthW N r.1 w ≤ D_occ + j + 1) ∧
        r.2.2.1.getD j w0 < N + r.1.length ∧ depthW N r.1 (r.2.2.1.getD j w0) ≤ D_occ + rem - 1) ∧
      r.2.2.2.1 < N + r.1.length ∧ depthW N r.1 r.2.2.2.1 ≤ D_occ + rem ∧
      r.2.2.2.2 < N + r.1.length ∧ depthW N r.1 r.2.2.2.2 ≤ D_two + 2 * rem ∧
      ∀ (x : List Bool), x.length = N →
        (∀ j < rem,
          (∀ u < 2 ^ (rem - 1 - j),
            evalW r.1 x ((r.2.1.getD j []).getD u w0) =
              decide (∃ q < 2 ^ (d + j + 1), X x (u * 2 ^ (d + j + 1) + q) = true)) ∧
          evalW r.1 x (r.2.2.1.getD j w0) =
            decide (∃ q < 2 ^ (d + rem), X x q = true ∧ q.testBit (d + j) = true)) ∧
        evalW r.1 x r.2.2.2.1 = decide (∃ q < 2 ^ (d + rem), X x q = true) ∧
        evalW r.1 x r.2.2.2.2 =
          decide (∃ q1 < 2 ^ (d + rem), ∃ q2 < 2 ^ (d + rem), q1 < q2 ∧ X x q1 = true ∧ X x q2 = true) := by
  intro rem
  induction rem with
  | zero =>
    intro d gs occ two D_occ D_two X hv hlo hlt _ ho_b ht_b hsem
    dsimp only [cbOccLevels]
    have h0o := list_getD_of_mem_all ho_b (i := 0) (d := w0) (by rw [hlo]; simp)
    have h0t := list_getD_of_mem_all ht_b (i := 0) (d := w0) (by rw [hlt]; simp)
    refine ⟨Extends.refl hv, by simp, rfl, rfl, fun j hj => by omega,
      h0o.1, by simpa using h0o.2, h0t.1, by simpa using h0t.2, fun x hx => ?_⟩
    rcases hsem x hx 0 (by simp) with ⟨hso, hst⟩
    exact ⟨fun j hj => by omega, by simpa using hso, by simpa using hst⟩
  | succ s ih =>
    intro d gs occ two D_occ D_two X hv hlo hlt hD ho_b ht_b hsem
    dsimp only [cbOccLevels]
    have hlo2 : occ.length = 2 * 2 ^ s := by rw [hlo, pow_succ']
    have hlt2 : two.length = 2 * 2 ^ s := by rw [hlt, pow_succ']
    rcases cbOccStep_spec N w0 (2 ^ s) gs occ two D_occ D_two hv hlo2 hlt2 hD ho_b ht_b with
      ⟨eSt, lSt, lO, lT, lOd, bO, bT, bOd, evSt⟩
    set rSt := cbOccStep N gs occ two
    rcases cbOrTree_spec N s rSt.1 (fun u => rSt.2.2.2.getD u w0) D_occ eSt.1
      (fun u hu => list_getD_of_mem_all bOd (i := u) (d := w0) (by omega)) with ⟨eV, lV, wV, dV, evV⟩
    set rV := cbOrTree N s rSt.1 (fun u => rSt.2.2.2.getD u w0)
    have e1 := eSt.trans eV
    have hsem_next : ∀ (x : List Bool), x.length = N → ∀ u < 2 ^ s,
        evalW rV.1 x (rSt.2.1.getD u w0) = decide (∃ r < 2 ^ (d + 1), X x (u * 2 ^ (d + 1) + r) = true) ∧
        evalW rV.1 x (rSt.2.2.1.getD u w0) =
          decide (∃ r1 < 2 ^ (d + 1), ∃ r2 < 2 ^ (d + 1), r1 < r2 ∧
            X x (u * 2 ^ (d + 1) + r1) = true ∧ X x (u * 2 ^ (d + 1) + r2) = true) := by
      intro x hx u hu
      have hO_lt := (list_getD_of_mem_all bO (i := u) (d := w0) (by omega)).1
      have hT_lt := (list_getD_of_mem_all bT (i := u) (d := w0) (by omega)).1
      rw [eV.2.2.1 x hx _ hO_lt, eV.2.2.1 x hx _ hT_lt]
      rcases evSt x hx u hu with ⟨hOev, hTev, _⟩
      rcases hsem x hx (2 * u) (by rw [pow_succ']; omega) with ⟨h0o, h0t⟩
      rcases hsem x hx (2 * u + 1) (by rw [pow_succ']; omega) with ⟨h1o, h1t⟩
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
      refine ⟨?_, ?_⟩
      · rw [hOev, h0o, h1o]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨r, hr, hX⟩ | ⟨r, hr, hX⟩)
          · refine ⟨r, by omega, ?_⟩
            have : u * 2 ^ (d + 1) + r = 2 * u * 2 ^ d + r := by rw [pow_succ']; ring
            rwa [this]
          · refine ⟨r + 2 ^ d, by omega, ?_⟩
            have : u * 2 ^ (d + 1) + (r + 2 ^ d) = (2 * u + 1) * 2 ^ d + r := by rw [pow_succ']; ring
            rwa [this]
        · rintro ⟨r, hr, hX⟩
          by_cases hr0 : r < 2 ^ d
          · left; refine ⟨r, hr0, ?_⟩
            have : 2 * u * 2 ^ d + r = u * 2 ^ (d + 1) + r := by rw [pow_succ']; ring
            rwa [this]
          · right; refine ⟨r - 2 ^ d, by omega, ?_⟩
            have hlin : (2 * u + 1) * 2 ^ d = u * 2 ^ (d + 1) + 2 ^ d := by rw [pow_succ']; ring
            have : (2 * u + 1) * 2 ^ d + (r - 2 ^ d) = u * 2 ^ (d + 1) + r := by omega
            rwa [this]
      · rw [hTev, h0t, h1t, h0o, h1o]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((⟨r1, h1, r2, h2, h12, hX1, hX2⟩ | ⟨r1, h1, r2, h2, h12, hX1, hX2⟩) | ⟨⟨r1, h1, hX1⟩, ⟨r2, h2, hX2⟩⟩)
          · refine ⟨r1, by omega, r2, by omega, h12, ?_, ?_⟩
            · have : u * 2 ^ (d + 1) + r1 = 2 * u * 2 ^ d + r1 := by rw [pow_succ']; ring
              rwa [this]
            · have : u * 2 ^ (d + 1) + r2 = 2 * u * 2 ^ d + r2 := by rw [pow_succ']; ring
              rwa [this]
          · refine ⟨r1 + 2 ^ d, by omega, r2 + 2 ^ d, by omega, by omega, ?_, ?_⟩
            · have : u * 2 ^ (d + 1) + (r1 + 2 ^ d) = (2 * u + 1) * 2 ^ d + r1 := by rw [pow_succ']; ring
              rwa [this]
            · have : u * 2 ^ (d + 1) + (r2 + 2 ^ d) = (2 * u + 1) * 2 ^ d + r2 := by rw [pow_succ']; ring
              rwa [this]
          · refine ⟨r1, by omega, r2 + 2 ^ d, by omega, by omega, ?_, ?_⟩
            · have : u * 2 ^ (d + 1) + r1 = 2 * u * 2 ^ d + r1 := by rw [pow_succ']; ring
              rwa [this]
            · have : u * 2 ^ (d + 1) + (r2 + 2 ^ d) = (2 * u + 1) * 2 ^ d + r2 := by rw [pow_succ']; ring
              rwa [this]
        · rintro ⟨r1, h1, r2, h2, h12, hX1, hX2⟩
          have hlin : (2 * u + 1) * 2 ^ d = u * 2 ^ (d + 1) + 2 ^ d := by rw [pow_succ']; ring
          by_cases hr2 : r2 < 2 ^ d
          · left; left; refine ⟨r1, by omega, r2, hr2, h12, ?_, ?_⟩
            · have : 2 * u * 2 ^ d + r1 = u * 2 ^ (d + 1) + r1 := by rw [pow_succ']; ring
              rwa [this]
            · have : 2 * u * 2 ^ d + r2 = u * 2 ^ (d + 1) + r2 := by rw [pow_succ']; ring
              rwa [this]
          · by_cases hr1 : r1 < 2 ^ d
            · right; refine ⟨⟨r1, hr1, ?_⟩, ⟨r2 - 2 ^ d, by omega, ?_⟩⟩
              · have : 2 * u * 2 ^ d + r1 = u * 2 ^ (d + 1) + r1 := by rw [pow_succ']; ring
                rwa [this]
              · have : (2 * u + 1) * 2 ^ d + (r2 - 2 ^ d) = u * 2 ^ (d + 1) + r2 := by omega
                rwa [this]
            · left; right; refine ⟨r1 - 2 ^ d, by omega, r2 - 2 ^ d, by omega, by omega, ?_, ?_⟩
              · have : (2 * u + 1) * 2 ^ d + (r1 - 2 ^ d) = u * 2 ^ (d + 1) + r1 := by omega
                rwa [this]
              · have : (2 * u + 1) * 2 ^ d + (r2 - 2 ^ d) = u * 2 ^ (d + 1) + r2 := by omega
                rwa [this]
    rcases ih (d + 1) rV.1 rSt.2.1 rSt.2.2.1 (D_occ + 1) (D_two + 2) X eV.1 lO lT (by omega)
      (fun w hw => by rcases bO w hw with ⟨hltw, hdw⟩; exact ⟨by have := eV.2.1; omega, by rw [eV.2.2.2 w hltw]; exact hdw⟩)
      (fun w hw => by rcases bT w hw with ⟨hltw, hdw⟩; exact ⟨by have := eV.2.1; omega, by rw [eV.2.2.2 w hltw]; exact hdw⟩)
      hsem_next with ⟨eRec, lRec, lLv, lVs, hLvB, wOR, dOR, wTR, dTR, hRecSem⟩
    set rRec := cbOccLevels N w0 s rV.1 rSt.2.1 rSt.2.2.1
    have hpow1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have hpow_s : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
    have hlen_all : rRec.1.length ≤ gs.length + 5 * (2 ^ (s + 1) - 1) := by omega
    refine ⟨e1.trans eRec, hlen_all, by simp [lLv], by simp [lVs], ?_,
      wOR, by omega, wTR, by omega, fun x hx => ?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [list_getD_cons_zero, Nat.sub_zero, Nat.add_zero]
        refine ⟨by simp [lO], fun w hw => ?_, by have := eRec.2.1; omega, ?_⟩
        · rcases bO w hw with ⟨hltw, hdw⟩
          exact ⟨by have := eV.2.1; have := eRec.2.1; omega,
            by rw [eRec.2.2.2 w (by have := eV.2.1; omega), eV.2.2.2 w hltw]; exact hdw⟩
        · rw [eRec.2.2.2 rV.2 wV]; omega
      | succ j =>
        simp only [list_getD_cons_succ]
        rcases hLvB j (by omega) with ⟨h1, h2, h3, h4⟩
        have hsub : s + 1 - 1 - (j + 1) = s - 1 - j := by omega
        rw [hsub]
        exact ⟨h1, fun w hw => ⟨(h2 w hw).1, by have := (h2 w hw).2; omega⟩, h3, by omega⟩
    · rcases hRecSem x hx with ⟨hRecLv, hRecO, hRecT⟩
      have hds : d + 1 + s = d + (s + 1) := by omega
      refine ⟨fun j hj => ?_, by simpa [hds] using hRecO, by simpa [hds] using hRecT⟩
      cases j with
      | zero =>
        simp only [list_getD_cons_zero, Nat.sub_zero, Nat.add_zero]
        refine ⟨fun u hu => ?_, ?_⟩
        · have hO_lt := (list_getD_of_mem_all bO (i := u) (d := w0) (by rw [lO]; simpa using hu)).1
          rw [eRec.2.2.1 x hx _ (by have := eV.2.1; omega)]
          exact (hsem_next x hx u (by simpa using hu)).1
        · rw [eRec.2.2.1 x hx rV.2 wV, evV x hx]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨u, hu, hev⟩
            rw [(evSt x hx u hu).2.2, (hsem x hx (2 * u + 1) (by rw [pow_succ']; omega)).1] at hev
            rcases of_decide_eq_true hev with ⟨r, hr, hX⟩
            refine ⟨(2 * u + 1) * 2 ^ d + r, ?_, hX, ?_⟩
            · have hltq : (2 * u + 1) * 2 ^ d + r < (2 * 2 ^ s) * 2 ^ d := by
                have h1 : 2 * u + 1 + 1 ≤ 2 * 2 ^ s := by omega
                have h2 : (2 * u + 1) * 2 ^ d + 2 ^ d = (2 * u + 1 + 1) * 2 ^ d := by ring
                have h3 : (2 * u + 1 + 1) * 2 ^ d ≤ (2 * 2 ^ s) * 2 ^ d :=
                  Nat.mul_le_mul_right _ h1
                omega
              have hpeq : 2 ^ (d + (s + 1)) = (2 * 2 ^ s) * 2 ^ d := by
                rw [pow_add, pow_succ']; ring
              omega
            · rw [testBit_mul_pow_add hr, if_neg (by omega), Nat.sub_self, testBit_eq_mod_two,
                pow_zero, Nat.div_one, Nat.mul_add_mod]; rfl
          · rintro ⟨q, hq, hX, hbit⟩
            let u := q / 2 ^ (d + 1)
            let r := q % 2 ^ d
            have hq_decomp : q = (2 * u + 1) * 2 ^ d + r := by
              have h1 := Nat.div_add_mod q (2 ^ (d + 1))
              have h2 := mod_pow_succ_eq q d
              rw [hbit] at h2; simp only [↓reduceIte, one_mul] at h2
              rw [h2] at h1
              have : 2 ^ (d + 1) * (q / 2 ^ (d + 1)) + (2 ^ d + q % 2 ^ d) =
                  (2 * (q / 2 ^ (d + 1)) + 1) * 2 ^ d + q % 2 ^ d := by rw [pow_succ']; ring
              dsimp only [u, r]; omega
            have hu : u < 2 ^ s := by
              have hpeq : 2 ^ (d + (s + 1)) = 2 ^ (d + 1) * 2 ^ s := by
                rw [show d + (s + 1) = (d + 1) + s by omega, pow_add]
              rw [hpeq] at hq
              exact Nat.div_lt_of_lt_mul hq
            refine ⟨u, hu, ?_⟩
            rw [(evSt x hx u hu).2.2, (hsem x hx (2 * u + 1) (by rw [pow_succ']; omega)).1,
              decide_eq_true_iff]
            exact ⟨r, Nat.mod_lt q (Nat.two_pow_pos d), hq_decomp ▸ hX⟩
      | succ j =>
        simp only [list_getD_cons_succ]
        rcases hRecLv j (by omega) with ⟨h1, h2⟩
        have hsub : s + 1 - 1 - (j + 1) = s - 1 - j := by omega
        have hdj : d + 1 + j = d + (j + 1) := by omega
        rw [hsub]
        exact ⟨by simpa [hdj] using h1, by simpa [hds, hdj] using h2⟩

def cbMapNot (N : Nat) : List Gate → List Nat → List Gate × List Nat
  | gs, [] => (gs, [])
  | gs, w :: ws =>
    let r1 := cbNot N gs w
    let r2 := cbMapNot N r1.1 ws
    (r2.1, r1.2 :: r2.2)

lemma cbMapNot_spec (N w0 : Nat) : ∀ (ws : List Nat) (gs : List Gate) (D : Nat),
    ValidCB N gs → (∀ w ∈ ws, w < N + gs.length ∧ depthW N gs w ≤ D) →
    let r := cbMapNot N gs ws
    Extends N gs r.1 ∧ r.1.length = gs.length + ws.length ∧ r.2.length = ws.length ∧
    (∀ w ∈ r.2, w < N + r.1.length ∧ depthW N r.1 w ≤ D + 1) ∧
    ∀ (x : List Bool), x.length = N → ∀ i < ws.length,
      evalW r.1 x (r.2.getD i w0) = !(evalW gs x (ws.getD i w0)) := by
  intro ws
  induction ws with
  | nil =>
    intro gs D hv _
    exact ⟨Extends.refl hv, by simp [cbMapNot], rfl, by simp [cbMapNot], fun _ _ i hi => by simp at hi⟩
  | cons w ws ih =>
    intro gs D hv hws
    dsimp only [cbMapNot]
    rcases hws w (by simp) with ⟨hw_lt, hw_d⟩
    rcases cbNot_spec N gs hv w hw_lt with ⟨e1, l1, w1, ev1, d1⟩
    set r1 := cbNot N gs w
    rcases ih r1.1 D e1.1 (fun u hu => by
        rcases hws u (List.mem_cons_of_mem _ hu) with ⟨hlt, hd⟩
        exact ⟨by omega, by rw [e1.2.2.2 u hlt]; exact hd⟩) with ⟨e2, l2, lr2, b2, ev2⟩
    refine ⟨e1.trans e2, by simp [l2, l1]; omega, by simp [lr2], ?_, fun x hx i hi => ?_⟩
    · intro u hu; simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨by have := e2.2.1; omega, by rw [e2.2.2.2 r1.2 w1, d1]; omega⟩
      · exact b2 u hu
    · cases i with
      | zero =>
        simp only [list_getD_cons_zero]
        rw [e2.2.2.1 x hx r1.2 w1, ev1 x hx]
      | succ i =>
        simp only [list_getD_cons_succ]
        have hi' : i < ws.length := by simp at hi; omega
        rw [ev2 x hx i hi',
          e1.2.2.1 x hx _ (list_getD_of_mem_all (fun u hu => hws u (List.mem_cons_of_mem _ hu)) hi').1]

def cbSelStep (N : Nat) (vd nvd : Nat) :
    List Gate → List Nat → List Nat → List Gate × List Nat × List Nat
  | gs, s0 :: s1 :: ss, o :: os =>
    let rSel := cbMux N gs vd nvd s1 s0
    let rSwp := cbMux N rSel.1 vd nvd s0 s1
    let rMsk := cbAnd N rSwp.1 o rSwp.2
    let rest := cbSelStep N vd nvd rMsk.1 ss os
    (rest.1, rSel.2 :: rest.2.1, rMsk.2 :: rest.2.2)
  | gs, _, _ => (gs, [], [])

lemma cbSelStep_spec (N w0 : Nat) (vd nvd : Nat) :
    ∀ (m : Nat) (gs : List Gate) (sel occNext : List Nat) (D_sel : Nat),
      ValidCB N gs → sel.length = 2 * m → occNext.length = m →
      vd < N + gs.length → depthW N gs vd ≤ D_sel →
      nvd < N + gs.length → depthW N gs nvd ≤ D_sel →
      (∀ w ∈ sel, w < N + gs.length ∧ depthW N gs w ≤ D_sel) →
      (∀ w ∈ occNext, w < N + gs.length ∧ depthW N gs w ≤ D_sel) →
      let r := cbSelStep N vd nvd gs sel occNext
      Extends N gs r.1 ∧ r.1.length = gs.length + 7 * m ∧
      r.2.1.length = m ∧ r.2.2.length = m ∧
      (∀ w ∈ r.2.1, w < N + r.1.length ∧ depthW N r.1 w ≤ D_sel + 2) ∧
      (∀ w ∈ r.2.2, w < N + r.1.length ∧ depthW N r.1 w ≤ D_sel + 3) ∧
      ∀ (x : List Bool), x.length = N → evalW gs x nvd = !(evalW gs x vd) → ∀ u < m,
        evalW r.1 x (r.2.1.getD u w0) =
          (if evalW gs x vd then evalW gs x (sel.getD (2 * u + 1) w0) else evalW gs x (sel.getD (2 * u) w0)) ∧
        evalW r.1 x (r.2.2.getD u w0) =
          (evalW gs x (occNext.getD u w0) &&
            if evalW gs x vd then evalW gs x (sel.getD (2 * u) w0) else evalW gs x (sel.getD (2 * u + 1) w0)) := by
  intro m
  induction m with
  | zero =>
    intro gs sel occNext D_sel hv hls hlo _ _ _ _ _ _
    have hs : sel = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ho : occNext = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs; subst ho
    refine ⟨Extends.refl hv, by simp [cbSelStep], rfl, rfl,
      by simp [cbSelStep], by simp [cbSelStep], fun _ _ _ u hu => by omega⟩
  | succ m ih =>
    intro gs sel occNext D_sel hv hls hlo hvd dvd hnvd dnvd hs_b ho_b
    rcases sel with _ | ⟨s0, _ | ⟨s1, ss⟩⟩
    · simp at hls
    · simp at hls; omega
    rcases occNext with _ | ⟨o, os⟩
    · simp at hlo
    dsimp only [cbSelStep]
    rcases hs_b s0 (by simp) with ⟨hs0_lt, hs0_d⟩
    rcases hs_b s1 (by simp) with ⟨hs1_lt, hs1_d⟩
    rcases ho_b o (by simp) with ⟨ho_lt, ho_d⟩
    rcases cbMux_spec N gs hv vd nvd s1 s0 hvd hnvd hs1_lt hs0_lt with ⟨eSel, lSel, wSel, evSel, dSel⟩
    set rSel := cbMux N gs vd nvd s1 s0
    rcases cbMux_spec N rSel.1 eSel.1 vd nvd s0 s1
      (by omega) (by omega) (by omega) (by omega) with ⟨eSwp, lSwp, wSwp, evSwp, dSwp⟩
    set rSwp := cbMux N rSel.1 vd nvd s0 s1
    rcases cbAnd_spec N rSwp.1 eSwp.1 o rSwp.2 (by omega) wSwp with ⟨eMsk, lMsk, wMsk, evMsk, dMsk⟩
    set rMsk := cbAnd N rSwp.1 o rSwp.2
    have eStep := eSel.trans (eSwp.trans eMsk)
    have eSwpMsk := eSwp.trans eMsk
    have eSelSwp := eSel.trans eSwp
    rcases ih rMsk.1 ss os D_sel eStep.1 (by simp at hls; omega) (by simp at hlo; omega)
      (by have := eStep.2.1; omega) (by rw [eStep.2.2.2 vd hvd]; exact dvd)
      (by have := eStep.2.1; omega) (by rw [eStep.2.2.2 nvd hnvd]; exact dnvd)
      (fun w hw => by
        rcases hs_b w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)) with ⟨hlt, hd⟩
        exact ⟨by have := eStep.2.1; omega, by rw [eStep.2.2.2 w hlt]; exact hd⟩)
      (fun w hw => by
        rcases ho_b w (List.mem_cons_of_mem _ hw) with ⟨hlt, hd⟩
        exact ⟨by have := eStep.2.1; omega, by rw [eStep.2.2.2 w hlt]; exact hd⟩) with
      ⟨eR, lR, lR1, lR2, bR1, bR2, evR⟩
    set rest := cbSelStep N vd nvd rMsk.1 ss os
    have eAll := eStep.trans eR
    have hSel_dep : depthW N rMsk.1 rSel.2 ≤ D_sel + 2 := by
      rw [eSwpMsk.2.2.2 rSel.2 wSel, dSel]; omega
    have hMsk_dep : depthW N rMsk.1 rMsk.2 ≤ D_sel + 3 := by
      rw [dMsk, eSelSwp.2.2.2 o ho_lt, dSwp,
        eSel.2.2.2 vd hvd, eSel.2.2.2 nvd hnvd, eSel.2.2.2 s0 hs0_lt, eSel.2.2.2 s1 hs1_lt]
      omega
    refine ⟨eAll, by omega, by simp [lR1], by simp [lR2], ?_, ?_, fun x hx hneg u hu => ?_⟩
    · intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨by have := eR.2.1; have := eSwpMsk.2.1; omega,
          by rw [eR.2.2.2 rSel.2 (by have := eSwpMsk.2.1; omega)]; exact hSel_dep⟩
      · exact bR1 w hw
    · intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨by have := eR.2.1; omega, by rw [eR.2.2.2 rMsk.2 wMsk]; exact hMsk_dep⟩
      · exact bR2 w hw
    · cases u with
      | zero =>
        simp only [Nat.mul_zero, zero_add, list_getD_cons_zero, list_getD_cons_succ]
        refine ⟨?_, ?_⟩
        · rw [eR.2.2.1 x hx rSel.2 (by have := eSwpMsk.2.1; omega),
            eSwpMsk.2.2.1 x hx rSel.2 wSel, evSel x hx hneg]
        · rw [eR.2.2.1 x hx rMsk.2 wMsk, evMsk x hx, eSelSwp.2.2.1 x hx o ho_lt,
            evSwp x hx (by rw [eSel.2.2.1 x hx nvd hnvd, eSel.2.2.1 x hx vd hvd]; exact hneg),
            eSel.2.2.1 x hx vd hvd, eSel.2.2.1 x hx s0 hs0_lt, eSel.2.2.1 x hx s1 hs1_lt]
      | succ u =>
        simp only [list_getD_cons_succ]
        have hu' : u < m := by omega
        have hneg' : evalW rMsk.1 x nvd = !(evalW rMsk.1 x vd) := by
          rw [eStep.2.2.1 x hx nvd hnvd, eStep.2.2.1 x hx vd hvd]; exact hneg
        rcases evR x hx hneg' u hu' with ⟨h1, h2⟩
        have h2u_eq : 2 * (u + 1) = (2 * u + 1) + 1 := by omega
        have hs_lt1 : ss.getD (2 * u) w0 < N + gs.length :=
          (list_getD_of_mem_all (fun w hw => hs_b w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
            (i := 2 * u) (d := w0) (by simp at hls; omega)).1
        have hs_lt2 : ss.getD (2 * u + 1) w0 < N + gs.length :=
          (list_getD_of_mem_all (fun w hw => hs_b w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
            (i := 2 * u + 1) (d := w0) (by simp at hls; omega)).1
        have ho_lt1 : os.getD u w0 < N + gs.length :=
          (list_getD_of_mem_all (fun w hw => ho_b w (List.mem_cons_of_mem _ hw))
            (i := u) (d := w0) (by simp at hlo; omega)).1
        rw [h2u_eq]
        simp only [list_getD_cons_succ]
        rw [h1, h2, eStep.2.2.1 x hx vd hvd, eStep.2.2.1 x hx _ hs_lt1,
          eStep.2.2.1 x hx _ hs_lt2, eStep.2.2.1 x hx _ ho_lt1]
        exact ⟨rfl, rfl⟩

def cbSelLevels (N w0 : Nat) : Nat → List Gate → List Nat → List (List Nat) →
    List Nat → List Nat → List Gate × List Nat
  | 0, gs, _, _, _, _ => (gs, [])
  | s + 1, gs, sel, occNext :: occRest, vd :: vRest, nvd :: nvRest =>
    let rSt := cbSelStep N vd nvd gs sel occNext
    let rYf := cbOrTree N s rSt.1 (fun u => rSt.2.2.getD u w0)
    let rRec := cbSelLevels N w0 s rYf.1 rSt.2.1 occRest vRest nvRest
    (rRec.1, rYf.2 :: rRec.2)
  | _, gs, _, _, _, _ => (gs, [])

lemma cbSelLevels_spec (N w0 : Nat) :
    ∀ (rem d : Nat) (gs : List Gate) (sel : List Nat) (occLvls : List (List Nat)) (vs nvs : List Nat) (D_sel : Nat),
      ValidCB N gs → sel.length = 2 ^ rem → occLvls.length = rem → vs.length = rem → nvs.length = rem →
      (∀ w ∈ sel, w < N + gs.length ∧ depthW N gs w ≤ D_sel) →
      (∀ j < rem, (occLvls.getD j []).length = 2 ^ (rem - 1 - j) ∧
        (∀ w ∈ occLvls.getD j [], w < N + gs.length ∧ depthW N gs w ≤ D_sel) ∧
        vs.getD j w0 < N + gs.length ∧ depthW N gs (vs.getD j w0) ≤ D_sel ∧
        nvs.getD j w0 < N + gs.length ∧ depthW N gs (nvs.getD j w0) ≤ D_sel) →
      let r := cbSelLevels N w0 rem gs sel occLvls vs nvs
      Extends N gs r.1 ∧ r.1.length ≤ gs.length + 8 * (2 ^ rem - 1) ∧ r.2.length = rem ∧
      (∀ w ∈ r.2, w < N + r.1.length ∧ depthW N r.1 w ≤ D_sel + 2 * rem + 1) ∧
      ∀ (x : List Bool), x.length = N → ∀ (v : Nat) (Y : Nat → Bool),
        v < 2 ^ (d + rem) →
        (∀ j < rem,
          evalW gs x (vs.getD j w0) = v.testBit (d + j) ∧
          evalW gs x (nvs.getD j w0) = !(v.testBit (d + j)) ∧
          ∀ u < 2 ^ (rem - 1 - j),
            evalW gs x ((occLvls.getD j []).getD u w0) = decide (u = v / 2 ^ (d + j + 1))) →
        (∀ u < 2 ^ rem, evalW gs x (sel.getD u w0) = Y (u * 2 ^ d + v % 2 ^ d)) →
        ∀ j < rem, evalW r.1 x (r.2.getD j w0) = Y (Nat.xor v (2 ^ (d + j))) := by
  intro rem
  induction rem with
  | zero =>
    intro d gs sel occLvls vs nvs D_sel hv _ _ _ _ _ _
    exact ⟨Extends.refl hv, by simp [cbSelLevels], rfl, by simp [cbSelLevels],
      fun _ _ _ _ _ _ _ j hj => by omega⟩
  | succ s ih =>
    intro d gs sel occLvls vs nvs D_sel hv hls hlo hlv hlnv hs_b haux
    rcases occLvls with _ | ⟨occNext, occRest⟩
    · simp at hlo
    rcases vs with _ | ⟨vd, vRest⟩
    · simp at hlv
    rcases nvs with _ | ⟨nvd, nvRest⟩
    · simp at hlnv
    dsimp only [cbSelLevels]
    rcases haux 0 (by omega) with ⟨hlo0, ho0_b, hvd_lt, hvd_d, hnvd_lt, hnvd_d⟩
    simp only [list_getD_cons_zero, Nat.sub_zero, Nat.add_sub_cancel] at hlo0 ho0_b hvd_lt hvd_d hnvd_lt hnvd_d
    rcases cbSelStep_spec N w0 vd nvd (2 ^ s) gs sel occNext D_sel hv
      (by rw [hls, pow_succ']) hlo0 hvd_lt hvd_d hnvd_lt hnvd_d hs_b ho0_b with
      ⟨eSt, lSt, lS1, lM1, bS1, bM1, evSt⟩
    set rSt := cbSelStep N vd nvd gs sel occNext
    rcases cbOrTree_spec N s rSt.1 (fun u => rSt.2.2.getD u w0) (D_sel + 3) eSt.1
      (fun u hu => list_getD_of_mem_all bM1 (by omega)) with ⟨eYf, lYf, wYf, dYf, evYf⟩
    set rYf := cbOrTree N s rSt.1 (fun u => rSt.2.2.getD u w0)
    have e1 := eSt.trans eYf
    rcases ih (d + 1) rYf.1 rSt.2.1 occRest vRest nvRest (D_sel + 2) eYf.1 lS1
      (by simp at hlo; omega) (by simp at hlv; omega) (by simp at hlnv; omega)
      (fun w hw => by rcases bS1 w hw with ⟨hlt, hd⟩; exact ⟨by have := eYf.2.1; omega, by rw [eYf.2.2.2 w hlt]; exact hd⟩)
      (fun j hj => by
        rcases haux (j + 1) (by omega) with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [list_getD_cons_succ] at h1 h2 h3 h4 h5 h6
        have hsub : s + 1 - 1 - (j + 1) = s - 1 - j := by omega
        rw [hsub] at h1
        exact ⟨h1,
          fun w hw => by rcases h2 w hw with ⟨hlt, hd⟩; exact ⟨by have := e1.2.1; omega, by rw [e1.2.2.2 w hlt]; omega⟩,
          by have := e1.2.1; omega, by rw [e1.2.2.2 _ h3]; omega,
          by have := e1.2.1; omega, by rw [e1.2.2.2 _ h5]; omega⟩) with
      ⟨eRec, lRec, lRecLen, bRec, evRec⟩
    set rRec := cbSelLevels N w0 s rYf.1 rSt.2.1 occRest vRest nvRest
    have h1pow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have hpow_s : 2 ^ (s + 1) = 2 * 2 ^ s := pow_succ' 2 s
    refine ⟨e1.trans eRec, by omega, by simp [lRecLen], ?_, fun x hx v Y hv_lt hbits hsel j hj => ?_⟩
    · intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact ⟨by have := eRec.2.1; omega, by rw [eRec.2.2.2 rYf.2 wYf]; omega⟩
      · rcases bRec w hw with ⟨hlt, hd⟩; exact ⟨hlt, by omega⟩
    · rcases hbits 0 (by omega) with ⟨hvd_ev, hnvd_ev, hocc0_ev⟩
      simp only [list_getD_cons_zero, Nat.add_zero, Nat.sub_zero, Nat.add_sub_cancel] at hvd_ev hnvd_ev hocc0_ev
      have hneg0 : evalW gs x nvd = !(evalW gs x vd) := by rw [hnvd_ev, hvd_ev]
      cases j with
      | zero =>
        simp only [list_getD_cons_zero, Nat.add_zero]
        rw [eRec.2.2.1 x hx rYf.2 wYf, evYf x hx]
        let u0 := v / 2 ^ (d + 1)
        have hu0 : u0 < 2 ^ s := by
          have hpeq : 2 ^ (d + (s + 1)) = 2 ^ (d + 1) * 2 ^ s := by
            rw [show d + (s + 1) = (d + 1) + s by omega, pow_add]
          rw [hpeq] at hv_lt
          exact Nat.div_lt_of_lt_mul hv_lt
        have hstep_u : ∀ u < 2 ^ s,
            evalW rSt.1 x (rSt.2.2.getD u w0) =
              (decide (u = u0) && Y ((2 * u + if v.testBit d then 0 else 1) * 2 ^ d + v % 2 ^ d)) := by
          intro u hu
          rw [(evSt x hx hneg0 u hu).2, hocc0_ev u hu, hvd_ev,
            hsel (2 * u) (by rw [pow_succ']; omega), hsel (2 * u + 1) (by rw [pow_succ']; omega)]
          cases hvd_b : v.testBit d <;> simp [u0]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨u, hu, hev⟩
          rw [hstep_u u hu, Bool.and_eq_true, decide_eq_true_eq] at hev
          rcases hev with ⟨rfl, hY⟩
          rwa [swap_index_eq_xor v d] at hY
        · intro hY
          refine ⟨u0, hu0, ?_⟩
          rw [hstep_u u0 hu0, decide_eq_true rfl, Bool.true_and, swap_index_eq_xor v d]
          exact hY
      | succ j =>
        simp only [list_getD_cons_succ]
        have hdj : d + (j + 1) = d + 1 + j := by omega
        rw [hdj]
        apply evRec x hx v Y (by simpa [show d + 1 + s = d + (s + 1) by omega] using hv_lt)
        · intro j' hj'
          rcases hbits (j' + 1) (by omega) with ⟨hb1, hb2, hb3⟩
          rcases haux (j' + 1) (by omega) with ⟨ha1, ha2, ha3, _, ha5, _⟩
          simp only [list_getD_cons_succ] at hb1 hb2 hb3 ha1 ha2 ha3 ha5
          have hsub : s + 1 - 1 - (j' + 1) = s - 1 - j' := by omega
          have hdj' : d + (j' + 1) = d + 1 + j' := by omega
          rw [hsub] at hb3 ha1
          refine ⟨by rw [e1.2.2.1 x hx _ ha3, hb1, hdj'],
            by rw [e1.2.2.1 x hx _ ha5, hb2, hdj'], fun u hu => ?_⟩
          have hu_lt := (list_getD_of_mem_all ha2 (i := u) (d := w0) (by omega)).1
          rw [e1.2.2.1 x hx _ hu_lt, hb3 u hu, hdj']
        · intro u hu
          have hs_lt := (list_getD_of_mem_all bS1 (i := u) (d := w0) (by omega)).1
          rw [eYf.2.2.1 x hx _ hs_lt, (evSt x hx hneg0 u hu).1, hvd_ev,
            hsel (2 * u + 1) (by rw [pow_succ']; omega), hsel (2 * u) (by rw [pow_succ']; omega)]
          have hmod := mod_pow_succ_eq v d
          cases hvd_b : v.testBit d <;> simp only [hvd_b, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
          · congr 1; rw [hmod, pow_succ']; ring
          · congr 1; rw [hmod, pow_succ']; ring
        · omega

def cbMapOrConst (N : Nat) (a : Nat) : List Gate → List Nat → List Gate × List Nat
  | gs, [] => (gs, [])
  | gs, w :: ws =>
    let r1 := cbOr N gs w a
    let r2 := cbMapOrConst N a r1.1 ws
    (r2.1, r1.2 :: r2.2)

lemma cbMapOrConst_spec (N w0 a : Nat) : ∀ (ws : List Nat) (gs : List Gate) (D : Nat),
    ValidCB N gs → a < N + gs.length → depthW N gs a ≤ D →
    (∀ w ∈ ws, w < N + gs.length ∧ depthW N gs w ≤ D) →
    let r := cbMapOrConst N a gs ws
    Extends N gs r.1 ∧ r.1.length = gs.length + ws.length ∧ r.2.length = ws.length ∧
    (∀ w ∈ r.2, w < N + r.1.length ∧ depthW N r.1 w ≤ D + 1) ∧
    ∀ (x : List Bool), x.length = N → ∀ i < ws.length,
      evalW r.1 x (r.2.getD i w0) = (evalW gs x (ws.getD i w0) || evalW gs x a) := by
  intro ws
  induction ws with
  | nil =>
    intro gs D hv _ _ _
    exact ⟨Extends.refl hv, by simp [cbMapOrConst], rfl, by simp [cbMapOrConst],
      fun _ _ i hi => by simp at hi⟩
  | cons w ws ih =>
    intro gs D hv ha da hws
    dsimp only [cbMapOrConst]
    rcases hws w (by simp) with ⟨hw_lt, hw_d⟩
    rcases cbOr_spec N gs hv w a hw_lt ha with ⟨e1, l1, w1, ev1, d1⟩
    set r1 := cbOr N gs w a
    rcases ih r1.1 D e1.1 (by omega) (by rw [e1.2.2.2 a ha]; exact da)
      (fun u hu => by rcases hws u (List.mem_cons_of_mem _ hu) with ⟨hlt, hd⟩
                      exact ⟨by omega, by rw [e1.2.2.2 u hlt]; exact hd⟩) with ⟨e2, l2, lr2, b2, ev2⟩
    refine ⟨e1.trans e2, by simp [l2, l1]; omega, by simp [lr2], ?_, fun x hx i hi => ?_⟩
    · intro u hu; simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨by have := e2.2.1; omega, by rw [e2.2.2.2 r1.2 w1, d1]; omega⟩
      · exact b2 u hu
    · cases i with
      | zero =>
        simp only [list_getD_cons_zero]
        rw [e2.2.2.1 x hx r1.2 w1, ev1 x hx]
      | succ i =>
        simp only [list_getD_cons_succ]
        have hi' : i < ws.length := by simp at hi; omega
        rw [ev2 x hx i hi', e1.2.2.1 x hx a ha,
          e1.2.2.1 x hx _ (list_getD_of_mem_all (fun u hu => hws u (List.mem_cons_of_mem _ hu)) hi').1]

def cbMapAndConst (N : Nat) (a : Nat) : List Gate → List Nat → List Gate × List Nat
  | gs, [] => (gs, [])
  | gs, w :: ws =>
    let r1 := cbAnd N gs w a
    let r2 := cbMapAndConst N a r1.1 ws
    (r2.1, r1.2 :: r2.2)

lemma cbMapAndConst_spec (N w0 a : Nat) : ∀ (ws : List Nat) (gs : List Gate) (D : Nat),
    ValidCB N gs → a < N + gs.length → depthW N gs a ≤ D →
    (∀ w ∈ ws, w < N + gs.length ∧ depthW N gs w ≤ D) →
    let r := cbMapAndConst N a gs ws
    Extends N gs r.1 ∧ r.1.length = gs.length + ws.length ∧ r.2.length = ws.length ∧
    (∀ w ∈ r.2, w < N + r.1.length ∧ depthW N r.1 w ≤ D + 1) ∧
    ∀ (x : List Bool), x.length = N → ∀ i < ws.length,
      evalW r.1 x (r.2.getD i w0) = (evalW gs x (ws.getD i w0) && evalW gs x a) := by
  intro ws
  induction ws with
  | nil =>
    intro gs D hv _ _ _
    exact ⟨Extends.refl hv, by simp [cbMapAndConst], rfl, by simp [cbMapAndConst],
      fun _ _ i hi => by simp at hi⟩
  | cons w ws ih =>
    intro gs D hv ha da hws
    dsimp only [cbMapAndConst]
    rcases hws w (by simp) with ⟨hw_lt, hw_d⟩
    rcases cbAnd_spec N gs hv w a hw_lt ha with ⟨e1, l1, w1, ev1, d1⟩
    set r1 := cbAnd N gs w a
    rcases ih r1.1 D e1.1 (by omega) (by rw [e1.2.2.2 a ha]; exact da)
      (fun u hu => by rcases hws u (List.mem_cons_of_mem _ hu) with ⟨hlt, hd⟩
                      exact ⟨by omega, by rw [e1.2.2.2 u hlt]; exact hd⟩) with ⟨e2, l2, lr2, b2, ev2⟩
    refine ⟨e1.trans e2, by simp [l2, l1]; omega, by simp [lr2], ?_, fun x hx i hi => ?_⟩
    · intro u hu; simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨by have := e2.2.1; omega, by rw [e2.2.2.2 r1.2 w1, d1]; omega⟩
      · exact b2 u hu
    · cases i with
      | zero =>
        simp only [list_getD_cons_zero]
        rw [e2.2.2.1 x hx r1.2 w1, ev1 x hx]
      | succ i =>
        simp only [list_getD_cons_succ]
        have hi' : i < ws.length := by simp at hi; omega
        rw [ev2 x hx i hi', e1.2.2.1 x hx a ha,
          e1.2.2.1 x hx _ (list_getD_of_mem_all (fun u hu => hws u (List.mem_cons_of_mem _ hu)) hi').1]

lemma list_getD_append_left {α : Type} (l1 l2 : List α) {i : Nat} (hi : i < l1.length) (d : α) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma list_getD_append_right {α : Type} (l1 l2 : List α) {i : Nat} (hi : l1.length ≤ i) (d : α) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

def cbGenOrTable (N w0 : Nat) (A : Nat → Nat) : Nat → List Gate → List Gate × List Nat
  | 0, gs => (gs, [w0])
  | d + 1, gs =>
    let r1 := cbGenOrTable N w0 A d gs
    let r2 := cbMapOrConst N (A d) r1.1 r1.2
    (r2.1, r1.2 ++ r2.2)

lemma cbGenOrTable_spec (N w0 : Nat) (A : Nat → Nat) :
    ∀ (d : Nat) (gs : List Gate) (D : Nat),
      ValidCB N gs → w0 < N + gs.length → depthW N gs w0 ≤ D →
      (∀ (x : List Bool), x.length = N → evalW gs x w0 = false) →
      (∀ i < d, A i < N + gs.length ∧ depthW N gs (A i) ≤ D) →
      let r := cbGenOrTable N w0 A d gs
      Extends N gs r.1 ∧ r.1.length = gs.length + (2 ^ d - 1) ∧ r.2.length = 2 ^ d ∧
      (∀ w ∈ r.2, w < N + r.1.length ∧ depthW N r.1 w ≤ D + d) ∧
      ∀ (x : List Bool), x.length = N → ∀ q < 2 ^ d,
        evalW r.1 x (r.2.getD q w0) =
          decide (∃ i < d, q.testBit i = true ∧ evalW gs x (A i) = true) := by
  intro d
  induction d with
  | zero =>
    intro gs D hv hw0 dw0 hw0f _
    refine ⟨Extends.refl hv, by simp [cbGenOrTable], by simp [cbGenOrTable],
      fun w hw => by simp [cbGenOrTable] at hw; subst hw; exact ⟨hw0, dw0⟩,
      fun x hx q hq => ?_⟩
    have hq0 : q = 0 := by simp at hq; exact hq
    subst hq0; dsimp only [cbGenOrTable]
    rw [list_getD_cons_zero, hw0f x hx]; simp
  | succ d ih =>
    intro gs D hv hw0 dw0 hw0f hA
    dsimp only [cbGenOrTable]
    rcases ih gs D hv hw0 dw0 hw0f (fun i hi => hA i (by omega)) with ⟨e1, l1, lr1, b1, ev1⟩
    set r1 := cbGenOrTable N w0 A d gs
    rcases hA d (by omega) with ⟨hAd_lt, hAd_d⟩
    rcases cbMapOrConst_spec N w0 (A d) r1.2 r1.1 (D + d) e1.1
      (by have := e1.2.1; omega) (by rw [e1.2.2.2 (A d) hAd_lt]; omega) b1 with ⟨e2, l2, lr2, b2, ev2⟩
    set r2 := cbMapOrConst N (A d) r1.1 r1.2
    have h1pow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
    refine ⟨e1.trans e2, by omega, by simp [lr1, lr2, hpow], ?_, fun x hx q hq => ?_⟩
    · intro w hw; simp only [List.mem_append] at hw
      rcases hw with hw1 | hw2
      · rcases b1 w hw1 with ⟨hlt, hd⟩
        exact ⟨by have := e2.2.1; omega, by rw [e2.2.2.2 w hlt]; omega⟩
      · rcases b2 w hw2 with ⟨hlt, hd⟩
        exact ⟨hlt, by omega⟩
    · by_cases hqd : q < 2 ^ d
      · rw [list_getD_append_left r1.2 r2.2 (by omega)]
        have hw_lt := (list_getD_of_mem_all b1 (i := q) (d := w0) (by omega)).1
        rw [e2.2.2.1 x hx _ hw_lt, ev1 x hx q hqd]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, hb, hAi⟩; exact ⟨i, by omega, hb, hAi⟩
        · rintro ⟨i, hi, hb, hAi⟩
          have hid : i < d := by
            by_contra hge
            have hieq : i = d := by omega
            rw [hieq, testBit_eq_false_of_lt_pow hqd (le_refl _)] at hb
            cases hb
          exact ⟨i, hid, hb, hAi⟩
      · rw [list_getD_append_right r1.2 r2.2 (by omega), lr1]
        have hq' : q - 2 ^ d < 2 ^ d := by omega
        rw [ev2 x hx (q - 2 ^ d) (by omega), ev1 x hx (q - 2 ^ d) hq', e1.2.2.1 x hx (A d) hAd_lt]
        have hq_decomp : q = 1 * 2 ^ d + (q - 2 ^ d) := by omega
        have hbit_lt : ∀ i < d, q.testBit i = (q - 2 ^ d).testBit i := fun i hi => by
          conv_lhs => rw [hq_decomp]
          rw [testBit_mul_pow_add hq', if_pos hi]
        have hbit_d : q.testBit d = true := by
          conv_lhs => rw [hq_decomp]
          rw [testBit_mul_pow_add hq', if_neg (by omega), Nat.sub_self]; rfl
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨i, hi, hb, hAi⟩ | hAd)
          · exact ⟨i, by omega, by rw [hbit_lt i hi]; exact hb, hAi⟩
          · exact ⟨d, by omega, hbit_d, hAd⟩
        · rintro ⟨i, hi, hb, hAi⟩
          by_cases hid : i < d
          · left; exact ⟨i, hid, by rw [← hbit_lt i hid]; exact hb, hAi⟩
          · right
            have hieq : i = d := by omega
            rw [← hieq]
            exact hAi

def cbGenAndTable (N w1 : Nat) (notA : Nat → Nat) : Nat → List Gate → List Gate × List Nat
  | 0, gs => (gs, [w1])
  | d + 1, gs =>
    let r1 := cbGenAndTable N w1 notA d gs
    let r2 := cbMapAndConst N (notA d) r1.1 r1.2
    (r2.1, r2.2 ++ r1.2)

lemma cbGenAndTable_spec (N w0 w1 : Nat) (notA : Nat → Nat) :
    ∀ (d : Nat) (gs : List Gate) (D : Nat),
      ValidCB N gs → w1 < N + gs.length → depthW N gs w1 ≤ D →
      (∀ (x : List Bool), x.length = N → evalW gs x w1 = true) →
      (∀ i < d, notA i < N + gs.length ∧ depthW N gs (notA i) ≤ D) →
      let r := cbGenAndTable N w1 notA d gs
      Extends N gs r.1 ∧ r.1.length = gs.length + (2 ^ d - 1) ∧ r.2.length = 2 ^ d ∧
      (∀ w ∈ r.2, w < N + r.1.length ∧ depthW N r.1 w ≤ D + d) ∧
      ∀ (x : List Bool), x.length = N → ∀ q < 2 ^ d,
        evalW r.1 x (r.2.getD q w0) =
          decide (∀ i < d, q.testBit i = false → evalW gs x (notA i) = true) := by
  intro d
  induction d with
  | zero =>
    intro gs D hv hw1 dw1 hw1t _
    refine ⟨Extends.refl hv, by simp [cbGenAndTable], by simp [cbGenAndTable],
      fun w hw => by simp [cbGenAndTable] at hw; subst hw; exact ⟨hw1, dw1⟩,
      fun x hx q hq => ?_⟩
    have hq0 : q = 0 := by simp at hq; exact hq
    subst hq0; dsimp only [cbGenAndTable]
    rw [list_getD_cons_zero, hw1t x hx]; simp
  | succ d ih =>
    intro gs D hv hw1 dw1 hw1t hA
    dsimp only [cbGenAndTable]
    rcases ih gs D hv hw1 dw1 hw1t (fun i hi => hA i (by omega)) with ⟨e1, l1, lr1, b1, ev1⟩
    set r1 := cbGenAndTable N w1 notA d gs
    rcases hA d (by omega) with ⟨hAd_lt, hAd_d⟩
    rcases cbMapAndConst_spec N w0 (notA d) r1.2 r1.1 (D + d) e1.1
      (by have := e1.2.1; omega) (by rw [e1.2.2.2 (notA d) hAd_lt]; omega) b1 with ⟨e2, l2, lr2, b2, ev2⟩
    set r2 := cbMapAndConst N (notA d) r1.1 r1.2
    have h1pow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; omega
    refine ⟨e1.trans e2, by omega, by simp [lr1, lr2, hpow], ?_, fun x hx q hq => ?_⟩
    · intro w hw; simp only [List.mem_append] at hw
      rcases hw with hw2 | hw1'
      · rcases b2 w hw2 with ⟨hlt, hd⟩; exact ⟨hlt, by omega⟩
      · rcases b1 w hw1' with ⟨hlt, hd⟩
        exact ⟨by have := e2.2.1; omega, by rw [e2.2.2.2 w hlt]; omega⟩
    · by_cases hqd : q < 2 ^ d
      · rw [list_getD_append_left r2.2 r1.2 (by omega)]
        rw [ev2 x hx q (by omega), ev1 x hx q hqd, e1.2.2.1 x hx (notA d) hAd_lt]
        have hbit_d : q.testBit d = false := testBit_eq_false_of_lt_pow hqd (le_refl _)
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hprev, hAd⟩ i hi hbi
          by_cases hid : i < d
          · exact hprev i hid hbi
          · have hieq : i = d := by omega
            rw [hieq]
            exact hAd
        · intro hall
          exact ⟨fun i hi hbi => hall i (by omega) hbi, hall d (by omega) hbit_d⟩
      · rw [list_getD_append_right r2.2 r1.2 (by omega), lr2, lr1]
        have hq' : q - 2 ^ d < 2 ^ d := by omega
        have hw_lt := (list_getD_of_mem_all b1 (i := q - 2 ^ d) (d := w0) (by omega)).1
        rw [e2.2.2.1 x hx _ hw_lt, ev1 x hx (q - 2 ^ d) hq']
        have hq_decomp : q = 1 * 2 ^ d + (q - 2 ^ d) := by omega
        have hbit_lt : ∀ i < d, q.testBit i = (q - 2 ^ d).testBit i := fun i hi => by
          conv_lhs => rw [hq_decomp]
          rw [testBit_mul_pow_add hq', if_pos hi]
        have hbit_d : q.testBit d = true := by
          conv_lhs => rw [hq_decomp]
          rw [testBit_mul_pow_add hq', if_neg (by omega), Nat.sub_self]; rfl
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro hprev i hi hbi
          by_cases hid : i < d
          · exact hprev i hid (by rw [← hbit_lt i hid]; exact hbi)
          · have hieq : i = d := by omega
            rw [hieq, hbit_d] at hbi
            cases hbi
        · intro hall i hi hbi
          exact hall i (by omega) (by rw [hbit_lt i hi]; exact hbi)

def cbZipWithAnd (N : Nat) : List Gate → List Nat → List Nat → List Gate × List Nat
  | gs, a :: as, b :: bs =>
    let r1 := cbAnd N gs a b
    let r2 := cbZipWithAnd N r1.1 as bs
    (r2.1, r1.2 :: r2.2)
  | gs, _, _ => (gs, [])

lemma cbZipWithAnd_spec (N w0 : Nat) : ∀ (xs ys : List Nat), xs.length = ys.length →
    ∀ (gs : List Gate) (D : Nat), ValidCB N gs →
      (∀ w ∈ xs, w < N + gs.length ∧ depthW N gs w ≤ D) →
      (∀ w ∈ ys, w < N + gs.length ∧ depthW N gs w ≤ D) →
      let r := cbZipWithAnd N gs xs ys
      Extends N gs r.1 ∧ r.1.length = gs.length + xs.length ∧ r.2.length = xs.length ∧
      (∀ w ∈ r.2, w < N + r.1.length ∧ depthW N r.1 w ≤ D + 1) ∧
      ∀ (x : List Bool), x.length = N → ∀ i < xs.length,
        evalW r.1 x (r.2.getD i w0) = (evalW gs x (xs.getD i w0) && evalW gs x (ys.getD i w0)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen gs D hv _ _
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
    subst hy
    exact ⟨Extends.refl hv, by simp [cbZipWithAnd], rfl, by simp [cbZipWithAnd],
      fun _ _ i hi => by simp at hi⟩
  | cons a as ih =>
    intro ys hlen gs D hv hxs hys
    rcases ys with _ | ⟨b, bs⟩
    · simp at hlen
    dsimp only [cbZipWithAnd]
    rcases hxs a (by simp) with ⟨ha_lt, ha_d⟩
    rcases hys b (by simp) with ⟨hb_lt, hb_d⟩
    rcases cbAnd_spec N gs hv a b ha_lt hb_lt with ⟨e1, l1, w1, ev1, d1⟩
    set r1 := cbAnd N gs a b
    rcases ih bs (by simp at hlen; omega) r1.1 D e1.1
      (fun u hu => by rcases hxs u (List.mem_cons_of_mem _ hu) with ⟨hlt, hd⟩
                      exact ⟨by omega, by rw [e1.2.2.2 u hlt]; exact hd⟩)
      (fun u hu => by rcases hys u (List.mem_cons_of_mem _ hu) with ⟨hlt, hd⟩
                      exact ⟨by omega, by rw [e1.2.2.2 u hlt]; exact hd⟩) with ⟨e2, l2, lr2, b2, ev2⟩
    refine ⟨e1.trans e2, by simp [l2, l1]; omega, by simp [lr2], ?_, fun x hx i hi => ?_⟩
    · intro u hu; simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨by have := e2.2.1; omega, by rw [e2.2.2.2 r1.2 w1, d1]; omega⟩
      · exact b2 u hu
    · cases i with
      | zero =>
        simp only [list_getD_cons_zero]
        rw [e2.2.2.1 x hx r1.2 w1, ev1 x hx]
      | succ i =>
        simp only [list_getD_cons_succ]
        have hi' : i < as.length := by simp at hi; omega
        have hbi : i < bs.length := by simp at hlen; omega
        rw [ev2 x hx i hi',
          e1.2.2.1 x hx _ (list_getD_of_mem_all (fun u hu => hxs u (List.mem_cons_of_mem _ hu)) (i := i) (d := w0) hi').1,
          e1.2.2.1 x hx _ (list_getD_of_mem_all (fun u hu => hys u (List.mem_cons_of_mem _ hu)) (i := i) (d := w0) hbi).1]

def cbZipWithXnor (N : Nat) : List Gate → List Nat → List Nat → List Gate × List Nat
  | gs, a :: as, b :: bs =>
    let r1 := cbXnor N gs a b
    let r2 := cbZipWithXnor N r1.1 as bs
    (r2.1, r1.2 :: r2.2)
  | gs, _, _ => (gs, [])

lemma cbZipWithXnor_spec (N w0 : Nat) : ∀ (xs ys : List Nat), xs.length = ys.length →
    ∀ (gs : List Gate) (D : Nat), ValidCB N gs →
      (∀ w ∈ xs, w < N + gs.length ∧ depthW N gs w ≤ D) →
      (∀ w ∈ ys, w < N + gs.length ∧ depthW N gs w ≤ D) →
      let r := cbZipWithXnor N gs xs ys
      Extends N gs r.1 ∧ r.1.length = gs.length + 5 * xs.length ∧ r.2.length = xs.length ∧
      (∀ w ∈ r.2, w < N + r.1.length ∧ depthW N r.1 w ≤ D + 3) ∧
      ∀ (x : List Bool), x.length = N → ∀ i < xs.length,
        evalW r.1 x (r.2.getD i w0) = (evalW gs x (xs.getD i w0) == evalW gs x (ys.getD i w0)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys hlen gs D hv _ _
    have hy : ys = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
    subst hy
    exact ⟨Extends.refl hv, by simp [cbZipWithXnor], rfl, by simp [cbZipWithXnor],
      fun _ _ i hi => by simp at hi⟩
  | cons a as ih =>
    intro ys hlen gs D hv hxs hys
    rcases ys with _ | ⟨b, bs⟩
    · simp at hlen
    dsimp only [cbZipWithXnor]
    rcases hxs a (by simp) with ⟨ha_lt, ha_d⟩
    rcases hys b (by simp) with ⟨hb_lt, hb_d⟩
    rcases cbXnor_spec N gs hv a b ha_lt hb_lt with ⟨e1, l1, w1, ev1, d1⟩
    set r1 := cbXnor N gs a b
    rcases ih bs (by simp at hlen; omega) r1.1 D e1.1
      (fun u hu => by rcases hxs u (List.mem_cons_of_mem _ hu) with ⟨hlt, hd⟩
                      exact ⟨by omega, by rw [e1.2.2.2 u hlt]; exact hd⟩)
      (fun u hu => by rcases hys u (List.mem_cons_of_mem _ hu) with ⟨hlt, hd⟩
                      exact ⟨by omega, by rw [e1.2.2.2 u hlt]; exact hd⟩) with ⟨e2, l2, lr2, b2, ev2⟩
    refine ⟨e1.trans e2, by simp [l2, l1]; omega, by simp [lr2], ?_, fun x hx i hi => ?_⟩
    · intro u hu; simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact ⟨by have := e2.2.1; omega, by rw [e2.2.2.2 r1.2 w1]; omega⟩
      · exact b2 u hu
    · cases i with
      | zero =>
        simp only [list_getD_cons_zero]
        rw [e2.2.2.1 x hx r1.2 w1, ev1 x hx]
      | succ i =>
        simp only [list_getD_cons_succ]
        have hi' : i < as.length := by simp at hi; omega
        have hbi : i < bs.length := by simp at hlen; omega
        rw [ev2 x hx i hi',
          e1.2.2.1 x hx _ (list_getD_of_mem_all (fun u hu => hxs u (List.mem_cons_of_mem _ hu)) (i := i) (d := w0) hi').1,
          e1.2.2.1 x hx _ (list_getD_of_mem_all (fun u hu => hys u (List.mem_cons_of_mem _ hu)) (i := i) (d := w0) hbi).1]

def cbEqTable (N t k w0 w1 : Nat) (gs : List Gate) (tbl : List Nat) : List Gate × Nat :=
  let yWires := List.ofFn (fun r : Fin k => k + r.val)
  let rEq := cbZipWithXnor N gs yWires (tbl.take k)
  cbAndTree N t rEq.1 (fun q => if q < k then rEq.2.getD q w1 else w1)

lemma cbEqTable_spec (N t k w0 w1 : Nat) (hk2 : k ≤ 2 ^ t) (hNk : 2 * k = N)
    (gs : List Gate) (tbl : List Nat) (D : Nat) (hD1 : 1 ≤ D)
    (hv : ValidCB N gs) (hw1 : w1 < N + gs.length) (dw1 : depthW N gs w1 ≤ D)
    (hw1t : ∀ (x : List Bool), x.length = N → evalW gs x w1 = true)
    (htbl_len : tbl.length = 2 ^ t)
    (htbl_b : ∀ w ∈ tbl, w < N + gs.length ∧ depthW N gs w ≤ D) :
    let r := cbEqTable N t k w0 w1 gs tbl
    Extends N gs r.1 ∧ r.1.length = gs.length + 5 * k + (2 ^ t - 1) ∧
    r.2 < N + r.1.length ∧ depthW N r.1 r.2 ≤ D + 3 + t ∧
    ∀ (x : List Bool), x.length = N →
      evalW r.1 x r.2 =
        decide (∀ q < k, evalW gs x (k + q) = evalW gs x (tbl.getD q w0)) := by
  dsimp only [cbEqTable]
  let yWires := List.ofFn (fun r : Fin k => k + r.val)
  have hy_len : yWires.length = k := List.length_ofFn
  have ht_len : (tbl.take k).length = k := List.length_take_of_le (by omega)
  have hy_b : ∀ w ∈ yWires, w < N + gs.length ∧ depthW N gs w ≤ D := by
    intro w hw
    rcases List.mem_ofFn.mp hw with ⟨r, rfl⟩
    refine ⟨by omega, ?_⟩
    rw [depthW_input N gs (by omega)]; omega
  have ht_b : ∀ w ∈ tbl.take k, w < N + gs.length ∧ depthW N gs w ≤ D :=
    fun w hw => htbl_b w (List.mem_of_mem_take hw)
  rcases cbZipWithXnor_spec N w0 yWires (tbl.take k) (by omega) gs D hv hy_b ht_b with
    ⟨e1, l1, lr1, b1, ev1⟩
  set rEq := cbZipWithXnor N gs yWires (tbl.take k)
  have hleaf_b : ∀ q < 2 ^ t,
      (if q < k then rEq.2.getD q w1 else w1) < N + rEq.1.length ∧
      depthW N rEq.1 (if q < k then rEq.2.getD q w1 else w1) ≤ D + 3 := by
    intro q _
    split_ifs with hqk
    · exact list_getD_of_mem_all b1 (by omega)
    · exact ⟨by have := e1.2.1; omega, by rw [e1.2.2.2 w1 hw1]; omega⟩
  rcases cbAndTree_spec N t rEq.1 (fun q => if q < k then rEq.2.getD q w1 else w1) (D + 3) e1.1 hleaf_b with
    ⟨e2, l2, w2, d2, ev2⟩
  refine ⟨e1.trans e2, by omega, w2, d2, fun x hx => ?_⟩
  rw [ev2 x hx]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro hall q hqk
    have hq := hall q (lt_of_lt_of_le hqk hk2)
    rw [if_pos hqk] at hq
    have hget : rEq.2.getD q w1 = rEq.2.getD q w0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : q < rEq.2.length),
        Option.getD_some]
    rw [hget, ev1 x hx q (by omega)] at hq
    have hyq : yWires.getD q w0 = k + q := by
      simp [yWires, List.getD_eq_getElem?_getD, hqk]
    have htq : (tbl.take k).getD q w0 = tbl.getD q w0 := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt hqk]
    rw [hyq, htq, beq_iff_eq] at hq
    exact hq
  · intro hall q hqt
    split_ifs with hqk
    · have hget : rEq.2.getD q w1 = rEq.2.getD q w0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : q < rEq.2.length),
          Option.getD_some]
      rw [hget, ev1 x hx q (by omega)]
      have hyq : yWires.getD q w0 = k + q := by
        simp [yWires, List.getD_eq_getElem?_getD, hqk]
      have htq : (tbl.take k).getD q w0 = tbl.getD q w0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hqk]
      rw [hyq, htq, beq_iff_eq]
      exact hall q hqk
    · rw [e1.2.2.1 x hx w1 hw1, hw1t x hx]

def eligBool (t k j : Nat) : Bool :=
  decide (j < k) &&
  (List.finRange t).any (fun i => !j.testBit i.val) &&
  (List.finRange t).all (fun i => decide (Nat.xor j (2 ^ i.val) < k))

lemma eligBool_eq_true_iff (t k : Nat) (v : Fin k) :
    eligBool t k v.val = true ↔ EligibleAt t k v := by
  unfold eligBool EligibleAt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
    List.mem_finRange, true_and, true_implies, Bool.not_eq_true', v.isLt]

lemma two_pow_le_two_mul_k {t k : Nat} (ht : 2 ≤ t) (hk1 : 2 ^ (t - 1) < k) :
    2 ^ t ≤ 2 * k - 1 := by
  have h1 : 2 ^ t = 2 * 2 ^ (t - 1) := by
    have he : t = (t - 1) + 1 := by omega
    conv_lhs => rw [he, pow_succ']
  omega

lemma t_lt_two_pow_pred {t : Nat} (ht : 2 ≤ t) : t ≤ 2 ^ (t - 1) := by
  have hgen : ∀ m : Nat, m + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
  have := hgen (t - 1)
  have he : t - 1 + 1 = t := by omega
  omega

structure StageARes where
  gs : List Gate
  w0 : Nat
  w1 : Nat
  occRoot : Nat
  twoRoot : Nat
  nvs : List Nat
  sBits : List Nat
  ntBits : List Nat

def StageAOK (t k : Nat) (st : StageARes) : Prop :=
  let N := 2 * k
  ValidCB N st.gs ∧
  st.gs.length ≤ 13 * (2 ^ t - 1) + 5 * t + 2 ∧
  st.w0 < N + st.gs.length ∧ depthW N st.gs st.w0 = 1 ∧
  (∀ x : List Bool, x.length = N → evalW st.gs x st.w0 = false) ∧
  st.w1 < N + st.gs.length ∧ depthW N st.gs st.w1 = 1 ∧
  (∀ x : List Bool, x.length = N → evalW st.gs x st.w1 = true) ∧
  st.occRoot < N + st.gs.length ∧ depthW N st.gs st.occRoot ≤ t + 1 ∧
  st.twoRoot < N + st.gs.length ∧ depthW N st.gs st.twoRoot ≤ 2 * t + 1 ∧
  st.nvs.length = t ∧ (∀ w ∈ st.nvs, w < N + st.gs.length ∧ depthW N st.gs w ≤ t + 1) ∧
  st.sBits.length = t ∧ (∀ w ∈ st.sBits, w < N + st.gs.length ∧ depthW N st.gs w ≤ 3 * t + 4) ∧
  st.ntBits.length = t ∧ (∀ w ∈ st.ntBits, w < N + st.gs.length ∧ depthW N st.gs w ≤ 3 * t + 5) ∧
  ∀ (x y : Fin k → Bool),
    let inp := List.ofFn x ++ List.ofFn y
    (evalW st.gs inp st.occRoot = true ↔ ∃ r : Fin k, x r = true) ∧
    (evalW st.gs inp st.twoRoot = true ↔ ∃ r1 r2 : Fin k, r1.val < r2.val ∧ x r1 = true ∧ x r2 = true) ∧
    ∀ (v : Fin k) (hv : EligibleAt t k v), (∀ j : Fin k, x j = decide (j = v)) →
      (∀ i : Fin t, evalW st.gs inp (st.nvs.getD i.val st.w0) = !(v.val.testBit i.val)) ∧
      (∀ i : Fin t, evalW st.gs inp (st.sBits.getD i.val st.w0) = true ↔ i ∈ candS t k v hv y) ∧
      (∀ i : Fin t, evalW st.gs inp (st.ntBits.getD i.val st.w0) = true ↔ i ∉ candT t k v hv y)

def buildStageA (t k : Nat) : StageARes :=
  let N := 2 * k
  let r0 := cbConstFalse N []
  let w0 := r0.2
  let r1 := cbConstTrue N r0.1
  let w1 := r1.2
  let occ0 := List.ofFn (fun q : Fin (2 ^ t) => if q.val < k then q.val else w0)
  let two0 := List.replicate (2 ^ t) w0
  let rOcc := cbOccLevels N w0 t r1.1 occ0 two0
  let occLvls := rOcc.2.1
  let vs := rOcc.2.2.1
  let occRoot := rOcc.2.2.2.1
  let twoRoot := rOcc.2.2.2.2
  let rNv := cbMapNot N rOcc.1 vs
  let nvs := rNv.2
  let sel0 := List.ofFn (fun q : Fin (2 ^ t) => if q.val < k then k + q.val else w0)
  let rSel := cbSelLevels N w0 t rNv.1 sel0 occLvls vs nvs
  let yflips := rSel.2
  let rNyf := cbMapNot N rSel.1 yflips
  let nyflips := rNyf.2
  let rSB := cbZipWithAnd N rNyf.1 nvs yflips
  let sBits := rSB.2
  let rTB := cbZipWithAnd N rSB.1 vs nyflips
  let tBits := rTB.2
  let rNTB := cbMapNot N rTB.1 tBits
  let ntBits := rNTB.2
  ⟨rNTB.1, w0, w1, occRoot, twoRoot, nvs, sBits, ntBits⟩

lemma buildStageA_spec {t k : Nat} (ht : 2 ≤ t) (hk2 : k ≤ 2 ^ t) :
    StageAOK t k (buildStageA t k) := by
  dsimp only [StageAOK, buildStageA]
  set N := 2 * k
  rcases cbConstFalse_spec N [] (validCB_nil N) with ⟨e0, l0, ww0, ev0, dw0⟩
  set r0 := cbConstFalse N []
  set w0 := r0.2
  rcases cbConstTrue_spec N r0.1 e0.1 with ⟨e1, l1, ww1, ev1, dw1⟩
  set r1 := cbConstTrue N r0.1
  set w1 := r1.2
  have hw0_1 : w0 < N + r1.1.length := by have := e1.2.1; omega
  have dw0_1 : depthW N r1.1 w0 = 1 := by rw [e1.2.2.2 w0 ww0, dw0]
  have ev0_1 : ∀ x : List Bool, x.length = N → evalW r1.1 x w0 = false := fun x hx => by
    rw [e1.2.2.1 x hx w0 ww0, ev0 x hx]
  set occ0 := List.ofFn (fun q : Fin (2 ^ t) => if q.val < k then q.val else w0)
  set two0 := List.replicate (2 ^ t) w0
  have hocc0_b : ∀ w ∈ occ0, w < N + r1.1.length ∧ depthW N r1.1 w ≤ 1 := by
    intro w hw
    rcases List.mem_ofFn.mp hw with ⟨q, rfl⟩
    split_ifs with hqk
    · exact ⟨by omega, by rw [depthW_input N r1.1 (by omega)]; omega⟩
    · exact ⟨hw0_1, by omega⟩
  have htwo0_b : ∀ w ∈ two0, w < N + r1.1.length ∧ depthW N r1.1 w ≤ 1 := by
    intro w hw
    have hw_eq : w = w0 := List.eq_of_mem_replicate hw
    subst hw_eq; exact ⟨hw0_1, by omega⟩
  let Xfn : List Bool → Nat → Bool := fun x q => if q < k then x.getD q false else false
  have hocc0_sem : ∀ (x : List Bool), x.length = N → ∀ u < 2 ^ t,
      evalW r1.1 x (occ0.getD u w0) = decide (∃ r < 2 ^ 0, Xfn x (u * 2 ^ 0 + r) = true) ∧
      evalW r1.1 x (two0.getD u w0) =
        decide (∃ r1 < 2 ^ 0, ∃ r2 < 2 ^ 0, r1 < r2 ∧
          Xfn x (u * 2 ^ 0 + r1) = true ∧ Xfn x (u * 2 ^ 0 + r2) = true) := by
    intro x hx u hu
    have ho : occ0.getD u w0 = if u < k then u else w0 := by
      simp [occ0, List.getD_eq_getElem?_getD, hu]
    have ht0 : two0.getD u w0 = w0 := by
      simp [two0, List.getD_eq_getElem?_getD, hu]
    refine ⟨?_, ?_⟩
    · rw [ho]
      simp only [pow_zero, Nat.mul_one, Nat.lt_one_iff, exists_eq_left, add_zero, Xfn]
      split_ifs with huk
      · rw [evalW_input N r1.1 x hx (by omega)]; simp
      · rw [ev0_1 x hx]; simp
    · rw [ht0, ev0_1 x hx]
      symm; rw [decide_eq_false_iff_not]; rintro ⟨r1, h1, r2, h2, h12, _⟩; simp at h2; omega
  rcases cbOccLevels_spec N w0 t 0 r1.1 occ0 two0 1 1 Xfn e1.1
    (List.length_ofFn) (List.length_replicate) (le_refl 1) hocc0_b htwo0_b hocc0_sem with
    ⟨eOcc, lOcc, lOccLv, lVs, hOccB, wOR, dOR, wTR, dTR, hOccSem⟩
  set rOcc := cbOccLevels N w0 t r1.1 occ0 two0
  set occLvls := rOcc.2.1
  set vs := rOcc.2.2.1
  set occRoot := rOcc.2.2.2.1
  set twoRoot := rOcc.2.2.2.2
  have hvs_b : ∀ w ∈ vs, w < N + rOcc.1.length ∧ depthW N rOcc.1 w ≤ t := by
    intro w hw
    rcases List.mem_iff_getElem.mp hw with ⟨j, hj, rfl⟩
    have hj' : j < t := by omega
    have hget : vs.getD j w0 = vs[j]'hj := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rcases hOccB j hj' with ⟨_, _, h1, h2⟩
    rw [hget] at h1 h2
    exact ⟨h1, by omega⟩
  rcases cbMapNot_spec N w0 vs rOcc.1 t eOcc.1 hvs_b with ⟨eNv, lNv, lNvs, bNvs, evNv⟩
  set rNv := cbMapNot N rOcc.1 vs
  set nvs := rNv.2
  have hw0_nv : w0 < N + rNv.1.length := by have := eOcc.2.1; have := eNv.2.1; omega
  have dw0_nv : depthW N rNv.1 w0 = 1 := by
    rw [(eOcc.trans eNv).2.2.2 w0 hw0_1, dw0_1]
  set sel0 := List.ofFn (fun q : Fin (2 ^ t) => if q.val < k then k + q.val else w0)
  have hsel0_b : ∀ w ∈ sel0, w < N + rNv.1.length ∧ depthW N rNv.1 w ≤ t + 1 := by
    intro w hw
    rcases List.mem_ofFn.mp hw with ⟨q, rfl⟩
    split_ifs with hqk
    · exact ⟨by omega, by rw [depthW_input N rNv.1 (by omega)]; omega⟩
    · exact ⟨hw0_nv, by omega⟩
  have hsel_aux : ∀ j < t, (occLvls.getD j []).length = 2 ^ (t - 1 - j) ∧
      (∀ w ∈ occLvls.getD j [], w < N + rNv.1.length ∧ depthW N rNv.1 w ≤ t + 1) ∧
      vs.getD j w0 < N + rNv.1.length ∧ depthW N rNv.1 (vs.getD j w0) ≤ t + 1 ∧
      nvs.getD j w0 < N + rNv.1.length ∧ depthW N rNv.1 (nvs.getD j w0) ≤ t + 1 := by
    intro j hj
    rcases hOccB j hj with ⟨h1, h2, h3, h4⟩
    have hn_b := list_getD_of_mem_all bNvs (i := j) (d := w0) (by omega)
    refine ⟨h1, fun w hw => ?_, by have := eNv.2.1; omega,
      by rw [eNv.2.2.2 _ h3]; omega, hn_b.1, hn_b.2⟩
    rcases h2 w hw with ⟨hlt, hd⟩
    exact ⟨by have := eNv.2.1; omega, by rw [eNv.2.2.2 w hlt]; omega⟩
  rcases cbSelLevels_spec N w0 t 0 rNv.1 sel0 occLvls vs nvs (t + 1) eNv.1
    (List.length_ofFn) lOccLv lVs (by omega) hsel0_b hsel_aux with
    ⟨eSel, lSel, lYf, bYf, evSel⟩
  set rSel := cbSelLevels N w0 t rNv.1 sel0 occLvls vs nvs
  set yflips := rSel.2
  rcases cbMapNot_spec N w0 yflips rSel.1 (3 * t + 2) eSel.1
    (fun w hw => by rcases bYf w hw with ⟨hlt, hd⟩; exact ⟨hlt, by omega⟩) with
    ⟨eNyf, lNyf, lNyfL, bNyf, evNyf⟩
  set rNyf := cbMapNot N rSel.1 yflips
  set nyflips := rNyf.2
  have eNv_Nyf := eSel.trans eNyf
  rcases cbZipWithAnd_spec N w0 nvs yflips (by omega) rNyf.1 (3 * t + 3) eNyf.1
    (fun w hw => by rcases bNvs w hw with ⟨hlt, hd⟩
                    exact ⟨by have := eNv_Nyf.2.1; omega, by rw [eNv_Nyf.2.2.2 w hlt]; omega⟩)
    (fun w hw => by rcases bYf w hw with ⟨hlt, hd⟩
                    exact ⟨by have := eNyf.2.1; omega, by rw [eNyf.2.2.2 w hlt]; omega⟩) with
    ⟨eSB, lSB, lSBL, bSB, evSB⟩
  set rSB := cbZipWithAnd N rNyf.1 nvs yflips
  set sBits := rSB.2
  have eOcc_SB := eNv.trans (eNv_Nyf.trans eSB)
  rcases cbZipWithAnd_spec N w0 vs nyflips (by omega) rSB.1 (3 * t + 3) eSB.1
    (fun w hw => by rcases hvs_b w hw with ⟨hlt, hd⟩
                    exact ⟨by have := eOcc_SB.2.1; omega, by rw [eOcc_SB.2.2.2 w hlt]; omega⟩)
    (fun w hw => by rcases bNyf w hw with ⟨hlt, hd⟩
                    exact ⟨by have := eSB.2.1; omega, by rw [eSB.2.2.2 w hlt]; omega⟩) with
    ⟨eTB, lTB, lTBL, bTB, evTB⟩
  set rTB := cbZipWithAnd N rSB.1 vs nyflips
  set tBits := rTB.2
  rcases cbMapNot_spec N w0 tBits rTB.1 (3 * t + 4) eTB.1 bTB with ⟨eNTB, lNTB, lNTBL, bNTB, evNTB⟩
  set rNTB := cbMapNot N rTB.1 tBits
  set ntBits := rNTB.2
  have eSB_NTB := eTB.trans eNTB
  have eOcc_NTB := eOcc_SB.trans eSB_NTB
  have eNv_NTB := eNv_Nyf.trans (eSB.trans eSB_NTB)
  have e1_NTB := eOcc.trans eOcc_NTB
  have hLenA : rNTB.1.length ≤ 13 * (2 ^ t - 1) + 5 * t + 2 := by
    have hL0 : r0.1.length = 1 := by simp [l0]
    have hL1 : r1.1.length = 2 := by omega
    omega
  refine ⟨eNTB.1, hLenA,
    by have := e1_NTB.2.1; omega, by rw [e1_NTB.2.2.2 w0 hw0_1, dw0_1],
    fun x hx => by rw [e1_NTB.2.2.1 x hx w0 hw0_1, ev0_1 x hx],
    by have := e1_NTB.2.1; omega, by rw [e1_NTB.2.2.2 w1 ww1, dw1],
    fun x hx => by rw [e1_NTB.2.2.1 x hx w1 ww1, ev1 x hx],
    by have := eOcc_NTB.2.1; omega, by rw [eOcc_NTB.2.2.2 occRoot wOR]; omega,
    by have := eOcc_NTB.2.1; omega, by rw [eOcc_NTB.2.2.2 twoRoot wTR]; omega,
    by omega, fun w hw => by rcases bNvs w hw with ⟨hlt, hd⟩
                             exact ⟨by have := eNv_NTB.2.1; omega, by rw [eNv_NTB.2.2.2 w hlt]; exact hd⟩,
    by omega, fun w hw => by rcases bSB w hw with ⟨hlt, hd⟩
                             exact ⟨by have := eSB_NTB.2.1; omega, by rw [eSB_NTB.2.2.2 w hlt]; exact hd⟩,
    by omega, bNTB, fun x y => ?_⟩
  let inp : List Bool := List.ofFn x ++ List.ofFn y
  have hinp_len : inp.length = N := by simp [inp, N]; omega
  have hXfn : ∀ q < 2 ^ t, Xfn inp q = true ↔ ∃ r : Fin k, r.val = q ∧ x r = true := by
    intro q _
    simp only [Xfn]
    split_ifs with hqk
    · rw [ofFn_append_getD_left x y hqk]
      exact ⟨fun hx => ⟨⟨q, hqk⟩, rfl, hx⟩, fun ⟨r, hr, hx⟩ => by have : r = ⟨q, hqk⟩ := Fin.ext hr; rwa [← this]⟩
    · simp only [Bool.false_eq_true, false_iff, not_exists]
      intro r hr; exact hqk (hr.1 ▸ r.isLt)
  refine ⟨?_, ?_, fun v hv huniq => ?_⟩
  · rw [eOcc_NTB.2.2.1 inp hinp_len occRoot wOR, (hOccSem inp hinp_len).2.1]
    simp only [Nat.zero_add, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hqt, hXq⟩
      rcases (hXfn q hqt).mp hXq with ⟨r, _, hxr⟩
      exact ⟨r, hxr⟩
    · rintro ⟨r, hxr⟩
      exact ⟨r.val, lt_of_lt_of_le r.isLt hk2, (hXfn r.val (lt_of_lt_of_le r.isLt hk2)).mpr ⟨r, rfl, hxr⟩⟩
  · rw [eOcc_NTB.2.2.1 inp hinp_len twoRoot wTR, (hOccSem inp hinp_len).2.2]
    simp only [Nat.zero_add, decide_eq_true_eq]
    constructor
    · rintro ⟨q1, h1, q2, h2, h12, hX1, hX2⟩
      rcases (hXfn q1 h1).mp hX1 with ⟨r1, rfl, hx1⟩
      rcases (hXfn q2 h2).mp hX2 with ⟨r2, rfl, hx2⟩
      exact ⟨r1, r2, h12, hx1, hx2⟩
    · rintro ⟨r1, r2, h12, hx1, hx2⟩
      exact ⟨r1.val, lt_of_lt_of_le r1.isLt hk2, r2.val, lt_of_lt_of_le r2.isLt hk2, h12,
        (hXfn r1.val (lt_of_lt_of_le r1.isLt hk2)).mpr ⟨r1, rfl, hx1⟩,
        (hXfn r2.val (lt_of_lt_of_le r2.isLt hk2)).mpr ⟨r2, rfl, hx2⟩⟩
  · have hX_iff : ∀ q < 2 ^ t, Xfn inp q = true ↔ q = v.val := fun q hqt => by
      rw [hXfn q hqt]
      constructor
      · rintro ⟨r, rfl, hxr⟩; rw [huniq r] at hxr; exact congrArg Fin.val (of_decide_eq_true hxr)
      · rintro rfl; exact ⟨v, rfl, by rw [huniq v]; simp⟩
    have hvs_ev : ∀ j < t, evalW rOcc.1 inp (vs.getD j w0) = v.val.testBit j := by
      intro j hj
      rw [((hOccSem inp hinp_len).1 j hj).2]
      simp only [Nat.zero_add]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨q, hqt, hXq, hbit⟩; rwa [← (hX_iff q hqt).mp hXq]
      · intro hbit; exact ⟨v.val, lt_of_lt_of_le v.isLt hk2,
          (hX_iff v.val (lt_of_lt_of_le v.isLt hk2)).mpr rfl, hbit⟩
    have hnvs_ev : ∀ j < t, evalW rNv.1 inp (nvs.getD j w0) = !(v.val.testBit j) := by
      intro j hj; rw [evNv inp hinp_len j (by omega), hvs_ev j hj]
    have hoccL_ev : ∀ j < t, ∀ u < 2 ^ (t - 1 - j),
        evalW rOcc.1 inp ((occLvls.getD j []).getD u w0) = decide (u = v.val / 2 ^ (j + 1)) := by
      intro j hj u hu
      rw [((hOccSem inp hinp_len).1 j hj).1 u hu]
      simp only [Nat.zero_add]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨q, hq, hX⟩
        have hlt_all : u * 2 ^ (j + 1) + q < 2 ^ t := by
          have h1 : u + 1 ≤ 2 ^ (t - 1 - j) := by omega
          have h2 : (u + 1) * 2 ^ (j + 1) ≤ 2 ^ (t - 1 - j) * 2 ^ (j + 1) := Nat.mul_le_mul_right _ h1
          have h3 : 2 ^ (t - 1 - j) * 2 ^ (j + 1) = 2 ^ t := by
            rw [← pow_add]; congr 1; omega
          have h4 : u * 2 ^ (j + 1) + 2 ^ (j + 1) = (u + 1) * 2 ^ (j + 1) := by ring
          omega
        have heq := (hX_iff _ hlt_all).mp hX
        rw [← heq, add_comm, mul_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hq, zero_add]
      · rintro rfl
        refine ⟨v.val % 2 ^ (j + 1), Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
        have heq : v.val / 2 ^ (j + 1) * 2 ^ (j + 1) + v.val % 2 ^ (j + 1) = v.val := by
          rw [mul_comm]; exact Nat.div_add_mod v.val (2 ^ (j + 1))
        rw [heq]; exact (hX_iff v.val (lt_of_lt_of_le v.isLt hk2)).mpr rfl
    let Yfn : Nat → Bool := fun q => if h : q < k then y ⟨q, h⟩ else false
    have hyf_ev : ∀ j < t, evalW rSel.1 inp (yflips.getD j w0) = Yfn (Nat.xor v.val (2 ^ j)) := by
      intro j hj
      have h := evSel inp hinp_len v.val Yfn (by simpa using lt_of_lt_of_le v.isLt hk2)
        (fun i hi => by
          rcases hOccB i hi with ⟨hlo_i, hbO, hvi_lt, _⟩
          refine ⟨by rw [eNv.2.2.1 inp hinp_len _ hvi_lt, hvs_ev i hi]; simp,
            by simpa using hnvs_ev i hi, fun u hu => ?_⟩
          have hu_lt := (list_getD_of_mem_all hbO (i := u) (d := w0) (by omega)).1
          rw [eNv.2.2.1 inp hinp_len _ hu_lt, hoccL_ev i hi u hu]; simp)
        (fun u hu => by
          have hs : sel0.getD u w0 = if u < k then k + u else w0 := by
            simp [sel0, List.getD_eq_getElem?_getD, hu]
          rw [hs]; simp only [pow_zero, Nat.mul_one, Nat.mod_one, add_zero, Yfn]
          split_ifs with huk
          · rw [evalW_input N rNv.1 inp hinp_len (by omega), ofFn_append_getD_right x y huk]
          · rw [(eOcc.trans eNv).2.2.1 inp hinp_len w0 hw0_1, ev0_1 inp hinp_len])
        j hj
      simpa using h
    have hyf_val : ∀ j : Fin t,
        evalW rSel.1 inp (yflips.getD j.val w0) = y ⟨Nat.xor v.val (2 ^ j.val), hv.2 j⟩ := by
      intro j
      rw [hyf_ev j.val j.isLt]
      dsimp only [Yfn]
      rw [dif_pos (hv.2 j)]
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have hlt := (list_getD_of_mem_all bNvs (i := i.val) (d := w0) (by omega)).1
      rw [eNv_NTB.2.2.1 inp hinp_len _ hlt, hnvs_ev i.val i.isLt]
    · have hlt := (list_getD_of_mem_all bSB (i := i.val) (d := w0) (by omega)).1
      have hn_lt := (list_getD_of_mem_all bNvs (i := i.val) (d := w0) (by omega)).1
      have hy_lt := (list_getD_of_mem_all bYf (i := i.val) (d := w0) (by omega)).1
      rw [eSB_NTB.2.2.1 inp hinp_len _ hlt, evSB inp hinp_len i.val (by omega),
        eNv_Nyf.2.2.1 inp hinp_len _ hn_lt, eNyf.2.2.1 inp hinp_len _ hy_lt,
        hnvs_ev i.val i.isLt, hyf_val i]
      simp [candS, Bool.and_eq_true]
    · have hny_lt := (list_getD_of_mem_all bNyf (i := i.val) (d := w0) (by omega)).1
      rw [evNTB inp hinp_len i.val (by omega), evTB inp hinp_len i.val (by omega),
        eOcc_SB.2.2.1 inp hinp_len _ (hOccB i.val i.isLt).2.2.1,
        eSB.2.2.1 inp hinp_len _ hny_lt,
        evNyf inp hinp_len i.val (by omega), hvs_ev i.val i.isLt, hyf_val i]
      simp only [candT, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h1 : v.val.testBit i.val <;> cases h2 : y ⟨Nat.xor v.val (2 ^ i.val), hv.2 i⟩ <;> simp

def buildStageB (t k : Nat) (st : StageARes) : Circuit :=
  let N := 2 * k
  let rTbl1 := cbGenOrTable N st.w0 (fun i => st.sBits.getD i st.w0) t st.gs
  let tbl1 := rTbl1.2
  let rTblZ := cbGenOrTable N st.w0 (fun i => st.nvs.getD i st.w0) t rTbl1.1
  let tblZ := rTblZ.2
  let rTbl2 := cbGenAndTable N st.w1 (fun i => st.ntBits.getD i st.w0) t rTblZ.1
  let tbl2 := rTbl2.2
  let rNotTblZ := cbMapNot N rTbl2.1 (tblZ.take k)
  let rTbl3Pre := cbZipWithAnd N rNotTblZ.1 rNotTblZ.2 (tbl2.take k)
  let tbl3 := rTbl3Pre.2 ++ List.replicate (2 ^ t - k) st.w0
  let rBad := cbOrTree N t rTbl3Pre.1 (fun q => if q < k then (if eligBool t k q then st.w0 else q) else st.w0)
  let rNotTwo := cbNot N rBad.1 st.twoRoot
  let rNotBad := cbNot N rNotTwo.1 rBad.2
  let rUniq := cbAnd N rNotBad.1 st.occRoot rNotTwo.2
  let rElig := cbAnd N rUniq.1 rUniq.2 rNotBad.2
  let rM1 := cbEqTable N t k st.w0 st.w1 rElig.1 tbl1
  let rM2 := cbEqTable N t k st.w0 st.w1 rM1.1 tbl2
  let rM3 := cbEqTable N t k st.w0 st.w1 rM2.1 tbl3
  let rM12 := cbOr N rM3.1 rM1.2 rM2.2
  let rM123 := cbOr N rM12.1 rM12.2 rM3.2
  let rOut := cbAnd N rM123.1 rElig.2 rM123.2
  ⟨rOut.1, rOut.2⟩

lemma buildStageB_spec {t k : Nat} (ht : 2 ≤ t) (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t)
    (st : StageARes) (hst : StageAOK t k st) :
    let C := buildStageB t k st
    Computes t k C ∧ C.size ≤ 128 * k ∧ C.depth (2 * k) ≤ 32 * (t + 1) := by
  have hk3 : 3 ≤ k := by
    have : 2 ≤ 2 ^ (t - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hMle : 2 ^ t ≤ 2 * k - 1 := two_pow_le_two_mul_k ht hk1
  have htk : t < k := lt_of_le_of_lt (t_lt_two_pow_pred ht) hk1
  have hMpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  rcases hst with ⟨hvA, hLenA, hw0, dw0, ev0, hw1, dw1, ev1, wOR, dOR, wTR, dTR,
    lNvs, bNvs, lSB, bSB, lNTB, bNTB, hSemA⟩
  dsimp only [buildStageB]
  set N := 2 * k
  rcases cbGenOrTable_spec N st.w0 (fun i => st.sBits.getD i st.w0) t st.gs (3 * t + 5) hvA
    hw0 (by omega) ev0
    (fun i hi => by rcases list_getD_of_mem_all bSB (i := i) (d := st.w0) (by omega) with ⟨hlt, hd⟩
                    exact ⟨hlt, by omega⟩) with
    ⟨eTbl1, lTbl1, lTbl1L, bTbl1, evTbl1⟩
  set rTbl1 := cbGenOrTable N st.w0 (fun i => st.sBits.getD i st.w0) t st.gs
  set tbl1 := rTbl1.2
  rcases cbGenOrTable_spec N st.w0 (fun i => st.nvs.getD i st.w0) t rTbl1.1 (3 * t + 5) eTbl1.1
    (by have := eTbl1.2.1; omega) (by rw [eTbl1.2.2.2 st.w0 hw0, dw0]; omega)
    (fun x hx => by rw [eTbl1.2.2.1 x hx st.w0 hw0, ev0 x hx])
    (fun i hi => by rcases list_getD_of_mem_all bNvs (i := i) (d := st.w0) (by omega) with ⟨hlt, hd⟩
                    exact ⟨by have := eTbl1.2.1; omega, by rw [eTbl1.2.2.2 _ hlt]; omega⟩) with
    ⟨eTblZ, lTblZ, lTblZL, bTblZ, evTblZ⟩
  set rTblZ := cbGenOrTable N st.w0 (fun i => st.nvs.getD i st.w0) t rTbl1.1
  set tblZ := rTblZ.2
  have eA_TblZ := eTbl1.trans eTblZ
  rcases cbGenAndTable_spec N st.w0 st.w1 (fun i => st.ntBits.getD i st.w0) t rTblZ.1 (3 * t + 5) eTblZ.1
    (by have := eA_TblZ.2.1; omega) (by rw [eA_TblZ.2.2.2 st.w1 hw1, dw1]; omega)
    (fun x hx => by rw [eA_TblZ.2.2.1 x hx st.w1 hw1, ev1 x hx])
    (fun i hi => by rcases list_getD_of_mem_all bNTB (i := i) (d := st.w0) (by omega) with ⟨hlt, hd⟩
                    exact ⟨by have := eA_TblZ.2.1; omega, by rw [eA_TblZ.2.2.2 _ hlt]; exact hd⟩) with
    ⟨eTbl2, lTbl2, lTbl2L, bTbl2, evTbl2⟩
  set rTbl2 := cbGenAndTable N st.w1 (fun i => st.ntBits.getD i st.w0) t rTblZ.1
  set tbl2 := rTbl2.2
  rcases cbMapNot_spec N st.w0 (tblZ.take k) rTbl2.1 (4 * t + 5) eTbl2.1
    (fun w hw => by rcases bTblZ w (List.mem_of_mem_take hw) with ⟨hlt, hd⟩
                    exact ⟨by have := eTbl2.2.1; omega, by rw [eTbl2.2.2.2 w hlt]; omega⟩) with
    ⟨eNTZ, lNTZ, lNTZL, bNTZ, evNTZ⟩
  set rNotTblZ := cbMapNot N rTbl2.1 (tblZ.take k)
  have htk_Z : (tblZ.take k).length = k := List.length_take_of_le (by omega)
  have htk_2 : (tbl2.take k).length = k := List.length_take_of_le (by omega)
  rcases cbZipWithAnd_spec N st.w0 rNotTblZ.2 (tbl2.take k) (by omega) rNotTblZ.1 (4 * t + 6) eNTZ.1
    bNTZ
    (fun w hw => by rcases bTbl2 w (List.mem_of_mem_take hw) with ⟨hlt, hd⟩
                    exact ⟨by have := eNTZ.2.1; omega, by rw [eNTZ.2.2.2 w hlt]; omega⟩) with
    ⟨eT3, lT3, lT3L, bT3, evT3⟩
  set rTbl3Pre := cbZipWithAnd N rNotTblZ.1 rNotTblZ.2 (tbl2.take k)
  set tbl3 := rTbl3Pre.2 ++ List.replicate (2 ^ t - k) st.w0
  have eA_T3 := eA_TblZ.trans (eTbl2.trans (eNTZ.trans eT3))
  rcases cbOrTree_spec N t rTbl3Pre.1 (fun q => if q < k then (if eligBool t k q then st.w0 else q) else st.w0)
    1 eT3.1 (fun q _ => by
      split_ifs with hqk hel
      · exact ⟨by have := eA_T3.2.1; omega, by rw [eA_T3.2.2.2 st.w0 hw0, dw0]⟩
      · exact ⟨by omega, by rw [depthW_input N rTbl3Pre.1 (by omega)]; omega⟩
      · exact ⟨by have := eA_T3.2.1; omega, by rw [eA_T3.2.2.2 st.w0 hw0, dw0]⟩) with
    ⟨eBad, lBad, wBad, dBad, evBad⟩
  set rBad := cbOrTree N t rTbl3Pre.1 (fun q => if q < k then (if eligBool t k q then st.w0 else q) else st.w0)
  have eA_Bad := eA_T3.trans eBad
  rcases cbNot_spec N rBad.1 eBad.1 st.twoRoot (by have := eA_Bad.2.1; omega) with ⟨eNT, lNT, wNT, evNT, dNT⟩
  set rNotTwo := cbNot N rBad.1 st.twoRoot
  rcases cbNot_spec N rNotTwo.1 eNT.1 rBad.2 (by omega) with ⟨eNB, lNB, wNB, evNB, dNB⟩
  set rNotBad := cbNot N rNotTwo.1 rBad.2
  have eA_NB := eA_Bad.trans (eNT.trans eNB)
  rcases cbAnd_spec N rNotBad.1 eNB.1 st.occRoot rNotTwo.2
    (by have := eA_NB.2.1; omega) (by omega) with ⟨eUn, lUn, wUn, evUn, dUn⟩
  set rUniq := cbAnd N rNotBad.1 st.occRoot rNotTwo.2
  rcases cbAnd_spec N rUniq.1 eUn.1 rUniq.2 rNotBad.2 wUn (by omega) with ⟨eEl, lEl, wEl, evEl, dEl⟩
  set rElig := cbAnd N rUniq.1 rUniq.2 rNotBad.2
  have eT3_El := eBad.trans (eNT.trans (eNB.trans (eUn.trans eEl)))
  have eA_El := eA_T3.trans eT3_El
  have eTbl1_El := eTblZ.trans (eTbl2.trans (eNTZ.trans (eT3.trans eT3_El)))
  have eTbl2_El := eNTZ.trans (eT3.trans eT3_El)
  have htbl1_b : ∀ w ∈ tbl1, w < N + rElig.1.length ∧ depthW N rElig.1 w ≤ 4 * t + 7 := fun w hw => by
    rcases bTbl1 w hw with ⟨hlt, hd⟩
    exact ⟨by have := eTbl1_El.2.1; omega, by rw [eTbl1_El.2.2.2 w hlt]; omega⟩
  have htbl2_b : ∀ w ∈ tbl2, w < N + rElig.1.length ∧ depthW N rElig.1 w ≤ 4 * t + 7 := fun w hw => by
    rcases bTbl2 w hw with ⟨hlt, hd⟩
    exact ⟨by have := eTbl2_El.2.1; omega, by rw [eTbl2_El.2.2.2 w hlt]; omega⟩
  have htbl3_b : ∀ w ∈ tbl3, w < N + rElig.1.length ∧ depthW N rElig.1 w ≤ 4 * t + 7 := by
    intro w hw; simp only [tbl3, List.mem_append] at hw
    rcases hw with hw1' | hw2'
    · rcases bT3 w hw1' with ⟨hlt, hd⟩
      exact ⟨by have := eT3_El.2.1; omega, by rw [eT3_El.2.2.2 w hlt]; omega⟩
    · have hw_eq : w = st.w0 := List.eq_of_mem_replicate hw2'
      subst hw_eq
      exact ⟨by have := eA_El.2.1; omega, by rw [eA_El.2.2.2 st.w0 hw0, dw0]; omega⟩
  rcases cbEqTable_spec N t k st.w0 st.w1 hk2 rfl rElig.1 tbl1 (4 * t + 7) (by omega) eEl.1
    (by have := eA_El.2.1; omega) (by rw [eA_El.2.2.2 st.w1 hw1, dw1]; omega)
    (fun x hx => by rw [eA_El.2.2.1 x hx st.w1 hw1, ev1 x hx]) lTbl1L htbl1_b with
    ⟨eM1, lM1, wM1, dM1, evM1⟩
  set rM1 := cbEqTable N t k st.w0 st.w1 rElig.1 tbl1
  have eA_M1 := eA_El.trans eM1
  rcases cbEqTable_spec N t k st.w0 st.w1 hk2 rfl rM1.1 tbl2 (4 * t + 7) (by omega) eM1.1
    (by have := eA_M1.2.1; omega) (by rw [eA_M1.2.2.2 st.w1 hw1, dw1]; omega)
    (fun x hx => by rw [eA_M1.2.2.1 x hx st.w1 hw1, ev1 x hx]) lTbl2L
    (fun w hw => by rcases htbl2_b w hw with ⟨hlt, hd⟩
                    exact ⟨by have := eM1.2.1; omega, by rw [eM1.2.2.2 w hlt]; exact hd⟩) with
    ⟨eM2, lM2, wM2, dM2, evM2⟩
  set rM2 := cbEqTable N t k st.w0 st.w1 rM1.1 tbl2
  have eA_M2 := eA_M1.trans eM2
  have eEl_M2 := eM1.trans eM2
  rcases cbEqTable_spec N t k st.w0 st.w1 hk2 rfl rM2.1 tbl3 (4 * t + 7) (by omega) eM2.1
    (by have := eA_M2.2.1; omega) (by rw [eA_M2.2.2.2 st.w1 hw1, dw1]; omega)
    (fun x hx => by rw [eA_M2.2.2.1 x hx st.w1 hw1, ev1 x hx]) (by simp [tbl3, lT3L]; omega)
    (fun w hw => by rcases htbl3_b w hw with ⟨hlt, hd⟩
                    exact ⟨by have := eEl_M2.2.1; omega, by rw [eEl_M2.2.2.2 w hlt]; exact hd⟩) with
    ⟨eM3, lM3, wM3, dM3, evM3⟩
  set rM3 := cbEqTable N t k st.w0 st.w1 rM2.1 tbl3
  have eM2_M3 := eM2.trans eM3
  rcases cbOr_spec N rM3.1 eM3.1 rM1.2 rM2.2
    (by have := eM2_M3.2.1; omega) (by have := eM3.2.1; omega) with ⟨eM12, lM12, wM12, evM12, dM12⟩
  set rM12 := cbOr N rM3.1 rM1.2 rM2.2
  rcases cbOr_spec N rM12.1 eM12.1 rM12.2 rM3.2 wM12 (by omega) with ⟨eM123, lM123, wM123, evM123, dM123⟩
  set rM123 := cbOr N rM12.1 rM12.2 rM3.2
  have eEl_M123 := eM1.trans (eM2.trans (eM3.trans (eM12.trans eM123)))
  rcases cbAnd_spec N rM123.1 eM123.1 rElig.2 rM123.2
    (by have := eEl_M123.2.1; omega) wM123 with ⟨eOut, lOut, wOut, evOut, dOut⟩
  set rOut := cbAnd N rM123.1 rElig.2 rM123.2
  have hSizeBound : rOut.1.length ≤ 128 * k := by
    rw [lOut, lM123, lM12, lM3, lM2, lM1, lEl, lUn, lNB, lNT, lBad, lT3, lNTZ, lNTZL, htk_Z,
      lTbl2, lTblZ, lTbl1]
    have hFinal : ∀ a m t' k' : Nat, a ≤ 13 * (m - 1) + 5 * t' + 2 → m ≤ 2 * k' - 1 →
        t' < k' → 3 ≤ k' → 1 ≤ m →
        a + (m - 1) + (m - 1) + (m - 1) + k' + k' + (m - 1) + 1 + 1 + 1 + 1 +
          5 * k' + (m - 1) + 5 * k' + (m - 1) + 5 * k' + (m - 1) + 1 + 1 + 1 ≤ 128 * k' := by
      intro a m t' k' h1 h2 h3 h4 h5; omega
    exact hFinal st.gs.length (2 ^ t) t k hLenA hMle htk hk3 hMpos
  have hDepthBound : depthW N rOut.1 rOut.2 ≤ 32 * (t + 1) := by
    have dEl_le : depthW N rElig.1 rElig.2 ≤ 2 * t + 4 := by
      rw [dEl, eUn.2.2.2 rNotBad.2 wNB, dUn, eNB.2.2.2 rNotTwo.2 wNT, dNT, dNB,
        eNT.2.2.2 rBad.2 wBad, eA_NB.2.2.2 st.occRoot wOR, eA_Bad.2.2.2 st.twoRoot wTR]
      exact (by intro a b c t' h1 h2 h3; omega : ∀ a b c t' : Nat,
        a ≤ t' + 1 → b ≤ 2 * t' + 1 → c ≤ 1 + t' →
        max (max a (b + 1) + 1) (c + 1) + 1 ≤ 2 * t' + 4) _ _ _ t dOR dTR dBad
    have dM123_le : depthW N rM123.1 rM123.2 ≤ 5 * t + 12 := by
      rw [dM123, eM12.2.2.2 rM3.2 wM3, dM12, eM2_M3.2.2.2 rM1.2 wM1, eM3.2.2.2 rM2.2 wM2]
      exact (by intro a b c t' h1 h2 h3; omega : ∀ a b c t' : Nat,
        a ≤ 4 * t' + 7 + 3 + t' → b ≤ 4 * t' + 7 + 3 + t' → c ≤ 4 * t' + 7 + 3 + t' →
        max (max a b + 1) c + 1 ≤ 5 * t' + 12) _ _ _ t dM1 dM2 dM3
    rw [dOut, eEl_M123.2.2.2 rElig.2 wEl]
    exact (by intro a b t' h1 h2; omega : ∀ a b t' : Nat,
      a ≤ 2 * t' + 4 → b ≤ 5 * t' + 12 → max a b + 1 ≤ 32 * (t' + 1)) _ _ t dEl_le dM123_le
  refine ⟨⟨⟨eOut.1.1, eOut.1.2⟩, fun x y => ?_⟩, hSizeBound, hDepthBound⟩
  let inp : List Bool := List.ofFn x ++ List.ofFn y
  have hinp_len : inp.length = N := by simp [inp, N]; omega
  rcases hSemA x y with ⟨hOcc_iff, hTwo_iff, hBits_sem⟩
  change evalW rOut.1 inp rOut.2 = _
  rw [evOut inp hinp_len, eEl_M123.2.2.1 inp hinp_len rElig.2 wEl, evM123 inp hinp_len,
    evM12 inp hinp_len, eM12.2.2.1 inp hinp_len rM3.2 wM3, eM2_M3.2.2.1 inp hinp_len rM1.2 wM1,
    eM3.2.2.1 inp hinp_len rM2.2 wM2]
  have hElig_eval : evalW rElig.1 inp rElig.2 = true ↔ Eligible t k x := by
    rw [evEl inp hinp_len, eUn.2.2.1 inp hinp_len rNotBad.2 wNB, evUn inp hinp_len,
      eNB.2.2.1 inp hinp_len rNotTwo.2 wNT, evNT inp hinp_len, evNB inp hinp_len,
      eNT.2.2.1 inp hinp_len rBad.2 wBad, eA_NB.2.2.1 inp hinp_len st.occRoot wOR,
      eA_Bad.2.2.1 inp hinp_len st.twoRoot wTR, evBad inp hinp_len]
    change evalW st.gs inp st.occRoot = true ↔ _ at hOcc_iff
    change evalW st.gs inp st.twoRoot = true ↔ _ at hTwo_iff
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      decide_eq_true_eq, hOcc_iff, hTwo_iff]
    constructor
    · rintro ⟨⟨⟨v, hxv⟩, hNoTwo⟩, hNoBad⟩
      have huniq : ∀ j : Fin k, x j = decide (j = v) := by
        intro j
        by_cases hjv : j = v
        · subst hjv; simpa using hxv
        · simp only [decide_eq_false hjv]
          by_contra hxj
          have hxjt : x j = true := Bool.eq_true_of_not_eq_false hxj
          have hne : j.val ≠ v.val := fun h => hjv (Fin.ext h)
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hNoTwo ⟨j, v, hlt, hxjt, hxv⟩
          · exact hNoTwo ⟨v, j, hgt, hxv, hxjt⟩
      have helv : EligibleAt t k v := by
        rw [← eligBool_eq_true_iff]
        by_contra hnb
        have hbf : eligBool t k v.val = false := Bool.eq_false_of_not_eq_true hnb
        apply hNoBad
        refine ⟨v.val, lt_of_lt_of_le v.isLt hk2, ?_⟩
        rw [if_pos v.isLt, if_neg (by simp [hbf]),
          evalW_input N rTbl3Pre.1 inp hinp_len (by omega), ofFn_append_getD_left x y v.isLt]
        exact hxv
      exact ⟨v, helv, huniq⟩
    · rintro ⟨v, hv, huniq⟩
      have hxv : x v = true := by rw [huniq v]; simp
      refine ⟨⟨⟨v, hxv⟩, ?_⟩, ?_⟩
      · rintro ⟨r1, r2, h12, hx1, hx2⟩
        rw [huniq r1] at hx1; rw [huniq r2] at hx2
        have e1 := of_decide_eq_true hx1; have e2 := of_decide_eq_true hx2
        subst e1; subst e2; omega
      · rintro ⟨q, hqt, hbad⟩
        split_ifs at hbad with hqk hel
        · rw [eA_T3.2.2.1 inp hinp_len st.w0 hw0, ev0 inp hinp_len] at hbad; cases hbad
        · rw [evalW_input N rTbl3Pre.1 inp hinp_len (by omega), ofFn_append_getD_left x y hqk] at hbad
          rw [huniq ⟨q, hqk⟩] at hbad
          have hqv : (⟨q, hqk⟩ : Fin k) = v := of_decide_eq_true hbad
          have helv : eligBool t k q = true := by
            have : q = v.val := congrArg Fin.val hqv
            rw [this, eligBool_eq_true_iff]; exact hv
          exact hel helv
        · rw [eA_T3.2.2.1 inp hinp_len st.w0 hw0, ev0 inp hinp_len] at hbad; cases hbad
  by_cases hEl : Eligible t k x
  · have hEl_t : evalW rElig.1 inp rElig.2 = true := hElig_eval.mpr hEl
    rw [hEl_t, Bool.true_and]
    rcases hEl with ⟨v, hv, huniq⟩
    have hx_eq : x = deltaFn v := funext huniq
    rcases hBits_sem v hv huniq with ⟨hnvs_ev, hsBit_ev, htBit_ev⟩
    have hm1_iff : evalW rM1.1 inp rM1.2 = true ↔ form1 t k v (candS t k v hv y) y := by
      rw [evM1 inp hinp_len, decide_eq_true_eq]
      have hsub : ∀ i ∈ candS t k v hv y, v.val.testBit i.val = false :=
        fun i hi => (Finset.mem_filter.mp hi).2.1
      constructor
      · intro hall
        refine ⟨hsub, fun r => ?_⟩
        have hq := hall r.val r.isLt
        have hlt1 := (list_getD_of_mem_all bTbl1 (i := r.val) (d := st.w0) (by omega)).1
        rw [evalW_input N rElig.1 inp hinp_len (by omega), ofFn_append_getD_right x y r.isLt,
          eTbl1_El.2.2.1 inp hinp_len _ hlt1,
          evTbl1 inp hinp_len r.val (lt_of_lt_of_le r.isLt hk2)] at hq
        rw [hq]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨i, hit, hb, hs⟩; exact ⟨⟨i, hit⟩, (hsBit_ev ⟨i, hit⟩).mp hs, hb⟩
        · rintro ⟨i, hi, hb⟩; exact ⟨i.val, i.isLt, hb, (hsBit_ev i).mpr hi⟩
      · rintro ⟨_, hform⟩ q hqk
        have hlt1 := (list_getD_of_mem_all bTbl1 (i := q) (d := st.w0) (by omega)).1
        rw [evalW_input N rElig.1 inp hinp_len (by omega), ofFn_append_getD_right x y hqk,
          eTbl1_El.2.2.1 inp hinp_len _ hlt1,
          evTbl1 inp hinp_len q (lt_of_lt_of_le hqk hk2), hform ⟨q, hqk⟩]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi, hb⟩; exact ⟨i.val, i.isLt, hb, (hsBit_ev i).mpr hi⟩
        · rintro ⟨i, hit, hb, hs⟩; exact ⟨⟨i, hit⟩, (hsBit_ev ⟨i, hit⟩).mp hs, hb⟩
    have hm2_iff : evalW rM2.1 inp rM2.2 = true ↔ form2 t k v (candT t k v hv y) y := by
      rw [evM2 inp hinp_len, decide_eq_true_eq]
      have hsub : ∀ i ∈ candT t k v hv y, v.val.testBit i.val = true :=
        fun i hi => (Finset.mem_filter.mp hi).2.1
      have htbl2_ev : ∀ r : Fin k, evalW rM1.1 inp (tbl2.getD r.val st.w0) =
          decide (∀ i ∈ candT t k v hv y, r.val.testBit i.val = true) := by
        intro r
        have hlt := (list_getD_of_mem_all bTbl2 (i := r.val) (d := st.w0) (by omega)).1
        rw [(eTbl2_El.trans eM1).2.2.1 inp hinp_len _ hlt,
          evTbl2 inp hinp_len r.val (lt_of_lt_of_le r.isLt hk2)]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · intro hall i hi
          by_contra hnt
          have hf := Bool.eq_false_of_not_eq_true hnt
          have hntb := hall i.val i.isLt hf
          have hlt_nt := (list_getD_of_mem_all bNTB (i := i.val) (d := st.w0) (by omega)).1
          rw [eA_TblZ.2.2.1 inp hinp_len _ hlt_nt] at hntb
          exact ((htBit_ev i).mp hntb) hi
        · intro hall i hit hrf
          have hlt_nt := (list_getD_of_mem_all bNTB (i := i) (d := st.w0) (by omega)).1
          rw [eA_TblZ.2.2.1 inp hinp_len _ hlt_nt, htBit_ev ⟨i, hit⟩]
          intro hiT
          have := hall ⟨i, hit⟩ hiT
          rw [hrf] at this; cases this
      constructor
      · intro hall
        refine ⟨hsub, fun r => ?_⟩
        have hq := hall r.val r.isLt
        rw [evalW_input N rM1.1 inp hinp_len (by omega), ofFn_append_getD_right x y r.isLt,
          htbl2_ev r] at hq
        exact hq
      · rintro ⟨_, hform⟩ q hqk
        rw [evalW_input N rM1.1 inp hinp_len (by omega), ofFn_append_getD_right x y hqk,
          htbl2_ev ⟨q, hqk⟩, hform ⟨q, hqk⟩]
    have hm3_iff : evalW rM3.1 inp rM3.2 = true ↔ form3 t k v (candT t k v hv y) y := by
      rw [evM3 inp hinp_len, decide_eq_true_eq]
      have hsub : ∀ i ∈ candT t k v hv y, v.val.testBit i.val = true :=
        fun i hi => (Finset.mem_filter.mp hi).2.1
      have htbl3_ev : ∀ r : Fin k, evalW rM2.1 inp (tbl3.getD r.val st.w0) =
          decide ((∀ i : Fin t, v.val.testBit i.val = false → r.val.testBit i.val = false) ∧
            (∀ i ∈ candT t k v hv y, r.val.testBit i.val = true)) := by
        intro r
        have hget3 : tbl3.getD r.val st.w0 = rTbl3Pre.2.getD r.val st.w0 :=
          list_getD_append_left rTbl3Pre.2 _ (by omega) st.w0
        rw [hget3]
        have hlt3 := (list_getD_of_mem_all bT3 (i := r.val) (d := st.w0) (by omega)).1
        have hltZ := (list_getD_of_mem_all bTblZ (i := r.val) (d := st.w0) (by omega)).1
        have hlt2 := (list_getD_of_mem_all bTbl2 (i := r.val) (d := st.w0) (by omega)).1
        rw [(eT3_El.trans eEl_M2).2.2.1 inp hinp_len _ hlt3, evT3 inp hinp_len r.val (by omega),
          evNTZ inp hinp_len r.val (by omega)]
        have htkZ_get : (tblZ.take k).getD r.val st.w0 = tblZ.getD r.val st.w0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt r.isLt]
        have htk2_get : (tbl2.take k).getD r.val st.w0 = tbl2.getD r.val st.w0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt r.isLt]
        rw [htkZ_get, htk2_get,
          eTbl2.2.2.1 inp hinp_len _ hltZ,
          eNTZ.2.2.1 inp hinp_len _ hlt2,
          evTblZ inp hinp_len r.val (lt_of_lt_of_le r.isLt hk2),
          evTbl2 inp hinp_len r.val (lt_of_lt_of_le r.isLt hk2)]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
        constructor
        · rintro ⟨hNoZ, hAll2⟩
          refine ⟨fun i hvi => ?_, fun i hiT => ?_⟩
          · by_contra hnt
            have hrt := Bool.eq_true_of_not_eq_false hnt
            apply hNoZ
            refine ⟨i.val, i.isLt, hrt, ?_⟩
            have hlt_nv := (list_getD_of_mem_all bNvs (i := i.val) (d := st.w0) (by omega)).1
            rw [eTbl1.2.2.1 inp hinp_len _ hlt_nv, hnvs_ev i, hvi]; rfl
          · by_contra hnt
            have hrf := Bool.eq_false_of_not_eq_true hnt
            have hntb := hAll2 i.val i.isLt hrf
            have hlt_nt := (list_getD_of_mem_all bNTB (i := i.val) (d := st.w0) (by omega)).1
            rw [eA_TblZ.2.2.1 inp hinp_len _ hlt_nt] at hntb
            exact ((htBit_ev i).mp hntb) hiT
        · rintro ⟨hZ, hT⟩
          refine ⟨?_, fun i hit hrf => ?_⟩
          · rintro ⟨i, hit, hrt, hnv⟩
            have hlt_nv := (list_getD_of_mem_all bNvs (i := i) (d := st.w0) (by omega)).1
            rw [eTbl1.2.2.1 inp hinp_len _ hlt_nv, hnvs_ev ⟨i, hit⟩] at hnv
            have hvi : v.val.testBit i = false := by
              cases hb : v.val.testBit i <;> simp [hb] at hnv ⊢
            have := hZ ⟨i, hit⟩ hvi
            rw [this] at hrt; cases hrt
          · have hlt_nt := (list_getD_of_mem_all bNTB (i := i) (d := st.w0) (by omega)).1
            rw [eA_TblZ.2.2.1 inp hinp_len _ hlt_nt, htBit_ev ⟨i, hit⟩]
            intro hiT
            have := hT ⟨i, hit⟩ hiT
            rw [hrf] at this; cases this
      constructor
      · intro hall
        refine ⟨hsub, fun r => ?_⟩
        have hq := hall r.val r.isLt
        rw [evalW_input N rM2.1 inp hinp_len (by omega), ofFn_append_getD_right x y r.isLt,
          htbl3_ev r] at hq
        exact hq
      · rintro ⟨_, hform⟩ q hqk
        rw [evalW_input N rM2.1 inp hinp_len (by omega), ofFn_append_getD_right x y hqk,
          htbl3_ev ⟨q, hqk⟩, hform ⟨q, hqk⟩]
    have hJoined_iff : Joined t k x y ↔ TightForm t k v y := by
      rw [hx_eq]
      exact ⟨joined_imp_tightForm ht hk2 hv, tightForm_imp_joined hk2 hv⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, hm1_iff, hm2_iff, hm3_iff, decide_eq_true_eq, or_assoc]
    rw [← tightForm_iff_cands hv y, ← hJoined_iff]
    exact ⟨fun h => ⟨⟨v, hv, huniq⟩, h⟩, fun h => h.2⟩
  · have hEl_f : evalW rElig.1 inp rElig.2 = false :=
      Bool.eq_false_of_not_eq_true (fun h => hEl (hElig_eval.mp h))
    rw [hEl_f, Bool.false_and]
    symm; exact @decide_eq_false _ (Classical.propDecidable _) (fun h => hEl h.1)

def buildRecognizer (t k : Nat) : Circuit :=
  buildStageB t k (buildStageA t k)

lemma buildRecognizer_spec {t k : Nat} (ht : 2 ≤ t) (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t) :
    let C := buildRecognizer t k
    Computes t k C ∧ C.size ≤ 128 * k ∧ C.depth (2 * k) ≤ 32 * (t + 1) :=
  buildStageB_spec ht hk1 hk2 (buildStageA t k) (buildStageA_spec ht hk2)

end PEqualNP.Outside.L_lib_1924_aux

theorem PEqualNP.Outside.L_lib_1924 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ t k : Nat, 2 ≤ t → 2^(t-1) < k → k ≤ 2^t →
  let name := Fin k → Bool
  let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false,true]
  let legal := fun (n : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack n C
  let joined := fun (x y : name) => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    legal (t+2) C ∧ C.size ≤ t ∧ ∃ a b : Fin (t+2+C.size), ∀ r,
      let w := C.wires (raw r)
      w.getD a.val false = x r ∧ w.getD b.val false = y r
  let eligible := fun (x : name) => ∃ v : Fin k,
    (∃ i : Fin t, v.val.testBit i.val = false) ∧
    (∀ i : Fin t, Nat.xor v.val (2^i.val) < k) ∧ ∀ j, x j = decide (j = v)
  let computes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    legal (2*k) C ∧ ∀ x y : name,
      C.eval (List.ofFn x ++ List.ofFn y) = decide (eligible x ∧ joined x y)
  (∃ C, computes C ∧ C.size ≤ 128*k ∧ C.depth (2*k) ≤ 32*(t+1)) ∧
    ∀ C, computes C → 2*k ≤ C.size+1 ∧ 2*k ≤ 2^(C.depth (2*k)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro t k ht hk1 hk2
  have hElig_iff : ∀ x : Fin k → Bool,
      (∃ v : Fin k, (∃ i : Fin t, v.val.testBit i.val = false) ∧
        (∀ i : Fin t, Nat.xor v.val (2 ^ i.val) < k) ∧ ∀ j, x j = decide (j = v)) ↔
      PEqualNP.Outside.L_lib_1924_aux.Eligible t k x := by
    intro x
    constructor
    · rintro ⟨v, h1, h2, h3⟩
      refine ⟨v, ⟨h1, h2⟩, fun j => ?_⟩
      rw [h3 j]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    · rintro ⟨v, ⟨h1, h2⟩, h3⟩
      refine ⟨v, h1, h2, fun j => ?_⟩
      rw [h3 j]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  have hComp_iff : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      ((PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * k) C) ∧
        ∀ x y : Fin k → Bool,
          C.eval (List.ofFn x ++ List.ofFn y) =
            decide ((∃ v : Fin k, (∃ i : Fin t, v.val.testBit i.val = false) ∧
              (∀ i : Fin t, Nat.xor v.val (2 ^ i.val) < k) ∧ ∀ j, x j = decide (j = v)) ∧
              PEqualNP.Outside.L_lib_1924_aux.Joined t k x y)) ↔
      PEqualNP.Outside.L_lib_1924_aux.Computes t k C := by
    intro C
    constructor
    · rintro ⟨hLeg, hEv⟩
      refine ⟨hLeg, fun x y => ?_⟩
      rw [hEv x y]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, hElig_iff]
    · rintro ⟨hLeg, hEv⟩
      refine ⟨hLeg, fun x y => ?_⟩
      rw [hEv x y]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, hElig_iff]
  constructor
  · rcases PEqualNP.Outside.L_lib_1924_aux.buildRecognizer_spec ht hk1 hk2 with ⟨hComp, hSize, hDepth⟩
    refine ⟨PEqualNP.Outside.L_lib_1924_aux.buildRecognizer t k, (hComp_iff _).mpr hComp, hSize, hDepth⟩
  · intro C hComp
    exact PEqualNP.Outside.L_lib_1924_aux.computes_lower_bounds ht hk1 hk2 ((hComp_iff C).mp hComp)
