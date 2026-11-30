import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93712_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev Word := BitVec 9
abbrev Point := Fin 3

def bit (w : Word) (u v : Point) : Bool := w.getLsbD (3 * u.val + v.val)

def oldProfile (w : Word) : Bool :=
  [0, 1, 2].all (fun v : Point =>
    (! bit w 2 v || bit w 0 v) && (! bit w 2 v || bit w 1 v)) &&
  [0, 1, 2].all (fun u : Point =>
    (! bit w u 2 || bit w u 0) && (! bit w u 2 || bit w u 1))

def baseStock : List Word := [0, 511, 7, 504, 73, 438]

def stageStock : List Word :=
  (448 :: 292 :: ((List.range 512).map (BitVec.ofNat 9)).filter oldProfile)

def joins (a b : Word) : List Word := [a &&& b, a ||| b]

def pairValues (as bs : List Word) : List Word :=
  (as.flatMap fun a => bs.flatMap (joins a)).eraseDups

def layerOne (B : List Word) : List Word := B ++ pairValues B B

def layerTwo (B : List Word) : List Word := layerOne B ++ pairValues (layerOne B) B

theorem old_mem {w : Word} (h : oldProfile w = true) : w ∈ stageStock := by
  apply List.mem_cons_of_mem
  apply List.mem_cons_of_mem
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨w.toNat, List.mem_range.mpr w.isLt, by simp⟩, h⟩

theorem inPair {a b : Word} {as bs : List Word} (ha : a ∈ as) (hb : b ∈ bs) :
    a &&& b ∈ pairValues as bs ∧ a ||| b ∈ pairValues as bs := by
  simp only [pairValues, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨⟨a, ha, b, hb, by simp [joins]⟩, ⟨a, ha, b, hb, by simp [joins]⟩⟩

def result (op : Bool) (a b : Word) := if op then a ||| b else a &&& b

theorem result_mem {a b : Word} {as bs : List Word} (ha : a ∈ as) (hb : b ∈ bs)
    (op : Bool) : result op a b ∈ pairValues as bs := by
  cases op
  · exact (inPair ha hb).1
  · exact (inPair ha hb).2

theorem result_comm (op : Bool) (a b : Word) : result op a b = result op b a := by
  cases op <;> simp [result, BitVec.and_comm, BitVec.or_comm]

theorem result_self (op : Bool) (a : Word) : result op a a = a := by
  cases op <;> simp [result]

inductive Forward (B : List Word) : ℕ → List Word → Prop
  | zero : Forward B 0 B
  | next {k S a b} (p : Forward B k S) (ha : a ∈ S) (hb : b ∈ S) (op : Bool) :
      Forward B (k+1) (result op a b :: S)

theorem Forward.base {B k S} (f : Forward B k S) : ∀ w ∈ B, w ∈ S := by
  induction f with
  | zero => exact fun _ h => h
  | next _ _ _ _ ih => exact fun w h => List.mem_cons_of_mem _ (ih w h)

theorem bounded {B k S} (f : Forward B k S) (bnd : k ≤ 2) {w : Word}
    (hw : w ∈ S) : w ∈ layerTwo B := by
  have fromBase {x} (h : x ∈ B) : x ∈ layerOne B := List.mem_append_left _ h
  have layerIn {x} (h : x ∈ layerOne B) : x ∈ layerTwo B := List.mem_append_left _ h
  have fromPair {x y} (hx : x ∈ B) (hy : y ∈ B) (op : Bool) :
      result op x y ∈ layerOne B := List.mem_append_right _ (result_mem hx hy op)
  cases f with
  | zero => exact layerIn (fromBase hw)
  | next first ha hb op =>
    cases first with
    | zero =>
      rcases List.mem_cons.mp hw with rfl | h
      · exact layerIn (fromPair ha hb op)
      · exact layerIn (fromBase h)
    | next prior hp hq op' =>
      cases prior with
      | next => omega
      | zero =>
        have firstVal := fromPair hp hq op'
        rcases List.mem_cons.mp hw with rfl | hrest
        · rcases List.mem_cons.mp ha with rfl | ah <;> rcases List.mem_cons.mp hb with rfl | bh
          · rw [result_self]; exact layerIn firstVal
          · exact List.mem_append_right _ (result_mem firstVal bh op)
          · rw [result_comm]; exact List.mem_append_right _ (result_mem firstVal ah op)
          · exact layerIn (fromPair ah bh op)
        · rcases List.mem_cons.mp hrest with rfl | h
          · exact layerIn firstVal
          · exact layerIn (fromBase h)


def makeWord (f : Point → Point → Bool) : Word :=
  BitVec.ofBoolListLE [f 0 0, f 0 1, f 0 2, f 1 0, f 1 1, f 1 2, f 2 0, f 2 1, f 2 2]

@[simp] theorem bit_makeWord (f : Point → Point → Bool) (u v : Point) :
    bit (makeWord f) u v = f u v := by
  simp only [bit, makeWord, BitVec.getLsbD_ofBoolListLE]
  fin_cases u <;> fin_cases v <;> rfl

theorem word_ext {a b : Word} (h : ∀ u v, bit a u v = bit b u v) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> first
  | exact h 0 0
  | exact h 0 1
  | exact h 0 2
  | exact h 1 0
  | exact h 1 1
  | exact h 1 2
  | exact h 2 0
  | exact h 2 1
  | exact h 2 2

theorem bit_result (op : Bool) (a b : Word) (u v : Point) :
    bit (result op a b) u v = (if op then bit a u v || bit b u v else bit a u v && bit b u v) := by
  cases op <;> simp [result, bit]

def wires (gs : List Gate) (x : List Bool) : List Bool :=
  (⟨gs, 0⟩ : Circuit).wires x

def newWire (g : Gate) (x : List Bool) := g.op.eval (g.inputs.map fun i => x.getD i false)

theorem wires_fold (gs : List Gate) (x : List Bool) :
    wires gs x = gs.foldl (fun ws g => ws ++ [newWire g ws]) x := rfl

theorem wires_append (a b : List Gate) (x : List Bool) :
    wires (a ++ b) x = wires b (wires a x) := by
  simp [wires_fold, List.foldl_append]

theorem wires_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wires (gs ++ [g]) x = wires gs x ++ [newWire g (wires gs x)] := by
  rw [wires_append]
  rfl

theorem wires_length (gs : List Gate) (x : List Bool) :
    (wires gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires_fold]
  | append_singleton gs g ih => simp [wires_snoc, ih, Nat.add_assoc]

theorem wires_preserve (a : List Gate) (x : List Bool) (w : Nat) (h : w < x.length) :
    (wires a x).getD w false = x.getD w false := by
  induction a using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length]; omega), ih]

theorem missing (C : Circuit) (x : List Bool) {w : Nat} (h : x.length + C.gates.length ≤ w) :
    (C.wires x).getD w false = false := by
  change (wires C.gates x).getD w false = false
  exact List.getD_eq_default _ _ (by rw [wires_length]; omega)

theorem raw (C : Circuit) (x : List Bool) {w : Nat} (h : w < x.length) :
    (C.wires x).getD w false = x.getD w false := wires_preserve C.gates x w h

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem at_gate (C : Circuit) (x : List Bool) {w : Nat} (h : x.length ≤ w)
    {g : Gate} (gget : C.gates[w - x.length]? = some g) :
    (C.wires x).getD w false =
      g.op.eval (g.inputs.map fun i => if i < w then (C.wires x).getD i false else false) := by
  let j := w - x.length
  have hw : w = x.length + j := by dsimp [j]; omega
  have hj : j < C.gates.length := by
    by_contra hn
    rw [List.getElem?_eq_none (by omega : C.gates.length ≤ j)] at gget
    contradiction
  have wg : C.gates[j] = g := by
    rw [List.getElem?_eq_getElem hj] at gget
    exact Option.some.inj gget
  let pre := C.gates.take j
  have hpre : (wires pre x).length = w := by
    rw [wires_length, List.length_take]; omega
  let cut := C.gates.take (j+1)
  have hcut : cut = pre ++ [g] := by
    dsimp [cut, pre]
    rw [List.take_succ_eq_append_getElem hj, wg]
  have hfull : ∀ i ≤ w, (C.wires x).getD i false = (wires cut x).getD i false := by
    intro i hi
    change (wires C.gates x).getD i false = _
    rw [← List.take_append_drop (j+1) C.gates, wires_append]
    apply wires_preserve
    change i < (wires cut x).length
    rw [hcut, wires_snoc]
    simp [hpre]
    omega
  rw [hfull w le_rfl, hcut, wires_snoc, getD_snoc, if_pos hpre.symm]
  unfold newWire
  apply congrArg g.op.eval
  apply List.map_congr_left
  intro i _
  by_cases hi : i < w
  · rw [hfull i hi.le, hcut, wires_snoc, if_pos hi, List.getD_append _ _ _ _ (by omega)]
  · rw [if_neg (by omega), List.getD_eq_default _ _ (by omega)]

def Closed (C : Circuit) (m : Nat) (T : Set Nat) : Prop :=
  ∀ w ∈ T, m ≤ w → ∀ g ∈ C.gates[w-m]?, ∀ i ∈ g.inputs, i < w → i ∈ T

theorem gate_mono {g : Gate} (op : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : ℕ → Bool) (h : ∀ i ∈ g.inputs, x i = true → y i = true) :
    g.op.eval (g.inputs.map x) = true → g.op.eval (g.inputs.map y) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op
  rcases op with op | op <;> rw [op]
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id]
    exact fun ax i hi => h i hi (ax i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id]
    rintro ⟨i, hi, hv⟩
    exact ⟨i, hi, h i hi hv⟩

theorem cone_mono (C : Circuit) (mono : Monotone2 C) (x y : List Bool)
    {m : Nat} (hx : x.length = m) (hy : y.length = m) {T : Set Nat}
    (closed : Closed C m T)
    (inputs : ∀ i ∈ T, i < m → x.getD i false = true → y.getD i false = true) :
    ∀ w ∈ T, (C.wires x).getD w false = true → (C.wires y).getD w false = true := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro inT ht
    by_cases hw : w < m
    · rw [raw C y (by omega)]
      rw [raw C x (by omega)] at ht
      exact inputs w inT hw ht
    · cases hh : C.gates[w-m]? with
      | none =>
        have absent := List.getElem?_eq_none_iff.mp hh
        rw [missing C x (by omega)] at ht
        contradiction
      | some g =>
        obtain op := (mono g (List.mem_of_getElem? hh)).1
        have xs := at_gate C x (by omega : x.length ≤ w) (by rwa [hx])
        have ys := at_gate C y (by omega : y.length ≤ w) (by rwa [hy])
        rw [xs] at ht
        rw [ys]
        refine gate_mono op _ _ ?_ ht
        intro i ig
        by_cases hi : i < w
        · rw [if_pos hi, if_pos hi]
          exact ih i hi (closed w inT (by omega) g (by simp [hh]) i ig hi)
        · simp [hi]

@[simp] theorem zero_bit (u v : Point) : bit 0 u v = false := by simp [bit]

@[simp] theorem full_bit (u v : Point) : bit 511 u v = true := by
  fin_cases u <;> fin_cases v <;> decide

def profile (C : Circuit) (X : Point → Point → List Bool) (w : Nat) : Word :=
  makeWord fun u v => (C.wires (X u v)).getD w false

def gateProfile (g : Gate) (f : Nat → Word) : Word :=
  match g.op, g.inputs with
  | .and, [] => 511
  | .or, [] => 0
  | .and, [i] | .or, [i] => f i
  | .and, i :: j :: _ => result false (f i) (f j)
  | .or, i :: j :: _ => result true (f i) (f j)
  | _, _ => 0

theorem gateProfile_bit (g : Gate) (op : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (arity : g.inputs.length ≤ 2) (f : Nat → Word) (u v : Point) :
    bit (gateProfile g f) u v = g.op.eval (g.inputs.map fun i => bit (f i) u v) := by
  obtain ⟨gp, args⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op
  rcases op with rfl | rfl
  · match args, arity with
    | [], _ => exact full_bit u v
    | [i], _ => simp [GateOp.eval, gateProfile]
    | [i,j], _ => simp [GateOp.eval, gateProfile, bit_result]
  · match args, arity with
    | [], _ => exact zero_bit u v
    | [i], _ => simp [GateOp.eval, gateProfile]
    | [i,j], _ => simp [GateOp.eval, gateProfile, bit_result]

theorem profile_gate (C : Circuit) (mono : Monotone2 C)
    (X : Point → Point → List Bool) {m w : Nat} (lengths : ∀ u v, (X u v).length = m)
    (ge : m ≤ w) {g : Gate} (h : C.gates[w-m]? = some g) :
    profile C X w = gateProfile g (fun j => if j < w then profile C X j else 0) := by
  apply word_ext
  intro u v
  have ok := mono g (List.mem_of_getElem? h)
  rw [gateProfile_bit g ok.1 ok.2, profile, bit_makeWord]
  rw [at_gate C (X u v) (by simpa [lengths] using ge) (by simpa [lengths] using h)]
  apply congrArg g.op.eval
  apply List.map_congr_left
  intro i _
  split_ifs
  · simp [profile]
  · exact (zero_bit u v).symm

theorem extend {B d S} (p : Forward B d S) (z : 0 ∈ B) (o : 511 ∈ B)
    (g : Gate) (op : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (arity : g.inputs.length ≤ 2) (f : Nat → Word) (argsIn : ∀ i ∈ g.inputs, f i ∈ S) :
    ∃ e ≤ d+1, ∃ U, Forward B e U ∧ (∀ w ∈ S, w ∈ U) ∧ gateProfile g f ∈ U := by
  obtain ⟨gp, args⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op
  rcases op with rfl | rfl
  · match args, arity with
    | [], _ => exact ⟨d, by omega, S, p, fun _ h => h, p.base _ o⟩
    | [i], _ => exact ⟨d, by omega, S, p, fun _ h => h, argsIn i (by simp)⟩
    | [i,j], _ =>
      exact ⟨d+1, le_rfl, _, .next p (argsIn i (by simp)) (argsIn j (by simp)) false,
        fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self⟩
  · match args, arity with
    | [], _ => exact ⟨d, by omega, S, p, fun _ h => h, p.base _ z⟩
    | [i], _ => exact ⟨d, by omega, S, p, fun _ h => h, argsIn i (by simp)⟩
    | [i,j], _ =>
      exact ⟨d+1, le_rfl, _, .next p (argsIn i (by simp)) (argsIn j (by simp)) true,
        fun _ h => List.mem_cons_of_mem _ h, List.mem_cons_self⟩

noncomputable def paid (m j : Nat) (T Old : Set Nat) : Finset Nat := by
  classical
  exact (Finset.Ico m (m+j)).filter (fun w => w ∈ T ∧ w ∉ Old)

@[simp] theorem paid_mem {m j w : Nat} {T Old : Set Nat} :
    w ∈ paid m j T Old ↔ m ≤ w ∧ w < m+j ∧ w ∈ T ∧ w ∉ Old := by
  classical
  simp [paid, and_assoc]

theorem paid_keep (m j : Nat) (T Old : Set Nat) (h : m+j ∈ T ∧ m+j ∉ Old) :
    paid m (j+1) T Old = insert (m+j) (paid m j T Old) := by
  ext w
  simp only [paid_mem, Finset.mem_insert]
  by_cases e : w = m+j
  · subst w; simp [h]
  · constructor <;> intro g
    · refine Or.inr ⟨g.1, by omega, g.2.2⟩
    · obtain h' | h' := g
      · contradiction
      · exact ⟨h'.1, by omega, h'.2.2⟩

theorem paid_skip (m j : Nat) (T Old : Set Nat) (h : ¬(m+j ∈ T ∧ m+j ∉ Old)) :
    paid m (j+1) T Old = paid m j T Old := by
  ext w
  simp only [paid_mem]
  constructor <;> intro g
  · refine ⟨g.1, ?_, g.2.2⟩
    by_contra no
    have e : w = m+j := by omega
    exact h (e ▸ g.2.2)
  · exact ⟨g.1, by omega, g.2.2⟩

theorem prefix_forward (C : Circuit) (mono : Monotone2 C)
    (X : Point → Point → List Bool) {m : Nat} (lengths : ∀ u v, (X u v).length = m)
    {T Old : Set Nat} (closed : Closed C m T) (B : List Word)
    (z : 0 ∈ B) (o : 511 ∈ B)
    (available : ∀ w ∈ T, (w < m ∨ w ∈ Old) → profile C X w ∈ B)
    (j : Nat) (h : j ≤ C.gates.length) :
    ∃ d ≤ (paid m j T Old).card, ∃ S, Forward B d S ∧
      ∀ w ∈ T, w < m+j → profile C X w ∈ S := by
  induction j with
  | zero =>
    exact ⟨0, Nat.zero_le _, B, .zero, fun w wt hw => available w wt (.inl (by omega))⟩
  | succ j ih =>
    obtain ⟨d, dsmall, S, forward, prev⟩ := ih (by omega)
    by_cases new : m+j ∈ T ∧ m+j ∉ Old
    · let g := C.gates[j]'(by omega)
      have matchG : C.gates[m+j-m]? = some g := by
        rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by omega)]
      have gm := mono g (List.getElem_mem (by omega))
      let f := fun i => if i < m+j then profile C X i else 0
      have fg : ∀ i ∈ g.inputs, f i ∈ S := by
        intro i ig
        change (if i < m+j then profile C X i else 0) ∈ S
        by_cases before : i < m+j
        · rw [if_pos before]
          exact prev i (closed _ new.1 (by omega) g (by rw [matchG]; simp) i ig before) before
        · rw [if_neg before]
          exact forward.base _ z
      obtain ⟨e, ele, U, next, lift, here⟩ := extend forward z o g gm.1 gm.2 f fg
      refine ⟨e, ?_, U, next, ?_⟩
      · rw [paid_keep _ _ _ _ new, Finset.card_insert_of_notMem (by simp)]
        omega
      · intro w wt hw
        by_cases earlier : w < m+j
        · exact lift _ (prev w wt earlier)
        · have e : w = m+j := by omega
          subst w
          rwa [profile_gate C mono X lengths (by omega) matchG]
    · refine ⟨d, by rwa [paid_skip _ _ _ _ new], S, forward, ?_⟩
      intro w wt hw
      by_cases earlier : w < m+j
      · exact prev _ wt earlier
      · have later : w = m+j := by omega
        have old : w ∈ Old := by
          by_contra n
          exact new (later ▸ (And.intro wt n))
        exact forward.base _ (available _ wt (.inr old))

theorem count_three (C : Circuit) (mono : Monotone2 C)
    (X : Point → Point → List Bool) {m : Nat} (lengths : ∀ u v, (X u v).length = m)
    {T Old : Set Nat} (closed : Closed C m T) (B : List Word)
    (z : 0 ∈ B) (o : 511 ∈ B)
    (available : ∀ w ∈ T, (w < m ∨ w ∈ Old) → profile C X w ∈ B)
    (noTwo : (78 : Word) ∉ layerTwo B) {w : Nat} (wt : w ∈ T)
    (hit : profile C X w = 78) :
    3 ≤ (paid m C.gates.length T Old).card := by
  have hw : w < m+C.gates.length := by
    by_contra hn
    have allZero : profile C X w = 0 := by
      apply word_ext; intro u v
      rw [profile, bit_makeWord, zero_bit, missing C (X u v) (by rw [lengths]; omega)]
    simp [allZero] at hit
  obtain ⟨d, hd, S, fp, good⟩ := prefix_forward C mono X lengths closed B z o available
    C.gates.length le_rfl
  by_contra hn
  have mem := good w wt hw
  rw [hit] at mem
  exact noTwo (bounded fp (by omega) mem)


def RawAllowed (s k w : Nat) : Prop := w < k ∨ (s ≤ w ∧ w < s+k)

theorem raw_ofn {s : Nat} (u v : Fin s) (w : Nat) :
    (oneEach u v).getD w false = decide (w = u.val ∨ w = s+v.val) := by
  have len : (oneEach u v).length = s+s := by simp [oneEach]
  by_cases h : w < s+s
  · rw [List.getD_eq_getElem _ _ (by rwa [len])]
    unfold oneEach
    by_cases lt : w < s
    · rw [List.getElem_append_left (by simpa using lt)]
      simp only [List.getElem_ofFn, Fin.ext_iff, decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, decide_eq_decide]
      omega
  · rw [List.getD_eq_default _ _ (by rw [len]; omega)]
    symm
    exact decide_eq_false (by omega)

def sample {s k : Nat} (lower : 2 ≤ k) (upper : k ≤ s) (i : Point) : Fin s :=
  ⟨if i = 2 then k-1 else i.val, by
    split_ifs with h
    · omega
    · have iv := i.isLt
      have ine : i.val ≠ 2 := fun eq => h (Fin.ext eq)
      omega⟩

theorem sample_below {s k : Nat} (lower : 2 ≤ k) (upper : k ≤ s) (i : Point) :
    (sample lower upper i).val < k := by
  simp only [sample]
  split_ifs with h
  · omega
  · have iv := i.isLt
    have ine : i.val ≠ 2 := fun eq => h (Fin.ext eq)
    omega

theorem sample_zero {s k : Nat} (lower : 2 ≤ k) (upper : k ≤ s) (i : Point) :
    (sample lower upper i).val = 0 ↔ i = 0 := by
  fin_cases i <;> simp [sample] <;> omega

theorem sample_fresh {s k : Nat} (lower : 3 ≤ k) (upper : k ≤ s) (i : Point) :
    (sample (by omega : 2 ≤ k) upper i).val = k-1 ↔ i = 2 := by
  fin_cases i <;> simp [sample] <;> omega

def samples {s k : Nat} (lower : 2 ≤ k) (upper : k ≤ s) (u v : Point) : List Bool :=
  oneEach (sample lower upper u) (sample lower upper v)

theorem samples_length {s k : Nat} (lower : 2 ≤ k) (upper : k ≤ s) (u v : Point) :
    (samples lower upper u v).length = s+s := by
  simp [samples, oneEach]

theorem sample_hit (C : Circuit) {s k : Nat} (lower : 2 ≤ k) (upper : k ≤ s)
    (w : Nat)
    (success : ∀ u v : Fin s, u.val < k → v.val < k →
      (C.wires (oneEach u v)).getD w false = xor (decide (u.val = 0)) (decide (v.val = 0))) :
    profile C (samples lower upper) w = 78 := by
  apply word_ext
  intro u v
  simp only [profile, bit_makeWord, samples, success _ _ (sample_below lower upper u)
    (sample_below lower upper v), sample_zero]
  fin_cases u <;> fin_cases v <;> decide

theorem raw_sample (C : Circuit) {s k : Nat} (lower : 2 ≤ k) (upper : k ≤ s)
    (w : Nat) (bound : w < s+s) (u v : Point) :
    bit (profile C (samples lower upper) w) u v =
      decide (w = (sample lower upper u).val ∨ w = s + (sample lower upper v).val) := by
  rw [profile, bit_makeWord, raw C _ (by rwa [samples_length])]
  exact raw_ofn _ _ w

theorem base_raw (C : Circuit) {s : Nat} (hs : 2 ≤ s) {w : Nat}
    (allow : RawAllowed s 2 w) : profile C (samples (by decide : 2 ≤ 2) hs) w ∈ baseStock := by
  have bnd : w < s+s := by rcases allow with a | a <;> omega
  have casesW : w = 0 ∨ w = 1 ∨ w = s ∨ w = s+1 := by
    rcases allow with a | a <;> omega
  have h : ∀ u v : Point,
      bit (profile C (samples (by decide : 2 ≤ 2) hs) w) u v =
        decide (w = (sample (by decide : 2 ≤ 2) hs u).val ∨ w = s+(sample (by decide : 2 ≤ 2) hs v).val) :=
    raw_sample C (by decide) hs w bnd
  rcases casesW with rfl | rfl | heq | heq
  · have same : profile C (samples (by decide : 2 ≤ 2) hs) 0 = 7 := by
      apply word_ext; intro u v
      rw [h]
      fin_cases u <;> fin_cases v <;> simp [sample, bit] <;> omega
    simp [same, baseStock]
  · have same : profile C (samples (by decide : 2 ≤ 2) hs) 1 = 504 := by
      apply word_ext; intro u v
      rw [h]
      fin_cases u <;> fin_cases v <;> simp [sample, bit] <;> omega
    simp [same, baseStock]
  · subst w
    have same : profile C (samples (by decide : 2 ≤ 2) hs) s = 73 := by
      apply word_ext; intro u v
      rw [h]
      fin_cases u <;> fin_cases v <;> simp [sample, bit] <;> omega
    simp [same, baseStock]
  · subst w
    have same : profile C (samples (by decide : 2 ≤ 2) hs) (s+1) = 438 := by
      apply word_ext; intro u v
      rw [h]
      fin_cases u <;> fin_cases v <;> simp [sample, bit] <;> omega
    simp [same, baseStock]


def Scope (C : Circuit) (s k : Nat) (T : Set Nat) : Prop :=
  Closed C (s+s) T ∧ ∀ w ∈ T, w < s+s → RawAllowed s k w

theorem old_in_bank (C : Circuit) (mono : Monotone2 C)
    {s k : Nat} (lower : 3 ≤ k) (upper : k ≤ s) {Old : Set Nat}
    (scope : Scope C s (k-1) Old) {w : Nat} (hw : w ∈ Old) :
    profile C (samples (by omega : 2 ≤ k) upper) w ∈ stageStock := by
  let X := samples (by omega : 2 ≤ k) upper
  have len : ∀ u v, (X u v).length = s+s := samples_length _ _
  have newVal : (sample (by omega : 2 ≤ k) upper 2).val = k-1 := by simp [sample]
  have row_inc : ∀ j v : Point, bit (profile C X w) 2 v = true →
      bit (profile C X w) j v = true := by
    intro j v
    simp only [profile, bit_makeWord]
    refine cone_mono C mono _ _ (len _ _) (len _ _) scope.1 ?_ w hw
    intro a ha agt
    change (oneEach (sample (by omega : 2 ≤ k) upper 2) (sample (by omega : 2 ≤ k) upper v)).getD a false = true → _
    simp only [X, samples, raw_ofn, decide_eq_true_eq, newVal]
    have ok := scope.2 a ha agt
    rintro (rfl | equal)
    · rcases ok with z | z <;> omega
    · exact Or.inr equal
  have col_inc : ∀ u j : Point, bit (profile C X w) u 2 = true →
      bit (profile C X w) u j = true := by
    intro u j
    simp only [profile, bit_makeWord]
    refine cone_mono C mono _ _ (len _ _) (len _ _) scope.1 ?_ w hw
    intro a ha agt
    simp only [X, samples, raw_ofn, decide_eq_true_eq, newVal]
    have ok := scope.2 a ha agt
    rintro (equal | equal)
    · exact Or.inl equal
    · rcases ok with z | z <;> omega
  apply old_mem
  simp only [oldProfile, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  constructor
  · intro v _
    by_cases h : bit (profile C X w) 2 v = true
    · exact ⟨Or.inr (row_inc 0 v h), Or.inr (row_inc 1 v h)⟩
    · have e := Bool.eq_false_iff.mpr h
      refine ⟨Or.inl ?_, Or.inl ?_⟩ <;> change (!bit (profile C X w) _ _) = true <;> rw [e] <;> rfl
  · intro u _
    by_cases h : bit (profile C X w) u 2 = true
    · exact ⟨Or.inr (col_inc u 0 h), Or.inr (col_inc u 1 h)⟩
    · have e := Bool.eq_false_iff.mpr h
      refine ⟨Or.inl ?_, Or.inl ?_⟩ <;> change (!bit (profile C X w) _ _) = true <;> rw [e] <;> rfl

theorem stage_raw (C : Circuit) (mono : Monotone2 C)
    {s k : Nat} (lower : 3 ≤ k) (upper : k ≤ s) {w : Nat} (bound : w < s+s)
    (hw : RawAllowed s k w) : profile C (samples (by omega : 2 ≤ k) upper) w ∈ stageStock := by
  have caseW : w = k-1 ∨ w = s+(k-1) ∨ RawAllowed s (k-1) w := by
    rcases hw with q | q
    · by_cases h : w = k-1
      · exact .inl h
      · exact .inr (.inr (.inl (by omega)))
    · by_cases h : w = s+(k-1)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr ⟨q.1, by omega⟩))
  rcases caseW with heq | heq | old
  · subst w
    have sig : profile C (samples (by omega : 2 ≤ k) upper) (k-1) = 448 := by
      apply word_ext; intro u v
      rw [raw_sample C _ upper _ bound]
      have no : k-1 ≠ s+(sample (by omega : 2 ≤ k) upper v).val := by omega
      simp only [no, or_false, eq_comm (a := k-1), sample_fresh lower upper]
      fin_cases u <;> fin_cases v <;> decide
    simp [stageStock, sig]
  · subst w
    have sig : profile C (samples (by omega : 2 ≤ k) upper) (s+(k-1)) = 292 := by
      apply word_ext; intro u v
      rw [raw_sample C _ upper _ bound]
      have no : s+(k-1) ≠ (sample (by omega : 2 ≤ k) upper u).val := by
        have := (sample (by omega : 2 ≤ k) upper u).isLt
        omega
      simp only [no, false_or, Nat.add_left_cancel_iff, eq_comm (a := k-1), sample_fresh lower upper]
      fin_cases u <;> fin_cases v <;> decide
    simp [stageStock, sig]
  · refine old_in_bank C mono lower upper (Old := {w}) ?_ (by simp)
    constructor
    · intro a ha hin
      simp only [Set.mem_singleton_iff] at ha
      omega
    · intro a ha _
      simp only [Set.mem_singleton_iff] at ha
      simpa [ha] using old

theorem stage_zero : (0 : Word) ∈ stageStock := old_mem (by decide)
theorem stage_full : (511 : Word) ∈ stageStock := old_mem (by decide)


theorem paid_empty_union (m j : Nat) (A B : Set Nat) :
    paid m j (A ∪ B) ∅ = paid m j A ∅ ∪ paid m j B A := by
  classical
  ext w
  simp only [paid_mem, Set.mem_union, Set.mem_empty_iff_false, not_false_eq_true,
    and_true, Finset.mem_union]
  tauto

theorem paid_disjoint (m j : Nat) (A B : Set Nat) :
    Disjoint (paid m j A ∅) (paid m j B A) := by
  apply Finset.disjoint_left.mpr
  intro w a b
  exact (paid_mem.mp b).2.2.2 (paid_mem.mp a).2.2.1

theorem scope_union {C : Circuit} {s k : Nat} {A B : Set Nat}
    (a : Scope C s k A) (b : Scope C s k B) : Scope C s k (A ∪ B) := by
  constructor
  · intro w hw after g hg i gi before
    rcases hw with hw | hw
    · exact .inl (a.1 w hw after g hg i gi before)
    · exact .inr (b.1 w hw after g hg i gi before)
  · intro w hw before
    rcases hw with hw | hw
    · exact a.2 w hw before
    · exact b.2 w hw before

theorem weaken_scope {C : Circuit} {s k l : Nat} {T : Set Nat}
    (le : k ≤ l) (sc : Scope C s k T) : Scope C s l T := by
  refine ⟨sc.1, ?_⟩
  intro w wt wl
  rcases sc.2 w wt wl with left | right
  · exact .inl (by omega)
  · exact .inr ⟨right.1, by omega⟩

def Duty (C : Circuit) (o : Nat → Nat) (s k : Nat) :=
  ∃ T : Set Nat, o k ∈ T ∧ Scope C s k T ∧
    ∀ u v : Fin s, u.val < k → v.val < k →
      (C.wires (oneEach u v)).getD (o k) false = xor (decide (u.val = 0)) (decide (v.val = 0))

theorem tally (C : Circuit) (o : Nat → Nat) (s : Nat) (mono : Monotone2 C)
    (duties : ∀ k, 2 ≤ k → k ≤ s → Duty C o s k)
    (base_cert : (78 : Word) ∉ layerTwo baseStock)
    (stage_cert : (78 : Word) ∉ layerTwo stageStock)
    (k : Nat) (ks : k+2 ≤ s) :
    ∃ T : Set Nat, Scope C s (k+2) T ∧
      3*(k+1) ≤ (paid (s+s) C.gates.length T ∅).card := by
  classical
  induction k with
  | zero =>
    obtain ⟨T, out, scope, fits⟩ := duties 2 (by omega) (by omega)
    refine ⟨T, scope, ?_⟩
    have ks' : 2 ≤ s := by omega
    apply count_three C mono (samples (by decide : 2 ≤ 2) ks') (samples_length _ _)
      scope.1 baseStock (by simp [baseStock]) (by simp [baseStock]) ?_ base_cert out
      (sample_hit C (by decide) ks' _ fits)
    intro w wt why
    rcases why with raw | old
    · exact base_raw C ks' (scope.2 w wt raw)
    · exact old.elim
  | succ k ih =>
    obtain ⟨A, scA, sizeA⟩ := ih (by omega)
    let n := k+3
    have n3 : 3 ≤ n := by dsimp [n]; omega
    have ns : n ≤ s := by dsimp [n]; omega
    obtain ⟨B, out, scB, fits⟩ := duties n (by omega) ns
    have scOld : Scope C s (n-1) A := by
      have e : n-1 = k+2 := rfl
      rwa [e]
    have sizeB : 3 ≤ (paid (s+s) C.gates.length B A).card := by
      apply count_three C mono (samples (by omega : 2 ≤ n) ns) (samples_length _ _)
        scB.1 stageStock stage_zero stage_full ?_ stage_cert out
        (sample_hit C (by omega) ns _ fits)
      intro w wt why
      rcases why with raw | old
      · exact stage_raw C mono n3 ns raw (scB.2 w wt raw)
      · exact old_in_bank C mono n3 ns scOld old
    refine ⟨A ∪ B, scope_union (weaken_scope (by omega) scA) scB, ?_⟩
    rw [paid_empty_union, Finset.card_union_of_disjoint (paid_disjoint _ _ _ _)]
    omega

theorem lower (C : Circuit) (o : Nat → Nat) (s : Nat) (hs : 2 ≤ s) (mono : Monotone2 C)
    (duties : ∀ k, 2 ≤ k → k ≤ s → Duty C o s k)
    (base_cert : (78 : Word) ∉ layerTwo baseStock)
    (stage_cert : (78 : Word) ∉ layerTwo stageStock) :
    3*(s-1) ≤ C.size := by
  obtain ⟨T, _, tally⟩ := tally C o s mono duties base_cert stage_cert (s-2) (by omega)
  have subset : paid (s+s) C.gates.length T ∅ ⊆ Finset.Ico (s+s) (s+s+C.gates.length) :=
    fun w h => Finset.mem_Ico.mpr ⟨(paid_mem.mp h).1, (paid_mem.mp h).2.1⟩
  have valid := Finset.card_le_card subset
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at valid
  unfold Circuit.size
  omega


def maskMembership (mask : Nat) (w : Word) : Bool := mask.testBit w.toNat

def candidates (mask : Nat) : List Word :=
  ((List.range 512).map (BitVec.ofNat 9)).filter (maskMembership mask)

theorem mask_in {mask : Nat} {w : Word} (h : maskMembership mask w = true) : w ∈ candidates mask := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨w.toNat, List.mem_range.mpr w.isLt, by simp⟩, h⟩

def testPair (allowed : Word → Bool) (as bs : List Word) : Bool :=
  as.all fun a => bs.all fun b => allowed (a &&& b) && allowed (a ||| b)

theorem testPair_sound {allowed : Word → Bool} {as bs : List Word}
    (h : testPair allowed as bs = true) {w : Word} (mem : w ∈ pairValues as bs) :
    allowed w = true := by
  simp only [pairValues, List.mem_eraseDups, List.mem_flatMap] at mem
  obtain ⟨a, aIn, b, bIn, wIn⟩ := mem
  have vals := List.all_eq_true.mp (List.all_eq_true.mp h a aIn) b bIn
  simp only [Bool.and_eq_true] at vals
  simp only [joins, List.mem_cons, List.not_mem_nil, or_false] at wIn
  rcases wIn with e | e
  · simpa [e] using vals.1
  · simpa [e] using vals.2

def notTarget (w : Word) : Bool := w != 78

theorem certificate {B : List Word} {mask : Nat}
    (starts : B.all (maskMembership mask) = true)
    (first : testPair (maskMembership mask) B B = true)
    (notOne : maskMembership mask 78 = false)
    (second : testPair notTarget (candidates mask) B = true) :
    (78 : Word) ∉ layerTwo B := by
  have avail : ∀ w ∈ layerOne B, maskMembership mask w = true := by
    intro w hw
    rcases List.mem_append.mp hw with base | via
    · exact List.all_eq_true.mp starts w base
    · exact testPair_sound first via
  intro h
  rcases List.mem_append.mp h with early | late
  · have e := avail 78 early
    rw [notOne] at e
    cases e
  · simp only [pairValues, List.mem_eraseDups, List.mem_flatMap] at late
    obtain ⟨a, aIn, b, bIn, wb⟩ := late
    have late' : (78 : Word) ∈ pairValues (candidates mask) B := by
      simp only [pairValues, List.mem_eraseDups, List.mem_flatMap]
      exact ⟨a, mask_in (avail a aIn), b, bIn, wb⟩
    have no := testPair_sound second late'
    simp [notTarget] at no

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem base_cert : (78 : Word) ∉ layerTwo baseStock := by
  exact certificate (mask := 0xc30000000000000000c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000830000000000000000c3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stage_cert : (78 : Word) ∉ layerTwo stageStock := by
  exact certificate (mask := 0x8f0000108f8f8f8fc0c0000000000000a000a00000000000f0f0f0f00000000188000000880000018c0000008c8c00018a0000008a008a018f0000118f8f8f9f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.L_meta_93712_aux

open PEqualNP.Outside.L_meta_93712_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_93712 : ¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ → ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 11 ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 5 → (∃ T : Set ℕ, o n ∈ T ∧ ∀ w ∈ T, (w < 10 → w < n ∨ (5 ≤ w ∧ w < 5 + n)) ∧ (10 ≤ w → ∀ g ∈ C.gates[w - 10]?, ∀ i ∈ g.inputs, i < w → i ∈ T)) ∧ ∀ u v : Fin 5, u.val < n → v.val < n → (C.wires (PEqualNP.Represents.oneEach u v)).getD (o n) false = xor (decide (u.val = 0)) (decide (v.val = 0))) := by
  rintro ⟨C, o, mono, size, good⟩
  have duties : ∀ k, 2 ≤ k → k ≤ 5 → Duty C o 5 k := by
    intro k kl ku
    obtain ⟨⟨T, out, bound⟩, fits⟩ := good k kl ku
    refine ⟨T, out, ⟨?_, ?_⟩, fits⟩
    · intro w mem late
      exact (bound w mem).2 late
    · intro w mem early
      exact (bound w mem).1 early
  have needed := lower C o 5 (by decide) mono duties base_cert stage_cert
  omega
