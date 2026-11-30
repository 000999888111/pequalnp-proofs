import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98183

abbrev Word := BitVec 9

def small : Word := 9
def large : Word := 105
def pin : Word := 496
def base : List Word := [0, 255, 257, 382, 426, 460, 511]

def products (bank : List Word) : List Word :=
  bank.flatMap fun a => bank.flatMap fun b => [a &&& b, a ||| b]

lemma mem_products {bank : List Word} {a b : Word} (ha : a ∈ bank) (hb : b ∈ bank) :
    a &&& b ∈ products bank ∧ a ||| b ∈ products bank := by
  simp only [products, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨a, ha, b, hb, Or.inl rfl⟩, ⟨a, ha, b, hb, Or.inr rfl⟩⟩

lemma products_subset {b c : List Word} (h : b ⊆ c) : products b ⊆ products c := by
  intro x hx
  simp only [products, List.mem_flatMap] at hx ⊢
  obtain ⟨u, hu, v, hv, huv⟩ := hx
  exact ⟨u, h hu, v, h hv, huv⟩

def fresh (bank : List Word) : List Word :=
  (products bank).eraseDups.filter (fun v => !bank.contains v)

lemma mem_fresh {bank : List Word} {x : Word} :
    x ∈ fresh bank ↔ x ∈ products bank ∧ x ∉ bank := by
  simp [fresh]

inductive Result (target : Word) : Nat → List Word → Prop
  | found {n bank} : target ∈ bank → Result target n bank
  | gate {n bank v} : v ∈ products bank → Result target n (v :: bank) →
      Result target (n + 1) bank

lemma cons_mono {v : Word} {b c : List Word} (h : b ⊆ c) :
    v :: b ⊆ v :: c := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h ha)

lemma cons_subset {v : Word} {b : List Word} (h : v ∈ b) :
    v :: b ⊆ b := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact h
  · exact ha

lemma Result.mono {target : Word} {n m : Nat} {b c : List Word}
    (h : Result target n b) (hc : b ⊆ c) (hm : n ≤ m) : Result target m c := by
  induction h generalizing c m with
  | found h => exact .found (hc h)
  | @gate n bank v hv _ ih =>
      cases m with
      | zero => omega
      | succ m =>
          exact .gate (products_subset hc hv) (ih (cons_mono hc) (by omega))

def finish (target : Word) : Nat → List Word → Bool
  | 0, bank => bank.contains target
  | 1, bank => bank.contains target || (products bank).contains target
  | n + 2, bank =>
      bank.contains target || (fresh bank).any (fun v => finish target (n + 1) (v :: bank))

lemma finish_found {target : Word} {n : Nat} {bank : List Word}
    (h : target ∈ bank) : finish target n bank = true := by
  cases n with
  | zero => simpa [finish] using h
  | succ n => cases n <;> simp [finish, h]

lemma finish_of_result {target : Word} {n m : Nat} {bank available : List Word}
    (h : Result target n bank) (ha : bank ⊆ available) (hm : n ≤ m) :
    finish target m available = true := by
  induction h generalizing m available with
  | found h => exact finish_found (ha h)
  | @gate n bank v hv hr ih =>
      by_cases hb : v ∈ available
      · exact ih (fun w h => cons_subset hb (cons_mono ha h)) (by omega)
      cases m with
      | zero => omega
      | succ m =>
          have hp := products_subset ha hv
          cases m with
          | zero =>
              have hn : n = 0 := by omega
              subst n
              cases hr with
              | found hf =>
                  simp only [finish, Bool.or_eq_true, List.contains_iff_mem]
                  rcases List.mem_cons.mp hf with rfl | h
                  · exact Or.inr hp
                  · exact Or.inl (ha h)
          | succ m =>
              simp only [finish, Bool.or_eq_true, List.any_eq_true]
              exact Or.inr ⟨v, mem_fresh.mpr ⟨hp, hb⟩, ih (cons_mono ha) (by omega)⟩

def independent : List Word :=
  [0, 1, 8, 9, 42, 43, 76, 77, 110, 111, 126, 127, 136, 137, 170, 171, 204, 205,
    238, 239, 254, 255, 256, 257, 264, 265, 298, 299, 332, 333, 366, 367, 382, 383,
    392, 393, 426, 427, 460, 461, 494, 495, 510, 511]

set_option maxRecDepth 32000 in
lemma independent_closed : products independent ⊆ independent := by
  have h : (products independent).all independent.contains = true := by decide +kernel
  intro x hx
  exact (List.all_eq_true.mp h x hx |> List.contains_iff_mem.mp)

lemma base_is_independent : base ⊆ independent := by
  have h : base.all independent.contains = true := by decide +kernel
  intro x hx
  exact (List.all_eq_true.mp h x hx |> List.contains_iff_mem.mp)

set_option maxRecDepth 32000 in
lemma one_gate_insufficient : finish large 1 (pin :: independent) = false := by
  decide +kernel

lemma subset_of_subset {a b c : List Word} (ab : a ⊆ b) (bc : b ⊆ c) : a ⊆ c :=
  fun _ h => bc (ab h)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Signal := Fin 9 → Bool

def samples : Fin 9 → Nat := ![3, 13, 21, 29, 37, 45, 53, 57, 62]
def row (s : Fin 9) (i : Fin 6) : Bool := (samples s).testBit i.val
def zero : Signal := fun _ => false
def one : Signal := fun _ => true
def encode (f : Signal) : Word :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)
def inputs : List Signal := List.ofFn fun i : Fin 6 => fun s => row s i

lemma encode_bit (f : Signal) (i : Nat) (hi : i < 9) :
    (encode f).getLsbD i = f ⟨i, hi⟩ := by
  simp only [encode, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi, Option.getD_some]

lemma encode_zero : encode zero = 0 := by decide +kernel
lemma encode_one : encode one = 511 := by decide +kernel

lemma encode_and (f g : Signal) :
    encode (fun i => f i && g i) = encode f &&& encode g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, encode_bit _ _ hi]

lemma encode_or (f g : Signal) :
    encode (fun i => f i || g i) = encode f ||| encode g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, encode_bit _ _ hi]

def signal (w : List Signal) (g : Gate) : Signal := fun s =>
  g.op.eval (g.inputs.map fun i => w.getD i zero s)

def appendSignal (w : List Signal) (g : Gate) : List Signal := w ++ [signal w g]

lemma project_append (w : List Signal) (g : Gate) (s : Fin 9) :
    (appendSignal w g).map (fun f => f s) =
      w.map (fun f => f s) ++ [g.op.eval (g.inputs.map fun i => (w.map (fun f => f s)).getD i false)] := by
  simp only [appendSignal, List.map_append, List.map_cons, List.map_nil, signal]
  rw [show (fun i => (List.map (fun f : Signal => f s) w).getD i false) =
      (fun i => w.getD i zero s) from funext (fun i => List.getD_map w zero (fun f => f s))]

lemma project_fold (gates : List Gate) (w : List Signal) (s : Fin 9) :
    (gates.foldl appendSignal w).map (fun f => f s) =
      gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map (fun f => f s)) := by
  induction gates generalizing w with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldl_cons, ih, project_append]

lemma project_wire (C : Circuit) (s : Fin 9) (i : Nat) :
    (C.gates.foldl appendSignal inputs).getD i zero s =
      (C.wires (List.ofFn (row s))).getD i false := by
  rw [← List.getD_map (C.gates.foldl appendSignal inputs) zero (fun f => f s), project_fold]
  simp [Circuit.wires, inputs, zero]

lemma signal_product (w : List Signal) (g : Gate) (bank : List Word)
    (op : g.op = .and ∨ g.op = .or) (arity : g.inputs.length ≤ 2)
    (available : ∀ i ∈ g.inputs, encode (w.getD i zero) ∈ bank)
    (hzero : (0 : Word) ∈ bank) (hone : (511 : Word) ∈ bank) :
    encode (signal w g) ∈ products bank := by
  have hconst0 : encode zero ∈ products bank := by
    rw [encode_zero]
    exact (mem_products hzero hzero).1
  have hconst1 : encode one ∈ products bank := by
    rw [encode_one]
    exact (mem_products hone hone).2
  obtain ⟨opval, ins⟩ := g
  change opval = .and ∨ opval = .or at op
  cases ins with
  | nil =>
      rcases op with h | h <;> subst opval
      · exact hconst1
      · exact hconst0
  | cons a ins =>
      have ha := available a List.mem_cons_self
      cases ins with
      | nil =>
          rcases op with h | h <;> subst opval
          · change encode (fun i => w.getD a zero i && true) ∈ products bank
            simpa using (mem_products ha ha).1
          · change encode (fun i => w.getD a zero i || false) ∈ products bank
            simpa using (mem_products ha ha).2
      | cons b ins =>
          have hb := available b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hn : ins = [] := by
            simp only [List.length_cons] at arity
            exact List.length_eq_zero_iff.mp (by omega)
          subst ins
          rcases op with h | h <;> subst opval
          · change encode (fun i => w.getD a zero i && (w.getD b zero i && true)) ∈ products bank
            simp only [Bool.and_true, encode_and]
            exact (mem_products ha hb).1
          · change encode (fun i => w.getD a zero i || (w.getD b zero i || false)) ∈ products bank
            simp only [Bool.or_false, encode_or]
            exact (mem_products ha hb).2

inductive Built (base : List Word) : List Word → Prop
  | nil : Built base []
  | add {vs v} : Built base vs → v ∈ products (vs ++ base) → Built base (v :: vs)

lemma append_mono {a b c : List Word} (h : b ⊆ c) : a ++ b ⊆ a ++ c := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (h hx)

lemma Built.weaken {b c vs : List Word} (h : Built b vs) (sub : b ⊆ c) :
    Built c vs := by
  induction h with
  | nil => exact .nil
  | add _ hp ih => exact .add ih (products_subset (append_mono sub) hp)

lemma Built.liftResult {t : Word} {base vs : List Word} (h : Built base vs)
    (n : Nat) (hs : Result t n (vs ++ base)) : Result t (n + vs.length) base := by
  induction h generalizing n with
  | nil => simpa using hs
  | add _ hp ih =>
      simpa [Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using ih (n + 1) (.gate hp hs)

lemma Built.toResult {t : Word} {base vs : List Word} (h : Built base vs)
    (ht : t ∈ vs ++ base) : Result t vs.length base := by
  simpa using h.liftResult 0 (.found ht)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def allBank (ind dep : List Word) : List Word := dep ++ (pin :: (ind ++ base))

lemma all_includes {ind dep : List Word} : ind ++ base ⊆ allBank ind dep := by
  intro a ha
  exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)

lemma base_includes {ind : List Word} : base ⊆ ind ++ base :=
  fun _ => List.mem_append_right _

lemma zero_in_base : (0 : Word) ∈ base := by decide
lemma one_in_base : (511 : Word) ∈ base := by decide

structure Partial (S : Set Nat) (w : List Signal) (ind dep : List Word) : Prop where
  builtInd : Built base ind
  builtDep : Built (pin :: (ind ++ base)) dep
  count : w.length = 6 + ind.length + dep.length
  known : ∀ i, encode (w.getD i zero) ∈ allBank ind dep
  cone : ∀ i ∈ S, i < w.length → encode (w.getD i zero) ∈ ind ++ base

lemma partial_inputs {S : Set Nat} (avoid : ∀ i ∈ S, i < 6 → i ≠ 5) :
    Partial S inputs [] [] := by
  refine ⟨.nil, .nil, by simp [inputs], ?_, ?_⟩
  · intro i
    by_cases hi : i < 6
    · interval_cases i <;> decide +kernel
    · have hlen : inputs.length ≤ i := by simpa [inputs] using hi
      rw [List.getD_eq_default _ _ hlen, encode_zero]
      exact all_includes (base_includes zero_in_base)
  · intro i hi hlen
    have hlt : i < 6 := by simpa [inputs] using hlen
    have hne := avoid i hi hlt
    interval_cases i <;> first | contradiction | decide +kernel

lemma new_signal (w : List Signal) (g : Gate) :
    (appendSignal w g).getD w.length zero = signal w g := by
  rw [appendSignal, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

lemma partial_step {S : Set Nat} {w : List Signal} {ind dep : List Word} {g : Gate}
    (h : Partial S w ind dep)
    (hop : g.op = .and ∨ g.op = .or) (hlen : g.inputs.length ≤ 2)
    (hc : w.length ∈ S → ∀ i ∈ g.inputs, i < w.length → i ∈ S) :
    ∃ ind' dep', Partial S (appendSignal w g) ind' dep' := by
  let v := encode (signal w g)
  have nextSize : (appendSignal w g).length = w.length + 1 := by simp [appendSignal]
  have nextKnown {bank : List Word} (incl : allBank ind dep ⊆ bank) (hn : v ∈ bank) :
      ∀ i, encode ((appendSignal w g).getD i zero) ∈ bank := by
    intro i
    by_cases hi : i < w.length
    · rw [appendSignal, List.getD_append _ _ _ _ hi]
      exact incl (h.known i)
    by_cases he : i = w.length
    · subst i
      rw [new_signal]
      exact hn
    have hi' : (appendSignal w g).length ≤ i := by omega
    rw [List.getD_eq_default _ _ hi', encode_zero]
    exact incl (all_includes (base_includes zero_in_base))
  have nextCone {bank : List Word} (incl : ind ++ base ⊆ bank)
      (hn : w.length ∈ S → v ∈ bank) :
      ∀ i ∈ S, i < (appendSignal w g).length → encode ((appendSignal w g).getD i zero) ∈ bank := by
    intro i hi hlt
    by_cases hprev : i < w.length
    · rw [appendSignal, List.getD_append _ _ _ _ hprev]
      exact incl (h.cone i hi hprev)
    have he : i = w.length := by omega
    subst i
    rw [new_signal]
    exact hn hi
  by_cases hs : w.length ∈ S
  · have hi : ∀ i ∈ g.inputs, encode (w.getD i zero) ∈ ind ++ base := by
      intro i him
      by_cases hlt : i < w.length
      · exact h.cone i (hc hs i him hlt) hlt
      · rw [List.getD_eq_default _ _ (by omega), encode_zero]
        exact base_includes zero_in_base
    have hp := signal_product w g (ind ++ base) hop hlen hi
      (base_includes zero_in_base) (base_includes one_in_base)
    refine ⟨v :: ind, dep, .add h.builtInd hp,
      h.builtDep.weaken (cons_mono (fun _ hv => List.mem_cons_of_mem v hv)), ?_, ?_, ?_⟩
    · simp only [nextSize, List.length_cons]
      have hc := h.count
      omega
    · apply nextKnown
      · exact append_mono (cons_mono (fun _ hv => List.mem_cons_of_mem v hv))
      · exact all_includes List.mem_cons_self
    · exact nextCone (fun _ hv => List.mem_cons_of_mem v hv) (fun _ => List.mem_cons_self)
  · have hp := signal_product w g (allBank ind dep) hop hlen (fun i _ => h.known i)
      (all_includes (base_includes zero_in_base)) (all_includes (base_includes one_in_base))
    refine ⟨ind, v :: dep, h.builtInd, .add h.builtDep hp, ?_, ?_, ?_⟩
    · simp only [nextSize, List.length_cons]
      have hc := h.count
      omega
    · exact nextKnown (fun _ hx => List.mem_cons_of_mem v hx) List.mem_cons_self
    · exact nextCone (fun _ hx => hx) (fun hx => False.elim (hs hx))

lemma trace {S : Set Nat}
    (avoid : ∀ i ∈ S, i < 6 → i ≠ 5)
    (gates : List Gate)
    (mono : ∀ g ∈ gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (cone : ∀ i (g : Gate), gates[i]? = some g → 6 + i ∈ S →
      ∀ j ∈ g.inputs, j < 6 + i → j ∈ S) :
    ∃ ind dep, Partial S (gates.foldl appendSignal inputs) ind dep := by
  induction gates using List.reverseRecOn with
  | nil => exact ⟨[], [], partial_inputs avoid⟩
  | append_singleton gates g ih =>
      have hm : ∀ q ∈ gates, (q.op = .and ∨ q.op = .or) ∧ q.inputs.length ≤ 2 :=
        fun q hq => mono q (List.mem_append_left _ hq)
      have hcone : ∀ i (q : Gate), gates[i]? = some q → 6 + i ∈ S →
          ∀ j ∈ q.inputs, j < 6 + i → j ∈ S := by
        intro i q hi
        apply cone i q
        have hlt : i < gates.length := by
          by_contra! hn
          rw [List.getElem?_eq_none_iff.mpr hn] at hi
          contradiction
        rwa [List.getElem?_append_left hlt]
      obtain ⟨ind, dep, hs⟩ := ih hm hcone
      have hl : (gates.foldl appendSignal inputs).length = 6 + gates.length := by
        clear hs ih cone mono hcone hm g ind dep
        induction gates using List.reverseRecOn with
        | nil => simp [inputs]
        | append_singleton gs q h =>
            simp [List.foldl_append, appendSignal, h, Nat.add_assoc]
      have hg : (gates ++ [g])[gates.length]? = some g := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp
      have ⟨hop, hlen⟩ := mono g (List.mem_append_right _ List.mem_cons_self)
      rw [List.foldl_append]
      change ∃ ind' dep', Partial S (appendSignal (gates.foldl appendSignal inputs) g) ind' dep'
      exact partial_step hs hop hlen (by rw [hl]; exact cone gates.length g hg)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma fold_length (gates : List Gate) (w : List Signal) :
    (gates.foldl appendSignal w).length = w.length + gates.length := by
  induction gates generalizing w with
  | nil => simp
  | cons g gs ih =>
      simp [ih, appendSignal, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit 12153148899355822216
    (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)

def atZero (x : Fin 6 → Bool) : Bool :=
  Nat.testBit 12153148899355822216
    (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 5 then 2 ^ j.val else 0)

set_option maxRecDepth 32000 in
lemma target_word : encode (fun s => target (row s)) = large := by decide +kernel

set_option maxRecDepth 32000 in
lemma cofactor_word : encode (fun s => atZero (row s)) = small := by decide +kernel

abbrev ParentTable := Word → List (Word × Word)

def normalized (free : List Word) : List Word → List Word
  | [] => []
  | v :: vs =>
      if free.contains v || vs.contains v then normalized free vs
      else v :: normalized free vs

lemma norm_mem {free targets : List Word} {v : Word} :
    v ∈ normalized free targets ↔ v ∈ targets ∧ v ∉ free := by
  induction targets with
  | nil => simp [normalized]
  | cons x xs ih =>
      by_cases hf : x ∈ free <;> by_cases hx : x ∈ xs <;>
        simp [normalized, hf, hx, ih]
      all_goals aesop

def knownForm (forms : List (List Word)) (need : List Word) : Bool :=
  forms.any fun form => form.all need.contains

def atBoundary (upper : List Word) (forms : List (List Word)) (need : List Word) : Bool :=
  !(need.all upper.contains) || knownForm forms need

def tooMany (upper : List Word) (n : Nat) (need : List Word) : Bool :=
  decide ((normalized upper need).length > n)

def reverseCheck (free upper : List Word) (parents : ParentTable) (forms : List (List Word)) :
    Nat → List Word → Bool
  | 0, need => atBoundary upper forms need
  | n + 1, need =>
      tooMany upper (n + 1) need ||
        (atBoundary upper forms need &&
          need.all fun v => (parents v).all fun (a, b) =>
            reverseCheck free upper parents forms n (normalized free (a :: b :: need.filter (fun z => z != v))))

lemma boundary_covers {upper bank need : List Word} {forms : List (List Word)}
    (check : atBoundary upper forms need = true) (sub : need ⊆ bank)
    (hu : bank ⊆ upper) : ∃ t ∈ forms, t ⊆ bank := by
  have h : need.all upper.contains = true := List.all_eq_true.mpr fun t ht =>
    List.contains_iff_mem.mpr (hu (sub ht))
  rw [atBoundary, h] at check
  simp only [Bool.not_true, Bool.false_or, knownForm, List.any_eq_true, List.all_eq_true,
    List.contains_iff_mem] at check
  obtain ⟨t, ht, hc⟩ := check
  exact ⟨t, ht, fun _ h => sub (hc _ h)⟩

lemma norm_nodup (free targets : List Word) : (normalized free targets).Nodup := by
  induction targets with
  | nil => exact List.nodup_nil
  | cons v vs ih =>
      rw [normalized]
      split
      · exact ih
      next h =>
        apply List.nodup_cons.mpr
        refine ⟨fun hn => h ?_, ih⟩
        rw [Bool.or_eq_true]
        exact Or.inr (List.contains_iff_mem.mpr (norm_mem.mp hn).1)

lemma computed_inside {bank domain vs : List Word}
    (h : Built bank vs) (hbank : bank ⊆ domain) (closed : products domain ⊆ domain) :
    vs ++ bank ⊆ domain := by
  induction h with
  | nil => exact hbank
  | add _ hp ih =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact closed (products_subset ih hp)
      · exact ih hv

def CompleteTable (U : List Word) (parents : ParentTable) : Prop :=
  ∀ (v a b : Word), a ∈ U → b ∈ U → v ≠ a → v ≠ b →
    (v = a &&& b ∨ v = a ||| b) → (a, b) ∈ parents v ∨ (b, a) ∈ parents v

lemma reverse_covers {bank free upper domain : List Word} {parents : ParentTable}
    {vs : List Word}
    (built : Built bank vs) (low : free ⊆ bank) (high : bank ⊆ upper)
    (hU : upper ⊆ domain) (closed : products domain ⊆ domain)
    (table : CompleteTable domain parents)
    {forms : List (List Word)} {need : List Word} {n : Nat}
    (within : vs.length ≤ n)
    (check : reverseCheck free upper parents forms n need = true)
    (sub : need ⊆ vs ++ bank) :
    ∃ t ∈ forms, t ⊆ bank := by
  induction built generalizing need n with
  | nil =>
      cases n with
      | zero => exact boundary_covers check sub high
      | succ n =>
          have hn : normalized upper need = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro v hv
            exact (norm_mem.mp hv).2 (high (sub (norm_mem.mp hv).1))
          rw [reverseCheck, tooMany, hn] at check
          simp only [List.length_nil, Nat.not_lt_zero, decide_false, Bool.false_or,
            Bool.and_eq_true] at check
          exact boundary_covers check.1 sub high
  | @add vs v older hp ih =>
      cases n with
      | zero => simp at within
      | succ n =>
          have cap : (normalized upper need).length ≤ n + 1 := by
            have hsub : normalized upper need ⊆ v :: vs := by
              intro a ha
              rcases List.mem_append.mp (sub (norm_mem.mp ha).1) with ha' | ha'
              · exact ha'
              · exact ((norm_mem.mp ha).2 (high ha')).elim
            exact le_trans ((norm_nodup _ _).length_le_of_subset hsub) within
          have proper : tooMany upper (n + 1) need = false := by
            simp [tooMany, Nat.not_lt.mpr cap]
          have full := check
          rw [reverseCheck, proper, Bool.false_or, Bool.and_eq_true] at check
          by_cases hleft : need ⊆ vs ++ bank
          · exact ih (Nat.le_trans (Nat.le_succ vs.length) within) full hleft
          have hv : v ∈ need := by
            by_contra hn
            apply hleft
            intro a ha
            rcases List.mem_cons.mp (sub ha) with he | hx
            · exact (hn (he ▸ ha)).elim
            · exact hx
          have hv' : v ∉ vs ++ bank := by
            intro hn
            apply hleft
            intro a ha
            rcases List.mem_cons.mp (sub ha) with rfl | hx
            · exact hn
            · exact hx
          simp only [products, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
          obtain ⟨a, ha, b, hb, he⟩ := hp
          have valid : vs ++ bank ⊆ domain := computed_inside older (subset_of_subset high hU) closed
          obtain hp | hp := table v a b (valid ha) (valid hb)
            (fun h => hv' (h ▸ ha)) (fun h => hv' (h ▸ hb)) he
          all_goals
            have hh := List.all_eq_true.mp (List.all_eq_true.mp check.2 v hv) _ hp
            apply ih (n := n) (by simpa using within) hh
            intro z hz
            have hreq := (norm_mem.mp hz).1
            simp only [List.mem_cons] at hreq
            rcases hreq with rfl | rfl | hz
            · assumption
            · assumption
            have hzm := List.mem_filter.mp hz
            have hne := bne_iff_ne.mp hzm.2
            rcases List.mem_cons.mp (sub hzm.1) with he | hmem
            · contradiction
            · exact hmem

def fullDomain : List Word := [0, 1, 8, 9, 32, 33, 40, 41, 42, 43, 64, 65, 72, 73, 76, 77, 96, 97, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 136, 137, 160, 161, 168, 169, 170, 171, 192, 193, 200, 201, 204, 205, 224, 225, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 264, 265, 288, 289, 296, 297, 298, 299, 320, 321, 328, 329, 332, 333, 352, 353, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 392, 393, 416, 417, 424, 425, 426, 427, 448, 449, 456, 457, 460, 461, 480, 481, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 504, 505, 506, 507, 508, 509, 510, 511]

def tailBase : List Word := pin :: independent

lemma tail_in_domain : tailBase ⊆ fullDomain := by
  intro w hw
  have h : tailBase.all fullDomain.contains = true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h w hw)

def indParents0 : List (Word × Word) := [(1, 8), (1, 42), (1, 76), (1, 110), (1, 126), (1, 136), (1, 170), (1, 204), (1, 238), (1, 254), (1, 256), (1, 264), (1, 298), (1, 332), (1, 366), (1, 382), (1, 392), (1, 426), (1, 460), (1, 494), (1, 510), (8, 256), (8, 257), (9, 256), (42, 256), (42, 257), (43, 256), (76, 256), (76, 257), (77, 256), (110, 256), (110, 257), (111, 256), (126, 256), (126, 257), (127, 256), (136, 256), (136, 257), (137, 256), (170, 256), (170, 257), (171, 256), (204, 256), (204, 257), (205, 256), (238, 256), (238, 257), (239, 256), (254, 256), (254, 257), (255, 256)]
def indParents1 : List (Word × Word) := [(9, 257), (43, 257), (77, 257), (111, 257), (127, 257), (137, 257), (171, 257), (205, 257), (239, 257), (255, 257)]
def indParents8 : List (Word × Word) := [(9, 42), (9, 76), (9, 110), (9, 126), (9, 136), (9, 170), (9, 204), (9, 238), (9, 254), (9, 264), (9, 298), (9, 332), (9, 366), (9, 382), (9, 392), (9, 426), (9, 460), (9, 494), (9, 510), (42, 76), (42, 77), (42, 136), (42, 137), (42, 204), (42, 205), (42, 264), (42, 265), (42, 332), (42, 333), (42, 392), (42, 393), (42, 460), (42, 461), (43, 76), (43, 136), (43, 204), (43, 264), (43, 332), (43, 392), (43, 460), (76, 136), (76, 137), (76, 170), (76, 171), (76, 264), (76, 265), (76, 298), (76, 299), (76, 392), (76, 393), (76, 426), (76, 427), (77, 136), (77, 170), (77, 264), (77, 298), (77, 392), (77, 426), (110, 136), (110, 137), (110, 264), (110, 265), (110, 392), (110, 393), (111, 136), (111, 264), (111, 392), (126, 136), (126, 137), (126, 264), (126, 265), (126, 392), (126, 393), (127, 136), (127, 264), (127, 392), (136, 264), (136, 265), (136, 298), (136, 299), (136, 332), (136, 333), (136, 366), (136, 367), (136, 382), (136, 383), (137, 264), (137, 298), (137, 332), (137, 366), (137, 382), (170, 264), (170, 265), (170, 332), (170, 333), (171, 264), (171, 332), (204, 264), (204, 265), (204, 298), (204, 299), (205, 264), (205, 298), (238, 264), (238, 265), (239, 264), (254, 264), (254, 265), (255, 264)]
def indParents9 : List (Word × Word) := [(1, 8), (43, 77), (43, 137), (43, 205), (43, 265), (43, 333), (43, 393), (43, 461), (77, 137), (77, 171), (77, 265), (77, 299), (77, 393), (77, 427), (111, 137), (111, 265), (111, 393), (127, 137), (127, 265), (127, 393), (137, 265), (137, 299), (137, 333), (137, 367), (137, 383), (171, 265), (171, 333), (205, 265), (205, 299), (239, 265), (255, 265)]
def indParents42 : List (Word × Word) := [(43, 110), (43, 126), (43, 170), (43, 238), (43, 254), (43, 298), (43, 366), (43, 382), (43, 426), (43, 494), (43, 510), (110, 170), (110, 171), (110, 298), (110, 299), (110, 426), (110, 427), (111, 170), (111, 298), (111, 426), (126, 170), (126, 171), (126, 298), (126, 299), (126, 426), (126, 427), (127, 170), (127, 298), (127, 426), (170, 298), (170, 299), (170, 366), (170, 367), (170, 382), (170, 383), (171, 298), (171, 366), (171, 382), (238, 298), (238, 299), (239, 298), (254, 298), (254, 299), (255, 298)]
def indParents43 : List (Word × Word) := [(1, 42), (9, 42), (111, 171), (111, 299), (111, 427), (127, 171), (127, 299), (127, 427), (171, 299), (171, 367), (171, 383), (239, 299), (255, 299)]
def indParents76 : List (Word × Word) := [(77, 110), (77, 126), (77, 204), (77, 238), (77, 254), (77, 332), (77, 366), (77, 382), (77, 460), (77, 494), (77, 510), (110, 204), (110, 205), (110, 332), (110, 333), (110, 460), (110, 461), (111, 204), (111, 332), (111, 460), (126, 204), (126, 205), (126, 332), (126, 333), (126, 460), (126, 461), (127, 204), (127, 332), (127, 460), (204, 332), (204, 333), (204, 366), (204, 367), (204, 382), (204, 383), (205, 332), (205, 366), (205, 382), (238, 332), (238, 333), (239, 332), (254, 332), (254, 333), (255, 332)]
def indParents77 : List (Word × Word) := [(1, 76), (9, 76), (111, 205), (111, 333), (111, 461), (127, 205), (127, 333), (127, 461), (205, 333), (205, 367), (205, 383), (239, 333), (255, 333)]
def indParents110 : List (Word × Word) := [(42, 76), (111, 126), (111, 238), (111, 254), (111, 366), (111, 382), (111, 494), (111, 510), (126, 238), (126, 239), (126, 366), (126, 367), (126, 494), (126, 495), (127, 238), (127, 366), (127, 494), (238, 366), (238, 367), (238, 382), (238, 383), (239, 366), (239, 382), (254, 366), (254, 367), (255, 366)]
def indParents111 : List (Word × Word) := [(1, 110), (9, 110), (42, 77), (43, 76), (43, 77), (43, 110), (77, 110), (127, 239), (127, 367), (127, 495), (239, 367), (239, 383), (255, 367)]
def indParents126 : List (Word × Word) := [(127, 254), (127, 382), (127, 510), (254, 382), (254, 383), (255, 382)]
def indParents127 : List (Word × Word) := [(1, 126), (9, 126), (43, 126), (77, 126), (111, 126), (255, 383)]
def indParents136 : List (Word × Word) := [(137, 170), (137, 204), (137, 238), (137, 254), (137, 392), (137, 426), (137, 460), (137, 494), (137, 510), (170, 204), (170, 205), (170, 392), (170, 393), (170, 460), (170, 461), (171, 204), (171, 392), (171, 460), (204, 392), (204, 393), (204, 426), (204, 427), (205, 392), (205, 426), (238, 392), (238, 393), (239, 392), (254, 392), (254, 393), (255, 392)]
def indParents137 : List (Word × Word) := [(1, 136), (9, 136), (171, 205), (171, 393), (171, 461), (205, 393), (205, 427), (239, 393), (255, 393)]
def indParents170 : List (Word × Word) := [(42, 136), (171, 238), (171, 254), (171, 426), (171, 494), (171, 510), (238, 426), (238, 427), (239, 426), (254, 426), (254, 427), (255, 426)]
def indParents171 : List (Word × Word) := [(1, 170), (9, 170), (42, 137), (43, 136), (43, 137), (43, 170), (137, 170), (239, 427), (255, 427)]
def indParents204 : List (Word × Word) := [(76, 136), (205, 238), (205, 254), (205, 460), (205, 494), (205, 510), (238, 460), (238, 461), (239, 460), (254, 460), (254, 461), (255, 460)]
def indParents205 : List (Word × Word) := [(1, 204), (9, 204), (76, 137), (77, 136), (77, 137), (77, 204), (137, 204), (239, 461), (255, 461)]
def indParents238 : List (Word × Word) := [(42, 204), (76, 170), (110, 136), (110, 170), (110, 204), (170, 204), (239, 254), (239, 494), (239, 510), (254, 494), (254, 495), (255, 494)]
def indParents239 : List (Word × Word) := [(1, 238), (9, 238), (42, 205), (43, 204), (43, 205), (43, 238), (76, 171), (77, 170), (77, 171), (77, 238), (110, 137), (110, 171), (110, 205), (111, 136), (111, 137), (111, 170), (111, 171), (111, 204), (111, 205), (111, 238), (137, 238), (170, 205), (171, 204), (171, 205), (171, 238), (205, 238), (255, 495)]
def indParents254 : List (Word × Word) := [(126, 136), (126, 170), (126, 204), (126, 238), (255, 510)]
def indParents255 : List (Word × Word) := [(1, 254), (9, 254), (43, 254), (77, 254), (111, 254), (126, 137), (126, 171), (126, 205), (126, 239), (127, 136), (127, 137), (127, 170), (127, 171), (127, 204), (127, 205), (127, 238), (127, 239), (127, 254), (137, 254), (171, 254), (205, 254), (239, 254)]
def indParents256 : List (Word × Word) := [(257, 264), (257, 298), (257, 332), (257, 366), (257, 382), (257, 392), (257, 426), (257, 460), (257, 494), (257, 510)]
def indParents257 : List (Word × Word) := [(1, 256)]
def indParents264 : List (Word × Word) := [(8, 256), (265, 298), (265, 332), (265, 366), (265, 382), (265, 392), (265, 426), (265, 460), (265, 494), (265, 510), (298, 332), (298, 333), (298, 392), (298, 393), (298, 460), (298, 461), (299, 332), (299, 392), (299, 460), (332, 392), (332, 393), (332, 426), (332, 427), (333, 392), (333, 426), (366, 392), (366, 393), (367, 392), (382, 392), (382, 393), (383, 392)]
def indParents265 : List (Word × Word) := [(1, 264), (8, 257), (9, 256), (9, 257), (9, 264), (257, 264), (299, 333), (299, 393), (299, 461), (333, 393), (333, 427), (367, 393), (383, 393)]
def indParents298 : List (Word × Word) := [(42, 256), (42, 264), (299, 366), (299, 382), (299, 426), (299, 494), (299, 510), (366, 426), (366, 427), (367, 426), (382, 426), (382, 427), (383, 426)]
def indParents299 : List (Word × Word) := [(1, 298), (9, 298), (42, 257), (42, 265), (43, 256), (43, 257), (43, 264), (43, 265), (43, 298), (257, 298), (265, 298), (367, 427), (383, 427)]
def indParents332 : List (Word × Word) := [(76, 256), (76, 264), (333, 366), (333, 382), (333, 460), (333, 494), (333, 510), (366, 460), (366, 461), (367, 460), (382, 460), (382, 461), (383, 460)]
def indParents333 : List (Word × Word) := [(1, 332), (9, 332), (76, 257), (76, 265), (77, 256), (77, 257), (77, 264), (77, 265), (77, 332), (257, 332), (265, 332), (367, 461), (383, 461)]
def indParents366 : List (Word × Word) := [(42, 332), (76, 298), (110, 256), (110, 264), (110, 298), (110, 332), (298, 332), (367, 382), (367, 494), (367, 510), (382, 494), (382, 495), (383, 494)]
def indParents367 : List (Word × Word) := [(1, 366), (9, 366), (42, 333), (43, 332), (43, 333), (43, 366), (76, 299), (77, 298), (77, 299), (77, 366), (110, 257), (110, 265), (110, 299), (110, 333), (111, 256), (111, 257), (111, 264), (111, 265), (111, 298), (111, 299), (111, 332), (111, 333), (111, 366), (257, 366), (265, 366), (298, 333), (299, 332), (299, 333), (299, 366), (333, 366), (383, 495)]
def indParents382 : List (Word × Word) := [(126, 256), (126, 264), (126, 298), (126, 332), (126, 366), (383, 510)]
def indParents383 : List (Word × Word) := [(1, 382), (9, 382), (43, 382), (77, 382), (111, 382), (126, 257), (126, 265), (126, 299), (126, 333), (126, 367), (127, 256), (127, 257), (127, 264), (127, 265), (127, 298), (127, 299), (127, 332), (127, 333), (127, 366), (127, 367), (127, 382), (257, 382), (265, 382), (299, 382), (333, 382), (367, 382)]
def indParents392 : List (Word × Word) := [(136, 256), (136, 264), (393, 426), (393, 460), (393, 494), (393, 510), (426, 460), (426, 461), (427, 460)]
def indParents393 : List (Word × Word) := [(1, 392), (9, 392), (136, 257), (136, 265), (137, 256), (137, 257), (137, 264), (137, 265), (137, 392), (257, 392), (265, 392), (427, 461)]
def indParents426 : List (Word × Word) := [(42, 392), (136, 298), (170, 256), (170, 264), (170, 298), (170, 392), (298, 392), (427, 494), (427, 510)]
def indParents427 : List (Word × Word) := [(1, 426), (9, 426), (42, 393), (43, 392), (43, 393), (43, 426), (136, 299), (137, 298), (137, 299), (137, 426), (170, 257), (170, 265), (170, 299), (170, 393), (171, 256), (171, 257), (171, 264), (171, 265), (171, 298), (171, 299), (171, 392), (171, 393), (171, 426), (257, 426), (265, 426), (298, 393), (299, 392), (299, 393), (299, 426), (393, 426)]
def indParents460 : List (Word × Word) := [(76, 392), (136, 332), (204, 256), (204, 264), (204, 332), (204, 392), (332, 392), (461, 494), (461, 510)]
def indParents461 : List (Word × Word) := [(1, 460), (9, 460), (76, 393), (77, 392), (77, 393), (77, 460), (136, 333), (137, 332), (137, 333), (137, 460), (204, 257), (204, 265), (204, 333), (204, 393), (205, 256), (205, 257), (205, 264), (205, 265), (205, 332), (205, 333), (205, 392), (205, 393), (205, 460), (257, 460), (265, 460), (332, 393), (333, 392), (333, 393), (333, 460), (393, 460)]
def indParents494 : List (Word × Word) := [(42, 460), (76, 426), (110, 392), (110, 426), (110, 460), (136, 366), (170, 332), (170, 366), (170, 460), (204, 298), (204, 366), (204, 426), (238, 256), (238, 264), (238, 298), (238, 332), (238, 366), (238, 392), (238, 426), (238, 460), (298, 460), (332, 426), (366, 392), (366, 426), (366, 460), (426, 460), (495, 510)]
def indParents495 : List (Word × Word) := [(1, 494), (9, 494), (42, 461), (43, 460), (43, 461), (43, 494), (76, 427), (77, 426), (77, 427), (77, 494), (110, 393), (110, 427), (110, 461), (111, 392), (111, 393), (111, 426), (111, 427), (111, 460), (111, 461), (111, 494), (136, 367), (137, 366), (137, 367), (137, 494), (170, 333), (170, 367), (170, 461), (171, 332), (171, 333), (171, 366), (171, 367), (171, 460), (171, 461), (171, 494), (204, 299), (204, 367), (204, 427), (205, 298), (205, 299), (205, 366), (205, 367), (205, 426), (205, 427), (205, 494), (238, 257), (238, 265), (238, 299), (238, 333), (238, 367), (238, 393), (238, 427), (238, 461), (239, 256), (239, 257), (239, 264), (239, 265), (239, 298), (239, 299), (239, 332), (239, 333), (239, 366), (239, 367), (239, 392), (239, 393), (239, 426), (239, 427), (239, 460), (239, 461), (239, 494), (257, 494), (265, 494), (298, 461), (299, 460), (299, 461), (299, 494), (332, 427), (333, 426), (333, 427), (333, 494), (366, 393), (366, 427), (366, 461), (367, 392), (367, 393), (367, 426), (367, 427), (367, 460), (367, 461), (367, 494), (393, 494), (426, 461), (427, 460), (427, 461), (427, 494), (461, 494)]
def indParents510 : List (Word × Word) := [(126, 392), (126, 426), (126, 460), (126, 494), (136, 382), (170, 382), (204, 382), (238, 382), (254, 256), (254, 264), (254, 298), (254, 332), (254, 366), (254, 382), (254, 392), (254, 426), (254, 460), (254, 494), (382, 392), (382, 426), (382, 460), (382, 494)]
def indParents511 : List (Word × Word) := [(1, 510), (9, 510), (43, 510), (77, 510), (111, 510), (126, 393), (126, 427), (126, 461), (126, 495), (127, 392), (127, 393), (127, 426), (127, 427), (127, 460), (127, 461), (127, 494), (127, 495), (127, 510), (136, 383), (137, 382), (137, 383), (137, 510), (170, 383), (171, 382), (171, 383), (171, 510), (204, 383), (205, 382), (205, 383), (205, 510), (238, 383), (239, 382), (239, 383), (239, 510), (254, 257), (254, 265), (254, 299), (254, 333), (254, 367), (254, 383), (254, 393), (254, 427), (254, 461), (254, 495), (255, 256), (255, 257), (255, 264), (255, 265), (255, 298), (255, 299), (255, 332), (255, 333), (255, 366), (255, 367), (255, 382), (255, 383), (255, 392), (255, 393), (255, 426), (255, 427), (255, 460), (255, 461), (255, 494), (255, 495), (255, 510), (257, 510), (265, 510), (299, 510), (333, 510), (367, 510), (382, 393), (382, 427), (382, 461), (382, 495), (383, 392), (383, 393), (383, 426), (383, 427), (383, 460), (383, 461), (383, 494), (383, 495), (383, 510), (393, 510), (427, 510), (461, 510), (495, 510)]

def indTable (v : Word) : List (Word × Word) :=
  let n := v.toNat
  if n < 256 then
    if n < 127 then
      if n < 43 then
        if n < 8 then
          if n < 1 then
            indParents0
          else
            indParents1
        else
          if n < 9 then
            indParents8
          else
            if n < 42 then
              indParents9
            else
              indParents42
      else
        if n < 110 then
          if n < 76 then
            indParents43
          else
            if n < 77 then
              indParents76
            else
              indParents77
        else
          if n < 111 then
            indParents110
          else
            if n < 126 then
              indParents111
            else
              indParents126
    else
      if n < 204 then
        if n < 137 then
          if n < 136 then
            indParents127
          else
            indParents136
        else
          if n < 170 then
            indParents137
          else
            if n < 171 then
              indParents170
            else
              indParents171
      else
        if n < 239 then
          if n < 205 then
            indParents204
          else
            if n < 238 then
              indParents205
            else
              indParents238
        else
          if n < 254 then
            indParents239
          else
            if n < 255 then
              indParents254
            else
              indParents255
  else
    if n < 383 then
      if n < 299 then
        if n < 264 then
          if n < 257 then
            indParents256
          else
            indParents257
        else
          if n < 265 then
            indParents264
          else
            if n < 298 then
              indParents265
            else
              indParents298
      else
        if n < 366 then
          if n < 332 then
            indParents299
          else
            if n < 333 then
              indParents332
            else
              indParents333
        else
          if n < 367 then
            indParents366
          else
            if n < 382 then
              indParents367
            else
              indParents382
    else
      if n < 460 then
        if n < 393 then
          if n < 392 then
            indParents383
          else
            indParents392
        else
          if n < 426 then
            indParents393
          else
            if n < 427 then
              indParents426
            else
              indParents427
      else
        if n < 495 then
          if n < 461 then
            indParents460
          else
            if n < 494 then
              indParents461
            else
              indParents494
        else
          if n < 510 then
            indParents495
          else
            if n < 511 then
              indParents510
            else
              indParents511

def fullParents0 : List (Word × Word) := [(1, 8), (1, 32), (1, 40), (1, 42), (1, 64), (1, 72), (1, 76), (1, 96), (1, 104), (1, 106), (1, 108), (1, 110), (1, 112), (1, 120), (1, 122), (1, 124), (1, 126), (1, 128), (1, 136), (1, 160), (1, 168), (1, 170), (1, 192), (1, 200), (1, 204), (1, 224), (1, 232), (1, 234), (1, 236), (1, 238), (1, 240), (1, 248), (1, 250), (1, 252), (1, 254), (1, 256), (1, 264), (1, 288), (1, 296), (1, 298), (1, 320), (1, 328), (1, 332), (1, 352), (1, 360), (1, 362), (1, 364), (1, 366), (1, 368), (1, 376), (1, 378), (1, 380), (1, 382), (1, 384), (1, 392), (1, 416), (1, 424), (1, 426), (1, 448), (1, 456), (1, 460), (1, 480), (1, 488), (1, 490), (1, 492), (1, 494), (1, 496), (1, 504), (1, 506), (1, 508), (1, 510), (8, 32), (8, 33), (8, 64), (8, 65), (8, 96), (8, 97), (8, 112), (8, 113), (8, 128), (8, 129), (8, 160), (8, 161), (8, 192), (8, 193), (8, 224), (8, 225), (8, 240), (8, 241), (8, 256), (8, 257), (8, 288), (8, 289), (8, 320), (8, 321), (8, 352), (8, 353), (8, 368), (8, 369), (8, 384), (8, 385), (8, 416), (8, 417), (8, 448), (8, 449), (8, 480), (8, 481), (8, 496), (8, 497), (9, 32), (9, 64), (9, 96), (9, 112), (9, 128), (9, 160), (9, 192), (9, 224), (9, 240), (9, 256), (9, 288), (9, 320), (9, 352), (9, 368), (9, 384), (9, 416), (9, 448), (9, 480), (9, 496), (32, 64), (32, 65), (32, 72), (32, 73), (32, 76), (32, 77), (32, 128), (32, 129), (32, 136), (32, 137), (32, 192), (32, 193), (32, 200), (32, 201), (32, 204), (32, 205), (32, 256), (32, 257), (32, 264), (32, 265), (32, 320), (32, 321), (32, 328), (32, 329), (32, 332), (32, 333), (32, 384), (32, 385), (32, 392), (32, 393), (32, 448), (32, 449), (32, 456), (32, 457), (32, 460), (32, 461), (33, 64), (33, 72), (33, 76), (33, 128), (33, 136), (33, 192), (33, 200), (33, 204), (33, 256), (33, 264), (33, 320), (33, 328), (33, 332), (33, 384), (33, 392), (33, 448), (33, 456), (33, 460), (40, 64), (40, 65), (40, 128), (40, 129), (40, 192), (40, 193), (40, 256), (40, 257), (40, 320), (40, 321), (40, 384), (40, 385), (40, 448), (40, 449), (41, 64), (41, 128), (41, 192), (41, 256), (41, 320), (41, 384), (41, 448), (42, 64), (42, 65), (42, 128), (42, 129), (42, 192), (42, 193), (42, 256), (42, 257), (42, 320), (42, 321), (42, 384), (42, 385), (42, 448), (42, 449), (43, 64), (43, 128), (43, 192), (43, 256), (43, 320), (43, 384), (43, 448), (64, 128), (64, 129), (64, 136), (64, 137), (64, 160), (64, 161), (64, 168), (64, 169), (64, 170), (64, 171), (64, 256), (64, 257), (64, 264), (64, 265), (64, 288), (64, 289), (64, 296), (64, 297), (64, 298), (64, 299), (64, 384), (64, 385), (64, 392), (64, 393), (64, 416), (64, 417), (64, 424), (64, 425), (64, 426), (64, 427), (65, 128), (65, 136), (65, 160), (65, 168), (65, 170), (65, 256), (65, 264), (65, 288), (65, 296), (65, 298), (65, 384), (65, 392), (65, 416), (65, 424), (65, 426), (72, 128), (72, 129), (72, 160), (72, 161), (72, 256), (72, 257), (72, 288), (72, 289), (72, 384), (72, 385), (72, 416), (72, 417), (73, 128), (73, 160), (73, 256), (73, 288), (73, 384), (73, 416), (76, 128), (76, 129), (76, 160), (76, 161), (76, 256), (76, 257), (76, 288), (76, 289), (76, 384), (76, 385), (76, 416), (76, 417), (77, 128), (77, 160), (77, 256), (77, 288), (77, 384), (77, 416), (96, 128), (96, 129), (96, 136), (96, 137), (96, 256), (96, 257), (96, 264), (96, 265), (96, 384), (96, 385), (96, 392), (96, 393), (97, 128), (97, 136), (97, 256), (97, 264), (97, 384), (97, 392), (104, 128), (104, 129), (104, 256), (104, 257), (104, 384), (104, 385), (105, 128), (105, 256), (105, 384), (106, 128), (106, 129), (106, 256), (106, 257), (106, 384), (106, 385), (107, 128), (107, 256), (107, 384), (108, 128), (108, 129), (108, 256), (108, 257), (108, 384), (108, 385), (109, 128), (109, 256), (109, 384), (110, 128), (110, 129), (110, 256), (110, 257), (110, 384), (110, 385), (111, 128), (111, 256), (111, 384), (112, 128), (112, 129), (112, 136), (112, 137), (112, 256), (112, 257), (112, 264), (112, 265), (112, 384), (112, 385), (112, 392), (112, 393), (113, 128), (113, 136), (113, 256), (113, 264), (113, 384), (113, 392), (120, 128), (120, 129), (120, 256), (120, 257), (120, 384), (120, 385), (121, 128), (121, 256), (121, 384), (122, 128), (122, 129), (122, 256), (122, 257), (122, 384), (122, 385), (123, 128), (123, 256), (123, 384), (124, 128), (124, 129), (124, 256), (124, 257), (124, 384), (124, 385), (125, 128), (125, 256), (125, 384), (126, 128), (126, 129), (126, 256), (126, 257), (126, 384), (126, 385), (127, 128), (127, 256), (127, 384), (128, 256), (128, 257), (128, 264), (128, 265), (128, 288), (128, 289), (128, 296), (128, 297), (128, 298), (128, 299), (128, 320), (128, 321), (128, 328), (128, 329), (128, 332), (128, 333), (128, 352), (128, 353), (128, 360), (128, 361), (128, 362), (128, 363), (128, 364), (128, 365), (128, 366), (128, 367), (128, 368), (128, 369), (128, 376), (128, 377), (128, 378), (128, 379), (128, 380), (128, 381), (128, 382), (128, 383), (129, 256), (129, 264), (129, 288), (129, 296), (129, 298), (129, 320), (129, 328), (129, 332), (129, 352), (129, 360), (129, 362), (129, 364), (129, 366), (129, 368), (129, 376), (129, 378), (129, 380), (129, 382), (136, 256), (136, 257), (136, 288), (136, 289), (136, 320), (136, 321), (136, 352), (136, 353), (136, 368), (136, 369), (137, 256), (137, 288), (137, 320), (137, 352), (137, 368), (160, 256), (160, 257), (160, 264), (160, 265), (160, 320), (160, 321), (160, 328), (160, 329), (160, 332), (160, 333), (161, 256), (161, 264), (161, 320), (161, 328), (161, 332), (168, 256), (168, 257), (168, 320), (168, 321), (169, 256), (169, 320), (170, 256), (170, 257), (170, 320), (170, 321), (171, 256), (171, 320), (192, 256), (192, 257), (192, 264), (192, 265), (192, 288), (192, 289), (192, 296), (192, 297), (192, 298), (192, 299), (193, 256), (193, 264), (193, 288), (193, 296), (193, 298), (200, 256), (200, 257), (200, 288), (200, 289), (201, 256), (201, 288), (204, 256), (204, 257), (204, 288), (204, 289), (205, 256), (205, 288), (224, 256), (224, 257), (224, 264), (224, 265), (225, 256), (225, 264), (232, 256), (232, 257), (233, 256), (234, 256), (234, 257), (235, 256), (236, 256), (236, 257), (237, 256), (238, 256), (238, 257), (239, 256), (240, 256), (240, 257), (240, 264), (240, 265), (241, 256), (241, 264), (248, 256), (248, 257), (249, 256), (250, 256), (250, 257), (251, 256), (252, 256), (252, 257), (253, 256), (254, 256), (254, 257), (255, 256)]
def fullParents1 : List (Word × Word) := [(9, 33), (9, 65), (9, 97), (9, 113), (9, 129), (9, 161), (9, 193), (9, 225), (9, 241), (9, 257), (9, 289), (9, 321), (9, 353), (9, 369), (9, 385), (9, 417), (9, 449), (9, 481), (9, 497), (33, 65), (33, 73), (33, 77), (33, 129), (33, 137), (33, 193), (33, 201), (33, 205), (33, 257), (33, 265), (33, 321), (33, 329), (33, 333), (33, 385), (33, 393), (33, 449), (33, 457), (33, 461), (41, 65), (41, 129), (41, 193), (41, 257), (41, 321), (41, 385), (41, 449), (43, 65), (43, 129), (43, 193), (43, 257), (43, 321), (43, 385), (43, 449), (65, 129), (65, 137), (65, 161), (65, 169), (65, 171), (65, 257), (65, 265), (65, 289), (65, 297), (65, 299), (65, 385), (65, 393), (65, 417), (65, 425), (65, 427), (73, 129), (73, 161), (73, 257), (73, 289), (73, 385), (73, 417), (77, 129), (77, 161), (77, 257), (77, 289), (77, 385), (77, 417), (97, 129), (97, 137), (97, 257), (97, 265), (97, 385), (97, 393), (105, 129), (105, 257), (105, 385), (107, 129), (107, 257), (107, 385), (109, 129), (109, 257), (109, 385), (111, 129), (111, 257), (111, 385), (113, 129), (113, 137), (113, 257), (113, 265), (113, 385), (113, 393), (121, 129), (121, 257), (121, 385), (123, 129), (123, 257), (123, 385), (125, 129), (125, 257), (125, 385), (127, 129), (127, 257), (127, 385), (129, 257), (129, 265), (129, 289), (129, 297), (129, 299), (129, 321), (129, 329), (129, 333), (129, 353), (129, 361), (129, 363), (129, 365), (129, 367), (129, 369), (129, 377), (129, 379), (129, 381), (129, 383), (137, 257), (137, 289), (137, 321), (137, 353), (137, 369), (161, 257), (161, 265), (161, 321), (161, 329), (161, 333), (169, 257), (169, 321), (171, 257), (171, 321), (193, 257), (193, 265), (193, 289), (193, 297), (193, 299), (201, 257), (201, 289), (205, 257), (205, 289), (225, 257), (225, 265), (233, 257), (235, 257), (237, 257), (239, 257), (241, 257), (241, 265), (249, 257), (251, 257), (253, 257), (255, 257)]
def fullParents8 : List (Word × Word) := [(9, 40), (9, 42), (9, 72), (9, 76), (9, 104), (9, 106), (9, 108), (9, 110), (9, 120), (9, 122), (9, 124), (9, 126), (9, 136), (9, 168), (9, 170), (9, 200), (9, 204), (9, 232), (9, 234), (9, 236), (9, 238), (9, 248), (9, 250), (9, 252), (9, 254), (9, 264), (9, 296), (9, 298), (9, 328), (9, 332), (9, 360), (9, 362), (9, 364), (9, 366), (9, 376), (9, 378), (9, 380), (9, 382), (9, 392), (9, 424), (9, 426), (9, 456), (9, 460), (9, 488), (9, 490), (9, 492), (9, 494), (9, 504), (9, 506), (9, 508), (9, 510), (40, 72), (40, 73), (40, 76), (40, 77), (40, 136), (40, 137), (40, 200), (40, 201), (40, 204), (40, 205), (40, 264), (40, 265), (40, 328), (40, 329), (40, 332), (40, 333), (40, 392), (40, 393), (40, 456), (40, 457), (40, 460), (40, 461), (41, 72), (41, 76), (41, 136), (41, 200), (41, 204), (41, 264), (41, 328), (41, 332), (41, 392), (41, 456), (41, 460), (42, 72), (42, 73), (42, 76), (42, 77), (42, 136), (42, 137), (42, 200), (42, 201), (42, 204), (42, 205), (42, 264), (42, 265), (42, 328), (42, 329), (42, 332), (42, 333), (42, 392), (42, 393), (42, 456), (42, 457), (42, 460), (42, 461), (43, 72), (43, 76), (43, 136), (43, 200), (43, 204), (43, 264), (43, 328), (43, 332), (43, 392), (43, 456), (43, 460), (72, 136), (72, 137), (72, 168), (72, 169), (72, 170), (72, 171), (72, 264), (72, 265), (72, 296), (72, 297), (72, 298), (72, 299), (72, 392), (72, 393), (72, 424), (72, 425), (72, 426), (72, 427), (73, 136), (73, 168), (73, 170), (73, 264), (73, 296), (73, 298), (73, 392), (73, 424), (73, 426), (76, 136), (76, 137), (76, 168), (76, 169), (76, 170), (76, 171), (76, 264), (76, 265), (76, 296), (76, 297), (76, 298), (76, 299), (76, 392), (76, 393), (76, 424), (76, 425), (76, 426), (76, 427), (77, 136), (77, 168), (77, 170), (77, 264), (77, 296), (77, 298), (77, 392), (77, 424), (77, 426), (104, 136), (104, 137), (104, 264), (104, 265), (104, 392), (104, 393), (105, 136), (105, 264), (105, 392), (106, 136), (106, 137), (106, 264), (106, 265), (106, 392), (106, 393), (107, 136), (107, 264), (107, 392), (108, 136), (108, 137), (108, 264), (108, 265), (108, 392), (108, 393), (109, 136), (109, 264), (109, 392), (110, 136), (110, 137), (110, 264), (110, 265), (110, 392), (110, 393), (111, 136), (111, 264), (111, 392), (120, 136), (120, 137), (120, 264), (120, 265), (120, 392), (120, 393), (121, 136), (121, 264), (121, 392), (122, 136), (122, 137), (122, 264), (122, 265), (122, 392), (122, 393), (123, 136), (123, 264), (123, 392), (124, 136), (124, 137), (124, 264), (124, 265), (124, 392), (124, 393), (125, 136), (125, 264), (125, 392), (126, 136), (126, 137), (126, 264), (126, 265), (126, 392), (126, 393), (127, 136), (127, 264), (127, 392), (136, 264), (136, 265), (136, 296), (136, 297), (136, 298), (136, 299), (136, 328), (136, 329), (136, 332), (136, 333), (136, 360), (136, 361), (136, 362), (136, 363), (136, 364), (136, 365), (136, 366), (136, 367), (136, 376), (136, 377), (136, 378), (136, 379), (136, 380), (136, 381), (136, 382), (136, 383), (137, 264), (137, 296), (137, 298), (137, 328), (137, 332), (137, 360), (137, 362), (137, 364), (137, 366), (137, 376), (137, 378), (137, 380), (137, 382), (168, 264), (168, 265), (168, 328), (168, 329), (168, 332), (168, 333), (169, 264), (169, 328), (169, 332), (170, 264), (170, 265), (170, 328), (170, 329), (170, 332), (170, 333), (171, 264), (171, 328), (171, 332), (200, 264), (200, 265), (200, 296), (200, 297), (200, 298), (200, 299), (201, 264), (201, 296), (201, 298), (204, 264), (204, 265), (204, 296), (204, 297), (204, 298), (204, 299), (205, 264), (205, 296), (205, 298), (232, 264), (232, 265), (233, 264), (234, 264), (234, 265), (235, 264), (236, 264), (236, 265), (237, 264), (238, 264), (238, 265), (239, 264), (248, 264), (248, 265), (249, 264), (250, 264), (250, 265), (251, 264), (252, 264), (252, 265), (253, 264), (254, 264), (254, 265), (255, 264)]
def fullParents9 : List (Word × Word) := [(1, 8), (41, 73), (41, 77), (41, 137), (41, 201), (41, 205), (41, 265), (41, 329), (41, 333), (41, 393), (41, 457), (41, 461), (43, 73), (43, 77), (43, 137), (43, 201), (43, 205), (43, 265), (43, 329), (43, 333), (43, 393), (43, 457), (43, 461), (73, 137), (73, 169), (73, 171), (73, 265), (73, 297), (73, 299), (73, 393), (73, 425), (73, 427), (77, 137), (77, 169), (77, 171), (77, 265), (77, 297), (77, 299), (77, 393), (77, 425), (77, 427), (105, 137), (105, 265), (105, 393), (107, 137), (107, 265), (107, 393), (109, 137), (109, 265), (109, 393), (111, 137), (111, 265), (111, 393), (121, 137), (121, 265), (121, 393), (123, 137), (123, 265), (123, 393), (125, 137), (125, 265), (125, 393), (127, 137), (127, 265), (127, 393), (137, 265), (137, 297), (137, 299), (137, 329), (137, 333), (137, 361), (137, 363), (137, 365), (137, 367), (137, 377), (137, 379), (137, 381), (137, 383), (169, 265), (169, 329), (169, 333), (171, 265), (171, 329), (171, 333), (201, 265), (201, 297), (201, 299), (205, 265), (205, 297), (205, 299), (233, 265), (235, 265), (237, 265), (239, 265), (249, 265), (251, 265), (253, 265), (255, 265)]
def fullParents32 : List (Word × Word) := [(33, 40), (33, 42), (33, 96), (33, 104), (33, 106), (33, 108), (33, 110), (33, 112), (33, 120), (33, 122), (33, 124), (33, 126), (33, 160), (33, 168), (33, 170), (33, 224), (33, 232), (33, 234), (33, 236), (33, 238), (33, 240), (33, 248), (33, 250), (33, 252), (33, 254), (33, 288), (33, 296), (33, 298), (33, 352), (33, 360), (33, 362), (33, 364), (33, 366), (33, 368), (33, 376), (33, 378), (33, 380), (33, 382), (33, 416), (33, 424), (33, 426), (33, 480), (33, 488), (33, 490), (33, 492), (33, 494), (33, 496), (33, 504), (33, 506), (33, 508), (33, 510), (40, 96), (40, 97), (40, 112), (40, 113), (40, 160), (40, 161), (40, 224), (40, 225), (40, 240), (40, 241), (40, 288), (40, 289), (40, 352), (40, 353), (40, 368), (40, 369), (40, 416), (40, 417), (40, 480), (40, 481), (40, 496), (40, 497), (41, 96), (41, 112), (41, 160), (41, 224), (41, 240), (41, 288), (41, 352), (41, 368), (41, 416), (41, 480), (41, 496), (42, 96), (42, 97), (42, 112), (42, 113), (42, 160), (42, 161), (42, 224), (42, 225), (42, 240), (42, 241), (42, 288), (42, 289), (42, 352), (42, 353), (42, 368), (42, 369), (42, 416), (42, 417), (42, 480), (42, 481), (42, 496), (42, 497), (43, 96), (43, 112), (43, 160), (43, 224), (43, 240), (43, 288), (43, 352), (43, 368), (43, 416), (43, 480), (43, 496), (96, 160), (96, 161), (96, 168), (96, 169), (96, 170), (96, 171), (96, 288), (96, 289), (96, 296), (96, 297), (96, 298), (96, 299), (96, 416), (96, 417), (96, 424), (96, 425), (96, 426), (96, 427), (97, 160), (97, 168), (97, 170), (97, 288), (97, 296), (97, 298), (97, 416), (97, 424), (97, 426), (104, 160), (104, 161), (104, 288), (104, 289), (104, 416), (104, 417), (105, 160), (105, 288), (105, 416), (106, 160), (106, 161), (106, 288), (106, 289), (106, 416), (106, 417), (107, 160), (107, 288), (107, 416), (108, 160), (108, 161), (108, 288), (108, 289), (108, 416), (108, 417), (109, 160), (109, 288), (109, 416), (110, 160), (110, 161), (110, 288), (110, 289), (110, 416), (110, 417), (111, 160), (111, 288), (111, 416), (112, 160), (112, 161), (112, 168), (112, 169), (112, 170), (112, 171), (112, 288), (112, 289), (112, 296), (112, 297), (112, 298), (112, 299), (112, 416), (112, 417), (112, 424), (112, 425), (112, 426), (112, 427), (113, 160), (113, 168), (113, 170), (113, 288), (113, 296), (113, 298), (113, 416), (113, 424), (113, 426), (120, 160), (120, 161), (120, 288), (120, 289), (120, 416), (120, 417), (121, 160), (121, 288), (121, 416), (122, 160), (122, 161), (122, 288), (122, 289), (122, 416), (122, 417), (123, 160), (123, 288), (123, 416), (124, 160), (124, 161), (124, 288), (124, 289), (124, 416), (124, 417), (125, 160), (125, 288), (125, 416), (126, 160), (126, 161), (126, 288), (126, 289), (126, 416), (126, 417), (127, 160), (127, 288), (127, 416), (160, 288), (160, 289), (160, 296), (160, 297), (160, 298), (160, 299), (160, 352), (160, 353), (160, 360), (160, 361), (160, 362), (160, 363), (160, 364), (160, 365), (160, 366), (160, 367), (160, 368), (160, 369), (160, 376), (160, 377), (160, 378), (160, 379), (160, 380), (160, 381), (160, 382), (160, 383), (161, 288), (161, 296), (161, 298), (161, 352), (161, 360), (161, 362), (161, 364), (161, 366), (161, 368), (161, 376), (161, 378), (161, 380), (161, 382), (168, 288), (168, 289), (168, 352), (168, 353), (168, 368), (168, 369), (169, 288), (169, 352), (169, 368), (170, 288), (170, 289), (170, 352), (170, 353), (170, 368), (170, 369), (171, 288), (171, 352), (171, 368), (224, 288), (224, 289), (224, 296), (224, 297), (224, 298), (224, 299), (225, 288), (225, 296), (225, 298), (232, 288), (232, 289), (233, 288), (234, 288), (234, 289), (235, 288), (236, 288), (236, 289), (237, 288), (238, 288), (238, 289), (239, 288), (240, 288), (240, 289), (240, 296), (240, 297), (240, 298), (240, 299), (241, 288), (241, 296), (241, 298), (248, 288), (248, 289), (249, 288), (250, 288), (250, 289), (251, 288), (252, 288), (252, 289), (253, 288), (254, 288), (254, 289), (255, 288)]
def fullParents33 : List (Word × Word) := [(1, 32), (41, 97), (41, 113), (41, 161), (41, 225), (41, 241), (41, 289), (41, 353), (41, 369), (41, 417), (41, 481), (41, 497), (43, 97), (43, 113), (43, 161), (43, 225), (43, 241), (43, 289), (43, 353), (43, 369), (43, 417), (43, 481), (43, 497), (97, 161), (97, 169), (97, 171), (97, 289), (97, 297), (97, 299), (97, 417), (97, 425), (97, 427), (105, 161), (105, 289), (105, 417), (107, 161), (107, 289), (107, 417), (109, 161), (109, 289), (109, 417), (111, 161), (111, 289), (111, 417), (113, 161), (113, 169), (113, 171), (113, 289), (113, 297), (113, 299), (113, 417), (113, 425), (113, 427), (121, 161), (121, 289), (121, 417), (123, 161), (123, 289), (123, 417), (125, 161), (125, 289), (125, 417), (127, 161), (127, 289), (127, 417), (161, 289), (161, 297), (161, 299), (161, 353), (161, 361), (161, 363), (161, 365), (161, 367), (161, 369), (161, 377), (161, 379), (161, 381), (161, 383), (169, 289), (169, 353), (169, 369), (171, 289), (171, 353), (171, 369), (225, 289), (225, 297), (225, 299), (233, 289), (235, 289), (237, 289), (239, 289), (241, 289), (241, 297), (241, 299), (249, 289), (251, 289), (253, 289), (255, 289)]
def fullParents40 : List (Word × Word) := [(8, 32), (41, 42), (41, 104), (41, 106), (41, 108), (41, 110), (41, 120), (41, 122), (41, 124), (41, 126), (41, 168), (41, 170), (41, 232), (41, 234), (41, 236), (41, 238), (41, 248), (41, 250), (41, 252), (41, 254), (41, 296), (41, 298), (41, 360), (41, 362), (41, 364), (41, 366), (41, 376), (41, 378), (41, 380), (41, 382), (41, 424), (41, 426), (41, 488), (41, 490), (41, 492), (41, 494), (41, 504), (41, 506), (41, 508), (41, 510), (42, 104), (42, 105), (42, 108), (42, 109), (42, 120), (42, 121), (42, 124), (42, 125), (42, 168), (42, 169), (42, 232), (42, 233), (42, 236), (42, 237), (42, 248), (42, 249), (42, 252), (42, 253), (42, 296), (42, 297), (42, 360), (42, 361), (42, 364), (42, 365), (42, 376), (42, 377), (42, 380), (42, 381), (42, 424), (42, 425), (42, 488), (42, 489), (42, 492), (42, 493), (42, 504), (42, 505), (42, 508), (42, 509), (43, 104), (43, 108), (43, 120), (43, 124), (43, 168), (43, 232), (43, 236), (43, 248), (43, 252), (43, 296), (43, 360), (43, 364), (43, 376), (43, 380), (43, 424), (43, 488), (43, 492), (43, 504), (43, 508), (104, 168), (104, 169), (104, 170), (104, 171), (104, 296), (104, 297), (104, 298), (104, 299), (104, 424), (104, 425), (104, 426), (104, 427), (105, 168), (105, 170), (105, 296), (105, 298), (105, 424), (105, 426), (106, 168), (106, 169), (106, 296), (106, 297), (106, 424), (106, 425), (107, 168), (107, 296), (107, 424), (108, 168), (108, 169), (108, 170), (108, 171), (108, 296), (108, 297), (108, 298), (108, 299), (108, 424), (108, 425), (108, 426), (108, 427), (109, 168), (109, 170), (109, 296), (109, 298), (109, 424), (109, 426), (110, 168), (110, 169), (110, 296), (110, 297), (110, 424), (110, 425), (111, 168), (111, 296), (111, 424), (120, 168), (120, 169), (120, 170), (120, 171), (120, 296), (120, 297), (120, 298), (120, 299), (120, 424), (120, 425), (120, 426), (120, 427), (121, 168), (121, 170), (121, 296), (121, 298), (121, 424), (121, 426), (122, 168), (122, 169), (122, 296), (122, 297), (122, 424), (122, 425), (123, 168), (123, 296), (123, 424), (124, 168), (124, 169), (124, 170), (124, 171), (124, 296), (124, 297), (124, 298), (124, 299), (124, 424), (124, 425), (124, 426), (124, 427), (125, 168), (125, 170), (125, 296), (125, 298), (125, 424), (125, 426), (126, 168), (126, 169), (126, 296), (126, 297), (126, 424), (126, 425), (127, 168), (127, 296), (127, 424), (168, 296), (168, 297), (168, 298), (168, 299), (168, 360), (168, 361), (168, 362), (168, 363), (168, 364), (168, 365), (168, 366), (168, 367), (168, 376), (168, 377), (168, 378), (168, 379), (168, 380), (168, 381), (168, 382), (168, 383), (169, 296), (169, 298), (169, 360), (169, 362), (169, 364), (169, 366), (169, 376), (169, 378), (169, 380), (169, 382), (170, 296), (170, 297), (170, 360), (170, 361), (170, 364), (170, 365), (170, 376), (170, 377), (170, 380), (170, 381), (171, 296), (171, 360), (171, 364), (171, 376), (171, 380), (232, 296), (232, 297), (232, 298), (232, 299), (233, 296), (233, 298), (234, 296), (234, 297), (235, 296), (236, 296), (236, 297), (236, 298), (236, 299), (237, 296), (237, 298), (238, 296), (238, 297), (239, 296), (248, 296), (248, 297), (248, 298), (248, 299), (249, 296), (249, 298), (250, 296), (250, 297), (251, 296), (252, 296), (252, 297), (252, 298), (252, 299), (253, 296), (253, 298), (254, 296), (254, 297), (255, 296)]
def fullParents41 : List (Word × Word) := [(1, 40), (8, 33), (9, 32), (9, 33), (9, 40), (33, 40), (43, 105), (43, 109), (43, 121), (43, 125), (43, 169), (43, 233), (43, 237), (43, 249), (43, 253), (43, 297), (43, 361), (43, 365), (43, 377), (43, 381), (43, 425), (43, 489), (43, 493), (43, 505), (43, 509), (105, 169), (105, 171), (105, 297), (105, 299), (105, 425), (105, 427), (107, 169), (107, 297), (107, 425), (109, 169), (109, 171), (109, 297), (109, 299), (109, 425), (109, 427), (111, 169), (111, 297), (111, 425), (121, 169), (121, 171), (121, 297), (121, 299), (121, 425), (121, 427), (123, 169), (123, 297), (123, 425), (125, 169), (125, 171), (125, 297), (125, 299), (125, 425), (125, 427), (127, 169), (127, 297), (127, 425), (169, 297), (169, 299), (169, 361), (169, 363), (169, 365), (169, 367), (169, 377), (169, 379), (169, 381), (169, 383), (171, 297), (171, 361), (171, 365), (171, 377), (171, 381), (233, 297), (233, 299), (235, 297), (237, 297), (237, 299), (239, 297), (249, 297), (249, 299), (251, 297), (253, 297), (253, 299), (255, 297)]
def fullParents42 : List (Word × Word) := [(43, 106), (43, 110), (43, 122), (43, 126), (43, 170), (43, 234), (43, 238), (43, 250), (43, 254), (43, 298), (43, 362), (43, 366), (43, 378), (43, 382), (43, 426), (43, 490), (43, 494), (43, 506), (43, 510), (106, 170), (106, 171), (106, 298), (106, 299), (106, 426), (106, 427), (107, 170), (107, 298), (107, 426), (110, 170), (110, 171), (110, 298), (110, 299), (110, 426), (110, 427), (111, 170), (111, 298), (111, 426), (122, 170), (122, 171), (122, 298), (122, 299), (122, 426), (122, 427), (123, 170), (123, 298), (123, 426), (126, 170), (126, 171), (126, 298), (126, 299), (126, 426), (126, 427), (127, 170), (127, 298), (127, 426), (170, 298), (170, 299), (170, 362), (170, 363), (170, 366), (170, 367), (170, 378), (170, 379), (170, 382), (170, 383), (171, 298), (171, 362), (171, 366), (171, 378), (171, 382), (234, 298), (234, 299), (235, 298), (238, 298), (238, 299), (239, 298), (250, 298), (250, 299), (251, 298), (254, 298), (254, 299), (255, 298)]
def fullParents43 : List (Word × Word) := [(1, 42), (9, 42), (33, 42), (41, 42), (107, 171), (107, 299), (107, 427), (111, 171), (111, 299), (111, 427), (123, 171), (123, 299), (123, 427), (127, 171), (127, 299), (127, 427), (171, 299), (171, 363), (171, 367), (171, 379), (171, 383), (235, 299), (239, 299), (251, 299), (255, 299)]
def fullParents64 : List (Word × Word) := [(65, 72), (65, 76), (65, 96), (65, 104), (65, 106), (65, 108), (65, 110), (65, 112), (65, 120), (65, 122), (65, 124), (65, 126), (65, 192), (65, 200), (65, 204), (65, 224), (65, 232), (65, 234), (65, 236), (65, 238), (65, 240), (65, 248), (65, 250), (65, 252), (65, 254), (65, 320), (65, 328), (65, 332), (65, 352), (65, 360), (65, 362), (65, 364), (65, 366), (65, 368), (65, 376), (65, 378), (65, 380), (65, 382), (65, 448), (65, 456), (65, 460), (65, 480), (65, 488), (65, 490), (65, 492), (65, 494), (65, 496), (65, 504), (65, 506), (65, 508), (65, 510), (72, 96), (72, 97), (72, 112), (72, 113), (72, 192), (72, 193), (72, 224), (72, 225), (72, 240), (72, 241), (72, 320), (72, 321), (72, 352), (72, 353), (72, 368), (72, 369), (72, 448), (72, 449), (72, 480), (72, 481), (72, 496), (72, 497), (73, 96), (73, 112), (73, 192), (73, 224), (73, 240), (73, 320), (73, 352), (73, 368), (73, 448), (73, 480), (73, 496), (76, 96), (76, 97), (76, 112), (76, 113), (76, 192), (76, 193), (76, 224), (76, 225), (76, 240), (76, 241), (76, 320), (76, 321), (76, 352), (76, 353), (76, 368), (76, 369), (76, 448), (76, 449), (76, 480), (76, 481), (76, 496), (76, 497), (77, 96), (77, 112), (77, 192), (77, 224), (77, 240), (77, 320), (77, 352), (77, 368), (77, 448), (77, 480), (77, 496), (96, 192), (96, 193), (96, 200), (96, 201), (96, 204), (96, 205), (96, 320), (96, 321), (96, 328), (96, 329), (96, 332), (96, 333), (96, 448), (96, 449), (96, 456), (96, 457), (96, 460), (96, 461), (97, 192), (97, 200), (97, 204), (97, 320), (97, 328), (97, 332), (97, 448), (97, 456), (97, 460), (104, 192), (104, 193), (104, 320), (104, 321), (104, 448), (104, 449), (105, 192), (105, 320), (105, 448), (106, 192), (106, 193), (106, 320), (106, 321), (106, 448), (106, 449), (107, 192), (107, 320), (107, 448), (108, 192), (108, 193), (108, 320), (108, 321), (108, 448), (108, 449), (109, 192), (109, 320), (109, 448), (110, 192), (110, 193), (110, 320), (110, 321), (110, 448), (110, 449), (111, 192), (111, 320), (111, 448), (112, 192), (112, 193), (112, 200), (112, 201), (112, 204), (112, 205), (112, 320), (112, 321), (112, 328), (112, 329), (112, 332), (112, 333), (112, 448), (112, 449), (112, 456), (112, 457), (112, 460), (112, 461), (113, 192), (113, 200), (113, 204), (113, 320), (113, 328), (113, 332), (113, 448), (113, 456), (113, 460), (120, 192), (120, 193), (120, 320), (120, 321), (120, 448), (120, 449), (121, 192), (121, 320), (121, 448), (122, 192), (122, 193), (122, 320), (122, 321), (122, 448), (122, 449), (123, 192), (123, 320), (123, 448), (124, 192), (124, 193), (124, 320), (124, 321), (124, 448), (124, 449), (125, 192), (125, 320), (125, 448), (126, 192), (126, 193), (126, 320), (126, 321), (126, 448), (126, 449), (127, 192), (127, 320), (127, 448), (192, 320), (192, 321), (192, 328), (192, 329), (192, 332), (192, 333), (192, 352), (192, 353), (192, 360), (192, 361), (192, 362), (192, 363), (192, 364), (192, 365), (192, 366), (192, 367), (192, 368), (192, 369), (192, 376), (192, 377), (192, 378), (192, 379), (192, 380), (192, 381), (192, 382), (192, 383), (193, 320), (193, 328), (193, 332), (193, 352), (193, 360), (193, 362), (193, 364), (193, 366), (193, 368), (193, 376), (193, 378), (193, 380), (193, 382), (200, 320), (200, 321), (200, 352), (200, 353), (200, 368), (200, 369), (201, 320), (201, 352), (201, 368), (204, 320), (204, 321), (204, 352), (204, 353), (204, 368), (204, 369), (205, 320), (205, 352), (205, 368), (224, 320), (224, 321), (224, 328), (224, 329), (224, 332), (224, 333), (225, 320), (225, 328), (225, 332), (232, 320), (232, 321), (233, 320), (234, 320), (234, 321), (235, 320), (236, 320), (236, 321), (237, 320), (238, 320), (238, 321), (239, 320), (240, 320), (240, 321), (240, 328), (240, 329), (240, 332), (240, 333), (241, 320), (241, 328), (241, 332), (248, 320), (248, 321), (249, 320), (250, 320), (250, 321), (251, 320), (252, 320), (252, 321), (253, 320), (254, 320), (254, 321), (255, 320)]
def fullParents65 : List (Word × Word) := [(1, 64), (73, 97), (73, 113), (73, 193), (73, 225), (73, 241), (73, 321), (73, 353), (73, 369), (73, 449), (73, 481), (73, 497), (77, 97), (77, 113), (77, 193), (77, 225), (77, 241), (77, 321), (77, 353), (77, 369), (77, 449), (77, 481), (77, 497), (97, 193), (97, 201), (97, 205), (97, 321), (97, 329), (97, 333), (97, 449), (97, 457), (97, 461), (105, 193), (105, 321), (105, 449), (107, 193), (107, 321), (107, 449), (109, 193), (109, 321), (109, 449), (111, 193), (111, 321), (111, 449), (113, 193), (113, 201), (113, 205), (113, 321), (113, 329), (113, 333), (113, 449), (113, 457), (113, 461), (121, 193), (121, 321), (121, 449), (123, 193), (123, 321), (123, 449), (125, 193), (125, 321), (125, 449), (127, 193), (127, 321), (127, 449), (193, 321), (193, 329), (193, 333), (193, 353), (193, 361), (193, 363), (193, 365), (193, 367), (193, 369), (193, 377), (193, 379), (193, 381), (193, 383), (201, 321), (201, 353), (201, 369), (205, 321), (205, 353), (205, 369), (225, 321), (225, 329), (225, 333), (233, 321), (235, 321), (237, 321), (239, 321), (241, 321), (241, 329), (241, 333), (249, 321), (251, 321), (253, 321), (255, 321)]
def fullParents72 : List (Word × Word) := [(8, 64), (73, 76), (73, 104), (73, 106), (73, 108), (73, 110), (73, 120), (73, 122), (73, 124), (73, 126), (73, 200), (73, 204), (73, 232), (73, 234), (73, 236), (73, 238), (73, 248), (73, 250), (73, 252), (73, 254), (73, 328), (73, 332), (73, 360), (73, 362), (73, 364), (73, 366), (73, 376), (73, 378), (73, 380), (73, 382), (73, 456), (73, 460), (73, 488), (73, 490), (73, 492), (73, 494), (73, 504), (73, 506), (73, 508), (73, 510), (76, 104), (76, 105), (76, 106), (76, 107), (76, 120), (76, 121), (76, 122), (76, 123), (76, 200), (76, 201), (76, 232), (76, 233), (76, 234), (76, 235), (76, 248), (76, 249), (76, 250), (76, 251), (76, 328), (76, 329), (76, 360), (76, 361), (76, 362), (76, 363), (76, 376), (76, 377), (76, 378), (76, 379), (76, 456), (76, 457), (76, 488), (76, 489), (76, 490), (76, 491), (76, 504), (76, 505), (76, 506), (76, 507), (77, 104), (77, 106), (77, 120), (77, 122), (77, 200), (77, 232), (77, 234), (77, 248), (77, 250), (77, 328), (77, 360), (77, 362), (77, 376), (77, 378), (77, 456), (77, 488), (77, 490), (77, 504), (77, 506), (104, 200), (104, 201), (104, 204), (104, 205), (104, 328), (104, 329), (104, 332), (104, 333), (104, 456), (104, 457), (104, 460), (104, 461), (105, 200), (105, 204), (105, 328), (105, 332), (105, 456), (105, 460), (106, 200), (106, 201), (106, 204), (106, 205), (106, 328), (106, 329), (106, 332), (106, 333), (106, 456), (106, 457), (106, 460), (106, 461), (107, 200), (107, 204), (107, 328), (107, 332), (107, 456), (107, 460), (108, 200), (108, 201), (108, 328), (108, 329), (108, 456), (108, 457), (109, 200), (109, 328), (109, 456), (110, 200), (110, 201), (110, 328), (110, 329), (110, 456), (110, 457), (111, 200), (111, 328), (111, 456), (120, 200), (120, 201), (120, 204), (120, 205), (120, 328), (120, 329), (120, 332), (120, 333), (120, 456), (120, 457), (120, 460), (120, 461), (121, 200), (121, 204), (121, 328), (121, 332), (121, 456), (121, 460), (122, 200), (122, 201), (122, 204), (122, 205), (122, 328), (122, 329), (122, 332), (122, 333), (122, 456), (122, 457), (122, 460), (122, 461), (123, 200), (123, 204), (123, 328), (123, 332), (123, 456), (123, 460), (124, 200), (124, 201), (124, 328), (124, 329), (124, 456), (124, 457), (125, 200), (125, 328), (125, 456), (126, 200), (126, 201), (126, 328), (126, 329), (126, 456), (126, 457), (127, 200), (127, 328), (127, 456), (200, 328), (200, 329), (200, 332), (200, 333), (200, 360), (200, 361), (200, 362), (200, 363), (200, 364), (200, 365), (200, 366), (200, 367), (200, 376), (200, 377), (200, 378), (200, 379), (200, 380), (200, 381), (200, 382), (200, 383), (201, 328), (201, 332), (201, 360), (201, 362), (201, 364), (201, 366), (201, 376), (201, 378), (201, 380), (201, 382), (204, 328), (204, 329), (204, 360), (204, 361), (204, 362), (204, 363), (204, 376), (204, 377), (204, 378), (204, 379), (205, 328), (205, 360), (205, 362), (205, 376), (205, 378), (232, 328), (232, 329), (232, 332), (232, 333), (233, 328), (233, 332), (234, 328), (234, 329), (234, 332), (234, 333), (235, 328), (235, 332), (236, 328), (236, 329), (237, 328), (238, 328), (238, 329), (239, 328), (248, 328), (248, 329), (248, 332), (248, 333), (249, 328), (249, 332), (250, 328), (250, 329), (250, 332), (250, 333), (251, 328), (251, 332), (252, 328), (252, 329), (253, 328), (254, 328), (254, 329), (255, 328)]
def fullParents73 : List (Word × Word) := [(1, 72), (8, 65), (9, 64), (9, 65), (9, 72), (65, 72), (77, 105), (77, 107), (77, 121), (77, 123), (77, 201), (77, 233), (77, 235), (77, 249), (77, 251), (77, 329), (77, 361), (77, 363), (77, 377), (77, 379), (77, 457), (77, 489), (77, 491), (77, 505), (77, 507), (105, 201), (105, 205), (105, 329), (105, 333), (105, 457), (105, 461), (107, 201), (107, 205), (107, 329), (107, 333), (107, 457), (107, 461), (109, 201), (109, 329), (109, 457), (111, 201), (111, 329), (111, 457), (121, 201), (121, 205), (121, 329), (121, 333), (121, 457), (121, 461), (123, 201), (123, 205), (123, 329), (123, 333), (123, 457), (123, 461), (125, 201), (125, 329), (125, 457), (127, 201), (127, 329), (127, 457), (201, 329), (201, 333), (201, 361), (201, 363), (201, 365), (201, 367), (201, 377), (201, 379), (201, 381), (201, 383), (205, 329), (205, 361), (205, 363), (205, 377), (205, 379), (233, 329), (233, 333), (235, 329), (235, 333), (237, 329), (239, 329), (249, 329), (249, 333), (251, 329), (251, 333), (253, 329), (255, 329)]
def fullParents76 : List (Word × Word) := [(77, 108), (77, 110), (77, 124), (77, 126), (77, 204), (77, 236), (77, 238), (77, 252), (77, 254), (77, 332), (77, 364), (77, 366), (77, 380), (77, 382), (77, 460), (77, 492), (77, 494), (77, 508), (77, 510), (108, 204), (108, 205), (108, 332), (108, 333), (108, 460), (108, 461), (109, 204), (109, 332), (109, 460), (110, 204), (110, 205), (110, 332), (110, 333), (110, 460), (110, 461), (111, 204), (111, 332), (111, 460), (124, 204), (124, 205), (124, 332), (124, 333), (124, 460), (124, 461), (125, 204), (125, 332), (125, 460), (126, 204), (126, 205), (126, 332), (126, 333), (126, 460), (126, 461), (127, 204), (127, 332), (127, 460), (204, 332), (204, 333), (204, 364), (204, 365), (204, 366), (204, 367), (204, 380), (204, 381), (204, 382), (204, 383), (205, 332), (205, 364), (205, 366), (205, 380), (205, 382), (236, 332), (236, 333), (237, 332), (238, 332), (238, 333), (239, 332), (252, 332), (252, 333), (253, 332), (254, 332), (254, 333), (255, 332)]
def fullParents77 : List (Word × Word) := [(1, 76), (9, 76), (65, 76), (73, 76), (109, 205), (109, 333), (109, 461), (111, 205), (111, 333), (111, 461), (125, 205), (125, 333), (125, 461), (127, 205), (127, 333), (127, 461), (205, 333), (205, 365), (205, 367), (205, 381), (205, 383), (237, 333), (239, 333), (253, 333), (255, 333)]
def fullParents96 : List (Word × Word) := [(32, 64), (97, 104), (97, 106), (97, 108), (97, 110), (97, 112), (97, 120), (97, 122), (97, 124), (97, 126), (97, 224), (97, 232), (97, 234), (97, 236), (97, 238), (97, 240), (97, 248), (97, 250), (97, 252), (97, 254), (97, 352), (97, 360), (97, 362), (97, 364), (97, 366), (97, 368), (97, 376), (97, 378), (97, 380), (97, 382), (97, 480), (97, 488), (97, 490), (97, 492), (97, 494), (97, 496), (97, 504), (97, 506), (97, 508), (97, 510), (104, 112), (104, 113), (104, 224), (104, 225), (104, 240), (104, 241), (104, 352), (104, 353), (104, 368), (104, 369), (104, 480), (104, 481), (104, 496), (104, 497), (105, 112), (105, 224), (105, 240), (105, 352), (105, 368), (105, 480), (105, 496), (106, 112), (106, 113), (106, 224), (106, 225), (106, 240), (106, 241), (106, 352), (106, 353), (106, 368), (106, 369), (106, 480), (106, 481), (106, 496), (106, 497), (107, 112), (107, 224), (107, 240), (107, 352), (107, 368), (107, 480), (107, 496), (108, 112), (108, 113), (108, 224), (108, 225), (108, 240), (108, 241), (108, 352), (108, 353), (108, 368), (108, 369), (108, 480), (108, 481), (108, 496), (108, 497), (109, 112), (109, 224), (109, 240), (109, 352), (109, 368), (109, 480), (109, 496), (110, 112), (110, 113), (110, 224), (110, 225), (110, 240), (110, 241), (110, 352), (110, 353), (110, 368), (110, 369), (110, 480), (110, 481), (110, 496), (110, 497), (111, 112), (111, 224), (111, 240), (111, 352), (111, 368), (111, 480), (111, 496), (112, 224), (112, 225), (112, 232), (112, 233), (112, 234), (112, 235), (112, 236), (112, 237), (112, 238), (112, 239), (112, 352), (112, 353), (112, 360), (112, 361), (112, 362), (112, 363), (112, 364), (112, 365), (112, 366), (112, 367), (112, 480), (112, 481), (112, 488), (112, 489), (112, 490), (112, 491), (112, 492), (112, 493), (112, 494), (112, 495), (113, 224), (113, 232), (113, 234), (113, 236), (113, 238), (113, 352), (113, 360), (113, 362), (113, 364), (113, 366), (113, 480), (113, 488), (113, 490), (113, 492), (113, 494), (120, 224), (120, 225), (120, 352), (120, 353), (120, 480), (120, 481), (121, 224), (121, 352), (121, 480), (122, 224), (122, 225), (122, 352), (122, 353), (122, 480), (122, 481), (123, 224), (123, 352), (123, 480), (124, 224), (124, 225), (124, 352), (124, 353), (124, 480), (124, 481), (125, 224), (125, 352), (125, 480), (126, 224), (126, 225), (126, 352), (126, 353), (126, 480), (126, 481), (127, 224), (127, 352), (127, 480), (224, 352), (224, 353), (224, 360), (224, 361), (224, 362), (224, 363), (224, 364), (224, 365), (224, 366), (224, 367), (224, 368), (224, 369), (224, 376), (224, 377), (224, 378), (224, 379), (224, 380), (224, 381), (224, 382), (224, 383), (225, 352), (225, 360), (225, 362), (225, 364), (225, 366), (225, 368), (225, 376), (225, 378), (225, 380), (225, 382), (232, 352), (232, 353), (232, 368), (232, 369), (233, 352), (233, 368), (234, 352), (234, 353), (234, 368), (234, 369), (235, 352), (235, 368), (236, 352), (236, 353), (236, 368), (236, 369), (237, 352), (237, 368), (238, 352), (238, 353), (238, 368), (238, 369), (239, 352), (239, 368), (240, 352), (240, 353), (240, 360), (240, 361), (240, 362), (240, 363), (240, 364), (240, 365), (240, 366), (240, 367), (241, 352), (241, 360), (241, 362), (241, 364), (241, 366), (248, 352), (248, 353), (249, 352), (250, 352), (250, 353), (251, 352), (252, 352), (252, 353), (253, 352), (254, 352), (254, 353), (255, 352)]
def fullParents97 : List (Word × Word) := [(1, 96), (32, 65), (33, 64), (33, 65), (33, 96), (65, 96), (105, 113), (105, 225), (105, 241), (105, 353), (105, 369), (105, 481), (105, 497), (107, 113), (107, 225), (107, 241), (107, 353), (107, 369), (107, 481), (107, 497), (109, 113), (109, 225), (109, 241), (109, 353), (109, 369), (109, 481), (109, 497), (111, 113), (111, 225), (111, 241), (111, 353), (111, 369), (111, 481), (111, 497), (113, 225), (113, 233), (113, 235), (113, 237), (113, 239), (113, 353), (113, 361), (113, 363), (113, 365), (113, 367), (113, 481), (113, 489), (113, 491), (113, 493), (113, 495), (121, 225), (121, 353), (121, 481), (123, 225), (123, 353), (123, 481), (125, 225), (125, 353), (125, 481), (127, 225), (127, 353), (127, 481), (225, 353), (225, 361), (225, 363), (225, 365), (225, 367), (225, 369), (225, 377), (225, 379), (225, 381), (225, 383), (233, 353), (233, 369), (235, 353), (235, 369), (237, 353), (237, 369), (239, 353), (239, 369), (241, 353), (241, 361), (241, 363), (241, 365), (241, 367), (249, 353), (251, 353), (253, 353), (255, 353)]
def fullParents104 : List (Word × Word) := [(8, 96), (32, 72), (40, 64), (40, 72), (40, 96), (72, 96), (105, 106), (105, 108), (105, 110), (105, 120), (105, 122), (105, 124), (105, 126), (105, 232), (105, 234), (105, 236), (105, 238), (105, 248), (105, 250), (105, 252), (105, 254), (105, 360), (105, 362), (105, 364), (105, 366), (105, 376), (105, 378), (105, 380), (105, 382), (105, 488), (105, 490), (105, 492), (105, 494), (105, 504), (105, 506), (105, 508), (105, 510), (106, 108), (106, 109), (106, 120), (106, 121), (106, 124), (106, 125), (106, 232), (106, 233), (106, 236), (106, 237), (106, 248), (106, 249), (106, 252), (106, 253), (106, 360), (106, 361), (106, 364), (106, 365), (106, 376), (106, 377), (106, 380), (106, 381), (106, 488), (106, 489), (106, 492), (106, 493), (106, 504), (106, 505), (106, 508), (106, 509), (107, 108), (107, 120), (107, 124), (107, 232), (107, 236), (107, 248), (107, 252), (107, 360), (107, 364), (107, 376), (107, 380), (107, 488), (107, 492), (107, 504), (107, 508), (108, 120), (108, 121), (108, 122), (108, 123), (108, 232), (108, 233), (108, 234), (108, 235), (108, 248), (108, 249), (108, 250), (108, 251), (108, 360), (108, 361), (108, 362), (108, 363), (108, 376), (108, 377), (108, 378), (108, 379), (108, 488), (108, 489), (108, 490), (108, 491), (108, 504), (108, 505), (108, 506), (108, 507), (109, 120), (109, 122), (109, 232), (109, 234), (109, 248), (109, 250), (109, 360), (109, 362), (109, 376), (109, 378), (109, 488), (109, 490), (109, 504), (109, 506), (110, 120), (110, 121), (110, 232), (110, 233), (110, 248), (110, 249), (110, 360), (110, 361), (110, 376), (110, 377), (110, 488), (110, 489), (110, 504), (110, 505), (111, 120), (111, 232), (111, 248), (111, 360), (111, 376), (111, 488), (111, 504), (120, 232), (120, 233), (120, 234), (120, 235), (120, 236), (120, 237), (120, 238), (120, 239), (120, 360), (120, 361), (120, 362), (120, 363), (120, 364), (120, 365), (120, 366), (120, 367), (120, 488), (120, 489), (120, 490), (120, 491), (120, 492), (120, 493), (120, 494), (120, 495), (121, 232), (121, 234), (121, 236), (121, 238), (121, 360), (121, 362), (121, 364), (121, 366), (121, 488), (121, 490), (121, 492), (121, 494), (122, 232), (122, 233), (122, 236), (122, 237), (122, 360), (122, 361), (122, 364), (122, 365), (122, 488), (122, 489), (122, 492), (122, 493), (123, 232), (123, 236), (123, 360), (123, 364), (123, 488), (123, 492), (124, 232), (124, 233), (124, 234), (124, 235), (124, 360), (124, 361), (124, 362), (124, 363), (124, 488), (124, 489), (124, 490), (124, 491), (125, 232), (125, 234), (125, 360), (125, 362), (125, 488), (125, 490), (126, 232), (126, 233), (126, 360), (126, 361), (126, 488), (126, 489), (127, 232), (127, 360), (127, 488), (232, 360), (232, 361), (232, 362), (232, 363), (232, 364), (232, 365), (232, 366), (232, 367), (232, 376), (232, 377), (232, 378), (232, 379), (232, 380), (232, 381), (232, 382), (232, 383), (233, 360), (233, 362), (233, 364), (233, 366), (233, 376), (233, 378), (233, 380), (233, 382), (234, 360), (234, 361), (234, 364), (234, 365), (234, 376), (234, 377), (234, 380), (234, 381), (235, 360), (235, 364), (235, 376), (235, 380), (236, 360), (236, 361), (236, 362), (236, 363), (236, 376), (236, 377), (236, 378), (236, 379), (237, 360), (237, 362), (237, 376), (237, 378), (238, 360), (238, 361), (238, 376), (238, 377), (239, 360), (239, 376), (248, 360), (248, 361), (248, 362), (248, 363), (248, 364), (248, 365), (248, 366), (248, 367), (249, 360), (249, 362), (249, 364), (249, 366), (250, 360), (250, 361), (250, 364), (250, 365), (251, 360), (251, 364), (252, 360), (252, 361), (252, 362), (252, 363), (253, 360), (253, 362), (254, 360), (254, 361), (255, 360)]
def fullParents105 : List (Word × Word) := [(1, 104), (8, 97), (9, 96), (9, 97), (9, 104), (32, 73), (33, 72), (33, 73), (33, 104), (40, 65), (40, 73), (40, 97), (41, 64), (41, 65), (41, 72), (41, 73), (41, 96), (41, 97), (41, 104), (65, 104), (72, 97), (73, 96), (73, 97), (73, 104), (97, 104), (107, 109), (107, 121), (107, 125), (107, 233), (107, 237), (107, 249), (107, 253), (107, 361), (107, 365), (107, 377), (107, 381), (107, 489), (107, 493), (107, 505), (107, 509), (109, 121), (109, 123), (109, 233), (109, 235), (109, 249), (109, 251), (109, 361), (109, 363), (109, 377), (109, 379), (109, 489), (109, 491), (109, 505), (109, 507), (111, 121), (111, 233), (111, 249), (111, 361), (111, 377), (111, 489), (111, 505), (121, 233), (121, 235), (121, 237), (121, 239), (121, 361), (121, 363), (121, 365), (121, 367), (121, 489), (121, 491), (121, 493), (121, 495), (123, 233), (123, 237), (123, 361), (123, 365), (123, 489), (123, 493), (125, 233), (125, 235), (125, 361), (125, 363), (125, 489), (125, 491), (127, 233), (127, 361), (127, 489), (233, 361), (233, 363), (233, 365), (233, 367), (233, 377), (233, 379), (233, 381), (233, 383), (235, 361), (235, 365), (235, 377), (235, 381), (237, 361), (237, 363), (237, 377), (237, 379), (239, 361), (239, 377), (249, 361), (249, 363), (249, 365), (249, 367), (251, 361), (251, 365), (253, 361), (253, 363), (255, 361)]
def fullParents106 : List (Word × Word) := [(42, 64), (42, 72), (42, 96), (42, 104), (107, 110), (107, 122), (107, 126), (107, 234), (107, 238), (107, 250), (107, 254), (107, 362), (107, 366), (107, 378), (107, 382), (107, 490), (107, 494), (107, 506), (107, 510), (110, 122), (110, 123), (110, 234), (110, 235), (110, 250), (110, 251), (110, 362), (110, 363), (110, 378), (110, 379), (110, 490), (110, 491), (110, 506), (110, 507), (111, 122), (111, 234), (111, 250), (111, 362), (111, 378), (111, 490), (111, 506), (122, 234), (122, 235), (122, 238), (122, 239), (122, 362), (122, 363), (122, 366), (122, 367), (122, 490), (122, 491), (122, 494), (122, 495), (123, 234), (123, 238), (123, 362), (123, 366), (123, 490), (123, 494), (126, 234), (126, 235), (126, 362), (126, 363), (126, 490), (126, 491), (127, 234), (127, 362), (127, 490), (234, 362), (234, 363), (234, 366), (234, 367), (234, 378), (234, 379), (234, 382), (234, 383), (235, 362), (235, 366), (235, 378), (235, 382), (238, 362), (238, 363), (238, 378), (238, 379), (239, 362), (239, 378), (250, 362), (250, 363), (250, 366), (250, 367), (251, 362), (251, 366), (254, 362), (254, 363), (255, 362)]
def fullParents107 : List (Word × Word) := [(1, 106), (9, 106), (33, 106), (41, 106), (42, 65), (42, 73), (42, 97), (42, 105), (43, 64), (43, 65), (43, 72), (43, 73), (43, 96), (43, 97), (43, 104), (43, 105), (43, 106), (65, 106), (73, 106), (97, 106), (105, 106), (111, 123), (111, 235), (111, 251), (111, 363), (111, 379), (111, 491), (111, 507), (123, 235), (123, 239), (123, 363), (123, 367), (123, 491), (123, 495), (127, 235), (127, 363), (127, 491), (235, 363), (235, 367), (235, 379), (235, 383), (239, 363), (239, 379), (251, 363), (251, 367), (255, 363)]
def fullParents108 : List (Word × Word) := [(32, 76), (40, 76), (76, 96), (76, 104), (109, 110), (109, 124), (109, 126), (109, 236), (109, 238), (109, 252), (109, 254), (109, 364), (109, 366), (109, 380), (109, 382), (109, 492), (109, 494), (109, 508), (109, 510), (110, 124), (110, 125), (110, 236), (110, 237), (110, 252), (110, 253), (110, 364), (110, 365), (110, 380), (110, 381), (110, 492), (110, 493), (110, 508), (110, 509), (111, 124), (111, 236), (111, 252), (111, 364), (111, 380), (111, 492), (111, 508), (124, 236), (124, 237), (124, 238), (124, 239), (124, 364), (124, 365), (124, 366), (124, 367), (124, 492), (124, 493), (124, 494), (124, 495), (125, 236), (125, 238), (125, 364), (125, 366), (125, 492), (125, 494), (126, 236), (126, 237), (126, 364), (126, 365), (126, 492), (126, 493), (127, 236), (127, 364), (127, 492), (236, 364), (236, 365), (236, 366), (236, 367), (236, 380), (236, 381), (236, 382), (236, 383), (237, 364), (237, 366), (237, 380), (237, 382), (238, 364), (238, 365), (238, 380), (238, 381), (239, 364), (239, 380), (252, 364), (252, 365), (252, 366), (252, 367), (253, 364), (253, 366), (254, 364), (254, 365), (255, 364)]
def fullParents109 : List (Word × Word) := [(1, 108), (9, 108), (32, 77), (33, 76), (33, 77), (33, 108), (40, 77), (41, 76), (41, 77), (41, 108), (65, 108), (73, 108), (76, 97), (76, 105), (77, 96), (77, 97), (77, 104), (77, 105), (77, 108), (97, 108), (105, 108), (111, 125), (111, 237), (111, 253), (111, 365), (111, 381), (111, 493), (111, 509), (125, 237), (125, 239), (125, 365), (125, 367), (125, 493), (125, 495), (127, 237), (127, 365), (127, 493), (237, 365), (237, 367), (237, 381), (237, 383), (239, 365), (239, 381), (253, 365), (253, 367), (255, 365)]
def fullParents110 : List (Word × Word) := [(42, 76), (42, 108), (76, 106), (106, 108), (111, 126), (111, 238), (111, 254), (111, 366), (111, 382), (111, 494), (111, 510), (126, 238), (126, 239), (126, 366), (126, 367), (126, 494), (126, 495), (127, 238), (127, 366), (127, 494), (238, 366), (238, 367), (238, 382), (238, 383), (239, 366), (239, 382), (254, 366), (254, 367), (255, 366)]
def fullParents111 : List (Word × Word) := [(1, 110), (9, 110), (33, 110), (41, 110), (42, 77), (42, 109), (43, 76), (43, 77), (43, 108), (43, 109), (43, 110), (65, 110), (73, 110), (76, 107), (77, 106), (77, 107), (77, 110), (97, 110), (105, 110), (106, 109), (107, 108), (107, 109), (107, 110), (109, 110), (127, 239), (127, 367), (127, 495), (239, 367), (239, 383), (255, 367)]
def fullParents112 : List (Word × Word) := [(113, 120), (113, 122), (113, 124), (113, 126), (113, 240), (113, 248), (113, 250), (113, 252), (113, 254), (113, 368), (113, 376), (113, 378), (113, 380), (113, 382), (113, 496), (113, 504), (113, 506), (113, 508), (113, 510), (120, 240), (120, 241), (120, 368), (120, 369), (120, 496), (120, 497), (121, 240), (121, 368), (121, 496), (122, 240), (122, 241), (122, 368), (122, 369), (122, 496), (122, 497), (123, 240), (123, 368), (123, 496), (124, 240), (124, 241), (124, 368), (124, 369), (124, 496), (124, 497), (125, 240), (125, 368), (125, 496), (126, 240), (126, 241), (126, 368), (126, 369), (126, 496), (126, 497), (127, 240), (127, 368), (127, 496), (240, 368), (240, 369), (240, 376), (240, 377), (240, 378), (240, 379), (240, 380), (240, 381), (240, 382), (240, 383), (241, 368), (241, 376), (241, 378), (241, 380), (241, 382), (248, 368), (248, 369), (249, 368), (250, 368), (250, 369), (251, 368), (252, 368), (252, 369), (253, 368), (254, 368), (254, 369), (255, 368)]
def fullParents113 : List (Word × Word) := [(1, 112), (33, 112), (65, 112), (97, 112), (121, 241), (121, 369), (121, 497), (123, 241), (123, 369), (123, 497), (125, 241), (125, 369), (125, 497), (127, 241), (127, 369), (127, 497), (241, 369), (241, 377), (241, 379), (241, 381), (241, 383), (249, 369), (251, 369), (253, 369), (255, 369)]
def fullParents120 : List (Word × Word) := [(8, 112), (40, 112), (72, 112), (104, 112), (121, 122), (121, 124), (121, 126), (121, 248), (121, 250), (121, 252), (121, 254), (121, 376), (121, 378), (121, 380), (121, 382), (121, 504), (121, 506), (121, 508), (121, 510), (122, 124), (122, 125), (122, 248), (122, 249), (122, 252), (122, 253), (122, 376), (122, 377), (122, 380), (122, 381), (122, 504), (122, 505), (122, 508), (122, 509), (123, 124), (123, 248), (123, 252), (123, 376), (123, 380), (123, 504), (123, 508), (124, 248), (124, 249), (124, 250), (124, 251), (124, 376), (124, 377), (124, 378), (124, 379), (124, 504), (124, 505), (124, 506), (124, 507), (125, 248), (125, 250), (125, 376), (125, 378), (125, 504), (125, 506), (126, 248), (126, 249), (126, 376), (126, 377), (126, 504), (126, 505), (127, 248), (127, 376), (127, 504), (248, 376), (248, 377), (248, 378), (248, 379), (248, 380), (248, 381), (248, 382), (248, 383), (249, 376), (249, 378), (249, 380), (249, 382), (250, 376), (250, 377), (250, 380), (250, 381), (251, 376), (251, 380), (252, 376), (252, 377), (252, 378), (252, 379), (253, 376), (253, 378), (254, 376), (254, 377), (255, 376)]
def fullParents121 : List (Word × Word) := [(1, 120), (8, 113), (9, 112), (9, 113), (9, 120), (33, 120), (40, 113), (41, 112), (41, 113), (41, 120), (65, 120), (72, 113), (73, 112), (73, 113), (73, 120), (97, 120), (104, 113), (105, 112), (105, 113), (105, 120), (113, 120), (123, 125), (123, 249), (123, 253), (123, 377), (123, 381), (123, 505), (123, 509), (125, 249), (125, 251), (125, 377), (125, 379), (125, 505), (125, 507), (127, 249), (127, 377), (127, 505), (249, 377), (249, 379), (249, 381), (249, 383), (251, 377), (251, 381), (253, 377), (253, 379), (255, 377)]
def fullParents122 : List (Word × Word) := [(42, 112), (42, 120), (106, 112), (106, 120), (123, 126), (123, 250), (123, 254), (123, 378), (123, 382), (123, 506), (123, 510), (126, 250), (126, 251), (126, 378), (126, 379), (126, 506), (126, 507), (127, 250), (127, 378), (127, 506), (250, 378), (250, 379), (250, 382), (250, 383), (251, 378), (251, 382), (254, 378), (254, 379), (255, 378)]
def fullParents123 : List (Word × Word) := [(1, 122), (9, 122), (33, 122), (41, 122), (42, 113), (42, 121), (43, 112), (43, 113), (43, 120), (43, 121), (43, 122), (65, 122), (73, 122), (97, 122), (105, 122), (106, 113), (106, 121), (107, 112), (107, 113), (107, 120), (107, 121), (107, 122), (113, 122), (121, 122), (127, 251), (127, 379), (127, 507), (251, 379), (251, 383), (255, 379)]
def fullParents124 : List (Word × Word) := [(76, 112), (76, 120), (108, 112), (108, 120), (125, 126), (125, 252), (125, 254), (125, 380), (125, 382), (125, 508), (125, 510), (126, 252), (126, 253), (126, 380), (126, 381), (126, 508), (126, 509), (127, 252), (127, 380), (127, 508), (252, 380), (252, 381), (252, 382), (252, 383), (253, 380), (253, 382), (254, 380), (254, 381), (255, 380)]
def fullParents125 : List (Word × Word) := [(1, 124), (9, 124), (33, 124), (41, 124), (65, 124), (73, 124), (76, 113), (76, 121), (77, 112), (77, 113), (77, 120), (77, 121), (77, 124), (97, 124), (105, 124), (108, 113), (108, 121), (109, 112), (109, 113), (109, 120), (109, 121), (109, 124), (113, 124), (121, 124), (127, 253), (127, 381), (127, 509), (253, 381), (253, 383), (255, 381)]
def fullParents126 : List (Word × Word) := [(42, 124), (76, 122), (106, 124), (108, 122), (110, 112), (110, 120), (110, 122), (110, 124), (122, 124), (127, 254), (127, 382), (127, 510), (254, 382), (254, 383), (255, 382)]
def fullParents127 : List (Word × Word) := [(1, 126), (9, 126), (33, 126), (41, 126), (42, 125), (43, 124), (43, 125), (43, 126), (65, 126), (73, 126), (76, 123), (77, 122), (77, 123), (77, 126), (97, 126), (105, 126), (106, 125), (107, 124), (107, 125), (107, 126), (108, 123), (109, 122), (109, 123), (109, 126), (110, 113), (110, 121), (110, 123), (110, 125), (111, 112), (111, 113), (111, 120), (111, 121), (111, 122), (111, 123), (111, 124), (111, 125), (111, 126), (113, 126), (121, 126), (122, 125), (123, 124), (123, 125), (123, 126), (125, 126), (255, 383)]
def fullParents128 : List (Word × Word) := [(129, 136), (129, 160), (129, 168), (129, 170), (129, 192), (129, 200), (129, 204), (129, 224), (129, 232), (129, 234), (129, 236), (129, 238), (129, 240), (129, 248), (129, 250), (129, 252), (129, 254), (129, 384), (129, 392), (129, 416), (129, 424), (129, 426), (129, 448), (129, 456), (129, 460), (129, 480), (129, 488), (129, 490), (129, 492), (129, 494), (129, 496), (129, 504), (129, 506), (129, 508), (129, 510), (136, 160), (136, 161), (136, 192), (136, 193), (136, 224), (136, 225), (136, 240), (136, 241), (136, 384), (136, 385), (136, 416), (136, 417), (136, 448), (136, 449), (136, 480), (136, 481), (136, 496), (136, 497), (137, 160), (137, 192), (137, 224), (137, 240), (137, 384), (137, 416), (137, 448), (137, 480), (137, 496), (160, 192), (160, 193), (160, 200), (160, 201), (160, 204), (160, 205), (160, 384), (160, 385), (160, 392), (160, 393), (160, 448), (160, 449), (160, 456), (160, 457), (160, 460), (160, 461), (161, 192), (161, 200), (161, 204), (161, 384), (161, 392), (161, 448), (161, 456), (161, 460), (168, 192), (168, 193), (168, 384), (168, 385), (168, 448), (168, 449), (169, 192), (169, 384), (169, 448), (170, 192), (170, 193), (170, 384), (170, 385), (170, 448), (170, 449), (171, 192), (171, 384), (171, 448), (192, 384), (192, 385), (192, 392), (192, 393), (192, 416), (192, 417), (192, 424), (192, 425), (192, 426), (192, 427), (193, 384), (193, 392), (193, 416), (193, 424), (193, 426), (200, 384), (200, 385), (200, 416), (200, 417), (201, 384), (201, 416), (204, 384), (204, 385), (204, 416), (204, 417), (205, 384), (205, 416), (224, 384), (224, 385), (224, 392), (224, 393), (225, 384), (225, 392), (232, 384), (232, 385), (233, 384), (234, 384), (234, 385), (235, 384), (236, 384), (236, 385), (237, 384), (238, 384), (238, 385), (239, 384), (240, 384), (240, 385), (240, 392), (240, 393), (241, 384), (241, 392), (248, 384), (248, 385), (249, 384), (250, 384), (250, 385), (251, 384), (252, 384), (252, 385), (253, 384), (254, 384), (254, 385), (255, 384)]
def fullParents129 : List (Word × Word) := [(1, 128), (137, 161), (137, 193), (137, 225), (137, 241), (137, 385), (137, 417), (137, 449), (137, 481), (137, 497), (161, 193), (161, 201), (161, 205), (161, 385), (161, 393), (161, 449), (161, 457), (161, 461), (169, 193), (169, 385), (169, 449), (171, 193), (171, 385), (171, 449), (193, 385), (193, 393), (193, 417), (193, 425), (193, 427), (201, 385), (201, 417), (205, 385), (205, 417), (225, 385), (225, 393), (233, 385), (235, 385), (237, 385), (239, 385), (241, 385), (241, 393), (249, 385), (251, 385), (253, 385), (255, 385)]
def fullParents136 : List (Word × Word) := [(8, 128), (137, 168), (137, 170), (137, 200), (137, 204), (137, 232), (137, 234), (137, 236), (137, 238), (137, 248), (137, 250), (137, 252), (137, 254), (137, 392), (137, 424), (137, 426), (137, 456), (137, 460), (137, 488), (137, 490), (137, 492), (137, 494), (137, 504), (137, 506), (137, 508), (137, 510), (168, 200), (168, 201), (168, 204), (168, 205), (168, 392), (168, 393), (168, 456), (168, 457), (168, 460), (168, 461), (169, 200), (169, 204), (169, 392), (169, 456), (169, 460), (170, 200), (170, 201), (170, 204), (170, 205), (170, 392), (170, 393), (170, 456), (170, 457), (170, 460), (170, 461), (171, 200), (171, 204), (171, 392), (171, 456), (171, 460), (200, 392), (200, 393), (200, 424), (200, 425), (200, 426), (200, 427), (201, 392), (201, 424), (201, 426), (204, 392), (204, 393), (204, 424), (204, 425), (204, 426), (204, 427), (205, 392), (205, 424), (205, 426), (232, 392), (232, 393), (233, 392), (234, 392), (234, 393), (235, 392), (236, 392), (236, 393), (237, 392), (238, 392), (238, 393), (239, 392), (248, 392), (248, 393), (249, 392), (250, 392), (250, 393), (251, 392), (252, 392), (252, 393), (253, 392), (254, 392), (254, 393), (255, 392)]
def fullParents137 : List (Word × Word) := [(1, 136), (8, 129), (9, 128), (9, 129), (9, 136), (129, 136), (169, 201), (169, 205), (169, 393), (169, 457), (169, 461), (171, 201), (171, 205), (171, 393), (171, 457), (171, 461), (201, 393), (201, 425), (201, 427), (205, 393), (205, 425), (205, 427), (233, 393), (235, 393), (237, 393), (239, 393), (249, 393), (251, 393), (253, 393), (255, 393)]
def fullParents160 : List (Word × Word) := [(32, 128), (161, 168), (161, 170), (161, 224), (161, 232), (161, 234), (161, 236), (161, 238), (161, 240), (161, 248), (161, 250), (161, 252), (161, 254), (161, 416), (161, 424), (161, 426), (161, 480), (161, 488), (161, 490), (161, 492), (161, 494), (161, 496), (161, 504), (161, 506), (161, 508), (161, 510), (168, 224), (168, 225), (168, 240), (168, 241), (168, 416), (168, 417), (168, 480), (168, 481), (168, 496), (168, 497), (169, 224), (169, 240), (169, 416), (169, 480), (169, 496), (170, 224), (170, 225), (170, 240), (170, 241), (170, 416), (170, 417), (170, 480), (170, 481), (170, 496), (170, 497), (171, 224), (171, 240), (171, 416), (171, 480), (171, 496), (224, 416), (224, 417), (224, 424), (224, 425), (224, 426), (224, 427), (225, 416), (225, 424), (225, 426), (232, 416), (232, 417), (233, 416), (234, 416), (234, 417), (235, 416), (236, 416), (236, 417), (237, 416), (238, 416), (238, 417), (239, 416), (240, 416), (240, 417), (240, 424), (240, 425), (240, 426), (240, 427), (241, 416), (241, 424), (241, 426), (248, 416), (248, 417), (249, 416), (250, 416), (250, 417), (251, 416), (252, 416), (252, 417), (253, 416), (254, 416), (254, 417), (255, 416)]
def fullParents161 : List (Word × Word) := [(1, 160), (32, 129), (33, 128), (33, 129), (33, 160), (129, 160), (169, 225), (169, 241), (169, 417), (169, 481), (169, 497), (171, 225), (171, 241), (171, 417), (171, 481), (171, 497), (225, 417), (225, 425), (225, 427), (233, 417), (235, 417), (237, 417), (239, 417), (241, 417), (241, 425), (241, 427), (249, 417), (251, 417), (253, 417), (255, 417)]
def fullParents168 : List (Word × Word) := [(8, 160), (32, 136), (40, 128), (40, 136), (40, 160), (136, 160), (169, 170), (169, 232), (169, 234), (169, 236), (169, 238), (169, 248), (169, 250), (169, 252), (169, 254), (169, 424), (169, 426), (169, 488), (169, 490), (169, 492), (169, 494), (169, 504), (169, 506), (169, 508), (169, 510), (170, 232), (170, 233), (170, 236), (170, 237), (170, 248), (170, 249), (170, 252), (170, 253), (170, 424), (170, 425), (170, 488), (170, 489), (170, 492), (170, 493), (170, 504), (170, 505), (170, 508), (170, 509), (171, 232), (171, 236), (171, 248), (171, 252), (171, 424), (171, 488), (171, 492), (171, 504), (171, 508), (232, 424), (232, 425), (232, 426), (232, 427), (233, 424), (233, 426), (234, 424), (234, 425), (235, 424), (236, 424), (236, 425), (236, 426), (236, 427), (237, 424), (237, 426), (238, 424), (238, 425), (239, 424), (248, 424), (248, 425), (248, 426), (248, 427), (249, 424), (249, 426), (250, 424), (250, 425), (251, 424), (252, 424), (252, 425), (252, 426), (252, 427), (253, 424), (253, 426), (254, 424), (254, 425), (255, 424)]
def fullParents169 : List (Word × Word) := [(1, 168), (8, 161), (9, 160), (9, 161), (9, 168), (32, 137), (33, 136), (33, 137), (33, 168), (40, 129), (40, 137), (40, 161), (41, 128), (41, 129), (41, 136), (41, 137), (41, 160), (41, 161), (41, 168), (129, 168), (136, 161), (137, 160), (137, 161), (137, 168), (161, 168), (171, 233), (171, 237), (171, 249), (171, 253), (171, 425), (171, 489), (171, 493), (171, 505), (171, 509), (233, 425), (233, 427), (235, 425), (237, 425), (237, 427), (239, 425), (249, 425), (249, 427), (251, 425), (253, 425), (253, 427), (255, 425)]
def fullParents170 : List (Word × Word) := [(42, 128), (42, 136), (42, 160), (42, 168), (171, 234), (171, 238), (171, 250), (171, 254), (171, 426), (171, 490), (171, 494), (171, 506), (171, 510), (234, 426), (234, 427), (235, 426), (238, 426), (238, 427), (239, 426), (250, 426), (250, 427), (251, 426), (254, 426), (254, 427), (255, 426)]
def fullParents171 : List (Word × Word) := [(1, 170), (9, 170), (33, 170), (41, 170), (42, 129), (42, 137), (42, 161), (42, 169), (43, 128), (43, 129), (43, 136), (43, 137), (43, 160), (43, 161), (43, 168), (43, 169), (43, 170), (129, 170), (137, 170), (161, 170), (169, 170), (235, 427), (239, 427), (251, 427), (255, 427)]
def fullParents192 : List (Word × Word) := [(64, 128), (193, 200), (193, 204), (193, 224), (193, 232), (193, 234), (193, 236), (193, 238), (193, 240), (193, 248), (193, 250), (193, 252), (193, 254), (193, 448), (193, 456), (193, 460), (193, 480), (193, 488), (193, 490), (193, 492), (193, 494), (193, 496), (193, 504), (193, 506), (193, 508), (193, 510), (200, 224), (200, 225), (200, 240), (200, 241), (200, 448), (200, 449), (200, 480), (200, 481), (200, 496), (200, 497), (201, 224), (201, 240), (201, 448), (201, 480), (201, 496), (204, 224), (204, 225), (204, 240), (204, 241), (204, 448), (204, 449), (204, 480), (204, 481), (204, 496), (204, 497), (205, 224), (205, 240), (205, 448), (205, 480), (205, 496), (224, 448), (224, 449), (224, 456), (224, 457), (224, 460), (224, 461), (225, 448), (225, 456), (225, 460), (232, 448), (232, 449), (233, 448), (234, 448), (234, 449), (235, 448), (236, 448), (236, 449), (237, 448), (238, 448), (238, 449), (239, 448), (240, 448), (240, 449), (240, 456), (240, 457), (240, 460), (240, 461), (241, 448), (241, 456), (241, 460), (248, 448), (248, 449), (249, 448), (250, 448), (250, 449), (251, 448), (252, 448), (252, 449), (253, 448), (254, 448), (254, 449), (255, 448)]
def fullParents193 : List (Word × Word) := [(1, 192), (64, 129), (65, 128), (65, 129), (65, 192), (129, 192), (201, 225), (201, 241), (201, 449), (201, 481), (201, 497), (205, 225), (205, 241), (205, 449), (205, 481), (205, 497), (225, 449), (225, 457), (225, 461), (233, 449), (235, 449), (237, 449), (239, 449), (241, 449), (241, 457), (241, 461), (249, 449), (251, 449), (253, 449), (255, 449)]
def fullParents200 : List (Word × Word) := [(8, 192), (64, 136), (72, 128), (72, 136), (72, 192), (136, 192), (201, 204), (201, 232), (201, 234), (201, 236), (201, 238), (201, 248), (201, 250), (201, 252), (201, 254), (201, 456), (201, 460), (201, 488), (201, 490), (201, 492), (201, 494), (201, 504), (201, 506), (201, 508), (201, 510), (204, 232), (204, 233), (204, 234), (204, 235), (204, 248), (204, 249), (204, 250), (204, 251), (204, 456), (204, 457), (204, 488), (204, 489), (204, 490), (204, 491), (204, 504), (204, 505), (204, 506), (204, 507), (205, 232), (205, 234), (205, 248), (205, 250), (205, 456), (205, 488), (205, 490), (205, 504), (205, 506), (232, 456), (232, 457), (232, 460), (232, 461), (233, 456), (233, 460), (234, 456), (234, 457), (234, 460), (234, 461), (235, 456), (235, 460), (236, 456), (236, 457), (237, 456), (238, 456), (238, 457), (239, 456), (248, 456), (248, 457), (248, 460), (248, 461), (249, 456), (249, 460), (250, 456), (250, 457), (250, 460), (250, 461), (251, 456), (251, 460), (252, 456), (252, 457), (253, 456), (254, 456), (254, 457), (255, 456)]
def fullParents201 : List (Word × Word) := [(1, 200), (8, 193), (9, 192), (9, 193), (9, 200), (64, 137), (65, 136), (65, 137), (65, 200), (72, 129), (72, 137), (72, 193), (73, 128), (73, 129), (73, 136), (73, 137), (73, 192), (73, 193), (73, 200), (129, 200), (136, 193), (137, 192), (137, 193), (137, 200), (193, 200), (205, 233), (205, 235), (205, 249), (205, 251), (205, 457), (205, 489), (205, 491), (205, 505), (205, 507), (233, 457), (233, 461), (235, 457), (235, 461), (237, 457), (239, 457), (249, 457), (249, 461), (251, 457), (251, 461), (253, 457), (255, 457)]
def fullParents204 : List (Word × Word) := [(76, 128), (76, 136), (76, 192), (76, 200), (205, 236), (205, 238), (205, 252), (205, 254), (205, 460), (205, 492), (205, 494), (205, 508), (205, 510), (236, 460), (236, 461), (237, 460), (238, 460), (238, 461), (239, 460), (252, 460), (252, 461), (253, 460), (254, 460), (254, 461), (255, 460)]
def fullParents205 : List (Word × Word) := [(1, 204), (9, 204), (65, 204), (73, 204), (76, 129), (76, 137), (76, 193), (76, 201), (77, 128), (77, 129), (77, 136), (77, 137), (77, 192), (77, 193), (77, 200), (77, 201), (77, 204), (129, 204), (137, 204), (193, 204), (201, 204), (237, 461), (239, 461), (253, 461), (255, 461)]
def fullParents224 : List (Word × Word) := [(32, 192), (64, 160), (96, 128), (96, 160), (96, 192), (160, 192), (225, 232), (225, 234), (225, 236), (225, 238), (225, 240), (225, 248), (225, 250), (225, 252), (225, 254), (225, 480), (225, 488), (225, 490), (225, 492), (225, 494), (225, 496), (225, 504), (225, 506), (225, 508), (225, 510), (232, 240), (232, 241), (232, 480), (232, 481), (232, 496), (232, 497), (233, 240), (233, 480), (233, 496), (234, 240), (234, 241), (234, 480), (234, 481), (234, 496), (234, 497), (235, 240), (235, 480), (235, 496), (236, 240), (236, 241), (236, 480), (236, 481), (236, 496), (236, 497), (237, 240), (237, 480), (237, 496), (238, 240), (238, 241), (238, 480), (238, 481), (238, 496), (238, 497), (239, 240), (239, 480), (239, 496), (240, 480), (240, 481), (240, 488), (240, 489), (240, 490), (240, 491), (240, 492), (240, 493), (240, 494), (240, 495), (241, 480), (241, 488), (241, 490), (241, 492), (241, 494), (248, 480), (248, 481), (249, 480), (250, 480), (250, 481), (251, 480), (252, 480), (252, 481), (253, 480), (254, 480), (254, 481), (255, 480)]
def fullParents225 : List (Word × Word) := [(1, 224), (32, 193), (33, 192), (33, 193), (33, 224), (64, 161), (65, 160), (65, 161), (65, 224), (96, 129), (96, 161), (96, 193), (97, 128), (97, 129), (97, 160), (97, 161), (97, 192), (97, 193), (97, 224), (129, 224), (160, 193), (161, 192), (161, 193), (161, 224), (193, 224), (233, 241), (233, 481), (233, 497), (235, 241), (235, 481), (235, 497), (237, 241), (237, 481), (237, 497), (239, 241), (239, 481), (239, 497), (241, 481), (241, 489), (241, 491), (241, 493), (241, 495), (249, 481), (251, 481), (253, 481), (255, 481)]
def fullParents232 : List (Word × Word) := [(8, 224), (32, 200), (40, 192), (40, 200), (40, 224), (64, 168), (72, 160), (72, 168), (72, 224), (96, 136), (96, 168), (96, 200), (104, 128), (104, 136), (104, 160), (104, 168), (104, 192), (104, 200), (104, 224), (136, 224), (160, 200), (168, 192), (168, 200), (168, 224), (200, 224), (233, 234), (233, 236), (233, 238), (233, 248), (233, 250), (233, 252), (233, 254), (233, 488), (233, 490), (233, 492), (233, 494), (233, 504), (233, 506), (233, 508), (233, 510), (234, 236), (234, 237), (234, 248), (234, 249), (234, 252), (234, 253), (234, 488), (234, 489), (234, 492), (234, 493), (234, 504), (234, 505), (234, 508), (234, 509), (235, 236), (235, 248), (235, 252), (235, 488), (235, 492), (235, 504), (235, 508), (236, 248), (236, 249), (236, 250), (236, 251), (236, 488), (236, 489), (236, 490), (236, 491), (236, 504), (236, 505), (236, 506), (236, 507), (237, 248), (237, 250), (237, 488), (237, 490), (237, 504), (237, 506), (238, 248), (238, 249), (238, 488), (238, 489), (238, 504), (238, 505), (239, 248), (239, 488), (239, 504), (248, 488), (248, 489), (248, 490), (248, 491), (248, 492), (248, 493), (248, 494), (248, 495), (249, 488), (249, 490), (249, 492), (249, 494), (250, 488), (250, 489), (250, 492), (250, 493), (251, 488), (251, 492), (252, 488), (252, 489), (252, 490), (252, 491), (253, 488), (253, 490), (254, 488), (254, 489), (255, 488)]
def fullParents233 : List (Word × Word) := [(1, 232), (8, 225), (9, 224), (9, 225), (9, 232), (32, 201), (33, 200), (33, 201), (33, 232), (40, 193), (40, 201), (40, 225), (41, 192), (41, 193), (41, 200), (41, 201), (41, 224), (41, 225), (41, 232), (64, 169), (65, 168), (65, 169), (65, 232), (72, 161), (72, 169), (72, 225), (73, 160), (73, 161), (73, 168), (73, 169), (73, 224), (73, 225), (73, 232), (96, 137), (96, 169), (96, 201), (97, 136), (97, 137), (97, 168), (97, 169), (97, 200), (97, 201), (97, 232), (104, 129), (104, 137), (104, 161), (104, 169), (104, 193), (104, 201), (104, 225), (105, 128), (105, 129), (105, 136), (105, 137), (105, 160), (105, 161), (105, 168), (105, 169), (105, 192), (105, 193), (105, 200), (105, 201), (105, 224), (105, 225), (105, 232), (129, 232), (136, 225), (137, 224), (137, 225), (137, 232), (160, 201), (161, 200), (161, 201), (161, 232), (168, 193), (168, 201), (168, 225), (169, 192), (169, 193), (169, 200), (169, 201), (169, 224), (169, 225), (169, 232), (193, 232), (200, 225), (201, 224), (201, 225), (201, 232), (225, 232), (235, 237), (235, 249), (235, 253), (235, 489), (235, 493), (235, 505), (235, 509), (237, 249), (237, 251), (237, 489), (237, 491), (237, 505), (237, 507), (239, 249), (239, 489), (239, 505), (249, 489), (249, 491), (249, 493), (249, 495), (251, 489), (251, 493), (253, 489), (253, 491), (255, 489)]
def fullParents234 : List (Word × Word) := [(42, 192), (42, 200), (42, 224), (42, 232), (64, 170), (72, 170), (96, 170), (104, 170), (106, 128), (106, 136), (106, 160), (106, 168), (106, 170), (106, 192), (106, 200), (106, 224), (106, 232), (170, 192), (170, 200), (170, 224), (170, 232), (235, 238), (235, 250), (235, 254), (235, 490), (235, 494), (235, 506), (235, 510), (238, 250), (238, 251), (238, 490), (238, 491), (238, 506), (238, 507), (239, 250), (239, 490), (239, 506), (250, 490), (250, 491), (250, 494), (250, 495), (251, 490), (251, 494), (254, 490), (254, 491), (255, 490)]
def fullParents235 : List (Word × Word) := [(1, 234), (9, 234), (33, 234), (41, 234), (42, 193), (42, 201), (42, 225), (42, 233), (43, 192), (43, 193), (43, 200), (43, 201), (43, 224), (43, 225), (43, 232), (43, 233), (43, 234), (64, 171), (65, 170), (65, 171), (65, 234), (72, 171), (73, 170), (73, 171), (73, 234), (96, 171), (97, 170), (97, 171), (97, 234), (104, 171), (105, 170), (105, 171), (105, 234), (106, 129), (106, 137), (106, 161), (106, 169), (106, 171), (106, 193), (106, 201), (106, 225), (106, 233), (107, 128), (107, 129), (107, 136), (107, 137), (107, 160), (107, 161), (107, 168), (107, 169), (107, 170), (107, 171), (107, 192), (107, 193), (107, 200), (107, 201), (107, 224), (107, 225), (107, 232), (107, 233), (107, 234), (129, 234), (137, 234), (161, 234), (169, 234), (170, 193), (170, 201), (170, 225), (170, 233), (171, 192), (171, 193), (171, 200), (171, 201), (171, 224), (171, 225), (171, 232), (171, 233), (171, 234), (193, 234), (201, 234), (225, 234), (233, 234), (239, 251), (239, 491), (239, 507), (251, 491), (251, 495), (255, 491)]
def fullParents236 : List (Word × Word) := [(32, 204), (40, 204), (76, 160), (76, 168), (76, 224), (76, 232), (96, 204), (104, 204), (108, 128), (108, 136), (108, 160), (108, 168), (108, 192), (108, 200), (108, 204), (108, 224), (108, 232), (160, 204), (168, 204), (204, 224), (204, 232), (237, 238), (237, 252), (237, 254), (237, 492), (237, 494), (237, 508), (237, 510), (238, 252), (238, 253), (238, 492), (238, 493), (238, 508), (238, 509), (239, 252), (239, 492), (239, 508), (252, 492), (252, 493), (252, 494), (252, 495), (253, 492), (253, 494), (254, 492), (254, 493), (255, 492)]
def fullParents237 : List (Word × Word) := [(1, 236), (9, 236), (32, 205), (33, 204), (33, 205), (33, 236), (40, 205), (41, 204), (41, 205), (41, 236), (65, 236), (73, 236), (76, 161), (76, 169), (76, 225), (76, 233), (77, 160), (77, 161), (77, 168), (77, 169), (77, 224), (77, 225), (77, 232), (77, 233), (77, 236), (96, 205), (97, 204), (97, 205), (97, 236), (104, 205), (105, 204), (105, 205), (105, 236), (108, 129), (108, 137), (108, 161), (108, 169), (108, 193), (108, 201), (108, 205), (108, 225), (108, 233), (109, 128), (109, 129), (109, 136), (109, 137), (109, 160), (109, 161), (109, 168), (109, 169), (109, 192), (109, 193), (109, 200), (109, 201), (109, 204), (109, 205), (109, 224), (109, 225), (109, 232), (109, 233), (109, 236), (129, 236), (137, 236), (160, 205), (161, 204), (161, 205), (161, 236), (168, 205), (169, 204), (169, 205), (169, 236), (193, 236), (201, 236), (204, 225), (204, 233), (205, 224), (205, 225), (205, 232), (205, 233), (205, 236), (225, 236), (233, 236), (239, 253), (239, 493), (239, 509), (253, 493), (253, 495), (255, 493)]
def fullParents238 : List (Word × Word) := [(42, 204), (42, 236), (76, 170), (76, 234), (106, 204), (106, 236), (108, 170), (108, 234), (110, 128), (110, 136), (110, 160), (110, 168), (110, 170), (110, 192), (110, 200), (110, 204), (110, 224), (110, 232), (110, 234), (110, 236), (170, 204), (170, 236), (204, 234), (234, 236), (239, 254), (239, 494), (239, 510), (254, 494), (254, 495), (255, 494)]
def fullParents239 : List (Word × Word) := [(1, 238), (9, 238), (33, 238), (41, 238), (42, 205), (42, 237), (43, 204), (43, 205), (43, 236), (43, 237), (43, 238), (65, 238), (73, 238), (76, 171), (76, 235), (77, 170), (77, 171), (77, 234), (77, 235), (77, 238), (97, 238), (105, 238), (106, 205), (106, 237), (107, 204), (107, 205), (107, 236), (107, 237), (107, 238), (108, 171), (108, 235), (109, 170), (109, 171), (109, 234), (109, 235), (109, 238), (110, 129), (110, 137), (110, 161), (110, 169), (110, 171), (110, 193), (110, 201), (110, 205), (110, 225), (110, 233), (110, 235), (110, 237), (111, 128), (111, 129), (111, 136), (111, 137), (111, 160), (111, 161), (111, 168), (111, 169), (111, 170), (111, 171), (111, 192), (111, 193), (111, 200), (111, 201), (111, 204), (111, 205), (111, 224), (111, 225), (111, 232), (111, 233), (111, 234), (111, 235), (111, 236), (111, 237), (111, 238), (129, 238), (137, 238), (161, 238), (169, 238), (170, 205), (170, 237), (171, 204), (171, 205), (171, 236), (171, 237), (171, 238), (193, 238), (201, 238), (204, 235), (205, 234), (205, 235), (205, 238), (225, 238), (233, 238), (234, 237), (235, 236), (235, 237), (235, 238), (237, 238), (255, 495)]
def fullParents240 : List (Word × Word) := [(112, 128), (112, 160), (112, 192), (112, 224), (241, 248), (241, 250), (241, 252), (241, 254), (241, 496), (241, 504), (241, 506), (241, 508), (241, 510), (248, 496), (248, 497), (249, 496), (250, 496), (250, 497), (251, 496), (252, 496), (252, 497), (253, 496), (254, 496), (254, 497), (255, 496)]
def fullParents241 : List (Word × Word) := [(1, 240), (33, 240), (65, 240), (97, 240), (112, 129), (112, 161), (112, 193), (112, 225), (113, 128), (113, 129), (113, 160), (113, 161), (113, 192), (113, 193), (113, 224), (113, 225), (113, 240), (129, 240), (161, 240), (193, 240), (225, 240), (249, 497), (251, 497), (253, 497), (255, 497)]
def fullParents248 : List (Word × Word) := [(8, 240), (40, 240), (72, 240), (104, 240), (112, 136), (112, 168), (112, 200), (112, 232), (120, 128), (120, 136), (120, 160), (120, 168), (120, 192), (120, 200), (120, 224), (120, 232), (120, 240), (136, 240), (168, 240), (200, 240), (232, 240), (249, 250), (249, 252), (249, 254), (249, 504), (249, 506), (249, 508), (249, 510), (250, 252), (250, 253), (250, 504), (250, 505), (250, 508), (250, 509), (251, 252), (251, 504), (251, 508), (252, 504), (252, 505), (252, 506), (252, 507), (253, 504), (253, 506), (254, 504), (254, 505), (255, 504)]
def fullParents249 : List (Word × Word) := [(1, 248), (8, 241), (9, 240), (9, 241), (9, 248), (33, 248), (40, 241), (41, 240), (41, 241), (41, 248), (65, 248), (72, 241), (73, 240), (73, 241), (73, 248), (97, 248), (104, 241), (105, 240), (105, 241), (105, 248), (112, 137), (112, 169), (112, 201), (112, 233), (113, 136), (113, 137), (113, 168), (113, 169), (113, 200), (113, 201), (113, 232), (113, 233), (113, 248), (120, 129), (120, 137), (120, 161), (120, 169), (120, 193), (120, 201), (120, 225), (120, 233), (120, 241), (121, 128), (121, 129), (121, 136), (121, 137), (121, 160), (121, 161), (121, 168), (121, 169), (121, 192), (121, 193), (121, 200), (121, 201), (121, 224), (121, 225), (121, 232), (121, 233), (121, 240), (121, 241), (121, 248), (129, 248), (136, 241), (137, 240), (137, 241), (137, 248), (161, 248), (168, 241), (169, 240), (169, 241), (169, 248), (193, 248), (200, 241), (201, 240), (201, 241), (201, 248), (225, 248), (232, 241), (233, 240), (233, 241), (233, 248), (241, 248), (251, 253), (251, 505), (251, 509), (253, 505), (253, 507), (255, 505)]
def fullParents250 : List (Word × Word) := [(42, 240), (42, 248), (106, 240), (106, 248), (112, 170), (112, 234), (120, 170), (120, 234), (122, 128), (122, 136), (122, 160), (122, 168), (122, 170), (122, 192), (122, 200), (122, 224), (122, 232), (122, 234), (122, 240), (122, 248), (170, 240), (170, 248), (234, 240), (234, 248), (251, 254), (251, 506), (251, 510), (254, 506), (254, 507), (255, 506)]
def fullParents251 : List (Word × Word) := [(1, 250), (9, 250), (33, 250), (41, 250), (42, 241), (42, 249), (43, 240), (43, 241), (43, 248), (43, 249), (43, 250), (65, 250), (73, 250), (97, 250), (105, 250), (106, 241), (106, 249), (107, 240), (107, 241), (107, 248), (107, 249), (107, 250), (112, 171), (112, 235), (113, 170), (113, 171), (113, 234), (113, 235), (113, 250), (120, 171), (120, 235), (121, 170), (121, 171), (121, 234), (121, 235), (121, 250), (122, 129), (122, 137), (122, 161), (122, 169), (122, 171), (122, 193), (122, 201), (122, 225), (122, 233), (122, 235), (122, 241), (122, 249), (123, 128), (123, 129), (123, 136), (123, 137), (123, 160), (123, 161), (123, 168), (123, 169), (123, 170), (123, 171), (123, 192), (123, 193), (123, 200), (123, 201), (123, 224), (123, 225), (123, 232), (123, 233), (123, 234), (123, 235), (123, 240), (123, 241), (123, 248), (123, 249), (123, 250), (129, 250), (137, 250), (161, 250), (169, 250), (170, 241), (170, 249), (171, 240), (171, 241), (171, 248), (171, 249), (171, 250), (193, 250), (201, 250), (225, 250), (233, 250), (234, 241), (234, 249), (235, 240), (235, 241), (235, 248), (235, 249), (235, 250), (241, 250), (249, 250), (255, 507)]
def fullParents252 : List (Word × Word) := [(76, 240), (76, 248), (108, 240), (108, 248), (112, 204), (112, 236), (120, 204), (120, 236), (124, 128), (124, 136), (124, 160), (124, 168), (124, 192), (124, 200), (124, 204), (124, 224), (124, 232), (124, 236), (124, 240), (124, 248), (204, 240), (204, 248), (236, 240), (236, 248), (253, 254), (253, 508), (253, 510), (254, 508), (254, 509), (255, 508)]
def fullParents253 : List (Word × Word) := [(1, 252), (9, 252), (33, 252), (41, 252), (65, 252), (73, 252), (76, 241), (76, 249), (77, 240), (77, 241), (77, 248), (77, 249), (77, 252), (97, 252), (105, 252), (108, 241), (108, 249), (109, 240), (109, 241), (109, 248), (109, 249), (109, 252), (112, 205), (112, 237), (113, 204), (113, 205), (113, 236), (113, 237), (113, 252), (120, 205), (120, 237), (121, 204), (121, 205), (121, 236), (121, 237), (121, 252), (124, 129), (124, 137), (124, 161), (124, 169), (124, 193), (124, 201), (124, 205), (124, 225), (124, 233), (124, 237), (124, 241), (124, 249), (125, 128), (125, 129), (125, 136), (125, 137), (125, 160), (125, 161), (125, 168), (125, 169), (125, 192), (125, 193), (125, 200), (125, 201), (125, 204), (125, 205), (125, 224), (125, 225), (125, 232), (125, 233), (125, 236), (125, 237), (125, 240), (125, 241), (125, 248), (125, 249), (125, 252), (129, 252), (137, 252), (161, 252), (169, 252), (193, 252), (201, 252), (204, 241), (204, 249), (205, 240), (205, 241), (205, 248), (205, 249), (205, 252), (225, 252), (233, 252), (236, 241), (236, 249), (237, 240), (237, 241), (237, 248), (237, 249), (237, 252), (241, 252), (249, 252), (255, 509)]
def fullParents254 : List (Word × Word) := [(42, 252), (76, 250), (106, 252), (108, 250), (110, 240), (110, 248), (110, 250), (110, 252), (112, 238), (120, 238), (122, 204), (122, 236), (122, 238), (122, 252), (124, 170), (124, 234), (124, 238), (124, 250), (126, 128), (126, 136), (126, 160), (126, 168), (126, 170), (126, 192), (126, 200), (126, 204), (126, 224), (126, 232), (126, 234), (126, 236), (126, 238), (126, 240), (126, 248), (126, 250), (126, 252), (170, 252), (204, 250), (234, 252), (236, 250), (238, 240), (238, 248), (238, 250), (238, 252), (250, 252), (255, 510)]
def fullParents255 : List (Word × Word) := [(1, 254), (9, 254), (33, 254), (41, 254), (42, 253), (43, 252), (43, 253), (43, 254), (65, 254), (73, 254), (76, 251), (77, 250), (77, 251), (77, 254), (97, 254), (105, 254), (106, 253), (107, 252), (107, 253), (107, 254), (108, 251), (109, 250), (109, 251), (109, 254), (110, 241), (110, 249), (110, 251), (110, 253), (111, 240), (111, 241), (111, 248), (111, 249), (111, 250), (111, 251), (111, 252), (111, 253), (111, 254), (112, 239), (113, 238), (113, 239), (113, 254), (120, 239), (121, 238), (121, 239), (121, 254), (122, 205), (122, 237), (122, 239), (122, 253), (123, 204), (123, 205), (123, 236), (123, 237), (123, 238), (123, 239), (123, 252), (123, 253), (123, 254), (124, 171), (124, 235), (124, 239), (124, 251), (125, 170), (125, 171), (125, 234), (125, 235), (125, 238), (125, 239), (125, 250), (125, 251), (125, 254), (126, 129), (126, 137), (126, 161), (126, 169), (126, 171), (126, 193), (126, 201), (126, 205), (126, 225), (126, 233), (126, 235), (126, 237), (126, 239), (126, 241), (126, 249), (126, 251), (126, 253), (127, 128), (127, 129), (127, 136), (127, 137), (127, 160), (127, 161), (127, 168), (127, 169), (127, 170), (127, 171), (127, 192), (127, 193), (127, 200), (127, 201), (127, 204), (127, 205), (127, 224), (127, 225), (127, 232), (127, 233), (127, 234), (127, 235), (127, 236), (127, 237), (127, 238), (127, 239), (127, 240), (127, 241), (127, 248), (127, 249), (127, 250), (127, 251), (127, 252), (127, 253), (127, 254), (129, 254), (137, 254), (161, 254), (169, 254), (170, 253), (171, 252), (171, 253), (171, 254), (193, 254), (201, 254), (204, 251), (205, 250), (205, 251), (205, 254), (225, 254), (233, 254), (234, 253), (235, 252), (235, 253), (235, 254), (236, 251), (237, 250), (237, 251), (237, 254), (238, 241), (238, 249), (238, 251), (238, 253), (239, 240), (239, 241), (239, 248), (239, 249), (239, 250), (239, 251), (239, 252), (239, 253), (239, 254), (241, 254), (249, 254), (250, 253), (251, 252), (251, 253), (251, 254), (253, 254)]
def fullParents256 : List (Word × Word) := [(257, 264), (257, 288), (257, 296), (257, 298), (257, 320), (257, 328), (257, 332), (257, 352), (257, 360), (257, 362), (257, 364), (257, 366), (257, 368), (257, 376), (257, 378), (257, 380), (257, 382), (257, 384), (257, 392), (257, 416), (257, 424), (257, 426), (257, 448), (257, 456), (257, 460), (257, 480), (257, 488), (257, 490), (257, 492), (257, 494), (257, 496), (257, 504), (257, 506), (257, 508), (257, 510), (264, 288), (264, 289), (264, 320), (264, 321), (264, 352), (264, 353), (264, 368), (264, 369), (264, 384), (264, 385), (264, 416), (264, 417), (264, 448), (264, 449), (264, 480), (264, 481), (264, 496), (264, 497), (265, 288), (265, 320), (265, 352), (265, 368), (265, 384), (265, 416), (265, 448), (265, 480), (265, 496), (288, 320), (288, 321), (288, 328), (288, 329), (288, 332), (288, 333), (288, 384), (288, 385), (288, 392), (288, 393), (288, 448), (288, 449), (288, 456), (288, 457), (288, 460), (288, 461), (289, 320), (289, 328), (289, 332), (289, 384), (289, 392), (289, 448), (289, 456), (289, 460), (296, 320), (296, 321), (296, 384), (296, 385), (296, 448), (296, 449), (297, 320), (297, 384), (297, 448), (298, 320), (298, 321), (298, 384), (298, 385), (298, 448), (298, 449), (299, 320), (299, 384), (299, 448), (320, 384), (320, 385), (320, 392), (320, 393), (320, 416), (320, 417), (320, 424), (320, 425), (320, 426), (320, 427), (321, 384), (321, 392), (321, 416), (321, 424), (321, 426), (328, 384), (328, 385), (328, 416), (328, 417), (329, 384), (329, 416), (332, 384), (332, 385), (332, 416), (332, 417), (333, 384), (333, 416), (352, 384), (352, 385), (352, 392), (352, 393), (353, 384), (353, 392), (360, 384), (360, 385), (361, 384), (362, 384), (362, 385), (363, 384), (364, 384), (364, 385), (365, 384), (366, 384), (366, 385), (367, 384), (368, 384), (368, 385), (368, 392), (368, 393), (369, 384), (369, 392), (376, 384), (376, 385), (377, 384), (378, 384), (378, 385), (379, 384), (380, 384), (380, 385), (381, 384), (382, 384), (382, 385), (383, 384)]
def fullParents257 : List (Word × Word) := [(1, 256), (265, 289), (265, 321), (265, 353), (265, 369), (265, 385), (265, 417), (265, 449), (265, 481), (265, 497), (289, 321), (289, 329), (289, 333), (289, 385), (289, 393), (289, 449), (289, 457), (289, 461), (297, 321), (297, 385), (297, 449), (299, 321), (299, 385), (299, 449), (321, 385), (321, 393), (321, 417), (321, 425), (321, 427), (329, 385), (329, 417), (333, 385), (333, 417), (353, 385), (353, 393), (361, 385), (363, 385), (365, 385), (367, 385), (369, 385), (369, 393), (377, 385), (379, 385), (381, 385), (383, 385)]
def fullParents264 : List (Word × Word) := [(8, 256), (265, 296), (265, 298), (265, 328), (265, 332), (265, 360), (265, 362), (265, 364), (265, 366), (265, 376), (265, 378), (265, 380), (265, 382), (265, 392), (265, 424), (265, 426), (265, 456), (265, 460), (265, 488), (265, 490), (265, 492), (265, 494), (265, 504), (265, 506), (265, 508), (265, 510), (296, 328), (296, 329), (296, 332), (296, 333), (296, 392), (296, 393), (296, 456), (296, 457), (296, 460), (296, 461), (297, 328), (297, 332), (297, 392), (297, 456), (297, 460), (298, 328), (298, 329), (298, 332), (298, 333), (298, 392), (298, 393), (298, 456), (298, 457), (298, 460), (298, 461), (299, 328), (299, 332), (299, 392), (299, 456), (299, 460), (328, 392), (328, 393), (328, 424), (328, 425), (328, 426), (328, 427), (329, 392), (329, 424), (329, 426), (332, 392), (332, 393), (332, 424), (332, 425), (332, 426), (332, 427), (333, 392), (333, 424), (333, 426), (360, 392), (360, 393), (361, 392), (362, 392), (362, 393), (363, 392), (364, 392), (364, 393), (365, 392), (366, 392), (366, 393), (367, 392), (376, 392), (376, 393), (377, 392), (378, 392), (378, 393), (379, 392), (380, 392), (380, 393), (381, 392), (382, 392), (382, 393), (383, 392)]
def fullParents265 : List (Word × Word) := [(1, 264), (8, 257), (9, 256), (9, 257), (9, 264), (257, 264), (297, 329), (297, 333), (297, 393), (297, 457), (297, 461), (299, 329), (299, 333), (299, 393), (299, 457), (299, 461), (329, 393), (329, 425), (329, 427), (333, 393), (333, 425), (333, 427), (361, 393), (363, 393), (365, 393), (367, 393), (377, 393), (379, 393), (381, 393), (383, 393)]
def fullParents288 : List (Word × Word) := [(32, 256), (289, 296), (289, 298), (289, 352), (289, 360), (289, 362), (289, 364), (289, 366), (289, 368), (289, 376), (289, 378), (289, 380), (289, 382), (289, 416), (289, 424), (289, 426), (289, 480), (289, 488), (289, 490), (289, 492), (289, 494), (289, 496), (289, 504), (289, 506), (289, 508), (289, 510), (296, 352), (296, 353), (296, 368), (296, 369), (296, 416), (296, 417), (296, 480), (296, 481), (296, 496), (296, 497), (297, 352), (297, 368), (297, 416), (297, 480), (297, 496), (298, 352), (298, 353), (298, 368), (298, 369), (298, 416), (298, 417), (298, 480), (298, 481), (298, 496), (298, 497), (299, 352), (299, 368), (299, 416), (299, 480), (299, 496), (352, 416), (352, 417), (352, 424), (352, 425), (352, 426), (352, 427), (353, 416), (353, 424), (353, 426), (360, 416), (360, 417), (361, 416), (362, 416), (362, 417), (363, 416), (364, 416), (364, 417), (365, 416), (366, 416), (366, 417), (367, 416), (368, 416), (368, 417), (368, 424), (368, 425), (368, 426), (368, 427), (369, 416), (369, 424), (369, 426), (376, 416), (376, 417), (377, 416), (378, 416), (378, 417), (379, 416), (380, 416), (380, 417), (381, 416), (382, 416), (382, 417), (383, 416)]
def fullParents289 : List (Word × Word) := [(1, 288), (32, 257), (33, 256), (33, 257), (33, 288), (257, 288), (297, 353), (297, 369), (297, 417), (297, 481), (297, 497), (299, 353), (299, 369), (299, 417), (299, 481), (299, 497), (353, 417), (353, 425), (353, 427), (361, 417), (363, 417), (365, 417), (367, 417), (369, 417), (369, 425), (369, 427), (377, 417), (379, 417), (381, 417), (383, 417)]
def fullParents296 : List (Word × Word) := [(8, 288), (32, 264), (40, 256), (40, 264), (40, 288), (264, 288), (297, 298), (297, 360), (297, 362), (297, 364), (297, 366), (297, 376), (297, 378), (297, 380), (297, 382), (297, 424), (297, 426), (297, 488), (297, 490), (297, 492), (297, 494), (297, 504), (297, 506), (297, 508), (297, 510), (298, 360), (298, 361), (298, 364), (298, 365), (298, 376), (298, 377), (298, 380), (298, 381), (298, 424), (298, 425), (298, 488), (298, 489), (298, 492), (298, 493), (298, 504), (298, 505), (298, 508), (298, 509), (299, 360), (299, 364), (299, 376), (299, 380), (299, 424), (299, 488), (299, 492), (299, 504), (299, 508), (360, 424), (360, 425), (360, 426), (360, 427), (361, 424), (361, 426), (362, 424), (362, 425), (363, 424), (364, 424), (364, 425), (364, 426), (364, 427), (365, 424), (365, 426), (366, 424), (366, 425), (367, 424), (376, 424), (376, 425), (376, 426), (376, 427), (377, 424), (377, 426), (378, 424), (378, 425), (379, 424), (380, 424), (380, 425), (380, 426), (380, 427), (381, 424), (381, 426), (382, 424), (382, 425), (383, 424)]
def fullParents297 : List (Word × Word) := [(1, 296), (8, 289), (9, 288), (9, 289), (9, 296), (32, 265), (33, 264), (33, 265), (33, 296), (40, 257), (40, 265), (40, 289), (41, 256), (41, 257), (41, 264), (41, 265), (41, 288), (41, 289), (41, 296), (257, 296), (264, 289), (265, 288), (265, 289), (265, 296), (289, 296), (299, 361), (299, 365), (299, 377), (299, 381), (299, 425), (299, 489), (299, 493), (299, 505), (299, 509), (361, 425), (361, 427), (363, 425), (365, 425), (365, 427), (367, 425), (377, 425), (377, 427), (379, 425), (381, 425), (381, 427), (383, 425)]
def fullParents298 : List (Word × Word) := [(42, 256), (42, 264), (42, 288), (42, 296), (299, 362), (299, 366), (299, 378), (299, 382), (299, 426), (299, 490), (299, 494), (299, 506), (299, 510), (362, 426), (362, 427), (363, 426), (366, 426), (366, 427), (367, 426), (378, 426), (378, 427), (379, 426), (382, 426), (382, 427), (383, 426)]
def fullParents299 : List (Word × Word) := [(1, 298), (9, 298), (33, 298), (41, 298), (42, 257), (42, 265), (42, 289), (42, 297), (43, 256), (43, 257), (43, 264), (43, 265), (43, 288), (43, 289), (43, 296), (43, 297), (43, 298), (257, 298), (265, 298), (289, 298), (297, 298), (363, 427), (367, 427), (379, 427), (383, 427)]
def fullParents320 : List (Word × Word) := [(64, 256), (321, 328), (321, 332), (321, 352), (321, 360), (321, 362), (321, 364), (321, 366), (321, 368), (321, 376), (321, 378), (321, 380), (321, 382), (321, 448), (321, 456), (321, 460), (321, 480), (321, 488), (321, 490), (321, 492), (321, 494), (321, 496), (321, 504), (321, 506), (321, 508), (321, 510), (328, 352), (328, 353), (328, 368), (328, 369), (328, 448), (328, 449), (328, 480), (328, 481), (328, 496), (328, 497), (329, 352), (329, 368), (329, 448), (329, 480), (329, 496), (332, 352), (332, 353), (332, 368), (332, 369), (332, 448), (332, 449), (332, 480), (332, 481), (332, 496), (332, 497), (333, 352), (333, 368), (333, 448), (333, 480), (333, 496), (352, 448), (352, 449), (352, 456), (352, 457), (352, 460), (352, 461), (353, 448), (353, 456), (353, 460), (360, 448), (360, 449), (361, 448), (362, 448), (362, 449), (363, 448), (364, 448), (364, 449), (365, 448), (366, 448), (366, 449), (367, 448), (368, 448), (368, 449), (368, 456), (368, 457), (368, 460), (368, 461), (369, 448), (369, 456), (369, 460), (376, 448), (376, 449), (377, 448), (378, 448), (378, 449), (379, 448), (380, 448), (380, 449), (381, 448), (382, 448), (382, 449), (383, 448)]
def fullParents321 : List (Word × Word) := [(1, 320), (64, 257), (65, 256), (65, 257), (65, 320), (257, 320), (329, 353), (329, 369), (329, 449), (329, 481), (329, 497), (333, 353), (333, 369), (333, 449), (333, 481), (333, 497), (353, 449), (353, 457), (353, 461), (361, 449), (363, 449), (365, 449), (367, 449), (369, 449), (369, 457), (369, 461), (377, 449), (379, 449), (381, 449), (383, 449)]
def fullParents328 : List (Word × Word) := [(8, 320), (64, 264), (72, 256), (72, 264), (72, 320), (264, 320), (329, 332), (329, 360), (329, 362), (329, 364), (329, 366), (329, 376), (329, 378), (329, 380), (329, 382), (329, 456), (329, 460), (329, 488), (329, 490), (329, 492), (329, 494), (329, 504), (329, 506), (329, 508), (329, 510), (332, 360), (332, 361), (332, 362), (332, 363), (332, 376), (332, 377), (332, 378), (332, 379), (332, 456), (332, 457), (332, 488), (332, 489), (332, 490), (332, 491), (332, 504), (332, 505), (332, 506), (332, 507), (333, 360), (333, 362), (333, 376), (333, 378), (333, 456), (333, 488), (333, 490), (333, 504), (333, 506), (360, 456), (360, 457), (360, 460), (360, 461), (361, 456), (361, 460), (362, 456), (362, 457), (362, 460), (362, 461), (363, 456), (363, 460), (364, 456), (364, 457), (365, 456), (366, 456), (366, 457), (367, 456), (376, 456), (376, 457), (376, 460), (376, 461), (377, 456), (377, 460), (378, 456), (378, 457), (378, 460), (378, 461), (379, 456), (379, 460), (380, 456), (380, 457), (381, 456), (382, 456), (382, 457), (383, 456)]
def fullParents329 : List (Word × Word) := [(1, 328), (8, 321), (9, 320), (9, 321), (9, 328), (64, 265), (65, 264), (65, 265), (65, 328), (72, 257), (72, 265), (72, 321), (73, 256), (73, 257), (73, 264), (73, 265), (73, 320), (73, 321), (73, 328), (257, 328), (264, 321), (265, 320), (265, 321), (265, 328), (321, 328), (333, 361), (333, 363), (333, 377), (333, 379), (333, 457), (333, 489), (333, 491), (333, 505), (333, 507), (361, 457), (361, 461), (363, 457), (363, 461), (365, 457), (367, 457), (377, 457), (377, 461), (379, 457), (379, 461), (381, 457), (383, 457)]
def fullParents332 : List (Word × Word) := [(76, 256), (76, 264), (76, 320), (76, 328), (333, 364), (333, 366), (333, 380), (333, 382), (333, 460), (333, 492), (333, 494), (333, 508), (333, 510), (364, 460), (364, 461), (365, 460), (366, 460), (366, 461), (367, 460), (380, 460), (380, 461), (381, 460), (382, 460), (382, 461), (383, 460)]
def fullParents333 : List (Word × Word) := [(1, 332), (9, 332), (65, 332), (73, 332), (76, 257), (76, 265), (76, 321), (76, 329), (77, 256), (77, 257), (77, 264), (77, 265), (77, 320), (77, 321), (77, 328), (77, 329), (77, 332), (257, 332), (265, 332), (321, 332), (329, 332), (365, 461), (367, 461), (381, 461), (383, 461)]
def fullParents352 : List (Word × Word) := [(32, 320), (64, 288), (96, 256), (96, 288), (96, 320), (288, 320), (353, 360), (353, 362), (353, 364), (353, 366), (353, 368), (353, 376), (353, 378), (353, 380), (353, 382), (353, 480), (353, 488), (353, 490), (353, 492), (353, 494), (353, 496), (353, 504), (353, 506), (353, 508), (353, 510), (360, 368), (360, 369), (360, 480), (360, 481), (360, 496), (360, 497), (361, 368), (361, 480), (361, 496), (362, 368), (362, 369), (362, 480), (362, 481), (362, 496), (362, 497), (363, 368), (363, 480), (363, 496), (364, 368), (364, 369), (364, 480), (364, 481), (364, 496), (364, 497), (365, 368), (365, 480), (365, 496), (366, 368), (366, 369), (366, 480), (366, 481), (366, 496), (366, 497), (367, 368), (367, 480), (367, 496), (368, 480), (368, 481), (368, 488), (368, 489), (368, 490), (368, 491), (368, 492), (368, 493), (368, 494), (368, 495), (369, 480), (369, 488), (369, 490), (369, 492), (369, 494), (376, 480), (376, 481), (377, 480), (378, 480), (378, 481), (379, 480), (380, 480), (380, 481), (381, 480), (382, 480), (382, 481), (383, 480)]
def fullParents353 : List (Word × Word) := [(1, 352), (32, 321), (33, 320), (33, 321), (33, 352), (64, 289), (65, 288), (65, 289), (65, 352), (96, 257), (96, 289), (96, 321), (97, 256), (97, 257), (97, 288), (97, 289), (97, 320), (97, 321), (97, 352), (257, 352), (288, 321), (289, 320), (289, 321), (289, 352), (321, 352), (361, 369), (361, 481), (361, 497), (363, 369), (363, 481), (363, 497), (365, 369), (365, 481), (365, 497), (367, 369), (367, 481), (367, 497), (369, 481), (369, 489), (369, 491), (369, 493), (369, 495), (377, 481), (379, 481), (381, 481), (383, 481)]
def fullParents360 : List (Word × Word) := [(8, 352), (32, 328), (40, 320), (40, 328), (40, 352), (64, 296), (72, 288), (72, 296), (72, 352), (96, 264), (96, 296), (96, 328), (104, 256), (104, 264), (104, 288), (104, 296), (104, 320), (104, 328), (104, 352), (264, 352), (288, 328), (296, 320), (296, 328), (296, 352), (328, 352), (361, 362), (361, 364), (361, 366), (361, 376), (361, 378), (361, 380), (361, 382), (361, 488), (361, 490), (361, 492), (361, 494), (361, 504), (361, 506), (361, 508), (361, 510), (362, 364), (362, 365), (362, 376), (362, 377), (362, 380), (362, 381), (362, 488), (362, 489), (362, 492), (362, 493), (362, 504), (362, 505), (362, 508), (362, 509), (363, 364), (363, 376), (363, 380), (363, 488), (363, 492), (363, 504), (363, 508), (364, 376), (364, 377), (364, 378), (364, 379), (364, 488), (364, 489), (364, 490), (364, 491), (364, 504), (364, 505), (364, 506), (364, 507), (365, 376), (365, 378), (365, 488), (365, 490), (365, 504), (365, 506), (366, 376), (366, 377), (366, 488), (366, 489), (366, 504), (366, 505), (367, 376), (367, 488), (367, 504), (376, 488), (376, 489), (376, 490), (376, 491), (376, 492), (376, 493), (376, 494), (376, 495), (377, 488), (377, 490), (377, 492), (377, 494), (378, 488), (378, 489), (378, 492), (378, 493), (379, 488), (379, 492), (380, 488), (380, 489), (380, 490), (380, 491), (381, 488), (381, 490), (382, 488), (382, 489), (383, 488)]
def fullParents361 : List (Word × Word) := [(1, 360), (8, 353), (9, 352), (9, 353), (9, 360), (32, 329), (33, 328), (33, 329), (33, 360), (40, 321), (40, 329), (40, 353), (41, 320), (41, 321), (41, 328), (41, 329), (41, 352), (41, 353), (41, 360), (64, 297), (65, 296), (65, 297), (65, 360), (72, 289), (72, 297), (72, 353), (73, 288), (73, 289), (73, 296), (73, 297), (73, 352), (73, 353), (73, 360), (96, 265), (96, 297), (96, 329), (97, 264), (97, 265), (97, 296), (97, 297), (97, 328), (97, 329), (97, 360), (104, 257), (104, 265), (104, 289), (104, 297), (104, 321), (104, 329), (104, 353), (105, 256), (105, 257), (105, 264), (105, 265), (105, 288), (105, 289), (105, 296), (105, 297), (105, 320), (105, 321), (105, 328), (105, 329), (105, 352), (105, 353), (105, 360), (257, 360), (264, 353), (265, 352), (265, 353), (265, 360), (288, 329), (289, 328), (289, 329), (289, 360), (296, 321), (296, 329), (296, 353), (297, 320), (297, 321), (297, 328), (297, 329), (297, 352), (297, 353), (297, 360), (321, 360), (328, 353), (329, 352), (329, 353), (329, 360), (353, 360), (363, 365), (363, 377), (363, 381), (363, 489), (363, 493), (363, 505), (363, 509), (365, 377), (365, 379), (365, 489), (365, 491), (365, 505), (365, 507), (367, 377), (367, 489), (367, 505), (377, 489), (377, 491), (377, 493), (377, 495), (379, 489), (379, 493), (381, 489), (381, 491), (383, 489)]
def fullParents362 : List (Word × Word) := [(42, 320), (42, 328), (42, 352), (42, 360), (64, 298), (72, 298), (96, 298), (104, 298), (106, 256), (106, 264), (106, 288), (106, 296), (106, 298), (106, 320), (106, 328), (106, 352), (106, 360), (298, 320), (298, 328), (298, 352), (298, 360), (363, 366), (363, 378), (363, 382), (363, 490), (363, 494), (363, 506), (363, 510), (366, 378), (366, 379), (366, 490), (366, 491), (366, 506), (366, 507), (367, 378), (367, 490), (367, 506), (378, 490), (378, 491), (378, 494), (378, 495), (379, 490), (379, 494), (382, 490), (382, 491), (383, 490)]
def fullParents363 : List (Word × Word) := [(1, 362), (9, 362), (33, 362), (41, 362), (42, 321), (42, 329), (42, 353), (42, 361), (43, 320), (43, 321), (43, 328), (43, 329), (43, 352), (43, 353), (43, 360), (43, 361), (43, 362), (64, 299), (65, 298), (65, 299), (65, 362), (72, 299), (73, 298), (73, 299), (73, 362), (96, 299), (97, 298), (97, 299), (97, 362), (104, 299), (105, 298), (105, 299), (105, 362), (106, 257), (106, 265), (106, 289), (106, 297), (106, 299), (106, 321), (106, 329), (106, 353), (106, 361), (107, 256), (107, 257), (107, 264), (107, 265), (107, 288), (107, 289), (107, 296), (107, 297), (107, 298), (107, 299), (107, 320), (107, 321), (107, 328), (107, 329), (107, 352), (107, 353), (107, 360), (107, 361), (107, 362), (257, 362), (265, 362), (289, 362), (297, 362), (298, 321), (298, 329), (298, 353), (298, 361), (299, 320), (299, 321), (299, 328), (299, 329), (299, 352), (299, 353), (299, 360), (299, 361), (299, 362), (321, 362), (329, 362), (353, 362), (361, 362), (367, 379), (367, 491), (367, 507), (379, 491), (379, 495), (383, 491)]
def fullParents364 : List (Word × Word) := [(32, 332), (40, 332), (76, 288), (76, 296), (76, 352), (76, 360), (96, 332), (104, 332), (108, 256), (108, 264), (108, 288), (108, 296), (108, 320), (108, 328), (108, 332), (108, 352), (108, 360), (288, 332), (296, 332), (332, 352), (332, 360), (365, 366), (365, 380), (365, 382), (365, 492), (365, 494), (365, 508), (365, 510), (366, 380), (366, 381), (366, 492), (366, 493), (366, 508), (366, 509), (367, 380), (367, 492), (367, 508), (380, 492), (380, 493), (380, 494), (380, 495), (381, 492), (381, 494), (382, 492), (382, 493), (383, 492)]
def fullParents365 : List (Word × Word) := [(1, 364), (9, 364), (32, 333), (33, 332), (33, 333), (33, 364), (40, 333), (41, 332), (41, 333), (41, 364), (65, 364), (73, 364), (76, 289), (76, 297), (76, 353), (76, 361), (77, 288), (77, 289), (77, 296), (77, 297), (77, 352), (77, 353), (77, 360), (77, 361), (77, 364), (96, 333), (97, 332), (97, 333), (97, 364), (104, 333), (105, 332), (105, 333), (105, 364), (108, 257), (108, 265), (108, 289), (108, 297), (108, 321), (108, 329), (108, 333), (108, 353), (108, 361), (109, 256), (109, 257), (109, 264), (109, 265), (109, 288), (109, 289), (109, 296), (109, 297), (109, 320), (109, 321), (109, 328), (109, 329), (109, 332), (109, 333), (109, 352), (109, 353), (109, 360), (109, 361), (109, 364), (257, 364), (265, 364), (288, 333), (289, 332), (289, 333), (289, 364), (296, 333), (297, 332), (297, 333), (297, 364), (321, 364), (329, 364), (332, 353), (332, 361), (333, 352), (333, 353), (333, 360), (333, 361), (333, 364), (353, 364), (361, 364), (367, 381), (367, 493), (367, 509), (381, 493), (381, 495), (383, 493)]
def fullParents366 : List (Word × Word) := [(42, 332), (42, 364), (76, 298), (76, 362), (106, 332), (106, 364), (108, 298), (108, 362), (110, 256), (110, 264), (110, 288), (110, 296), (110, 298), (110, 320), (110, 328), (110, 332), (110, 352), (110, 360), (110, 362), (110, 364), (298, 332), (298, 364), (332, 362), (362, 364), (367, 382), (367, 494), (367, 510), (382, 494), (382, 495), (383, 494)]
def fullParents367 : List (Word × Word) := [(1, 366), (9, 366), (33, 366), (41, 366), (42, 333), (42, 365), (43, 332), (43, 333), (43, 364), (43, 365), (43, 366), (65, 366), (73, 366), (76, 299), (76, 363), (77, 298), (77, 299), (77, 362), (77, 363), (77, 366), (97, 366), (105, 366), (106, 333), (106, 365), (107, 332), (107, 333), (107, 364), (107, 365), (107, 366), (108, 299), (108, 363), (109, 298), (109, 299), (109, 362), (109, 363), (109, 366), (110, 257), (110, 265), (110, 289), (110, 297), (110, 299), (110, 321), (110, 329), (110, 333), (110, 353), (110, 361), (110, 363), (110, 365), (111, 256), (111, 257), (111, 264), (111, 265), (111, 288), (111, 289), (111, 296), (111, 297), (111, 298), (111, 299), (111, 320), (111, 321), (111, 328), (111, 329), (111, 332), (111, 333), (111, 352), (111, 353), (111, 360), (111, 361), (111, 362), (111, 363), (111, 364), (111, 365), (111, 366), (257, 366), (265, 366), (289, 366), (297, 366), (298, 333), (298, 365), (299, 332), (299, 333), (299, 364), (299, 365), (299, 366), (321, 366), (329, 366), (332, 363), (333, 362), (333, 363), (333, 366), (353, 366), (361, 366), (362, 365), (363, 364), (363, 365), (363, 366), (365, 366), (383, 495)]
def fullParents368 : List (Word × Word) := [(112, 256), (112, 288), (112, 320), (112, 352), (369, 376), (369, 378), (369, 380), (369, 382), (369, 496), (369, 504), (369, 506), (369, 508), (369, 510), (376, 496), (376, 497), (377, 496), (378, 496), (378, 497), (379, 496), (380, 496), (380, 497), (381, 496), (382, 496), (382, 497), (383, 496)]
def fullParents369 : List (Word × Word) := [(1, 368), (33, 368), (65, 368), (97, 368), (112, 257), (112, 289), (112, 321), (112, 353), (113, 256), (113, 257), (113, 288), (113, 289), (113, 320), (113, 321), (113, 352), (113, 353), (113, 368), (257, 368), (289, 368), (321, 368), (353, 368), (377, 497), (379, 497), (381, 497), (383, 497)]
def fullParents376 : List (Word × Word) := [(8, 368), (40, 368), (72, 368), (104, 368), (112, 264), (112, 296), (112, 328), (112, 360), (120, 256), (120, 264), (120, 288), (120, 296), (120, 320), (120, 328), (120, 352), (120, 360), (120, 368), (264, 368), (296, 368), (328, 368), (360, 368), (377, 378), (377, 380), (377, 382), (377, 504), (377, 506), (377, 508), (377, 510), (378, 380), (378, 381), (378, 504), (378, 505), (378, 508), (378, 509), (379, 380), (379, 504), (379, 508), (380, 504), (380, 505), (380, 506), (380, 507), (381, 504), (381, 506), (382, 504), (382, 505), (383, 504)]
def fullParents377 : List (Word × Word) := [(1, 376), (8, 369), (9, 368), (9, 369), (9, 376), (33, 376), (40, 369), (41, 368), (41, 369), (41, 376), (65, 376), (72, 369), (73, 368), (73, 369), (73, 376), (97, 376), (104, 369), (105, 368), (105, 369), (105, 376), (112, 265), (112, 297), (112, 329), (112, 361), (113, 264), (113, 265), (113, 296), (113, 297), (113, 328), (113, 329), (113, 360), (113, 361), (113, 376), (120, 257), (120, 265), (120, 289), (120, 297), (120, 321), (120, 329), (120, 353), (120, 361), (120, 369), (121, 256), (121, 257), (121, 264), (121, 265), (121, 288), (121, 289), (121, 296), (121, 297), (121, 320), (121, 321), (121, 328), (121, 329), (121, 352), (121, 353), (121, 360), (121, 361), (121, 368), (121, 369), (121, 376), (257, 376), (264, 369), (265, 368), (265, 369), (265, 376), (289, 376), (296, 369), (297, 368), (297, 369), (297, 376), (321, 376), (328, 369), (329, 368), (329, 369), (329, 376), (353, 376), (360, 369), (361, 368), (361, 369), (361, 376), (369, 376), (379, 381), (379, 505), (379, 509), (381, 505), (381, 507), (383, 505)]
def fullParents378 : List (Word × Word) := [(42, 368), (42, 376), (106, 368), (106, 376), (112, 298), (112, 362), (120, 298), (120, 362), (122, 256), (122, 264), (122, 288), (122, 296), (122, 298), (122, 320), (122, 328), (122, 352), (122, 360), (122, 362), (122, 368), (122, 376), (298, 368), (298, 376), (362, 368), (362, 376), (379, 382), (379, 506), (379, 510), (382, 506), (382, 507), (383, 506)]
def fullParents379 : List (Word × Word) := [(1, 378), (9, 378), (33, 378), (41, 378), (42, 369), (42, 377), (43, 368), (43, 369), (43, 376), (43, 377), (43, 378), (65, 378), (73, 378), (97, 378), (105, 378), (106, 369), (106, 377), (107, 368), (107, 369), (107, 376), (107, 377), (107, 378), (112, 299), (112, 363), (113, 298), (113, 299), (113, 362), (113, 363), (113, 378), (120, 299), (120, 363), (121, 298), (121, 299), (121, 362), (121, 363), (121, 378), (122, 257), (122, 265), (122, 289), (122, 297), (122, 299), (122, 321), (122, 329), (122, 353), (122, 361), (122, 363), (122, 369), (122, 377), (123, 256), (123, 257), (123, 264), (123, 265), (123, 288), (123, 289), (123, 296), (123, 297), (123, 298), (123, 299), (123, 320), (123, 321), (123, 328), (123, 329), (123, 352), (123, 353), (123, 360), (123, 361), (123, 362), (123, 363), (123, 368), (123, 369), (123, 376), (123, 377), (123, 378), (257, 378), (265, 378), (289, 378), (297, 378), (298, 369), (298, 377), (299, 368), (299, 369), (299, 376), (299, 377), (299, 378), (321, 378), (329, 378), (353, 378), (361, 378), (362, 369), (362, 377), (363, 368), (363, 369), (363, 376), (363, 377), (363, 378), (369, 378), (377, 378), (383, 507)]
def fullParents380 : List (Word × Word) := [(76, 368), (76, 376), (108, 368), (108, 376), (112, 332), (112, 364), (120, 332), (120, 364), (124, 256), (124, 264), (124, 288), (124, 296), (124, 320), (124, 328), (124, 332), (124, 352), (124, 360), (124, 364), (124, 368), (124, 376), (332, 368), (332, 376), (364, 368), (364, 376), (381, 382), (381, 508), (381, 510), (382, 508), (382, 509), (383, 508)]
def fullParents381 : List (Word × Word) := [(1, 380), (9, 380), (33, 380), (41, 380), (65, 380), (73, 380), (76, 369), (76, 377), (77, 368), (77, 369), (77, 376), (77, 377), (77, 380), (97, 380), (105, 380), (108, 369), (108, 377), (109, 368), (109, 369), (109, 376), (109, 377), (109, 380), (112, 333), (112, 365), (113, 332), (113, 333), (113, 364), (113, 365), (113, 380), (120, 333), (120, 365), (121, 332), (121, 333), (121, 364), (121, 365), (121, 380), (124, 257), (124, 265), (124, 289), (124, 297), (124, 321), (124, 329), (124, 333), (124, 353), (124, 361), (124, 365), (124, 369), (124, 377), (125, 256), (125, 257), (125, 264), (125, 265), (125, 288), (125, 289), (125, 296), (125, 297), (125, 320), (125, 321), (125, 328), (125, 329), (125, 332), (125, 333), (125, 352), (125, 353), (125, 360), (125, 361), (125, 364), (125, 365), (125, 368), (125, 369), (125, 376), (125, 377), (125, 380), (257, 380), (265, 380), (289, 380), (297, 380), (321, 380), (329, 380), (332, 369), (332, 377), (333, 368), (333, 369), (333, 376), (333, 377), (333, 380), (353, 380), (361, 380), (364, 369), (364, 377), (365, 368), (365, 369), (365, 376), (365, 377), (365, 380), (369, 380), (377, 380), (383, 509)]
def fullParents382 : List (Word × Word) := [(42, 380), (76, 378), (106, 380), (108, 378), (110, 368), (110, 376), (110, 378), (110, 380), (112, 366), (120, 366), (122, 332), (122, 364), (122, 366), (122, 380), (124, 298), (124, 362), (124, 366), (124, 378), (126, 256), (126, 264), (126, 288), (126, 296), (126, 298), (126, 320), (126, 328), (126, 332), (126, 352), (126, 360), (126, 362), (126, 364), (126, 366), (126, 368), (126, 376), (126, 378), (126, 380), (298, 380), (332, 378), (362, 380), (364, 378), (366, 368), (366, 376), (366, 378), (366, 380), (378, 380), (383, 510)]
def fullParents383 : List (Word × Word) := [(1, 382), (9, 382), (33, 382), (41, 382), (42, 381), (43, 380), (43, 381), (43, 382), (65, 382), (73, 382), (76, 379), (77, 378), (77, 379), (77, 382), (97, 382), (105, 382), (106, 381), (107, 380), (107, 381), (107, 382), (108, 379), (109, 378), (109, 379), (109, 382), (110, 369), (110, 377), (110, 379), (110, 381), (111, 368), (111, 369), (111, 376), (111, 377), (111, 378), (111, 379), (111, 380), (111, 381), (111, 382), (112, 367), (113, 366), (113, 367), (113, 382), (120, 367), (121, 366), (121, 367), (121, 382), (122, 333), (122, 365), (122, 367), (122, 381), (123, 332), (123, 333), (123, 364), (123, 365), (123, 366), (123, 367), (123, 380), (123, 381), (123, 382), (124, 299), (124, 363), (124, 367), (124, 379), (125, 298), (125, 299), (125, 362), (125, 363), (125, 366), (125, 367), (125, 378), (125, 379), (125, 382), (126, 257), (126, 265), (126, 289), (126, 297), (126, 299), (126, 321), (126, 329), (126, 333), (126, 353), (126, 361), (126, 363), (126, 365), (126, 367), (126, 369), (126, 377), (126, 379), (126, 381), (127, 256), (127, 257), (127, 264), (127, 265), (127, 288), (127, 289), (127, 296), (127, 297), (127, 298), (127, 299), (127, 320), (127, 321), (127, 328), (127, 329), (127, 332), (127, 333), (127, 352), (127, 353), (127, 360), (127, 361), (127, 362), (127, 363), (127, 364), (127, 365), (127, 366), (127, 367), (127, 368), (127, 369), (127, 376), (127, 377), (127, 378), (127, 379), (127, 380), (127, 381), (127, 382), (257, 382), (265, 382), (289, 382), (297, 382), (298, 381), (299, 380), (299, 381), (299, 382), (321, 382), (329, 382), (332, 379), (333, 378), (333, 379), (333, 382), (353, 382), (361, 382), (362, 381), (363, 380), (363, 381), (363, 382), (364, 379), (365, 378), (365, 379), (365, 382), (366, 369), (366, 377), (366, 379), (366, 381), (367, 368), (367, 369), (367, 376), (367, 377), (367, 378), (367, 379), (367, 380), (367, 381), (367, 382), (369, 382), (377, 382), (378, 381), (379, 380), (379, 381), (379, 382), (381, 382)]
def fullParents384 : List (Word × Word) := [(128, 256), (385, 392), (385, 416), (385, 424), (385, 426), (385, 448), (385, 456), (385, 460), (385, 480), (385, 488), (385, 490), (385, 492), (385, 494), (385, 496), (385, 504), (385, 506), (385, 508), (385, 510), (392, 416), (392, 417), (392, 448), (392, 449), (392, 480), (392, 481), (392, 496), (392, 497), (393, 416), (393, 448), (393, 480), (393, 496), (416, 448), (416, 449), (416, 456), (416, 457), (416, 460), (416, 461), (417, 448), (417, 456), (417, 460), (424, 448), (424, 449), (425, 448), (426, 448), (426, 449), (427, 448)]
def fullParents385 : List (Word × Word) := [(1, 384), (128, 257), (129, 256), (129, 257), (129, 384), (257, 384), (393, 417), (393, 449), (393, 481), (393, 497), (417, 449), (417, 457), (417, 461), (425, 449), (427, 449)]
def fullParents392 : List (Word × Word) := [(8, 384), (128, 264), (136, 256), (136, 264), (136, 384), (264, 384), (393, 424), (393, 426), (393, 456), (393, 460), (393, 488), (393, 490), (393, 492), (393, 494), (393, 504), (393, 506), (393, 508), (393, 510), (424, 456), (424, 457), (424, 460), (424, 461), (425, 456), (425, 460), (426, 456), (426, 457), (426, 460), (426, 461), (427, 456), (427, 460)]
def fullParents393 : List (Word × Word) := [(1, 392), (8, 385), (9, 384), (9, 385), (9, 392), (128, 265), (129, 264), (129, 265), (129, 392), (136, 257), (136, 265), (136, 385), (137, 256), (137, 257), (137, 264), (137, 265), (137, 384), (137, 385), (137, 392), (257, 392), (264, 385), (265, 384), (265, 385), (265, 392), (385, 392), (425, 457), (425, 461), (427, 457), (427, 461)]
def fullParents416 : List (Word × Word) := [(32, 384), (128, 288), (160, 256), (160, 288), (160, 384), (288, 384), (417, 424), (417, 426), (417, 480), (417, 488), (417, 490), (417, 492), (417, 494), (417, 496), (417, 504), (417, 506), (417, 508), (417, 510), (424, 480), (424, 481), (424, 496), (424, 497), (425, 480), (425, 496), (426, 480), (426, 481), (426, 496), (426, 497), (427, 480), (427, 496)]
def fullParents417 : List (Word × Word) := [(1, 416), (32, 385), (33, 384), (33, 385), (33, 416), (128, 289), (129, 288), (129, 289), (129, 416), (160, 257), (160, 289), (160, 385), (161, 256), (161, 257), (161, 288), (161, 289), (161, 384), (161, 385), (161, 416), (257, 416), (288, 385), (289, 384), (289, 385), (289, 416), (385, 416), (425, 481), (425, 497), (427, 481), (427, 497)]
def fullParents424 : List (Word × Word) := [(8, 416), (32, 392), (40, 384), (40, 392), (40, 416), (128, 296), (136, 288), (136, 296), (136, 416), (160, 264), (160, 296), (160, 392), (168, 256), (168, 264), (168, 288), (168, 296), (168, 384), (168, 392), (168, 416), (264, 416), (288, 392), (296, 384), (296, 392), (296, 416), (392, 416), (425, 426), (425, 488), (425, 490), (425, 492), (425, 494), (425, 504), (425, 506), (425, 508), (425, 510), (426, 488), (426, 489), (426, 492), (426, 493), (426, 504), (426, 505), (426, 508), (426, 509), (427, 488), (427, 492), (427, 504), (427, 508)]
def fullParents425 : List (Word × Word) := [(1, 424), (8, 417), (9, 416), (9, 417), (9, 424), (32, 393), (33, 392), (33, 393), (33, 424), (40, 385), (40, 393), (40, 417), (41, 384), (41, 385), (41, 392), (41, 393), (41, 416), (41, 417), (41, 424), (128, 297), (129, 296), (129, 297), (129, 424), (136, 289), (136, 297), (136, 417), (137, 288), (137, 289), (137, 296), (137, 297), (137, 416), (137, 417), (137, 424), (160, 265), (160, 297), (160, 393), (161, 264), (161, 265), (161, 296), (161, 297), (161, 392), (161, 393), (161, 424), (168, 257), (168, 265), (168, 289), (168, 297), (168, 385), (168, 393), (168, 417), (169, 256), (169, 257), (169, 264), (169, 265), (169, 288), (169, 289), (169, 296), (169, 297), (169, 384), (169, 385), (169, 392), (169, 393), (169, 416), (169, 417), (169, 424), (257, 424), (264, 417), (265, 416), (265, 417), (265, 424), (288, 393), (289, 392), (289, 393), (289, 424), (296, 385), (296, 393), (296, 417), (297, 384), (297, 385), (297, 392), (297, 393), (297, 416), (297, 417), (297, 424), (385, 424), (392, 417), (393, 416), (393, 417), (393, 424), (417, 424), (427, 489), (427, 493), (427, 505), (427, 509)]
def fullParents426 : List (Word × Word) := [(42, 384), (42, 392), (42, 416), (42, 424), (128, 298), (136, 298), (160, 298), (168, 298), (170, 256), (170, 264), (170, 288), (170, 296), (170, 298), (170, 384), (170, 392), (170, 416), (170, 424), (298, 384), (298, 392), (298, 416), (298, 424), (427, 490), (427, 494), (427, 506), (427, 510)]
def fullParents427 : List (Word × Word) := [(1, 426), (9, 426), (33, 426), (41, 426), (42, 385), (42, 393), (42, 417), (42, 425), (43, 384), (43, 385), (43, 392), (43, 393), (43, 416), (43, 417), (43, 424), (43, 425), (43, 426), (128, 299), (129, 298), (129, 299), (129, 426), (136, 299), (137, 298), (137, 299), (137, 426), (160, 299), (161, 298), (161, 299), (161, 426), (168, 299), (169, 298), (169, 299), (169, 426), (170, 257), (170, 265), (170, 289), (170, 297), (170, 299), (170, 385), (170, 393), (170, 417), (170, 425), (171, 256), (171, 257), (171, 264), (171, 265), (171, 288), (171, 289), (171, 296), (171, 297), (171, 298), (171, 299), (171, 384), (171, 385), (171, 392), (171, 393), (171, 416), (171, 417), (171, 424), (171, 425), (171, 426), (257, 426), (265, 426), (289, 426), (297, 426), (298, 385), (298, 393), (298, 417), (298, 425), (299, 384), (299, 385), (299, 392), (299, 393), (299, 416), (299, 417), (299, 424), (299, 425), (299, 426), (385, 426), (393, 426), (417, 426), (425, 426)]
def fullParents448 : List (Word × Word) := [(64, 384), (128, 320), (192, 256), (192, 320), (192, 384), (320, 384), (449, 456), (449, 460), (449, 480), (449, 488), (449, 490), (449, 492), (449, 494), (449, 496), (449, 504), (449, 506), (449, 508), (449, 510), (456, 480), (456, 481), (456, 496), (456, 497), (457, 480), (457, 496), (460, 480), (460, 481), (460, 496), (460, 497), (461, 480), (461, 496)]
def fullParents449 : List (Word × Word) := [(1, 448), (64, 385), (65, 384), (65, 385), (65, 448), (128, 321), (129, 320), (129, 321), (129, 448), (192, 257), (192, 321), (192, 385), (193, 256), (193, 257), (193, 320), (193, 321), (193, 384), (193, 385), (193, 448), (257, 448), (320, 385), (321, 384), (321, 385), (321, 448), (385, 448), (457, 481), (457, 497), (461, 481), (461, 497)]
def fullParents456 : List (Word × Word) := [(8, 448), (64, 392), (72, 384), (72, 392), (72, 448), (128, 328), (136, 320), (136, 328), (136, 448), (192, 264), (192, 328), (192, 392), (200, 256), (200, 264), (200, 320), (200, 328), (200, 384), (200, 392), (200, 448), (264, 448), (320, 392), (328, 384), (328, 392), (328, 448), (392, 448), (457, 460), (457, 488), (457, 490), (457, 492), (457, 494), (457, 504), (457, 506), (457, 508), (457, 510), (460, 488), (460, 489), (460, 490), (460, 491), (460, 504), (460, 505), (460, 506), (460, 507), (461, 488), (461, 490), (461, 504), (461, 506)]
def fullParents457 : List (Word × Word) := [(1, 456), (8, 449), (9, 448), (9, 449), (9, 456), (64, 393), (65, 392), (65, 393), (65, 456), (72, 385), (72, 393), (72, 449), (73, 384), (73, 385), (73, 392), (73, 393), (73, 448), (73, 449), (73, 456), (128, 329), (129, 328), (129, 329), (129, 456), (136, 321), (136, 329), (136, 449), (137, 320), (137, 321), (137, 328), (137, 329), (137, 448), (137, 449), (137, 456), (192, 265), (192, 329), (192, 393), (193, 264), (193, 265), (193, 328), (193, 329), (193, 392), (193, 393), (193, 456), (200, 257), (200, 265), (200, 321), (200, 329), (200, 385), (200, 393), (200, 449), (201, 256), (201, 257), (201, 264), (201, 265), (201, 320), (201, 321), (201, 328), (201, 329), (201, 384), (201, 385), (201, 392), (201, 393), (201, 448), (201, 449), (201, 456), (257, 456), (264, 449), (265, 448), (265, 449), (265, 456), (320, 393), (321, 392), (321, 393), (321, 456), (328, 385), (328, 393), (328, 449), (329, 384), (329, 385), (329, 392), (329, 393), (329, 448), (329, 449), (329, 456), (385, 456), (392, 449), (393, 448), (393, 449), (393, 456), (449, 456), (461, 489), (461, 491), (461, 505), (461, 507)]
def fullParents460 : List (Word × Word) := [(76, 384), (76, 392), (76, 448), (76, 456), (128, 332), (136, 332), (192, 332), (200, 332), (204, 256), (204, 264), (204, 320), (204, 328), (204, 332), (204, 384), (204, 392), (204, 448), (204, 456), (332, 384), (332, 392), (332, 448), (332, 456), (461, 492), (461, 494), (461, 508), (461, 510)]
def fullParents461 : List (Word × Word) := [(1, 460), (9, 460), (65, 460), (73, 460), (76, 385), (76, 393), (76, 449), (76, 457), (77, 384), (77, 385), (77, 392), (77, 393), (77, 448), (77, 449), (77, 456), (77, 457), (77, 460), (128, 333), (129, 332), (129, 333), (129, 460), (136, 333), (137, 332), (137, 333), (137, 460), (192, 333), (193, 332), (193, 333), (193, 460), (200, 333), (201, 332), (201, 333), (201, 460), (204, 257), (204, 265), (204, 321), (204, 329), (204, 333), (204, 385), (204, 393), (204, 449), (204, 457), (205, 256), (205, 257), (205, 264), (205, 265), (205, 320), (205, 321), (205, 328), (205, 329), (205, 332), (205, 333), (205, 384), (205, 385), (205, 392), (205, 393), (205, 448), (205, 449), (205, 456), (205, 457), (205, 460), (257, 460), (265, 460), (321, 460), (329, 460), (332, 385), (332, 393), (332, 449), (332, 457), (333, 384), (333, 385), (333, 392), (333, 393), (333, 448), (333, 449), (333, 456), (333, 457), (333, 460), (385, 460), (393, 460), (449, 460), (457, 460)]
def fullParents480 : List (Word × Word) := [(32, 448), (64, 416), (96, 384), (96, 416), (96, 448), (128, 352), (160, 320), (160, 352), (160, 448), (192, 288), (192, 352), (192, 416), (224, 256), (224, 288), (224, 320), (224, 352), (224, 384), (224, 416), (224, 448), (288, 448), (320, 416), (352, 384), (352, 416), (352, 448), (416, 448), (481, 488), (481, 490), (481, 492), (481, 494), (481, 496), (481, 504), (481, 506), (481, 508), (481, 510), (488, 496), (488, 497), (489, 496), (490, 496), (490, 497), (491, 496), (492, 496), (492, 497), (493, 496), (494, 496), (494, 497), (495, 496)]
def fullParents481 : List (Word × Word) := [(1, 480), (32, 449), (33, 448), (33, 449), (33, 480), (64, 417), (65, 416), (65, 417), (65, 480), (96, 385), (96, 417), (96, 449), (97, 384), (97, 385), (97, 416), (97, 417), (97, 448), (97, 449), (97, 480), (128, 353), (129, 352), (129, 353), (129, 480), (160, 321), (160, 353), (160, 449), (161, 320), (161, 321), (161, 352), (161, 353), (161, 448), (161, 449), (161, 480), (192, 289), (192, 353), (192, 417), (193, 288), (193, 289), (193, 352), (193, 353), (193, 416), (193, 417), (193, 480), (224, 257), (224, 289), (224, 321), (224, 353), (224, 385), (224, 417), (224, 449), (225, 256), (225, 257), (225, 288), (225, 289), (225, 320), (225, 321), (225, 352), (225, 353), (225, 384), (225, 385), (225, 416), (225, 417), (225, 448), (225, 449), (225, 480), (257, 480), (288, 449), (289, 448), (289, 449), (289, 480), (320, 417), (321, 416), (321, 417), (321, 480), (352, 385), (352, 417), (352, 449), (353, 384), (353, 385), (353, 416), (353, 417), (353, 448), (353, 449), (353, 480), (385, 480), (416, 449), (417, 448), (417, 449), (417, 480), (449, 480), (489, 497), (491, 497), (493, 497), (495, 497)]
def fullParents488 : List (Word × Word) := [(8, 480), (32, 456), (40, 448), (40, 456), (40, 480), (64, 424), (72, 416), (72, 424), (72, 480), (96, 392), (96, 424), (96, 456), (104, 384), (104, 392), (104, 416), (104, 424), (104, 448), (104, 456), (104, 480), (128, 360), (136, 352), (136, 360), (136, 480), (160, 328), (160, 360), (160, 456), (168, 320), (168, 328), (168, 352), (168, 360), (168, 448), (168, 456), (168, 480), (192, 296), (192, 360), (192, 424), (200, 288), (200, 296), (200, 352), (200, 360), (200, 416), (200, 424), (200, 480), (224, 264), (224, 296), (224, 328), (224, 360), (224, 392), (224, 424), (224, 456), (232, 256), (232, 264), (232, 288), (232, 296), (232, 320), (232, 328), (232, 352), (232, 360), (232, 384), (232, 392), (232, 416), (232, 424), (232, 448), (232, 456), (232, 480), (264, 480), (288, 456), (296, 448), (296, 456), (296, 480), (320, 424), (328, 416), (328, 424), (328, 480), (352, 392), (352, 424), (352, 456), (360, 384), (360, 392), (360, 416), (360, 424), (360, 448), (360, 456), (360, 480), (392, 480), (416, 456), (424, 448), (424, 456), (424, 480), (456, 480), (489, 490), (489, 492), (489, 494), (489, 504), (489, 506), (489, 508), (489, 510), (490, 492), (490, 493), (490, 504), (490, 505), (490, 508), (490, 509), (491, 492), (491, 504), (491, 508), (492, 504), (492, 505), (492, 506), (492, 507), (493, 504), (493, 506), (494, 504), (494, 505), (495, 504)]
def fullParents489 : List (Word × Word) := [(1, 488), (8, 481), (9, 480), (9, 481), (9, 488), (32, 457), (33, 456), (33, 457), (33, 488), (40, 449), (40, 457), (40, 481), (41, 448), (41, 449), (41, 456), (41, 457), (41, 480), (41, 481), (41, 488), (64, 425), (65, 424), (65, 425), (65, 488), (72, 417), (72, 425), (72, 481), (73, 416), (73, 417), (73, 424), (73, 425), (73, 480), (73, 481), (73, 488), (96, 393), (96, 425), (96, 457), (97, 392), (97, 393), (97, 424), (97, 425), (97, 456), (97, 457), (97, 488), (104, 385), (104, 393), (104, 417), (104, 425), (104, 449), (104, 457), (104, 481), (105, 384), (105, 385), (105, 392), (105, 393), (105, 416), (105, 417), (105, 424), (105, 425), (105, 448), (105, 449), (105, 456), (105, 457), (105, 480), (105, 481), (105, 488), (128, 361), (129, 360), (129, 361), (129, 488), (136, 353), (136, 361), (136, 481), (137, 352), (137, 353), (137, 360), (137, 361), (137, 480), (137, 481), (137, 488), (160, 329), (160, 361), (160, 457), (161, 328), (161, 329), (161, 360), (161, 361), (161, 456), (161, 457), (161, 488), (168, 321), (168, 329), (168, 353), (168, 361), (168, 449), (168, 457), (168, 481), (169, 320), (169, 321), (169, 328), (169, 329), (169, 352), (169, 353), (169, 360), (169, 361), (169, 448), (169, 449), (169, 456), (169, 457), (169, 480), (169, 481), (169, 488), (192, 297), (192, 361), (192, 425), (193, 296), (193, 297), (193, 360), (193, 361), (193, 424), (193, 425), (193, 488), (200, 289), (200, 297), (200, 353), (200, 361), (200, 417), (200, 425), (200, 481), (201, 288), (201, 289), (201, 296), (201, 297), (201, 352), (201, 353), (201, 360), (201, 361), (201, 416), (201, 417), (201, 424), (201, 425), (201, 480), (201, 481), (201, 488), (224, 265), (224, 297), (224, 329), (224, 361), (224, 393), (224, 425), (224, 457), (225, 264), (225, 265), (225, 296), (225, 297), (225, 328), (225, 329), (225, 360), (225, 361), (225, 392), (225, 393), (225, 424), (225, 425), (225, 456), (225, 457), (225, 488), (232, 257), (232, 265), (232, 289), (232, 297), (232, 321), (232, 329), (232, 353), (232, 361), (232, 385), (232, 393), (232, 417), (232, 425), (232, 449), (232, 457), (232, 481), (233, 256), (233, 257), (233, 264), (233, 265), (233, 288), (233, 289), (233, 296), (233, 297), (233, 320), (233, 321), (233, 328), (233, 329), (233, 352), (233, 353), (233, 360), (233, 361), (233, 384), (233, 385), (233, 392), (233, 393), (233, 416), (233, 417), (233, 424), (233, 425), (233, 448), (233, 449), (233, 456), (233, 457), (233, 480), (233, 481), (233, 488), (257, 488), (264, 481), (265, 480), (265, 481), (265, 488), (288, 457), (289, 456), (289, 457), (289, 488), (296, 449), (296, 457), (296, 481), (297, 448), (297, 449), (297, 456), (297, 457), (297, 480), (297, 481), (297, 488), (320, 425), (321, 424), (321, 425), (321, 488), (328, 417), (328, 425), (328, 481), (329, 416), (329, 417), (329, 424), (329, 425), (329, 480), (329, 481), (329, 488), (352, 393), (352, 425), (352, 457), (353, 392), (353, 393), (353, 424), (353, 425), (353, 456), (353, 457), (353, 488), (360, 385), (360, 393), (360, 417), (360, 425), (360, 449), (360, 457), (360, 481), (361, 384), (361, 385), (361, 392), (361, 393), (361, 416), (361, 417), (361, 424), (361, 425), (361, 448), (361, 449), (361, 456), (361, 457), (361, 480), (361, 481), (361, 488), (385, 488), (392, 481), (393, 480), (393, 481), (393, 488), (416, 457), (417, 456), (417, 457), (417, 488), (424, 449), (424, 457), (424, 481), (425, 448), (425, 449), (425, 456), (425, 457), (425, 480), (425, 481), (425, 488), (449, 488), (456, 481), (457, 480), (457, 481), (457, 488), (481, 488), (491, 493), (491, 505), (491, 509), (493, 505), (493, 507), (495, 505)]
def fullParents490 : List (Word × Word) := [(42, 448), (42, 456), (42, 480), (42, 488), (64, 426), (72, 426), (96, 426), (104, 426), (106, 384), (106, 392), (106, 416), (106, 424), (106, 426), (106, 448), (106, 456), (106, 480), (106, 488), (128, 362), (136, 362), (160, 362), (168, 362), (170, 320), (170, 328), (170, 352), (170, 360), (170, 362), (170, 448), (170, 456), (170, 480), (170, 488), (192, 298), (192, 362), (192, 426), (200, 298), (200, 362), (200, 426), (224, 298), (224, 362), (224, 426), (232, 298), (232, 362), (232, 426), (234, 256), (234, 264), (234, 288), (234, 296), (234, 298), (234, 320), (234, 328), (234, 352), (234, 360), (234, 362), (234, 384), (234, 392), (234, 416), (234, 424), (234, 426), (234, 448), (234, 456), (234, 480), (234, 488), (298, 448), (298, 456), (298, 480), (298, 488), (320, 426), (328, 426), (352, 426), (360, 426), (362, 384), (362, 392), (362, 416), (362, 424), (362, 426), (362, 448), (362, 456), (362, 480), (362, 488), (426, 448), (426, 456), (426, 480), (426, 488), (491, 494), (491, 506), (491, 510), (494, 506), (494, 507), (495, 506)]
def fullParents491 : List (Word × Word) := [(1, 490), (9, 490), (33, 490), (41, 490), (42, 449), (42, 457), (42, 481), (42, 489), (43, 448), (43, 449), (43, 456), (43, 457), (43, 480), (43, 481), (43, 488), (43, 489), (43, 490), (64, 427), (65, 426), (65, 427), (65, 490), (72, 427), (73, 426), (73, 427), (73, 490), (96, 427), (97, 426), (97, 427), (97, 490), (104, 427), (105, 426), (105, 427), (105, 490), (106, 385), (106, 393), (106, 417), (106, 425), (106, 427), (106, 449), (106, 457), (106, 481), (106, 489), (107, 384), (107, 385), (107, 392), (107, 393), (107, 416), (107, 417), (107, 424), (107, 425), (107, 426), (107, 427), (107, 448), (107, 449), (107, 456), (107, 457), (107, 480), (107, 481), (107, 488), (107, 489), (107, 490), (128, 363), (129, 362), (129, 363), (129, 490), (136, 363), (137, 362), (137, 363), (137, 490), (160, 363), (161, 362), (161, 363), (161, 490), (168, 363), (169, 362), (169, 363), (169, 490), (170, 321), (170, 329), (170, 353), (170, 361), (170, 363), (170, 449), (170, 457), (170, 481), (170, 489), (171, 320), (171, 321), (171, 328), (171, 329), (171, 352), (171, 353), (171, 360), (171, 361), (171, 362), (171, 363), (171, 448), (171, 449), (171, 456), (171, 457), (171, 480), (171, 481), (171, 488), (171, 489), (171, 490), (192, 299), (192, 363), (192, 427), (193, 298), (193, 299), (193, 362), (193, 363), (193, 426), (193, 427), (193, 490), (200, 299), (200, 363), (200, 427), (201, 298), (201, 299), (201, 362), (201, 363), (201, 426), (201, 427), (201, 490), (224, 299), (224, 363), (224, 427), (225, 298), (225, 299), (225, 362), (225, 363), (225, 426), (225, 427), (225, 490), (232, 299), (232, 363), (232, 427), (233, 298), (233, 299), (233, 362), (233, 363), (233, 426), (233, 427), (233, 490), (234, 257), (234, 265), (234, 289), (234, 297), (234, 299), (234, 321), (234, 329), (234, 353), (234, 361), (234, 363), (234, 385), (234, 393), (234, 417), (234, 425), (234, 427), (234, 449), (234, 457), (234, 481), (234, 489), (235, 256), (235, 257), (235, 264), (235, 265), (235, 288), (235, 289), (235, 296), (235, 297), (235, 298), (235, 299), (235, 320), (235, 321), (235, 328), (235, 329), (235, 352), (235, 353), (235, 360), (235, 361), (235, 362), (235, 363), (235, 384), (235, 385), (235, 392), (235, 393), (235, 416), (235, 417), (235, 424), (235, 425), (235, 426), (235, 427), (235, 448), (235, 449), (235, 456), (235, 457), (235, 480), (235, 481), (235, 488), (235, 489), (235, 490), (257, 490), (265, 490), (289, 490), (297, 490), (298, 449), (298, 457), (298, 481), (298, 489), (299, 448), (299, 449), (299, 456), (299, 457), (299, 480), (299, 481), (299, 488), (299, 489), (299, 490), (320, 427), (321, 426), (321, 427), (321, 490), (328, 427), (329, 426), (329, 427), (329, 490), (352, 427), (353, 426), (353, 427), (353, 490), (360, 427), (361, 426), (361, 427), (361, 490), (362, 385), (362, 393), (362, 417), (362, 425), (362, 427), (362, 449), (362, 457), (362, 481), (362, 489), (363, 384), (363, 385), (363, 392), (363, 393), (363, 416), (363, 417), (363, 424), (363, 425), (363, 426), (363, 427), (363, 448), (363, 449), (363, 456), (363, 457), (363, 480), (363, 481), (363, 488), (363, 489), (363, 490), (385, 490), (393, 490), (417, 490), (425, 490), (426, 449), (426, 457), (426, 481), (426, 489), (427, 448), (427, 449), (427, 456), (427, 457), (427, 480), (427, 481), (427, 488), (427, 489), (427, 490), (449, 490), (457, 490), (481, 490), (489, 490), (495, 507)]
def fullParents492 : List (Word × Word) := [(32, 460), (40, 460), (76, 416), (76, 424), (76, 480), (76, 488), (96, 460), (104, 460), (108, 384), (108, 392), (108, 416), (108, 424), (108, 448), (108, 456), (108, 460), (108, 480), (108, 488), (128, 364), (136, 364), (160, 332), (160, 364), (160, 460), (168, 332), (168, 364), (168, 460), (192, 364), (200, 364), (204, 288), (204, 296), (204, 352), (204, 360), (204, 364), (204, 416), (204, 424), (204, 480), (204, 488), (224, 332), (224, 364), (224, 460), (232, 332), (232, 364), (232, 460), (236, 256), (236, 264), (236, 288), (236, 296), (236, 320), (236, 328), (236, 332), (236, 352), (236, 360), (236, 364), (236, 384), (236, 392), (236, 416), (236, 424), (236, 448), (236, 456), (236, 460), (236, 480), (236, 488), (288, 460), (296, 460), (332, 416), (332, 424), (332, 480), (332, 488), (352, 460), (360, 460), (364, 384), (364, 392), (364, 416), (364, 424), (364, 448), (364, 456), (364, 460), (364, 480), (364, 488), (416, 460), (424, 460), (460, 480), (460, 488), (493, 494), (493, 508), (493, 510), (494, 508), (494, 509), (495, 508)]
def fullParents493 : List (Word × Word) := [(1, 492), (9, 492), (32, 461), (33, 460), (33, 461), (33, 492), (40, 461), (41, 460), (41, 461), (41, 492), (65, 492), (73, 492), (76, 417), (76, 425), (76, 481), (76, 489), (77, 416), (77, 417), (77, 424), (77, 425), (77, 480), (77, 481), (77, 488), (77, 489), (77, 492), (96, 461), (97, 460), (97, 461), (97, 492), (104, 461), (105, 460), (105, 461), (105, 492), (108, 385), (108, 393), (108, 417), (108, 425), (108, 449), (108, 457), (108, 461), (108, 481), (108, 489), (109, 384), (109, 385), (109, 392), (109, 393), (109, 416), (109, 417), (109, 424), (109, 425), (109, 448), (109, 449), (109, 456), (109, 457), (109, 460), (109, 461), (109, 480), (109, 481), (109, 488), (109, 489), (109, 492), (128, 365), (129, 364), (129, 365), (129, 492), (136, 365), (137, 364), (137, 365), (137, 492), (160, 333), (160, 365), (160, 461), (161, 332), (161, 333), (161, 364), (161, 365), (161, 460), (161, 461), (161, 492), (168, 333), (168, 365), (168, 461), (169, 332), (169, 333), (169, 364), (169, 365), (169, 460), (169, 461), (169, 492), (192, 365), (193, 364), (193, 365), (193, 492), (200, 365), (201, 364), (201, 365), (201, 492), (204, 289), (204, 297), (204, 353), (204, 361), (204, 365), (204, 417), (204, 425), (204, 481), (204, 489), (205, 288), (205, 289), (205, 296), (205, 297), (205, 352), (205, 353), (205, 360), (205, 361), (205, 364), (205, 365), (205, 416), (205, 417), (205, 424), (205, 425), (205, 480), (205, 481), (205, 488), (205, 489), (205, 492), (224, 333), (224, 365), (224, 461), (225, 332), (225, 333), (225, 364), (225, 365), (225, 460), (225, 461), (225, 492), (232, 333), (232, 365), (232, 461), (233, 332), (233, 333), (233, 364), (233, 365), (233, 460), (233, 461), (233, 492), (236, 257), (236, 265), (236, 289), (236, 297), (236, 321), (236, 329), (236, 333), (236, 353), (236, 361), (236, 365), (236, 385), (236, 393), (236, 417), (236, 425), (236, 449), (236, 457), (236, 461), (236, 481), (236, 489), (237, 256), (237, 257), (237, 264), (237, 265), (237, 288), (237, 289), (237, 296), (237, 297), (237, 320), (237, 321), (237, 328), (237, 329), (237, 332), (237, 333), (237, 352), (237, 353), (237, 360), (237, 361), (237, 364), (237, 365), (237, 384), (237, 385), (237, 392), (237, 393), (237, 416), (237, 417), (237, 424), (237, 425), (237, 448), (237, 449), (237, 456), (237, 457), (237, 460), (237, 461), (237, 480), (237, 481), (237, 488), (237, 489), (237, 492), (257, 492), (265, 492), (288, 461), (289, 460), (289, 461), (289, 492), (296, 461), (297, 460), (297, 461), (297, 492), (321, 492), (329, 492), (332, 417), (332, 425), (332, 481), (332, 489), (333, 416), (333, 417), (333, 424), (333, 425), (333, 480), (333, 481), (333, 488), (333, 489), (333, 492), (352, 461), (353, 460), (353, 461), (353, 492), (360, 461), (361, 460), (361, 461), (361, 492), (364, 385), (364, 393), (364, 417), (364, 425), (364, 449), (364, 457), (364, 461), (364, 481), (364, 489), (365, 384), (365, 385), (365, 392), (365, 393), (365, 416), (365, 417), (365, 424), (365, 425), (365, 448), (365, 449), (365, 456), (365, 457), (365, 460), (365, 461), (365, 480), (365, 481), (365, 488), (365, 489), (365, 492), (385, 492), (393, 492), (416, 461), (417, 460), (417, 461), (417, 492), (424, 461), (425, 460), (425, 461), (425, 492), (449, 492), (457, 492), (460, 481), (460, 489), (461, 480), (461, 481), (461, 488), (461, 489), (461, 492), (481, 492), (489, 492), (495, 509)]
def fullParents494 : List (Word × Word) := [(42, 460), (42, 492), (76, 426), (76, 490), (106, 460), (106, 492), (108, 426), (108, 490), (110, 384), (110, 392), (110, 416), (110, 424), (110, 426), (110, 448), (110, 456), (110, 460), (110, 480), (110, 488), (110, 490), (110, 492), (128, 366), (136, 366), (160, 366), (168, 366), (170, 332), (170, 364), (170, 366), (170, 460), (170, 492), (192, 366), (200, 366), (204, 298), (204, 362), (204, 366), (204, 426), (204, 490), (224, 366), (232, 366), (234, 332), (234, 364), (234, 366), (234, 460), (234, 492), (236, 298), (236, 362), (236, 366), (236, 426), (236, 490), (238, 256), (238, 264), (238, 288), (238, 296), (238, 298), (238, 320), (238, 328), (238, 332), (238, 352), (238, 360), (238, 362), (238, 364), (238, 366), (238, 384), (238, 392), (238, 416), (238, 424), (238, 426), (238, 448), (238, 456), (238, 460), (238, 480), (238, 488), (238, 490), (238, 492), (298, 460), (298, 492), (332, 426), (332, 490), (362, 460), (362, 492), (364, 426), (364, 490), (366, 384), (366, 392), (366, 416), (366, 424), (366, 426), (366, 448), (366, 456), (366, 460), (366, 480), (366, 488), (366, 490), (366, 492), (426, 460), (426, 492), (460, 490), (490, 492), (495, 510)]
def fullParents495 : List (Word × Word) := [(1, 494), (9, 494), (33, 494), (41, 494), (42, 461), (42, 493), (43, 460), (43, 461), (43, 492), (43, 493), (43, 494), (65, 494), (73, 494), (76, 427), (76, 491), (77, 426), (77, 427), (77, 490), (77, 491), (77, 494), (97, 494), (105, 494), (106, 461), (106, 493), (107, 460), (107, 461), (107, 492), (107, 493), (107, 494), (108, 427), (108, 491), (109, 426), (109, 427), (109, 490), (109, 491), (109, 494), (110, 385), (110, 393), (110, 417), (110, 425), (110, 427), (110, 449), (110, 457), (110, 461), (110, 481), (110, 489), (110, 491), (110, 493), (111, 384), (111, 385), (111, 392), (111, 393), (111, 416), (111, 417), (111, 424), (111, 425), (111, 426), (111, 427), (111, 448), (111, 449), (111, 456), (111, 457), (111, 460), (111, 461), (111, 480), (111, 481), (111, 488), (111, 489), (111, 490), (111, 491), (111, 492), (111, 493), (111, 494), (128, 367), (129, 366), (129, 367), (129, 494), (136, 367), (137, 366), (137, 367), (137, 494), (160, 367), (161, 366), (161, 367), (161, 494), (168, 367), (169, 366), (169, 367), (169, 494), (170, 333), (170, 365), (170, 367), (170, 461), (170, 493), (171, 332), (171, 333), (171, 364), (171, 365), (171, 366), (171, 367), (171, 460), (171, 461), (171, 492), (171, 493), (171, 494), (192, 367), (193, 366), (193, 367), (193, 494), (200, 367), (201, 366), (201, 367), (201, 494), (204, 299), (204, 363), (204, 367), (204, 427), (204, 491), (205, 298), (205, 299), (205, 362), (205, 363), (205, 366), (205, 367), (205, 426), (205, 427), (205, 490), (205, 491), (205, 494), (224, 367), (225, 366), (225, 367), (225, 494), (232, 367), (233, 366), (233, 367), (233, 494), (234, 333), (234, 365), (234, 367), (234, 461), (234, 493), (235, 332), (235, 333), (235, 364), (235, 365), (235, 366), (235, 367), (235, 460), (235, 461), (235, 492), (235, 493), (235, 494), (236, 299), (236, 363), (236, 367), (236, 427), (236, 491), (237, 298), (237, 299), (237, 362), (237, 363), (237, 366), (237, 367), (237, 426), (237, 427), (237, 490), (237, 491), (237, 494), (238, 257), (238, 265), (238, 289), (238, 297), (238, 299), (238, 321), (238, 329), (238, 333), (238, 353), (238, 361), (238, 363), (238, 365), (238, 367), (238, 385), (238, 393), (238, 417), (238, 425), (238, 427), (238, 449), (238, 457), (238, 461), (238, 481), (238, 489), (238, 491), (238, 493), (239, 256), (239, 257), (239, 264), (239, 265), (239, 288), (239, 289), (239, 296), (239, 297), (239, 298), (239, 299), (239, 320), (239, 321), (239, 328), (239, 329), (239, 332), (239, 333), (239, 352), (239, 353), (239, 360), (239, 361), (239, 362), (239, 363), (239, 364), (239, 365), (239, 366), (239, 367), (239, 384), (239, 385), (239, 392), (239, 393), (239, 416), (239, 417), (239, 424), (239, 425), (239, 426), (239, 427), (239, 448), (239, 449), (239, 456), (239, 457), (239, 460), (239, 461), (239, 480), (239, 481), (239, 488), (239, 489), (239, 490), (239, 491), (239, 492), (239, 493), (239, 494), (257, 494), (265, 494), (289, 494), (297, 494), (298, 461), (298, 493), (299, 460), (299, 461), (299, 492), (299, 493), (299, 494), (321, 494), (329, 494), (332, 427), (332, 491), (333, 426), (333, 427), (333, 490), (333, 491), (333, 494), (353, 494), (361, 494), (362, 461), (362, 493), (363, 460), (363, 461), (363, 492), (363, 493), (363, 494), (364, 427), (364, 491), (365, 426), (365, 427), (365, 490), (365, 491), (365, 494), (366, 385), (366, 393), (366, 417), (366, 425), (366, 427), (366, 449), (366, 457), (366, 461), (366, 481), (366, 489), (366, 491), (366, 493), (367, 384), (367, 385), (367, 392), (367, 393), (367, 416), (367, 417), (367, 424), (367, 425), (367, 426), (367, 427), (367, 448), (367, 449), (367, 456), (367, 457), (367, 460), (367, 461), (367, 480), (367, 481), (367, 488), (367, 489), (367, 490), (367, 491), (367, 492), (367, 493), (367, 494), (385, 494), (393, 494), (417, 494), (425, 494), (426, 461), (426, 493), (427, 460), (427, 461), (427, 492), (427, 493), (427, 494), (449, 494), (457, 494), (460, 491), (461, 490), (461, 491), (461, 494), (481, 494), (489, 494), (490, 493), (491, 492), (491, 493), (491, 494), (493, 494)]
def fullParents496 : List (Word × Word) := [(112, 384), (112, 416), (112, 448), (112, 480), (128, 368), (160, 368), (192, 368), (224, 368), (240, 256), (240, 288), (240, 320), (240, 352), (240, 368), (240, 384), (240, 416), (240, 448), (240, 480), (368, 384), (368, 416), (368, 448), (368, 480), (497, 504), (497, 506), (497, 508), (497, 510)]
def fullParents497 : List (Word × Word) := [(1, 496), (33, 496), (65, 496), (97, 496), (112, 385), (112, 417), (112, 449), (112, 481), (113, 384), (113, 385), (113, 416), (113, 417), (113, 448), (113, 449), (113, 480), (113, 481), (113, 496), (128, 369), (129, 368), (129, 369), (129, 496), (160, 369), (161, 368), (161, 369), (161, 496), (192, 369), (193, 368), (193, 369), (193, 496), (224, 369), (225, 368), (225, 369), (225, 496), (240, 257), (240, 289), (240, 321), (240, 353), (240, 369), (240, 385), (240, 417), (240, 449), (240, 481), (241, 256), (241, 257), (241, 288), (241, 289), (241, 320), (241, 321), (241, 352), (241, 353), (241, 368), (241, 369), (241, 384), (241, 385), (241, 416), (241, 417), (241, 448), (241, 449), (241, 480), (241, 481), (241, 496), (257, 496), (289, 496), (321, 496), (353, 496), (368, 385), (368, 417), (368, 449), (368, 481), (369, 384), (369, 385), (369, 416), (369, 417), (369, 448), (369, 449), (369, 480), (369, 481), (369, 496), (385, 496), (417, 496), (449, 496), (481, 496)]
def fullParents504 : List (Word × Word) := [(8, 496), (40, 496), (72, 496), (104, 496), (112, 392), (112, 424), (112, 456), (112, 488), (120, 384), (120, 392), (120, 416), (120, 424), (120, 448), (120, 456), (120, 480), (120, 488), (120, 496), (128, 376), (136, 368), (136, 376), (136, 496), (160, 376), (168, 368), (168, 376), (168, 496), (192, 376), (200, 368), (200, 376), (200, 496), (224, 376), (232, 368), (232, 376), (232, 496), (240, 264), (240, 296), (240, 328), (240, 360), (240, 376), (240, 392), (240, 424), (240, 456), (240, 488), (248, 256), (248, 264), (248, 288), (248, 296), (248, 320), (248, 328), (248, 352), (248, 360), (248, 368), (248, 376), (248, 384), (248, 392), (248, 416), (248, 424), (248, 448), (248, 456), (248, 480), (248, 488), (248, 496), (264, 496), (296, 496), (328, 496), (360, 496), (368, 392), (368, 424), (368, 456), (368, 488), (376, 384), (376, 392), (376, 416), (376, 424), (376, 448), (376, 456), (376, 480), (376, 488), (376, 496), (392, 496), (424, 496), (456, 496), (488, 496), (505, 506), (505, 508), (505, 510), (506, 508), (506, 509), (507, 508)]
def fullParents505 : List (Word × Word) := [(1, 504), (8, 497), (9, 496), (9, 497), (9, 504), (33, 504), (40, 497), (41, 496), (41, 497), (41, 504), (65, 504), (72, 497), (73, 496), (73, 497), (73, 504), (97, 504), (104, 497), (105, 496), (105, 497), (105, 504), (112, 393), (112, 425), (112, 457), (112, 489), (113, 392), (113, 393), (113, 424), (113, 425), (113, 456), (113, 457), (113, 488), (113, 489), (113, 504), (120, 385), (120, 393), (120, 417), (120, 425), (120, 449), (120, 457), (120, 481), (120, 489), (120, 497), (121, 384), (121, 385), (121, 392), (121, 393), (121, 416), (121, 417), (121, 424), (121, 425), (121, 448), (121, 449), (121, 456), (121, 457), (121, 480), (121, 481), (121, 488), (121, 489), (121, 496), (121, 497), (121, 504), (128, 377), (129, 376), (129, 377), (129, 504), (136, 369), (136, 377), (136, 497), (137, 368), (137, 369), (137, 376), (137, 377), (137, 496), (137, 497), (137, 504), (160, 377), (161, 376), (161, 377), (161, 504), (168, 369), (168, 377), (168, 497), (169, 368), (169, 369), (169, 376), (169, 377), (169, 496), (169, 497), (169, 504), (192, 377), (193, 376), (193, 377), (193, 504), (200, 369), (200, 377), (200, 497), (201, 368), (201, 369), (201, 376), (201, 377), (201, 496), (201, 497), (201, 504), (224, 377), (225, 376), (225, 377), (225, 504), (232, 369), (232, 377), (232, 497), (233, 368), (233, 369), (233, 376), (233, 377), (233, 496), (233, 497), (233, 504), (240, 265), (240, 297), (240, 329), (240, 361), (240, 377), (240, 393), (240, 425), (240, 457), (240, 489), (241, 264), (241, 265), (241, 296), (241, 297), (241, 328), (241, 329), (241, 360), (241, 361), (241, 376), (241, 377), (241, 392), (241, 393), (241, 424), (241, 425), (241, 456), (241, 457), (241, 488), (241, 489), (241, 504), (248, 257), (248, 265), (248, 289), (248, 297), (248, 321), (248, 329), (248, 353), (248, 361), (248, 369), (248, 377), (248, 385), (248, 393), (248, 417), (248, 425), (248, 449), (248, 457), (248, 481), (248, 489), (248, 497), (249, 256), (249, 257), (249, 264), (249, 265), (249, 288), (249, 289), (249, 296), (249, 297), (249, 320), (249, 321), (249, 328), (249, 329), (249, 352), (249, 353), (249, 360), (249, 361), (249, 368), (249, 369), (249, 376), (249, 377), (249, 384), (249, 385), (249, 392), (249, 393), (249, 416), (249, 417), (249, 424), (249, 425), (249, 448), (249, 449), (249, 456), (249, 457), (249, 480), (249, 481), (249, 488), (249, 489), (249, 496), (249, 497), (249, 504), (257, 504), (264, 497), (265, 496), (265, 497), (265, 504), (289, 504), (296, 497), (297, 496), (297, 497), (297, 504), (321, 504), (328, 497), (329, 496), (329, 497), (329, 504), (353, 504), (360, 497), (361, 496), (361, 497), (361, 504), (368, 393), (368, 425), (368, 457), (368, 489), (369, 392), (369, 393), (369, 424), (369, 425), (369, 456), (369, 457), (369, 488), (369, 489), (369, 504), (376, 385), (376, 393), (376, 417), (376, 425), (376, 449), (376, 457), (376, 481), (376, 489), (376, 497), (377, 384), (377, 385), (377, 392), (377, 393), (377, 416), (377, 417), (377, 424), (377, 425), (377, 448), (377, 449), (377, 456), (377, 457), (377, 480), (377, 481), (377, 488), (377, 489), (377, 496), (377, 497), (377, 504), (385, 504), (392, 497), (393, 496), (393, 497), (393, 504), (417, 504), (424, 497), (425, 496), (425, 497), (425, 504), (449, 504), (456, 497), (457, 496), (457, 497), (457, 504), (481, 504), (488, 497), (489, 496), (489, 497), (489, 504), (497, 504), (507, 509)]
def fullParents506 : List (Word × Word) := [(42, 496), (42, 504), (106, 496), (106, 504), (112, 426), (112, 490), (120, 426), (120, 490), (122, 384), (122, 392), (122, 416), (122, 424), (122, 426), (122, 448), (122, 456), (122, 480), (122, 488), (122, 490), (122, 496), (122, 504), (128, 378), (136, 378), (160, 378), (168, 378), (170, 368), (170, 376), (170, 378), (170, 496), (170, 504), (192, 378), (200, 378), (224, 378), (232, 378), (234, 368), (234, 376), (234, 378), (234, 496), (234, 504), (240, 298), (240, 362), (240, 378), (240, 426), (240, 490), (248, 298), (248, 362), (248, 378), (248, 426), (248, 490), (250, 256), (250, 264), (250, 288), (250, 296), (250, 298), (250, 320), (250, 328), (250, 352), (250, 360), (250, 362), (250, 368), (250, 376), (250, 378), (250, 384), (250, 392), (250, 416), (250, 424), (250, 426), (250, 448), (250, 456), (250, 480), (250, 488), (250, 490), (250, 496), (250, 504), (298, 496), (298, 504), (362, 496), (362, 504), (368, 426), (368, 490), (376, 426), (376, 490), (378, 384), (378, 392), (378, 416), (378, 424), (378, 426), (378, 448), (378, 456), (378, 480), (378, 488), (378, 490), (378, 496), (378, 504), (426, 496), (426, 504), (490, 496), (490, 504), (507, 510)]
def fullParents507 : List (Word × Word) := [(1, 506), (9, 506), (33, 506), (41, 506), (42, 497), (42, 505), (43, 496), (43, 497), (43, 504), (43, 505), (43, 506), (65, 506), (73, 506), (97, 506), (105, 506), (106, 497), (106, 505), (107, 496), (107, 497), (107, 504), (107, 505), (107, 506), (112, 427), (112, 491), (113, 426), (113, 427), (113, 490), (113, 491), (113, 506), (120, 427), (120, 491), (121, 426), (121, 427), (121, 490), (121, 491), (121, 506), (122, 385), (122, 393), (122, 417), (122, 425), (122, 427), (122, 449), (122, 457), (122, 481), (122, 489), (122, 491), (122, 497), (122, 505), (123, 384), (123, 385), (123, 392), (123, 393), (123, 416), (123, 417), (123, 424), (123, 425), (123, 426), (123, 427), (123, 448), (123, 449), (123, 456), (123, 457), (123, 480), (123, 481), (123, 488), (123, 489), (123, 490), (123, 491), (123, 496), (123, 497), (123, 504), (123, 505), (123, 506), (128, 379), (129, 378), (129, 379), (129, 506), (136, 379), (137, 378), (137, 379), (137, 506), (160, 379), (161, 378), (161, 379), (161, 506), (168, 379), (169, 378), (169, 379), (169, 506), (170, 369), (170, 377), (170, 379), (170, 497), (170, 505), (171, 368), (171, 369), (171, 376), (171, 377), (171, 378), (171, 379), (171, 496), (171, 497), (171, 504), (171, 505), (171, 506), (192, 379), (193, 378), (193, 379), (193, 506), (200, 379), (201, 378), (201, 379), (201, 506), (224, 379), (225, 378), (225, 379), (225, 506), (232, 379), (233, 378), (233, 379), (233, 506), (234, 369), (234, 377), (234, 379), (234, 497), (234, 505), (235, 368), (235, 369), (235, 376), (235, 377), (235, 378), (235, 379), (235, 496), (235, 497), (235, 504), (235, 505), (235, 506), (240, 299), (240, 363), (240, 379), (240, 427), (240, 491), (241, 298), (241, 299), (241, 362), (241, 363), (241, 378), (241, 379), (241, 426), (241, 427), (241, 490), (241, 491), (241, 506), (248, 299), (248, 363), (248, 379), (248, 427), (248, 491), (249, 298), (249, 299), (249, 362), (249, 363), (249, 378), (249, 379), (249, 426), (249, 427), (249, 490), (249, 491), (249, 506), (250, 257), (250, 265), (250, 289), (250, 297), (250, 299), (250, 321), (250, 329), (250, 353), (250, 361), (250, 363), (250, 369), (250, 377), (250, 379), (250, 385), (250, 393), (250, 417), (250, 425), (250, 427), (250, 449), (250, 457), (250, 481), (250, 489), (250, 491), (250, 497), (250, 505), (251, 256), (251, 257), (251, 264), (251, 265), (251, 288), (251, 289), (251, 296), (251, 297), (251, 298), (251, 299), (251, 320), (251, 321), (251, 328), (251, 329), (251, 352), (251, 353), (251, 360), (251, 361), (251, 362), (251, 363), (251, 368), (251, 369), (251, 376), (251, 377), (251, 378), (251, 379), (251, 384), (251, 385), (251, 392), (251, 393), (251, 416), (251, 417), (251, 424), (251, 425), (251, 426), (251, 427), (251, 448), (251, 449), (251, 456), (251, 457), (251, 480), (251, 481), (251, 488), (251, 489), (251, 490), (251, 491), (251, 496), (251, 497), (251, 504), (251, 505), (251, 506), (257, 506), (265, 506), (289, 506), (297, 506), (298, 497), (298, 505), (299, 496), (299, 497), (299, 504), (299, 505), (299, 506), (321, 506), (329, 506), (353, 506), (361, 506), (362, 497), (362, 505), (363, 496), (363, 497), (363, 504), (363, 505), (363, 506), (368, 427), (368, 491), (369, 426), (369, 427), (369, 490), (369, 491), (369, 506), (376, 427), (376, 491), (377, 426), (377, 427), (377, 490), (377, 491), (377, 506), (378, 385), (378, 393), (378, 417), (378, 425), (378, 427), (378, 449), (378, 457), (378, 481), (378, 489), (378, 491), (378, 497), (378, 505), (379, 384), (379, 385), (379, 392), (379, 393), (379, 416), (379, 417), (379, 424), (379, 425), (379, 426), (379, 427), (379, 448), (379, 449), (379, 456), (379, 457), (379, 480), (379, 481), (379, 488), (379, 489), (379, 490), (379, 491), (379, 496), (379, 497), (379, 504), (379, 505), (379, 506), (385, 506), (393, 506), (417, 506), (425, 506), (426, 497), (426, 505), (427, 496), (427, 497), (427, 504), (427, 505), (427, 506), (449, 506), (457, 506), (481, 506), (489, 506), (490, 497), (490, 505), (491, 496), (491, 497), (491, 504), (491, 505), (491, 506), (497, 506), (505, 506)]
def fullParents508 : List (Word × Word) := [(76, 496), (76, 504), (108, 496), (108, 504), (112, 460), (112, 492), (120, 460), (120, 492), (124, 384), (124, 392), (124, 416), (124, 424), (124, 448), (124, 456), (124, 460), (124, 480), (124, 488), (124, 492), (124, 496), (124, 504), (128, 380), (136, 380), (160, 380), (168, 380), (192, 380), (200, 380), (204, 368), (204, 376), (204, 380), (204, 496), (204, 504), (224, 380), (232, 380), (236, 368), (236, 376), (236, 380), (236, 496), (236, 504), (240, 332), (240, 364), (240, 380), (240, 460), (240, 492), (248, 332), (248, 364), (248, 380), (248, 460), (248, 492), (252, 256), (252, 264), (252, 288), (252, 296), (252, 320), (252, 328), (252, 332), (252, 352), (252, 360), (252, 364), (252, 368), (252, 376), (252, 380), (252, 384), (252, 392), (252, 416), (252, 424), (252, 448), (252, 456), (252, 460), (252, 480), (252, 488), (252, 492), (252, 496), (252, 504), (332, 496), (332, 504), (364, 496), (364, 504), (368, 460), (368, 492), (376, 460), (376, 492), (380, 384), (380, 392), (380, 416), (380, 424), (380, 448), (380, 456), (380, 460), (380, 480), (380, 488), (380, 492), (380, 496), (380, 504), (460, 496), (460, 504), (492, 496), (492, 504), (509, 510)]
def fullParents509 : List (Word × Word) := [(1, 508), (9, 508), (33, 508), (41, 508), (65, 508), (73, 508), (76, 497), (76, 505), (77, 496), (77, 497), (77, 504), (77, 505), (77, 508), (97, 508), (105, 508), (108, 497), (108, 505), (109, 496), (109, 497), (109, 504), (109, 505), (109, 508), (112, 461), (112, 493), (113, 460), (113, 461), (113, 492), (113, 493), (113, 508), (120, 461), (120, 493), (121, 460), (121, 461), (121, 492), (121, 493), (121, 508), (124, 385), (124, 393), (124, 417), (124, 425), (124, 449), (124, 457), (124, 461), (124, 481), (124, 489), (124, 493), (124, 497), (124, 505), (125, 384), (125, 385), (125, 392), (125, 393), (125, 416), (125, 417), (125, 424), (125, 425), (125, 448), (125, 449), (125, 456), (125, 457), (125, 460), (125, 461), (125, 480), (125, 481), (125, 488), (125, 489), (125, 492), (125, 493), (125, 496), (125, 497), (125, 504), (125, 505), (125, 508), (128, 381), (129, 380), (129, 381), (129, 508), (136, 381), (137, 380), (137, 381), (137, 508), (160, 381), (161, 380), (161, 381), (161, 508), (168, 381), (169, 380), (169, 381), (169, 508), (192, 381), (193, 380), (193, 381), (193, 508), (200, 381), (201, 380), (201, 381), (201, 508), (204, 369), (204, 377), (204, 381), (204, 497), (204, 505), (205, 368), (205, 369), (205, 376), (205, 377), (205, 380), (205, 381), (205, 496), (205, 497), (205, 504), (205, 505), (205, 508), (224, 381), (225, 380), (225, 381), (225, 508), (232, 381), (233, 380), (233, 381), (233, 508), (236, 369), (236, 377), (236, 381), (236, 497), (236, 505), (237, 368), (237, 369), (237, 376), (237, 377), (237, 380), (237, 381), (237, 496), (237, 497), (237, 504), (237, 505), (237, 508), (240, 333), (240, 365), (240, 381), (240, 461), (240, 493), (241, 332), (241, 333), (241, 364), (241, 365), (241, 380), (241, 381), (241, 460), (241, 461), (241, 492), (241, 493), (241, 508), (248, 333), (248, 365), (248, 381), (248, 461), (248, 493), (249, 332), (249, 333), (249, 364), (249, 365), (249, 380), (249, 381), (249, 460), (249, 461), (249, 492), (249, 493), (249, 508), (252, 257), (252, 265), (252, 289), (252, 297), (252, 321), (252, 329), (252, 333), (252, 353), (252, 361), (252, 365), (252, 369), (252, 377), (252, 381), (252, 385), (252, 393), (252, 417), (252, 425), (252, 449), (252, 457), (252, 461), (252, 481), (252, 489), (252, 493), (252, 497), (252, 505), (253, 256), (253, 257), (253, 264), (253, 265), (253, 288), (253, 289), (253, 296), (253, 297), (253, 320), (253, 321), (253, 328), (253, 329), (253, 332), (253, 333), (253, 352), (253, 353), (253, 360), (253, 361), (253, 364), (253, 365), (253, 368), (253, 369), (253, 376), (253, 377), (253, 380), (253, 381), (253, 384), (253, 385), (253, 392), (253, 393), (253, 416), (253, 417), (253, 424), (253, 425), (253, 448), (253, 449), (253, 456), (253, 457), (253, 460), (253, 461), (253, 480), (253, 481), (253, 488), (253, 489), (253, 492), (253, 493), (253, 496), (253, 497), (253, 504), (253, 505), (253, 508), (257, 508), (265, 508), (289, 508), (297, 508), (321, 508), (329, 508), (332, 497), (332, 505), (333, 496), (333, 497), (333, 504), (333, 505), (333, 508), (353, 508), (361, 508), (364, 497), (364, 505), (365, 496), (365, 497), (365, 504), (365, 505), (365, 508), (368, 461), (368, 493), (369, 460), (369, 461), (369, 492), (369, 493), (369, 508), (376, 461), (376, 493), (377, 460), (377, 461), (377, 492), (377, 493), (377, 508), (380, 385), (380, 393), (380, 417), (380, 425), (380, 449), (380, 457), (380, 461), (380, 481), (380, 489), (380, 493), (380, 497), (380, 505), (381, 384), (381, 385), (381, 392), (381, 393), (381, 416), (381, 417), (381, 424), (381, 425), (381, 448), (381, 449), (381, 456), (381, 457), (381, 460), (381, 461), (381, 480), (381, 481), (381, 488), (381, 489), (381, 492), (381, 493), (381, 496), (381, 497), (381, 504), (381, 505), (381, 508), (385, 508), (393, 508), (417, 508), (425, 508), (449, 508), (457, 508), (460, 497), (460, 505), (461, 496), (461, 497), (461, 504), (461, 505), (461, 508), (481, 508), (489, 508), (492, 497), (492, 505), (493, 496), (493, 497), (493, 504), (493, 505), (493, 508), (497, 508), (505, 508)]
def fullParents510 : List (Word × Word) := [(42, 508), (76, 506), (106, 508), (108, 506), (110, 496), (110, 504), (110, 506), (110, 508), (112, 494), (120, 494), (122, 460), (122, 492), (122, 494), (122, 508), (124, 426), (124, 490), (124, 494), (124, 506), (126, 384), (126, 392), (126, 416), (126, 424), (126, 426), (126, 448), (126, 456), (126, 460), (126, 480), (126, 488), (126, 490), (126, 492), (126, 494), (126, 496), (126, 504), (126, 506), (126, 508), (128, 382), (136, 382), (160, 382), (168, 382), (170, 380), (170, 382), (170, 508), (192, 382), (200, 382), (204, 378), (204, 382), (204, 506), (224, 382), (232, 382), (234, 380), (234, 382), (234, 508), (236, 378), (236, 382), (236, 506), (238, 368), (238, 376), (238, 378), (238, 380), (238, 382), (238, 496), (238, 504), (238, 506), (238, 508), (240, 366), (240, 382), (240, 494), (248, 366), (248, 382), (248, 494), (250, 332), (250, 364), (250, 366), (250, 380), (250, 382), (250, 460), (250, 492), (250, 494), (250, 508), (252, 298), (252, 362), (252, 366), (252, 378), (252, 382), (252, 426), (252, 490), (252, 494), (252, 506), (254, 256), (254, 264), (254, 288), (254, 296), (254, 298), (254, 320), (254, 328), (254, 332), (254, 352), (254, 360), (254, 362), (254, 364), (254, 366), (254, 368), (254, 376), (254, 378), (254, 380), (254, 382), (254, 384), (254, 392), (254, 416), (254, 424), (254, 426), (254, 448), (254, 456), (254, 460), (254, 480), (254, 488), (254, 490), (254, 492), (254, 494), (254, 496), (254, 504), (254, 506), (254, 508), (298, 508), (332, 506), (362, 508), (364, 506), (366, 496), (366, 504), (366, 506), (366, 508), (368, 494), (376, 494), (378, 460), (378, 492), (378, 494), (378, 508), (380, 426), (380, 490), (380, 494), (380, 506), (382, 384), (382, 392), (382, 416), (382, 424), (382, 426), (382, 448), (382, 456), (382, 460), (382, 480), (382, 488), (382, 490), (382, 492), (382, 494), (382, 496), (382, 504), (382, 506), (382, 508), (426, 508), (460, 506), (490, 508), (492, 506), (494, 496), (494, 504), (494, 506), (494, 508), (506, 508)]
def fullParents511 : List (Word × Word) := [(1, 510), (9, 510), (33, 510), (41, 510), (42, 509), (43, 508), (43, 509), (43, 510), (65, 510), (73, 510), (76, 507), (77, 506), (77, 507), (77, 510), (97, 510), (105, 510), (106, 509), (107, 508), (107, 509), (107, 510), (108, 507), (109, 506), (109, 507), (109, 510), (110, 497), (110, 505), (110, 507), (110, 509), (111, 496), (111, 497), (111, 504), (111, 505), (111, 506), (111, 507), (111, 508), (111, 509), (111, 510), (112, 495), (113, 494), (113, 495), (113, 510), (120, 495), (121, 494), (121, 495), (121, 510), (122, 461), (122, 493), (122, 495), (122, 509), (123, 460), (123, 461), (123, 492), (123, 493), (123, 494), (123, 495), (123, 508), (123, 509), (123, 510), (124, 427), (124, 491), (124, 495), (124, 507), (125, 426), (125, 427), (125, 490), (125, 491), (125, 494), (125, 495), (125, 506), (125, 507), (125, 510), (126, 385), (126, 393), (126, 417), (126, 425), (126, 427), (126, 449), (126, 457), (126, 461), (126, 481), (126, 489), (126, 491), (126, 493), (126, 495), (126, 497), (126, 505), (126, 507), (126, 509), (127, 384), (127, 385), (127, 392), (127, 393), (127, 416), (127, 417), (127, 424), (127, 425), (127, 426), (127, 427), (127, 448), (127, 449), (127, 456), (127, 457), (127, 460), (127, 461), (127, 480), (127, 481), (127, 488), (127, 489), (127, 490), (127, 491), (127, 492), (127, 493), (127, 494), (127, 495), (127, 496), (127, 497), (127, 504), (127, 505), (127, 506), (127, 507), (127, 508), (127, 509), (127, 510), (128, 383), (129, 382), (129, 383), (129, 510), (136, 383), (137, 382), (137, 383), (137, 510), (160, 383), (161, 382), (161, 383), (161, 510), (168, 383), (169, 382), (169, 383), (169, 510), (170, 381), (170, 383), (170, 509), (171, 380), (171, 381), (171, 382), (171, 383), (171, 508), (171, 509), (171, 510), (192, 383), (193, 382), (193, 383), (193, 510), (200, 383), (201, 382), (201, 383), (201, 510), (204, 379), (204, 383), (204, 507), (205, 378), (205, 379), (205, 382), (205, 383), (205, 506), (205, 507), (205, 510), (224, 383), (225, 382), (225, 383), (225, 510), (232, 383), (233, 382), (233, 383), (233, 510), (234, 381), (234, 383), (234, 509), (235, 380), (235, 381), (235, 382), (235, 383), (235, 508), (235, 509), (235, 510), (236, 379), (236, 383), (236, 507), (237, 378), (237, 379), (237, 382), (237, 383), (237, 506), (237, 507), (237, 510), (238, 369), (238, 377), (238, 379), (238, 381), (238, 383), (238, 497), (238, 505), (238, 507), (238, 509), (239, 368), (239, 369), (239, 376), (239, 377), (239, 378), (239, 379), (239, 380), (239, 381), (239, 382), (239, 383), (239, 496), (239, 497), (239, 504), (239, 505), (239, 506), (239, 507), (239, 508), (239, 509), (239, 510), (240, 367), (240, 383), (240, 495), (241, 366), (241, 367), (241, 382), (241, 383), (241, 494), (241, 495), (241, 510), (248, 367), (248, 383), (248, 495), (249, 366), (249, 367), (249, 382), (249, 383), (249, 494), (249, 495), (249, 510), (250, 333), (250, 365), (250, 367), (250, 381), (250, 383), (250, 461), (250, 493), (250, 495), (250, 509), (251, 332), (251, 333), (251, 364), (251, 365), (251, 366), (251, 367), (251, 380), (251, 381), (251, 382), (251, 383), (251, 460), (251, 461), (251, 492), (251, 493), (251, 494), (251, 495), (251, 508), (251, 509), (251, 510), (252, 299), (252, 363), (252, 367), (252, 379), (252, 383), (252, 427), (252, 491), (252, 495), (252, 507), (253, 298), (253, 299), (253, 362), (253, 363), (253, 366), (253, 367), (253, 378), (253, 379), (253, 382), (253, 383), (253, 426), (253, 427), (253, 490), (253, 491), (253, 494), (253, 495), (253, 506), (253, 507), (253, 510), (254, 257), (254, 265), (254, 289), (254, 297), (254, 299), (254, 321), (254, 329), (254, 333), (254, 353), (254, 361), (254, 363), (254, 365), (254, 367), (254, 369), (254, 377), (254, 379), (254, 381), (254, 383), (254, 385), (254, 393), (254, 417), (254, 425), (254, 427), (254, 449), (254, 457), (254, 461), (254, 481), (254, 489), (254, 491), (254, 493), (254, 495), (254, 497), (254, 505), (254, 507), (254, 509), (255, 256), (255, 257), (255, 264), (255, 265), (255, 288), (255, 289), (255, 296), (255, 297), (255, 298), (255, 299), (255, 320), (255, 321), (255, 328), (255, 329), (255, 332), (255, 333), (255, 352), (255, 353), (255, 360), (255, 361), (255, 362), (255, 363), (255, 364), (255, 365), (255, 366), (255, 367), (255, 368), (255, 369), (255, 376), (255, 377), (255, 378), (255, 379), (255, 380), (255, 381), (255, 382), (255, 383), (255, 384), (255, 385), (255, 392), (255, 393), (255, 416), (255, 417), (255, 424), (255, 425), (255, 426), (255, 427), (255, 448), (255, 449), (255, 456), (255, 457), (255, 460), (255, 461), (255, 480), (255, 481), (255, 488), (255, 489), (255, 490), (255, 491), (255, 492), (255, 493), (255, 494), (255, 495), (255, 496), (255, 497), (255, 504), (255, 505), (255, 506), (255, 507), (255, 508), (255, 509), (255, 510), (257, 510), (265, 510), (289, 510), (297, 510), (298, 509), (299, 508), (299, 509), (299, 510), (321, 510), (329, 510), (332, 507), (333, 506), (333, 507), (333, 510), (353, 510), (361, 510), (362, 509), (363, 508), (363, 509), (363, 510), (364, 507), (365, 506), (365, 507), (365, 510), (366, 497), (366, 505), (366, 507), (366, 509), (367, 496), (367, 497), (367, 504), (367, 505), (367, 506), (367, 507), (367, 508), (367, 509), (367, 510), (368, 495), (369, 494), (369, 495), (369, 510), (376, 495), (377, 494), (377, 495), (377, 510), (378, 461), (378, 493), (378, 495), (378, 509), (379, 460), (379, 461), (379, 492), (379, 493), (379, 494), (379, 495), (379, 508), (379, 509), (379, 510), (380, 427), (380, 491), (380, 495), (380, 507), (381, 426), (381, 427), (381, 490), (381, 491), (381, 494), (381, 495), (381, 506), (381, 507), (381, 510), (382, 385), (382, 393), (382, 417), (382, 425), (382, 427), (382, 449), (382, 457), (382, 461), (382, 481), (382, 489), (382, 491), (382, 493), (382, 495), (382, 497), (382, 505), (382, 507), (382, 509), (383, 384), (383, 385), (383, 392), (383, 393), (383, 416), (383, 417), (383, 424), (383, 425), (383, 426), (383, 427), (383, 448), (383, 449), (383, 456), (383, 457), (383, 460), (383, 461), (383, 480), (383, 481), (383, 488), (383, 489), (383, 490), (383, 491), (383, 492), (383, 493), (383, 494), (383, 495), (383, 496), (383, 497), (383, 504), (383, 505), (383, 506), (383, 507), (383, 508), (383, 509), (383, 510), (385, 510), (393, 510), (417, 510), (425, 510), (426, 509), (427, 508), (427, 509), (427, 510), (449, 510), (457, 510), (460, 507), (461, 506), (461, 507), (461, 510), (481, 510), (489, 510), (490, 509), (491, 508), (491, 509), (491, 510), (492, 507), (493, 506), (493, 507), (493, 510), (494, 497), (494, 505), (494, 507), (494, 509), (495, 496), (495, 497), (495, 504), (495, 505), (495, 506), (495, 507), (495, 508), (495, 509), (495, 510), (497, 510), (505, 510), (506, 509), (507, 508), (507, 509), (507, 510), (509, 510)]

def fullTable (v : Word) : List (Word × Word) :=
  let n := v.toNat
  if n < 256 then
    if n < 128 then
      if n < 104 then
        if n < 43 then
          if n < 32 then
            if n < 8 then
              if n < 1 then
                fullParents0
              else
                fullParents1
            else
              if n < 9 then
                fullParents8
              else
                fullParents9
          else
            if n < 40 then
              if n < 33 then
                fullParents32
              else
                fullParents33
            else
              if n < 41 then
                fullParents40
              else
                if n < 42 then
                  fullParents41
                else
                  fullParents42
        else
          if n < 73 then
            if n < 65 then
              if n < 64 then
                fullParents43
              else
                fullParents64
            else
              if n < 72 then
                fullParents65
              else
                fullParents72
          else
            if n < 77 then
              if n < 76 then
                fullParents73
              else
                fullParents76
            else
              if n < 96 then
                fullParents77
              else
                if n < 97 then
                  fullParents96
                else
                  fullParents97
      else
        if n < 113 then
          if n < 108 then
            if n < 106 then
              if n < 105 then
                fullParents104
              else
                fullParents105
            else
              if n < 107 then
                fullParents106
              else
                fullParents107
          else
            if n < 110 then
              if n < 109 then
                fullParents108
              else
                fullParents109
            else
              if n < 111 then
                fullParents110
              else
                if n < 112 then
                  fullParents111
                else
                  fullParents112
        else
          if n < 123 then
            if n < 121 then
              if n < 120 then
                fullParents113
              else
                fullParents120
            else
              if n < 122 then
                fullParents121
              else
                fullParents122
          else
            if n < 125 then
              if n < 124 then
                fullParents123
              else
                fullParents124
            else
              if n < 126 then
                fullParents125
              else
                if n < 127 then
                  fullParents126
                else
                  fullParents127
    else
      if n < 232 then
        if n < 171 then
          if n < 160 then
            if n < 136 then
              if n < 129 then
                fullParents128
              else
                fullParents129
            else
              if n < 137 then
                fullParents136
              else
                fullParents137
          else
            if n < 168 then
              if n < 161 then
                fullParents160
              else
                fullParents161
            else
              if n < 169 then
                fullParents168
              else
                if n < 170 then
                  fullParents169
                else
                  fullParents170
        else
          if n < 201 then
            if n < 193 then
              if n < 192 then
                fullParents171
              else
                fullParents192
            else
              if n < 200 then
                fullParents193
              else
                fullParents200
          else
            if n < 205 then
              if n < 204 then
                fullParents201
              else
                fullParents204
            else
              if n < 224 then
                fullParents205
              else
                if n < 225 then
                  fullParents224
                else
                  fullParents225
      else
        if n < 241 then
          if n < 236 then
            if n < 234 then
              if n < 233 then
                fullParents232
              else
                fullParents233
            else
              if n < 235 then
                fullParents234
              else
                fullParents235
          else
            if n < 238 then
              if n < 237 then
                fullParents236
              else
                fullParents237
            else
              if n < 239 then
                fullParents238
              else
                if n < 240 then
                  fullParents239
                else
                  fullParents240
        else
          if n < 251 then
            if n < 249 then
              if n < 248 then
                fullParents241
              else
                fullParents248
            else
              if n < 250 then
                fullParents249
              else
                fullParents250
          else
            if n < 253 then
              if n < 252 then
                fullParents251
              else
                fullParents252
            else
              if n < 254 then
                fullParents253
              else
                if n < 255 then
                  fullParents254
                else
                  fullParents255
  else
    if n < 384 then
      if n < 360 then
        if n < 299 then
          if n < 288 then
            if n < 264 then
              if n < 257 then
                fullParents256
              else
                fullParents257
            else
              if n < 265 then
                fullParents264
              else
                fullParents265
          else
            if n < 296 then
              if n < 289 then
                fullParents288
              else
                fullParents289
            else
              if n < 297 then
                fullParents296
              else
                if n < 298 then
                  fullParents297
                else
                  fullParents298
        else
          if n < 329 then
            if n < 321 then
              if n < 320 then
                fullParents299
              else
                fullParents320
            else
              if n < 328 then
                fullParents321
              else
                fullParents328
          else
            if n < 333 then
              if n < 332 then
                fullParents329
              else
                fullParents332
            else
              if n < 352 then
                fullParents333
              else
                if n < 353 then
                  fullParents352
                else
                  fullParents353
      else
        if n < 369 then
          if n < 364 then
            if n < 362 then
              if n < 361 then
                fullParents360
              else
                fullParents361
            else
              if n < 363 then
                fullParents362
              else
                fullParents363
          else
            if n < 366 then
              if n < 365 then
                fullParents364
              else
                fullParents365
            else
              if n < 367 then
                fullParents366
              else
                if n < 368 then
                  fullParents367
                else
                  fullParents368
        else
          if n < 379 then
            if n < 377 then
              if n < 376 then
                fullParents369
              else
                fullParents376
            else
              if n < 378 then
                fullParents377
              else
                fullParents378
          else
            if n < 381 then
              if n < 380 then
                fullParents379
              else
                fullParents380
            else
              if n < 382 then
                fullParents381
              else
                if n < 383 then
                  fullParents382
                else
                  fullParents383
    else
      if n < 488 then
        if n < 427 then
          if n < 416 then
            if n < 392 then
              if n < 385 then
                fullParents384
              else
                fullParents385
            else
              if n < 393 then
                fullParents392
              else
                fullParents393
          else
            if n < 424 then
              if n < 417 then
                fullParents416
              else
                fullParents417
            else
              if n < 425 then
                fullParents424
              else
                if n < 426 then
                  fullParents425
                else
                  fullParents426
        else
          if n < 457 then
            if n < 449 then
              if n < 448 then
                fullParents427
              else
                fullParents448
            else
              if n < 456 then
                fullParents449
              else
                fullParents456
          else
            if n < 461 then
              if n < 460 then
                fullParents457
              else
                fullParents460
            else
              if n < 480 then
                fullParents461
              else
                if n < 481 then
                  fullParents480
                else
                  fullParents481
      else
        if n < 497 then
          if n < 492 then
            if n < 490 then
              if n < 489 then
                fullParents488
              else
                fullParents489
            else
              if n < 491 then
                fullParents490
              else
                fullParents491
          else
            if n < 494 then
              if n < 493 then
                fullParents492
              else
                fullParents493
            else
              if n < 495 then
                fullParents494
              else
                if n < 496 then
                  fullParents495
                else
                  fullParents496
        else
          if n < 507 then
            if n < 505 then
              if n < 504 then
                fullParents497
              else
                fullParents504
            else
              if n < 506 then
                fullParents505
              else
                fullParents506
          else
            if n < 509 then
              if n < 508 then
                fullParents507
              else
                fullParents508
            else
              if n < 510 then
                fullParents509
              else
                if n < 511 then
                  fullParents510
                else
                  fullParents511

def verifyPair (domain : List Word) (parents : ParentTable) (a b : Word) : Bool :=
  if a.toNat ≤ b.toNat then
    let check := fun v =>
      domain.contains v && (v == a || v == b || (parents v).contains (a,b))
    check (a &&& b) && check (a ||| b)
  else true

def verifyRow (domain : List Word) (parents : ParentTable) (a : Word) : Bool :=
  domain.all (verifyPair domain parents a)

lemma covered_pair {domain : List Word} {parents : ParentTable} {a b : Word}
    (h : verifyPair domain parents a b = true)
    (ab : a.toNat ≤ b.toNat) {v : Word} (hv : v = a &&& b ∨ v = a ||| b) :
    v ∈ domain ∧ (v = a ∨ v = b ∨ (a,b) ∈ parents v) := by
  simp only [verifyPair, if_pos ab, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  rcases hv with rfl | rfl <;> tauto

lemma verified_data {domain : List Word} {parents : ParentTable}
    (checked : domain.all (verifyRow domain parents) = true) :
    (products domain ⊆ domain) ∧ CompleteTable domain parents := by
  have main (v a b : Word) (ha : a ∈ domain) (hb : b ∈ domain)
      (hv : v = a &&& b ∨ v = a ||| b) :
      v ∈ domain ∧ (v = a ∨ v = b ∨ (a,b) ∈ parents v ∨ (b,a) ∈ parents v) := by
    by_cases hab : a.toNat ≤ b.toNat
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp checked a ha) b hb
      have h2 := covered_pair h1 hab hv
      tauto
    · have hba : b.toNat ≤ a.toNat := by omega
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp checked b hb) a ha
      have hv' : v = b &&& a ∨ v = b ||| a := by rwa [BitVec.and_comm b, BitVec.or_comm b]
      have h2 := covered_pair h1 hba hv'
      tauto
  constructor
  · intro v hv
    simp only [products, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
    obtain ⟨a, ha, b, hb, hv⟩ := hv
    exact (main v a b ha hb hv).1
  · intro v a b ha hb hva hvb hv
    have h := (main v a b ha hb hv).2
    tauto

def tailFree : List Word := small :: pin :: base

def triggersTwo : List (List Word) := [[110], [111]]

def triggersThree : List (List Word) :=
  [[42, 76], [42, 77], [43, 76], [43, 77], [110], [111], [126, 494], [126, 495],
    [127, 494], [127, 495], [238], [239], [366], [367]]

def triggers : Nat → List (List Word)
  | 5 => triggersThree
  | 6 => triggersTwo
  | _ => []

def prefixTest (n : Nat) (need : List Word) : Bool :=
  reverseCheck base base indTable [] n (small :: need)

def tailTest (n : Nat) : Bool :=
  reverseCheck tailFree tailBase fullTable (triggers n) (8 - n) [large]

lemma finite_triggers (n : Nat) :
    (triggers n).all (fun need => !need.contains pin) = true := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> rfl

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma split_outputs (C : Circuit) (o : Nat) (hMono : Monotone2 C)
    (hFull : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x)
    (hIndex : o < 6 + C.size)
    (hCone : ∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 5) ∧
      (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S))
    (hZero : ∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = atZero x) :
    ∃ ind dep : List Word,
      Built base ind ∧ Built (pin :: (ind ++ base)) dep ∧
        small ∈ ind ++ base ∧ large ∈ allBank ind dep ∧ ind.length + dep.length = C.size := by
  obtain ⟨S, ho, hS⟩ := hCone
  have avoid : ∀ i ∈ S, i < 6 → i ≠ 5 := fun i hi => (hS i hi).1
  have mono : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    simpa using hMono g hg
  have closure : ∀ i (g : Gate), C.gates[i]? = some g → 6 + i ∈ S →
      ∀ j ∈ g.inputs, j < 6 + i → j ∈ S := by
    intro i g hg hi
    apply (hS (6 + i) hi).2 (by omega) g
    simp [show 6 + i - 6 = i by omega, hg]
  obtain ⟨ind, dep, h⟩ := trace avoid C.gates mono closure
  have hw : (C.gates.foldl appendSignal inputs).length = 6 + C.size := by
    simp [fold_length, inputs, Circuit.size]
  have hSmall := h.cone o ho (by rwa [hw])
  have hLarge := h.known C.output
  have eqSmall : (C.gates.foldl appendSignal inputs).getD o zero = fun s => atZero (row s) := by
    funext s
    exact (project_wire C s o).trans (hZero (row s))
  have eqLarge : (C.gates.foldl appendSignal inputs).getD C.output zero = fun s => target (row s) := by
    funext s
    exact (project_wire C s C.output).trans (hFull (row s))
  rw [eqSmall, cofactor_word] at hSmall
  rw [eqLarge, target_word] at hLarge
  have cost := h.count
  rw [hw] at cost
  exact ⟨ind, dep, h.builtInd, h.builtDep, hSmall, hLarge, by omega⟩

def fromWord (v : Word) (bank : List Word) : List Word :=
  bank.flatMap (fun a => [v &&& a, v ||| a])

def nextMoves (bank choices : List Word) (v : Word) : List Word :=
  (((fromWord v bank).filter fun a => !bank.contains a) ++ choices).eraseDups.filter
    (fun a => a != v)

lemma missing {bank : List Word} {v : Word} : (!bank.contains v) = true ↔ v ∉ bank := by
  rw [← List.contains_iff_mem]
  cases bank.contains v <;> decide

lemma nextMoves_correct {bank choices : List Word} {v z : Word}
    (hchoice : ∀ y, y ∈ choices ↔ y ∈ fresh bank) :
    z ∈ nextMoves bank choices v ↔ z ∈ fresh (v :: bank) := by
  simp only [nextMoves, List.mem_filter, List.mem_eraseDups, List.mem_append,
    missing, bne_iff_ne, mem_fresh, hchoice]
  constructor
  · rintro ⟨⟨h, hb⟩ | ⟨h, hb⟩, hz⟩
    · refine ⟨?_, by simpa [hz] using hb⟩
      simp only [fromWord, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
      obtain ⟨a, ha, rfl | rfl⟩ := h
      · exact (mem_products List.mem_cons_self (List.mem_cons_of_mem v ha)).1
      · exact (mem_products List.mem_cons_self (List.mem_cons_of_mem v ha)).2
    · exact ⟨products_subset (fun _ => List.mem_cons_of_mem v) h, by simpa [hz] using hb⟩
  · rintro ⟨h, hout⟩
    have hv : z ≠ v := fun he => hout (he ▸ List.mem_cons_self)
    have hb : z ∉ bank := fun hm => hout (List.mem_cons_of_mem v hm)
    refine ⟨?_, hv⟩
    simp only [products, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨a, ha, b, hb', h⟩ := h
    rcases ha with rfl | ha <;> rcases hb' with rfl | hb'
    · simp [hv] at h
    · left
      exact ⟨List.mem_flatMap.mpr ⟨b, hb', by simpa using h⟩, hb⟩
    · left
      exact ⟨List.mem_flatMap.mpr ⟨a, ha, by simpa [BitVec.and_comm, BitVec.or_comm] using h⟩, hb⟩
    · right
      rcases h with rfl | rfl
      · exact ⟨(mem_products ha hb').1, hb⟩
      · exact ⟨(mem_products ha hb').2, hb⟩

def finishFast (target : Word) : Nat → List Word → List Word → Bool
  | 0, bank, _ => bank.contains target
  | 1, bank, choices => bank.contains target || choices.contains target
  | n + 2, bank, choices => bank.contains target || choices.any (fun v =>
      finishFast target (n + 1) (v :: bank) (nextMoves bank choices v))

lemma finishFast_correct (n : Nat) (target : Word) (bank choices : List Word)
    (h : ∀ y, y ∈ choices ↔ y ∈ fresh bank) :
    finishFast target n bank choices = finish target n bank := by
  induction n generalizing bank choices with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero =>
          apply Bool.eq_iff_iff.mpr
          simp only [finishFast, finish, Bool.or_eq_true, List.contains_iff_mem, h, mem_fresh]
          tauto
      | succ n =>
          apply Bool.eq_iff_iff.mpr
          simp only [finishFast, finish, Bool.or_eq_true, List.any_eq_true]
          constructor <;> rintro (hv | ⟨v, hv, hf⟩)
          · exact Or.inl hv
          · exact Or.inr ⟨v, (h v).mp hv, (ih _ _ (fun _ => nextMoves_correct h)) ▸ hf⟩
          · exact Or.inl hv
          · exact Or.inr ⟨v, (h v).mpr hv, (ih _ _ (fun _ => nextMoves_correct h)).symm ▸ hf⟩

def hits (bank : List Word) (v goal : Word) : Bool :=
  bank.any (fun w => (v &&& w) == goal || (v ||| w) == goal)

lemma hits_correct {bank : List Word} {v goal : Word} :
    hits bank v goal = true ↔ goal ∈ fromWord v bank := by
  simp only [hits, fromWord, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false]
  exact exists_congr (fun _ => and_congr_right (fun _ => or_congr eq_comm eq_comm))

lemma next_hit {bank choices : List Word} {v goal : Word} (hb : goal ∉ bank) (hv : goal ≠ v) :
    (nextMoves bank choices v).contains goal = (choices.contains goal || hits bank v goal) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, nextMoves, List.mem_filter, List.mem_eraseDups,
    List.mem_append, missing, bne_iff_ne, hb, not_false_eq_true, and_true, Bool.or_eq_true, hits_correct, or_comm]
  exact and_iff_left hv

def finishTight (target : Word) : Nat → List Word → List Word → Bool
  | 0, bank, _ => bank.contains target
  | 1, bank, choices => bank.contains target || choices.contains target
  | 2, bank, choices =>
      bank.contains target || choices.contains target || choices.any (fun v => hits bank v target)
  | n + 3, bank, choices =>
      bank.contains target || choices.any (fun v =>
        finishTight target (n + 2) (v :: bank) (nextMoves bank choices v))

lemma finishTight_correct (n : Nat) (target : Word) (bank choices : List Word) :
    finishTight target n bank choices = finishFast target n bank choices := by
  induction n generalizing bank choices with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ n =>
          cases n with
          | succ n =>
              rw [finishTight, finishFast]
              simp only [ih]
          | zero =>
              rw [finishTight, finishFast]
              apply Bool.eq_iff_iff.mpr
              simp only [finishFast, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
              by_cases hb : target ∈ bank
              · simp [hb]
              by_cases hc : target ∈ choices
              · constructor
                · intro _
                  exact Or.inr ⟨target, hc, Or.inl List.mem_cons_self⟩
                · exact fun _ => Or.inl (Or.inr hc)
              have hh : ∀ v ∈ choices, target ≠ v := fun v hv he => hc (he ▸ hv)
              simp only [hb, hc, false_or]
              constructor
              · rintro ⟨v, hv, hhits⟩
                have he := next_hit (choices := choices) hb (hh v hv)
                refine ⟨v, hv, Or.inr (List.contains_iff_mem.mp ?_)⟩
                rw [he, hhits, Bool.or_true]
              · rintro ⟨v, hv, hv' | hv'⟩
                · rcases List.mem_cons.mp hv' with he | hm
                  · exact (hh v hv he).elim
                  · exact (hb hm).elim
                · have hyes := List.contains_iff_mem.mpr hv'
                  rw [next_hit (choices := choices) hb (hh v hv), Bool.or_eq_true] at hyes
                  exact ⟨v, hv, hyes.resolve_left (fun h => hc (List.contains_iff_mem.mp h))⟩

def candidatesFour : List (List Word) :=
  [[9,264,265,298] ++ base, [9,264,265,332] ++ base, [9,264,265,392] ++ base]

def fitsCandidate (candidates : List (List Word)) (bank : List Word) : Bool :=
  candidates.any fun list => bank.all list.contains

def verifyFour (candidates : List (List Word)) : Nat → List Word → List Word → Bool
  | 0, bank, _ => !bank.contains small || fitsCandidate candidates bank
  | 1, bank, choices =>
      if bank.contains small then
        fitsCandidate candidates bank && choices.all (fun v => fitsCandidate candidates (v :: bank))
      else !choices.contains small || fitsCandidate candidates (small :: bank)
  | n + 2, bank, choices =>
      (!bank.contains small || fitsCandidate candidates bank) &&
        choices.all fun v => verifyFour candidates (n + 1) (v :: bank) (nextMoves bank choices v)

inductive Forward : List Word → List Word → Prop
  | done {bank} : Forward bank []
  | step {bank v vs} : v ∈ products bank → Forward (v :: bank) vs → Forward bank (v :: vs)

lemma Forward.addLast {bank work : List Word} {v : Word} (h : Forward bank work)
    (hv : v ∈ products (work.reverse ++ bank)) : Forward bank (work ++ [v]) := by
  induction h with
  | done => exact .step hv .done
  | @step bank x rest hx h ih =>
      exact .step hx (ih (by simpa [List.reverse_cons, List.append_assoc] using hv))

lemma Built.forward {bank work : List Word} (h : Built bank work) : Forward bank work.reverse := by
  induction h with
  | nil => exact .done
  | add _ hx ih =>
      rw [List.reverse_cons]
      exact ih.addLast (by simpa using hx)

lemma fits_found {candidates : List (List Word)} {available : List Word}
    (h : fitsCandidate candidates available = true) :
    ∃ list ∈ candidates, available ⊆ list := by
  simp only [fitsCandidate, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨list, hl, hc⟩ := h
  exact ⟨list, hl, fun _ hw => hc _ hw⟩

lemma no_in_left_or (a b : Bool) (h : a = true) (hab : !a || b = true) : b = true := by
  simpa [h] using hab

lemma found_now {candidates : List (List Word)} {n : Nat} {available moves : List Word}
    (h : verifyFour candidates n available moves = true) (hs : small ∈ available) :
    fitsCandidate candidates available = true := by
  have hf : available.contains small = true := List.contains_iff_mem.mpr hs
  cases n with
  | zero => exact no_in_left_or _ _ hf h
  | succ n =>
      cases n with
      | zero => simpa [verifyFour, hs, Bool.and_eq_true] using
          (show fitsCandidate candidates available = true ∧
              moves.all (fun v => fitsCandidate candidates (v :: available)) = true from by
            simpa only [verifyFour, hf, ite_true, Bool.and_eq_true] using h).1
      | succ n =>
          rw [verifyFour, Bool.and_eq_true] at h
          exact no_in_left_or _ _ hf h.1

set_option maxRecDepth 8000 in
lemma Forward.cover {candidates : List (List Word)} {bank work : List Word}
    (h : Forward bank work) {n : Nat} {available choices : List Word}
    (incl : bank ⊆ available) (within : work.length ≤ n)
    (catalog : ∀ v, v ∈ choices ↔ v ∈ fresh available)
    (check : verifyFour candidates n available choices = true)
    (goal : small ∈ work.reverse ++ bank) :
    ∃ list ∈ candidates, work.reverse ++ bank ⊆ list := by
  induction h generalizing n available choices with
  | done =>
      obtain ⟨b, hb, hi⟩ := fits_found (found_now check (incl goal))
      exact ⟨b, hb, subset_of_subset incl hi⟩
  | @step bank v work hv _ ih =>
      have final : (v :: work).reverse ++ bank = work.reverse ++ (v :: bank) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [final] at goal ⊢
      by_cases present : v ∈ available
      · exact ih (subset_of_subset (cons_mono incl) (cons_subset present))
          (by simpa only [List.length_cons] using Nat.le_trans (Nat.le_succ _) within)
          catalog check goal
      have new : v ∈ choices := (catalog v).mpr (mem_fresh.mpr ⟨products_subset incl hv, present⟩)
      cases n with
      | zero => simp at within
      | succ n =>
          cases n with
          | succ n =>
              rw [verifyFour, Bool.and_eq_true] at check
              have subCheck := List.all_eq_true.mp check.2 v new
              exact ih (cons_mono incl) (Nat.le_of_succ_le_succ within)
                (fun _ => nextMoves_correct catalog) subCheck goal
          | zero =>
              have empty : work = [] := List.length_eq_zero_iff.mp (by
                have hh := Nat.le_of_succ_le_succ within
                omega)
              subst work
              have hsmall : small ∈ v :: available := cons_mono incl goal
              have endFits : fitsCandidate candidates (v :: available) = true := by
                by_cases hs : small ∈ available
                · have h : available.contains small = true := List.contains_iff_mem.mpr hs
                  simp only [verifyFour, h, ite_true, Bool.and_eq_true] at check
                  exact List.all_eq_true.mp check.2 v new
                have h : available.contains small = false :=
                  Bool.eq_false_iff.mpr fun hv => hs (List.contains_iff_mem.mp hv)
                have eq := (List.mem_cons.mp hsmall).resolve_right hs
                subst v
                simp only [verifyFour, h, Bool.false_eq_true, ite_false] at check
                exact no_in_left_or _ _ (List.contains_iff_mem.mpr new) check
              obtain ⟨b, hb, hi⟩ := fits_found endFits
              exact ⟨b, hb, subset_of_subset (cons_mono incl) hi⟩

lemma four_covers {ind : List Word} (h : Built base ind) (within : ind.length ≤ 4)
    (hs : small ∈ ind ++ base)
    (computed : verifyFour candidatesFour 4 base (fresh base) = true) :
    ∃ list ∈ candidatesFour, ind ++ base ⊆ list := by
  have forward := h.forward
  have check := forward.cover (fun _ hv => hv) (by simpa using within) (fun _ => Iff.rfl) computed
    (by simpa using hs)
  simpa using check

lemma finish_kernel {bank : List Word}
    (h : finishTight large 4 bank (fresh bank) = false) :
    finish large 4 bank = false := by
  have e := (finishTight_correct 4 large bank (fresh bank)).trans
    (finishFast_correct 4 large bank (fresh bank) (fun _ => Iff.rfl))
  exact e.symm.trans h

def firstPool : List Word := [1,126,170,204,256,298,332,383,392,427,461,494,510]

def twoPool : List Word :=
  [1,42,76,126,127,136,170,171,204,205,238,254,256,264,298,299,332,333,366,383,392,
    393,427,461,494,495,510]

set_option maxRecDepth 30000 in
lemma first_pool_contains : fresh base ⊆ firstPool := by
  have yes : (fresh base).all firstPool.contains = true := by decide +kernel
  exact fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp yes _ h)

set_option maxRecDepth 30000 in
lemma pool_two_covers (v : Word) (hv : v ∈ firstPool) :
    fresh (v :: base) ⊆ twoPool := by
  have yes : firstPool.all (fun x => (fresh (x :: base)).all twoPool.contains) = true := by
    decide +kernel
  exact fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp yes v hv) _ h)

lemma pool_sub : firstPool ⊆ twoPool := by
  have yes : firstPool.all twoPool.contains = true := by decide +kernel
  exact fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp yes _ h)

def inOrder (a b : Word) : Bool :=
  firstPool.contains a && (firstPool.contains b || hits base a b)

def shortReject : List Word → Bool
  | [] => false
  | [a] => !twoPool.contains a
  | [a,b] => !(inOrder a b || inOrder b a)
  | _ => true

lemma shape_two {vs : List Word} (h : Built base vs) (cap : vs.length ≤ 2) :
    vs = [] ∨ (∃ a, vs = [a] ∧ a ∈ products base) ∨
      ∃ a b, vs = [b,a] ∧ a ∈ products base ∧ b ∈ products (a :: base) := by
  cases h with
  | nil => exact Or.inl rfl
  | @add steps v built gate =>
      cases built with
      | nil => exact Or.inr (Or.inl ⟨v, rfl, gate⟩)
      | @add steps u built prior =>
          cases built with
          | nil => exact Or.inr (Or.inr ⟨u, v, rfl, prior, gate⟩)
          | add => simp at cap

lemma second_of_pair {a b : Word}
    (ha : a ∉ base) (hb : b ∉ base) (hab : b ≠ a)
    (aFirst : a ∈ products base) (bSecond : b ∈ products (a :: base)) :
    inOrder a b = true := by
  have hf := first_pool_contains (mem_fresh.mpr ⟨aFirst, ha⟩)
  have hp : b ∈ fresh (a :: base) := mem_fresh.mpr ⟨bSecond, by simpa [hab] using hb⟩
  have hnext : b ∈ nextMoves base (fresh base) a :=
    (nextMoves_correct (fun _ => Iff.rfl)).mpr hp
  have hhit := List.contains_iff_mem.mpr hnext
  rw [next_hit hb hab, Bool.or_eq_true] at hhit
  rw [inOrder, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem]
  exact ⟨hf, hhit.imp (fun h => List.contains_iff_mem.mpr
    (first_pool_contains (List.contains_iff_mem.mp h))) id⟩

lemma mask_of_two {a : Word} {vs : List Word} (built : Built base vs)
    (cap : vs.length ≤ 2) (h : a ∈ vs) (notBase : a ∉ base) : a ∈ twoPool := by
  rcases shape_two built cap with rfl | ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hx, hy⟩
  · simp at h
  · have e := List.mem_singleton.mp h
    subst a
    exact pool_sub (first_pool_contains (mem_fresh.mpr ⟨hx, notBase⟩))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · by_cases hxb : x ∈ base
    · exact pool_sub (first_pool_contains
        (mem_fresh.mpr ⟨products_subset (cons_subset hxb) hy, notBase⟩))
    by_cases he : a = x
    · subst a
      exact pool_sub (first_pool_contains (mem_fresh.mpr ⟨hx, notBase⟩))
    exact pool_two_covers _ (first_pool_contains (mem_fresh.mpr ⟨hx, hxb⟩))
      (mem_fresh.mpr ⟨hy, by simpa [he] using notBase⟩)
  · exact pool_sub (first_pool_contains (mem_fresh.mpr ⟨hx, notBase⟩))

lemma short_false {vs need : List Word} (built : Built base vs) (cap : vs.length ≤ 2)
    (nd : need.Nodup) (outside : ∀ v ∈ need, v ∉ base)
    (has : need ⊆ vs ++ base) : shortReject need = false := by
  have included : need ⊆ vs := by
    intro v hv
    exact (List.mem_append.mp (has hv)).resolve_right (outside v hv)
  have bound : need.length ≤ 2 := le_trans (nd.length_le_of_subset included) cap
  rcases need with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · have h := mask_of_two built cap (included List.mem_cons_self) (outside _ List.mem_cons_self)
    have yes : twoPool.contains a = true := List.contains_iff_mem.mpr h
    simp only [shortReject, yes, Bool.not_true]
  · have ha := included List.mem_cons_self
    have hb := included (List.mem_cons_of_mem _ List.mem_cons_self)
    have hnotA := outside a List.mem_cons_self
    have hnotB := outside b (List.mem_cons_of_mem _ List.mem_cons_self)
    have ne : a ≠ b := by simpa using (List.nodup_cons.mp nd).1
    rcases shape_two built cap with rfl | ⟨x,rfl,hx⟩ | ⟨x,y,rfl,hx,hy⟩
    · simp at ha
    · simp only [List.mem_singleton] at ha hb
      exact (ne (ha.trans hb.symm)).elim
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    have ok : inOrder a b = true ∨ inOrder b a = true := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (ne rfl).elim
      · exact Or.inr (second_of_pair hnotB hnotA ne hx hy)
      · exact Or.inl (second_of_pair hnotA hnotB (Ne.symm ne) hx hy)
      · exact (ne rfl).elim
    have yes : (inOrder a b || inOrder b a) = true := by simpa only [Bool.or_eq_true] using ok
    simp only [shortReject, yes, Bool.not_true]
  · simp only [List.length_cons] at bound
    omega

lemma equal_length_subset {a b : List Word} (ha : a.Nodup) (sub : a ⊆ b)
    (len : a.length = b.length) : b ⊆ a := by
  intro x hx
  by_contra hnot
  have rest : a ⊆ b.erase x := by
    intro y hy
    have hne : y ≠ x := fun he => hnot (he ▸ hy)
    exact (List.mem_erase_of_ne hne).mpr (sub hy)
  have e := List.length_erase_of_mem hx
  have le := ha.length_le_of_subset rest
  have pos : 0 < b.length := List.length_pos_of_mem hx
  omega

def canForm (active : List Word) (w : Word) : Bool :=
  firstPool.contains w || active.any (fun v => hits base v w) || active.any (fun v => hits active v w)

lemma hit_on_pair {bank : List Word} {v a b : Word} (hb : b ∈ bank)
    (what : v = a &&& b ∨ v = a ||| b) : hits bank a v = true := by
  apply hits_correct.mpr
  simp only [fromWord, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨b, hb, what⟩

lemma can_form {active : List Word} {v : Word} (hv : v ∈ products (active ++ base))
    (hn : v ∉ base) : canForm active v = true := by
  simp only [products, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
  obtain ⟨a, ha, b, hb, e⟩ := hv
  have e' : v = b &&& a ∨ v = b ||| a := by rwa [BitVec.and_comm b, BitVec.or_comm b]
  simp only [canForm, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true]
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · exact Or.inr ⟨a, ha, hit_on_pair hb e⟩
  · exact Or.inl (Or.inr ⟨a, ha, hit_on_pair hb e⟩)
  · exact Or.inl (Or.inr ⟨b, hb, hit_on_pair ha e'⟩)
  · have pair := mem_products ha hb
    have one : v ∈ products base := e.elim (fun h => h ▸ pair.1) (fun h => h ▸ pair.2)
    exact Or.inl (Or.inl (first_pool_contains (mem_fresh.mpr ⟨one, hn⟩)))

def discovered (need active : List Word) : List Word :=
  need.filter (fun w => !active.contains w && canForm active w)

def knownAfter (need : List Word) : Nat → List Word
  | 0 => []
  | n + 1 =>
      let active := knownAfter need n
      discovered need active ++ active

lemma known_after_contains {vs need : List Word} (built : Built base vs)
    (onlyTargets : vs ⊆ need) (outside : ∀ v ∈ need, v ∉ base) :
    vs ⊆ knownAfter need vs.length := by
  induction built with
  | nil => intro w hw; simp at hw
  | @add old v h hp ih =>
      let active := knownAfter need old.length
      have contains : old ⊆ active := ih (fun _ hw => onlyTargets (List.mem_cons_of_mem _ hw))
      intro w hw
      change w ∈ discovered need active ++ active
      rcases List.mem_cons.mp hw with rfl | hw
      · by_cases known : w ∈ active
        · exact List.mem_append_right _ known
        have goal : w ∈ need := onlyTargets List.mem_cons_self
        have productsIncl : old ++ base ⊆ active ++ base := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ (contains hx)
          · exact List.mem_append_right _ hx
        have hForm := can_form (products_subset productsIncl hp) (outside _ goal)
        apply List.mem_append_left
        apply List.mem_filter.mpr
        exact ⟨goal, by simp only [Bool.and_eq_true, missing, known, not_false_eq_true, hForm, and_true]⟩
      · exact List.mem_append_right _ (contains hw)

def missingFull (need : List Word) (n : Nat) : Bool :=
  !(need.all (knownAfter need n).contains)

lemma full_reaches {vs need : List Word} (built : Built base vs) (nd : need.Nodup)
    (outside : ∀ v ∈ need, v ∉ base) (sub : need ⊆ vs) (len : need.length = vs.length) :
    missingFull need vs.length = false := by
  have reached := known_after_contains built (equal_length_subset nd sub len) outside
  have all : need.all (knownAfter need vs.length).contains = true :=
    List.all_eq_true.mpr fun w hw => List.contains_iff_mem.mpr (reached (sub hw))
  simp only [missingFull, all, Bool.not_true]

def prefixCapped : Nat → List Word → Bool
  | 0, need => shortReject need
  | 1, need => shortReject need
  | 2, need => shortReject need
  | n + 3, need =>
      decide (need.length > n + 3) ||
        (if need.length = n + 3 then missingFull need (n + 3)
         else !need.isEmpty && need.all fun v => (indTable v).all fun (a,b) =>
           prefixCapped (n + 2) (normalized base (a :: b :: need.filter (fun z => z != v))))

set_option maxRecDepth 16000 in
lemma capped_prefix_impossible {vs : List Word} (built : Built base vs)
    (table : CompleteTable independent indTable) {need : List Word} {n : Nat}
    (cap : vs.length ≤ n) (valid : need.Nodup) (outside : ∀ v ∈ need, v ∉ base)
    (covered : need ⊆ vs ++ base) (check : prefixCapped n need = true) : False := by
  induction built generalizing n need with
  | nil =>
      have empty : need = [] := List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => outside x hx (covered hx))
      subst need
      rcases n with _ | _ | _ | n <;> contradiction
  | @add vs v older hp ih =>
      by_cases keep : need ⊆ vs ++ base
      · exact ih (Nat.le_trans (Nat.le_succ vs.length) cap) valid outside keep check
      rcases n with _ | _ | _ | n
      · simp at cap
      · exact Bool.noConfusion ((short_false (.add older hp) (le_trans cap (by decide)) valid outside covered).symm.trans check)
      · exact Bool.noConfusion ((short_false (.add older hp) cap valid outside covered).symm.trans check)
      have incl : need ⊆ v :: vs := by
        intro x hx
        exact (List.mem_append.mp (covered hx)).resolve_right (outside x hx)
      have lengthBound := valid.length_le_of_subset incl
      have size : decide (need.length > n + 3) = false := by
        simp [Nat.not_lt.mpr (le_trans lengthBound cap)]
      by_cases same : need.length = n + 3
      · have exactSize : (v :: vs).length = n + 3 := by omega
        have full := full_reaches (.add older hp) valid outside incl (same.trans exactSize.symm)
        rw [exactSize] at full
        simp only [prefixCapped, same, ite_true, Nat.lt_irrefl, decide_false, Bool.false_or] at check
        exact Bool.noConfusion (full.symm.trans check)
      simp only [prefixCapped, size, Bool.false_or, same, ite_false, Bool.and_eq_true,
        List.all_eq_true] at check
      have hv : v ∈ need := by
        by_contra h
        apply keep
        intro x hx
        rcases List.mem_cons.mp (covered hx) with rfl | hx'
        · exact (h hx).elim
        · exact hx'
      have hv' : v ∉ vs ++ base := by
        intro h
        apply keep
        intro x hx
        rcases List.mem_cons.mp (covered hx) with rfl | hx'
        · exact h
        · exact hx'
      simp only [products, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨a, ha, b, hb, either⟩ := hp
      have sub := computed_inside older base_is_independent independent_closed
      have pair := table v a b (sub ha) (sub hb) (fun h => hv' (h ▸ ha)) (fun h => hv' (h ▸ hb)) either
      cases pair with
      | inl h | inr h =>
        have hc := check.2 v hv _ h
        apply ih (n := n+2) (by simpa using cap) (norm_nodup _ _) (fun _ hw => (norm_mem.mp hw).2) _ hc
        intro x hx
        have hx := (norm_mem.mp hx).1
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · assumption
        · assumption
        have hx' := List.mem_filter.mp hx
        rcases List.mem_cons.mp (covered hx'.1) with rfl | hw
        · exact (bne_iff_ne.mp hx'.2 rfl).elim
        · exact hw

def cappedPrefixTest (n : Nat) (need : List Word) : Bool :=
  prefixCapped n (normalized base (small :: need))

def exchangeIndex : Fin 9 → Fin 9 := ![0,2,1,3,4,6,5,7,8]

def exchange (w : Word) : Word := encode fun j => w.getLsbD (exchangeIndex j).val

lemma exchange_and (a b : Word) : exchange (a &&& b) = exchange a &&& exchange b := by
  simp only [exchange, BitVec.getLsbD_and, encode_and]

lemma exchange_or (a b : Word) : exchange (a ||| b) = exchange a ||| exchange b := by
  simp only [exchange, BitVec.getLsbD_or, encode_or]

lemma exchange_large : exchange large = large := by decide +kernel

lemma Result.permuteBits {t : Word} {n : Nat} {bank : List Word} (h : Result t n bank) :
    Result (exchange t) n (bank.map exchange) := by
  induction h with
  | found has => exact .found (List.mem_map_of_mem has)
  | @gate n bank v hv h ih =>
      apply Result.gate _ ih
      simp only [products, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hv
      obtain ⟨a, ha, b, hb, eq⟩ := hv
      have ha' : exchange a ∈ bank.map exchange := List.mem_map.mpr ⟨a, ha, rfl⟩
      have hb' : exchange b ∈ bank.map exchange := List.mem_map.mpr ⟨b, hb, rfl⟩
      have opts := mem_products ha' hb'
      rcases eq with rfl | rfl
      · rw [exchange_and]
        exact opts.1
      · rw [exchange_or]
        exact opts.2

def sharedMiddle : List Word := [9,264,265,298,392] ++ base

lemma mergedMiddle {ls : List Word} (h : ls ∈ candidatesFour)
    (r : Result large 4 (pin :: ls)) : Result large 4 (pin :: sharedMiddle) := by
  simp only [candidatesFour, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · have ok : (pin :: ([9,264,265,298] ++ base)).all (pin :: sharedMiddle).contains = true := by
      decide +kernel
    exact r.mono (fun _ hx => List.contains_iff_mem.mp (List.all_eq_true.mp ok _ hx)) (by rfl)
  · have ok : ((pin :: ([9,264,265,332] ++ base)).map exchange).all
      (pin :: sharedMiddle).contains = true := by decide +kernel
    have h := r.permuteBits.mono
      (fun _ hx => List.contains_iff_mem.mp (List.all_eq_true.mp ok _ hx)) (Nat.le_refl 4)
    simpa only [exchange_large] using h
  · have ok : (pin :: ([9,264,265,392] ++ base)).all (pin :: sharedMiddle).contains = true := by
      decide +kernel
    exact r.mono (fun _ hx => List.contains_iff_mem.mp (List.all_eq_true.mp ok _ hx)) (by rfl)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma circuit_impossible_eff
    (indOK : CompleteTable independent indTable)
    (fullClosed : products fullDomain ⊆ fullDomain)
    (fullOK : CompleteTable fullDomain fullTable)
    (smallEnough : prefixTest 3 [] = true)
    (coverFour : verifyFour candidatesFour 4 base (fresh base) = true)
    (middleFails : finish large 4 (pin :: sharedMiddle) = false)
    (prefixCert : ∀ p, 5 ≤ p → p ≤ 6 → (triggers p).all (cappedPrefixTest p) = true)
    (tailCert : ∀ p, 5 ≤ p → p ≤ 6 → tailTest p = true)
    (ind dep : List Word) (indBuilt : Built base ind)
    (depBuilt : Built (pin :: (ind ++ base)) dep)
    (hs : small ∈ ind ++ base) (hl : large ∈ allBank ind dep)
    (bounds : ind.length + dep.length ≤ 8) : False := by
  have indSub := computed_inside indBuilt base_is_independent independent_closed
  by_cases h1 : ind.length ≤ 3
  · have result := reverse_covers indBuilt (fun _ h => h) (fun _ h => h) base_is_independent
        independent_closed indOK h1 smallEnough
        (show [small] ⊆ ind ++ base from by
          intro w hw
          rwa [List.mem_singleton.mp hw])
    simpa using result
  by_cases h2 : 7 ≤ ind.length
  · have eq := finish_of_result (depBuilt.toResult hl) (cons_mono indSub)
        (show dep.length ≤ 1 by omega)
    exact Bool.noConfusion (one_gate_insufficient.symm.trans eq)
  by_cases h4 : ind.length ≤ 4
  · obtain ⟨ls, listed, includes⟩ := four_covers indBuilt h4 hs coverFour
    have result := (depBuilt.toResult hl).mono (cons_mono includes)
      (show dep.length ≤ 4 by omega)
    have positive := finish_of_result (mergedMiddle listed result) (fun _ h => h) (Nat.le_refl 4)
    exact Bool.noConfusion (middleFails.symm.trans positive)
  let p := ind.length
  have lo : 5 ≤ p := by dsimp [p]; omega
  have hi : p ≤ 6 := by dsimp [p]; omega
  have hiDep : dep.length ≤ 8 - p := by dsimp [p]; omega
  have freeSub : tailFree ⊆ pin :: (ind ++ base) := by
    intro v hv
    simp only [tailFree, List.mem_cons] at hv
    rcases hv with rfl | rfl | hv
    · exact List.mem_cons_of_mem _ hs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (base_includes hv)
  obtain ⟨need, listed, present⟩ := reverse_covers depBuilt freeSub (cons_mono indSub)
    tail_in_domain fullClosed fullOK hiDep (tailCert p lo hi)
    (show [large] ⊆ allBank ind dep from by
      intro w hw
      rwa [List.mem_singleton.mp hw])
  have valid : (!need.contains pin) = true := List.all_eq_true.mp (finite_triggers p) _ listed
  have noPin : pin ∉ need := by
    intro hp
    have presentPin : need.contains pin = true := List.contains_iff_mem.mpr hp
    exact Bool.noConfusion ((congrArg Bool.not presentPin).symm.trans valid)
  have needInd : small :: need ⊆ ind ++ base := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs
    rcases List.mem_cons.mp (present hx) with rfl | hx'
    · exact (noPin hx).elim
    · exact hx'
  have check := List.all_eq_true.mp (prefixCert p lo hi) _ listed
  exact capped_prefix_impossible indBuilt indOK (Nat.le_refl p) (norm_nodup _ _)
    (fun _ h => (norm_mem.mp h).2) (fun _ h => needInd (norm_mem.mp h).1) check

lemma reverse_step {free upper : List Word} {table : ParentTable} {forms : List (List Word)}
    {n : Nat} {need : List Word}
    (hb : atBoundary upper forms need = true)
    (next : ∀ v ∈ need, ∀ pair ∈ table v,
      reverseCheck free upper table forms n
        (normalized free (pair.1 :: pair.2 :: need.filter (fun z => z != v))) = true) :
    reverseCheck free upper table forms (n + 1) need = true := by
  have hc : (need.all fun v => (table v).all fun (a, b) =>
      reverseCheck free upper table forms n
        (normalized free (a :: b :: need.filter (fun z => z != v)))) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ hp
    exact next v hv (a,b) hp
  rw [reverseCheck, hb, hc]
  cases tooMany upper (n + 1) need <;> rfl

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd0 : verifyRow independent indTable 0 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd1 : verifyRow independent indTable 1 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd8 : verifyRow independent indTable 8 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd9 : verifyRow independent indTable 9 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd42 : verifyRow independent indTable 42 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd43 : verifyRow independent indTable 43 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd76 : verifyRow independent indTable 76 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd77 : verifyRow independent indTable 77 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd110 : verifyRow independent indTable 110 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd111 : verifyRow independent indTable 111 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd126 : verifyRow independent indTable 126 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd127 : verifyRow independent indTable 127 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd136 : verifyRow independent indTable 136 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd137 : verifyRow independent indTable 137 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd170 : verifyRow independent indTable 170 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd171 : verifyRow independent indTable 171 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd204 : verifyRow independent indTable 204 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd205 : verifyRow independent indTable 205 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd238 : verifyRow independent indTable 238 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd239 : verifyRow independent indTable 239 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd254 : verifyRow independent indTable 254 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd255 : verifyRow independent indTable 255 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd256 : verifyRow independent indTable 256 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd257 : verifyRow independent indTable 257 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd264 : verifyRow independent indTable 264 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd265 : verifyRow independent indTable 265 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd298 : verifyRow independent indTable 298 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd299 : verifyRow independent indTable 299 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd332 : verifyRow independent indTable 332 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd333 : verifyRow independent indTable 333 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd366 : verifyRow independent indTable 366 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd367 : verifyRow independent indTable 367 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd382 : verifyRow independent indTable 382 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd383 : verifyRow independent indTable 383 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd392 : verifyRow independent indTable 392 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd393 : verifyRow independent indTable 393 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd426 : verifyRow independent indTable 426 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd427 : verifyRow independent indTable 427 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd460 : verifyRow independent indTable 460 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd461 : verifyRow independent indTable 461 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd494 : verifyRow independent indTable 494 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd495 : verifyRow independent indTable 495 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd510 : verifyRow independent indTable 510 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowInd511 : verifyRow independent indTable 511 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull0 : verifyRow fullDomain fullTable 0 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull1 : verifyRow fullDomain fullTable 1 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull8 : verifyRow fullDomain fullTable 8 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull9 : verifyRow fullDomain fullTable 9 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull32 : verifyRow fullDomain fullTable 32 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull33 : verifyRow fullDomain fullTable 33 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull40 : verifyRow fullDomain fullTable 40 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull41 : verifyRow fullDomain fullTable 41 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull42 : verifyRow fullDomain fullTable 42 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull43 : verifyRow fullDomain fullTable 43 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull64 : verifyRow fullDomain fullTable 64 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull65 : verifyRow fullDomain fullTable 65 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull72 : verifyRow fullDomain fullTable 72 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull73 : verifyRow fullDomain fullTable 73 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull76 : verifyRow fullDomain fullTable 76 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull77 : verifyRow fullDomain fullTable 77 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull96 : verifyRow fullDomain fullTable 96 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull97 : verifyRow fullDomain fullTable 97 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull104 : verifyRow fullDomain fullTable 104 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull105 : verifyRow fullDomain fullTable 105 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull106 : verifyRow fullDomain fullTable 106 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull107 : verifyRow fullDomain fullTable 107 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull108 : verifyRow fullDomain fullTable 108 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull109 : verifyRow fullDomain fullTable 109 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull110 : verifyRow fullDomain fullTable 110 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull111 : verifyRow fullDomain fullTable 111 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull112 : verifyRow fullDomain fullTable 112 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull113 : verifyRow fullDomain fullTable 113 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull120 : verifyRow fullDomain fullTable 120 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull121 : verifyRow fullDomain fullTable 121 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull122 : verifyRow fullDomain fullTable 122 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull123 : verifyRow fullDomain fullTable 123 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull124 : verifyRow fullDomain fullTable 124 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull125 : verifyRow fullDomain fullTable 125 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull126 : verifyRow fullDomain fullTable 126 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull127 : verifyRow fullDomain fullTable 127 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull128 : verifyRow fullDomain fullTable 128 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull129 : verifyRow fullDomain fullTable 129 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull136 : verifyRow fullDomain fullTable 136 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull137 : verifyRow fullDomain fullTable 137 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull160 : verifyRow fullDomain fullTable 160 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull161 : verifyRow fullDomain fullTable 161 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull168 : verifyRow fullDomain fullTable 168 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull169 : verifyRow fullDomain fullTable 169 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull170 : verifyRow fullDomain fullTable 170 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull171 : verifyRow fullDomain fullTable 171 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull192 : verifyRow fullDomain fullTable 192 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull193 : verifyRow fullDomain fullTable 193 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull200 : verifyRow fullDomain fullTable 200 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull201 : verifyRow fullDomain fullTable 201 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull204 : verifyRow fullDomain fullTable 204 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull205 : verifyRow fullDomain fullTable 205 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull224 : verifyRow fullDomain fullTable 224 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull225 : verifyRow fullDomain fullTable 225 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull232 : verifyRow fullDomain fullTable 232 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull233 : verifyRow fullDomain fullTable 233 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull234 : verifyRow fullDomain fullTable 234 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull235 : verifyRow fullDomain fullTable 235 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull236 : verifyRow fullDomain fullTable 236 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull237 : verifyRow fullDomain fullTable 237 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull238 : verifyRow fullDomain fullTable 238 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull239 : verifyRow fullDomain fullTable 239 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull240 : verifyRow fullDomain fullTable 240 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull241 : verifyRow fullDomain fullTable 241 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull248 : verifyRow fullDomain fullTable 248 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull249 : verifyRow fullDomain fullTable 249 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull250 : verifyRow fullDomain fullTable 250 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull251 : verifyRow fullDomain fullTable 251 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull252 : verifyRow fullDomain fullTable 252 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull253 : verifyRow fullDomain fullTable 253 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull254 : verifyRow fullDomain fullTable 254 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull255 : verifyRow fullDomain fullTable 255 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull256 : verifyRow fullDomain fullTable 256 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull257 : verifyRow fullDomain fullTable 257 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull264 : verifyRow fullDomain fullTable 264 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull265 : verifyRow fullDomain fullTable 265 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull288 : verifyRow fullDomain fullTable 288 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull289 : verifyRow fullDomain fullTable 289 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull296 : verifyRow fullDomain fullTable 296 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull297 : verifyRow fullDomain fullTable 297 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull298 : verifyRow fullDomain fullTable 298 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull299 : verifyRow fullDomain fullTable 299 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull320 : verifyRow fullDomain fullTable 320 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull321 : verifyRow fullDomain fullTable 321 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull328 : verifyRow fullDomain fullTable 328 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull329 : verifyRow fullDomain fullTable 329 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull332 : verifyRow fullDomain fullTable 332 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull333 : verifyRow fullDomain fullTable 333 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull352 : verifyRow fullDomain fullTable 352 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull353 : verifyRow fullDomain fullTable 353 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull360 : verifyRow fullDomain fullTable 360 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull361 : verifyRow fullDomain fullTable 361 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull362 : verifyRow fullDomain fullTable 362 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull363 : verifyRow fullDomain fullTable 363 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull364 : verifyRow fullDomain fullTable 364 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull365 : verifyRow fullDomain fullTable 365 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull366 : verifyRow fullDomain fullTable 366 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull367 : verifyRow fullDomain fullTable 367 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull368 : verifyRow fullDomain fullTable 368 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull369 : verifyRow fullDomain fullTable 369 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull376 : verifyRow fullDomain fullTable 376 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull377 : verifyRow fullDomain fullTable 377 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull378 : verifyRow fullDomain fullTable 378 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull379 : verifyRow fullDomain fullTable 379 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull380 : verifyRow fullDomain fullTable 380 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull381 : verifyRow fullDomain fullTable 381 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull382 : verifyRow fullDomain fullTable 382 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull383 : verifyRow fullDomain fullTable 383 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull384 : verifyRow fullDomain fullTable 384 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull385 : verifyRow fullDomain fullTable 385 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull392 : verifyRow fullDomain fullTable 392 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull393 : verifyRow fullDomain fullTable 393 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull416 : verifyRow fullDomain fullTable 416 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull417 : verifyRow fullDomain fullTable 417 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull424 : verifyRow fullDomain fullTable 424 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull425 : verifyRow fullDomain fullTable 425 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull426 : verifyRow fullDomain fullTable 426 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull427 : verifyRow fullDomain fullTable 427 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull448 : verifyRow fullDomain fullTable 448 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull449 : verifyRow fullDomain fullTable 449 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull456 : verifyRow fullDomain fullTable 456 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull457 : verifyRow fullDomain fullTable 457 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull460 : verifyRow fullDomain fullTable 460 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull461 : verifyRow fullDomain fullTable 461 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull480 : verifyRow fullDomain fullTable 480 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull481 : verifyRow fullDomain fullTable 481 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull488 : verifyRow fullDomain fullTable 488 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull489 : verifyRow fullDomain fullTable 489 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull490 : verifyRow fullDomain fullTable 490 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull491 : verifyRow fullDomain fullTable 491 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull492 : verifyRow fullDomain fullTable 492 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull493 : verifyRow fullDomain fullTable 493 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull494 : verifyRow fullDomain fullTable 494 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull495 : verifyRow fullDomain fullTable 495 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull496 : verifyRow fullDomain fullTable 496 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull497 : verifyRow fullDomain fullTable 497 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull504 : verifyRow fullDomain fullTable 504 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull505 : verifyRow fullDomain fullTable 505 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull506 : verifyRow fullDomain fullTable 506 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull507 : verifyRow fullDomain fullTable 507 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull508 : verifyRow fullDomain fullTable 508 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull509 : verifyRow fullDomain fullTable 509 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull510 : verifyRow fullDomain fullTable 510 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkRowFull511 : verifyRow fullDomain fullTable 511 = true := by
  decide +kernel

set_option maxRecDepth 64000 in
lemma certIndRows : independent.all (verifyRow independent indTable) = true := by
  change ([0, 1, 8, 9, 42, 43, 76, 77, 110, 111, 126, 127, 136, 137, 170, 171, 204, 205, 238, 239, 254, 255, 256, 257, 264, 265, 298, 299, 332, 333, 366, 367, 382, 383, 392, 393, 426, 427, 460, 461, 494, 495, 510, 511] : List Word).all (verifyRow independent indTable) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    checkRowInd0, checkRowInd1, checkRowInd8, checkRowInd9, checkRowInd42, checkRowInd43,
    checkRowInd76, checkRowInd77, checkRowInd110, checkRowInd111, checkRowInd126, checkRowInd127,
    checkRowInd136, checkRowInd137, checkRowInd170, checkRowInd171, checkRowInd204, checkRowInd205,
    checkRowInd238, checkRowInd239, checkRowInd254, checkRowInd255, checkRowInd256, checkRowInd257,
    checkRowInd264, checkRowInd265, checkRowInd298, checkRowInd299, checkRowInd332, checkRowInd333,
    checkRowInd366, checkRowInd367, checkRowInd382, checkRowInd383, checkRowInd392, checkRowInd393,
    checkRowInd426, checkRowInd427, checkRowInd460, checkRowInd461, checkRowInd494, checkRowInd495,
    checkRowInd510, checkRowInd511]

set_option maxRecDepth 64000 in
lemma certFullRows : fullDomain.all (verifyRow fullDomain fullTable) = true := by
  change ([0, 1, 8, 9, 32, 33, 40, 41, 42, 43, 64, 65, 72, 73, 76, 77, 96, 97, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 136, 137, 160, 161, 168, 169, 170, 171, 192, 193, 200, 201, 204, 205, 224, 225, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 264, 265, 288, 289, 296, 297, 298, 299, 320, 321, 328, 329, 332, 333, 352, 353, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 392, 393, 416, 417, 424, 425, 426, 427, 448, 449, 456, 457, 460, 461, 480, 481, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 504, 505, 506, 507, 508, 509, 510, 511] : List Word).all (verifyRow fullDomain fullTable) = true
  simp only [List.all_cons, List.all_nil, Bool.true_and,
    checkRowFull0, checkRowFull1, checkRowFull8, checkRowFull9, checkRowFull32, checkRowFull33,
    checkRowFull40, checkRowFull41, checkRowFull42, checkRowFull43, checkRowFull64, checkRowFull65,
    checkRowFull72, checkRowFull73, checkRowFull76, checkRowFull77, checkRowFull96, checkRowFull97,
    checkRowFull104, checkRowFull105, checkRowFull106, checkRowFull107, checkRowFull108, checkRowFull109,
    checkRowFull110, checkRowFull111, checkRowFull112, checkRowFull113, checkRowFull120, checkRowFull121,
    checkRowFull122, checkRowFull123, checkRowFull124, checkRowFull125, checkRowFull126, checkRowFull127,
    checkRowFull128, checkRowFull129, checkRowFull136, checkRowFull137, checkRowFull160, checkRowFull161,
    checkRowFull168, checkRowFull169, checkRowFull170, checkRowFull171, checkRowFull192, checkRowFull193,
    checkRowFull200, checkRowFull201, checkRowFull204, checkRowFull205, checkRowFull224, checkRowFull225,
    checkRowFull232, checkRowFull233, checkRowFull234, checkRowFull235, checkRowFull236, checkRowFull237,
    checkRowFull238, checkRowFull239, checkRowFull240, checkRowFull241, checkRowFull248, checkRowFull249,
    checkRowFull250, checkRowFull251, checkRowFull252, checkRowFull253, checkRowFull254, checkRowFull255,
    checkRowFull256, checkRowFull257, checkRowFull264, checkRowFull265, checkRowFull288, checkRowFull289,
    checkRowFull296, checkRowFull297, checkRowFull298, checkRowFull299, checkRowFull320, checkRowFull321,
    checkRowFull328, checkRowFull329, checkRowFull332, checkRowFull333, checkRowFull352, checkRowFull353,
    checkRowFull360, checkRowFull361, checkRowFull362, checkRowFull363, checkRowFull364, checkRowFull365,
    checkRowFull366, checkRowFull367, checkRowFull368, checkRowFull369, checkRowFull376, checkRowFull377,
    checkRowFull378, checkRowFull379, checkRowFull380, checkRowFull381, checkRowFull382, checkRowFull383,
    checkRowFull384, checkRowFull385, checkRowFull392, checkRowFull393, checkRowFull416, checkRowFull417,
    checkRowFull424, checkRowFull425, checkRowFull426, checkRowFull427, checkRowFull448, checkRowFull449,
    checkRowFull456, checkRowFull457, checkRowFull460, checkRowFull461, checkRowFull480, checkRowFull481,
    checkRowFull488, checkRowFull489, checkRowFull490, checkRowFull491, checkRowFull492, checkRowFull493,
    checkRowFull494, checkRowFull495, checkRowFull496, checkRowFull497, checkRowFull504, checkRowFull505,
    checkRowFull506, checkRowFull507, checkRowFull508, checkRowFull509, checkRowFull510, checkRowFull511]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma certFew : prefixTest 3 [] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case000 : cappedPrefixTest 5 [42, 76] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case001 : cappedPrefixTest 5 [42, 77] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case002 : cappedPrefixTest 5 [43, 76] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case003 : cappedPrefixTest 5 [43, 77] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case004 : cappedPrefixTest 5 [110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case005 : cappedPrefixTest 5 [111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case006 : cappedPrefixTest 5 [126, 494] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case007 : cappedPrefixTest 5 [126, 495] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case008 : cappedPrefixTest 5 [127, 494] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case009 : cappedPrefixTest 5 [127, 495] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case010 : cappedPrefixTest 5 [238] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case011 : cappedPrefixTest 5 [239] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case012 : cappedPrefixTest 5 [366] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix5Case013 : cappedPrefixTest 5 [367] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
lemma certPrefix5 : (triggers 5).all (cappedPrefixTest 5) = true := by
  simp only [triggers, triggersThree, List.all_cons, List.all_nil, Bool.true_and,
    checkPrefix5Case000, checkPrefix5Case001, checkPrefix5Case002, checkPrefix5Case003, checkPrefix5Case004, checkPrefix5Case005, checkPrefix5Case006, checkPrefix5Case007, checkPrefix5Case008, checkPrefix5Case009, checkPrefix5Case010, checkPrefix5Case011, checkPrefix5Case012, checkPrefix5Case013]

lemma capped_step {n : Nat} {need : List Word}
    (nonempty : need.isEmpty = false) (short : need.length < n + 3)
    (proveStep : ∀ v ∈ need, ∀ pair ∈ indTable v,
      prefixCapped (n + 2) (normalized base (pair.1 :: pair.2 :: need.filter (fun z => z != v))) = true) :
    prefixCapped (n + 3) need = true := by
  have ok : (need.all fun v => (indTable v).all fun (a,b) =>
      prefixCapped (n + 2) (normalized base (a :: b :: need.filter (fun z => z != v)))) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ hp
    exact proveStep v hv (a,b) hp
  have h : decide (need.length > n + 3) = false := by simp [Nat.not_lt.mpr short.le]
  simp only [prefixCapped, ok, nonempty, Bool.not_false, Bool.true_and, h, Bool.false_or,
    Nat.ne_of_lt short, ite_false]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove000 : prefixCapped 5 [1, 8, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove001 : prefixCapped 5 [1, 8, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove002 : prefixCapped 5 [1, 110, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove003 : prefixCapped 5 [42, 76, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove004 : prefixCapped 5 [42, 77, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove005 : prefixCapped 5 [43, 76, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove006 : prefixCapped 5 [43, 77, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove007 : prefixCapped 5 [43, 77, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove008 : prefixCapped 5 [43, 77, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove009 : prefixCapped 5 [43, 110, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove010 : prefixCapped 5 [43, 137, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove011 : prefixCapped 5 [43, 137, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove012 : prefixCapped 5 [43, 205, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove013 : prefixCapped 5 [43, 205, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove014 : prefixCapped 5 [43, 265, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove015 : prefixCapped 5 [43, 265, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove016 : prefixCapped 5 [43, 333, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove017 : prefixCapped 5 [43, 333, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove018 : prefixCapped 5 [43, 393, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove019 : prefixCapped 5 [43, 393, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove020 : prefixCapped 5 [43, 461, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove021 : prefixCapped 5 [43, 461, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove022 : prefixCapped 5 [77, 110, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove023 : prefixCapped 5 [77, 137, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove024 : prefixCapped 5 [77, 137, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove025 : prefixCapped 5 [77, 171, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove026 : prefixCapped 5 [77, 171, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove027 : prefixCapped 5 [77, 265, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove028 : prefixCapped 5 [77, 265, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove029 : prefixCapped 5 [77, 299, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove030 : prefixCapped 5 [77, 299, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove031 : prefixCapped 5 [77, 393, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove032 : prefixCapped 5 [77, 393, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove033 : prefixCapped 5 [77, 427, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove034 : prefixCapped 5 [77, 427, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove035 : prefixCapped 5 [110, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove036 : prefixCapped 5 [111, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove037 : prefixCapped 5 [111, 126, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove038 : prefixCapped 5 [111, 137, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove039 : prefixCapped 5 [111, 238, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove040 : prefixCapped 5 [111, 254, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove041 : prefixCapped 5 [111, 265, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove042 : prefixCapped 5 [111, 366, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove043 : prefixCapped 5 [111, 393, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove044 : prefixCapped 5 [111, 494, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove045 : prefixCapped 5 [111, 510, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove046 : prefixCapped 5 [126, 238, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove047 : prefixCapped 5 [126, 239, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove048 : prefixCapped 5 [126, 366, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove049 : prefixCapped 5 [126, 367, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove050 : prefixCapped 5 [126, 494, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove051 : prefixCapped 5 [126, 495, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove052 : prefixCapped 5 [127, 137, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove053 : prefixCapped 5 [127, 137, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove054 : prefixCapped 5 [127, 238, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove055 : prefixCapped 5 [127, 239, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove056 : prefixCapped 5 [127, 265, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove057 : prefixCapped 5 [127, 265, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove058 : prefixCapped 5 [127, 366, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove059 : prefixCapped 5 [127, 367, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove060 : prefixCapped 5 [127, 393, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove061 : prefixCapped 5 [127, 393, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove062 : prefixCapped 5 [127, 494, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove063 : prefixCapped 5 [127, 495, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove064 : prefixCapped 5 [137, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove065 : prefixCapped 5 [137, 265, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove066 : prefixCapped 5 [137, 265, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove067 : prefixCapped 5 [137, 299, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove068 : prefixCapped 5 [137, 299, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove069 : prefixCapped 5 [137, 333, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove070 : prefixCapped 5 [137, 333, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove071 : prefixCapped 5 [137, 367, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove072 : prefixCapped 5 [137, 367, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove073 : prefixCapped 5 [137, 383, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove074 : prefixCapped 5 [137, 383, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove075 : prefixCapped 5 [171, 265, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove076 : prefixCapped 5 [171, 265, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove077 : prefixCapped 5 [171, 333, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove078 : prefixCapped 5 [171, 333, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove079 : prefixCapped 5 [205, 265, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove080 : prefixCapped 5 [205, 265, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove081 : prefixCapped 5 [205, 299, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove082 : prefixCapped 5 [205, 299, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove083 : prefixCapped 5 [238, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove084 : prefixCapped 5 [238, 366, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove085 : prefixCapped 5 [238, 367, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove086 : prefixCapped 5 [238, 383, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove087 : prefixCapped 5 [239, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove088 : prefixCapped 5 [239, 265, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove089 : prefixCapped 5 [239, 265, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove090 : prefixCapped 5 [239, 366, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove091 : prefixCapped 5 [239, 367, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove092 : prefixCapped 5 [239, 383, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove093 : prefixCapped 5 [254, 366, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove094 : prefixCapped 5 [254, 367, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove095 : prefixCapped 5 [265, 110] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove096 : prefixCapped 5 [265, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove097 : prefixCapped 5 [366, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove098 : prefixCapped 5 [367, 9] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkSixMove099 : prefixCapped 5 [393, 111] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix6Case000 : cappedPrefixTest 6 [110] = true := by
  change prefixCapped 6 [small, 110] = true
  apply capped_step (by decide) (by decide)
  intro v hv pair hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · change pair ∈ indParents9 at hp
    simp only [indParents9, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · subst pair; exact checkSixMove000
    rcases hp with hp | hp
    · subst pair; exact checkSixMove007
    rcases hp with hp | hp
    · subst pair; exact checkSixMove010
    rcases hp with hp | hp
    · subst pair; exact checkSixMove012
    rcases hp with hp | hp
    · subst pair; exact checkSixMove014
    rcases hp with hp | hp
    · subst pair; exact checkSixMove016
    rcases hp with hp | hp
    · subst pair; exact checkSixMove018
    rcases hp with hp | hp
    · subst pair; exact checkSixMove020
    rcases hp with hp | hp
    · subst pair; exact checkSixMove023
    rcases hp with hp | hp
    · subst pair; exact checkSixMove025
    rcases hp with hp | hp
    · subst pair; exact checkSixMove027
    rcases hp with hp | hp
    · subst pair; exact checkSixMove029
    rcases hp with hp | hp
    · subst pair; exact checkSixMove031
    rcases hp with hp | hp
    · subst pair; exact checkSixMove033
    rcases hp with hp | hp
    · subst pair; exact checkSixMove038
    rcases hp with hp | hp
    · subst pair; exact checkSixMove041
    rcases hp with hp | hp
    · subst pair; exact checkSixMove043
    rcases hp with hp | hp
    · subst pair; exact checkSixMove052
    rcases hp with hp | hp
    · subst pair; exact checkSixMove056
    rcases hp with hp | hp
    · subst pair; exact checkSixMove060
    rcases hp with hp | hp
    · subst pair; exact checkSixMove065
    rcases hp with hp | hp
    · subst pair; exact checkSixMove067
    rcases hp with hp | hp
    · subst pair; exact checkSixMove069
    rcases hp with hp | hp
    · subst pair; exact checkSixMove071
    rcases hp with hp | hp
    · subst pair; exact checkSixMove073
    rcases hp with hp | hp
    · subst pair; exact checkSixMove075
    rcases hp with hp | hp
    · subst pair; exact checkSixMove077
    rcases hp with hp | hp
    · subst pair; exact checkSixMove079
    rcases hp with hp | hp
    · subst pair; exact checkSixMove081
    rcases hp with hp | hp
    · subst pair; exact checkSixMove088
    subst pair; exact checkSixMove095
  · change pair ∈ indParents110 at hp
    simp only [indParents110, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · subst pair; exact checkSixMove003
    rcases hp with hp | hp
    · subst pair; exact checkSixMove037
    rcases hp with hp | hp
    · subst pair; exact checkSixMove039
    rcases hp with hp | hp
    · subst pair; exact checkSixMove040
    rcases hp with hp | hp
    · subst pair; exact checkSixMove042
    rcases hp with hp | hp
    · subst pair; exact checkSixMove036
    rcases hp with hp | hp
    · subst pair; exact checkSixMove044
    rcases hp with hp | hp
    · subst pair; exact checkSixMove045
    rcases hp with hp | hp
    · subst pair; exact checkSixMove046
    rcases hp with hp | hp
    · subst pair; exact checkSixMove047
    rcases hp with hp | hp
    · subst pair; exact checkSixMove048
    rcases hp with hp | hp
    · subst pair; exact checkSixMove049
    rcases hp with hp | hp
    · subst pair; exact checkSixMove050
    rcases hp with hp | hp
    · subst pair; exact checkSixMove051
    rcases hp with hp | hp
    · subst pair; exact checkSixMove054
    rcases hp with hp | hp
    · subst pair; exact checkSixMove058
    rcases hp with hp | hp
    · subst pair; exact checkSixMove062
    rcases hp with hp | hp
    · subst pair; exact checkSixMove084
    rcases hp with hp | hp
    · subst pair; exact checkSixMove085
    rcases hp with hp | hp
    · subst pair; exact checkSixMove083
    rcases hp with hp | hp
    · subst pair; exact checkSixMove086
    rcases hp with hp | hp
    · subst pair; exact checkSixMove090
    rcases hp with hp | hp
    · subst pair; exact checkSixMove087
    rcases hp with hp | hp
    · subst pair; exact checkSixMove093
    rcases hp with hp | hp
    · subst pair; exact checkSixMove094
    subst pair; exact checkSixMove097

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkPrefix6Case001 : cappedPrefixTest 6 [111] = true := by
  change prefixCapped 6 [small, 111] = true
  apply capped_step (by decide) (by decide)
  intro v hv pair hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · change pair ∈ indParents9 at hp
    simp only [indParents9, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · subst pair; exact checkSixMove001
    rcases hp with hp | hp
    · subst pair; exact checkSixMove008
    rcases hp with hp | hp
    · subst pair; exact checkSixMove011
    rcases hp with hp | hp
    · subst pair; exact checkSixMove013
    rcases hp with hp | hp
    · subst pair; exact checkSixMove015
    rcases hp with hp | hp
    · subst pair; exact checkSixMove017
    rcases hp with hp | hp
    · subst pair; exact checkSixMove019
    rcases hp with hp | hp
    · subst pair; exact checkSixMove021
    rcases hp with hp | hp
    · subst pair; exact checkSixMove024
    rcases hp with hp | hp
    · subst pair; exact checkSixMove026
    rcases hp with hp | hp
    · subst pair; exact checkSixMove028
    rcases hp with hp | hp
    · subst pair; exact checkSixMove030
    rcases hp with hp | hp
    · subst pair; exact checkSixMove032
    rcases hp with hp | hp
    · subst pair; exact checkSixMove034
    rcases hp with hp | hp
    · subst pair; exact checkSixMove064
    rcases hp with hp | hp
    · subst pair; exact checkSixMove096
    rcases hp with hp | hp
    · subst pair; exact checkSixMove099
    rcases hp with hp | hp
    · subst pair; exact checkSixMove053
    rcases hp with hp | hp
    · subst pair; exact checkSixMove057
    rcases hp with hp | hp
    · subst pair; exact checkSixMove061
    rcases hp with hp | hp
    · subst pair; exact checkSixMove066
    rcases hp with hp | hp
    · subst pair; exact checkSixMove068
    rcases hp with hp | hp
    · subst pair; exact checkSixMove070
    rcases hp with hp | hp
    · subst pair; exact checkSixMove072
    rcases hp with hp | hp
    · subst pair; exact checkSixMove074
    rcases hp with hp | hp
    · subst pair; exact checkSixMove076
    rcases hp with hp | hp
    · subst pair; exact checkSixMove078
    rcases hp with hp | hp
    · subst pair; exact checkSixMove080
    rcases hp with hp | hp
    · subst pair; exact checkSixMove082
    rcases hp with hp | hp
    · subst pair; exact checkSixMove089
    subst pair; exact checkSixMove096
  · change pair ∈ indParents111 at hp
    simp only [indParents111, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · subst pair; exact checkSixMove002
    rcases hp with hp | hp
    · subst pair; exact checkSixMove035
    rcases hp with hp | hp
    · subst pair; exact checkSixMove004
    rcases hp with hp | hp
    · subst pair; exact checkSixMove005
    rcases hp with hp | hp
    · subst pair; exact checkSixMove006
    rcases hp with hp | hp
    · subst pair; exact checkSixMove009
    rcases hp with hp | hp
    · subst pair; exact checkSixMove022
    rcases hp with hp | hp
    · subst pair; exact checkSixMove055
    rcases hp with hp | hp
    · subst pair; exact checkSixMove059
    rcases hp with hp | hp
    · subst pair; exact checkSixMove063
    rcases hp with hp | hp
    · subst pair; exact checkSixMove091
    rcases hp with hp | hp
    · subst pair; exact checkSixMove092
    subst pair; exact checkSixMove098

set_option maxRecDepth 64000 in
lemma certPrefix6 : (triggers 6).all (cappedPrefixTest 6) = true := by
  simp only [triggers, triggersTwo, List.all_cons, List.all_nil, Bool.true_and,
    checkPrefix6Case000, checkPrefix6Case001]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case000 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [1, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case001 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [8, 97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case002 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [32, 73] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case003 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [33, 72] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case004 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [33, 73] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case005 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [33, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case006 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [40, 65] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case007 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [40, 73] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case008 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [40, 97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case009 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [41, 64] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case010 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [41, 65] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case011 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [41, 72] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case012 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [41, 73] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case013 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [41, 96] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case014 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [41, 97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case015 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [41, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case016 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [65, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case017 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [72, 97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case018 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [73, 96] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case019 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [73, 97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case020 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [73, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case021 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [96] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case022 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case023 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [97, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case024 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case025 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 109] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case026 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 121] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case027 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 125] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case028 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case029 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 237] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case030 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 249] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case031 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 253] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case032 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case033 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case034 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case035 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 381] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case036 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case037 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 493] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case038 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 505] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case039 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [107, 509] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case040 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 121] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case041 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 123] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case042 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case043 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 235] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case044 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 249] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case045 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 251] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case046 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case047 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case048 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case049 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 379] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case050 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case051 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 491] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case052 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 505] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case053 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [109, 507] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case054 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [111, 121] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case055 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [111, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case056 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [111, 249] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case057 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [111, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case058 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [111, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case059 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [111, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case060 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [111, 505] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case061 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case062 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 235] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case063 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 237] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case064 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 239] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case065 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case066 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case067 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case068 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 367] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case069 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case070 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 491] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case071 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 493] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case072 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [121, 495] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case073 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [123, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case074 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [123, 237] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case075 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [123, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case076 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [123, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case077 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [123, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case078 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [123, 493] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case079 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [125, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case080 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [125, 235] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case081 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [125, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case082 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [125, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case083 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [125, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case084 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [125, 491] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case085 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [127, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case086 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [127, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case087 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [127, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case088 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [233, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case089 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [233, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case090 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [233, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case091 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [233, 367] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case092 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [233, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case093 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [233, 379] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case094 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [233, 381] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case095 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [233, 383] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case096 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [235, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case097 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [235, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case098 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [235, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case099 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [235, 381] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case100 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [237, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case101 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [237, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case102 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [237, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case103 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [237, 379] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case104 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [239, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case105 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [239, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case106 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [249, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case107 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [249, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case108 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [249, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case109 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [249, 367] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case110 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [251, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case111 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [251, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case112 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [253, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case113 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [253, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail5Case114 : reverseCheck tailFree tailBase fullTable (triggers 5) 2 [361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case000 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [1, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case001 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [8, 97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case002 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [32, 73] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case003 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [33, 72] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case004 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [33, 73] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case005 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [33, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case006 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [40, 65] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case007 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [40, 73] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case008 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [40, 97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case009 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [41, 64] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case010 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [41, 65] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case011 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [41, 72] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case012 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [41, 73] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case013 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [41, 96] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case014 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [41, 97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case015 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [41, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case016 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [65, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case017 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [72, 97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case018 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [73, 96] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case019 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [73, 97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case020 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [73, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case021 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [96] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case022 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [97] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case023 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [97, 104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case024 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [104] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case025 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 109] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case026 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 121] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case027 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 125] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case028 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case029 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 237] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case030 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 249] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case031 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 253] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case032 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case033 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case034 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case035 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 381] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case036 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case037 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 493] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case038 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 505] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case039 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [107, 509] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case040 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 121] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case041 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 123] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case042 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case043 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 235] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case044 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 249] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case045 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 251] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case046 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case047 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case048 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case049 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 379] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case050 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case051 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 491] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case052 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 505] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case053 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [109, 507] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case054 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [111, 121] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case055 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [111, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case056 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [111, 249] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case057 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [111, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case058 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [111, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case059 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [111, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case060 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [111, 505] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case061 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case062 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 235] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case063 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 237] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case064 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 239] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case065 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case066 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case067 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case068 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 367] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case069 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case070 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 491] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case071 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 493] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case072 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [121, 495] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case073 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [123, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case074 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [123, 237] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case075 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [123, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case076 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [123, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case077 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [123, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case078 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [123, 493] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case079 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [125, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case080 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [125, 235] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case081 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [125, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case082 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [125, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case083 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [125, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case084 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [125, 491] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case085 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [127, 233] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case086 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [127, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case087 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [127, 489] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case088 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [233, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case089 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [233, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case090 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [233, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case091 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [233, 367] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case092 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [233, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case093 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [233, 379] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case094 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [233, 381] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case095 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [233, 383] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case096 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [235, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case097 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [235, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case098 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [235, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case099 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [235, 381] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case100 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [237, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case101 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [237, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case102 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [237, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case103 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [237, 379] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case104 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [239, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case105 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [239, 377] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case106 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [249, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case107 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [249, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case108 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [249, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case109 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [249, 367] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case110 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [251, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case111 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [251, 365] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case112 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [253, 361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case113 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [253, 363] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma checkTail6Case114 : reverseCheck tailFree tailBase fullTable (triggers 6) 1 [361] = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma certTail5 : tailTest 5 = true := by
  apply reverse_step
  · decide +kernel
  · intro v hv pair hp
    have he : v = large := List.mem_singleton.mp hv
    subst v
    change pair ∈ fullParents105 at hp
    simp only [fullParents105, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case000
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case001
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case021
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case022
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case024
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case002
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case003
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case004
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case005
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case006
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case007
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case008
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case009
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case010
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case011
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case012
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case013
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case014
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case015
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case016
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case017
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case018
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case019
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case020
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case023
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case025
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case026
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case027
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case028
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case029
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case030
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case031
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case032
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case033
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case034
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case035
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case036
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case037
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case038
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case039
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case040
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case041
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case042
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case043
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case044
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case045
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case046
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case047
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case048
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case049
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case050
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case051
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case052
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case053
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case054
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case055
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case056
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case057
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case058
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case059
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case060
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case061
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case062
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case063
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case064
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case065
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case066
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case067
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case068
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case069
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case070
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case071
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case072
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case073
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case074
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case075
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case076
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case077
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case078
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case079
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case080
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case081
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case082
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case083
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case084
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case085
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case086
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case087
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case088
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case089
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case090
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case091
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case092
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case093
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case094
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case095
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case096
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case097
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case098
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case099
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case100
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case101
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case102
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case103
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case104
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case105
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case106
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case107
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case108
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case109
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case110
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case111
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case112
    rcases hp with hp | hp
    · subst pair; exact checkTail5Case113
    subst pair; exact checkTail5Case114

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma certTail6 : tailTest 6 = true := by
  apply reverse_step
  · decide +kernel
  · intro v hv pair hp
    have he : v = large := List.mem_singleton.mp hv
    subst v
    change pair ∈ fullParents105 at hp
    simp only [fullParents105, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case000
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case001
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case021
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case022
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case024
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case002
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case003
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case004
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case005
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case006
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case007
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case008
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case009
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case010
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case011
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case012
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case013
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case014
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case015
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case016
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case017
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case018
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case019
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case020
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case023
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case025
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case026
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case027
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case028
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case029
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case030
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case031
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case032
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case033
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case034
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case035
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case036
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case037
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case038
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case039
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case040
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case041
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case042
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case043
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case044
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case045
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case046
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case047
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case048
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case049
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case050
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case051
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case052
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case053
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case054
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case055
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case056
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case057
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case058
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case059
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case060
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case061
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case062
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case063
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case064
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case065
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case066
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case067
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case068
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case069
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case070
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case071
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case072
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case073
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case074
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case075
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case076
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case077
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case078
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case079
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case080
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case081
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case082
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case083
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case084
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case085
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case086
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case087
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case088
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case089
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case090
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case091
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case092
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case093
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case094
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case095
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case096
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case097
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case098
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case099
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case100
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case101
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case102
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case103
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case104
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case105
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case106
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case107
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case108
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case109
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case110
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case111
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case112
    rcases hp with hp | hp
    · subst pair; exact checkTail6Case113
    subst pair; exact checkTail6Case114

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst1 : verifyFour candidatesFour 3 (1 :: base)
    (nextMoves base (fresh base) 1) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst126 : verifyFour candidatesFour 3 (126 :: base)
    (nextMoves base (fresh base) 126) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst170 : verifyFour candidatesFour 3 (170 :: base)
    (nextMoves base (fresh base) 170) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst204 : verifyFour candidatesFour 3 (204 :: base)
    (nextMoves base (fresh base) 204) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst256 : verifyFour candidatesFour 3 (256 :: base)
    (nextMoves base (fresh base) 256) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst298 : verifyFour candidatesFour 3 (298 :: base)
    (nextMoves base (fresh base) 298) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst332 : verifyFour candidatesFour 3 (332 :: base)
    (nextMoves base (fresh base) 332) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst383 : verifyFour candidatesFour 3 (383 :: base)
    (nextMoves base (fresh base) 383) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst392 : verifyFour candidatesFour 3 (392 :: base)
    (nextMoves base (fresh base) 392) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst427 : verifyFour candidatesFour 3 (427 :: base)
    (nextMoves base (fresh base) 427) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst461 : verifyFour candidatesFour 3 (461 :: base)
    (nextMoves base (fresh base) 461) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst494 : verifyFour candidatesFour 3 (494 :: base)
    (nextMoves base (fresh base) 494) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma coverFirst510 : verifyFour candidatesFour 3 (510 :: base)
    (nextMoves base (fresh base) 510) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
lemma certFour : verifyFour candidatesFour 4 base (fresh base) = true := by
  rw [verifyFour, Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  apply List.all_eq_true.mpr
  intro v hv
  let first : List Word := [1, 126, 170, 204, 256, 298, 332, 383, 392, 427, 461, 494, 510]
  have covers : (fresh base).all first.contains = true := by decide +kernel
  have member := List.contains_iff_mem.mp (List.all_eq_true.mp covers v hv)
  simp only [first, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with member | member
  · subst v; exact coverFirst1
  rcases member with member | member
  · subst v; exact coverFirst126
  rcases member with member | member
  · subst v; exact coverFirst170
  rcases member with member | member
  · subst v; exact coverFirst204
  rcases member with member | member
  · subst v; exact coverFirst256
  rcases member with member | member
  · subst v; exact coverFirst298
  rcases member with member | member
  · subst v; exact coverFirst332
  rcases member with member | member
  · subst v; exact coverFirst383
  rcases member with member | member
  · subst v; exact coverFirst392
  rcases member with member | member
  · subst v; exact coverFirst427
  rcases member with member | member
  · subst v; exact coverFirst461
  rcases member with member | member
  · subst v; exact coverFirst494
  subst v; exact coverFirst510

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst1 : finishTight large 3 (1 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 1) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst8 : finishTight large 3 (8 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 8) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst42 : finishTight large 3 (42 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 42) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst126 : finishTight large 3 (126 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 126) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst136 : finishTight large 3 (136 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 136) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst170 : finishTight large 3 (170 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 170) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst204 : finishTight large 3 (204 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 204) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst240 : finishTight large 3 (240 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 240) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst256 : finishTight large 3 (256 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 256) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst288 : finishTight large 3 (288 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 288) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst299 : finishTight large 3 (299 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 299) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst332 : finishTight large 3 (332 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 332) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst368 : finishTight large 3 (368 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 368) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst383 : finishTight large 3 (383 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 383) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst384 : finishTight large 3 (384 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 384) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst393 : finishTight large 3 (393 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 393) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst416 : finishTight large 3 (416 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 416) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst427 : finishTight large 3 (427 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 427) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst448 : finishTight large 3 (448 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 448) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst461 : finishTight large 3 (461 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 461) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst494 : finishTight large 3 (494 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 494) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst497 : finishTight large 3 (497 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 497) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst504 : finishTight large 3 (504 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 504) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst505 : finishTight large 3 (505 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 505) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst506 : finishTight large 3 (506 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 506) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst508 : finishTight large 3 (508 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 508) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
lemma sharedFirst510 : finishTight large 3 (510 :: (pin :: sharedMiddle))
    (nextMoves (pin :: sharedMiddle) (fresh (pin :: sharedMiddle)) 510) = false := by
  decide +kernel

set_option maxRecDepth 64000 in
lemma certSharedMiddle : finish large 4 (pin :: sharedMiddle) = false := by
  apply finish_kernel
  rw [finishTight, Bool.or_eq_false_iff]
  refine ⟨by decide +kernel, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨v, hv, possible⟩ := List.any_eq_true.mp h
  let choices : List Word := [1, 8, 42, 126, 136, 170, 204, 240, 256, 288, 299, 332, 368, 383, 384, 393, 416, 427, 448, 461, 494, 497, 504, 505, 506, 508, 510]
  have valid : (fresh (pin :: sharedMiddle)).all choices.contains = true := by decide +kernel
  have known := List.contains_iff_mem.mp (List.all_eq_true.mp valid v hv)
  simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst1)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst8)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst42)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst126)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst136)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst170)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst204)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst240)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst256)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst288)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst299)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst332)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst368)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst383)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst384)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst393)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst416)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst427)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst448)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst461)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst494)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst497)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst504)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst505)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst506)
  rcases known with known | known
  · subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst508)
  subst v; exact Bool.noConfusion (possible.symm.trans sharedFirst510)

end PEqualNP.Outside.L_meta_98183

namespace PEqualNP.Outside.L_meta_98183

lemma prefix_certified (p : Nat) (lo : 5 ≤ p) (hi : p ≤ 6) :
    (triggers p).all (cappedPrefixTest p) = true := by
  interval_cases p
  · exact certPrefix5
  · exact certPrefix6

lemma tail_certified (p : Nat) (lo : 5 ≤ p) (hi : p ≤ 6) : tailTest p = true := by
  interval_cases p
  · exact certTail5
  · exact certTail6

end PEqualNP.Outside.L_meta_98183

open PEqualNP.Outside.L_meta_98183 in
set_option maxRecDepth 64000 in
theorem PEqualNP.Outside.L_meta_98183 : (¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit 12153148899355822216 (Finset.univ.sum fun j : Fin 6 => if x j = true then 2 ^ j.val else 0)) ∧ o < 6 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 6 → w ≠ 5) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD o false = Nat.testBit 12153148899355822216 (Finset.univ.sum fun j : Fin 6 => if x j = true ∧ j.val ≠ 5 then 2 ^ j.val else 0)))) := by
  rintro ⟨C, o, hm, budget, full, index, cone, restricted⟩
  obtain ⟨ind, dep, bi, bd, hs, hl, count⟩ := split_outputs C o hm full index cone restricted
  have fullData := verified_data certFullRows
  have independentData := verified_data certIndRows
  exact circuit_impossible_eff independentData.2 fullData.1 fullData.2
    certFew certFour certSharedMiddle prefix_certified tail_certified ind dep bi bd hs hl
    (count.trans_le budget)
