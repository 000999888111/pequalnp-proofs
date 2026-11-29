import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79528.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def f_0 (x : Fin 5 → Bool) : Bool := (3907578024 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 4 → Bool) : Bool := (59560 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 3 → Bool) : Bool := (232 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [8, 9]⟩], 10⟩

def okMonoOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem okMonoOpSound (g : Gate) (ok : okMonoOp g = true) : g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [okMonoOp, h] at ok ⊢

theorem witnessMono : ∀ g ∈ witness.gates,
    (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧
    g.inputs.length ≤ 2 := by
  have legal : witness.gates.all (fun g => okMonoOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨okMonoOpSound g passed.1, passed.2⟩

theorem witnessEval : ∀ x : Fin 5 → Bool,
    PEqualNP.CircuitLowerBounds.Circuit.eval witness (List.ofFn x) =
    Nat.testBit 3907578024 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel

theorem tableIndex5_eq (x : Fin 5 → Bool) :
    Nat.testBit 3907578024 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0) = f_0 x := by
  revert x; decide +kernel

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega


section ExactN3

abbrev B8 := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

def const0 : B8 := (false, false, false, false, false, false, false, false)
def const1 : B8 := (true, true, true, true, true, true, true, true)
def var0 : B8 := (false, true, false, true, false, true, false, true)
def var1 : B8 := (false, false, true, true, false, false, true, true)
def var2 : B8 := (false, false, false, false, true, true, true, true)
def base8 : List B8 := [var0, var1, var2]

def not8 (a : B8) : B8 :=
  (!a.1, !a.2.1, !a.2.2.1, !a.2.2.2.1, !a.2.2.2.2.1, !a.2.2.2.2.2.1, !a.2.2.2.2.2.2.1, !a.2.2.2.2.2.2.2)

def and8 (a b : B8) : B8 :=
  (a.1 && b.1, a.2.1 && b.2.1, a.2.2.1 && b.2.2.1, a.2.2.2.1 && b.2.2.2.1,
   a.2.2.2.2.1 && b.2.2.2.2.1, a.2.2.2.2.2.1 && b.2.2.2.2.2.1,
   a.2.2.2.2.2.2.1 && b.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2 && b.2.2.2.2.2.2.2)

def or8 (a b : B8) : B8 :=
  (a.1 || b.1, a.2.1 || b.2.1, a.2.2.1 || b.2.2.1, a.2.2.2.1 || b.2.2.2.1,
   a.2.2.2.2.1 || b.2.2.2.2.1, a.2.2.2.2.2.1 || b.2.2.2.2.2.1,
   a.2.2.2.2.2.2.1 || b.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2 || b.2.2.2.2.2.2.2)

def bitsOfFn3 (f : (Fin 3 → Bool) → Bool) : B8 :=
  (f (fun i => (0 : ℕ).testBit i.val),
   f (fun i => (1 : ℕ).testBit i.val),
   f (fun i => (2 : ℕ).testBit i.val),
   f (fun i => (3 : ℕ).testBit i.val),
   f (fun i => (4 : ℕ).testBit i.val),
   f (fun i => (5 : ℕ).testBit i.val),
   f (fun i => (6 : ℕ).testBit i.val),
   f (fun i => (7 : ℕ).testBit i.val))

def wireVec3 (gs : List Gate) (k : ℕ) : B8 :=
  bitsOfFn3 (fun x => (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (List.ofFn x)).getD k false)

def isConst8 (v : B8) : Bool := (v == const0) || (v == const1)

def memAnyPair (ws : List B8) (p : B8 → B8 → Bool) : Bool :=
  match ws with
  | [] => false
  | a :: rest => rest.any (fun b => p a b) || memAnyPair rest p

def canMake1 (ws : List B8) (t : B8) : Bool :=
  isConst8 t || ws.contains t ||
  ws.any (fun a => not8 a == t) ||
  memAnyPair ws (fun a b => (and8 a b == t) || (or8 a b == t))

def pairOutputs (ws : List B8) : List B8 :=
  match ws with
  | [] => []
  | a :: rest => rest.flatMap (fun b => [and8 a b, or8 a b]) ++ pairOutputs rest

def nextWords8 (ws : List B8) : List B8 :=
  (ws.map not8) ++ pairOutputs ws

def canReach8 : ℕ → List B8 → B8 → Bool
  | 0, ws, t => isConst8 t || ws.contains t
  | 1, ws, t => canMake1 ws t
  | s + 2, ws, t =>
    canMake1 ws t || (nextWords8 ws).any (fun y => !(isConst8 y) && !(ws.contains y) && canReach8 (s + 1) (y :: ws) t)

theorem bitsOfFn3_congr {f g : (Fin 3 → Bool) → Bool} (h : ∀ x, f x = g x) :
    bitsOfFn3 f = bitsOfFn3 g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem bitsOfFn3_not (f : (Fin 3 → Bool) → Bool) :
    bitsOfFn3 (fun x => !(f x)) = not8 (bitsOfFn3 f) := rfl

theorem bitsOfFn3_and (f g : (Fin 3 → Bool) → Bool) :
    bitsOfFn3 (fun x => f x && g x) = and8 (bitsOfFn3 f) (bitsOfFn3 g) := rfl

theorem bitsOfFn3_or (f g : (Fin 3 → Bool) → Bool) :
    bitsOfFn3 (fun x => f x || g x) = or8 (bitsOfFn3 f) (bitsOfFn3 g) := rfl

theorem bitsOfFn3_false : bitsOfFn3 (fun _ => false) = const0 := rfl
theorem bitsOfFn3_true : bitsOfFn3 (fun _ => true) = const1 := rfl

theorem and8_comm (a b : B8) : and8 a b = and8 b a := by
  rcases a with ⟨_,_,_,_,_,_,_,_⟩; rcases b with ⟨_,_,_,_,_,_,_,_⟩; simp [and8, Bool.and_comm]
theorem or8_comm (a b : B8) : or8 a b = or8 b a := by
  rcases a with ⟨_,_,_,_,_,_,_,_⟩; rcases b with ⟨_,_,_,_,_,_,_,_⟩; simp [or8, Bool.or_comm]
theorem and8_self (a : B8) : and8 a a = a := by rcases a with ⟨_,_,_,_,_,_,_,_⟩; simp [and8]
theorem or8_self (a : B8) : or8 a a = a := by rcases a with ⟨_,_,_,_,_,_,_,_⟩; simp [or8]
theorem and8_const0 (a : B8) : and8 const0 a = const0 := by rcases a with ⟨_,_,_,_,_,_,_,_⟩; simp [and8, const0]
theorem and8_const1 (a : B8) : and8 const1 a = a := by rcases a with ⟨_,_,_,_,_,_,_,_⟩; simp [and8, const1]
theorem and8_eq_const0 (a : B8) : and8 a const0 = const0 := by rcases a with ⟨_,_,_,_,_,_,_,_⟩; simp [and8, const0]
theorem and8_eq_const1 (a : B8) : and8 a const1 = a := by rcases a with ⟨_,_,_,_,_,_,_,_⟩; simp [and8, const1]
theorem or8_const0 (a : B8) : or8 const0 a = a := by rcases a with ⟨_,_,_,_,_,_,_,_⟩; simp [or8, const0]
theorem or8_const1 (a : B8) : or8 const1 a = const1 := by rcases a with ⟨_,_,_,_,_,_,_,_⟩; simp [or8, const1]
theorem or8_eq_const0 (a : B8) : or8 a const0 = a := by rcases a with ⟨_,_,_,_,_,_,_,_⟩; simp [or8, const0]
theorem or8_eq_const1 (a : B8) : or8 a const1 = const1 := by rcases a with ⟨_,_,_,_,_,_,_,_⟩; simp [or8, const1]

theorem memAnyPair_of_ne {ws : List B8} {p : B8 → B8 → Bool}
    (hsym : ∀ a b, p a b = p b a)
    {a b : B8} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) (hp : p a b = true) :
    memAnyPair ws p = true := by
  induction ws with
  | nil => cases ha
  | cons x xs ih =>
    simp only [memAnyPair, Bool.or_eq_true, List.any_eq_true]
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · exact Or.inl ⟨b, hb, hp⟩
    · exact Or.inl ⟨a, ha, by rw [hsym]; exact hp⟩
    · exact Or.inr (ih ha hb)

theorem mem_pairOutputs_of_ne {ws : List B8} {a b : B8}
    (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    and8 a b ∈ pairOutputs ws ∧ or8 a b ∈ pairOutputs ws := by
  induction ws with
  | nil => cases ha
  | cons x xs ih =>
    simp only [pairOutputs, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hne
    · exact ⟨Or.inl ⟨b, hb, Or.inl rfl⟩, Or.inl ⟨b, hb, Or.inr rfl⟩⟩
    · exact ⟨Or.inl ⟨a, ha, Or.inl (and8_comm a b)⟩, Or.inl ⟨a, ha, Or.inr (or8_comm a b)⟩⟩
    · exact ⟨Or.inr (ih ha hb).1, Or.inr (ih ha hb).2⟩

theorem mem_pairOutputs_elim {ws : List B8} {y : B8} (h : y ∈ pairOutputs ws) :
    ∃ a ∈ ws, ∃ b ∈ ws, y = and8 a b ∨ y = or8 a b := by
  induction ws with
  | nil => cases h
  | cons x xs ih =>
    simp only [pairOutputs, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ⟨b, hb, rfl | rfl⟩ | h
    · exact ⟨x, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, Or.inl rfl⟩
    · exact ⟨x, List.mem_cons_self, b, List.mem_cons_of_mem _ hb, Or.inr rfl⟩
    · obtain ⟨a, ha, b, hb, heq⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, heq⟩

theorem canReach8_succ : ∀ (s : ℕ) (ws : List B8) (t : B8),
    canReach8 s ws t = true → canReach8 (s + 1) ws t = true
  | 0, ws, t, h => by
    simp only [canReach8, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    simp only [canReach8, canMake1, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    exact Or.inl (Or.inl h)
  | 1, ws, t, h => by
    simp only [canReach8, Bool.or_eq_true]; exact Or.inl h
  | s + 2, ws, t, h => by
    rw [canReach8] at h
    rw [canReach8]
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨y, hy, ⟨hc, hm⟩, hyr⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, ⟨hc, hm⟩, canReach8_succ (s + 1) (y :: ws) t hyr⟩

theorem canReach8_step {s : ℕ} {ws : List B8} {y t : B8}
    (hy : isConst8 y = true ∨ y ∈ ws ∨ y ∈ nextWords8 ws)
    (h : canReach8 s (if isConst8 y || ws.contains y then ws else y :: ws) t = true) :
    canReach8 (s + 1) ws t = true := by
  split_ifs at h with hskip
  · exact canReach8_succ s ws t h
  · simp only [Bool.or_eq_true, not_or] at hskip
    have hnotc : !(isConst8 y) = true := by
      cases hc : isConst8 y; rfl; exact absurd hc hskip.1
    have hnotm : !(ws.contains y) = true := by
      cases hm : ws.contains y; rfl; exact absurd hm hskip.2
    have hnotmem : y ∉ ws := by
      intro hm; exact hskip.2 (by rw [List.contains_eq_mem]; exact decide_eq_true hm)
    have hym : y ∈ nextWords8 ws := by
      rcases hy with hc | hm | hn
      · exact absurd hc hskip.1
      · exact absurd hm hnotmem
      · exact hn
    cases s with
    | zero =>
      simp only [canReach8, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons] at h
      simp only [canReach8, canMake1, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
      rcases h with hc | rfl | hm
      · exact Or.inl (Or.inl (Or.inl hc))
      · simp only [nextWords8, List.mem_append, List.mem_map] at hym
        rcases hym with ⟨a, ha, rfl⟩ | hp
        · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
        · obtain ⟨a, ha, b, hb, rfl | rfl⟩ := mem_pairOutputs_elim hp
          · by_cases hab : a = b
            · subst hab; rw [and8_self a]; exact Or.inl (Or.inl (Or.inr ha))
            · exact Or.inr (memAnyPair_of_ne (fun u v => by rw [and8_comm u v, or8_comm u v]) ha hb hab (by simp))
          · by_cases hab : a = b
            · subst hab; rw [or8_self a]; exact Or.inl (Or.inl (Or.inr ha))
            · exact Or.inr (memAnyPair_of_ne (fun u v => by rw [and8_comm u v, or8_comm u v]) ha hb hab (by simp))
      · exact Or.inl (Or.inl (Or.inr hm))
    | succ s' =>
      rw [canReach8]
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
      exact Or.inr ⟨y, hym, ⟨hnotc, hnotm⟩, h⟩

theorem wireVec3_nil (k : ℕ) : isConst8 (wireVec3 [] k) = true ∨ wireVec3 [] k ∈ base8 := by
  have h0 : wireVec3 [] 0 = var0 := rfl
  have h1 : wireVec3 [] 1 = var1 := rfl
  have h2 : wireVec3 [] 2 = var2 := rfl
  match k with
  | 0 => rw [h0]; right; simp [base8]
  | 1 => rw [h1]; right; simp [base8]
  | 2 => rw [h2]; right; simp [base8]
  | k + 3 =>
    have hge : wireVec3 [] (k + 3) = const0 := by
      have : wireVec3 [] (k + 3) = bitsOfFn3 (fun _ => false) := by
        unfold wireVec3
        apply bitsOfFn3_congr
        intro x
        simp only [List.foldl_nil]
        exact List.getD_eq_default _ _ (by simp)
      rw [this, bitsOfFn3_false]
    rw [hge]; left; rfl

theorem wireVec3_append_gate_step (pre : List Gate) (g : Gate) (ws : List B8)
    (hpre : ∀ k, isConst8 (wireVec3 pre k) = true ∨ wireVec3 pre k ∈ ws)
    (hg_op : g.op = .and ∨ g.op = .or ∨ g.op = .not)
    (hg_len : g.inputs.length ≤ 2) :
    let y := wireVec3 (pre ++ [g]) (3 + pre.length)
    isConst8 y = true ∨ y ∈ ws ∨ y ∈ nextWords8 ws := by
  dsimp only
  have hval : wireVec3 (pre ++ [g]) (3 + pre.length) =
      bitsOfFn3 (fun x => g.op.eval (g.inputs.map fun i =>
        (pre.foldl (fun w g0 => w ++ [g0.op.eval (g0.inputs.map fun u => w.getD u false)]) (List.ofFn x)).getD i false)) := by
    unfold wireVec3
    apply bitsOfFn3_congr
    intro x
    have hlen : (pre.foldl (fun w g0 => w ++ [g0.op.eval (g0.inputs.map fun u => w.getD u false)])
        (List.ofFn x)).length = 3 + pre.length := by
      have := wires_length pre (List.ofFn x)
      simpa [Circuit.wires] using this
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, list_getD_append_right, hlen]
    simp
  rw [hval]
  cases hi : g.inputs with
  | nil =>
    rcases hg_op with hop | hop | hop <;> rw [hop]
    · simp only [List.map_nil, GateOp.eval, List.all_nil, bitsOfFn3_true]; left; rfl
    · simp only [List.map_nil, GateOp.eval, List.any_nil, bitsOfFn3_false]; left; rfl
    · simp only [List.map_nil, GateOp.eval, List.headD_nil, Bool.not_false, bitsOfFn3_true]; left; rfl
  | cons a rest =>
    cases rest with
    | nil =>
      rcases hg_op with hop | hop | hop <;> rw [hop]
      · simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
        rcases hpre a with hc | hm; exact Or.inl hc; exact Or.inr (Or.inl hm)
      · simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
        rcases hpre a with hc | hm; exact Or.inl hc; exact Or.inr (Or.inl hm)
      · simp only [List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
        rw [bitsOfFn3_not]
        change isConst8 (not8 (wireVec3 pre a)) = true ∨ not8 (wireVec3 pre a) ∈ ws ∨ not8 (wireVec3 pre a) ∈ nextWords8 ws
        rcases hpre a with hc | hm
        · simp only [isConst8, Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with h0 | h1 <;> [rw [h0]; rw [h1]] <;> (left; rfl)
        · right; right; simp only [nextWords8, List.mem_append, List.mem_map]; exact Or.inl ⟨_, hm, rfl⟩
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        rcases hg_op with hop | hop | hop <;> rw [hop]
        · simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [bitsOfFn3_and]
          change isConst8 (and8 (wireVec3 pre a) (wireVec3 pre b)) = true ∨ and8 (wireVec3 pre a) (wireVec3 pre b) ∈ ws ∨ and8 (wireVec3 pre a) (wireVec3 pre b) ∈ nextWords8 ws
          have hpa := hpre a; have hpb := hpre b
          set ua := wireVec3 pre a; set ub := wireVec3 pre b
          rcases hpa with hca | hma
          · simp only [isConst8, Bool.or_eq_true, beq_iff_eq] at hca
            rcases hca with h0 | h1
            · rw [h0, and8_const0 ub]; left; rfl
            · rw [h1, and8_const1 ub]; rcases hpb with hc | hm; exact Or.inl hc; exact Or.inr (Or.inl hm)
          · rcases hpb with hcb | hmb
            · simp only [isConst8, Bool.or_eq_true, beq_iff_eq] at hcb
              rcases hcb with h0 | h1
              · rw [h0, and8_eq_const0 ua]; left; rfl
              · rw [h1, and8_eq_const1 ua]; exact Or.inr (Or.inl hma)
            · by_cases hab : ua = ub
              · rw [hab, and8_self ub]; exact Or.inr (Or.inl hmb)
              · right; right; simp only [nextWords8, List.mem_append]
                exact Or.inr (mem_pairOutputs_of_ne hma hmb hab).1
        · simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [bitsOfFn3_or]
          change isConst8 (or8 (wireVec3 pre a) (wireVec3 pre b)) = true ∨ or8 (wireVec3 pre a) (wireVec3 pre b) ∈ ws ∨ or8 (wireVec3 pre a) (wireVec3 pre b) ∈ nextWords8 ws
          have hpa := hpre a; have hpb := hpre b
          set ua := wireVec3 pre a; set ub := wireVec3 pre b
          rcases hpa with hca | hma
          · simp only [isConst8, Bool.or_eq_true, beq_iff_eq] at hca
            rcases hca with h0 | h1
            · rw [h0, or8_const0 ub]; rcases hpb with hc | hm; exact Or.inl hc; exact Or.inr (Or.inl hm)
            · rw [h1, or8_const1 ub]; left; rfl
          · rcases hpb with hcb | hmb
            · simp only [isConst8, Bool.or_eq_true, beq_iff_eq] at hcb
              rcases hcb with h0 | h1
              · rw [h0, or8_eq_const0 ua]; exact Or.inr (Or.inl hma)
              · rw [h1, or8_eq_const1 ua]; left; rfl
            · by_cases hab : ua = ub
              · rw [hab, or8_self ub]; exact Or.inr (Or.inl hmb)
              · right; right; simp only [nextWords8, List.mem_append]
                exact Or.inr (mem_pairOutputs_of_ne hma hmb hab).2
        · simp only [List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
          rw [bitsOfFn3_not]
          change isConst8 (not8 (wireVec3 pre a)) = true ∨ not8 (wireVec3 pre a) ∈ ws ∨ not8 (wireVec3 pre a) ∈ nextWords8 ws
          rcases hpre a with hc | hm
          · simp only [isConst8, Bool.or_eq_true, beq_iff_eq] at hc
            rcases hc with h0 | h1 <;> [rw [h0]; rw [h1]] <;> (left; rfl)
          · right; right; simp only [nextWords8, List.mem_append, List.mem_map]; exact Or.inl ⟨_, hm, rfl⟩
      | cons c rest3 =>
        rw [hi] at hg_len; simp at hg_len

theorem wireVec3_append_gate_other (pre : List Gate) (g : Gate) (k : ℕ) (hne : k ≠ 3 + pre.length) :
    wireVec3 (pre ++ [g]) k = wireVec3 pre k := by
  unfold wireVec3
  apply bitsOfFn3_congr
  intro x
  have hlen : (pre.foldl (fun w g0 => w ++ [g0.op.eval (g0.inputs.map fun u => w.getD u false)])
      (List.ofFn x)).length = 3 + pre.length := by
    have := wires_length pre (List.ofFn x)
    simpa [Circuit.wires] using this
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, list_getD_append_right, hlen, hne, ite_false]
  split_ifs with hlt
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]

theorem canReach8_of_gates (pre post : List Gate) (ws : List B8) (t : B8)
    (hpre : ∀ k, isConst8 (wireVec3 pre k) = true ∨ wireVec3 pre k ∈ ws)
    (hpost : ∀ g ∈ post, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hout : ∃ k, wireVec3 (pre ++ post) k = t) :
    canReach8 post.length ws t = true := by
  induction post generalizing pre ws with
  | nil =>
    simp only [List.length_nil, List.append_nil, canReach8, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hout ⊢
    rcases hout with ⟨k, rfl⟩
    exact hpre k
  | cons g gs ih =>
    have hg := hpost g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, (g0.op = .and ∨ g0.op = .or ∨ g0.op = .not) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hpost g0 (List.mem_cons_of_mem _ h0)
    set y := wireVec3 (pre ++ [g]) (3 + pre.length)
    have hy := wireVec3_append_gate_step pre g ws hpre hg.1 hg.2
    set ws' := if isConst8 y || ws.contains y then ws else y :: ws
    have hpre' : ∀ k, isConst8 (wireVec3 (pre ++ [g]) k) = true ∨ wireVec3 (pre ++ [g]) k ∈ ws' := by
      intro k
      by_cases hk : k = 3 + pre.length
      · subst hk
        dsimp only [ws']
        split_ifs with hskip
        · simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hskip; exact hskip
        · exact Or.inr List.mem_cons_self
      · rw [wireVec3_append_gate_other pre g k hk]
        rcases hpre k with hc | hm
        · exact Or.inl hc
        · right; dsimp only [ws']; split_ifs; exact hm; exact List.mem_cons_of_mem _ hm
    have hout' : ∃ k, wireVec3 ((pre ++ [g]) ++ gs) k = t := by
      simpa [List.append_assoc] using hout
    have hrec := ih (pre ++ [g]) ws' hpre' hgs hout'
    simpa [List.length_cons] using canReach8_step hy hrec

theorem size_ge_of_not_canReach8 (s : ℕ) (f : (Fin 3 → Bool) → Bool)
    (hno : canReach8 s base8 (bitsOfFn3 f) = false) :
    ∀ t : ℕ, HasCircuitSize 3 f t → s + 1 ≤ t := by
  intro t ⟨C, hfan, hsz, hev⟩
  by_contra hlt
  have hle : C.gates.length ≤ s := by
    have : C.gates.length ≤ t := hsz
    omega
  have hpost : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have h1 := hfan g hg
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h1.1, h1.2⟩
  have hout : ∃ k, wireVec3 ([] ++ C.gates) k = bitsOfFn3 f := by
    refine ⟨C.output, ?_⟩
    unfold wireVec3
    apply bitsOfFn3_congr
    intro x
    simp only [List.nil_append]
    exact hev x
  have hreach := canReach8_of_gates [] C.gates base8 (bitsOfFn3 f)
    wireVec3_nil hpost hout
  have hup : ∀ d, canReach8 (C.gates.length + d) base8 (bitsOfFn3 f) = true := by
    intro d
    induction d with
    | zero => simpa using hreach
    | succ d ih => exact canReach8_succ _ _ _ ih
  have hs := hup (s - C.gates.length)
  rw [show C.gates.length + (s - C.gates.length) = s by omega] at hs
  rw [hno] at hs
  cases hs

end ExactN3

theorem f_2_eq : (fun x : Fin 3 → Bool => f_1 (insertBit ⟨3, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 4 → Bool => f_0 (insertBit ⟨3, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 3 f_2 t → 4 ≤ t :=
  size_ge_of_not_canReach8 3 f_2 (by decide +kernel)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 4 f_1 t → 5 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 3 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    4 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 5 f_0 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_1_eq]; exact lower_1)

theorem mainProof : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 3907578024 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 3907578024 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0) := by
  intro gates o hfit _ heval
  have hcs : HasCircuitSize 5 f_0 gates.length := by
    refine ⟨⟨gates, o⟩, ?_, le_refl _, ?_⟩
    · intro g hg
      have h1 := hfit g hg
      exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h1.1, h1.2⟩
    · intro x
      exact (heval x).trans (tableIndex5_eq x)
  have hge : 6 ≤ gates.length := lower_0 gates.length hcs
  have hwl : witness.gates.length = 6 := rfl
  exact ⟨witness.gates, witness.output, witnessMono, by omega, witnessEval⟩

end PEqualNP.Outside.L_meta_79528.Helpers

theorem PEqualNP.Outside.L_meta_79528 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j k : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get k).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j ∨ i = k ∨ j = k) → (∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = Nat.testBit 3907578024 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 5 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = Nat.testBit 3907578024 (∑ i : Fin 5, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_79528.Helpers.mainProof
