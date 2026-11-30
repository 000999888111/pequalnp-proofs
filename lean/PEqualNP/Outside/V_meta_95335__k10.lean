import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95335__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (22685573366897691036633644821112624415 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (1229787396424275231 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (287249695 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (5407 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (286332191 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (4447 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 6 → Bool) : Bool := (1229787396423488799 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 5 → Bool) : Bool := (286463263 : ℕ).testBit (tableIndex x)
def f_8 (x : Fin 4 → Bool) : Bool := (4895 : ℕ).testBit (tableIndex x)
def f_9 (x : Fin 5 → Bool) : Bool := (286332191 : ℕ).testBit (tableIndex x)
def f_10 (x : Fin 4 → Bool) : Bool := (4447 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [1, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.not, [15]⟩], 16⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 7 f_0 10 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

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


noncomputable section

abbrev Cont2 := Trie → Nat → Bool → Nat → Nat → Bool

def findBit (R : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun lo => lo)
    (fun i ih lo =>
      ih (Bool.rec lo (Nat.add lo (Nat.shiftLeft 1 i))
        (Nat.ble (Nat.shiftLeft 1 (Nat.add lo (Nat.shiftLeft 1 i))) R)))
    12 0

def stepRead2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F)
    (Nat.beq id (nat_lit 0))

def stepR2 (k : Cont2) (db : Trie) (id C F R : Nat) : Bool :=
  Bool.rec
    (Bool.rec false (k db id true C (setBit F (neg (findBit R))))
      (Nat.beq R (Nat.shiftLeft (nat_lit 1) (findBit R))))
    (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C (nat_lit 0)))
    (Nat.beq R (nat_lit 0))

def stepHint2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F))) (db.get x)

def tokenStep2 (k : Cont2) (x : Nat) : Cont2 := fun db id mode C F =>
  Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode

def stop2 : Cont2 := fun _ _ _ _ _ => false

def runWord2 (W M fuel w : Nat) (k : Cont2) : Cont2 :=
  Nat.rec (motive := fun _ => Nat → Cont2) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep2 (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def runW2 (e : Cont2) (W : Nat) (words : List Nat) : Cont2 :=
  List.rec (motive := fun _ => Cont2) e
    (fun w _ k => runWord2 W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def checkW2 (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW2 stop2 W words (loadF F fk .nil) 0 false 0 0

end

section Soundness

variable (a : Nat → Bool)

def HintInv2 (C F : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) → BitsFalse a F

def Good2 (Q : Prop) (k : Cont2) : Prop :=
  ∀ db id mode C F, db.All (MaskSat a) → (mode = true → HintInv2 a C F) →
    k db id mode C F = true → Q

theorem stop2_good (Q : Prop) : Good2 a Q stop2 := by
  intro _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop2])

theorem tokenStep2_good {Q : Prop} {k : Cont2} (hk : Good2 a Q k) (x : Nat) :
    Good2 a Q (tokenStep2 k x) := by
  intro db id mode C F hdb hinv h
  change Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x 0))
      (k db (Nat.succ x) false C F) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C hdb (fun _ hC => hC) h
    · rw [hi] at h
      exact hk db _ false C F hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    change Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F)))
      (db.get x) = true at h
    cases hg : db.get x with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some D =>
      rw [hg] at h
      have hD : MaskSat a D := Trie.All.get hdb hg
      change Bool.rec
        (Bool.rec false (k db id true C (setBit F (neg (findBit (Nat.xor D (Nat.land D F))))))
          (Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))))
        (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C 0))
        (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
      cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
      · rw [hU] at h
        cases hu : Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))
        · rw [hu] at h; exact absurd h (by simp)
        · rw [hu] at h
          refine hk db id true C _ hdb (fun _ hC => ?_) h
          have hF := hinv hC
          obtain ⟨w, hw, hwv⟩ := witness_U a hF hD
          rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | hl
          · exact hF l hl
          · rw [← hl, hw, litVal_neg, hwv]; rfl
      · rw [hU] at h
        have hCsat : MaskSat a C := by
          apply Classical.byContradiction
          intro hn
          have hC : ∀ y, bit C y = true → litVal a y = false := by
            intro y hy
            cases hv : litVal a y
            · rfl
            · exact absurd ⟨y, hy, hv⟩ hn
          obtain ⟨w, hw, _⟩ := witness_U a (hinv hC) hD
          rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
          exact absurd hw (by simp)
        cases hC0 : Nat.beq C 0
        · rw [hC0] at h
          exact hk _ _ false 0 0
            (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
        · obtain ⟨w, hw, _⟩ := hCsat
          rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
          exact absurd hw (by simp)

theorem runWord2_good {Q : Prop} (W M : Nat) {k : Cont2} (hk : Good2 a Q k) :
    ∀ fuel w, Good2 a Q (runWord2 W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good2 a Q (Bool.rec (tokenStep2 (runWord2 W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep2_good a (runWord2_good W M hk fuel _) _
    · exact hk

theorem runW2_good {Q : Prop} {e : Cont2} (he : Good2 a Q e) (W : Nat) :
    ∀ words : List Nat, Good2 a Q (runW2 e W words)
  | [] => he
  | w :: ws => by
    have h := runWord2_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW2_good he W ws) fuelW w
    exact h

end Soundness

theorem checkW2_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW2 F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW2_good a (stop2_good a False) W words _ _ false 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

def F_3 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_3) (List.range (2 ^ 4))

def c_Kw_3 : List Nat := [
0x1001600000057c0000000000ea000008be2e0015e000000000000000174008b4e90022c0000000000000000015d0022b8a80000000000003a00000229002280000000000000000c42a89e2639e252a485000001700000029890e60000000000000005722300000888a80000000000000a72122156d5a002205661f0000020c1c878a62948287400870002900086ca3205580008086a190015700000860000021785800000001fc005587e28955000001f400000a10021508d5416c00000001f00039400000a08505a00000000000000084e1254d5254459540000000000000000008461000000000000000000000000000000053c00000e427c000000000000000000020f000000000083800538005354c000000020d1ec0038e0c0000082c001ea0a38a09386080000081c000014b00206000000000081479810003814a000000014927800000df0000000000522038094700000000000000000000000000000000000518de80400374000020000078515ff001fe1dc0000000511fd370db274da001fc50d423645815c000000000000000d80000000000001fb7e80000000504457e54000000001f87ddf64fc007d4007d0004f8007cc007c8d71589c000000ec0026c000000000000000d67c400001f04f53c7bcd54ec554e9394e0440009a35137265ee4d87634d35001ed001ec7ac007a8001d400001e9151e800074001e7799e514de478cd2344d026052001e2785e077c000000000134001de774cf00000000ce771db000007680000000000004cc000000010d3200000334000000000000000000000000000000cc000cb000ca4c4000007300000000000000076400000001c80000000000000a0004c12f4b8c93201b03c1a008090140a0040306407,
0x1a5400618000000000000000000000000000000000000000000000000003d0000000000000000000000294a4c0000292000000000000000000640000000000000000000000088000fd00000000000000000000a441e002900028f00000000000018500184a3a8d00000000000000018c00000000000000000000000006260d8200181000000000000000a30ada2d80000fc00000a2a8900000a20000000000287a1800000005fc47002850017ea1283002820000007400a0400000000000000000a0046000000027f0000000000000fb184000027e00000000000027d000000000000000000009f0000000000000000002b0fa000000027b000000027a9e40000278002779d8009d57d00000000005f000000f921c000017b5e979000002ad78000009d000000000027300000002720000000000000869c400002709bc000026e1826d000009b0009ac002a8000026a0000000000001779a400000000026899c0017e66002650000000000001765d4000000000000000001780000000000009900000263000f83dcf65d000000000000000000002629840000000980003d5735ca5f979710025d9725b0025a9640000000960000000095e56954003d0f30025494c005c00000252000000000000000002510016f9424f5b8005b64e5b24d9324b92800924000000000248000000000000247002465ac009164490e420024190000000008fc008fa3d3c8f13c16a000ef5a4ee5a000000000000000000000000000000000000000000000000000008f0008ec000000059e3a000000c800000000000000000000008e5668e0000002c8dc000000000165000000000000000000000000059000002368d634000003b56358800000003b02b5843c3ae338ca318c000,
0x12f2fe0000000000464000006d1b2fd0000000092000001ac126fc000004c000006f800000001a84b6f400002fc00000001bc6ec4a000004600000000244901a4000008f0000000040094bb000006e800000001a03fbeefa000006e435be5176e0000000000000be000bdef6000000000000000002f5001b700000bd0babcdb66d516000000000000000bcaf10011500000002f0bbeeebb5b400114002ecbaeea000b9238b800000ba4b7ba1b3b9c8d002e60000000000b96e4b8c006c8006c4002d800b8913b8512b82dfb7add00111441b0000000010fb72db001af00000000006b800002da002d900000000b543ad8b5cb412400002d6b55ad6b1ab43400b50000010c6a8000008c2cda96a00069da6b4c0000000696d20000000000002d1000000000000000b4000b3d0b002ceb35a442accb2da3b2ac900000b22c7b18000010900000002c50000000000b1013b0ec200000002c16882400000002c0afc0000000af908000000000000000001a12c800af6bcaec00ae9a067cb10019e00000ae6b841c8b676b7000004180000000adab50000000000ad00000067acc00002b22c2b1000000d00000000ac19c0000066eaf19800ab800000004159aab40041000ab048228000000066400000000000000000aad03000000000000000002aaaa400000006600000000002a8a9c000000000000002a6002a500197a90000000000196002a300000002a2225950019400033a840000000000000000000000000000000064c000010200000a829f0010164800a79910002d6429d0029c0018f2bc000000000000000000029b000000018e000000018d40000000002b800a680000065000ff000006329962c0000000a603e0001762800a5cfe002966258861c00,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000351d40000000000000000000000000000000000000000000000000034fd3800000000000000000000000000000000000000000000000001d80000000000000000000000000d340000000d30000034b00000038274a9d731c1600000d2830d25d6754c600000314963105130c00d2000d1f46750000000000000d1450000000000000000000000000805744d0f42d0740000000033fcfb3d00000cf33bce800ce738cdc00cdb3500334000000000000000000004a5d3ccf32cc7300bc3a0e4381080000000cbc000032e0032dcb0000000000000000717492874527741cf49925cadce4932a48dcd0000000000001cc72dca30922485c9ca5c8305c7301c6031c50503700328089c4047274800dc9b25c900000323c8b21c80000031f06004084bf2f8bd0800602c000004fc7b1d000000000000000001c30031c0000000000c6c00000000000000000c68000000000000c6400003180000000000c5c000000000000c5800000000000000315000000000000000c5000000000000000313000000000000312c44000000000000c4000000000000000000c3c0000000000000030e0000000000000000030d000000000000000c330b000000030ac2708c1f06000700000007c10254000000025305001c2c13030000000302000000011f000000011e00000c0400000001391d0030000000bfd1c000000011b0000000000000001bdc100026000001b82e700000011a0000024c0000000104360004d00000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003570000000000000000000000000d5b55d5353000000000000000000000000000000000004b52c25d2b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003520000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x1000290d2a18000b4407a2f3841290c309000290d1a1e0042fc858e4174c148b0eb0de70803b5730e002bf870b386bd058650a27300200324c49091922001d49a123f388039310f71ec3d4b9800490cb6b415b004254e20bf5ce3842d91961ab88a515b098c3003b5730e000d7975376008619bb17ebc87185c23ac44468e2060095870076ae61c001af2e631c0105018e2fd7714c1ce4698788d4160c012b0e00ed5cc380035e5c50780201a2fcd60761401a1832f541e57c49b1300ed5cc380035e5bcea04f018c9da49d2310068c31c437631ce280d00ed5cc38005606bd3e1c601047d9784165ccb59632b3100003827338a008068bf16c9cc2d91961ab8d3895b098c3003b5730e000d7a79388008068bf1729e82e11d6222e0bc83004ac3803b5730e000d7a77376008068bf5de5ec7391a61e2e0bc03004ac3803b5730e000d7a7518e31d82014686d09a0b4067ed5da2188000ac8c3b213100013f9866406200017b23ec7cc40000de2fc00adf17e02c098a7098c30ea9d418a0016881e54c708dda8618ec10e31c53880308f98730ca5584000f0e62000adf17ecf99db386ae2a012b0e3a861862a95000b440f1883846ed42b08001e1d55987002b7c5fb3d674cdd9ab57108095870c552a0016881e30e70834a89612003c3aa930c4610f0015be2fd9e33966ccd199b576160016881e30c70834a88612003c3aa752a71063b0438c7154a98830e6180611f001e1ee82a6638a98003c93847095300078ec4d8d2a6000f158931954c001e1311630a98003c1620c595300077cc3d8aaa6000ef58731454c001dd30d626a98003b9618c495300076ec2d88aa6000ed58530f54c001d930961ca98003b0610c355300075cc1d862a6000eb18330a54c001d530564ad5c002b5608c91ab800362b7d91b5700028d68b1d6ae003142a662ea982700c60ac2ce1304644c416fb1e636b445e11f64cc258430760c003ddb57,
0x1108095870e9126c4c9723d1de96d2cb4525a0100180c3a67ec0003d285c789f14048e4bc002d12368a98803e0b20056f8076ae61d0aa194308798280061cc94d60a425c000132d102206c580996147011410827ac3c0003d27a6b4968005a20440d8b0086c281a8280462698680035a2901e9411900249792e25a3200010e8267480d18625074999331660620e28000e05e4ee00925e4b8968c831650cd48e4174c14010bf36e549561da00a0847586f3840208f9283107180a35737631d079d4000024380a535e76c049e13c077cef00021d0c0ed0015be098948a7098c305408404ac387489362676858854066148c90cb15a09d0585d0ca1443001a30c0b8630c003207da634b6948c49c8d33ae7ece981834e6942b0210720e01b841310000bb83627c508a013b6c03f800adf04416812306000b44358fe6168550ca1843c001a7b44636c40d70a43b40056f8832b48550f95843c001a7b1b35c2925d0fe012014ee9dc5549812f9db3b4aa07a1701fc5a920a4848e94928a3f47c0038f23f48e7ec04805182720e38c003207d1a2333f664c0071e624c598f3110103f8030320623f91a80000cc79888084228d00318e2c83f91a00000cc598880841e8cc0318c2c63f91980000cc498880841a7ec021fb2823602b85600051196c644860208f8db1b4000bc16e2e05da3da3201c05cb8a5e596110918bc59a001a12460780dd2035a27e8c00235069e02402a300005112371e2105088314027c8c40234e69a000a2246e3c508a013e2168c0030ad04e644c813007a3200030f630c44839e93d2acd23004006494e680e48a91121853560003a923e68cd20a124606f53d1781855a4100003a07911aa534342c1c05813701c05ce89273a049800752630d30a19fc01047cfe0db1b42706c80061c5e23d9ba000b4407a323846e90b308000290d4a15000b4407a313846e90ab08000290d3a19000b4407a303841290cb09,
0x10201188b834180aac7681603c708002d111e1f43307431858d839872f202c000a435a0f4a1b5400a8349b00823e311380952f421861a6b0a09b8428c24d417c010bf5ac994001786a8c6da334e698dec3627d2680208fa112a25402c14f0005e196c98180024028c139071c60000e3c0210592e012014608422622206001903e5991caa1001c780432142000c7e0043c634428865000c381e93c2804f9a104f03207c2786b6163b4b38893b40140983b01e708002d107c165828000108405230e0066ac7d800230c2d6880f076224b41da3840f82c83d3a40140300a026404b295a60a000d5cba01083c278041aa41cc18bb61826c090fc0dac386b9a430a705898005a24d0278d20060300984b6121d44c1571f64b8bc80007a6ad3e13500826811a8f080c342986650824183852066a001fb060000f4a213e284ac44f934000b4435883162151858240440cc290041904b58300007a5105213e2846b4690043f8294089810d4c289a8550243f036b0e00012d688692fec24278bd26c288450fb2f23489a00007a6ad3e44f25ca355e9f05188842630c05e13c0601304c001689bd338228090550084d8f688026a3489a12e094c24bc80007a6ad3e4b61f60b41484f178ad8bfb0e0000bc7dad10005e0d5a7c13cc59a5355b76670020033f8294089810d4c286a9073062ed860751360487e06d61c35cd2185382c4c0002f1f6201452d1094c242780c026868ce1790000f4d5a7c96d138971d33383480909b5927d5458fb100a4948a295fec40c384f17a7bc9d2961fa3a8379c205e0056f92e0ca25c590571022458507f096c243e04960e1ec343062f20001e9ac14a4f4eb1d63b80001e9792f20208f9d61889a44aa771865e47c0504ec3093a80217e43854af04f00001eb4b6aad618b37e71a9f4e9a0b0ba034301c6028d5c000a5686d80d792e4161743289701a1805905738c051ab8015be3992a8f214e131860a8,
0x13581b0528c52fa28424b0705e0056fb485067554108404ac3862a812fc4346e0c241e0581a05830e000b880800d0c6091ac0da4ac030470762501e85907cc14002d103c70800adf42a8650c21e0006b804006863048d65d1148308030150140401903107408c1403561aa7d1c0c30241409d8b1106bf0000265a21b0310b51be308c3b0b0000f4b89434fa6b47c0875d43e0df82961c61c0027d35a1b44fb550a00f08a89e004140bc0f817e135888005a20b41481218609895b0e30e0001e9712869f4d686c1840f08a89e0041413185d09ea5c7612d190d18938bf09ac44000265a20440d9fc0160b01580602a028080c261461c0003d2e250d3e9ad0d88449588c1c00744900004cb441a8280460e81903161a61c010502f65f0841f432c8ec5f80007a5c4a1a7d35a1b1088051840180a80a0200c81883a0460a04901d11881d8682c0567f00581b022c28002d10dc18cd994b0043085f98761e000521ad07a50d08a720d85bc4a80900a72c390ae130228511bd1586b900b090e23fc3a0660fa45c230b3400c1c138640e60cc1108e038430ff30600c054050100580acfe00b036045850005a219c2288b4640084a80823e5e45f98760a000521ad07a50d089764f01b0b91702dc4a80411f2584ac4b12a001d48bc1432ec9f08080823e4b095896254568cf13853a8d8d013c20259543afb42ead4f629a3b0c209803418011ced01603c7080e08e0440cc3986404e024029ca2424c55116660c0016884a1442284c18e2c80640f9365864b80300a1f80400a9f161261cbc80b000290d683d287165080c301047c4a97a10c30d378850a099c612660042fd6ca680005e1aa34c69cd203637d2ec9f4ad1743540085f81a30c0b8240770720e01b84131000188b440d8de4bb93005c1203b81c11c088198730c809d83188034619aab546a6d49a380823e4b0958962544d0d013c2028dccf1383204c00480539248194015,
0x10fa098010c44d87f00585f17ec1cc380007a1b13e97735ad30a184c2764d0bc82905ac380d8116141188b98716220c35b0b000b4447b0700800c058c809e7a0969e75645540003d0d89f4d6cb204c2c92180306c548db80823e5e4dd8c71bc750301161d61bce100201a2fc329c6028d5c00adf04c130408916141fc25b090f81258387b0d0c180003d14a13c279433520208f97937631c6f1d43ac7acf52b42ec6b4ab1bc610174858e4174c14e30146ae0056f82609820448b0a0fe12d8487c092c1c3d86860c0001e8a50da194020d11a033ceb0260a21942e90b004b4cdd1794fe9f9098ba60a2fc8b06016490c0180c0266247e8ea0de7081798726a0001e8a5356130be8a1092c1cbf10d1b8314c382f002b7d0782614e131860a8108095870e9126c4c4b00007a5c46f0d26acd44bc80b2620056fa0f26a3790aa194308780003d2e22904b23125e1c4c695411ec1c999982bcc094a2f7420c4c61103076250e11da3a4014098015be83d0aa194308786900306c4c40b0340b0268119775d03800e84061a110850f95e62781e04d6220016886c0c42d46fb0b30e0086a8bf12c0001e9711489f46f0005a21a8309111bcc28480465b0370c3b070005c4520711aa4086723125e7a4528116141684701c2187f5830d520e9c9722053082ed8615d23cc480310308e7681d80f3840f4e9005026164dc8015be83c6900306c7d9642795e283949afe6200016886708a22c4e30530e4c50aa194308780003d2e22913e86b12c0088a14c0c61b9878bf1183800e84061a0006292b02a028ed1d200a3e04b1790180416892c30e0001e9712864c4d414207603c00adf41e3e11202d61c870ac06b4360447d2f80b00580f1c20044446f0610d4c285f8b51be1883630b30e258bc80c0200001e971286284960025f4160c48fd1d41bce10bf21e378c11801480bc00adf41e20448b0a0fe12d8487c092c1c3d86860c61c00171,
0x10763480180b0ba0056f8076ae61c9aa154328610f04f0c00001ea7c09821c8987a1f80400a9bf0520486182b0581301701a30c0e41c037082620809791a400c0585d002b7c03b5726a8550ca1843cc380004f5a20ecc380007a9f00186037c1848889d30e06cfe00b614000d69432ee1c44fb180982480e8b70f20b80d1860720e01b841310404bc8280460e81903100c054050100580ac618120520b58713716006c08b0a1a400c0585d002b7c03b5730e4d50aa1943087827b0d0000f53e0a10760a01183a0640c4030150140401602b3f806c0889203a2310412a4fa1801500f3843784a8c31a400c1b05d0240a4169c50041303086a6141883630b10e1b5870bf61a0056f8076ae61c420005a21941da154328610f04f0000f43627d0de1bc05005026000520a13562100411f2f280c711131bc524d880007a5d9c03827101c42600823e5e4a69140c61b9878e336c0f026b111bc1d82401c07ec18010bf1161302286760a61c0003d0d85d84f86501047cbc8db1b42706c80007a5da3d84c00800c1b04c3e6110850f93680f026b1127a420be2ec0c61b98780216e1e47283503a101868bf0a40cc9805a0480701fb06000b443780a00a08400adf00ed5c32a154328610f04f30e0001e86c4fa5dc1d80919440052811614108caa2505ac38671022ba4798913333057981b1304c768e903b01e708000a400c438d58a10de3b8448fb07a0182380014801a18c12356cb0040261dc2247d83d3a40180a80a08e7680281007603ce100009eb441300007a1b0bb9ab286130198732601681201c07ec18c380007a1b0bb9ab28627c13046166374010c44c81d03305e0fa0985f89060e001688110361306900301613c2eb0a30e0001e86c4fa5dcd686500013d6882d0520482ab0e2383a0850446220001e9ad27e1740eae62ee248140230740c81880602a0280802c05630c0902905ac398680009eb44480461663743a066,
0x10e05d82ca321b2270001782ed1ec23a322966cc3186e61e2788a83c09ac441080a11611433b050040ecc98ac0d2c240e84061a2fc1a0c004c0881201c07ec180b094000b440782a0b202c818015be01dab81242a8650c21e38461c000a400e0f4030471120f40f9da00a1641500f3840016883e13e13c0604e0a0c1400adf00ed5cc381242a8650c21e000290040060b40ccd3a4300656c0b800ea4d81968590323b8b40ed2ce0010953407a010f31e53c8000a213a2851241d0063140e80f92e07a7480284e0000200330f0a00380ba3c1e23c07796942c0800a84c006003a934361c13c020d11a033c4b851000511874470981c00a80e02e9692716d576961638040067dc6a13a5744f963000ea4d51ac34e0721280411f0f23845b94635e3543b0480002918fb796fee1cbc071076064761622c20010920aa2e0e80c01534cb480003a8cb5a5b00330907fcee00068ade4bc82603207ce59c91820000471e41c4341181903e3b0b11613140180503d3a41641f30525c040028130b40918315411ec1cab84a6123941ab0d000b44420001486ac090091986503929c0e2634138ad00043988b1362ec7c04810012014098cc3283941ab0d19aaa51591c6224c952a27380c3c138ad0b4091830005a221000adf00ed5cc381042a8650c21e09e0480003d02a0d06017904c0586100a3b474802813002b7c03b5742a8650c21e02013cc386f0980001e808024300bc9423500a8078d200602c2e83402c078e100009eb44119870de1300003d35a04030add4da6f80d9fc0580ac618120a01bc2600602a028080331a400c0584f0bac28c380007a6b44f8230640c4618120a00e81182806ac34002d103c0581a0c02f211ced0050201bc261873843480180b09e1740003d35a0141980900a040662a007408c1403561a1c857098114288253090e23fc3a0660fa23d838270c81cc19822048c18030155307895709f07cc14002d1,
0x143c0a0002d102c0005217605a158198201ea0a81d8015be01dab9870248550ca1843c0100181d24a7359481517c940b680014890414804006074921232447300a8be2d8924000a447e0980200303a73c0a8d80ae1581982017c94cb78f70540ec00adf00ed5cc381242a8650c21e0002912282400800c0e9ce6540542b8560660805f16c4963d81503b002b7c03b5730e0490aa19430878000a4486078070170e0054e89273a0498007522860743800e02e3c47810413e0f982a5d2e0b281d00327e6887411c6226681102460c0056f8076ae61c092154328610f01802a0800604e07a040000a413e0583801501c05c7b8f61ea5ccd30040060302703d2823602b85634a0a81d8015be01dab9870248550ca1843c000520390201c0070171e23c077969208010018d019e25c2899913e6e42285902c078e11dc30ec140c0150401280582905ac38ae11b62020c35b0b0006b4bb07014203c0411f40c8897e8015be01dab81242a8650c21e294b94c20bb6180016884003a2dc1330d30e03c6a810000290bb0710500780b2f94240a81d9c2000b441a8284140208f8e101e354080015be01dab9870248550ca1843cc34000a42ec1c645026000b44360623625258583f0381203b18760c000520712de040002d10da21c898e261c1a4561af28c61d848001481c4b980f01047ca69140c61b9878e336c0f026b111aa1d82405908a19d828260440900e03f60c0402d03d2c00056f8076ae0490aa194308780e84061a0584a0005a203ce1187068000524cd0763e8dc00217e2310481a30c0b8630390700dc20988000025b0b87728c78bb8100200142714421837459846120c1d011ae0042fcdc0fa2c0068c302e0720e01b98838a1642286760a0584a03b1581a58481d080c34130220480056f8076ae0490aa194308780e03f60c0016880f38461c2d03d00029266b1f0680208f9512a0160a78340042fc45847000dddca178,
0x1632c6cbb8700640c04687a002b7c198e606407015029050098003196365dec786b625c78043100786acbaaaf4801dc500015be0cca98000540a4140260000e5239774fa1ad8883b002b7ced83325204415029050098000700120e80480505a0e81a0355320038f3196365dec786b624c8588008064b5c2f2b12d45143f0015be0cc508070540a4140260000e5239774fa1ad898313641e41903103207c9092025c018440420b606c00adf0662001180a0200a81482804c0038f177b1e1ad908082160e80306404ea786580000cc6d8800820e0d4030ff0e263c6480000cc64043122120d0030ae0e42202100000cc840431621608ce5023001c780410d05aa391181b5202d8c382f002b7c2e0b90440cc1502905009808800b1f65c3680b00800c0e940088425160220a62bcaa8070a466d0a0000300541000b05a000d683300800c0e80b086154d0a260382648321d024150cfa2002c000d683705a204090003520a83f81000069c1487c00e000d28280f6000001a304c24d8981100132812b01624044004c80484758881100131c1111a61e044004c303c095870110013000e11961a044004bf036461858110012e80b091614044004b802412d848110012dc081bc610044004b501e125838110012cc0386860c044004b10000246504232a831748870dac38649003d262ce9005290b703086a6145116a80217e6a8ba01a30c0b86305a07a0e41c0370826200e08e0446681d00301e0740c01504003010810002b7c03b570248550ca1843cc18002d102c61c16800148045021921960240282119440126ab8036045851d954e9716293e2b846d880ce204985679f945a4798900e02e0900f02904c2d43106c6160085f9b41f2068c302e18c1681e8390700dc20988078c00741a227e3f86a05403a2f49c8431a60a81d8015be01dab81242a8650c21e6220016881630e0b4000a427603c078015be01dab9870248550ca18,
0x1ac491c058040060745e0d605e1d4828a921c28c0805315e1785a07e00e0080681117e2e0430300387180a35703005561037002b7c1981b0160a81482804c0001b13a0260680995902c0018c9ab0360240282d0460d0188350760381c05b03639c0f0782241e84683003851d6d0a920a1d4021f806400c0b81d0be4404101229c6d4518101e63c8e204f0a00281080217e2e45582e1ac02c3f00714c0580411f3b86ec63a0f3a8b041781802a0801b1c6028d5c2e0220740340880006c4e9aa9af06e0195193231e3240480505a08c1aa9b06e0843c9b2154afcb7a0d5da9d162257000c65c338a0109f4bb8390d6c6d90b1648a0e0cb23a03207d1992e00c3f11a2a40000238f32162cc799131106e930ce899008110071725980009d140288920a10394809091f35b69ac9a2f03200c65c668f41101080480505a0d0188350140843c1120760085f8b40bc2bc29a5401c958b89a31e63c8910040060741b0442120009d1406321c1bd3830109f4bb839abad68170040060746b02f0ea4145490e146040298af0bc2d03f0070042fc8789d01047cee00d0226ec63a0f3a8208e30146ae0056f833148048150290500980c015040030271910000d89d3180160080681117e2d85505b0364402f99d2d610ce30146ae20800adf0662901710928002cf72be1340601000e02e73c0a9ce24a4900201d17a7c82a89b0240a81482804c0001b13a8b20bc0100d0222fc5b0aa0b606d708855785b8e30146ae29800adf0665640b02a0520a013000073149a9a4763402c9400d022620e30146ae0208f80b37631d079d4002b7c1981a3860a81482804c0001cb536b691d8cb1b05c0240282d0463980e0800200d05080706a028a98002520440071e632c6cd581a05e600c12e029061c00adf01a0c81982a0520a0130110000e5a9b5b48ec658d9770160f0188210740ec010bf0162a85581a30c0b81c83806e620e2800072d4dada47,
0x100641801823001140032b700608c0055400a17c0280c000d3001ade00608008000b100144e800048002428031e6b00432eb0f43f00582b0580183202702c03801a4f4848bc09811038020b72b910a6c03c03501e0240501800e0d00a02201a0900901001808c0e8006320001602b0320149092001605c030220282b839000000c648580728e01c1200062e000bb000018001a481c0bc0700600068e044a28110480018980d156034060006b60083b8020480018880f5b603c0800090601cd6807020002c280016800008000b06070868000200023f81117207008000b2e034d600d0200023e8020040785f81f0001b008004002020219060be440100553422185c0163f4b393daf402035d6827c5ec044060230001ac0f9c402606c0023f03a6640e823000d0c0d84c00206c0044703a14011014000c3c0d82d0160880010d0304b80582200082c0b81f0160010980500a02c0010f0140280580000e05010824001c7c0581d026000a180802e04c0024900600c0980028a0040411f00206c0c014016000bb02406c030007530267700f0002f2004e30010260013e00c01804c000360460e80f0000120882e022026001c781c0600700980071005853016026001c101210404809800700080af825026001c901145c0900980072004051810026001bf80f2ac03c098006fa01c3f007026001bd800140000098006f2034068130220003881e37604c0017503631c098002e6061078130005c40a1d4026000b780b028d5c0980056200400adf06602c15029050098001ae0262900d8120006ac059b515668ca7172016274878820241e8468300380681a80a0421e0890a602c1dcd583a01047cee1bb18e83cea05c0440080681117eb50ba99b0a404c0c0150400d8e30146ae2800000006c6bc0623100675c0e80c08634c6a0540004ef8f10648c0680319719a3d0440420120141683401470c188000720213e9770d6c6590906,
0x13600040101202000000078000090004870042140100c00162c0083502803c11001000c6c0019f00008c0034f0040680100b00e000830010a8008004530000100080800a018000002740091801b00e054118030040009f8060860180014100a2640300027a000b580000a0012380749401400241]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_5 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_5) (List.range (2 ^ 4))

def c_Kw_5 : List Nat := [
0x10016c0022f8b800000000000000000000fc8b4fb0000000000000003e800000f9000000000000000000000022c8ac000000000000000000016b0a40015d6a8a8008a628000001f03e89d690022689624000003e0005a05688e2200000000000000059d6600000886200021f0000087800874aa000000000000000000005941d2a4f78702886e1a86400860003d82785e1600034856140021300000000000021284400000003d4003d0238420f000000cc00000f3001640ca0e83400000000c4001ec008301682c480000000000000000020a2a209822078180000000816040000000000000000000000000000000000080c0080a0180163589610000000000000000000000000000007fc3d7f8007f47a00000001fc11dfb155600000000000001fa57c00000000000000000000f2001f90000000000579f8000007ddf600000574f1088a7570a656c00000003c1f5001f4001f300000001f2000000000000000000007c4ef7c1ef295ee0000000054569ed7b1eb3b800564007a9e956157290a3001e8000ed288ec3ac000000000000001560000000000555540000079c00799537940000000000005480000000000ea790001e4a100000001511e0e95400053c003a1e3789e100000000000014e0014d00000000a039c0000000780e61dc9f77c001d9de77453771db0000000000001da0000027800394e438ce2000e1001d9531d80c000000e01d4462749c001d7759d552c00000007514a0000074c00524000014800000000000000000000000df7482f0000051cde744001d00000000001d00000000000001cf73800518735144526c0000026000000000000000734000000008400374000000005400511433709a36c3c0300e00c040140a0040204009,
0x19e800000000000000000000000000000000000000000000000000000018c9e4000000000000000000000000000000000000000000000000ae78000009dc0000000000000004000000000000000000000000000018b00000000000000000000000b500000000000000000000000009d98a9d6740000000000000000001400000000009cc0000000000009c8800000000271000009c26f0000000000000000026e9b400000000003f0000000000000000000000000168000000000000000000000043836000000026c6258861d86000001fe6b0000000000000000026a000000000000000000000000000000000000000043585000009a5840000000000000000000000000000009a07e0000099c0099800001832d0000000060a650000043000000009900000000002630000000262000000000042d810000000000986600025f1265e0000060000000002cd7f0025d000000025c0025b000000000000000000005f90a00000000009680000059424000000000000000000a9089657d41d065f17b002580025795a5595000000000000000000000000017a0000000000002535e652000000000000000000000000041578000000000000000944005dc0000250001045d800000000024f00000000000000093a4d0024c92c009297500174926480000091d73001720000000000000000000000000000b240d020017100246404000000000000914b1160b02bcae0024490d709080090640000000016f8fc00000008fa3d000000000000000000008f0008ec00000005b8000000040000000000023a0000000000002398e0000007d0016d00000000ad00000000000000000000000002b00000000000002ac003fcfe8de36000003f435002358d2338ca318c000,
0x14bdb6b4400001b500000b4000000000012e0001900000060126d0000002d000004b4000000032c24b3c000000000000001b36c8170000032800000003242c078000012c000000012b1384d00000234000000023013000c8000000012a001b1b38000000000000b3400b32cb00000000000000000000001b00000000129b2ac900000000000000000000000000000022c0031ec8b1c00b188a00089001afb15ae000c6132c400000000c5b0c00002c2001ad00000b06c0002bfafabdaf000aeebaae6b80000000039adeb6ad488000c418dac00000ad128aceb26aeb1000000000000000ac00000127000006a9266a400abda849400001a7490c348da6abaad48800ab0c2aac00aa8871880000000000614840000000002a90000000000001a5002a8000000000069000a9da3002a6a96a4002a300000002a2000000000000000a86a030400001a23029f685a0000860029e000bf0012067d1f000004791d678000000000000000000029da70000011c000000029ba699da64000011b002980011a671192f838a5c0066d18668000000000000000000029600000000bd0000045c0045800665982140000115a546000000a500021041451970000065883a4c00a48000005f6540000000a440000000002900028f00000000000000044c000028e000000028da30000000000000a2c000000000000000002f00000194a28000005e00193002890028800287a1882000000011200000000000028500000000000028400283000000028200281000006491164590001100010f2ecba00000000b91740000000000000000000280000000004b00000000b82dc000000017000000002d84a00000000009fc0020400000009f85b00037000009f67c0027b63d8e63400,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000324c8c0000000000000000000000000000000000000000000000000322c8400000000000000000001cb0000000320000000000000000000d6000000000000000000000031f000000031e0031dc70000000008099729c97231b00000261c77193e35497001c51c8961c495350007131a0000070c000000000000c6494000000000000000000000000d14b18c5f16c5714c4c0000312c471000000c3f0ec3400c330bc2800c27080030700000000000000000000145c2c1b05c13031c13d4f13b7040000000c08000030100300bfc0000000000000006f1b8931b46c4e9394e0d31ac921a937bfafd000000000000136701bf6f8914d4d21a490345bd341bc1a1bb07c0f002fc044440eefb4d01cbeaf9be000002f7bdaf5bd000002f306c08069babc88f01c0602c0033d33bc6f0000000000000000001b9002ef0000000000bb800000000000000000bb4000000000000bb000002eb00000002ea0000000000002e9000000000000000ba0000000000000002e7000000000000000002e60000000000002e5b90000000000000b8c00000000000000000b88000000000000002e1000000000000000002e0000000000000000b7ede00000002ddb72dbb6ad9000ce0000010c2e23800000004cad8002d7b580000000002d5000000006700000001310000000000000006e130002d400000002d3000000000019800000cd0e86500000000420000014025b4800000640000000000000006dc4f000cc00000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000509415013f00000000000000000000000000000000000368d9360d70000000000000000000000000000000000000000000000000000000000000000000000c980000000000000000000000000000000000000000000000000000000000000000000003257300000000000000000000000000000000000000000000000000000]

noncomputable def c_K_5 : List Nat := unpack 10 c_Kw_5

def c_Sw_5 : List Nat := [
0x112e718e293d1a8258001ae560a99542ae554ab052a2700233c6087a098b60d80fc19a6e00632631a002bf870b386bd12083136bf0020070d634834afd001d49a123f37402d2ba564aa95129800490cb6b4166002254dd0cf5845787b8635c0af478966196b7c0632631a000d7975364004381b219eb24b10f9260b90258540f61057080c64c634001af2e6368008941b433cd40a41e80596d04b2be1ec20ae1018c98c680035e5c51180103e33c610ed1e40756c8890f25a832ae2018c98c680035e5bd0f893036bec4b9c131c0ecc61ba364368dd81f018c98c68005606bd3e1bc0064cd811c0602c017fafe31c000382733760040f8cf18898c7b8635c0af930966196b7c0632631a000d7a793740040f8cf25060c7c9305c8314c087b082b840632631a000d7a773640040f8cf24a9647a0165b43153207b082b840632631a000d7a751b43696b85162ec598ab14626c998c18e000ac8c6af531c0013f98c5e86380017b266bccc70000de33c012b619e19c0f21f196b7c9e8d412c001540425146e0d926d1b4b5cde1bb37406c9998d3189e96d800f0e638012b619ec458730b64c89020ae11a86304b27a000aa02118e3706c9362db001e1d5598d004ad867b1061ac2984326446105708964f40015404231a6e06526f5b8003c3aa93181951380256c33d87b0c612c1d833265c4001540423186e06526e5b8003c3aa74f46e86d2d73786ed3d18e31a6300d933001e1ee828a5dea28003c93706e14500078eb9976a8a000f1572aec514001e12e45d6a28003c15c6ba54500077eb897428a000ef570ae7514001dd2e05cca28003b95beb954500076cb797228a000ed56eae2514001d92dc5c2a28003b05b6b814500075cb696fa8a000eb16cadd514001d52d85f2c98002b55aebe193000362ad97bb2600028d542f064c0031428a5d4a289901b5b0b78dc2d75ecb8d5b2f25dcaa0471335f4b716dada5b2003ddb26,
0x1004ad80632631a8410a2134a6b600030e6466b05211a000261540110384684f2dd25a2a48d8e65bc0001e93d35a508002a80220708d0e55ba1382a91e1ceb80001ad1480f4a08db01250ca10db132000874133200ecc6050382c158230331c6ec000702f25840494328436c4ca7e3d2aa83d04c5b000467acd14ea48ab0050203f0669b80064cc2818e378145931b21b488d0f8000121c0529af2c0024eb1d53a85280010e860558012b605015914a1445094c003576466b8524c211c010f32003ca688a8aa1456b497195354e3ec332e53846e8078602405980d15700e238200a718e0d82103405a6e0012b6018c987b02107004c0b8032663c4d60b425cb7c2a08807e13d709612c00456e8005506dd7221042884d29a3021a5593c18b35e634003422f124dad871310010f38ec1423ac75000288cb63215700025d5408c02a24c4704020e960d887130e580b09211160d4c6ad8000d08bc4930e2ac1bb1560064ccab9560005e0b71702ed1ecc380b0344e49c0d211c1000034248c0f12014130c02c0d1784a2a88a906911ca940034248c0f01ba406b44fc6a004646c88048051a8000a2246e3c420a11062804f8c280d00c3f87e8800101686d8680940804793232000187b136304249e804642c800014448dc78a114027c42c6a0080b6050c810f1341684c80061ec618890712c82935a27098b60012b603e25ce298827a61c6a18612c61400071b66ac052a3044e88cc29864e461cc400055005c0983814ab746403e24c290c6ada0001c6d9ab06305c517aab362140c700119eaa40027d61cddebf07042203c899950000e81e446a94d0cef86e23477c0581a0da2483606b001d498c34c2867a0019333d055cab0a3144001871788f66c4002a805a8c8dc1b1422b6c000a4352840002a805a8c4dc1b1420b6c000a434e850002a805a8c0dc023428b70000a434a84c002a805a8bcdc023426b70000a434694c012b6,
0x12ae01c2f14a12606c670dc0a2c987e0cd3700040f8cf18414c248140064ccc09b21b488d0f8f2004ad84c05604e0616e833058b70190165b40c00ead90000f4838a500a079068490280200505d05c5a40ead9000aa01c9d00120147e8f61f4b88090473903f8c980603cb60001ab0ac0352023f51e74d16ad55cc020052893a21581cae200032d5401208e720c98065b01a07f08f03c000d59091f40207f00a03c2d81020f02cb685d0444360616e800356424528cb010028888ff44418d70283472034481341a288065adf000aa0a401208e7207f19300c0796c00035642c7b1122dc03403090268344e90fa0ccb94040fe014078879441ec0456e80035642c5094801a0189a8fe37e6f8de81e0006ac868fd0120140f14828c374c9168048b84170bb0ac0e571000392aa07e8003560247f00900a078a41c904a2e50a8235b80802520e056b680a05b4181356c8003560244f8fd01a3f87ea3646a00109517326001540111ec440392dd09c884408735c0000d58a4012434a40661f4448b7148010028c9a3b0acb94002a802411ce40fe01a018ea0655c4268e30d003cb60001ab984020839d0010029439d02d00917091247c520049450e4240220fa0ccb94002a802411ce401e1fab60001ab1480220ea0f3a8200c80050100293e800e3c0228b30f39000032ae25500b51a1942de558dc01208e168c80050100280f1934741596c0003573080420d38c00154039050300502e209a0c44202f00836ca12d90000f4a20a427c508d69c1382a58ed8851d0a7c3c2714e08593ba762d21957118d126bc4a60e64f89ed198cd370718012b628620c4e0611d609c0c2dd0660b16e03202cb681801d5b26040003d3582949e9c53905840003d2f2604019333901c52e0954cc1c0c098212899469a5b00233c938b258a1f40003d696d55ab3166fce2d3e9c14480a40f87e3781459300014ad0db01af286001540390acb8809047,
0x1004ad82b21042884d29ade0000f7a930e35c4fc5208300801c6f87408a270419c23740001ef5261cd086987e0c255c0380e4d4178ab0050201c40193308e250c08c012a0001e8054fa1c465988052414b11843061c0001784fa1c4b9894460434908a34e860130094312af0fb00055005c0983814ab746403e24c290c6ada0009f4389711808c0869211449cc8525f1a69d55d9f5000aa06602a1141e57112a0b24907698d5b20013e8712de254c402920c7fcc226812a000bc27d0e25d4238032661c4be09520c1c0828942f634cbd02910637c008cf19643c4d01302eb74d29081806042c92b062210701c10ee2141e8245c2b64002a813201c6d80256c0319305642085109a530920200505d05c24c0d9c8326018670dc02811cc680007a020838cd0064cc781ec3d67a8d315a10e000bc319700de6c006d1961bc9205331c0ecc61412804fc9f00b0341b44906c0d600c998d91b035c6b0002f1d49889436f29f0600041c01481b826046b70a102f1080c426ad90000f4a21ad280c444f8991140f01506405030074ae20de6381d98c2825009f93e38600c998d91b035c6b0cb302704a91a21f04bd72000550264038db004ad80632631a1590821442694c0003dea4c385232212600c998712f82548307020a250bd8d32f40a40a81200233c498863626041a88b5b06340003d288c38d694064427d3e8cb0083a43b88507a09170942140300140395c40001e94435a501910a11320a963a670c80a0600e90081481b826046b70a102f1080c426ad95c46340003d2886b4a03224fa1b44f8935689785400256c0319305604e8510ca530266cc002a8022b74c68001489f436cb903c010038df0b42643a04538a26c418291821e8262d800207c67aca406a38a48080140780193336436911a1f2d64c5730930363386e0140a2c98012b60ac09c0c2dd0660b16e03202cb681801d5b2260c080007a020838a508e6c03f061,
0x10100144008037c0000471e21a0dc3f9ab1de7749602606eb70c680007a6b4a18a12ee1c627885000aa01203d10a1dd7082304c0dc2900256c1590821442694c6e2dc0000f4d713f130145931bc0009f0d78930064ccc08e036436911a1f1b82600003d0100153e883000aa0419811963801b85225a2a48d89f38201c07093004ad80632631a1590821442694d6f00007a02002a7d148260400ab16e0240283a04a1703a8371060805b09d1780887b00119633c421811c00015407e004ad80632631a1590821442694c6680007a02002a7d14850c498032667e8d683f09eb84ad9f857e2d0972df2b421c098175ba634001782ec284368840064ccfe95b10e04c0badd3f837cf92b300233cd517e0fe4b01300256c0319305642085109a535b8634001784fa1c0bb0a4142d284180d00c4d4df9bd0000238f20c21a200068060743fc8894e23c154272e01582e03a83704c08d6e0ab16e2745e022056b68550b513201c338db1300001e90600a6b4a189f0fc7044188423424c6e22405234c4019300c6406587e0c255c0380e0bc558028100000f4040054fa5dc7000d1fe444a711e0aa139700ac1701d41b826046b70558b713a2f01102b5b42a85a89923424d8c86d000371120291a6200c980632032c3f0612ae01c0705e2ac0141d2a81f40001e80800a9f4bb9431084d4068ac1702ac5b8aa16a380420311d20241285c0ea0dc130df3fc24c07080326018c802016c2745e0221ec004658cf2528242f15600a0e81b0423700095b00c030c98c685644a09170a1a43c6d56fa18022b746680007a02002a7d2ee50c508fa55c4247983e192b68c68004fa6b45086b9643d8d29082c616495ad931a0013e9ad1421ae580e900233d6302a198b88d517e1ea1fc9600055008d6e18d0009f4380a435b23e5b0df004ad84c05604e0616e833058b70190165b40c00ead90000f4d70a51b80015402407a2143bae125a2a48d89f,
0x10064f48489401a018e531f00835434185028124550b5000020a271e284918a024327cc400289000801c350e853a0bc2f85824403c2881901c47cbb0b318a004678c20001c13eb78712508a02438fa20c058b00ae2bc57000490c391f54b05202c0d0b00ae77c0c8450d41444886901c20ce419300c168108620100282380506e0402304b078224008cf1820a4000704fadd9bc37e702e25c58082ee509a18850160685805715e2b8569df032144400070c20380027d6f0df8bb90c61c509a186b00a4209f0830082704d800288508a013e88e200581df0321d00581a2721449c1371a4003a930e6865043080d00c1f0c78442daa206e86811e0000471e642c64029090b40246f0dd50a0b82e80021c43190b2300611c238830000f42896003e0319318d120c680003d01211c020071d8284e28970a23a830943018c98c68d301c24c2d19000a0200501010a6044009008e0001e80810619c012b60ac8410a2134a601c418dc0000f4a11ae12000c999b21b488d0f8002f05d8d7885382260012b6018c98c685642085109a530000f4a114414820c3e10e010028068061204d0688ce01251439044000020830046330740f00d00c1f04816c21c344048370882e80f1b130234c0d85a3200140400a0742006680007a020a184700207c678c105224c3d04c5b0188108032666c86d22343e5900c2dd1b820cac00007a50e3d3436300780193308e2506009500233c0f07e0ea2181a88b5b0001540110387a00d83a004ad8063260ac8410a2134a6b74c68002f050e3d31814820c019331b23606b8d60360e8001782865d93e07e0766300f00119e1bc1c0210266cc002a8022b74c693c2764e8e018e000c60524b90d45dc3a87c31e110f401c022b74068061582e03408f0120141b83a04a1703a885000aa03f06f31c0ecc61412804fc9f1c30064cc6c8d81ae358c09c100e19c4c00256c1590821442694c6e0931063340003d,
0x1712e4ca113c06e1ac20058528914910530920500480504a1703405a08c12c108620100282e837086004678400001c13eb786fce05c3389716020bb94248e4f01c87c16445d232b11de0013eb7e2ee91c1c86b62e1a00200701c39cce90b188148cc8b224e0bc2f8582460013eb786fce18a113c0721b4201230b017c1780f080c70008cf0ba0dc0400a6360340331e63a340c28d5020010039360a24dc4880e11e0003827d6f0de9bf381704e19c4b8b71ce4c04177284d092301e50c5b4068060f85b0870d003c2e810ab508c6b85999e1d003c8a8e22fa4940400a0880dc0800119e30c24083080278449732ea5e00581a0d0618289ba01c0003827d6f0de9bf381704e19c4b8b71ce4c04177284d092324011e03c28a9717a0001d5548a0d344189f5324295b95d5028dc0680647a8f1460d000801c0718605e17c2c1220a61240a00900a51d45a015904315185a08c12c1086201e1442011809030c008cf0880200508306e040000704fade1bd37e702e09c3389716e3804177284d0923240aa956eb193c1120240281004a17077ab20402d8f81a8028124298c2000de1bd37e2ee4300286d08803c2011c2163106a10c2500100380e30c1446a8100880046785d0001c13eb86712e2dc7177218509a124648156c9e00310611c0281008c12c1e089000e25c597721800c3585d18c1f4cf8a00080f02e82e30a01c0701030c35007851080470858c42184a00027d70ce2dc7177284d0923240ab64f0019080da110078190be0bc2c12333e2803e8c600233c4483c0ba0b8c28d50081100400a12001c0806a0a2038298830001c13eb786fce05c1389716e4c04177284918a02430d003c2881901c45cb88b224e6712590a5720046788907817417185298398080940ec278000704fadf9c0b82716020bb94248c5012180327a110aea80470034031ca0d023c081cd570004678620422e8220000e0e05c10082ee50923243,
0x10a82201f84f5c26351780c396710010001424fed9b184f81c40c81a0040012480700e00800145030064010000760598902f64c074002b101819c0e800ea6008012b601c1580d81802c030001ac03a8401780035206d0a02f00069c0c21305e000d28164a60bc001a301803017b2631a000d780e00801c070e517a2a0a8aa0454b4d7195354c8b16a2e52aa691171315cc0095b01e0ac09c0c2dd0660b16e03202cb681801d5b203c2881903610c1d01f0002941780400e06c2183a01c39cce9670c6b80291991ea3888a8f305e17cb180256c0782b027030b741982c5b80c80b2da0600756c80014a0e40f80f0a20654d24a4386d16f11848e02c0d03703e6e833a0b098b605400256c0782b027030b741982c5b80c80b2da0600756c80014a9181d00f0a2064dca4f2385d4b38635c0460b98a8004ad80f05604e0616e833058b70190165b40c00ead90002952283701e1440c9b94929208b9711ea47cbb226082b84012b603c158138185ba0cc162dc0640596d03003ab64000a548607c0581a0dc144368920d81ac0d83a000294a180e016068370510da2483606b01c0f03d04c5b03c80ead91e80596d21259cb6d0b82c5b85900c2dd43a6d16f0f70c6b803d8415c25a832ae21f24c17216b262b98b00032661400f98e1266c86d22343e000529af03c024028250b81a02d046096084311cc4fe7c557a5a52a7640400a0ba0dc0800119e494be9151c403c2881901c1004f05303c214000704fadd9bc37a6f8df9c0b8270ce25c5b8e726020bb9420781f4d017718c0f0238050920200504406e10c008cf1861205e8000e09f5bc37a6fce05c4b8b0105dd23c5006e1003e9a02ee3181e04700a1240400a0880dc2180119e100078510320383e0000e09f5bc37a6fce05c3389716e4c0417728491c9e05316647d281ae08c0013eb892ee91c1b86d6401240200701c3945e8481861dccf0b318a554d22695960013eb81,
0x10000bd5404f07e2202a2e11941fcd59f331ab70000712e60780002f55005c0983814cb74db18a586578c6ae00001c4ba81b0064cce201b0423c4d60b425cb7c2a15f1100fc27ae10f2228150cc5c400017aa80560880eada31a09c0003768c068410800301f9928020064ccf79ee3da69c1f0c903c054460350343d8008cf1085841098d5b000017aa80560896d01d0000dda307004e5846380326682103a0640a001ca17693007cf40021e021c0981700233c7b01c022b74400180e80784101f03231c5380c0680b41b04237000017aa80560880eada31a0001bb462ee0849016600e55c0c00006ed819680c0120143911028c6480613d1dc6a48483e192b687808702605d6e949520811662795acb98e419300c0404205031c004678f60448441a88c31a41c0d80005eaa00901503ab60003466849f40fa5d042120388032665700e01103a2981c01302eb742a08807e13d7098d180254000a14fa1c40d98714428c4300119e210b0819000285bba7c0e00681d98c0de4f09d93a31c6ec0027c0e05dc0c80900a1c8881ce5049314c01b39064c0304327a3b8d49091e60f8648964220d48395934c4202c92b5b26344205031c0040c97f09033c7481a118054410455b05d0cd8760380456e80b00e5e4d19541f61997286a0a2244348020000bd5402b5b40c54994b03a0001bcb227e078fba4d33827d5d180312b3c54ade31a2102818e002064bf8480342300a88208ab60ba19b0ec07008add01601cbc9a32a83ec332e503a1a8288910d20086780006e2849f86a69c06c5396600e4805083405a31c1b04237000c9995c0380440e8a60e02941c01302eb743c88a0543317118d0000dc5093f4ec1c40c9fb35a0fc27ae131a210b080119e0005086a6421c00603b3181bc9e13b2746380603531a72d921610046ec0c8001424fed9b184f80684318700233c42161000285bb8702dc5c0bb00c0064cc108a607004c0badd,
0x10b64008a14b0621356c80b00e15c350511221a4011c83260180780c01cb880002f5500440e1190ec0280eadd31a0038f13f0107200d005326018078080260038f14027c010020180261e05f828072b88a78be07a0917080005eaa01381d014000a010e27c0240d00119eb013101938e2d1681655385356f9a71dc128100090e62048191d3c2154272e028ea35292a43c83e097ae402816c801143ae0c426ad902e0d8468340c03acdc02a0c80a05f8780080600d015024b60058070ae2bc570ad01004c0501d5c40f8642da31a0008714027c0244f82755a5642d8140b24a96c8753222680e1193bc05c1b08d068180751b8054190471a12082ec170090e62048191d3c0154272e004a2e4b919a3b409811adc040128589161c208815ada03a0280702f5c46340010e68691c0489f276068019334043e09781d35e62cdbae431a06c0f0210f22280b12903e001a189f728e28bb01730e584510a310c0d445ad831a0046780013e5d83607002c02c0386e0a21b44906c0d6008001430260a4038ad000c3aa580f0000bd5402407a2f8a800a5c20480a8610040756c00061c5040680005eaa00881c2321d96e81202a44c2280a03ab600054a27e0300207817e0a01cae229e2f81e8245c200017aa802405489880030b600e80a00050aa514027c0200785102c020000380140b00d00006e02006806486908b7a413280201380a0bc5580284301601c8110126c1440100403005c720e31c265cb81980180d0169b80000bd5401202a04d6c01d0000dda382c012014219cf5089394d94d2ca6d56f8de0401285882e1764114f0780500e57100005eaa0090155b0074058072044049b0510080600b9981c838c709970346e8010130000dc0482701601c37051204404360022e0002a794302e1b82880201601c2b8af15c2b4ca8040301d02289c1362080003768604c0002f55005c0983814ab746403e24c290c6ada0001c4b8821,
0x40193300800802807010004000001da0000016f002560008090005e4021240080180047d000ab0000060011ec0482100c000b880803c0180017300e06c030002ea0140b0050040200007000c4a4038060001b40401f00c0080049800e0d80398d000e540305900c634003780080d40218d000dd80001500007400342002234009b800a002e8807254b6402800b6801845ad800a002d9004024b600280095c0000002f5500100009e00a0b4009b800028402034008074004cc0021800080a000d800215703001000464002a44008006580100800c0005dc01132018000030013f22043980900a0945c972334770130235b8080250b122c3901102b5b40502d9002287601884d5b2b04c51b65c000467ac4304064e39c83260181fad102e6592200d01601c9c8512704dc6900206c2341a0601d86e0150640502fcf1ae20000bd5402407a2f8a80040100280eae131a0038f00c5607d05c8250fe3296e0753225100b99606c2341a0601426e01506411c684820bb1bc0240287310240c8e9e20aa139700200942c48b0e30440ad6d014]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW2_sound F_5 c_K_5 11 c_Sw_5 (by decide +kernel)
def F_8 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_8) (List.range (2 ^ 4))

def c_Kw_8 : List Nat := [
0x1000000021885e160000000000000003861526a1484c0000052000002640084a118400000000000000000083e0e380000000000000000000003f1b9458360c00051000000006d000981b20b00000000001ac001400013c6a0020a00000000000000051000000000004e00000000000009713496000000c80000209000000f869132080020700206000000f4000f04b002050003181203000df0020237800002018000000000254001a0677fdfe000000c000000dd000947f4007f000000000bc001980050c937edfa371f936df80000000142368000000000000000000000000000000000000000000000000014100000000007dc00001407d9f50000000000000000000000000000007d13f7cc657c9f100000000d97c0d80000035c00000007bdee7b5ec000000000000000001eb0000000000001ea000927a5e879de6000007953e0ed3d0013c4ec00000004e9e478c000000000000000d6001e2784000000000000001e0000003540000000000004e400000000000077dde4e1dd244d434cd234537000d04d8cf338000000000000001dc0000000000000640000076c00001da0000000000000002400076400000004d4634d0cd001d80000075dd6188007540023c00001d400000000000000000000000cc4cccb4c82574d312384a2342e329d24c0007448c4bd2e001d0001cf739cd4b400000007312c124c900000000000000022dcb000c80b42c0e82b001ca725c871c00000004ad2a00000000c70000000129000000000000000000000004800128000c6719c51840031400000000000000000000007100000127001260008a70c00000470000000000001c27040000000180000000000000701bf6f889494c430c1c020160040700c0f018040080e,
0x1000000000000000000000000000251000000000000000000000000000164000000000000000000000000000000000000000000000000000840000000000000000000000000001c80000000000000000000000001630000000000000000000000000000000000000000000000000007800000000000000000000000001100000000009400000000000000016200000000000000093e4e0000093400000000024c92c0000000000f4000000000000000000000000058400000000000000000000002901d000f30016028cf2288f10015f28400578009280092400000000000000000000000000092000000000024700000574000000000246000000000091400000000000000000000a000000002440000000033570000000090e42000001c40000241900000000000000000000023f00000000008f8f00000000000000000015b27c000023d000000000027800000000000000000000ef8f0000000000000000005680000000000008ec00000ee0000000000000000000009d59000ed274ec3acea09a3a8e55855d568e0000000000000000000023700000002360000000000555540000000000000008d400000003a4000023400000002333a0e78c80000000001535480000000000000000000000000005455053c0000000000e6396318c22f8b800000e40014e000000014d530000014b0022d0009c52a2c104000000000000000000022b0022a14c701bd49002298a22789800002250000000000000000000089223000000000000000000000022200000000e30000088400520000000000000000000000051c000000000220000000000000000000000000000000000000021f0000000000000000000038946878000000026c400021d0021c86e1a86400,
0x100000000000000006000000576907d0000000020000000a47c68c000001000000a600000000448372c8000029700000001a21ec0c000000000000000444560a0000000000000001a1680170000044000000000d80b000000000067d9e0029643c00000000000000000000000029500000000000019da5293000000019ca4a91002900000000000000000028f000002c40066c0066800439992c0000028e6628d65e8c0000000000000afa2e8a0019600000000000000000289a200043400656876500064d9200055a190c6450ba15901e80000000000ae63c000018ea100000283a098d632810018b000000010aa00000027f0000000000424000000062a7e088009f5896200061c791500000000000432b67c000000027b00000000000027a00000000009e400002781e27700000001869d80000000000000000000275002742b0009cc0000108614009c8772ac009c5842aa709be6e60d82001816017f41c000000000000000000000000000000001da6d9b17e4180041435411030017d409010017c0d100000003fd7b3f800000009ac009a97a5e5789a400001775d9752a4753f6680000099c0000000000fc000000000007e665d0000000099442990005cc00001725c40000263988000000000261002600017000000000000000097c00000000025e5bc000000000000974000000000000000001d0000000000000970fb2a0000000029d6e00000000fa000000016d000000000000000000000000000000000005b00000000000005ae5b968a69640000000002585a8f900000000003e000000005a40000000000f700000000f600257000005a000958009540000000000000000000000952533d4000000000073000a500000000000025259d6659400,
0x1000000000000000bbc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ee00000bb400000000000000000000000012448c00000000000000000000000000000000bb0000000000000002eb000000000000000000000000000000000000000000000000000241548aea222e90000021ee84852021885002e747d1e475b56d0006cc00002e66c8000000000000b941b000000000000000000000000502ae4b8ee2b86e06c400002dfb7add00000b72dbb6800b66d8b5c00b5ad5002d40000000000000000000017c84308c1300bf20d1c46d1a2f80000000b4c00002d2002d1b4000000000000000046208bd2f0bb2e881201191fd1845ecf6c1af0000000000002ceb36ccb2c5e1745c459aeb29ad2e5ac2e1ab16ec9002c8b1ec6456c54502ab12c3b0800002c1b02bfaf800002bd0680d06400af1aa0e44511000aecb7aeab9000000000000000001a9002b80000000000adc00000000000000000ad8000000000000ad400002b400000002b3000000000000000ac8000000000000002b1000000000000000ac0000000000000002af0000000000002aeab4000000000000ab000000000000000000aac000000000000002aa000000000000000002a9000000000000000aa2a700000002a6a96a4a8ea2000b600000168246a0000000069ea100000a80000000000014000000029fa78000005900000a740000000a7000000b5000000029b00000000000480000058698b40000004c00001a500000001132cc2300000a680000000a647e0003800000,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006f5bc6edba000000000000000000000000000000000006e5b86ddb600000000000000000000000000000000000000000000000000000000000000000002f4bcef200000000000000000000000000000000000000000000000000000000000000000002f1bc00000000000000000000000000000000000000000000000000000]

noncomputable def c_K_8 : List Nat := unpack 10 c_Kw_8

def c_Sw_8 : List Nat := [
0x110cb9c9011f10a210001ae560a99542ae554ab0529ea0062e0c406502ca854a89a16a6a0022f42ca002bf870b386bcd501e0546b80100c1744608b1af001d49a123f34201d1c9572ac5551b800490cb6b4143006474d50b85147b027822552a1cf514306eaa0022f42ca000d797533000c8e1a1170a449f8980b0ab4cc06407c045558045e8594001af2e6308019b41842e13f8d412802d51a9328038009aae008bd0b280035e5c4f80030102e1460d60d8049551983e00f808aab008bd0b280035e5bd0401a052b1c430832cc06cb21aa342308d5808008bd0b28005606bd3e1ac00c44c5f0bd5a4b45682cf2cc0003827335600c040b815c8fc27822552a211f14306eaa0022f42ca000d7a7935400c040b83369144c05855a4352183e022aac022f42ca000d7a7734200c040b82128e84a00b546671230e0026ab8022f42ca000d7a75184309500095c6b8970ae05bebd172166000ac8b2abf2cc0013f96457c5980017b226af4b30000de2e0002851702dc2d04d06eaa08f8851080153d0594b86a0d0a4b184a80d61ab3540a4899652c894552000f0e59800285170b796dad85e814008aab10a5904225100a9e82c966350685252a4001e1d55965000a145c2dd5b4b5d6aaf40a204d570844a20153d0592ca6a088a4e54a003c3aa92c805d0400050a2e16e2d95acb5169af454e0153d0592c86a088a4d54a003c3aa74a26a8612a03586ad289662ca59014913001e1ee825c570970003c93506a12e00078eabd5b25c000f15572b54b8001e12ad568970003c1558ac92e00077eaad58a5c000ef1552b04b8001dd2a955e970003b9550ab92e00076ea9d56a5c000ed5532ab4b8001d92a5554970003b0548aa52e00075ca8d5425c000eb1512a64b8001d52a1586bd0002b5540b097a000362a1560af400028d3d2b95e80031425c5669705b029542a9cd42a0580ab142abc56e9e8d4913588a95522a3544003ddaf4,
0x1146084ee965000a140405e036590418c11802fc5f1663920c40baa706003d5282f016a8c1702754400052b422f2168070441c25c46325e42404d571294be854d32af01a48402a7a38c47c2185a390000d59c901c1107085a2425c42f9673fc02d518602da828092aa00a9e8e311f0006ac029c801a4842185a2dc4a10785855a3e823a0b022aac02a7a38c47c001ab2165c40684328a1c84400e1c23d0b813b3f667d511fd0aaa8d0203654a8243eaa9088168fc80a542000d589f23e0342191f0e430c0071e61e020839703f46b40071e61e020848f402a0e166acc596b280071e010434708e11e82200a8380ba1702d800e3cc3c040052165140a8381c25150e8f4186b240071e61e0200290723e034b91712e047c1c1bf0880038f00865871c0712514a81c3daa608e1cd061a5556318b7a1353cab894a6142ca7d5780d0865c4b811f0706fc2205a43808cd4000356284e300e392720e39c600043a181bf01c3107c8461f017c7a9bf4a800188b1362ec7c87009276018899e80c82c0100575564ec2a010050a98f290c03a159539650005e0389761427dc02016542bd0b280050a2486d9f81b47dc003423552bd12815070384a28f401a10c3912422a0038f20a61e424041fa02a8a113a2644a0010953423e4b13414a0040303f91700e8b0a4a2b09099c0075247cd19a414248c0dea78843f457cf50165420014280810c4805111f1e2214508841e000038db35602950d9ea3e03c050a4f1e228802a7a0500402a13b54c4407998a1a8595518000e36cd583182e2868009734c80001d03c88d529a1a190040b015839054000a21428a111d0c045204234038191022f05d8ba001d498c34c286770031133b8240698d21a2001871788f680002a7a04686cd407a400a90000a43527fc02a7a046868d407a3fea90000a434e80c02a7a046864d4036406a94000a434a80802a7a046860d4036404a94000a43467b000285,
0x13fe80d011ec54e595001020005118731a1480f46597e04832c001446342901ec5330006cb205e5d220c608c017e2f8b300007a5e48101b2c88f5430ec1383ac7527c0062e03c1ab000c39a7b777051e83808605a408430022e257c001441480f49d1422fc0153d07b0d040824aa60fa1a4c088e000a14022f42ca724ffa034047b1548001480f4a097100a9e8d286d4e4189558360943fc4580050a0117a1653927fd01a023d8a94000a407a4fcaf8482ec3c80108c206000a20a407a4e8a114069a2180b086542003a930e634c898c8a52a20153d07b0d0a982a866000a14022f42ca724ffa034047b15180068cd34520f200e8a42906f0dc5200024861d52c7800226c33c9a8ce19a001969448c8210c889100c44c2f166330308f820812c00c040b8310098d60095e819400285284210e483102ea9c1800f54a0bc05aa305c09d51000ea4c398d3226332b8528861e425449867076138112a92880455584b03ea9800285012bd0a891f4001689480c3427241881754e0c007aa505e02d5182e04ea880075261cc699131914ad08420401083b9408de162a906583400e53ca71044669c400a651e0064790ef3283b4840dc2b24244a09d15a0f0380ae09e0895489f3344f81f01155600c5c191122018899981847c104096000a14e483102ea9c1800f54a0bc05aa305c09d5101a10c168d0800ea4c699131914ad083803c560544010c70580ac1c81e362000a230e6848f81e92900e394a897e45e404200740009218ca3e68cd49a60391e0008471061181207e00103c860981801923c4d08f0018003a931a632d09a7b4468cd29a935769a3c822807032544bf14d2f41003a0023a4124458fd05a2287d8012066000075247cd11a334a6a4d341b4511e200865834092188168331981d800144634d3dabb4d06e3c0f50651e43c05095f1e228851965000c3a570a5684ddc90a1b1e428c10965000295a147a0e247c430f2,
0x13b08354d2ac1580fc119a800a9e805225432060150f004aa8400285008bd0b29c93fe80d011ec212003a95698cac398d3220784ec8f803042800908165422e0840ed0340257a0dc0f20e8a8806226168cc0c23e08201e81f54c001428931f6228008340484fd0c8180543c00c9c906205d5383001ea941780b5460b813aa2001d498731a6440f09d8a521200c5c10b074018899981847c10418f13c0cc1681a012bd01e80050a2643b8630023f02414f016a8c0faa62a20850005a2421341baa80a004555851026ab83501255447c052254320601c8f004a72550933001d4ab4c6561cc699103c27a250018b82125640d02916c96004af41281e41d006226660611f04100f4002850ce725032050012ca5c978630688d307068e53c00a6b3004603f8800684c89f91f0148950c8180583c0129c95424d000752ad31958731a078504a70010842b01f8233500153d00050a0117a1653927fd01a023d80001d5698ca0f04f45b14847c1183f158004828ca000a14022f42ca7fd01a023d86a00293f29c9e805225432060158f004a72550800ea55a632b0e634c881e13f12200c8fa0017065048806226660611f04106487781a3529b004af40b42580028512a7241881754e0c007aa505e02d5182e04ea880030e634d09a70a527e35005225432060158f0392a849f88b2086001291622e1f800752ad2c398d3220784fda794e00e53ca7000490c691f24048555cc0003042800908165422e05689d0340257a03c0f20e8a88062261690c8863a23c0129981847c10403d03ea98002850763f4008183920c40baa706003d5282f016a8c17027544003a956961cc699103c89e2941b13f09868d538054f4001428045e8594e49ff406808f600013cd3c520d400431c1602b0720a80014461d11c43006226244860d727ea48b1a9b55a350c50f3220a8c6b0af0e2449550860380d55081d0f80153d1a30981d4c000050a0117a1c9,
0x1e3c42507b1207a5089e8250042343102d0663303b09f3344f81f0010462745683c06465c360300e02b82789e21600c5c079074018899981847c10403d0340257a00050a1341baa80a204d5703134203d5281754e0895494f016a8c0faa60d404955050022aac10a00242168178cb014894e4aa1432060430d01e009400752ad3195873186440f03a00120c238198490000e81e35269a504180012e8418470330920c0a20950761384b84b001d498c03c47d2da5ccbb97d30261b4635a0c40100c11a1883b02d0660901a0014e008c007526300f11f34669ad5da7b4a6a4d50a003008a01c0c8e6152534bd0400e80080608b1fa1207e0614de003a903c47cd19a53526a85001c82307e08cd40054f4001428045e8594e49ff406808f60006c22785202f0460fc6580050a0117a1653fe80d011ec3500146e14e4f402912a19030250430d01e0094e4aa1001d4ab4c6561cc618d02e00e390be0f11260ec271542a66150885855a1003a00115812c002852080895493f29e07d53021400168908165427241881754e0c007aa505e02d5182e04ea88d0a19030218060f0032003a930e630c681e14014a370038191c85f0788ed2103704e8ad0781c05704f2a854cc295c3362602c2ad008594200740025d05609e21600c5c079074018899981847c10403d3580257a000ea4c618d03c2808fa584b69732f8bc34f0e0d18d79040fc6000ca2e2f64100100c11a0b419824068003a93186340f0a023e69ed341b8ac002108560000755a63283c6c032cd502603c218040a00a60695d8095e8408002850287242683755014008aab0a204d5706a024aa8658002891958731a07a250d502603c218040a00a606804af4204001428143921341baa80a004555851026ab83501255432c84943032210e380c0525c12d1261f449c00008007c788389100e094228811782ec5d0021a05384889423e003a95698cac398d32207842400a74,
0x10883ec4509304ea881a02412a05d5380047c2949d9ad0320641c000492030060380005140c0180700001d84437e100004300520a435000ea60e01c06a00084c218440d4000878400861a8000070740bc65943032210b90b6018028492190302dc2805108022c022f42ca1341baa10740038f86a1641ac550615543503a8242fc0305b88b008bd0b284d06e4501d000e3e0f4280500580038fc470a214437000e3f52c200402900038fd4b480144011ca2280ac1c82a001c7ca04470a001d152c50a41bc0071f47c902a58400040308a08f15637c5a2ac0c61dc4c81355c76d3ca1734cabc008233422dca101654219c05aa307603d52897024aa8182694022c55201409c0895484b03ea984583158c1341b800e3e2941d05e010598d60095e8018899981847c1040002ec294d78310e46f95d25216c1400000821400c17008116050201022ea72c268372e20c52aa1e4c08909503a0a214c3a25b4420541c1462d40b8a181910871c060291e85a44491535a038220e11220000410a007c7828008116050201022ea4ac268372be0018c03d27e0e800285010050e4920144134428a1146085000250201501d0822cc06cb21bc3766e8dc9b200c44cdc1b736c6d42801e18e7708116506e003a930e6300f5b01430a21a0d10054f40a15300050a0117a1653927fc26a0206e001a6dbd1480940311323c3b08ea3c2389250d1b05e84c0bf00c590324819b349000c5c1902b4040d10784004080e0355420140a27a0f61a04582504c2802683754c5940030e07ad0db034d4fa1400885055680c001a709a048352aa3d8000d1837000a14e484d06eaa02881355c1e4001ac35c698d108b000a14e49ff404000d71ac34c6885207929e02d5181f54c0018c17868e698d107014a100041aa008bd0b2800aff670d782545a390b488901a988952562ce17d751b100403014825001c7884a0f624cac1e94027c5081889b080bad72800,
0x1214000bc380704e28bb06d0a056d45803170674a081b2c8208578d82364688c8bd2cc00196b21728d51c49770900080c12f1fe1281b2a52e257c0a0482ec1982aaa3114998fe19f5440001e9ad62e27c1a05838e3d8138e10d40341d02e432110430181e00301a050000020850511641ac550615543503a8242fc1440a08b02e14c4201809a0dc0032d62ac39a183d0b0209418d52cc06cb21bc3766e8dc9b200c44cdc1b736c6d42c24c52c0140a27a0f4375351cf11605c2993609a0dd521652040e00032d62ac39a183d286144031133c2781411e63260742b2a72744280802854c00cfb851148164d41651d80985c28047600196b0e6865e1a40a16fa9f42c19d28200c8f0b8000cb5ca27a0d45dc289aa04c020021651406b004af4000d0db01af02e4a40c0343420e00b800010429a105001c100708f42e01a800008214c3c1a02f196110a180c10871c35018014894e4aa10686841c000010429a103c02e01c060451022f05d83802e0008523e0100f052834004060478ab1be2d1560630ee26409aae00208c1c067016a8c1d80f54a25c092aa0601102702255212c0faa603222c3c84d06e0000410a47c0f05294202e0080c08f1569114720e168ab03187748e6707001355c0042203407803d5286c024aa84c05855a4c8288ef3242580baa71dc62c018081706306a8311bc2c5521ac012bd0280f604e3843500d0740b8000082148f81e0a52846bc3c91502a10d11a224ba7d94815c4ea765100a601c1003016d1b0658190a91cc01c0614c1ec09c7086a0fc0e0010183985dca517801a0e8170000104291f03c274509bf38871c5dd3e86b6905001c8342985e00084406801c060b91001fc1c0020303289880062a8f81e13a284d3da44520a2004221772583b8c587619827c8683e022aac018081706306a8311bc2c5521ac012bd04581909a0dc0031547c0f05293b0a0038201c13800008610a83009c00814,
0x1050a9810057556618ac01c21e5940280f0649e805225392a840003c6ab0911f3424fa04c2805e2cc00c5c0004fae01c138a0d45d83801201c100628470e67cccc88914a4f48500310e2e004860001091c038a0d45dc088030102e0cb86c024aa8870d901a0c44d0b535022c0b84d06e0001e23eb2229407a630520240032d01a0341d1450d41c8440510220000400932c0c81681a012bd06c0a61c40542185d0b816c3601255400c10a000b44845c18e2723dc2305101a0e80983107803d5288b02e6841c02f196110a180c10871c3501e10c060052250b07255084d06e0000430e022008180705127b8b614709e08954aec03248c9123214c3880a8430ba1702d82313c63c1e81f54c27c8683e022aac018214004845c18e2723dc2300d07404c1883c01ea940d0095e822c2683702e168178cb08850c0608438e029129c954202cd083803c2180c0580d41440000861cd50168020301243107605a0cc30a6e00211054800078509a6b576a957411a5743e0542185d0b816c3a038286030421c70d43e82382e03c2180c058000021870030260084007e00e0300992324402cd083803c2180c0580d41440000861cd51202460320085caed002078430180b0110548e602a10c2e85c0b648c910810701a828800010c39aa24648a04c0380c08a2045e0bb0700011f03c28602c228070188c0bda344e68d53b80203023c558df168ab03187713204d570010460e03380b5460ec07aa512e04955030088138112a909607d530190008f81e0a535a05c031133c4634b0a970943fc97aa53d6654b12990d2604ea16c28eaa4fa9f451e58d4e2104ec768b712855a00cfb8b80a04080802854c0742b2a704015d55848148164d40713481ac551d714c388bf0240ea351550050289e81a08b02e14c268371ee1180683a2d45180a8430ba1702d851128210e386a432110430181e0030b2800010c39a185800c44cf91e73267c4cc93a,
0x10520080c12e25a000a114027d13c1380203002c1602b0720a8170000790911f3434f806c0101825c4b47f0e31f0118070400520805986d04e1982aaa304606c62aab0c00240380c0a41bc372190940d95282f04402c0028500805409af42ca7246d84d1b40641b8010881040003c8488f9a1a7c88c0b8031131ae2bc38912554190581405289414ea144f08d8b78c655c0680981004a404728a51120743e04c20a4c55381c06aa857702d0700080c0c815026c7a85f0121982aaa3000a14022f42ca724ff84d4040dc001424f82904f94007291c9f38a2120a47a85f01c100628470e63a0838601362a0640020304ccc2009001090a13472800e52393e6ac09c838e80e611c139682965e4e68dd0f4a900486d1660801481c06aa84080252002300e87c098414652a705aaac00285008bd0b29c93fe135010370004313e0a413e0e52393f03606cb20831823005f8be2cc0013e17905a0188993c0a81905801a026bc1778380009f1bb93f714e01c11780521187c0e31fc7402503654a09cb414b2f27386e87a5480bc1100b000a14022f42ca724ff84d4040dc008440820b00380c1722003f8380120001e10c47cd0c521410460042204219e10416023000d0c1e1426c0088008440844d42082b044000a1343078501b0023004060670cd084004220410420001e142686501b013e0440080c039054000a113e28111c1080622634c690d10005d8ba1788f607c0d96410421c0491b2344645e9660009f0bb813032894e48130000f1aac2447cd080f08210e0240d9642364688c8bd2cc0780023e0792b93e019036590418c11802fcb301a0200a15301d0aca9c1005755607087965356064028154f4029508000788fa5727c2ec0780311312034c690d10f000c5c0500005d9c0382714ddc38178034b98fb8004f85d85087103222c0b83109a0dc0003c47c5d8528153c81a03d88b008bd0268370a87dc0901d0aca9c08810,
0x109a8081baaa2ca0001e0a40047a4861f7024040142a603a159538200aeaacb2800142d393e86a2ec004a48a82563c88008c00e030738a7058024c1801088608eb07e22e0e00f8060040001e35547c0281900f03206c0b2a10000f1aa8a50040a9200f91881c03487d5523a4750eb138098c815a056008100b30da6109a2ab020094808e514a4940e87c0985f4a816b38608c4900a0120042227b4700340380c1722003f838036001428045e8724ff84d4040dd5381c06aa841782e19e5940003c6aa504520062781500d00622604d79af25e20b41c000282dddc53807049f00100622635c320b04346c12c9c21ac2bc389125540680981004a4006481d0f8130be9502d6499538201661b4838e80e649c070401883e4a917f0d21f5549c53880b0048070181483786e4320042204144a001428045e87246d84d1b40dd5581c06a0bc0b0195425941683004e320e982e19a0080c01e04202c0d800078d549f14003e07c9c13b1362a03305554638c7f04a06ca94a917f0d21f55480108201c060520de1b90c844080024c4960340a88480780060a4ae80d1d29052109c04c0ad129c90140701aaa1170678af0a434e0fc458045e81341b9a805e03c0d8322ca0001e35588d13a254566c29f4180e714e0b004a6d0021080380c2ae558aa8cb08806c0003c6ab195b002e01e0c80c82f084338052252e61480380c1ce29c1600946260d67038036004221823aa72550800078d562313d03c0080c0ba230458d79ae0700001e23f0364ec9c1892c0681511df4fc3cc882a33c6634b091154a7b4ca962530aa40f8900f000c1495d01a3a4750eb1380981581c06aa845c19e2bc290d383f1160117a04d06e6a01782201603c1901b03c594200090000f1aac2447c0b13e9de0bc598003434faddcbc82b27aa10018b80340a40027a4e49d13b2786ee1b1c5319b12e01c11780540188991e23a470da1b30009e9392744ec9e0bc071,
0x459003554000000000d60040100098200c6a00300a0004f000154010000006aa0043a801000001a70030c200c00458008090018008a60044580109a0dc001ac0045f80c0050000080013a00601002af42ca000d78010060205c18726e004328165424386c80d0622685a9a81160500004d06e000528055d002400000286008018870122e0c39370021940b2a121c364068151342d4d408b02e06c0104d06e0001e0004a60000480061c0040704037a220920c300104c0028d2b67bc538110200a1530200aeaac389a400621c008d40122e0c31580320708789204402c17aa100a9e85906b01406c00285008bd0e49ff]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_8 : ¬ FormulaSat F_8 :=
  checkW2_sound F_8 c_K_8 11 c_Sw_8 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨4, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨2, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨5, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨5, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_8_eq : (fun x : Fin 4 → Bool => f_7 (insertBit ⟨3, by omega⟩ false x)) = f_8 := by
  funext x
  revert x
  decide +kernel
theorem f_10_eq : (fun x : Fin 4 → Bool => f_9 (insertBit ⟨2, by omega⟩ false x)) = f_10 := by
  funext x
  revert x
  decide +kernel
theorem f_7_eq : (fun x : Fin 5 → Bool => f_6 (insertBit ⟨5, by omega⟩ false x)) = f_7 := by
  funext x
  revert x
  decide +kernel
theorem f_9_eq : (fun x : Fin 5 → Bool => f_6 (insertBit ⟨5, by omega⟩ true x)) = f_9 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨6, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨6, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_3 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨4, by omega⟩ false
    ⟨(fun k : Fin 4 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_5 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨5, by omega⟩
    ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_8 : ∀ t : ℕ, HasCircuitSize 4 f_8 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_8 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_8
theorem lower_7 : ∀ t : ℕ, HasCircuitSize 5 f_7 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_7 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_8_eq]; exact lower_8)
theorem lower_10 : ∀ t : ℕ, HasCircuitSize 4 f_10 t → 5 ≤ t := lower_5
theorem lower_9 : ∀ t : ℕ, HasCircuitSize 5 f_9 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_9 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_10_eq]; exact lower_10)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 6 f_6 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_6 ⟨5, by omega⟩
    ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [f_7_eq]; intro t ht; have := lower_7 t ht; omega)
    (by rw [f_9_eq]; intro t ht; have := lower_9 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨6, by omega⟩
    ⟨(fun k : Fin 6 => (18 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (5 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (5 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_6_eq]; intro t ht; have := lower_6 t ht; omega)

end PEqualNP.Outside.V_meta_95335__k10.Helpers

theorem PEqualNP.Outside.V_meta_95335__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685573366897691036633644821112624415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685573366897691036633644821112624415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95335__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_95335__k10.Helpers.lower_0⟩
