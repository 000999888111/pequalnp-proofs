import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126400__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (1118317149610311680 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (960089088 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (14592 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (57 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (14796 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 3 → Bool) : Bool := (156 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [13, 14]⟩], 15⟩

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

theorem upperHalf : HasCircuitSize 6 f_0 10 :=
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

def F_3 : List (List Nat) := LinkN.enc2 3 5 (LinkN.rowFun 3 f_3) (List.range (2 ^ 3))

def c_Kw_3 : List Nat := [
0x1a3e8e000003b8a9c430f00000c398a000000d8263163335c00c370cc2c001c89da3589c2a8c52d2e003093b5f48ca8b4b50ca2800a26880000000000000008c5f38c308c1c00000008be87c1b05c1000000002a08c7c9698b9bea1800a15bdc0e2dc0a84c068325c517c50b4292c620003b1098b2825a14aa04008adf061dbcc00008aa298a2ffbf8007bdee89efd000007b5bb899ec00000525baa00c4894008912b61800bf2fb6e4c352167000003adeb421ea9fc00beaf9be000bdc0000000bd800000009f800000000022300000bd400000007a5b8000007a27d0000000166075070e80088800bd2f3bc800001b7615e71a800000002700000000798008844a0012a0000000000000004a40051c5a79528002f1002f000000418002580e518228827c9ee1f9e8000016508127165e4bbc00bb89541400000c2024580c4d65161e22c9418000590003540d6d83fbb5444110349800bb2792cd63496786d5623a800000006d21d872eb58584000009dc006cd8378e76002ea0000078800305e16ca7522ae9ba000352e7124a7298a52c869140000010249068581b19d1010f8006c0482901f17c570c02522400159af19c9b7807e400933000086e1a3a5df779dd3a0009ce199cae6000009c40050c00b9670001ae9bc0057c00001ad6b21860ae428e6e248b139d231f4009b66c605dc6017f289ab85c7c2fc710e4351ec005f97d3fd422207a2c000b8c004894139800002e26a9a9b8400b800085a6b50000000003966a6a000392df4fcd317adeb76dc69d7c3fa15579db1e4d221c009a5a63f52138c009a1a55ec008521376800849a42f8002be67b6c004807013c005751f2b800154471beda7655c4fa117600b0446e07013014080280c2f40101846,
0x1d3800000000034dd334bd280067800000fa13a5400000002bf00000d2477af8000034800000674000000094d9c5d4000019b00000000815d0b900000194000000013464000b8d1c000f45daf400000000e000000230a0f9000002dc000019a000000003c092bc66400000cf18d1946208d180000000660b600252945570000081ebb940005cdce13000002ba45d72d16b973416d1000338f82653817040d0c2cd09cc3347665d373dd36064003303b0ad1632c62114de001713297072c5b08556818b5001552b08093e4eae1ca00341d033fcfb3d001350024dade4ccf2b692e054573b726b57233a003393d844658f5810a027d341d49e9289000154ad0f49273880d9510d94450f31fcdd2ac6c4ccaa4c8f2325c7acd130ccf1001c6002b21d16f92000ac737cdb35ac19391eaf00202002aecd2ad8060091b33716acaae459119200243cc88f7fc8ecc4f01cd317faaa90aa990591aa240cc1126418f321535496e372a731d51a984ba94ef44400001fd184db00150001c4cbd6d000007f1fb0000000000cb8000013070c000000063b2d000002d23f8f800a9000000000001b53d100032c70aa30032b5388d8f4000032a00329ca0981098d7e8008f0004bf27000275b1c100000002a28ec005363a6300000000a8400c9aa08e400a7e9e7e72500000000000000000000c914c003230000000000c8800c8400c80520029d00000000000000000000a7015c7d6b000000031ec771c000000de9b7000000000a680000000000000610f36b1b7e000a6400c6b19a6000318320016a00297002388ddf7a5800364d87d8008d8008d63400000c6295c5c00c5b157d69400000a4d0e0031400000000000000043692c4c0000312c4400000001ac4162dbfa4690,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000394e4e0f00000000000000000392000000000000000000000000000000b5dd6000000000000000e4400e400000000000000000000000000007540000000000000038fe3800e34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e320e00000000000038b002d600000000000000056c00000000000000000b578a00389e2000000a15691e750912191d21484b50000006d3f2626897a5e400e1ed3472d2b47860038574e615e0780020db42cf980000000000384830e24f4000000000000000000002ab3acdb3383e0b81001a168380b2f7f001d20037edf4000037cdec00deb790037800000000000000000000dde5f19b76dd774dcd59dcb71dc25e9765c96f6fdbb6ddb36bda80000000000000013c2f13b384bb0682f0d0d167dd1969779660b0000000000001d0b2b69b253a73e0a38209b200000000002c7b1b6846ec5d9ec4962c30bac2152c12b45395f664e6560a5765611a05cd037f659541001f64d8f6200000d8760d7f5e00000d741400c0fd700020c120101e000003ec2d008ba0035b20b5ad6400d60000000000000d5c00000000000000000d5800000000000000355000000000000000003540000000000002c0d4c00000000035200000d47500034f,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000399b6798000000000000000000000000000000000000009a75e109980000000b600000000e5f9668c000000000000e540000000000000000000000000009966498c0000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x12de58c5b34b1943041bb4c052e65608009501d1e79775f6040089ec44a90c61a241de0152088d5b8d480060e566ab95b2b151ea4d5a2dd39e9040801128e598632fb22201d6e9a61a25407e800c1cacd58b8b04eb70038035b83f02517b34eaac0288d606044c7800c1cacd572b651ea4d5a38a6a4040f622548630d120ef00077959ab6526ad1c50296060100113a05c21c549770eed040013138ec0c551090018c96aada5a47f0ffb4a1522bd050040042e8682594b0003192d23f6d04050ec4624b085a890008114cabd920b085e2d1584950b88892505d1a706105e3041bb4c052e65608002ee52d080bc5a08412a0980d04145c2bf0c2090608376980a5ccac10005dca4b251782812a09809e4145c2bf1ec0f4b20b769a0a5ccac10005dca3b1001ed9505a5e53e75d6030b0d8b09082c31400a5ccac1000930bba2861803c032554161954f8004985d1142256160492bb736de969b636a6d2a7c0007443eb0c5e0a04a8459881282e8d386530c1820dda6029732b0400177446b085e0a04a83dd46905170afc6530b1820dda6029732b04001774428410834a59ab3165b82702e01ccb8353e001272c16bea7c0022b580d794f8002a695daea9f0001cd2a01b69295c168531582281bb4c2f25e005b461f2d05a883b46c841a52c3584b056000601e951a93256960032ba9f036d252baca6fadedbcb991260dda617864a02da30f953ed441d9f66960032ba456a42dc8201b69295dbf37c6f4de1bbb9969a02da30f9470d441da956960032ba4364ab010834a586b0960b2553e8e00300f4a80032bcd8682d61a0800652d45ab341000c9da83556820019234f6a8d040032269cd4da0800640afd5fb41000c7da6b516820018eb4c69ad040031a696d8dcc8004a2d29b13990005e5a4b617320004bb466b2e6400520682d3cc608100cd25a72bf68cd81a93416b8d5c5a0826a05487d00f4a8d91a634b6940033db99,
0x11726c4258513341647a9810001f83d00869c9a06f2d31789501031a0541780b8220626655f81b6920a5ccac128826c3b350128171a685f04ed3005b46046d2c0022809c48cb93f229a80c2802d20aa344c2f808aa8d3e92e3d00000300851aa48dbaf708acad1112e36e0000300851aa40daaa5012005b3ac46cc002f50083669a036af95f0bdc001b8890968c42a54d01f42d0bc4a875d6025d0889712da5a53e0011414d05a4157b87079ec68c405a1789501505e3b431c0b82269875d6025d08877cd284a36a0c4cc80b23ad1811b1a696b052e25b4b4a7c0063220a0b4a6a2840654091ab02e6c780033f5107e15e83215e5a41db4b016475a30760d2c783ea6854a0f9a820b5c20383b9870a03540063220a0b4a6a2840654091ab02e6fcd8d0000fc1e80403215e0300004e246141fa3f32eab84108a72661f03216a6342f06e8c54a80a80bac157e02da303b2d20c8578000fc1e86cb564e0178ed0c70ee61c2811d50e86d70b366960002710505a535019235605cde72ba49ac78520e311c22c3a03f028c796080020a0b4a6a0349a12c37ad96342d54f3246800005531a1784d4872540400c41db4b016d181134c582000273b6908f442809879d239eda4d99ad580200201ee4dc920e001838829282548093f1cf0200447d1073d29f8fe0074281e19a8e20c0014a900056040157828058d54e781002241cf4a7e3f801c018fa1f8180028c72a4218002b0200abc1438866a014638d166a648d4060240001582af574405aa0055503f5200db10c18071000560abd590ff63ac750f8b857e9840db491f6684bc90416ed34001742ec9112324a9a22659c804356ce49109e0004b16c2da2544a09104d6a60100103806844c3e09e0003d055000c64b556c0502544a24235200e00c7d2aa2ba36c721911a417439000560a355a2b6052a54b48d416cd2c3601b6929851b97852a000bb0992d85b8b928a996c0c5e254,
0x173202da304d038d45608001245d54514c0ea54170a360001dc0702d13c1f04a8b857e8085092616ed3405b4609a0711b351000248ba9fa5145303a950246c902282627a70cb625a0585e80480141a569c700a25842c0380341c754ea09603c3703d00804e9b0338a100c204b5ac20260b4b11982983e40925705e0900c017044d301e82b06c0f1a680b33a419a8b465821fc000771682ac738001245d4fd28a2981d4a81235c08d80380300c8d8d03990f0344638960ba2384580a0267c06e07a01009d168742161fc000772622ac73b3601a1900a01514ac681405603005c1134c57ecad3c0d746a46c5e2540c4490a60f90401f418ac1038135a8b4105a00016ccb124255450085325c8baad229ac780231e6482ad400021322089880099624af50085c0b48a69500eaa35142d92504899b00a5ae6880c8a92820b8198d01044c40028a5a4534a82254504a5959761521e4411315f200265892bd40216914d2a01d546a280984959200015221c4e8e6000139692d909849d8f2602ce010011a25f25257c0001903ac251a50e822c470e3634384030de464638ae8d62362144c88226200016ccb124a28042992e49296914d2a01d546a285b24151b3032c60c5608b66965e4fb1a146c4740002d51532c4caa5012005630463f2138e084525c7a03682c54a43d34000bd402146a906346345e809002b148d1e22ac52cce0494086b5a784525c6dc3682c5ee2e4d884b0a26682c8f542ed380586c6165a4190790005dc0700f00c46da32c14d0002f500851a535144cb3f85404904c0ea4957c8043ba7700012c254488943b8500b843ba801d6128d282769802da301b6920a45b34b732b04a19032044957c80e63c8384c80f31c5740060e05a41546a8a29a8a26595012448d7c3032c60c5609793ec6851b2f80eea007584a34a0002702d20aa354514d45132c91a032e4fc97c80d0e822c470e30c80500a8a554a1b4162f7,
0x13ce9f0e013d01200595b2a282c20741c34b40b0228b94d0058001752522610187529924428002010b143682c58cb1534000bd40206fb2b3ce700ad86d05846934000bd402002a8b1baca805b4609a0703fb510460301900001c0b571b4b0005d44c2030ea53248850772ea98400b68c1340e07f1d05b12d02c02c5e9a88230180c80000e5c60298401905c0cc6802d2828e89eb4b0005d4280982521d4a649100636d810124ae154331081e2030118440620eda58890961444034e0d013c0a814098afc05b4609a070aa351582000ba8984061d4a6491754135718124ae154060230880c41db4b09022d018890961444034e0d013c0a81409802c5c09557ed182681c2a80000702d13ad45608002ea1416ca030ea53248bb05120240091f6545a03a1a42f45b022aec0002d055a800042ec06ae333a419a881929e70d2d02c2320287612c216a256101305a0003a8292ea531702bd244142482ff008009c8810022bf80f0671863bce78855ac01c01a7e00c4645d82d1a41743904802a050320124ae11c0402705e0900c017044d301e82b06c0f1a680b68c18d5fac10001d414975298260912024024a1fc2e303e9218108c2b8024009190de1380d1680e85f82e34d016d18b98591ea85c022e31760b47309d69c000ba8982448049404b012b657601a2d01d09e19f732bb1708fe15e1145c9c34b40b16107f00023c508ab1ce0011214c208139021dcbd4da55e975516009703f45acb6491ac900e00d649391a25447e99030a0140e8c628e003072b15660b0edafe008869379dd0fe6b502000258489702bd5baa524884b59001c01ac841282163800c1c0b0eb9cf020044e7ac96d0b200060e058415651cf02004513afe55ebfd588b25768e4c58070060184096b352649aa8856a86cda2a9d3f07995f35063a28c9a90e1b215c1bb4c13448da129a37e4985bb4d0d80492b8ff1242fc6e8c5606280bcaca342dfc7d9a0,
0x12f402400b2b02c8e8740ab038b14763080005d4948984061d4a604d010b4d630124ae15422031076d2cb119829894c4484b0a2201a706809e0540a04c57e02da304d6a2b04000980ea5315e2d3802b14092570aa198840f1282700f38440620eda5a730d00540a04c57e0f41583657802da305c03e3ccc032923c1145cac52b68497b06d0584693401669ab040017525226101875298134042d31ba8e8092570aa198840f12828e822031076d2c4484b0a2201a706809e0540a04c57e02da3076308cf938b2d6a0b04001752522610187529813569b626df11c01ac5012005958162b68e8a0b0258a4c8e32e358ccd80017525226101875299245840170300784b10a3a43e0040420e0c680b33612210c0686300003816912210198092570aa1101883b11212c2888069c1a0278150281315f80c046d2da600b68cc21608002ea4a44c2030ea5324884c58c0500a8481167c4e90124ae11c1782403005c1103d0560d81e34d0c8034218916340599b07008402013b4c58c07026b5157eb04001752522610187529924426095610690b625a0583a03f80016802400b2b02cc0962b360005d4948984061d4a6491098b80282c60cea112400001c0b4799801182b40f85c02495c2380804e0bc1201802e089a603d0560d81e34d016d183180d51220c5801a09c02400816610b195fac10005d4948984061d4a6491012cd80f0961b80000702d0fc2f82084602495c2380804e0bc1201802e089a603d0560d81e34d016d183180d51220c5801a0deafd608002ea4a44c2030ea532488091bab180925708e0784b0dc17c1042a00804e0bc1201802e089a603d0560d81e34d016d18b98591ea0004180e05ab187f0263b06b0598ae69cb040017525226101875299244048df6100492b85538c1101883b696301432b40b25cc4484b0a2201a706809e0540a04c57e02da304d038551a8ac10005d44c2030ea53248bab7641356306d,
0x12360343201402a2958d028238afc2b01802e089a600b568681ccb465820003a94d1245d4b91263f81317e2a637004008a7f3fabf12288600e00c9f2a94d4cc80060e51aac15a9043acae413b0200e390c89401ca1cc00106560af0822b6052b5c052d73441954f819086244170331a003c0301600053512a91450b6494af618a3743eb0314024c450376983ed3e028238b040007529a9284cab45001e83f0ab56807026b513ce0080686402805452b1a0504715f89904a02013b4c016700871350bcb05a30d60caa7c8d82d0001d4a68922ea8089428d58c0101c0422441f0218002584a16a2d9254144f38e70fe42c020021320946b11b08e178bb00a026208f822d0e861cf38e613a0005a0000ea53449202250a356a2e05b2130282b45f23146e87d4f80a08e2c12560100109904a3588d8470bcd6d4107a1b80003a94d1244a146ad409812c934853ce0107309d0f4370001e7004264d11095f20946b0c51ba1f53e0282384ac32a9f236038079751e42580401b6920a5cc83028826c3b350128171a685f04ed30059c021c4d42f2c168c0003a94d51a24958ad9406a843e0430089800012c5b24a8941fe248144f3a9636a2d9a58fb6062804988a06ed30628dd0fa9f01411c5820003a94d998264e0009002cad9513d3801145caa13ce1b4162b44d0002f50085169f0e013d0120059591a08a2e550a7c0017a80428b36aad1189de40a071629d200003816af6224420330124ae1542203107622425851100d383404f02a050262bf58203011b4b016d191d0ec610000ba92913080c3a94c50c0240081615c2ccd62b450c3002c9730de1380d0b040622c240124ae1542203107622425851100d383404f02a050262c101a18d5fac601808da580b68c8e8763080005d4948984061d4a604d5ec0492b84701009cb11982983e5a882f0480600b8226980f415836078d35608002ea1d4a62bc12a8e8228b965c5b12d02c,
0x144aa29f9a8c7e85c96cadd450abd7c80742a3446393f402000832b0208ae4169da18e76965000c1ca31581055ee31ced2ca5680c01083e001839453f37f2a31fa1735ec7a8770fc0200449c9ce00e2186db5552c73d63003001839452b056aabc822b4020044f51071dc0140e86024037d04000c1ca295782c202a58daa965682d9a5b031405e58c1a163202da302202e0602b2f66983146e87d4f80a08e2c10001d4a689238023871aca552018180210c80500a8a56340a08e2bf0b01a41c84d6a206da4829732c08a209b0ecd404a05c0be09da61b00560d81e34d016700871350bcd19608000ea5344928d5ec04008a2365e89d231a800a8fcbd8df00e00d531c510c73c63ad700183946ab056aac95d2bc51e411548053246a55493e0000a95aaba05840d530100226e1531863765b8728070f0344029c51b673d6321400183946ab056aaf0823895ae01c3c0c71a41744700020cac15a90405ab180214110e1e40028a2584a8913ab556000478a10fc1e8190af00013969ad45ac48d5080742a805349a7556be045874252670a59563c46345e809002cac8d04525c6dc3682c5ee2e4d884b0a2669a726869eb5c01aa158c0e4f20591ea6057e329008be58f0e613a000f380e6100080e04d6a226416af601a1900a01514ac695f82501009c6b0060caa7c8d8c51ba1f53e0282381580c017044d3005ab4340e65a32c10001d4a68922eac09811cf00a5480060e51aac15aab9050410162f85f0b28001234518394514d2a132c4928d20aca47387f216010011760018c97012a250140259263fac7873a80156000962d45c04a89404d61001c0192128039439ac20261fc7381c09a0140eb0254222c3a2ca39e0198f2773305307cb510642bcf924a092670a59563c46345e809002cac8d04525c6dc3682c5ee2e4d884b0a26682c8f53020117c8c51ba1f53e34e4d0d3c001e700426432a9f01c0b5632f604a020138d6,
0x171aad17c80503a1c82e98f1fac657f0066529ac4781f0b8d3405b465f2a19cc08502495d8c1d641e9943d842276028098bb2743805d02d5f8e1800075bd40204c1755a81291432a0c80500a848582034218a257e0003a97525653c2889556aca4a88c26344700801139c73c029500f001c01aca00c70046800bd4020162b13b43f95a31900a6447215e228164b9b4e2a01e0038033800742eae327867dcc9434f808da5aca2ae2882180d0c6afc9d80a0262ec9d0e01740b40014cbd4020ba92b250890162b1126be58d0c218c5209800511a1c8005ea0100b1589dd568e3571ac51d8b8d5587a0fc03011b4b46c0718400250cbe416a7c630001459930001d6f50081305d56a04a2a04a97e00a032c209610b2a88d81180c34404d558020f41f9a5b1830e3c800075c64a28baad42a04a82804d404be4028720ba63c7e807006b288e0b032a010d50380681085088f03e1717f1c003a0184284802a0503201e0ce0492bb1805e0900c017044d301e82b06c0f1a680b68c18c0691b57eb0400075bd40204c1755a854095051516014390d22a03440002a058ad1589013803bca40100227390480511a5403c000c1c0b15a2b15227688191c634c08488043540e0211220f810c005ea010b50950515b246c001a2026bf17c849336d3c192ab5c20398100201a0204c8715161954f91b01e0300db490522d9ccaf600c18c7c0170301598d0a502a050262bf582d30a1a7c0504708190224a08da59c00001d4a6b180e0108f3800258a316cad42541458100a50259ca48f130e3c80028a408b4d6a202754134d12ab5c23c4001e7004688040990caa7c0702d2244200600029a895453f37e85d56ca2855c80d7e1ea1dc3f00801127201c430db1863bdaaa9639e768019f256c6b4020e640622d5a2f712c3c800032556b84071e70046880400c1c26800db490522d9a5b9958250c819020bea31459581321954f80f00c9540014d,
0x14b0828006320a07ed9238c27801c01a7e3aa750020021c00cce817601e0180014cbd4920b82240a0809001fd6140280993b1764e8700ba0018c82812b386114a79c32d8968162dc002cac005ea010a61800093485e8000e01bcdc16e06b0f6a2c238124ae0798c02f0480600b8226980f415836078d35608000eb8c9fa17412a12d582d111c38d8d2f6594ad00303004218d5f83e036d2414837698e65609434f840c8102369617c005ea010fd0ba09351a0c02800a026064481092562a980337036d2414837732510380040040e01a06b08e0600b822698285011010560d81e2c11361d9a80940b8d342f8000eb8c9fa1740964a8a88955160492b81e5b80198c02f0480600b82207a0ac1b03c69a02da30235c69f145ad051a0b568837698021a5ac10001d6f50087e85d57e2ab004a34042e101c0c806000c64a29fa175096141f9ae301404d4301905c0cd4007f5fe0144281d30e19c0925705e0900c0170440f415836078d3560a3a016d191b023018d2d8c2d006ed31a0832556009468080f4c28168000eb839453f42ea12c282b15b863d6e0005678395882730e08d7080e696c918c0043540640501312cb8d7e2d006ed31469871b80201c0340001d71928a7e85d425850562eb585023018448a4b4b648c60020020660003ae325145d4a804b254490931fa3fabf01180c22459da5b246300100102e0001d71928a2ea5402592a248498fd1ff5c62583d8dc0844ec050131764e8700ba0018c96a04b256a357e2d051aca800075bd40204c1755a8129688440aa03011831076d2c05b4604405c0c047698b04000751305d56a1515a04e58c807006b28e001d2ae1757c88414410d71a7c70ac28482d21881ec21025276028098bb2743805d0520001d6f50082eab511492b51a8d06ba360c60355fad102495d8c2d051a100000755145d5149462a05396c2e3020045719472cc3180288d0e473c03000bd4020162b1,
0x10001d6f50082a024d1b236076bd1a5b1820c675a881b692280820b769a0003aa8a2d85b8b81502e42651c01b6921b0c588a1265e11c0007ea5c0b92e11325da6c2ab5562bc0012c5144a9d5afc140c0c000755145b0b71729962657a2801ce0009612a250ee15004c02805469b52120afc058fb3ee4389a9af582d1800075c64250954842a24a0b9ab15aa7a0020190700d08990a14254d1627d602a807c86553eca9968020b011ce192e5460b134045172cbc808001200492b81e6300bc1201802e0881e82b06c0f0072d101e0181801b6920a5ccac1442c0026b511361d9a80940b8d3405837698d1946afc0be0003adea010fd0db86d3d06dc001b83650f55191a0da0b17a3284d002400b2b15ac9c005ea01000d47a7d00a1287131d03ae34ad33134e01c01af73aa750020190700d08990a24e6682884b3c271d82aa34fac0432a9f654cb40105808e404e19f93d01b41611a4d011804801656cb9500f9000240072d101e0180925703c0c18c02f0480600b82207a0ac1b03c69c06da4829732b0510b0009ad444d8766a02502e34d0160dda634651abf02f8000eb7a8043f400acbc020702fe0d08985014254cde000258ac1592d55ae1349528c406cb4470e3594aa4108640280546989e122afc348766a00e426b513b60100113b12003c2983806844c2804714254cde0580b8cb51d86e382138c68bd2020492b81e6300bc1201802e089a603d0560d81e34d5820003adea12a920b8173560134028db65c6a0c92f8252670a59564ec92d17b4f00ea98a90690ecd416300310cb5c108640280546989f3e2afc1c84d6a29f80cb010caa7d9504720270c078531200492b81e6300bc1201802e089a603d0560d81e34d5820003adea12a920b817356013546a9152a8099680a026c299200f00c000a65ea4905c1120503fc809003010080089d02e33c0d08990914254d80800c641416aad709a7fd950040042e868259,
0x13ac768148fe7189eca88c20200457f0c31de73c3c007006b28e005d0e41200288503a61c3382b06c0f1a680603c0492ba7b6300bc0c017044d316086809e0003adea7e8255463d45dcd4869819214c058c2991182b40485408c10432a9f654cb4010300b006da482906ee658180136e26c3b3501281702f9010560d81e34d0000394580808e0600b822698b04e1a561200003adea7e8255463d42a29ec059d368c1717708c15ad3431a7b03413804af408c104a22f057e000700092e2c0c0d06f012bd03709743a9ec31abf01674da3027698000700092e2fd57800b3a6d1813944082151a61735e02cc5734e000024b88df5e802c5c21f634c295fb4604e6dda60232869f193b4b0001d6f500846e010011c31220e01a06b0f84cc0000e13e29c10863036d2414b9901822849925046c158c06553e8dd3e0550880c41db4b3c212c2888069cc6407806634c284804703005c7c0d302a050262bf016bd1a302736ed3160b030001d6f50082e0c9c020021760641c0340d61f0998001e827cf8800c64a44282d85aa8058cb52386064853056301954fa374f878425851100d397c80f00c240698150281302381802e3e01f0210c6afc0db49052e64060550880c41dac160622849925046d2c05af443ad18139b76980003adea010a318534a10472185301000532f5170448141242d25b4b550120060a0100113b0e00e01a06b0f84cc000f413e29c00632518141692d85aaabd5aa035f28d86a945170afc8eaf94f824c451b76060003adea0105c04caf41a86b86e8c55e8b045b34b036d245010416ed34000755145b0b71702a2264b92f9272c6403803594018e008d0babe4005ea010ac55a02c46c1757cb195fc0186a9e316ed348e945170afd1c27c12622805b4604e6dda62360001d6f50082e05418193963201c01aca3800740305d5f22140f01802e3e0dbb4c0900492bb1811212c2888069c1a0278150281315fac1,
0x130e19c06864028054242bf0341bd698124aeb400402f04806da482906ee641829963001826b5103005c1134c07a0ac1b03c2d8c0c009b71361d9a80940b8d342fb4b5820003adea7e82555a8dd5ae2844781f0b8d34021aa65220d1b83806810800075bd42555a9755a853c28ad3500008e18b013a1fc000b42a8bfd8c0000eb8c8baae057a0a56ca90244140a220e0d20e42c01b6920a41bb4c732b040404702495c0f02f04851179af25e289c0014c1c183804bf47ecffa003d128ca355aab0532b2969800c1c02482a27020044dc81a0de024ae08c5521b84b9fd44e918d400547e5ec6f807006a992008639e31d6b8001c183804a8d560ae95e2b256a411072a90421900a0151a62783e2bf0d21d9a803909ad4516301630745cc9441aa1954fb2a4ac2403f20e3781602e15314240415836078d356087b0f414c00075bd4255469512e6135581234b4c741f1990621102a8c84560989eb4b00ea980e86958c00c108640280555faf73a80100c83806844c85301532230568090a81182086553eca9968020601600db490520ddccb030026dc4d8766a02502e05f2020000728b01011ce180f00c24009257604c6058aee0480600b8226980f415836078d35608000eb7a9fa0955185b0220662203a96495853ec600982627a5b12d02c1b4b700f831332b840730a25e2f4b11982983e40e04d6a2124ce14b2ac6c90013f5e8068270090a811820aca39ebc17f00510a074c38670560d81e34f64e0080793814c02006864028055772bf036d24148377320c00f01802e089a63030026dc4d8766a02502e34d0bed2d608000eb7a9fa09551853d813296040003a92c12aa30a7ab52eab516c85164e0005a1545900097fb180001d71929457a5d414ae05ba4882830a27c9ec03803001839482b5208758ed0292003f97a0c22a2344080111be8200060e5180b1589da052405781ce020044dcb3000e00c69000c1ca415a904,
0x169c1a0278150281315fac10001d6f50935605cd158001908ad2728a0001394c28b0a0b4970a014cecccf692f17a9a97a01a09c0242a0460826e1139071d40007060e012ad55ca8b3ac0a6300fe3ba968301206aa0140002a560abc160282f4025339a42f4000703703a801cea9d40080081c0340d6000070c84562186daf8214028098502124ada90d33865b1818013a2e655a06553e241a080f0aa0492b86607c08c22031076d2d8c0890961444034e0d013c0a814098b049499b69eb18018210c6afd1385346e0003adea126ac0b9ad545a1405500038c3f8050130320b8198d01044c40014cbd45c158248516890282d25aa4a4b61bc0b054ced80a0260656e25a29a4780491f29cb5d4c06553e0c04f32a2026f44f8d302a05032021036d2414837732c0c0089b0ecd404a05c0beafc0000e516020239c364803c0309002495d1686e12e5b0dbac96300bc1201802e089a603d0560d81e34d5820003adea7e82551622c2a65fc02002244278050130a0d48e1b2a1043d0dea8513e000a65ea2e0921120505aab5c26ab0244b61471285b8141a91c3122c058c8821e8000a65ea2e0921120505aaac0ff2d8760a456b8093b056c000e01b4d8d4c80724250072873000418822b05780a48e11e29a4a8c81a6020044618ef39e0240091f29c4717f00700689ce005d0e40144288d30e19c9c01e46e0003adea7a2f4c6d2b429e8b5432a000470c3fb015305614fa2d0e80343201402a1215f80001c551450da4cebfc0288503a61c3394401e0711d0263b00256b86e12eb4c092575a00200db490520ddcc83053201826b512d8c0c009b71361d9a80940b817c1782403005c1134c07a0ac1b03c69ab058c0000eb7a9fa09556ab24050131d87c06e07a2581fd8f1c31fc2bc000b415639cd59814140031928d5a8b815e85051648ca20440cc440752c92b0a7d1381304c56d9304603e0c4ccae101c5100781c4740144281d,
0x116cd2c8319d6a206da48a01aac0c00a3711424c820b769a02da30271f005c0c01e330b053c34c0001d6f514f26a3642b86c036d24608fb3eec0c00a3711424cbc29721c4d45180b68c09d3c34c0980500a84836eb055f8000eb7a8a7ab133041955a395762c83992100e1743919d6a206da48c11f67dd8180111424cbc29721c4d45180b68c09d3c34c100144258c045600d1393846e7000288511a66160b4e0001d6f514f562ad0db8d90ae1b19c8c13ec3146e89a0c03898e1f721c4d451a9b68629805b4604e9e1a6252296558d91ff3dc708d180900247ca7148260174370971840417d1472cc318e788527e01d0a2272708dc3c0d12a0b05a78000eb7a8a7ab156809ccc21940a79c0100840607162a473de368ea13c33e8b40780d0c6124cdb4f3305614f80545600d138c0380074030850900492b8550880c41db1811212c2888069c1a0278150281315f80c036d2414b995820c1353030026dc81902046d2c05837698d191605f0001d6f53f44f001c721910ba1c800106208ad15b1000528ad0ca053ce00804203038b15239ef1b47509e19f45a03c0686309266da79982b0a7c028852a47c001a2700c120600124ae15422031076c604484b0a2201a706809e0540a04c57e0300db49052e6560a2b606004db90320408da580b06ed31a322c0be0003adea7e8ac13500410e1e41900c000c2001008386b845a000c64fd1f99755b2b74942e00a080c038e43223482e872000418822b0568ad8149f000839901968034138d6ab660e4bc5e8090a8118209f01e4001760b6696b84071e70040205d8001c18c804bf47e65d56cadd250805168191068dc0501350cc60170331a00b400075bd4260baa24252660001c61fc934ef13c3a2e6432a9f4ce64d168da3a82402aa5a25266da7ab439e5b4430db6060053c19829894c1c91c2f45496300304218d1385346ed44092570cc0f8118440620eda5b1811212c28880,
0x10040e01a06b0f84cc538d3000038640eb01404c8c9092567a0e189002c11da080f0a6154092570cc0f8118440620eda5b1805e0900c0171f013c0a81409802da30270607389a8b857e084d534c5820003a9731ba41c771200200446f80720233c430db2f45481f02369602da30dd39eb18018531bc002f5973130ad5581ce0200449c9ce412000ee60e05840c80aa90a66302c05c69a1a43b350072135a8a3c102378005eb2e6ad5580951ba028098506a470c0b11965411c809bd13e34c0a8140c8000072d14740e426b5164803c2989002495c0f03004ec601782403005c1134c07a0ac1b03c69a02c6e88126a515a306357eb04000752e6fe0d52dd0a678c5bb4d36a2d9a59e42e8d386a8376988f11e80000e5cd5a0991ba8ac01a2746e790ba34e3805145c2bf00a4740e9873c62dda680b68c09da61aa00c3553c0dd0001d6f51350f8279a98023860000700f00c7dd3b156296949a79f646e745cc83e046084318dd0caa7c480550880c41db4b1a67842381802e3e13c34c02495c9ab1811212c2888069c1a0278150281315fac10001d6f50933540240091f29c7c4d19c245ead53706e12e4280528214e4cc3e00435470c1c0340d6424958aa648209260002997a804a4856a890282d25b0b696e2d525012cfb826532004370975f23f9590001903ac050130320b8198d01047200014cbd4025242af56a890282d25b0b696a9293ec1f04f353000720cc002386003190505b0b696aad72506dc0217f0681ac50a020004b16a92a5ae4a02599802495c2a80c036d2414b996060051b88a126494118440620eda59356300bc1201802e3e0278150281315f80b330d1813a78698b0400075bd45c86e8124ae6b89ab181fe2485f8dd18a5a46a0b66961b00db4914074d1b88a1269e0820b769ab0400075bd45c84c9980a0d484a8b857e70cb6305630560cfb9928c5d1a70574ce038079381b47511c25e53eb48ac8d4,
0x14b8a7c0022329a96d2da9f000884a6a796dca7c0007444652d3c36d53e0011094b4ecdad4f8000e8884a499d33ad44004001323e47cb510002566c84d09ad440009580294d29b5100024e6cc014d4af9a80007fc2652bb486a00004acd70ec1d9a800012affd2a2bd6a000049cd77fe949a3b4f000ff44c99c338d3c000959a8ff11ca5269e0026a09333666da78007f824cba17469c001fd899334669a700012b349fd080100d38004d21265ccb9b4e000fe8498b8170afc003f9132190322bf000fe04acd00981315f8009a024c3186357e001fc09316e2dda68007ec2641e03c69a0004accf0b8171a680012afdd1c2bc69a00049ccf7ee0dc1bb4c000fd04c822044d300009599a09c13b4c000255fa8f81f0d30003f51273345b0b6696001f9899332665a580012afca6503b076d2c004ca12608c11b4b000fc84994c298b04004d860a8dd1cac1000c126ca2c53cb04004d66068514eac1000c0a6b9f7646b04004d460252ca5ac1000c026a9f163eb04004d25fe14428ac1000bfa699e8536b04004d05fa0500a2c1000bf26883606cb04004ce5f67854d2c1000bea6781702eb04004cc5f2438872c1000be2668c518ab04004ca5ee0c418ac1000bda659d73aeb00002224408791222844c06c0db490005c8bb16e2e05a8b61740240492b8002a0520a314c2945380580b68c0004c0921282f05e2540001b8380743540492b84863022425851100d383404f02a050262bf5820003aab52a024ca90124ae1540601b6920a5cc8dd1584d44509324a08c22031076d2c2431805e0900c0171f013c0a81409802c5c2bf68c09da62c10001d55abf97ea34cdb95912a518ba34e0ae4985bb4d036d24501451582281bb4c1208793c81626a0003aab5c64fe02384701009c0db49052e64a28ac26a26c3b35043c9e4092570900540a0646300bc1201802e089a603d0560d81e34d016d1831abf5820003aab57f026048004,
0x10001d40c0121baa741489b4a82b09a85f1f02511c0440001d44a8150ba1c8029870ce01c018de20233c9a8fa3802344289003c02d6800808e0901e82b3c21718c02f030438138bc052054000752ea110e008d1201ec210441085788a0591705089a0492e879c0102d02c4d40404701a2dc698000ea5d4498155120288c99e506acd922c202653d6280c03880c068b70925d07300400470c0b17e1e607c1b9e105619c88985020044678df39e3e802a9538023422085364558f899b3182049a89018002d680290101a02781506c18d8c0890967a0b9800140b840702d08e530000752ea24c280d3008008e181626a21c3c832018b840702d08e530000752ea24c2804b14004008a263fe4fc619300ba01c808cf00a8ac018de26a240e78fa55a0003a82c56cae080044020044679472cc31802a2b0063789a8c00967a0b99c003c73c7d08d12021405855018530221d70460902781506c18d8c02f0304385b0bc0523e0000752eafd4239b701e3e8468902b22543214633415c930121ba280450ac2080f04982202c4d4000751320a4090dd140228561352080f04982208e0b4148000eaad4480944702f0a92560243754ea7a1584d42f8d31200b4148000eaad44c0471782e177a381280486ea9d0c89e8561350be34c23a9e0001d55ae32052a80e18160fe0001480201a02c1203d0567842e02f0304381380e2a8b080994f1024d51d31803894c5e1525a0190040d308e0003aab5c645d54f0163ceca5698000eaad4961755a8b644a94f0a20a414b995820004c17753ab35cc80049a5dd4dacc73200125977534b2dcc8004925dcd01a07320012597533e67dcc8004925d4e89d173200124973530dd94f8004521d0a8a5e4bca7c002272a219432a9f000894a8a976eaa7c002232a2a2dba29f000884a8a8a6e4a7c002270e853cac15853e0011294f50cdc54f80044653d4137053e0011094f4ba9754f80029a1d112a5c,
0x123e5380060e56b7a8049d6200369599da052a40239aa07e2901505e120a58239d70460d8319f13360845b80f46e9a81c8732807841b85847e5ec0d06f0122b8599ba4889a4938b80200446fa080dc25d780d520e3b80281d0a61809003e2984385b02b030000ba0932e63800482c20221405a5e5d0b9ce61e82e62c41f8360c66a81d03514003c298d910a4385b02b030000ba0932e602480a8b57a77546afa520538a6090016978c18b5428948349923500147814003a14c3012007c5307486246e9a81c8b119a6a82d8401405a81482116e008411931200d8318180005d04997301240545abd3baa357d29029c5316a0851d81fd500d30a60018400238612c6a82b288214eb82310464d350390005d049973202a2d5e9dd51aa40a714c5a81404800b4bc584749b42306a8670d814062d1b8180005d17be329b0538a62e110a214eb82306c4385b02b06421c0200272070c5000f2d41d0b40900c6000ba093c1c404eea9029c53028128096489010d3036a2d4501561619505800c645d12622814002d2f09217e5c0588cd0806a82d09c0300017bafd5f0538a62d85a48a44280a026678e800400470c42b2401e003071013ba140941224048004838f386028099764b003c0060e20277428202400494428dc12c0280981905c0cc680003261f85f0005638c946ad40a04a4258000fc2f84e8b00883608c0b221a5c95080e138168769960520081a9151461002d9aa0ea48c0da824ba055431580300017bafd602be15aab1c640255eab351ac117d29029e11c020e613a6b502000168c20011c30018c96a2e05b2b7491050250110f388314410c002b52580256a2d90a20a4838ee240040088df00e4052d0015685b4430db2f40741f1cf3b400d1385351a738108b70604a4ba01253a088818290be408a60002e824dfa02b606005468ac0005d049bf42e20a56181800087c0a8121baa74818ac26a4948114c1780a40a844,
0x10721cc7280503a1807100700689c238012ac1b84b83e298434b91f133612c1482116e0080780606a4542005b06c18cd502a14606d4125d02aa18ac01835000049af82e6ac6f5009058401469352b823111aa72020243781a4f689d0493900a900300fc10c1e09f000c1cabd5a8e00120b0800da56440c23a374d40e48c0d8088434b91f1336a844e05a3ae08c769962464d41480210464c2005b06c18c0da824ba055431580302c83992100e00caa12717089c598ae0120043781a08e0845b9cf5fc0140e987270000499735637a80482c200368a786f5a84a159956374910d3a0d000adef510405237d490ff2a8160338f606e784000932e653c37afb26a374b08621888cc672374d40e4398e500a18071007006a980e82116e34c4402a1ac0e8d51563ae08c9a95444e018a90360c67a0b98010300f8a6000126be0b9ab1bd40241610051a538d401b61a4b42d01552e9780c00b1240801ea731ecc389b0005ee530a72b25f61bcab01a0de024570b31201b84b8a407e6a81505e0300017eaff5f038004a8d29a5480d94a25a1680aa974bc1940589217e3fc101d70466a8a901800024d7c1735624101610051a5397d14c2a8014398e50729a91b8dd2001d46218919818071007006a980e8530422dc698880543581d03e29800049af82e6ac48202c200a34a72fa2981c4a90731ca01c01a2754c34c1ca6a46e3744402a1ac4003a8c4074624661e106e160d50a01207a0b98b315c0240086f03411c108b739ebf8370970300140e98700c00049af82e6ac6f50090584014694e5664d52f01b4683380a8180166d03100029c53038946448521132206083752f01b3e8a4c0ab1632e060059832c02d50a2520d20004997329c53038946448aec6981b2944b42d015622ae0f41734bc0603280b1242fc7f8203ae08c0009329ca48a606f1406a8e62740541780c0005febe146a9229a2409514d23c6407e95a5e889c04801,
0x11265cef51930207a8839e9000779451d68be5584b0f234404c0000e064bf00127c3864e41a91508016c1b063138168eb8233540a85181b5049740aa862b0060ab00f3c20dc2c2a85b69f4229c10de02400b2b08e2e4162682bab7d009292e838c0380300c390e21271703484702116e218c7000126be0b9ab1bd402016954162335478360c602d4ba5c2a80e84402a2001d4c48cc3540a40c000126be158e32bd402016a905f4538ab0961e46880980001c0c97e0023864e41a84019a2901b0631385c03ea7c3ae08c0da5b2ac6a81481802a310000935638caf500805aa40a74a828c521102242a802d45a7803006c0a95418800049ab1c657a80402d29c1c6541462908811214c2ac258791a2026000070325f80093e1c32720d4200cd1620d83189c2e03fc05a5e03075c11800126ac7195ea0100b4a7071950518a414c4525508d8840017a80402d5a8b64289390002d1840325f8008e1800c64a296a2e05a64a0281351ba4903123519c0014c94e0e2518a4226440c106986d5eacb05ea2254413822a3b0dc000031b80106c94828c52836c2380700689c030e438849c5c0d20ba238108b708e000ba0932e77a80488500a0753d81a09c0845b9cf2724f8300fc00e00d138062a80242a0460824d4870b61aa0ac4280107c530001741265cef500905811c69a1b16a3a43131532e851290693540a40d04e08e75c118360c67c4cd82116e03d1ba6a0721cc729e106e16153a231182b40c2af4527e8ec81002241c771eb48869c938b858e0140e8530c03881f14c00024d7c173562024160db1fe5500d94a25a1680aa8f0b69780c0650162485f8a407e0d8318ff04075c11800126a40a706f052000799801182b44e8b0034138220d82302c8869725420384e05a1da6581480206a454518400b66a83a923036a092e81550c5600c0005eebf580af856aac7190091b6af5822b35f453c2394404ca64220d82302c91ba6a,
0x12542a0e59b04fa114e086f0120059584721e0b13414315414070806464318611c334a0093e3410a41c4648251966a83085663402d2f0180017a8b9008494518a414a452bd97cafb5f8bf98029055c09cee94e282010be14110e1e4548770004b1452ae5a47e8289a500e5007280020c4108139424a014771fc0000a9c302c8bcabc712fc00403c420a9350a68129253147f96f0711921a87b9aa0c2158059931e0b89800071c4c4192a104bcc68251ad0060193e2ce18697d121b934e0618629b0017a8b90082eebd97cafc600c154802d24050cf6a2659e02cc98f0242000a3148294bd97cb0060a5414602d3baabc818e200e6947e1201c40008328a70e6b47e02b0060190604a35a002f51720105dd7b2f95f8c0182a9005a770d3afc00403d3e0841526a14d02524a628ff13e0e2324350f73541842b31a01664c7812100e00c0320c34ec4192a104bc40c0c30c536002f51720105dd7b2f95f8c0182a9005a771579ad1c2be4e180f001838b924a518abd6aab529c899692d80a06a036ad5418b388d009002cac2390f05850d8d00b3263c0a02680017a8041462905297b2f9600c14a829005a7715790134e6a9039622de1980c0005ecc1557abc29e64cd50610ac93cf1018000be58028c52a534a180b4bcc314db25620158659aa194840332fb030000bbaf9518abe541250da0b1c4b874be02400b2b2b483134000bd4020169dc1fe40d8d21d04487c320bc4a6885800001257a8041712049f1818012860494e999206494810002e97a8b93f310ac0c00a7c15850c0908553a6648192520453000174126550038031c8710938b81a4238108b727e8049497420e14c1f14c1bc33cc98002e824cb988500a0747708502273c3002b0064040060e55e410ee02c20e040839e9000778ee1d68be214039201c400083104204e1c15807006b287e2961c43b80281d3f855808a7c39e018aa10e16c3541588507c53000174,
0x168203c388c904a32c2b00b180644721432e26a8a0a5e1844a93e84521e6a000b2b6343b80281d00c11d4d31064a84090018618a6c005ea2e4020bbaf65f2bed7e2fe600c15481a700e00d650060f0344a881e1fa640338f60161598d0610017a8041462905297cafb2a0a40160298c118837941444a882706d058b500801139e024ad007006b29782fe03c19c7b00b4bc158309aa2869f42290f35000595b1a2020180c2680017a8b9008494518a414a452bd97cafb5f8bf94802c052770770700d60000709f14e384c51c336e1a88611604a32c2b0a83966c005a5e0301211b1415943dcd28021dc558089cf35a00c0327c682148388c9130002f5172010928a31482948a57b2f95f6bf17f28c058a38149020e250c5505004a32c2b00b4bc060000f413e29c7098a0901c8690070062186d9c30a41a80060e2e4928a31482948a57ca8c2080a4810717a92b0282b0282704809e20c06b401a7c00c002f5172010928a31482948a57b2f95f6bf17f3005200b0138471be0400898522273c038031fa63cd38251960791b0481301a87b90c22c6940127c20eb29a08520e2324d511a00c02d2f14308e43c1626863402400b2b282060005ea010518a414a452bd97cafb5f8bf98029005809cee10238261c338f603c1840060e5f2bec1394f0de4683682c39c46962000bd4020160273b84086e94134a0093e3410a41c4649aa0c2078630c26345040c1c10017a8b9008494518a414a452bd97cafb5f8bf98029055c09cee9e2020045c52d500e00cad2ca39e018005ea05809c810dd36e770e71a704a32c350f7218458d506103c31861141030c90291112549f42290f35000595b1a0017a8b9008494518a414a452bd97cafb5f8bf98029055c09c281dd382024379c10dc8ec000e01bca4146005350cb4010003901ac381c301404c0c82e0666dc541cb0ce003192295f6a315814f0e2b556c2da3f4141591a700003996911,
0x15aa1bcf48f024a00d3f1931c2a304e0eb190003071724948a57b30505aabc8112a250135691c124a00cae8701a4638280aa1e07cd270001903ac9000e1220280981905c0cc68052001838a31482948a57b2fc5220b5579020a0ea96a86f7a2b849498a14a4dc3509e0000c805a5e030198e5071000138a31482948a57b2fc522abc283aa0deec5699203941c4640000d619805a5e0301585f00009c518a414a452bd9578505aa1bde8929906eb0690e85405546b917354324388a95f82100c000258a294ca295ecbe58282d0a2174900a826c1a8c51373260c5528bc0c60d826a370946b47812100e3482e943004148128ca1ae45cd50981dc9780c2c600638c47000c1c5c945299494518a414a452be57dafc606c154882d56a398020024341cc928e82aa35c8b8e632a1a89b97e4922a09b07a328788290251946a84c0ee4bc1c8e7003594404e080503a0600060e2e4a652514629052914af95f6bf182a9104c0b0a09370d46440c9413542607725e0300031914629052914afb5f8a455aad50a0788038d20ba00083104204e30e70a713e000071980042a09b00a026c648492b6a41a89b9aa1303b92f018386c900063228c520a52295f6bf1488505aa4a15a94114e27c0000e33002809909256d48e1991632c90a18020a4078a086104a328541361ae45c3518a26e6a84c0ee4bc3bca4018001838b9299494518a414a452be57dafc60aa44149dd3824cc5380a0260b8198d00003d04f0910018c948ab55b0141001293220110b1941d0774ee0e72aa000962995aab85588512860100100f42c5b4dc0be0ac02c731952fc9243d1942403bca4000c1c5c925146290528a8291052775e8ad55aeb856c22629c50448933330008000f413e29c709c301e00307172494a455aad55aeb611314e0a0480058a5090000a314829454148ab57a83b80000e38e8b8860aa0a05443c0e1624458e19a5004388d68032ac0453e1cf,
0x10de3b805a5e618a6c0c3256206c4b89283348402409820a1914e8002eea4d5a8711cca649e8001c0d8c4a0040045f0bd01d3e000c418870f22a43bb410a42518186a5200994c80109c068128cb03c24d138061dc30005a5e030294005ea012920a31482948a57c82c0e2f59ea4ac5a4b696e291136c64411c860a174005ea2e0921692d85b4a44a6224516ac16a85012801515803380aa8091cf0018388202c522ad15b2b1126d489d80f2ea5b028000bd45c1242d25b05311228b0a0b5501ab00ba520981ce0061e0a801002251cb30c6001838821d6522ad013ab10241910f0125da4105e154470174001742e45c0bb05f02426d2a05f1f02f01e154128000ba1722e05d9fb05d024a744da5420417c7c0944702f02e9540005d2f51720102284f0916a470c0000e15414182a903404308b31934a008301ad006505a080f0e2324350f704a32c0f2361dc02d2f0a51306a87315300c9f18029a620c95081b64ae69cb199918259082864250668f299c2ca3e40c30c536048451022a84101e093044000ba5ea2e40204c85d4e4aa4a1a6d32a9b1248a826c868d80f6594add4a25136c95c091a1642408bc3202f2c6c1b15917866cf884d46ea00010520f42f82b061328094aa8d722e1746506a26e29405a5e030468a0806600002f5172010928a31482948a57cafb5f8c0182a910581bc7309e122d48000f4154140708064648d8f11c30a4094005ea2e40212514629052914afb5f8a44164a929cb602805d04a7a49f1fe1cc174010521946a89025e0946b401818001838b928a532928a31482948a57b2f95f6bf181b055220b4a980b14a2603316f000518a414a5ecbf0a829155e1c4900072ba15805a5e030198e50712f6904de1532fe218c70502260e0021220f848005013502ca8a48f1382000071981504d8c504a35a00d7e0023861846b9176481480060e2e4a292514629052914af65f2bed7e3055220b481050,
0x1058a3149ab10bac142ea8604a32c0f000bd45c1242295f2a2ca614f0e2b496c2da0a08015815026030c0801144a73ce70032027b00060e208ad01629304f198a19aa40e9dcb79df0300014c2f660aa2ca693300e00c80806716834005ea20837c161dc1dc6a5581251e000083104576af4168e724a00cd4ab04383c0b12072ca3e4999a020a1909419a04a32854136628944389ca0cc4808d01e0c2304110671ec5901e00b4bcc95882ea3f6849281b64ae840d50e73a6a75138da348098ad94d23c8f9331c23463b80100f00c0618629b0017a8049775ec3749e9f636e148351370907000380334c3f4c812a218d10602433d841d1380503a4e0005ea01292114afc5fca39498500deb54a62d744853c132b1566abd6902c26601c808df0200457f1cf2b43a81315b22001425104006a91138060017a8048dd04cac559aae2405b0389203405901e3091921a87b9050c84308b2925740946581e1f839860171250668d924f3ca670251040060183300b4bc06192b103be5bd080c1044a758629b0017a8b81045305dd7b28b51ca4d4a8500e239c020380681ac0024c6a6008e18521ce002f5170208a61242295f6a2d472950a01c4a62245b0b696e14f55cb54941203fe7b80801128e598631cf27e01c3c15000a8ac019c055a0030710452aad15b2b8058ac47e02b1f80008310470e41015803270b3cc31ef094015522ac3dc8c00501360c6f49987c4141488892a2788bd5a8673962a1010a10009319da6e0017a8b810453092114afb516a394a8500e2531122d85b853d5712824639cd51171ae554739651f24588633a302410a691e47c99841b0c5364a0cd29d030000960092eebd86e8511dc011368e632a1a87b9050c8a74438791521c4649aa1dc0618629b0004b0bbaf651ca4c289282444113921c4a002d2f01864ac40d80f62c80f1082b7528944db2575405546b9172ca3e54eb0c5360009617751c14494122,
0x120c4b0b98092082557ea290a24280485408c1042f0ad11857c05a5e2006587688f1aa20c3d19424410c2005b3c2170441151620fc429aa0740d48702703026dad0301f01611c0694a80e5298001c00a88312c2e6024820955fa8a428ad51e80113597f0004b159128244491d78d5372068270090a811820a0e00204008a7f3fa6ecb712554c014e291c39eb1801a2700c002f5009560ac95d2bc56a26ceb8201340ec1f17a58c2148e0301f00e529800054418b990412a1bca788a06c0fc5304c042000b98950de53d5a08545600cf219a3805143200523a074c39e307835411000c1c5cc820990baa805d05d00403c4195521425c370091dc1a89b8481de30c080111d4440331ca0e251d430251942a09b0d722ebf80f0610ce3d8e78051ce00d13a1c4a06d92b96240e0748d0062c80f005a5e354540d031064a8406082220a1909419a3ca6709e9331b4750b18852ca3e54e8261280618629b0bec0c0088a0005d2f517210427c5380a026064170331a0208000f40d61c04d800bd45c082298490531122d55c27715aa8c5b0140853521762087a10a278002f5170208920a62245aa771462d80a04a04db2a000660e1b01136c0d1380627699c6d1d404c2500085d004d04411310017a804a4829889158ad55aeb8414ad228e000e30fe49a7780004e530a2d70ad20a04a49d8c81d64407513c0004c4cc00227603cba800bd45c082248516531122d55ae0a56905040080c9409b008858ca0833ba770aa8770004b004ab15aab84fd0510ba0100117c10621c3c8a90eed04291476060984a06a0ba300240970dc8f96d00900247ca709b09441001a2700c198b780b4bc060b88981ee1c46490c22ca495d000bd40252414629052914af65f2bf17f3001b8530389506a40946581e3860642910a2a0002f51704908a57ca8b29853c38ad25b0b69462b00a051c0801118451c631eb28601515803380234e7800c1c4115b2b4,
0x11c05291113337c3347a01b02a97005888214060000e0012ad17ea280e2f40a4220294888a8129036055431580300011422044453c850001e6600460ad13a2c0220d819c435031823e28e494a453da4bc5eaa101c270b809a3ae0ec1f035074438138ed1987842e10a004100668a601660c7486246e1350d9fa3b24f02916016a8503b1aa2660d8260214bc520981ce020044c31bb2dc4949b80511a73c251042621611c0694a847001a270603e01ca530300007060e2e60244aab44522280589217e080eb83b07c4c42c2380d29508e0301f00e5298a41620fc45000054418b990412abf4a82900de4cc9b005094410988584701a52a11c0603e01ca53214008d513306c13010a5e0300007002a20d8c8b98092082555a2293ba3689e1aa2669789b3350603e0bd9a60f0428018020a489c1b04c042764fd22948c014469923521a52a1013fc4f80c0001c1838b980912aad11490326e0242a0460824dc006322e60244aab455c09d148503ba3806d07126c01043879064001840021b03391b84d38649c0d06f0124d8200cd14c0d8260215420384e17013402d2f0182001d44405e0545805aa140ec75c1d83e06a0e8870271da330f085c000383191730122555a2ae04e8a4281dd1b41c5469370001f85f09d160000270505a8a356ca9025249c0000e0fc2f8208541ea6b022035074438138d819c8dc2690d40c608f8a39252914f692f422a455c9e03d020093a423742cc57000c645cc0489504e8a4281dd0e253d6c9221be4d8dd0b315c0243781a148908938803d0548870270ac3d00589217e080eb83b07c2c41f88a00a128821310b08e034a542380c07c0394a60007002a20c5cc0490412abf4a81dd1b41bc9987866a01daa31d000418822b0564ae8142af2620242a0460821782701a14802c440b10003800495029cf54a43d01e865d8b9c94e00101c0344281d8d505b08079c4187b0603e0210f40300007002a,
0x1600c141603e5944742e806178148811332a820800174bd408405a5e2c23a4921181b03418d0400b62c41f8853542354c10e04e7842e2140ec8dc2693706c13010af727ac00d68030a69f0180f80b08e034a5407294c0c03e0017a8b98082e02542900a0262ec9d0e01749f85a2ca0a403c0060e532ac95e2b420aa456cae01a0010010844c04b0f997737a1dd428650e822c00632564af15a02d5b2b80942031682ad500023860005a000c64b809404a0a0194458740002d0558e801404c0c8431220b8198d00018c94cab4522b65701290a41d04580a02606417033648000070520fc2f8328d819c4e5650060803345300b4bc060b08e90bc0a8da06206a0e8005ea490020b82f85f4c09822b4452bf482a8d0e22343a08b4fc0005a30800470c07800c1cad082ad45c0b64281280ca4849296e4541940284a2622348e0030018394cb86560ac95d2bc5684109e810022618b71251864c0e700320273c0060e578ad08202c04e770328100228a9801863765b892aa60d29500281d238b28180394a673c251ad00614d3e1b50ca3e0005ea2e60204aab507c38d8d2f628a239652b40a69f01803e0017a8b98087e8ad5f98650360554b865000881142222a24f0452140ec4d81b04c04234c00173532255142b426e461198e9016a28cea794ec9751b84d354330c49e10b80600009544234cd505b51c65cfa018000c097ea231141946980b3063a4920622c02d50a0763542291b84d0304280029912a8a15a2fd4408889b00b52e5847491846a9700c01b02a6f82d8b107e428002996088a15a2fd4408883788a016a5c490bf0409700da8e25a168eb83b07c4c48e00302a6f82d8b107e214d512921c09cf085c4281d81b04c042228008181360c07c0584701a52a0394a62f02ea270a6000495ea2e60249993305460d4996016a7d0cb8001c00257c2fa604ad17ea280e24a40d81552e19494800012ad17ea280e2f40a4220,
0x1256ab958adc4457ac2e8dd1460a04402a21c09d2a9000ea7842e1aa2e4434f8a390920f80c1880e234d1b84d00025569aae562b72f5a290220442c0003be00c0185800041c0e81d0b0000158060840d00200e2ae0580317f14223c0f8081f02f01e0670ba0f835000c1e160050022ea464b39491e20002983215e0100715702c0182f8580185305e03c0ce1a41f324042003078500d45101098c0103e00e25307c7147d16b1020100715702c0182f85800183c280950d22f01e14c0180c83ca530381fd6100229e204031c51f4770000531e65f80f86707c0030785024a16078967014008ba9192ecc90108790180007aa17008038ab85f5c214c2b8580ba5302c8b817804c0b0064700f80060f7ee19c050022ea4640319e3a096410800c1e1409385f008038ab81600c6ac8a0591704883e04301a2dc1f000c1e24c2885d15e3c4a480c2982f009a38008740bb00a0045d48cb2a00014ccc00e2ae4981f01600cc9010800c1efdd6a8500b06dc1095912a190a319a0ae0889303c07c0009409902604c1080040a008010210004b40700e0420002785333e0f80024b0727441f0004920b41683e0018cc10a5e618a6c0c00b64ac40142100be14c560212700e40017407c0f8b1999182088b203c20a1909419a3ca670b28f953a17c2c0ac04219c00174c1c0e41c83003a03c0181219e044e78674a62f02e8de04255000174c1c5cc2c0055625b80002a72a0b236abc060040c31bb000770ef1d68d8048988301f01611c0694a82f08e9540be2b0090280e63c00784a20800c6f0210005d30702d0ce64cb19992ca3e54e80b4bcc314d81864ac4108000298abd5e17702401c909401ca0008210672803c020022f841c438791521dda08711926dc0786a1ee4308b025196078090a839619c88985020044679eb286b287323d39e6a88d14129ea688788101697992b100508400c30c536058005ebc1c5c8bbaf65f2bed7e2fe,
0x121a7c51c84907c060000952e44a96e2025628a40380703a1e0688002083f9c485d454048019cf06001807aca0b0074002995780b02a8dd1641884402a1ac0e8870272001d4f085c3ea338d505d1148503b0360980341f05503034d1b84d00025494a9951ab6180abd0da374518880544003a9e10b83101d10e04e34d1b84d000254a6071448ac43480b5d2735312e60422c41f90a08016c00220252b617ea226025303785d03696d3c8154b81002d8360980341f1f52304911b84d3540a82f10e04e06000095532a356c2bd29a154068431441c8e701d5941301b05d0d20144200630e354478580f601007038068109508530103e00fa380aa0f80005112ab4c9406a1845443c1010b0000162b1052a30818693540fc5201a09c1d4af88c15a024008ee1d44409017d2649f04098c0d28dc268431441c8e701d0ce2290a07626850900011594bc02aafe00a210031871aa23c2c07b0080381c034084a84298081f007d1c03e3c21700c0000a2255699285fa4082e80703a8549f800208401c80115587b8c68bd0babf804b2b08c7e42292e5460b13414226819c452140ec1a51b84d06c130068431448d813094002204b581100a210031871aa23c2c07b0080381c034084a84298081f007d1c03e0001444aad3250a342a862248c00130940020a0d505b0802642a87d042060003045a64ad452d85fa5343480b4bc4003a9e10b8220b00b54281d85182a21c09cd517221a17c699f14721241f01800025495ab1444b70a606701683d329d6278084850004404ad1114c45017c3682c5a8e200381d5944046f81000673c2c00005876af51b200a36cee05d0dc25d3e009002834ad05d2685090013f1148503b036098034218a21de30c0381d5944046f8100063a88817d264014031875fc1ec6a88f39e1604200401c0e01a04254214c040f803e8e01f0000a22556992851aa2c0880b41e994141d6278084850111a60004aad3,
0x104075c118290341bcd501106c18c870b60101083d8fc44e160e11a314410c068b72bc4502c8b82844d024974428948c21c9430ab9141fb0567841b81f11e354071112545348f0090ce1b84b805108018880ea04c250be932018530290830ee2e8bb8e00420f80c0000a24ac048e03baa34350350744a4002fd568b557c0091c0c097d0710224a4f083703e23c6a80e31e698e701d260520418771745dc70021428948c21c9430ab9141fb426014031101d4098ec17d264030a60360c60d41d1aa022240f417321c2d8040420f624d138581085388f8a20860345b95e2281645c03e0a42cc57018000144958091c0775468df0ce0fc530a006c18c000935685314906f0221b84b8c202000d131ff02259863005456074e000639e0240091f29c68ce10fc46c204878935941600002c568ad95c2b100e17c6994a1326b81009c0b475c1d80c3540b06115100e014031871aa23c0fa380f6108040f820e5f165058108010070870f22a43bb410421a85e15907c2080c0000a2248290690bc0a86b03a21c09c00095562a343882c01284d090001c0369b702b3540fc5201a09c02400a133f68a19a2e0430724c225423c5353e0cf2ac00ce78e20561d4af92a3203f42e9072f819c452140ec0d82600d086288391ce03a1e09a142400045650d100a210031871aa23c0fa380b01ec210081f0010070870f22a43bb410421a8411e10b82f0ac83e0300002889271201cd505b0802341690e04e7842e23709a4d8470e31606546985d00eb94e49844a831c388522042290a07606c130069f346215436b002362ec109d23e28e4249345c86345e809002cac231f908a2e4972a30589a00b0830e0108040f81785641f018000144491291048a57ea5f206002f500852e0b47f8073544542f00b4c69893213c0420e8620e10b00e4850071a64381381800025494a8d2e44a9112dc404ac43882a1463842c039188094040f821c09cd5172,
0x155e17d2d0014f833ce796d2f40198e92332c7841b9070b07680e8450862981f8360c628c8a90e16c608e69f1336000a7bf59532adfb86f55e24c2927c1bc89c2c000516414228e3634204b5a275ee239652b40b000157ab5560a2821b24042108001fb05670c108420004ac08af7634ad02c0fe264030a60a322a0d40812d0b44385b00823605841811134080eb8230522440200e0ce6ac8a0591704883e04301a2dc2903e3540ac0c0000a21095a1be19a2901b0633105c03e8fe264030a61d7046bdc2c0c4036e50e90154b802d318884c86bc15021020624661e106e07c479db4fa1145c9a8002cad8d0910300d41d10e16c0208d816106010071ab2281645c1220f810c3380d16e0f8290000a21c41590a5040011422029e0402fb975b0e1005a0f1107584c9af0540841a83a21c2d8040420f68d85104301a2dc421aa02075c1197d264030a605207c9f03502b0300002892b0ce9782f92d2941680c00b1242fc3e8ff134080002f7256ab94506f0209782f92d2941680589217e0a07f89a20e080eb82335419c870b60101083d89321e5788a0591707841b81f11e3540711130a040019eb2868f4409cf00a018391ce03a378808cf0b02105104301a2dc290160ee2e8bb8e00420f80c0000a24aef582b0123b83784e034044d506721c2d8040420f601caf1140b22e0a11340925d0f083703e23c6a80e222614080031864c0e780500c1c8e701d44e404158010b02105104301a2dc290830ee2e8bb8e00420f80c0000a24ac04dea0d4b602f989198028010bb2743805d00b2001d4440993ac0d41d1af0540840012b5aabe17d0710ce17d19a3419c8dd3501c40a865239ef1b4750028062203a8130942fa4c80614c1326bc1502106a0e8870b60101083d8071085788a0591705089a0492e86a8088a20860345b85207c068270090a81182086a0300002892b012380ee82b07e298148360c600049ab45201bc0889a,
0x156012c338090a8118208be1b81380d0b013a0345b80401c04443879064030000f212cb84298420ae5301f0005a802470093406ac4330f10f20100701105c6781080008414c89167000b4c912d63fe17d1694c01a2dc2497407c06421021000fd0048e0126804291ce1c8710f01cc3d05cc4700500c1cc0785208e2981f8360c6608e69f13361808201d08a0011494f5a8a2c048e0126abc3784825e2f40485408c10425ac801c3b0000f212c0280101905c0cc220211b04605904801a2dc249745c214c2b94c07c1081580045253d6a0091c024c37ab157a1480e0d722e9a91b83e0008a44986f60a1212d1cf2da2186d97a00c41c2c1da03a1140028b01238157ab5572ac023a5a0029f0679cf2da2186d97a00c41c2c1da03a1142189a04075c118a607e0d8318a322a608e69f13366a81d03521c2d85e03c24c3b4290f80100f80c000452530a794828c5296a8315ae98416a8613c000298aa0a0028010190840b81982105611c7d8261280040b013072330028063e0b282c0070946b40e81e0cc5bc189691a8664d924f296c891019c0902600a16a12a190601710a2a70a319a0d82f05b10e0740d47c00807c6a8338180008a4a614f290518a52d59561486d1d40024ec299061f2350cc83e0849f00b0130002654581e1b47500093b0a6350cca7c02c1487d8390140080c84205c0cc1081305616c200950c88b0c59061f24682c01737e2a00f06118a364360bc04675c1009a0be3e00403e0008a4a614f290518a52d59561bc3386b0e0c68a08586000e4000420a627c53a3604c250008160946b40e800452520a314a5aaab8b91295b0be57da035f8c14132b1514148a091a2a61607d9de49a0e40b9bf0b61004a8643ee7e0f325745862c830f96340984a00102c3f9590001901c0690530625a46a1990c23146c86c1d6028010190840b81982105604c5e05206a07c540f80100f80022929853ca4146294b565586f,
0x15a8a2c161d70b42701d80c0ee07d1c065042071298bc0261b8679aa05815c0c0160840f80022929853d6a104bd61ece701d1c8710f01cc3d05cc470a607e0d8319070b0268101d7046000a79043b81bc4986e0880840406d01a2dc249745c214ca60bc0441b84083e0840580022929853dfa104bd61c41613d29e4100eaa90b00b0c61230ea7842e1b316a8503b0b20c48dc26a3c000530a790400e1c44a86e0e603c5906246e1349881d0d2a18918753c2170d98b54281d84d0723541684e1d70760300c07703e8e03282103894c1f06e08a2f00f0480021080022929853d6a28b0137a83c00401c04443879064a84298005a8b589404b5a61dceb9701380ec0603e0008a44a87179cb483909b0d2a19422480e4a219ea713f4764c22540140080c82e066084158b20c48dc268a619a6a82d84006c1300689d160068270090a8118208770001082987100207d1c03e0300011494c29eb5082009bd42549486e4846e8771e0572014ed04b0426090310d3e28e424a044de4bd088060e603c0e8b20c48dc269aa570a44f40800b23d4d60b315c0240091e29a76c3906e12e000210530fc2f81f0180008a4a7ad4208026f5095252a343b89b096084918753c2170d98b54281d85906246e134530cd35416c20036098034938530841c03501a0de0240095c15a230c003e0300011494f5a8026f5095252eb83906a0fc3cc002d40123816b12909a1c4f083703e330768f30d41f8001122100280105205c0cc220210da0345b8492e8b84298570840ac0614c07c6a81009a0e275c118180008a4a7ad4516024700930907841b81f1983b47986a0fc000338660140082902e0661101086d01a2dc249745c214c2b94c07c108159aa0900600022929eb51458091c024d5787146e9a80e03e19c360002291261c57086d0125702304117c2b446180000024703ac75c4a4350471161d0068b73e49282497407c001458091c024d57a03,
0x11100a8b00b5000540a614e5f0be9810710a21a01600807c0d405a5e0ce13c169aa0a20601e8004525304a06904415c1f0bc0d2001148940e2b501683505a0011494b5aa13c2a8660140080c85f018b841982b00014c38a7c0f80040b04f4060842b94c01a2dc2497407c1b4210004521c449ad40d27841b81f07c330768004521c449ad709e7841b81f1983b4388000aa1993e06e002058050020320b8198440420203680d16e124ba2e10a62d88702a1105305e0310282602783e0840ac002291281c4a38672244203380c2980f80009351638004a0356012c2a96a12a1903603e0013444c83104675c100434bc0601e8bc04415c1883e0008a4a60940de1440589217e3fc00150298539e78430d8364628610482f0119d704024805a5e0300bc0403e05a0d41e8004525304a06f5aa0c4360d918a184120bc04675c100923540b03403105e0b41a8181f00202a83e0008a4a614f07a5a84a8640282603603e1782d88703a1f0001faca97aa1c41616a12a1900a09809e1b01f0bc16c438150883540b00c0f8000fd65494705e6fc9303c02e3d81e86c07c2f0119d70402fc7c0007eb2a4a386f0581b06c8c50c20bc5e0233ae0807f9aa0582240c0f80100f8002d595252c16a9c28c668289710d80f85e0b621c0e87c0007eb2a5eb871058130068d06340d84682d204438138431341c86a06e03894d7b8581046b40eb0004c250008812d61a5431230ea7842e1b316a8503b0b20c48dc268bc04415c1f07c3541ec160180008a4a614f5a81556301d27a1602a80070ca65582b2574af0820820dc1b4a6000452b51450711261f02189a04075c118a607e0d8318961e46880100c5f8038088000a6b8c108422982f01105707c1e00022929eb514506f0f61684e0d43ae0ec3701c4a60f8002295a8a28378950f0c0013094002204b58e815600029ae30ae4d41080c07c108002d4514b81f986e4f81e03d8450008a4a614f,
0x11280041404e14a0b02286b0482f05b10e0740d4d50140303e00403e0008a56a81700e128d681d1d63206a19914e27c4a86445c71ca319a46092d1019c0a044c3831a04c2500082803c2941604500014c050020321081703304204c5e0b621c0e81a9aa0280607c00802e0f815800452128120e86000f40082808a07d1c0ab00014c3282103894c169aa0280601f0420008a4252d402e158a91e82e6328128f44bc0602427c0fa0041403f06c18c490203ae08c5e0220ae05c000420a616c1f04008a0011486f02819c2a0412a47a0b990e16c0201f0010342901f8360c62f00f27c0500500014d0de25026ad502e1598d0261280041409113c254320130c23146c86c07c2f0119d70401f40014d0de25026ad55140511b0500140088492b1540acc88950c8064210212a61607db000720bc1a8240bc13c628d902e6fc9303c0280c4fb9f83cc95d1618b20c3e43631a04c250008280e004c5e0233ae0803e84e0100f83584b08a100002290de12c2d80401c0443815206c18cf417321c2d800a7c0500e01a0af064030a60bc03c0f80014d12812dfabad5161382b1523d05cc650251e89780c0484f80041403f06c18c491df5c60842114c1780882b83e080114002290de12d6a04b0d017d508530961381e80103e8e00e2534f80a0228780103e01f0004521bc4a84006c16c2004c01a0f8002290de2556c04e3ae1684e03b0180f8002290de2556904b0e21941080008414c000e05a8b59700090940f43527c0020583f0f30001941081c4a61a03c0080be031708531f00eceb8200866a828a5e07a438139e10b88503b01803e8e03483e09c10800229298114dc16d00a018301042103b96301d0961042a0670020685809d4f8058458740140080c8420421dca4912056114002d45aca2d699fe5b212c341aa0b61001b04c01a0f828a5e07a438139e10b88503b0690300011494c5b01380486f09c000700de6d019c05983,
0x120c3e51b0501540280102e0660acc8b1a0e01ac4a864178530060325f80393e01601a0447c0080280f80c8420420240004b04a0c85780401c0441c0340d6030a60bc0263e00401407c000259280121647a981008038088160020e01a06b1702f00f0265b20247c0080280f80004b012034570b33583d42c8b80ce0685809d01a2dc0200e0220e01a06b15e0c80614c178078130941f00200a03e00012c048e00121543327c5c60040b00a0040641080401c04443879064b84298422ce5248900c2982f0110570120f815800096b500a0200fa75c1dae30429f07c03e0846a8311246000a01382c46e1340c000096b504a809354024698250280041402c03000025ad412a024139d704010cd505121c09cf085c4281d80c03b0181dc0fa3802e0401202a1a60f80004b5a8254a602c278091458004405441500b4c698932024042000a71292985400bb9627806d2d8154b80601200a0040642102e066084158004401bc9494d0123b03980f00a31c2eb1d61e658af88c2b87842e0060c04100e80a004c119c0591007a0480b315c19c0d00944e160c40c422a1780b90e04e06ca505a02a970219ae020090698203ae0ec0607703e8e0d50140020609610b0fea800701103894c1f02b00012d6a0950137a89402500ab18458060e603c7600a0045a03a00d0980d81f8a407c4b08582b0c04100e8000962548206f92053557ab0520024238261286200d94a0b40552e08b3e49284b0dc0f4110108494727c4e6a7525e2f404846084028011680e80342603607e2900d0670a8104219ae020090698203ae0ec0607703e8e0d50140020609610b0fea800701103894c1f02b00012d6a0950137a89428c02e0242a046082178150ad11857c3a8512787d0cb81004834c870273c21710a076000254048e00e2050048010a81182085e054438138ad11857c3a9e10b8c00141240c48dc2682d02e6a80a01808a001148240261c18d026,
0x52980102e000001aa04010c0a02800e75c1186201a53c408020328dd350bc00005c0c000128004098160002640000b2c23a4da06246e9a80b9aa04010c0a003002000081d70462f00981603001c00094bd4008290b621c0e86200a004678211d0042010070165ac75404ac60227384700801e89c2c01d3ea3391ba6a02e6f8668a403c0d8319aa03806d2da7902a9700c024056000703f3126024a68033727f40287302400ce785806001800395578a415a82c0100e86201b4b69e40aa5c0484385b0080cc0f8d501c0300007009301253501ab10125e8031081e221c0200e022058bf0f33b41980400a0041482f80c5c214c210b621c5481b0633d05cc20854506acc0f8373c21d4af88c2b80f80482b6268193a92f42219c0d1f13361cc07a270b0074fa8ce46e9a80b9aa03806d2da7902a9700c024000381f98930125354881e1662b83381a05201d3a1cc3d05cc000e0126024a686f0380700c83e0010000b8ab02e024002e0032a800701102c001dc01772a0240da5b4f20552e018048028010190840b81982105605c038140004a40b28a054000a88140289f180000bd424c040101d02ac048650420401284200024d452990280a89685a0861f4038203ae08cd506201a8dd3501c07c06000093514a6570810016bacb08e92486d003800532b85ee00d0200912e80029e01c280070946b40e8eb1903505389f45c71ca319a46092d1019c2261c18d0261280040f09113c254320570440f80480a0040642102e066084098bc2980ac00094bd4fc80000008414c12800098024ae98e1ce07543b3c3cc95cf9a4e]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_5 : List (List Nat) := LinkN.enc2 3 5 (LinkN.rowFun 3 f_5) (List.range (2 ^ 3))

def c_Kw_5 : List Nat := [
0x1000000000048449d3590001fe5a2947f40063d20904000034c0000033c000d0762adfc7ef4b7ea408fe3eb84aa8f56770a93a480039df963ae08f11f00000b7c00a474a8ec00003496346c7e18c8e98b70400b7b4800347d1b4500000408888e5c0b758a7df448e343a40008ddf6a3f4221d018d8e6479394e000d05f5b7235a3800395666fe8da30007d2db6fb40cff3e6f565001f3cf400a2c007c800cf2da391644de8a7c73bb65f0ceb397bf3858dee1987524400cdf36cd400b62d7000004000000000b5ad50000000000000008d289cd333a22d4cc800b4f318cc003fc003f81547452b49360000000000cc09e03a870f9353f5897b4be4d000001620bc002f4006228658400cbc0038c006f0136ec397b0cecb831cb40061c007ae32cb1ba0028500000b4400334004cc0c618418c5b90ba840ac00cac7e0cd85142835832a000004c800a089006d5f120cc6e1ea7a6308bc004732913c703f15e6de2e57400000e21ac651915c1782632c00001b646d5b46b2811d316d400568002f058564a92749c3ec00a04006d327001e8b400056000465e72a0636ccbb29cca1f400c99e655cfa795564622d17400000ba1884e3e4f8298b9325e4a02cf554e13dce03db25c927f2e1b21a81e6c400003233d722219841f22c553213d09b2dc3615c0000000b3b20000006c22b9f8003cd830e09a11acdc7ecc54e2a9f67c296cbc79826bd303c91732028c74006b92f8a4008a27b3c499214009e800549814bb1cb2a79290f045800000000031b89ec99e2779d8b689ac8b1f1a895e337c009d6c68918045674c6673b14009ca23170007892d9c4006b4c75fc00b1318b0f17450de2622228c8f1d316885e19c2c244c200607b1343d00c0903c40238020181a,
0x1e3400e338b0038a00000e257800000ac800000005dd760021500000525277580000000e238700175522b100000440000017400000000d930dd500000e1800000005cdd428800002b000000000a12d00074c000010f309d200000000d8000002cd2668800000510000035d251a5a11cc5600078e165f0a4101a2142c80051c00e10610ec96979721ba1300055975718483a0b54600000e0f82972afab9d11c97000082680d696c5b0d65a43800e04c119e11840b1c10210016f0dc4ce016e1c44bc0f029677f22d9f434ed9616d10ead1081f43257ab20fc077edf6560fe55002ab3b254df0815150baa9440c2a90037bdeb79aa300bfc0067a0e83543300d5830b012afea9ea6de253282a5a91d000024428af20142002a316819000d4002a21516c9480067509672a15ad085059b73e0b946a0bf60a34e50ddf7650209a7dce82207dd64f3ac0000000002fc93b7481800669cd731cb49205bed991b64dbe93fdce9e72b72a7771dc01707059660000029c0b197a6cea0036f254d200000930604f800be6f8db8000024b5a99600107bdf6d0036c8108a7276bbdb6a0036972195bd76800000d9c000000048ce92baf4a6b66002994188925053bcf65d9000bcb630000b0524a002f10036271c00a6122d85c6bc29700296000000000034760d7c0092400d78000035d000004f400d70000000000000d6c00000007147fd6994000000000000359d600000169000000000000000000000000071105bbe48d5d9300247d5aeed540041203bb400bb354bac00d4c00d48001deea91ae9ba245002e7d4750d3c0024c5f808adb9800a5601910000c93c27c0070c004ecd0b94002499240c00b90002b34e800004e82ab8cbf001ffb88e86440090e420000000000,
0x1c5400000000000000000000000000000000000000000000000000000000000000000005417e00000000000000000000003d800000000000000000000000000000000000000000014f000000000000000003d7f5ac1003d500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026f6adaa000000000000000b03d4000000000000000000000000000000538ef000000000000000f4c0087c0000000000000000000000000003b8000000000000003d2c53d1f4000000000000000000000000000000000000000000000000000000000000000003cf000000000000000003cef34000000000000c4da900000000000000000000003cc000000000077800000000000000000f2fcaf2400f20000026e5f54d87884234838748c870000014c25ebfc4a6d9b00086d7c5eda8afa6b00311869dd8666a003c7003c64ac00003c5f13c3af618af0000000000000000000012aaef10aebc2f07c0002b985c00effbeef6b8003bceefba003b9ee000edfb6003b50000000000000000000085a69adf0fed30e9a1dc99e66996b6ecfb2ec7b0ebfaeeb7acc340000000000000017a69e6498ddb44a6252d29769a6eacdd766b500000000000030ceaba9ea0b5444dc36da56900000000003a7ad30b761d75e7a6acfa504b0a1bfa43181d314c4094da08d289847a1147968fa3c241102ba2e87a000000e7f9ee779c00000e6c1600408c22605280d01027e6b070883c014440030601f99003980000000000e5f96000000000000305000000039500000003940000000000e4c0000392000000000000391e4000000000038f0038e00000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003df000000000000000000000000000000000000000000000000000000000000000000012c881e077c00000000000000000f7bddf73dbf6bd900000000000000000000000000000000000545ac]

noncomputable def c_K_5 : List Nat := unpack 10 c_Kw_5

def c_Sw_5 : List Nat := [
0x15c2af016c8b400130ff33603e3991d800408aecfd1fc4012399a87a076e9959b0a0017a8040df64e065251e164e10db7389076719103612aa56c7d8f7000f3de8bd97b6f72f514d668cd59a0191d225068b89076cd802000bd4a2d46a97530379b080e4e4b10000e01bcdc19b222496039e18001c03794b9b2012cd44407301c010eb019086d8519000bd437945a8d0086cd9a07a66ccd59a000371121c4802438864ee2183149a4e00002580b6459fe400145ae0080064404c19c0c84a80282649c7c9c8b922b4e24d104d1f2a85c200c6b48f91f9f90f01381e3086b8364111b645a5700007479f29de8bd97b6f72f5a9b01000ca8a0a78a4a8028265361940b80c001838821dc55eae4141d63b0e48040032203bd0412a00aa794d874001838822af0507595b1d97229306f00800636cd200504ca6c48000c1c41157ab105075dc48175b68d1468003bc77236384224d450aa686a87e51fa3e0001d253a242a2d710ab54224d44618d9078c20120220120003a1462905290f22044583dad03c61031012022012040db22d2b868046ab2248b04002f70e8c1319b58224d440e0c31b20240829440090c00633968b0560b89574c3d5cbc1780efdefbc26a80012735573ad500022b6a2e71aa0002a6c21cdb540001cd5904c710ac80886e18a7a06bb8b4d89ac1fb862e8d69c78a06aab05c4ba5748c25d1809020c21a8b847180032bb54098e21593be776ee1db3df45e35dc5a6b7080fdc31486b8c106c35871c0032ba456a27516804c710ac9debba76eed5da3df71a0fdc310e6a2e28503547180032ba43708e5dc2000650e41cb384000c9d8230470800192b8f726e100032271ce45c2000640e35c7b84000c79c638d7080018eb8a714e100031b716e85ef8004a2e25d03df0005e5c439f7be0004bb86730f7c00520708e21c830470ce79cab84734e24849497184f810b9432a01804810610e89c73927160033dbdf,
0x1720a5c3415c296131c41864b655cea38d29887588b524d8bb5170d77160fdc310e2061982e355714281c60000e20b404cce28edbc8935142a9a15b30e61ad50000744405459a19337643dc71c42e0560448c6296cd1a80030120fdc30b20ec12c7c00a3c00380202222625c741b2078c20648d5716280823557180003882d0125397d14a28c541b700e008088898c61125604b8e83640f18434f436354660a17185c07110f71c4a5efb55000518a414a2a04183882d0125dda80084ea730538ef22a8205d80020c0b4823d27ac53da788d5640d9bf80079e1d253af669c0fcbb8fd720e18591a1034e2c002d35c332cbab48098e20a621d622d413634f4d6d380002d01332cbb174132cd0040f0338190c0250234d201e3086c245d160ca6680008202d7b8540833cf7b77a9e8b6d6d83dcaa95b1f6001ee3cf7b77a9e894d6c292d38b276c200145a8dbd4a5d4c36c3505884812a6c23dcaa95b1f60f1840f94983788ba2c1940008202d7b8541e7bdbbd4f447fb340105450515a130670320de4983e41e30866845c980ca00041016bdc2a0419e7bdbbd4f45ecb4801c011939d62f01e81db5c4369e50536e44e671a43910009d1b7b0b000be97f6320df83af52295a6b84a7aaf572aed5e1dd20ada00700464e889b6ad74e0db00c93d20c3fc005ea010a514b1b76b894c4d111004001371aa352699c91204b429ce627620a25c0700456675cc635c2728445da084f0da16a0194364f57c2d6000be97f6320df83af52295c253d5e10505aa58ff04a36adb89401f02a6245f80216c4284c9a94fa35000b6e000dec00632c1c414169fe094acd6b2da404801c900259c3b0978f122c31c2c800258b4d70abc51412dc8802432770d51a96200009660e20a0b4ff202400145b7336316510006325c2af0169fe524b6a45b5c00400130a6e3546a44311d4c60031960e55e414ffb482182a40fb4831470000b5c00001c00632,
0x156412c308550de0018282d55eaf17b14f66275c3d03b662d900700464e1cdb18190a4e58005ea010a3d461b672ee59ae019026c5d9380a5da0106298728ee3c7e1266086e15783f1ae7a5c5b86140e3000171515339a503c6109a1aa17a69469cfcabd47e235590366fe168c7a3e154e4c001725eca297c60e5f6abd5924a404539999d70f40ed99a9801c0119389720a002f500836c00d47b962bc35dc584c710af8001725a45d8b516c2dc9204cb952f00297687a076f25e380e79c6a0ee806026001451041fe75cee39403e054d32634c476808217001838b924a44c5390139311a0805c076164e2d5900f04a340a43046aa0b04d80012abfca4b3666c6307287f10c70454800c64a2816ad255eadd5e2e1406e481e30866839c1c8621740d07d02c000a397daff5645203a14a0dedec46ab20741181a0a6000c017d874296d2c469a75c2ac8408a6078c215b1db6a8dedb7a933fadfc6734b0727f80028c5f0a59472925f6bfd12b9111a9a9590660b80017c06e43c51dbf90d2aaad5aa000518be11294d6f62355eab20a826c002ff95c880371496de039112f74e0bd8000e01bca514b00562e0398bac20003806f36865a0fc87b2d71ce18a396071e0004916f65c0fc50a83718e18930bd6080004916d5a00fcea2d071ae18a3b2e71e0004916b6a4131c41b950874dc682d060309c702a166e30002b45205d0bb09362cd4982b161ba6593900005a4107f8091badb8042232fe000821061fce1daba8d3e87749500005a412f50dd5303fda900e440781378001c0d8d7680e008365101e04de028fd1126a20ccaf26b4360d83b1a1716d540007105a0250f22044424cbabf34d8020018c34465fc8a0161540001690494c89d359c51fa5ddc82970d06d8a584c71038887b8e298874f40d77169b176a6b6ae710b809c07ee18ba13c074119b736f6685bc6aa9333ee3c501046aae300007105a024a72fa6227147e977,
0x14044a894201058c5d8bb273e693c721401e00f493304032659b21f44a2145589210a046c450f6720014130d22a22f0a3b8f086719768040f2394570f11720803b0b2716d540088300eafc0b80c1684406d8020003107706e0001d44a9512e64910112a2508041610361605c0630b752ea1d3800c1c0b082b9f00a0588a13e39237875115000ab9582b71fead001000754ad0006320a0490951283f6e780f81534c98ced000c647f10112b6d207c0a9a63b40080039d132bd4c4a39288b545b10a6d200146e320a0b7d69aae574136433ae5b4d940c9966c8db16faac36010ce32ed0081e4728ae18e07c0aab4000a37190505beb4c269fc3fc011011235ea064cb3646d86c4219c65da0102212f15c400010002f2264d82ac3f000146e320a0b7d69aae574135d712600880d6aa32492bb40212f0f40ec222d55ea3cd442991e40080017916c428638ae200d944c800c6414169aae09b219d72da00ada40f81534c7680100073a6251c8b6214e78a2000c641416984d90c4916d005404d94bc0e80f40ed6aaf5510a64070040f26b1b49f71bad951c01f02a8e4c4ab40018c8282d309b21a4500540448dcf01f02a44494000c64140fe1fe4044a5ce91103e0548011d2704dd510020006047891618e164006320a0b756fad355cae025b9c078c210ab54696000a73005f6521149462981d1cd8663c8234bd2b2000a357c2240dc535cd0e33e0e509500858e890f10005140b5c4a8f208cc8eb07a664a1d69af201c01193806026029780730000154528d6c8c64f79ee7284a8043194487880010600aa2816b89518e600121c4327708ea182709a49b80025920d0002d0a2c601f89670c49423b8b2ea145c800055e9295e1735880080001024e8710c8e53b87050c2924d2a44009090fe218860a90000b557abc5c2a29692034e40398c272588000703706c80f1841183641c4528b8190080002fb51eb5d7b14e0ead8c4688c,
0x15b68d1468003bca66362d50043c86a0f61ea228002d65b0b809612a248a3c26aa348e4c850b8c296131c426d57ccb96835207ee180007599e9204a172124624008bf312a8cfa8000a0b596a84e3faa64008bf312a8cfab9d23614090976720b5461040166e30dc9d3500e84ac86d0fc361c737a00e040371181067941e30819255ca29682e4e341fa99404e19d011721ad540028d2981d5e92f829c5cd1c8012888e551a360001396a8505b47fdd08011a8264e7a7b0001396b2d50a0495bd0020002d8851af54e00580b7a03e055cf3696f00400028dc1cb54282d85b4b81011fc3fc491ce873110064218941a2e241db644786787a80e0086a0eebd10f202001b0b1dc3b4012cc4f873c0028dc1cb55702022504a892201096de9ce94a4c2003190504044a5bc2881e482c808020005e46227c4f673cd7aff00220dbd3785ba001468751285cdfdab356a5456b2d55b080d6aa825d6258e938a001330b9899532038898e818c22479aa93180e0ac86d0fc360398880322b44a0d17120edb2004088550cf2e00a25d48d8502425d9c835500220d060bf20210059b8c07e43dc7386000a343a8942e680c94a8e2a2b59fda880f40ed692885323c9192495da0102212f004000bc8c75aa3c45710062e6244c8382e61f8369596ca0f45f8d40028308c39c18820cda9462785d0708771a0520238bc71c131c41291aef7c0d0b9078c20648c80401d85935524ae2caf96028ee3c5e9266084c460b8a000a34a60757a4528a7095740e7441a61188e800007512a544b99fc248add0131718e2b88e80100ee70da9462785d0708771a0521820b90401d85935517851dc78023b207c0ab1702cd5d858000061b95a04f182e2823925716e7841b691880003a8952a25ccfe12456e808943a00049b8d4800259838922022544a082b0b00a0988389807a499820ea1de02001b9f0dcc2d5a04724ae2c278c17140003a8952a25cc922b7,
0x15f00003accf49053d592b11b409dd18020005e4c103703a0782294200210857800c64b796ba8e407218283a0744de0ec3a0620425b5000020003070095163fceeade5a4b5d4720273ce78ed0000a04a3191fb248e880087f46a2bcdf80009ca2d692d751c14100b10004c40458f122c31c11800258025692020a2da9b53781b89880f815020d0c21000c1c3fceeade5ae808fd2000a0e800100034a041e7800c1c3fceea022507f49212a6d400420a3b15eb700004e5bcb5c281ff68607da19bf3ec2bc00b300008d9b49f554a94800632012b496ba8e5a880a42b3b00422cee21818e08c0012c012b48fe1fe25414598357108738320771a05218202b00abdc268200ec2c9c5af23245d89085009c8e4e580373e2316a80c048e41aa8000eb33d2414f564ac54caf85b62d5022892460030702c564a65578295ee258c483f70c0003accf490928490945e405c060b41b602001b9f5a41e1192d700183816299052400ec2af5b61942c11402e030d1800c1c0b0149d855e7707fad2032659b2043492b581d9c65da010002995177a91907a5a4cc1190003710ed6b0170187b43285822868d6b000c1c0b0149003b0abd452d73da161ab8170182d06d808006e7c0060e0580a4801d855ea287f2d616805c0628a676bec0400373e89926800c1c0b0149003b0a455a2be18257dc503f57ce180028d490248b8a8d00aa8546800058ac4151062091b55e23901cc9c472f250e25d79a335a83340c8435b66e0cb3640083149a975720131c4129142f7c05918078c206495728a5a0b938d05a0c06138e0542cdc6189386ba90135574045c86a390e20014694c0eabed7c14e4441e81d9d73ac03802327444002f5293010014db2d45a8da8bf07a0765e0005ea526020029b61b6888bc07a076b5d6b2f801c01193a225ee002f500800aa59a0233530e580028dbd4a3c040035b6020d692e4505ac001065631b55e10404ea340bb40,
0x124c568a313c2e8e3c0b80c16836c091730fc1b45da0614602001b9f58edb0052ed51248c268200ec2c8320771a05218238e098e20948d724ae2def84f182e29792eb3eacb96835246c2d502005118098123a30e6221981db6a80644a0d17120edb200400c3a57c1c35d4809aa8a70e23e486a22000a34a60755f6be11baa446ede0081520021081f0f46d200146e0e5620a56a2dc5bcae55d9033bab6d4a8506e0008003d36725347733a6700400060e5620a56a2de57640ceeadb0a04a1b4b694c400319202256ce80f8153b2694010001dce880814d001838818502508090012a672008001790d242c1a82f148a911b801084104730005638c96a2de576b6c28128406ce19cb6a0000401201a098e20948d724ae2defb5509e305c52f23247d5972d06a48d85aa0400a230e5ba30e62200c8941a2e241db6400801874af8000a34a607599e920a7ab256289028b302caa80422d20018381629605276157abb1feb1c0400373e090460a340c2ec3687e1b0e391324d366514b417271ad540007529e0a48009346c5d49ab9051a00146a485305c4fa84c7101009a9757200b4180c271c0a859b8c670ae9efabc2924243a8aa3025ed63992246014461cb7461cc4433059408c0c8941a2e241db6400801874af83ea8d91b883000a34a607599e920a7ab256289028a035a4ce4278c1714bc82638851acb968352000a343accf490ac5251742ec2499c03f2f8e18b987e0da2edaa8c20243aca9a073782246300e2263a071abb34c044db80a5da010af08b73e9810e38e0005303accf49053d255ea01236814c624481456912b2eab1cc0823660000faa3646ee800808773c034ea8d00ee190e70846080680584c710a04201b7014bb4d082d060309c702a166e30910dd01cb0d7a28a6e6898d99452d05c9c6af23242c83b02009a0ac8a38b6aa05d9d339670a70d180858ee7c1208c448789b8019128345c483b6c8010030e9,
0x15dae118239e46274dc68121840644a0d17120edb200400c2b5b82d50185ac970087460c8e882b6aee7c018216e6138281212ece400288c27cae5980a7078c208c00b166e304e06d0fc361c72f23868595c3df21c40dc53551921c42e25946e0014694c0eabecbaa7b004b316588b4f89ed531af550001582d75b2b6d6a0090a2e78010000226044581908625068b89076d90020785aa5acd68056603c48b0c7046d200a1750ec08026b9e0162cdc60170182d0880db048034ea8d00ee1917588c1761b43f0d871c138281212ece41aab04000a343a82a1265d56a14f564ab881ba30021092928f57ece4010006f05347733a6e20400028dc1cb5d6a2b22067756f05073c008001792a40dca101d03c2904f8010842bc4380051b8c96bad4564b78282036e2e10060211a6b61b88de2d68a00028d560af0138ff6e60213aa2500041882100716be9c20e35f42d4b592e000779592bc04ea3c80b7016a8111b0000ea24ca7ab2052cc1c200c1c6be85a96b25c0200188439c003072b257841147abb20409d7c019014bb5b616533410c4a0d17120edb20040f005c5a1101b6b54060212d66b402a061460014682a058ad95e2bb206bac4e06d0fc361c703c610460058b3718bc975ab87be43881b8a5f070daa9561921c42e25946e0014694c0eabed58ab930a648fa8a17180fdc31895d643881b55714ae40028d0eb33d7cab12e8be026388252285ef84f2be74481b557140b4180c271c0a859b8c000a357cab12e824d5c84c71057c168b37180c06138e2627457510e7149195ba16572f7c0028d99f33524aeb460285c603f70c131c432e5a0d480009451e5c8ba176124ba918246312131c426d30a648fa97c142e301fb8665cb41a90d80fc1b44e03c61020daab8e0005303accf290250a314e0a288918246142e301fb86098e215cab77bebc9972d06a40003accf128248ba24a3ea5a49600e2263a071b700640b8a380d,
0x107ee186084f4c4e28501042f2d55c600051a5303a97334ca909f0166ae020019aa29aad01c1730fc1b4ac9443ee2246300e3c2929a4b7c3068dd7a873110064218946c88c8e32ed0081e47281f02a768f290d2064388e93826e2b8fa8004f86981e92600201dce0100dc20cda9462785d0708771a0521820b917851dc783c6101342392514c2e010076164e2c3e16f71c0fce9282714e18501042f2d55c600051a5303a973560988369592142d80088300e164fa8b90401d85938b0fc5cc1c31734a0080033a188e39aa8000ea5cc4a9512508089112446e0087891618e0009612a250eacfa8021e2458638ae200000962b055cb556992a09a4a1019da6d86c5561f84644bc571006f01100028dc64ab95d0505a6b7c2692934c82c808f2510de00080713e549371184f80401093e444c941e30814e1002638865457c168b37180c0611313a22703687e1b0e38fa9c321ce293db5357240daa8c90e21712ca37000a34a60755f65e40f8152f269931a623b4003190502569f1049bd02e031e901f02a704cf0df23614090976720370ec0c41b46905e2b0278518daaaa306e3c028166ae4f8750ef01000cd514d20210059b8c4161b95a0473421d8100b90b245800aa51a8265663557160e06138e000a343aab01265cc281515acb509412a4dc05c062bf1684406d8085484f80b3574dc00c3703d3aa3403b8e14acb7db600a5da064e41f7128345c483b6c80103ca3c33c3d80f98c552764d2b0456811cd08760402e42c8f10024285b0020009f15281537274d401452d05c9c691b0a0484bb390744310ac86d0fc361aab8b070309c700051a1d5580932e6140a8ad42504a8922cc00a41c4c0ea1de000152b7058ae880aa403eb7547aa4148704cf3445fe6bc0088a1ea0014684e408ad4282d45b0b80fd1234f80080037834a3700f815620d0c03a8e676d200a1750ec080268ed674dc40880d3aa3403b864334595b600a,
0x13dca740028d55eac0148d14648d005aaf0c47b43c0170181943a0900b00141302b49400dcf8241180f1841e5064131c41297be698af8c165cb41a910d206439c50a61700803b0b27160fc68b86140411c63550f85bcbc80051a5303aaaf576ac52cb572280008310470e9280b80c3da1942c00504c0acbf8da34800157e0e058a2880a3701c785252da5f86006308937881c5d86d0fc5cc0926301a4998215a28c4f0ba38f4c40c860b8a00ee380b80c0ca160028260565fc6d1a446e9640a2b1242140271c6012231b600a5dad55c8239034495c58000221cc441da128d900200051a1d557abb562254baad729eacef5298468014132340101b17d00373e00157abbc1c0b159a962044011ba37620108052ed244374071e1494b697e18002e0303285800a0981597f1b4690002af576ac7192d75a8b496f60e058ae4700091b4140942db20298c0089f2a43b07000051ab50272985c214094a62004000d28dc03e055a184251ccec76b384f80015dab1c64b5d6a2d25bd83804850202a39002db2508dc3f06d176818519730248dc190c17140349330400e0440282605688c0b80c168230880db048e39aa80051a1d557abb562254ba94f530b84281034b29f4ce9f511608c002d75a44b1598090a28e40089f2a43b070369000a355dab15a8b782760e530b84149033bab6c282370e81608a2c7000abd5de0e058a58148ff468020d692e0a6b1c0299a2cae100623447234c01b9f000abd5dab1c1c0b14b2bc38cdb0f48c5310851822d12eee40263884da718b797934c7a117a2e1aee2c0028d2981d5588991a2345c483b6c80100c843000a6004004bd47681e3083cc4c850b8c2ac965012ec308749c50a6136848e219337643dc714b6aa1f00014c0eaf4d588992ea718042eb37443dc712e0a6b1c0299a2cadb0052ed0323a44a0d17120edb20040f0b55c200c4688e41300373e1b8a611c2eee40658d77164d10a304,
0x1010a586ead801cc9c6317e38e5900c93d680029768040f0588cb8e402e030df16a3e4734028ea22a68c1081b000ae95702c1feadd6b036066449a8a673b699932a646a82355902c0ae0003a2d35febd95b14f436e7d0d800c1c02482ad320e3c0040050d8be95201b02c92801800c1cae9572b75663f8822cc66839c1c83c6102981a104140e304d82c0fc361c73550005303a09329c51837abf6fe0d03e30c6a80003a2fb5f051d5c867062449a8a673b699932a646a82355900f0d40003a2df604aeca7aac01c44c740c61123cc398883b4251b20042a8228010b62146ec87b8e35ea9c030ad5467a8ea38d1fa5ddc837a264285c61843a4e28008072f2000af0d7716a190a3044f8044be00051a5d44c9a66d86c555a3225e110fa859000a34962d35be4a8259792021881e3083cc26d091c432652c5f801544401caa167bee74f51d471a3f4bbb90532e84dd90f71cde80381004206c990a1308749c517c07ee192c87c14c5bc263884f669936b2e5a0d49440a02085e5aab8c000a34a607554a08026a490ec2c9c5b550005303a9462945d5570954b2964320771a0521820f921a40c8738a4921f05303f50e5bc263884f669936b2e5a0d49c30a02085e5aab8c000a34a607555ea201e3083cc4c850b8c0c2c0d74a4572a9ed0b3df14c26d091c43266ec87b8e296d543e0002981d5e996a2d85b8b917555e26543a14310db11934a18ac101fb8618257dc50a071800146cce2e29b494a6d7bed54000752ee9ec1e308172068928b80401d85938b6aa000a607528c528a717512a924071a82c4029768046dc1cc442492540014682d8bc4107fdea4dc5e0f683b5e20380232711cd880c8434c6001469041fe75ef5008492e5124ad6076bb4020e4680a2c001041fe75ef500800a98c3d2875a6000dc1b287a7b53a1ed02ecdc3287401000c95090001839c302d20040a2fa3402e0316c0650e8161250030424f9631c9,
0x19a4bfc3f07e6aa0017f4d32d05a1aa8005f9344e19c36aa002672fb208411aa8005f533c819036aa002662f9404809aa8005f13343b0766aa002652f7564ba5aa8005ed32c891126a20011121e44888113228098131c40002d45c0b616e2ec5d0b903c078c2000148294518a71502980fc1fb860002484c09411a235590000e81c0372a8216cd40a9282944440084203c003192bb5bc4a5db85046cb792a0f41222548d00100e0785baac6f0041542cd6cccb520aad2d05c9c688d564b30893514ce8d8f10de3b699932a646a8cc0681d507ac10819d1278ac05e0d225ae3c1f8a130ae31c30c109ead1c535520c3fd14b1911c0384baf3466b50b1819026c40b2aa0108b599380a5da0102216402e0309b1ca3e47348a8050361b1129a302c450370002525cd5baae514acc7fb2a002888038100121106a1180e24105038c6aa73cf283c610554a911721a4c0a30ca0eeca879000252aec4a093604ae57c29751ec014abac29ccc085b3502a4a0a511116e0c433863002aa1669e73a0905569682e4e3403a5f4540f87a091224d4481095232ad5aa2bf57259c738390fc361c71fc0b44105038c6aa235592cc0004a55d893604ae57c297600ebd4a94e0e8ca99a10d19e0a01e3080d418c2e82501e17033000576c097c2970e2b30840845acb300060e56eab8822b3574c940b2c573e003072ae5144158b80e18c5f8e38001c0a5c6f293006c4026388252285efa3108e6843b355716a10e9b8d05a0c06138e0542cdc60005eeabd482d8126bfc008eb0521500f0310502355902c000139dbbb35fec0825074452f597e33419e0a01e3080ba03c46ab257e26c7d000126c083a14c29cf5d7a97e38e065a000e64eb60052ed0080189e800514a4d4b2eb078c20d5b140018c89494c29c528a82285be07c800e523a4e09b800408ab9454835ba008978f122c31c0012c5144a9d5ada6b8dac9601927ad003d03b3ae758005ea,
0x143c888382260dcaf0263494cec3986ab6578000ba6324988a1aa8081e0260838de392000832ba5604101496b00a14cb58000551b416395578d50041ad25c8a000106208e50ed2bc27684c708b10018c96f174498c0c37894128d90021da0017a804298652251b20043b48c8005ea010a2d68b6c3d22c99490e5a2ac4005ea52e264b8929252f7daa8001305dd5d2ba7be0012697761ec3def8004965dd5c2b87be0012597542c859ef8004925d5a9bbc7be000b9898496add5bbdf000924b9b51772f7c000982e29250aa156a80003a2292a29a13435400089ca8ab656cd50002252a2c398735400088ca8b49766d50002212a2c3586b5400087ca8a674ced500014f0e889ced9db6a80011294f4cc999aa00044653d32a656a80011094f4c8991aa00043e53d5aab56a80003a22529ad11d935400088ca6b3b762d500022129ace1d835400087ca6b3775ed500007429688d983ae6a80011094b632eb5aa00043e52d863ac6a80003a149442c21d5b5400087ca4b04618d500007443e51cbb97772000200899562ac5c80009b0256001762ece40004d81265d4bab9000100049a14428c10003fe132520a43040002566b92624cc10000957fe754eab04000ffc49cd75e6e1dc78007f8264ba17471e0004acd528e51dc780012aff5582b071e00049bfd9aa43c87b8e000fec4c9732e6e38004d212afe86c0d871c00269093184309c70007f424cea1d471a001fc8995d2e15c68009a0255fc1722e4e34004d012674ce9b8d000fe0498a1142e30003f7132abd57b8c0013384abf6140281c600099c24c598b3718001fb0933a4749c50007e82648710e7140004accd182305c500012afd4e89d171400049bf599a35c6bb8b000fc84c8b2164e2c0009599649492b8b000255f99a1342e2c00093996fcd4ba976aa0026c305242485aa800609364680d06aa0026b30359ad7daa80060535c9e13c6aa0026a301388711aa800,
0x107e4c0b89b61943ede336d58a4045f81f6823948e93826e2b99480a5da01015a463409a0018090e02c403013160aa0920921146498e8991a8001452af0e8be97baf95fcc0581b0445213569baa5ac6bcaa329014bb402002000040048060263d87a8005144a8923b8324008aa329014bb4020060262287eab116c428dd9736f44c95798421c6bd539ea5d2004038595b40013e0112f857859000514264ba904174a8cf52e91faac5bd13255e610870010b2a1cb79045ba055b70075b40013e0102f80f1a934a5a0cb93db7032423459989652029768045cc495590205e4024030130001d5451506e6014130533b4e7ca611c5620ad230030dc32c59000514264b9b700022b82c80009d209d50505a6db83a0585ae0141302b48c00d1b88c09a0fc5c0a51903dc0060e5141d4a83cf5e4b14c2aaf056918018cb164531caa7b6a4b419708d16662573125001839452990ea541694cb32476801b9f6a80996a80c1181381f8c90e240c4e06d2d0308ab94538674c7d8501a05d5b7000c1ca643a9501289226798930a649792af11a62400075128922678926dc1e81dbca790002f51041b66c87f8273b87656e01f5b87d8002043f8809004876d6039108a211c24c4b8e8000a39460096d2564a218c4103bd7d1cc58aca415a4a0060240f8e523a4dc369681b0335758fc3aa0f13d8475ba0545700100e1656d0005a29f06208317208159125342002f52b22081d4a896a2d85b84a9743f80217b805396bdc0060e564a6557826058b15cf8093447313b00051cac882a23010b151197f2280008328a70e919792462ea340280fb652495590201eeb441108200133d4724a0ea535b32f23a670ca295724aac8100c800133d2424a0ea51db103f696ae431268174204243a00620a043aa8000143192fb51cbe0a4229406ac8373006041d1afb7b0da0b053034000bed472ff290ac837b5707e69dbf97b1065e9540005f052112051,
0x10ea75d9a0cf0500fc12b4b57218c07aa8000a5d7c300604beca706e0e87583d03b3ae028f01d600c04c0028a36c375791030b41205000b4389300028a05a5d4280950968a437ae61bccc80400301201809a7730428c9f86b2862d4cc88715ede00127c4be8a81b83505e114248005140b42804b5b6b5d0e27c4380031902d256a9c010006f02183f86903a0785209f0018c957ade5a4b509505009a8dc3a0585ae0141302b48c00d1b80900c04c0028a55e0b149814124680bb0d0000254baa290def75822792d00e4148d80240004a9754521bd6d24c078274a41046e0001451702d45b0b73021326edae0f441c6452e8b772e029768043045480103741a480dd81d4ae250522fd00201d260e22e63f9588595b40010411f41e3e45807d21c0fc981712c25d0528ca1629a07b8700ea5b4478b2550b19aa81001201809b0f078d49a52d065c411b808d16640c932cd000a29578745f4c0d052fd63c9f0006325aaac495a084a6c813e2a724088d4393b4bc190ce22735e01d2607d21c274a41394b8645c195a4149e4830ff5a8065882eb64e9e1040bb69eb145382b48c00c0483f1923544e1701c45ccaba5b30cba59a29333e331578fb6520297680400c04c341612e8d548235811e2c93d8fe562ae987800514abcbb87158c0052983555460c0004e098b696e92535e0080001006e114d7800c1c1316b10551eae96f928254491539f84ac00403b784ae2dc00632098a5d5d2df252a1cfc2560028350630b00004079000c1c1316b10551eae96f92a248eb8d7aa8248248451921325b43a9af5b40013e01c41a350901bb4d0001452af0e8be97baf95fcc0581b044521352635c4f2828ad22772e88d6324c1f22c03e90e078d49a52d065c411b808d16640c932cd5f4260ce064398b1453a5a07e4c0b88a51942c47b87055067d9480a5da01015a4600602403013000a29578745f4bdd80b032a12acddb680385683204e,
0x11540d9c4acd24ce215438a5e0b68002a7022a4c46b87572d2db9904000a2957950578bd9492fb29cbe18028e2eae2d730235b40000d1a1664a9c088ba0680014502d2a0beca728e2ea2542586f714120408ba5fa7fc3013a0500fc1280f696ae4001500e8beca72f8600a39812d644c1c5c48290a82a154034174bf59bb3b6f8340bb0144e4dac0a8dc0046081b8450926fc5783f66c5a06c01243808c0d1a15e0b68002a7022a4c46b87208d2d5cb73000a2957950578bd9492fb29cbe18028e2eab5dc42725260501e02a3700c0ea02d574abce903306caa1c1968184e15c98211a61450a2966f8340bab73000a2957950578bd94914e5f05198014a51c24dc3871230cd1868005aebeca8b860682e95f90316600049a8e29c1d0a306f70a7f82a09b098c201fafd3fe2ac302a8000bfd7c300524538a8074294519132280dce0d540361541c85600055ec157b2bc0e889dbe002000269758561001ac9f8a301000c04a7a16a66443ba020a25c073275b0065a000a5da0100313d108420733684f852420b430840743481e0000b5452d75b614026ade52cded7598b1001580118d03e0548f3a26f097cf1992000a28952db0a0136471fe2484990136846e034ea8323a20041181a34201c00632254abdd51750942557821c024750059d20000b5451750a012c49a774a8a40830ff72e0180980a5e0ce442802000de0a68ee4e4059230142ec340390ac0307680d1a10109dc5d0b51bce60018c3640cc93e01105cac00002d0def4ca72f852e541450052ea14025a2844ee284ab4163cb7c1f8a60f8001e994e2a18c8951750968a04a94c664be599277174901081e40000b437bd35f0a2913b8a51a5359000200053c1a85605e0486c16866c000a86322545d425a2812a4a0a4b1e38419c1284c6100fc5307c5fa1c41a1fc2ce1680006f5f6539812972a08a11331d098d119c0000e88791122844c5357eb7343400145228,
0x100e044860a9726024030ad0a2859be01648c09c68175030e200a21458c03579acd01e0941fb862062cd543854148a00028a05aa38a72205ae53049946294bdd719061feb500c8ad620bad9380a5da0106c9fe0c07108782e07c1ec0100035653deb9203fa0440028a254a38ba95029cb5ca60930e2528a4caf40613512ae76d0105a181d03c0042121c046b68002a7024750a78752dc2e0708250229c80b24604e061c40144280694bab2000a28169755ae24c389495bcbdd630334e4051c980900c04c28a1442c0d82637c02c918138d02ea061c420a000a281697529c8804987143c889122f64cecd1868000e854511b86016748818b311a4112497a61c9a9339a7692231b98005140b4ba875414bdd1190117ee1881b4a078004418070b2b68002a71882e4102b26a4b41971ad4f64e04339301211cd0ae724a8280c31c02c91813b8856cdcc46357014bb40200615a0014502d51c5d11438766833c142cd24c40da503c6a4b41971ad58c11cd0861096ac892aa84508280c31c02c91813b88000a2816a8e2e81d1ab8084f428c9f8570582d4ccb571084215637b00201d0e0235b4001538100120185683369c18559125052120261673f87f42d1db59a4981fb36696710a3ab94043059a0e70725a06c0cd5d63f05d034206d281e1313a22f4ea960560ae8239a14140618e01648c09dc40005140b5471740e81bd142283d08bd170b2000a2957974132c70d6aba11a0015e28e2e82504c20a4149ec662af078dc0dd9e9164001452af2e85b8b616a1328a01e02a3700c0ea02d3a41450a000578a38ba1761266b58e329014bb4020080060240301335a4b914000514e51c421c00208d6d00054ea4c038100fe219c980900c2b573833052150541681b0335759d60784c4e88bd3aa581582ba16411cd0afd3fe2ac3003f04a03da5ab9712808609c428eb34930aa06cac892aa86e6001452af2a0beca728e2e81b84ab87,
0x115ebc00b24604ee216d0004f80440028a05a5d4a685012a1bd012d76920357ba7202c918138187100510a00121287011ada000a9d608123a802ce92f359ad5d5420a0e4340ba8005140b4ba94e968b4849b0d20a25c073275b0c34818b3032d00052ed00818c1f8250ba03d33b7800201d0e0235b4000091d4016748490ac42e0240301342c9c80b24604ed200a2b26921440c388428a9c08a234140014502d2ea53849871604d5c1909f1480080017d29c88c6ba0257240c59800c644a8ba8741264a026a2828e99d6026719e5dc0100054eb7cbe94e0220fc1285d01e88d6313a0500cd39014726024030130a28510b37c02c918138d02ea061c420a06c0014502d2ea53849871604bd9a4afd66e0003a22244c8a0a6ac60ce0c57e9fc2ce168818b30c6bac542f50585a0610005141d049a2629cb7d8106f4f4b18b40c216a664c78811749e83180f5ce8008409e050aa105072158340baa1701201856ac442cb357980d5ee048ea00b3a49c80b24604e061c40144280053b8235b400153949212234822283fa0014502d51cbeca72d261ada020b430840743481e000a28952db5ae1410104d5bcbdc9f8a301000c61884210278140be0a82a17586301e0014502d5fe89ca6871200411812c63acbadc5818564495010c138851d6692671488d7801648c09dc42da000a9c08a0a4500014502d51cbeca70953fa2904f8321ae8095c80100e870091d4004de011ada000a9d3901648c09c0c3882fa5383ab480288515916e19099cbb9673fa205543730681f1c3011450b180028a05aa397d94e440b5ca60935ce009bc27202c918138187102140e81e01abcd66af51381ec1f02e21e711a580100e87011ada000a9c08b4802885159267618cc0fe88114cbdd543856e6e18091d44500014502d51cbeca72205ae5304994658c43c1703e0f6008d594f0669c81b01d03c710300ab4cec1173aa76de5a06100163000072886,
0x1038e7c122930d403da4845092000ba8714522614502c29e4a82804b5aeded9286b28621c57b780040001b83505e11424800c65838822ae25414025aba5aeb6dab8b75d62691b0644bc4ec06af30040000e03706a0bc091d408a124059d211a499668002ea1c51489851453c95050096c0da48641cc1057ba7c4bc4ec06af359acc40e00b3a4048ea0232820f98c0002ea24c38a8a208ab96914f452135a088764a09035880134bac3500f740e59ae0f4032d00052ed008018098b70040004281d03c1ed7ba7c0620a0006325aeb6c38a8a208ab8a7a2909a141da3026627108782e0c0244001751261c514add63013132ab54cc990edb570620a166af301abdd3901648c09c0c3880288500080743808d6d00054e045998123a802ce90002ea1d0498715140b586ac97065a0612021ae0c84f8a4446d2ce210f05c0f83d90316699c1983601028c9f86b1001585a99910e5082280216edec091d40d20740f00b3a42108433502a4dc9c04101abcd66b57550c81868016303944339301201809851428859be20a662340ba81648c09c0c388564a5c46904342068038595b400153811000a28169755a6ccc1a07c57e40c598000e824ca714c0dec817980d59a9e80f01d0043d04287b07ca608c9061feb500c813620bad9380a5da0105402c2d030800b181ca219c98090441440c21442c1840b24604ee207b8070b2b68002a7022aa01b03358c8299da33564a5c469043420680028a05a5d56994d61a7108782e12a244001751268a437bd95baa61be01648c00c618d02eaac94b88d2086840d385030e21050005140b4ba94d44e8cda0b4056c06409a98466e5c052ed008089900343fabc03a999666b11010c120628005b49046b68002a7022aa01b0aa42c9c80a1761a0df00b24600630d5912511ac34eda0a158061c4104000a281697529a89d693855d62a0161681b00490e18d216074069d56d60546e0026f00dc22849,
0x1100158a104500081026ad75b68090012371aac9a434e066000baae179e1d114ad32a413132ab54cc990ed83369c185c38d02ea76815a4a006e309395270c02ce9103166ac9a407f10ce340a2140005d4a784d0e024d01b8b00a230130240a61382800029ec15ca8260eae1dc3b8c24ee2ca9386016748818b309a000ba94f09a1c049a0355ce35689a25a60030728b20ae3001000692044309ae282d200a2145640801b8351001ac5d86d2d0308091d408a508438a70e240c5980b3a4000ba94f09a24d01a8b79c1d5c58ac09c140bd80029ec165a875714b357980d5581047332524e15c161681841881a103166aa00017529e13438093406ab88207470eb357980d5581059a81525052888b254365a06106169c0cd593482826b9698245a21881a103166aa02804e152960702322a41100a2146f0070681750005d4a784d0a01c1148932a04a5bdacd5e6035560411ccc942b82c2d030949b9f24e061c406f0aa340ba86206840c59aa86e6000ba94f09a1c049950406a28a932504206c35880134bac43ba072e549ae00a5da010030131e82dc0100014827c191d11ccda13e24c55008159125082d0c0381c03a078069d510a0f8172b00005d54504d0a0411573ce0e08a56b89568215014857318510b40d8024cc5bdb78004001a481110a0740f00d3aa2904f8323a208ca083e05cac16692611ad05cfa930989955aa664c876c2806809cd50132d50180919480a5da0100301371041000175514b48a784d0581c5c2881090188808bf206280058002ea53c2687145225501ad66f608cc0a7c0018c9572d2256d248289701cc9d6c163032d00052ed008018098e42802600b80c26c3697d06c3e06603108109040c5000504c5ac0186a01ed24ab066404304469d2016dec008235b40000e10973e090001750e28a44c28a058b48a784c254e0c0122a6f00dca688764a2bc040035480996b0570a80a4b40d811a75009357,
0x13100f0998303a80b55d2af3a44d03500f0d20740f031050b357984c4caad5332643b60802580029e5d0388935eca2826bff71cb357983d01e1a99283808ee30120400780a8db8303a80b4e92ba164000a79740e224df928b43213132ab54cc990ed8501a05d419836564d21bd88d5623f4d081a00013570ad329ef74ba8e52cc5510c80200004093a7f1529607b0df1ea1287280009a80c28a61114c080004d0a2b80728ae1ca07c0aa612944a01192f5a211045b78616ce8088002ea134492027160084283e05cac00e81e01a7545209f06474446ab11fa228d2800022000ba84d1244a89430b0043d86f8f50004b095128770695c736a000045948060a4a94c4b8601674881a592f4999352b534e995a98b37168d43fb480288515902009a695c6024616e400017529e134380936f6348968081dc4694c03e0f60140b24a04c1b17d0031da0080033a022e2dbd96c0989955aa664c876d1186903a079c79a57180918586206840c59aa80005d4a784d0e024c3a39059abcc069522062ccb40c20005d4a7870126411570745bee3db4af814e1c500b8a2f61903bb394f8e1c681753b400d948060a4a947c04d312548b40c234ae301230b59abcdc31033aa0340f01d6d6de1c681502202ce90123a8e2da98b30005d4a784d0e024c2820071cc94120570581881a2a8558000a78705f6bfc822ae5bec083a15259abcc06aac5ee048ea02315cb740aada000ce9928570585a0611a52a404412014428e2c31034550dcdc300b3a440c598002ea53c26870126a2985b78094649c630b0006a99d000c6583970a0220a5486912d010ce50f33a02e030328741201608d2984aa8e80f8dc3b0dac119ae282e340a811016748091d47168d54987f2a40510a0610989955aa664c876c028180de155543871a05d4ed026056928018240005d4a784d0e024d5790434a07c0a9d934a0080027c744003192020a04a100122248dadb598a,
0x15da011c42234c6b740a81001201809a9356449446ba32ea3400002c514f598239b5b40013e36e00e310418b9040dcc0028a904bd83aa631f6ca4052ed008088342a80403dc160a8000a297b3045fea48a6a4f73c03131a4f25a02013b8862ea4dc71061feb500cb1064e0297680400c04d9602153ebac0028a058ae95c027526dc00b80c1c86f8a00981b46900060e058ae813a97202cb08289701cc9d6c163032d007214013005c9b0da5f41b0f81980802800296b04e0f4ea84f3a20f1a934a206e6ce214766c5a06c1bb5a0cb95d27911ae8c26294486b9500201340e81aa01b5aa0319480a5da011c422362e024030135260004928a29c0b03a06f608530a31e95d6591270e42803c00296b02e0305a1101b602013b8862e0240301354806c1eab452613ce8838078cb1c79d511a0c1972ba2e60004928a0585d1fd9bb07e4c0b89612e8294650b13761347b87011eaa0343a06a806d6a80c012ca4052ed0080180981648c09d8e3884469ec7f2b1078d48f48b25a0cb882370000249450997460fd169b62b81387d800532af4a83dc7402350a0142f80004a0515c05d56e1785b805cde80e008c9cee9f300077882295bd4020138ff3ad1a1cf24f3e605c060b422036c02a9f1a45440060e058a555c10371c93cf98170182d0880db00a348a880862ea90132d602c91813b8872a5a061001046b68003490660d80381071c2443004c4caad5332643b60808d03a38843cc39061feb500cb10310c9c052ed008018098cd0780a8181d405aae9579d22681a807acd5e6e4012061096000a79740e224d452f672c9514836b10a008003780381aca18350ac0bc148540ae000a78715fe8a495050096a556e2b672ac941c3170800f41e02a3a4e3cea0bd3d8ae8a4000c1c5d049aae514ff9c82eb19a3f0003fb514ff8b8b8f38843cc39061feb500cb1064e0297680400c04c668601220f83d802000d24080240c20cc1b0b7,
0x124638c8185a0902346116828e7104a891234c283d8855ec909571b35f6a297a2c301c0103c0dd2441cc44000052a3404a8b5f8bf83784e2588a7072dd55e53d5cabb254129702d651e7759888b004005518000121389612a094b816b28f5b048893124614005072a33060002712c5ba4a8252e05aca3d6c3b55ecdb0aa95b4640880028b79ef45ed94d5e4aa0921a00001d1eecb5608b800127f1ec37c7a800258af4943b856607d701c1524a440020457a8024824e00a65cb124e2c8b500700418c5f844ad100c7200b24a006e301081b000add4928b55c1e80b80c168f35e607a076acd85008006025891a80017a8820df0587716a00e0082884709354a5f844ad100c721b9800524530a80754e00a42a2a805813132ab54cc990ed80029ef597fada0e8785b586b31650c2b02f0018c8281240964a1492b65b6418838f0010c5c10aa45ac014cdae502c91813b88000a2957292574adc7f80e008018ca9e15e43fc832705ec0014529400a6587f9061e8b500cb105d6c9ccb364008018098e03242680122b10a0d43d8005144a9d9bb463620035ae56d083420831050b349323a4aa269b811a074014cd96b0065583339f048008003490382141f0910c0710a38991a82904f98e1808086088d746e59c296e0ea13549800058a28a7ad25b6ae9148715ac1353b33107c005beb5704808d6d0006920700028a55c4115d3025a4b6c3894f452b716ba751b4024030ad02eb64b19363e0660042c84ec9d51286c0000b14502751cacd3c0026f07640f815316628e00350ac0bc00b8b0d69e003812046b68003490200854f293034684dd8d811ae8c61000058a29492b69a4bb44d080616004a180009ca48491755b64a82848a4f02d01081767a590f933c49c0218da7854866c8a8ea0000b145027574a495bae507e2e06404d000ab8a614a2a0f3d4a279376360b402c098a5121ae5400804d02a80d0e81aa01b5aa0319480a,
0x15bc1289405016856806062068c4dc681510802001ad31dc3b4120026f03982086903a078008421b6029030480b440c59a7c1680000e0570580a41c968184178390d02ea000148090de53d5da295bc24c882321c03b02200206e1241a85605e0014592c5aeb6d7092a09636c011531d622c7b0df1ea12800009258add6dae10a22d00b80c1684406d800c1c0b0ee1033e47c8e69150103c00b936394be84c28b54000014abb20c778822b356e771c915a2760350222365ebcc4d82c14c0d01204c2ce168818b35c884d330e70725a0611db57e780052062b43285893c55025000070052a3404cd7410790e600051aa2ded94d3c00398aa203c09bc0036340cb5c4c28c2d4c941c39f21041c201cc3c80fc3203d0780a8e91af3a88505e9ec0000a546950126ff8bb3db28c520a560e2e8811790f8000f6ca6bd15167311913571e314003fb802ff8b89af54a2080028d0121d44a1a51e62246310a1140050726d124b80270fe2d24b00727353444c740e302e030328900b0928398882728445da0614602163b6c00c3a56d9cc16a81144923528190711914ba01cbc8000ea5b44a20823e83daa81061e3e41f9302e2584528ca446bc83808f1601f458aa84f60f08e0533b400d698213966bc9e3525a0cb85910e55eba4b997434c875d1ab111a49800070052a3404cd7124568808bf002e75212ae3669358d2fa39458d4cba141c60d369692584e5088bb40e6f0448c601c0103c1131d0cc4c3007322568321790001d44a20823e83c7c8925c0138299da240968538cc0e62200b80c0ca1d04805849400d69b5a5c884da6a5d3f25b54a03f2605c4b08a519488d790701601f4588e2550d55ac08f4f63f98783c30a0003802951a0258196a2d85b9f9bf57ecfe1fd3fd8005d0b828b5666bc451a535e0087a0850f60002712c5baaf4952e052ab69da26d4ae0744a01061e274a437a23e83c3e90e078d4936ad065c6984b356,
0x10d49e5902a50e62200002951a02437cd629824d312322ba0880028b7ba5351bab31161280012c012af5708511688dccb9620346853e001094acc001cb0647451900a40c1e00b80c37ca30b51a303014ced008006b4c7809820e2d03988859a6d90b00d3aaa801e2ba5142350ab525a0cb91000703800014a8d0121be6b3dd4521284922d4c422c0004e51a0256a2e15304a4e59ca5b2e656430639608400029c1e6d81fa2d36c000a814c28c539ee2c31a01c82f176028000378952ea8a5702a04f8128760db00000145e325b6b5d7084b5325ac0183d3aa13ce8ad30dc0001480912a5cd452482682581e09d59a520d300051b358b516c2dc5c04ca15078d496832e13a520d30964da1c82f0ec1c08c805206088a293e2150000405a073110920270533b400d69824440441562cd0c813132ab54cc990ed8940000a5468090df359ed94f4f20f4ea83c6a4b41972ba4f22340006f5768a5ee8922e0c104c26d0920dc010350ac0bd36a89078ae81e9d511a9bda92d065c5b43a8593ea0014686f5768a52512c1245c02592a250a288185a090280058000de8a44a9755aca241e08f1646984b00051a928b516c2dc5c17b0994de0f4ea83c6a4b41972ba4982340006f5768a4491705b426136ab3116129020000121bd812bb452928962bd7ba248b805142aacc0001c0a67680188b0948550ead30000a4048da0dec0b072bb4529296f3dd1245c0250b466a0549414a2220405a041002108000291b58395d9045bc1282821d66a0549414a2220705a0410028118080005236837b02c1caec82229494b79ee8922e01297021542a8754680051a024491714400f1a92d065cae8591a14f21c82f03d3aa5680006f604aed14a4a7ba24828ae02e08101e3525a0cb84e9485b825846800604928490515c05c04a15a01c010d41dd6261e40f815476479d10080063b8768e60820080027c0201a40e81e002108000291b58395d904,
0x11325c510044566129688b40004b028a8b57ab8504083446001148512a27ccaa32900c04c052065660000e04a0bc1c868175396001148510de2515ea8a3c8235d1800128a28491cb0020f92a00009d235da8505b82206d0170187ccdeb3e41202001b9f71c6d8968d20000a4162955701cd4ca4c512b199da620e622139a9a38851da70f801481959125420791010c1586570272d2034684e5807064745d02234f82d0000100a676801ad336c050bb03c574a2846a156a4b41972202ea3402aadb410aa04a0000e00a5468094f2409049bd02e0306d0080067c86f1c93dca75200952325a49600e5a8c1535ad31865880520632e2a8000290123683794d1c0c02534a844e9882626556a999321db5aeb651181a342a30081b6024360b42c70e62216683c574a2846a156a4b41972204c48dc052061289e40002951a02437cd67bab6d6915043e003191501245d56922809452d6c83f3be779692df0018c8a814c1245d569228094538a52d70467d400001212c2c006321245d56904a2504a9691f52a63ac11800258b496dab7250145640082a2a90130be03014ced0035a66d84f0670ba4b469102098cc0c822d12a1181fb361f40b0b3a2338851c738390000a4048da0e81bd8114c12a8a17fac701c0106c9ac4067f8961695c6000048da95f2c112a2d0989955aa664c876c000744512bca796709859c2d2663b60fda5b340001d03794c6008a0a414643c8817d9fc09859cfe05a4cc990edb3206840c5000b45a88d3e0eb05e003190740dea2ca60952ea8a025adb51813132ab54cc990edadf2a00080027c33a0dc1a82f08a12511800c641d037a8b298254baa28096b6d6ba2d532071262895400f15d28a11a855a92d065c88116a6246e02903000052a340486f9acf7514a7935880cb21cd22a03939a9a5b637491163394be96928c2d4c94310342062cc040f020ea90130570585a0610183b400d699b60de15468175,
0x1290899179e6068c74818a0016b3493289000b814b97512ab591314e0de8b9022bc0989955aa664c8138002bb0a2af57024a2e02497c3020e05211314f2ca668b2b84018d50028d30a676801b9f0000b15de0e52caf0f403c42cadc001762e05b8b616a13092cbf19a2cae100635400ad40648d5198abc4e0260a676801b8c09cb0d11958112a78021131d0b44b80e22e655d2d9865d21a07f2b138c4f10a88f0fa4381e22e4408bcf40b22fc025b623200c2b40028b5765d03a28d51c2654106f030769b680504c9e56882b494e314a0030120fc5c0a51901c1119cc1622c1540005161d146dea606bdd7c87038c718658b2504438a611c5620015de0e52c264b997e0784c4e89b717a754b02b05742c8d08005165c8ba09518c0386317e0003806f36b53c059250034e6084029972c4944fa000054a2d5729857a7750c2d94d27d40034902208c0d1a14300015717212aad82895f59498d6e815564495aa2d5018ca4ed01072280860b972bed706280a40c61c81b4a2d0bb40b24a0069cc10a9e5d63f1349b70784c4e88bd3aa581582ba164684002ae2e42555b0512e8860aa32900c72005206566000252180002555b0512e8a29490745f6bfd5ee32448b4d652da5946041180055c145452d24d2af1010c166ecec1b033402179aaa450582a14d336436ac892800c642555b0512e8a29490745f6bfd5ea245c0b4d0c08d3a80e0590cb3aa0f4002ae576ad8b99a334605c060080067c80060e2080b0801d83b4770ee0023b84750c1384d24dc000512504b0954835b6b442208b000145459295b27d40034911608c19b4e58ccecc785a550209688220963e0002f655d8c828a8b564beca6ac707ed2ce214757280860a230002557d94829c5303a29a62ee30002aec1c41539b9f5f2724b58030018395d2b0052989540d5192331578b04581f48703c6a48816832e238ac44680057a1d0a48942e82492a188252314a4000,
0x14a64e52e0e22e61150692033e33157aa84722c88717413ad540830f0784cd6832e41c235250533b400dc60211a672cba8d0000144ba170128ffc3a2bc6084c0ad0533b400dc60211a61bc1f9302e25848b8ca446730588b00fa0003a2bc516fcdfabfd2eec0c37a3905632c590052980001509970c0a0b9a0e00adb511a9b2da5c4b08b00fa0ad250030481343808f0001d0153f37eaff4820280de53dedbdc2ee5690707b004c8d6c9e40d20752b93b426568492e0322974b09740784cd6832e12c9b4ba8d05501a0272393ac804350000200902626556a999321db000aec289742e053c3a24a57aa741e1335a0cb87f2b112c23579acd01eaa1110000a25d0b80947fef6c960744529295eb05472820f205e0e4000288942588a55eb050de8882f208000040371e40e4340ba88d12caa0bd80f0d413132ab54cc991110005761455ea972e8250b9a4a60489917aa80e2324818b301e0941609b45e5a06108d12c0015d85157aa5cba0942e69298122629c888b20f339a3bc0b80c37a8246d008006e7ca88d217843ce203a368ca9499ee53a13c6ba02598014132785ceb6479002000040371530707505b0eb052264ce8481021f0819b02d80c42613a2ee0fc4e2233840a0738545ea5a0612a86408886817545cd44598403a42344b0005761455ea972e8250b9a4a604898a714845e8dcf22c66761555400f0c600028abd52e25182b0244c1d0a6a226cc6c838903444d8800051128921254cf29c5203aa2e054748469d60782f4f62ba2900f4002bb2e85c1ff2010784c4e88bd2c0ac15d0b23420f4ea8005765d0b80953ace286817640259d6b92b428050858e66d45b10f8295c4ad9178fc50c8e59b1681b0049641f511608c0d1a15b82d00000057614404e3272aaf54b826566add6f1752cab0c418826c4d4c280d02ec050eb1c428e40c5022e2ca858e900b598b3493202182b70002bb0a20255eae052e5d4b82d6,
0x10be16c072211442384984e00053cba074576a3c04a8c57a3f80b80c2b41943a0900b092801ad336c1343808f1640f09992900c1496832e238ac4468fe3aaaa0bc86a2c217c2d80e4422884709309c000a79740e8aed47809518af414985238ac446aea3aa3e4342f359a03c001747b6a3dffabd7ba1c4bca011f8000ba2bb52eff8b083c2668816832e1f255d699b630a48c71aaf11a3f8ea80029e5d03a2bb51e025462bd05277437bff2b44402626556a999321db558b357980029e1d15d8090521bdff8931fcac47f2ba000c14bb8f945273cfa8590ea5b4478b2002a8d212ae36693513008006890f13723de3e4581865d2248d004e0009f1bd0070206d89025a14e48c718cc55e47d0787d21c0f099ad065c2582626556a999321db53a880469753aabbc6800029e5d03a2bb51e411462bd05277437bff60855db48e324605c060650e82402c00504c7184e9480fa439948061d2b145382b4941343808f164aa13d86809c3f958aba030768019712f2e301200051653de91742ee4c1b49570fa43849124484e04c32e900a584081394b8480cf8cc55e4ed2f130440684308752dc5682988f16413132ab54cc990edb290f0e116a80c6a866da79701c45cced003048138340fe562aa13d8b10c8274a42ba00053c823d22e85dd5d1796ca2fc6a0014185e40027c0018c95d2da5acb7c282ae5a6a34b09f550e17c2d80e442288470930b2005518004f8071bd20c23ee007ca9c3de000a7a295f2ae838ae05b0b596f85004e77404ad351ea30ab9bc112a7802271496dd051af814eda5b61e86521e16a8bb00a14dc200c6a8d3cb80e22e6b0d119611aa330aba5b30cba4340fe562aa11ca7b21c5d04e9483b400dc60211a672cd08b23a4abd5d0002e8af0bbabb2e2da5411b25a2088e59a1164749578002e82643a3d2576534b080569e0ad250030481340002a208f59e902879e53cad002000b3981092248b641b835,
0x146438022000516ee494a0c2826b8010f61be3d4009e2000680848ec000b87192d2516ee1042d95b47d4118005c24b16912a0a2788028533b40ad2500371808469a93000abd5e02c346014130533b45e40027c05692801b9f4c0a9da48005c38c96912b340ac9a403606600170a292ea1c56999a564d210db4905692802aa71a614ced003718090b40c22a63ac091d400400008ad930aaa0bd8ac0aa1bc681751ec37c7a84a000b855e05196a24cba94f30cb54060216520180980a40cd5069b0d7100015e0932ea1d038a8a30a6490427f1be128002e1258af4289790780a8d7a14060750169d201a4ed0983d5e63987c85e0e413132ab54cc990ed85059a44037855000aec4a30549453c37896078d49102d065c3f55889611a0004a176494b84490e63b400dc61710303987ca220000401205e0e413132ab54cc990edaac0a01552413c00053d5d86f57a25182b022200f1a92205a0cb94314812c234599030b4120c28005761bc4a17645214170ade29e928160e600a098882d10f2e340a86c5f400dcf8ed0480080027c6f03982086903a078008425325c40e0290725a06106206840c5997900053d5d86f1285d9148505c2b792502c5ae6141e352440b419713255e258468001285d9252d71245e57589a2520080003706a0bc22849002108aba7c090168818b30520e4b40c2396003192bb0de251148505bca28b88e6082bdc002bb0a04a96f28a5aeb6c2695746c2dc006325761416f2972524a4e31571f21e00b80c0ca1d04805800a060ed02605692801b8c04872c2687013a23c5907d21c0f1a92205a0cb88e2b111a5e43504e2527540014f7fe1d15d86f2e8a3c4915a0a6769070d311a92801b8c04872d751712ea3402a86f00053c4a2bb0de5d147abc252ba8ea9a3056928980623304d80b80c1b4a2ccd0c22d00b02b8ea1de020f91f4464029030060a4944421ce00a060ed0035a6098121855505e435161,
0x13aa3700100006e114249f615e02c501031aa8918f0112d0360469d420804910a233ae001450712505d51412a0a012c1d85417c3fc550365644944f13b53476c263915e27b41d97820a25c0700464eb600cb4000c04c052065d68355cb4b01e338602021822ac301c428e33c142cd24c75c0028a0e28a04a9485febed123890c212c8289701c01193ad8032d00030130148185521301a75575a0d29e5f51181169640c501d701e0a16692619c301010c1156180e214706cac89288d3a402c248370048ac1a85605e4100028a0e24a0baa2825414025adb44276c1fa230c6130e10cf0008a03a14828c529ed4b243c8894ba0d0040dc1a82f0247502284901674910a0d3c4000d00005c38c96928a2505d438a294442a40c388526431c980900c04c2395e42c2a9099e2000b48069d52b04189d83f04a03d6692608c0e8e21470b8199010c14d00803aa0f61668025ab224a72c002e1c64b49451282ea1c5148924425a02a0291b0048001750e28a44abd65b44199a8151fe418e018a31650c858690040001a85605e0031912a0a0a289404b5bca49572db42605923003048185c1904000b489528a2ea1c51484c79c53d07aeb15018c0028a7b4f5ca693b6722a50c1664641e0f90085480980b24a006e31ad0ce23e0c8e88cf276034eaae10d4ad0309560ae150149681b00490983f04a03d6692608c0e8e21470b8199010c14d00807c04b564494730f92482490b20f218834f1000418820d001c334001709750e28a5459d94645980fa3d0d67640e18a38050c0319572ac9430b8c6b4640738ab3220b958062102120818a00161241b8024560d42b02f0d403d6692607ecd92e13908c0e8e21470b8199010c14d00807c04b564494001750e28a4950505164a025c9112ab6d09a99022048ea00b3a400170975254a2c2589341eb357980d0500c40f01d0040004287b07cc616901c002424001750e28a56912a0a04a02520d,
0x15e6e41cb2b25d0db803add02ab693e17938a5d446aaf3da41400354036a4d6a80c65202903097710d540800900c04d119d72f0001450714505d11204c156180670c04cc33c141db07e09407acd24c1181d1c428e1703320218288c000714501d0a609520a414818a02d0360e59bb3a425c0028a0e28a0ba3f63da8919b0000e28a04aa8a5f6bfc8284702c91813b8834272c1e3524608a141b2e574e8ce9105000a2838a282e80b44ba0d3ae094da03a0ba03cff86038843cc3996032c400232700c04c0520619a7b4181d42740a166af311a7544baba02c91813818710abd10a28000a2838a282e80b5fb9053da2f47e0002e85d957abc130a5dfbbfe12e25c82819680038023275b00189e80a40c0014528f52c8856217e0780a8168002e85d957abc130fdcb61703da1440c388526e410a03c054e3d798303a80b4e91cb24cb3407a2161ed54080090448980028a0e28a0a697805c0f83d80216e1a40e81e00201dabb9f52643ce203a2326580c813620011939ed25688cad80b3a4048ea00d5e65e40a21411a410932cd01e884000116a866cbc2d50180259482201481919afd3aecdd9db88000a2838a2829a5d51300100e55c059d20247501d92901abccad92b4465e40a21411a410932cd01e884000116a80996a80c012ca41100a40c8cd7e9d766ecedc40005141c51414d2eaaecbc0012ae84c949490845e054293000a283894d44e4a94b82c5aeb6d6f0505247b4c1049426004039572f20510a0006a80996a80c652e2095a2302002ce900d024751c8009526bcce592659a0a04f178276bacf690512e038023275b006409b40044029030635fa75d9bb3b000a2838a2829af6910a334500014514d44ea38169ed2d01505f2ed1fea4c0028a0e289deb2925740b0bc2fd69867c1f8a710e07c0a9bf20a25c0700464eb600cb4000c04c0520641a1703304607403c142cd24c338602021822ac301c428ed0c0380d,
0x12f00fc1280f59a4982303a38851c2e06640430497904030e205490c6f09a01004b564494540f320c72c4b82f6365e1110c93c40000899a3da001450712ea4a97098570ae0c001751301c545229254b481614f25e0fc1280f59a4982305c0cc80860a0f0b23241d92f07c0b95826804012d591253da4659083a38851ce5897000a28389752544a5da97859abcc068280624a5abb9f01201809a9361adcdc3103166048ea221304124059d2192788002220226680a2143da001450712ea4a849897342b70cd01a04600038a292eaea82883b1001ac7f8f366a4a0a5111616104069d5716c6c1f02e5604189d80f59a4981f83b08c0e8e21470b8199010c170a068d081648c09dc42684c6b740aaf05b40015912511a25c821ed00201c088005141c4ba92a09414064acd5e6034140312ae3fd49b0d6e6e18818b31e61ac4031b07cc61bc2220226680a214016748091d43da001450712ea4a82804d12625c7fa9361a1c46a8c91e68880899a028850ab86b100c6c1f3183dabdc091d401674806af311a410932cd01e0940028a0e25d49505009a5241db250d62002b29373e0240301361a21ca104500453c0e81e5ee55c06af359a03c1280b3a4048ea00100e0ecd59df44625cbc8144280000898511a4108297844875c0028a0e28a0f6aeb1340bc94b5773e02403013526c34059d202475006af359a03cf683b4f8004bc814428000c288d208414bc1d700e04512226000a2838a2829025c1703e0f6008a806903a078879c469640c5983f12e190aba7c2f20510a00002261406af359a03c059d20247504690420a7b5119d72f08900028a0e28a0a404d44c13132ab54cc990ed83f0ba25d119783ae00145071450521ed1ed0025e40a21430a01d3382f0ac008001de6285f4a7223022048ea08d208414eb9784480014507145051c4b84c2745dd600cf050f557ba4716600417856326309af0025be5f4a703f04a17407acd,
0x128e00027071452ea8253b512a4bc6a96f4464bc00071452544bc081090799c30000e28a4a8afb25e120bc0290a84ecb40c225e0f015188060750169d21f21a07db2900c04c052061022e91086301eb357998712e40c599cb334614f68005141c4a704a764540d686b1fea4d75b3502aa392911e222104400290a84ecb40d837661ceaa2844218c078976f00085b01d03c0c4142cd24c2904f98e18080860801046b68001040660d95912500e070f68005141c4253b229a254cd03f04a03d6692608c0e8e21470b8199010c13340003894e094ec945150298614c28290a85a0611ed07e0940789c5eab357998712e72db98005141c4a704a764540a60943344bd0083c054749c79d417a7b15d148000a28ba0937fc61d66af34025e0240810f840c599ed25e0f01518121e7101d1b4060750169d23963e43415c12e00145071094ec84a2db28e615880044426e0e932718a334ea0190148180999630e001450937f85c4c08187101450a2937201b89a0005145d049aba2e64bcab8012d84bc0e09720872c4f0420620a0f68005141c4253b2128b6d6bb025765e1179ad3620f0151b81e4009920b61326740084203c6c0181d405aae9579d24904f0006322e84a8253b212824d6bb025bcaed133b725e7108798732c064e3a9e008c9c1d1b407e0942e95819a0f01503005a7487c868740d50132d5018ca403013014819c40382a6bf003968184a896e8153a8325b99f30d49f8b60310509f007acd5e6e404b9cb24aac81b033692a4d538104c07b40028a0e24ac8213b5ea00145074126c09ed14e7ae324c0a9354e0ecf6a7c0224100028a0e25d44b8a02067f549a1301a755108630161241b8021345601a85605e4189d83f04a03d6692608c0e8e21476fe80860aa04865e1940d60bc340bb1cb12e050c28c90767b56d000022001450712ea4a88206102c9180182425e410f681a34212d5912539625c0028a0e25d49514f,
0x1038ac8929cb2ea3403905e094411543733e64680028a4524a82892429e4bcc90df000a28953b820855194806026029031a50000708204a0bc35837818710614b78d02ea72c979ed3cc0014507123402013ac919a28c9f99a5b45a06100100e6e00001c2080c414285122180f69804a04681d1c421e6041e02a06075016aba55e74828818710850421080d403d66af330e25ce592f2de6140028a0e2140f30021e82140e81e0f60f80012c254b794aadc09a6e0d28f31d61280012c254a4d70adb0a26b41185972a00038a29254ea8a7aff52ab715b04b3340140da930e6a15b811a0747108798119a0f0150303a80b55d2af3a44d03500f59abccb798712e72c978005141c4161851340bd099040029a40381c4ec9d53983306c244300310507842bae56e04681d1c428e014132620481a807acd24c558332021825a06c1bb30e7540b24604ee203084b564494b78976e65e0f68005141c44a92f08e059230277104bcd083c6a43f0c29d5396b41972ba7466b44b8005141c4a716f192dccbc00f59abccc38970a80a41799a2de7b4b40c2000a283894e1266b57aacd5e661db9978150bac2a02905e668b79ed2d0308e592f4508844b8005141c4a729630a1501482f3345bc9d83f04a03d6692608c0e8e21470b8199010c12f07b4b40d837661cea897000a283894e058254979680a80a49796f0620a09d8d83768a11086307e09407acd24c1181d1c428e1703320218272cc29783da25c0028a0e2539d999a252d5d2fb9f01201809a9343808c2cada0048ac820370921204087c07e0942e86325e0c4140290a8325b99782d030807acd5e661c4b9031667b4b78350ac0014507129cecc4998552684ca48422083ac4d2eb4508844b8005141c425bb35bcb6d4b12f5d62685b8020d2bf0b40c2192dcc07acd5e661c4b9cb25e01d6d000038c6c820350ac6b4bc1ed000a283894e0945bc008230660d95912507c244301c4,
0x125ed496832e342754e5985030e207c8d0000a2816adf5ae898ba4d93d21bc2aa7a59abccc3aa86e6e18818b3234001452bc5beb5d1317460a24cc2aa86e6e18818b32345500480602605923027030e206817530a0014512a05a1356ba2640479897b525a0cb8d09d5396e2d5d3a3000a281684d404248c2b93588a589086f0aa0030712a55eaf1132020dec14aa39001a0780eaf359a551398756dcb740a916550dcdc30d41320040381c32437c1a968184340ba96f6a806d49ad501802594806026029033882062cce59851f84680028a4524a89282c33446ccf0506e6aa08d0390520bc0028a452ee5d92ff60b2442599249c05408009478ca4030130148180028a57b240b78c90ce0c4a911a03c074008070380bc1a8290721c41a1031660b0b40c2000a291485024a411574a6126c08379542a8e4004806026754b780755098d6e815038a4d59125234001452290a04941609530a0040f01d01a75417835498000272290a04944a86f2ea5bcf58ff5580f1a92d065cae9d19ba0ae0fd9b05d1f49a09d8670620780e80100e0bc1a829072b349302c2d0361542635ba0540e2935644948d1bb000a291485024a0b04a8922e855127ab224a5a06c370178ac00296b04e811669265dee81aa0265aa0319480a40ce20279d173e0240301307e26c23095122c00c19c428e3e82b9ba3760f1a51030b4120ce8992a8e6c97b525a0cb8d09d554072d5d3a32ea3403905e094411543732347cc0028a4524a8288fc08e059230277100f07e2214500014516a2d85b9f93fe2e85d81692f00a5ac1384f3a29cdb81612b64ecea8bc5600f1a91eb376b41972ba746a80f2354036a4d6a80c012ca403013014819c40a83d25d46812f1f4e6c3905e094411543733e64680028a4524a828924058550011b11f87545b0eb0520e4b40d83605b1562cd24c3fcf583c6a4b41972ba7466e8ddaa00aee6c0b24600609030b4e06608d6d000,
0x102a07159125234b41972ba7463dce5a7352655004806026001452292542484d2eb1342dc011e32081a40f0561001acc29575ee004210cd000a28950502484115716a2d85b9ff1762e8fe96dade5ae668f58ff0786e80028a55c5a8b616e2ec5d1fd2ba56e614f58ff526ab01e1ba0ae0fc2e8fa4464ec33831058aa08d0005148a41616a2d85b8bb3020e85d1fd2ff290b7cc080100ed04c0a6819a3f0f6a730120180980d3aa93144aa84c6b740a8115265515912512e00145229254254ba8f707e2e0528c809a3dc0028a55c541e79815d6268179296ae524210210360091503708a1240028a2541409210455cb796dad7096335730fc5e005923027710b680001c55082897b525a0cb8d09d5396ae9d18cd234001452292540b4aa08602c9181387f666798008070389dc7e00b3a42b00c3881240510a185000a291492a05a24c6691b114410280d02ea62404b2900c04c05206550468aa28538843cc083c0540c0ea02d574abce9051030e210a0011f801c0e0cd3aad7510a285e661c598005148a49502d1265d0c28913700000e27a1581c966af330e2548cabf0e21bc2a8d02ea1f01a10316600145229254af04997452ac002686f2a817939154012018098180e4340baaa830a2a80b24604ee203a8595b40000e11a000a291492a05a24cba04b19a379cc0196200119380a40c3341e02a060750169d24f6a94bd30e30609d10a283387e12b0e10eeb35799876e6e4c048060261450a296030e20ba97b000a28168932e812d1307530a021138f0130000832971fce48c194636aaa8c1b7338843cc083c0540c0ea02d574abce92770a2061c42145504681c8292d0308f499a05e0d4008fc00e070c28005148a4951253daaa10511a4984bda92d065c684ea9cb574e8c0028a4520b56d0923d24bda92d065c684ea88d2ea7a40f01d574c7199a7202c918139e61a826456018710248450df3340014522925449426985,
0x1396001450922e0fddeb92a25089e690f73de9b91a2463dce50950f72049010805c404304040277106a4770ed7ac3f0d09d52fcae9a5103534cb9683527462ac4a9b438851c6c1680583e8e5b20550468010003bcb7cbe94e0200240301307e2dd119d7134001451482985286f37039c2100293e39237976ab4526001454d2570ac07f82c1ee130bbac07a83dc013de3bc5f4a72233ae040048060262680028a7e4ff925147250889fda261f8b581e81648c11c040277106a4770ed07085c048060262dc0028a7e4ff9251282484a891bfb44c8087b9db3ae13132ab54cc9904d00051453c5b95f07a9f8b61812627445e960560ae8591a159a4984db9b0e4178a98eb0520e4b40d8376e41499d5540790bc8006a80996a80c4c0ca40301301481953b88550dccf991a4f8070aa0005148a44d2982326e00019603271d4f00464e2a016168184c81bdaa83120259480602602903386016748818f76a66685b8b3134468008fc00e070b88005148a4951546e65bd3980900c04d4995406254868175134228820011f801c0e171000a291492a5be2dc06b9004206d79acd16e000822ae126a283a2df9665bc069616ae6c5558020000dc24856324bcd668b7062334f6a730520e4b40c2090168818b3550469b99521a05d44d0c900e070820fc2ded500da935aa03004b2900c04c052062a8e200028a4524a8259710a046d11800452c15709512a4005bf19e000139dc850922b80648c90ce548818b30585a0612a80500014510455c24d812df9661d05bb250d62002b0872841140100016e6201e02a06075016aba55e7489a06903c7b57b801084d5d3980900c04d49954090168818b30520e4b40c22e20715418559abcc8d1d530e2687e0005148a4951745bc668708776e6001453025bc1d4c2b2c4429e17d06c0802800281b2d609dc41d609e7441e34a2061682419a1f87b4ea829072605a92cd24ccd8b40d8376aa131add,
0x10346858f1bb032360b402c13672d900b7550468d59df44675c4d010012018098ff014001450275a40698f12f6a4b41971a13aaae9d19cb6402dd5411a35677d119d7134040048060263fc050005140b40c92f6a4b41971a13aa234ba8d00e42b00c2a8234c700b24604ee2187b55466bf4ebb37676040048221343340028a29a028bc814428001aa01b5aa03194b880fc4ad118102de048ea00b3a458575af359a19c4f3254e6a4c0498f0b440c599cb14c2f81c91932c064099c753c01193822014818542fd66ecec9d82c2d025d541d71344680028a29a0b06683505e334008422ae0014512a208ab95dade5b61416b87e0fc4084a9c428e27833acd24caa1b9ab623400145227058addedbd912a2981a82f19a4ad119d71340413481a3429cc04822526034ea8de02402c5010314c6ec6c1cb1840014514d0593484bb784d2a4d19bdd55025d7eb37676b480d1a13964ad119d71340440028a29a248baadb5ae1286f0050361cdb810212a464cb019026c4002327014818e21475dac9539a93012088c785a13c19c31a211740d1669263963095411a5fa75d9bb3b1340014514d0593497d8a642608d6d0005a4068d080d3aaa4c091bb1eed496832e574e8c6c1680727f9759c2098cc1863191f8d28501030682984e21f2a088c0800900c04c4a84638851c3385d1bcb34931cb6402dd541d71344680028a2905307faf00220592302771087011ada3c64100d0120164bcd09d5000a28b516c2dc254bb3f7254fec168f77240680a1761a0df159125030e20d500206e1142480b5e00400b2465b478c8212f054b40169a13aaae9579cb01000c618a327e601280842101f88109e17c0e4b40f7550dcd5b11a000a28491707eef5c951289612c9138fc20e60c13b885d6b580299b6e03fd49800514ae15d2b70581f8011e32080dc1a82f0241142480b5a40406181a3420f0152d005aae9578385c48443f2a86e6ad88d0d8,
0x11509a07c04b55025d5912559a498fd0270ea2acc889a000064191d105cac0069d56920700d1a10000b15717512a8a43500214c0d42b02f20c15d5a0083e4220fa23c4a27c502b26704904e1972462bf9a319465a010051c428e04d3337f56ab443ca4e02a1bc6b05e1a05d80a0c900e694119f50fc764138050365ac0186a01eb34931560cc80860aa804013559125134001398240320c8e882e560034eab49038068d0800058ab8ba89545253c54017018368d2000059838ee1da202220070042585a54808810a16c2f98d2161a56887904e000272dc5bc12c282011bc49c5329904e071262895400009617512a4a825a290de2694a17a34e3843b820000ab97b2de6048911107512e964412d108809c640a5040ac8928970000b15717512a8a49487e20c15ca186b568020f92184641bc6b32c00a06cb58030d403d669262ac1981f84607488c7c04b5644955427301217c2d80e008028e21470267e83a85e6fe80860aa019c47c681760288210607e5a2111bc019034684191d105cac0069d54f80716c8270000b15717512a8a49487412e05c061367968611906f1ac178681760280fc2303a550dfc6711f4d0e68fd075788be8361f0330d7c818a0016124c1019064744069d5244375010c10269f150208034685061c428eb34930941262380281b0e6059250034e60256f08800e3d0b492c5a2110172b06f00716c827000ab8ba8954524a46e87e07e1181d06f43006d190275a89cc048d655088c4a39a12628993800058ab97c300290892f54b40dc519828df014504d70015b209c050420018c9692d45b8b789504a0320084283e03a0785209f00208cfa800084003192d25a8b716f12a0944a00520c410b486101a342a64138121b05a144aa05508484db3601e095669260140031917512a4a8a4813518aa10909b01eb34930f804e2e1690c2034684d58e101a754128121b05a19b000c645d44a92a2928a0052d2,
0x1008c489795b036bf59bb3b3c4000700ec2cc4300a1761a015483019064744172b001a755a48110346846f07e2fe16c2f86328609c350821e80880002c55c5d44a94d2024b87fa3d032068d08323a20b95800d3aa879c200c6a84b9b58111da2a5521e81860001602a2ea2549506f44e14248928400a5880abc2b64bc54b392cc7c81081b0000b15712a530142489282061e8040033e4a916b09e0ceb34930ff02abf59bb3b2cc4300a1761a0154833455fc8c4b91c33a079cca32d008b513980925e06c3d0de04e1a8410f4044064191d105cac0069d56920440d1a10000b15717512a535ed94303e1acc51c02860486c1680722f8002042ea2542586f44e800ff2b61fed5cf10142ec3402a906000064191d105cac0069d56920440d1a10162808185a31e1b17d32c024360b403917cad14e1ef1fe60ca00e42b6e100635413c19d6692600a14ced0034e608469afd66ecec1386a1043d011000058ab8ba89529af6d5e07a5281e83b91721a8681000055cbd97c3024501d4ab84b14c415591255500004aa280dc1d0139d904e001149755c21c4ab20c04e001dc9292a8820138005a58c970bb82604c01380029e5d1e917727c8e4138000e81bdf9bf57faaf0bbb03276718138000e8bdef53030e0be5468c618c09c001722e825498a1804e000152ae57aa60ee92f5b209c000512524a963827000bd9576320a2beca6ab223ea3013800c6412c4aadb2ea531140740de4691b827000f74a690653209c00632096b6d6bae11b636c138002544b025adb5aeb84821e004e0014694d7b63fce6027000535edbd10f41e81380055ca495b8fc43209c0014f1261c4ba3f21f0e3013800c1c4147bad104e002f50081e88c813800bd4a646f1fa04e002532251b48d4138009048046696204e0022f1dd16e6dc138007e45c4540f804e001e714d14c6b813800252ea84ba7404e001c31050fc0fc09846074710a3b7f4043046711f,
0x125e06c6f2d40f29cc6180b3a4048ea08d04e0448a000058ab8baaf82504a900a2728c8806f9120989955aa664c876c1004d2ac0510a37b000ab8ba8935ec134a78fd3b60fc1285d01eae5c31031662982584c274338600da06c33c142cd5e60340f01d0040dc2294237e02ce9156028851540946d23d03c8002585d4370935f0bd89412a09a805470765be2982595070c559540946d21d9593481fa2a52c15400201dbc12a1e8110006322ea1b96bafb5c2129699291ca394270002eab856984d57a53c7eadf14c12ca83862acaa1b1800c645d4372d75f6b857b12951e5383b22939e7d42c95e164005519ea5d23f5588004f8de80393255e6108717c6d23d00305234c0031917513209caa9a61601d97618421c52c1f8b814a32026a236061c08902711a50c0017555c2503795b64a15c161681849cc1081b0c42590b2bf20c154681750e21f01a103166001571751281bc4994357e4182a8d02ea76c3887c06840c5988d04e448b69fb000ab8ba8940de89c972452bc2c8a58002eb3284c82729a21d928020005401b84509202001a73042a900d8be13c1303f12e42ccc04a8460ce1741f9674462bc058a02067f0e21470263e8161901ce0e4b40d8024468ad8272aeac892a02182b349306a0320c8e882e560034eab49022068d0800058ab8ba89522816c2f9c245a3d06c80095f2c2592250fc16c2f9c21e82e83f1141b2130ff8cf204348968b732e0147f821036000162ae4948a25794e444fde584b290e3fc973930802f87511510e1b112800c1c92a5794e7ef21c7f8271fe07485a3b6d6f40548ff02abf59bb3b2ccb58f412f0362e82d85f0c650c040034e60243d1e2000430700de1d8050bb0d00aa4181386a1043d011019064744172b001a755a481103468497000058ab8ba89529a56c070043507740002c2097a86d0ff3b82e805b4300e3fc0a8ea1de0153c84b14cac89289311c280818341744886e80e,
0x100e3ec6d8123a802ce901442823413811228000162ae2eac08a707628225c728db0247500a2140ecaa08935342c340bab86016748818b311a09c0895b228000162ae2eac08a704d1f6ca4110821f61407e00049092a67b052a05383a91200a41ca01be110260040033e42e9398210b617c318f425e06c560d620c340ba8de0442796313a0500fc1285d4ce9f15309f06435d010562ac0510a08d04e0448a2230ee03c0002c55c5d58114e09a4a0388765e60347e9542603343facd0d6858adb862062cda98eb002788039046921d8000123a802ce901442823413811228000162ae2eabe02b00e00828847093734d102d85f0c603d540821e80882b0004941b8499505f0920a73020d609407aa807e2717aab91f8340ba9031660012424a0dc24ca82f829cc08a605664a1ac400564e60840d887284114010000d207da1b3502ae88a484203a0788f041000ab96badb25414026928400b787eac36c41400024849533d8295029c5303a8fc0989955aa664c87ecb704d1fa5580a2146f600157175126134a78eb0401350d96818454c758123a83f0ad91f564a5c0d1031669f4ce80b3a4234139144f804489000058ab8baaf85a61d85c02045cd4d0b0765b89f1c300b3a440c5988d04e003191751281b97c2f6256530a70fc07e77d0f956550ae4006322ea1b97dae12a0be09594c29c1d03b2f301a104c6acd0504e8050333f63386005f0b6038020fc42e0840da16196ae46e9221e81e5543630ec07c0a90023a4e09bb6e3ea3f559297034004251a51ca40c59807208000091d40167480a21411a09c0895b228000162ae2eabe16992a2244bc0d8ac4004486f2d40f29cc61800058ab8baaf82504a900a2728c37c7e20d04a1740782859abcc0684131a000ba89309a8043a1460e28a10f22252e0281f0850040d42b0803160b8879c4014dbcb40c217c3f1019ac1b47ec5612e1a05d4008076aeb6c000cd3d092d388f4,
0x14f6000162ae29cb843a84d2a21a8f2b7768413ce89316f08a44a0f4088004950071883b0aa10d404304468e513e5d4680502369ed118a40000b15714e5c24a42b03f57a8fcd39f94d48f8199300ac00495007020024761541043d02206a0000b15714e5c24a4a80a452845c5807d21c1c0478b21ca2349731f550284490a41f627c9414a222651969392143cc44a9e008b513992f0362a52c3781bc3d0199300ac00495007020024220ec2a8000162ae29cb84949500e81a99b1681b00e15a04f3a2020f929a2062802006c5f400d3988824e7c5029b923a0140da8a2621a80002c55c5390180909a771d82290e85303789525c905bcb47656ab4e197200080c26bb04521bc4a9737f04741e352440b41970cb164001571741245d84c8e51cc4947c924488ac81b00055cb865aca71241c450b250709cc1081b0800f472815038aa19003c054a10508303a80b55d2af3a40015717429c7e8fe20009aa411487429824c5220164a0e1398090441001e02a060750169d21ca0540e0a8502a5d541d03ce70ce98a412456092a44564d385300055c5d1709fa3f880026a905268a657ca70e85347d84166a4d01e133060750169d20620a166af3000810ba1fa3f880026a291265c0bb0717fe395541241f28447117311a398002e195f2d43a3d7128928490a455003d66af33a070ce98000e8f51edbff1261d8263da7b0f6decbdc6f04a96f9500018c8a712909a54114056260394aa0fc1b6048ea0321ae80806af359a1d875956028851541126a68586817570c02ce91031663ec46827022158ad9140000b15717513e0083481d03c2904f801094694000420018c97084a5a8b78951281f80fcefa1f3bc4ac006322a05391412b1d608026ab26904c0252a81ac61837979000004038eb1b6044091d40167480a2141a05d4002ae2ea1b849af929e3ec1f8250ba03cef12b2acaa08935342c340ba95b70c40c599a50004a825001,
0x102a705492911fe284080561bc1e044136330be836040140014b58033ac2a0d084f3a24c48a27304206c81a9a1f63b00002c55c5397094c404254a40a934a0019d261094003192e1250134288a107e094338312d89f81e9d559a49823095122c01910bc560710a385c420639532cb09e74498a02182234730bd5500d8199301d60080001004206c7b0df1ea128548a113e158522231f6000162ae29cb84a604c1d83fc6f00627acb0441be280260798052d600c1e9d509e7449888d1cc2845222317a27c7da731d81588600100e0401081b0000b15714e5c25302605015207d0f0dc3b0dacb30ed1524bc0da7c60e8f404878000ab8940509224054c1dd1fea68818a00801b17d3362d03601c2b409e744040034e61b8002ae29c1d0a60952e609c811001e63783c1f204206c3d27c60e8f40002c55c4a0284912063b0478b21ca001571745ec2484c8e6090410009e200068019836142290038290a85a0610810f80fc1280f138bd566af318840c59aa86401a80802103688c002ae2e8539709280e85302609317ac941c27304206c2003c0547485e9ec574521009af3a8850002ae2e824dff0c4002128d28072083ac0019318491c59b550018c8ba14e5c24a0a804c1268a0353555d01d42c9f54f8004bc8000a28501e02a1500c0ea02d3a4a054b86a24a911590070200840d96e5501c0002ae2e8b849407479c1317b8a16aab05878e6124284002ae2e8b844a24a0e329c4906a564494468e513e5d4681524349ec100b90b27d40027c0ac004418071881a8760f30000b15714e5c21d47d8f40442080007529a3cc892951bc018292a5166340ba8e624a9ed222b2040290002ae29cb843a9502983b14a0a5000ab8a814c79e2905010370c2fc7fab7272510fb88953c8e1b4abb6a22a0d085601000d399f225e144bb0de6580841e9d50be16c0700414423849805036a287a0060a4a94bd30e2622347289f2ea340a921a,
0x105206caa8c61cc0884e9481601f4872a81f6490493550200840db0f1f2394469d210a4c44009f16e000162ae29cb842b10f1781cc028ea1de020019f256813c6ba020d6add11b51070750e203a2325a49600e008b513986e25e06c28a141bc16c2f86301eb35798c413e3d0112a80aa4186817511a2c8658750ac3ec5b800058ab8a72e12e62006687f1fa00403b573400cda70b40001202d103140100362fa0520e4b40d8070ad0188670c617c2d8ba01000cf90883e2814dc972386740f399465a0116a27300a9881e9d509e7449781b0a25d86f0f4044b3493355228040373601a0154832a8096299591250000b1572e12501d0a697312a1d4338311fa0a41c8cd0ba0fd9b0fa0585a06c03864a9cceb0a8196b34932a833e481aaaee17e404200a02061d45088013e291118fb15c400fa8004f80401081b4c22a42b0ec0000b15714e5c25305b8fd0901693e0cd2000c433aa801e095669266aa04093b592886301c0d82625a19b29a000ab8ba14e2501d0a604d0a080c4aafb0ea5b83ab55292425878e55501c07308d3a42149880055c5d03a3ce5a45c84016e3f6e4c1081b5703955407014888c7308d3a42144f8a11f62000002c55c5397094c4042a46f0c526a8501e02a0607504682d574abc001741285c9fb8851101b85b99737a824028ea1de2140d8403a4ad0278d74041ad5bb510707505e10f3880e8da03f04a03c4e2f559abcc6209f446aa19008d16432c0002c55c5383a14c1285cc508051a45440406c5f400c7b8210000b0152b31fcae080085062078348ec0ceaa00782559a498a7a231f60080005629a3b99d01001000d3982154806d6b1d61506841c0d82d0cd854931228000162ae29cb84a620212a2001f0850040001a88031680cd60290725a06c03864a3b59d09112a1181f85c4206392928f126288070041ba4882d85f6583d1010c1446710a3aa806c0cc3f8cd564495aaaee17e8e0b181f,
0x1640aa15285204410c210db022048ea00b3a40510a00000e5d44983b07e09407acd24c1181d1c428e170332021821844f880096ac89288d07609c08a2354a1481104300001cba8710842a81b2b26901fc4301f02a1e5a191e082e880e81e0982ac300ce1808086b8321f83658403f6967108782e37003579acd084655338eb54a148220012f2000d189f10001c6d81102475031b86016748818b304410cab014428000039750e224c1d8d60bc1bd270150f2324039a50767d40004407e04d53846074710a385c0cc80860a231a05d80a15620aa942902208623449027022000039750e20b4400033b46880c0801fa49c0f8150f2d0c8f0417440740f00d5e6b342126754a1481104408618cab00135a001539c800e36c088123a802ce9014428000039750e20b44989207e0942ea230ee03c1104300001c3889328c539810426f8340baab26901fc4301f02a1e5a191e082e880e81e0982ac300ce1808086b8321f83658403f6967108782e37065533a880a4110009ad000720210db022048ea06370c02ce910316608821956028850000072ea1c49509355eaf16f08054a148110433b613132ab54cc9900000745053c318473424c4468210005c157abc2e82601203c0540c0ea02d574abce9051428000b82bc2e824c1083f4a8294640704dec2499a01336a0d970c511aaa0343a01d234c108f95d42b4e90852621b81222354a1481100900001f079740363f0648075669380a8796ae08cfa80039c210240813c215cc70c04043041882859a499540340c440c5004c4caad46ca643b6d240821b2d03601c2b224a3a88a8081e6234e90400d8be90701b0c627c15a4a740d50132d50183a4ed0f7446a94290223e4c183c04408600003827058400830755501a07caea15a1c05222354a148830e611a7484293100001d571747ba5c831a053e27703c04357c601bab3f6ec1cc0c1da0063dd50ad50186d8749956ce00003827,
0x11a05d5c331100c004251a50844115380c00e048ea00b3a40510a0002ea24ca70712980b4a312808607c0008602c0406687f0349b0033046102ac301c421e0b81f07b00453cab22368647820ba20180740f00d5e6b3407825002128d284220801c091d40167480a2140005d4498740e24a8169282920540a80c000814000000180009680700e0300004f08476813022000e501da4a04c0880038702004002000c660300600400077c018030080008382604c0100002b046b4c02006000414110de0380014c8090120700060f0080100e0001c206c7a01c00002003006036002f581c0c8568a40b1278855a92d065c31446aa854a148110431aa4f8660855d44c4568420380ec1180000e06c1f8b814a3203808f164235540681f2ba8988ad0840701da2354a1488301b00001ca70230eacb00296b3ac071468526a213ce888d076ac48e35404cb54060e90467687b93d0061b8000072e61082381649400c7b86e3422341d94c00001cb982d04688d528525860882195c00001ca73dc036aa07c0cb2202840c1da00606cd12a50a40889a03c0540c0ea02d574abce902118a10cea8d02eab35798c4046070000071260ec0b80c0f01943a0900b00140c1da0423141302b49400c0d81c34410c00007126abc11863046044222a854a148110430840ec000072ea071690db498a24d02a003468446827038000941750de249148110ea01439995548a7c8109508c710a38be13c19c2eacd24c00c6184c6600fc098fa0586406c8e70725a06c012234b480d1a10883ad1188d07609c08aa85101481104313e2002100000e5d4a722804628c9f8be098cc01f94e4466406c8e70725a06c0122342695404201000c939a216a665b88323a207da18071084219a8153ec2bc6e0233ea1e48581d0040001b84509202c5010353404d52852044034eaad20346844683b04e11021aa70220000397529c0b4401790001bc2a8d02ea00403b7b,
0x102a068d0aa801423421827018000ba94e0e804d9a8003ec2bc6e18d216074010072520dc2284901628081a9a0260640d1a1064744172b04f8594b50e407668c2f85b01c238918e36d281cde08953c06c510934f2028030170061943a0900b00141182b02027c1d00d3aa23421827018000ba94e0e85300a80804c0885193f17c601281021084204f04c6606403f09508c710a38670ba0fca700202a0dc2284901628081a9a02688d669261ce0e4b40d80244684d007032068d08323a20b95800d3aaa9d5400a11a10c1380c0005d4a70742980b41d03f04a03d6692608c0e8e21470b8199010c14460805304b5644940009529c1c40509f3462d1539a500e22c0304a002109bd80a07c36c060123a802ce9014428000ba893086359c50503b613132ab54cc99005156028850681750005d44987107c57404855640aa08935342c340bab86016748818b307c000ba89329c028301021a44b404026044ce50f12b70c40c5980402e00c3287412016002823056040e210f05c9551d01f1b8761b58e0260e340008613e0601d8cd0fed215904b14c0045a007158358ae8091a05d57e88200ccdd9d9560141086d80c024750059d2028850001751265383883e0f60f81710f388d2c0106903a0780687659e1741f85264005c018650e82402c0050460ac0809f08699c8935342c340ba801094694038eb02ae18818b32ac1086d80c024750059d2028850001751265383894c01417c2da1d00808805335000111840541365a0610c040435c190fc7444782085c458c105586038843c1703e0f6008a79564460300e81e01abcd6680f04a0045a05307610882007024750059d2028850030002ea24c3a0712541b8940293ba5242922d0b617c7216a00c13055a404c4010002280527750f22095f2a2582ba088b7ca800c000540a72282984a40ab6b71a000430160203343f81a4d8c318cb3003a0780687659e1741f815224d4d0b0b3,
0x11201602f85b01c06c5108e1269e402823056040032a801e88c0014e0e8530162af026574048551a05d5902a801e000a70741260282806801602841006026000a707101e5e10d0000e21d4a880a53c06c898e8364354662af112560b80e22e602d118681f20484680f0140180014e0e21d00985307647158a0e0460401e352440b41970110002484c976024b0cae00029c540a63dc016d54061c50bc1580c03b0424d50a04752eac8258a610a044051d21ac5740480b1a05d40014e0e21d04980f0b617c9480c1160c42613a320368678aa0260d95929708e0a02a1681842043e03f04a03c4e2f52062cc0701b144238498d109e35d0106b56eabd9022352a5d566af3402034200383a80141182b0202840c03b0424d404a1410a044051d200c000a70710e824ca600b0049f00603706a0bc228490021080903159001c198290707502400b000538a80932e6abe534b295f2ac9401303e000430cd0fed0c2111e082e880601d03c001579285a4b796d8505ae134091ac406590e69150103c08380e03637491163394be81305b0be390b51dc008089520740ca1600282305604003000566adc162af5740345e0d225a020130226728787580402e00c328741201600281807608c1581021ed6d2aa3a03e370ec36b16801c03051428e340024716664c6108619a1fd22a9708e1a8e29756aa0440600029c5404997355e4a11400b20801c0c8323a20b95800d3aa6800d1a1024360b406d17681cde270104ad8bd80b14040c388a724638db489400c05c018650e82402c00511808c0a1761a0e1c0a83b0560400983a11a10c1380c0005d4088e00124c00d1a15400455404b0c204d5912511a09c060430989955aa664c876c0a8002ea1d01d01602027c0017555c04d2488200c320528205644940988d08609c060002ea5380a9144d60885534e14cac89284c676cdda233813401c0c8323a20b95800d3aa6800a1761a0154ae809,
0x15f40981106c0000b0ee02756605c468121f21a0271a324aac82586100000049071058abc0a8963acc94020150780601d8210ae0b0b40c20441881a103166044681752fcae89a8094280b4181d4054abce900055005000074126034d089601a0002380060a5cd2502c566adc37aaf02a1846588534274825ab252e3e00880000024c388144cc0000022501e9940000044602d32000000884052b50000010f8011a83c8d28074f82287db632062802006c5f40981132c0080f4ea85f0b60380d8a211c24c0281602008d453691280042139c0187ccaba021826d4a31c428e3843bacd24c2e45208200c0815912508e6845e2b0262044468120289ec0d00029c001559b00049f0060b65527dc44a9e2b21b4b40c213282d1c24e0003247087759abcc622ff0402e40519465a06c51093002108452b300e08407b691281001e02a26a0250a0303a80b4e927b022a00a29c33a620c8c0712062cc8d80b104018280d02ea0680014e126051059016f03c98500608401d3e00c18e3c48b097000a3d59ad85c01416b12901e0042108a566164fa8074f8030002bd5c014169928014694038972820cda70a6114158008426ae9f08fab224a0301e9d50900a41c9681b00e15a04f3a2020f92c667663c2d103140100362fa04c220021f140a6e4b91c33a079cca32d036b500e02225e11cd08512ec3402a95d01201411a8a00c4c40888d02e0540a2a801e0280014e0e8069b090614c2c44e9480382c03e90e0240003789229a2640b8a834223412016020044098180760003a06f1240b40a09d2762c887174290048000740de2495e099026178390d06aa030e28562ec144978230120509888d1cc044380a402688d5400f014000a70742980b00a94037c2204c0f33e40101e9d500a08d45006262234730110e029009a2355003c0500029c1d0a602c3b80501fa5434645c5807d21c3285889d024234051d52c2044b50e402e00c32874,
0x21340180200000000020002014003ce00411c01004000abc01ab20060017b801262044008002e40109280100132c019a1002001f980211a00801800128004090020020004c80328a6cd8b003022004001c33a60140009300465001006000a4401ac2006001b400201c06c02002000368018a20060006f80411c00c000dd00424c01006000d900189400c0140028d0049ec028002ee004b402c0ae001540011b00e19280408e6841100307a7549881111a034010000e801450103068188002a80021009881111a034010000e8ac8018fe022190588006d20186308f1640704e9480fa43809013550004068000e8264010a8342234120160200601d8170220080a0000e81c4009043c215cb40d8070ad0279d10101e8240810c440c500400d8be8130221fe380981e200e4300c98e180808608910c0710a3831050b34933490180541983656449404b84006d50028230a60ec2f0d60de340bb0510344c40888d0040502600b00203c051db0000003a07105805c6a93e000044662af024000490711320082d85f31a42c0e80200e0dc2280e036b506e92237eaec0e2952422a0d095d6f06742488715e120408622062802001725e024028235144c40881931c301010c1122180e21470620a1669266920300a83306cac89288d0240507c86809c1300580101e028ed800044018000740e20b15e81a1100109b198]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW2_sound F_5 c_K_5 11 c_Sw_5 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 3 → Bool => f_4 (insertBit ⟨2, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨3, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨3, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨1, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 3 f_5 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_5 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 3 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨3, by omega⟩
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 10 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (10 : ℕ).testBit k.val), by decide⟩
    9 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126400__k10.Helpers

theorem PEqualNP.Outside.V_meta_126400__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1118317149610311680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1118317149610311680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126400__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_126400__k10.Helpers.lower_0⟩
