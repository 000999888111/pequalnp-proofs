import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_105922__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920937254260848765147369439232 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446742961212358656 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4293836800 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (64128 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4294897664 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [14, 13]⟩], 15⟩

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

theorem upperHalf : HasCircuitSize 7 f_0 9 :=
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


def F_3 : List (List Nat) := enc2 4 4 (rowFun 4 f_3) (List.range 16)

def c_Kw_3 : List Nat := [
0x10000000000000000000000000000000003be000000000000000000000000000024000a5000000000000002930000000000000000000000000000000000ac0000000000000000000000000002920400006180000000148a900000000aa8f000000000003bc2444808f0000000300014e0000008e51ca354600006c0000000000000000000000000000312f477400000000000000000000001300051600000000000a2800000000048000000000000000000000000000060000bc800000000000005120000002f00000000000000000000005100000e28724e0000000000000000000000001430000005e0931252ee00000000000000000000000000028550800000000000a0c00000000154001760000000028200000140800000000002800000013f8003b80013f000000000001db0869f53e1753b45d0ec80011a5ccec0003ae0013d8000009e80f9d61d83093ca783aa000608004ee00000276000000000a64ea5c8000004e8000000000ca49075800000294ea00000015000171000000001d3000000750e9000000002732469c8000733a4000000004e29c0b80000a65bc001d12443a0909200009bc0026e4da9b135800000000000000000000026a00000000000000001349d0000001341cf00000000000000000000004ce001330002dc000001ce2da000e69cc000000b60001ce00000000000994410814c898d31000000000001cb0000000011f0000008f0002d6000602610005a8000000005a4000000005a0000004c097c000004bc000001ca000000000004ba0012e25b4b47252c9c80009612ba564aa000000000000000025400000000000000000e39c600000000000000000e28003880000016738694c000000c800000000000474e1252000000001c14a2000000001cc000e00004a0470000000000000011b49e0012724d2340000024c000001258002cc464b29bf0005900024a4926f8728000000000000000000000000000000000000000000000000000000000000000000000000012400048e0a40008c00000000246000000000000000000000000000000000000000458002c600000000000000001620006f41aa45028001222430000000011808c0001d0004840000000000045c0024108a0000ba400000000000000000072000100000000000000000000047e2291f063000000000000000000016117e38c0d8000008f4000000000011e0520000d000000000000000000005805223b08400000000474000000002be3880002e00000000000472000002380726f01406217c4588a9140005780015d00000000000000000000000000000000000000000000000000000000008dc000000000011b0bd000000898a300000000000000000000000000000023500000051000376000000000005708915b178184000000000007095a09c000000000004440004d0fe0b4dd0a1372000000004680000011021e00000000000565199581760005d0000000003f10e00038000000000000000df4640000007d21a0000000021855d1880021600000000460378ab000000000850000008bc6e87c2aa550501530006e00022e45a8b1158000000000000000000000000000001150000000011480045089cdb8890000000000044c000000000000011280013e890001520003704f08836c0000022336a000002220006d0000db13a21c6d000000000001b321200000000442000392200c0000000003642e4d8a1f000000000000003645c000000878841b016e6bc0000043a6b8d69510be000d61ab16c870d515000086ca79073520000000000000000000434000000000000010c94e000000000000000000000020c000001a81b02d4d380029a8610b800000414d310420600000102168000002161380002f00000026c00000000000000860580000000006685400000000000220004285306b8b334a0680b01908202c0400500200c0700d,
0x1000000d1a120000000000000000000000000c60000000000000000000000000000000000000000000000021100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031742083c00000000000000000000000000000000000000000000000000000008087b0000000000000000000000000c5800000000c54000000000000000029400000000000000000000000000020e000c5189a0d00000106000000524a420b414688a38000006840031228c4006b000622c40a29a033e82400000000c3d042070000010319e288c39868000000000000000000000000134c3185b0a612c2183a0500000000000000000000000000000030660ac1000303604001808000000000000000000000143408c017fafe5fa144388700de1b901899404674ce2014003fccd99a000000000000000017e2fb5f47fcff0fe332508a09401fa2c87e0fb27e000000000000009f1fd3f87ecfd19832e6589e86d5f24f17c07a5ee010000001f46549d9f95ec3e407af55e8bcc000005e4bc5782ef0000017701800e04c000005da0400100c000354ca2ec000bac0000000000000000000000000005d4000000000000017480000000000000000000000000000017400000000000000000b9c00000000000002e6000000000005cab9000000000b8d71000000000000005c200000000000001700000000016fade00000000000000b7400000000b716d8000000016d1f85b2b616bad61a8000000000000000013a1a6000000000000000000000000000000000000000000007dc002d500000036000000000358230000000000000000000000000000000000003489c8b1000000688000003e000000000078050002700000004c0800fc000000ba0000003e00000000009022000000000002c0c986a000000001f6000000680cf096000000003240000005c07a21400000000b50000000f22600e8000000009b8000000e01b8ce000000001910000003483c12e00000000094b4c0002204a6400000026c000000005a4b4568000000000000000000000000000000000000000b3c00000000b38000000000006680059a00034078000000000000000000000000000166000000b2c6618f0000016500000032c000f70001dc24800000000001350a03d96498e0640000005b0002bc0002b09000000000000634c60f500000000000000b209a0ae15a000c5800000000000961083d0001330000000000012a1d85600058e001630000004c8651f5000628002c5000000648c8312000c40000ceb11618f3262b09608753e800000000000b007900000000000000000000000000000015f8000000015f000000000001f357a0015e000000000f909400000000000000000000005760000000000061c55aba000ae463ab80007c55b9f00007bc2d00056c000000f13dcad4002b408e000002b35647b4000591e000000000000000981ec000000002b1000000f584f25e00000000560000000c61deabc0012e0000000000055c2a896800000ab477000000000962ac0006180012b000001558833d4000f480004eaa95480030a000001e80000000000018a00054800000000000000000000000000000000000000000000005500000000054e000f380000000000093000000000000000000000000000000000000610c1aa6000000f3182000a94f2800548a8c541e45440000006654200000000254a800000000078d4f929302000000000007884929e0000014ea9c000000c00582fe0000029b0000000017e188000000005340014c8005300a8be800000a5c0000052c5f01d800000000f080052a00000057000000000000427803a0000000007697b000000940000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014b6340000000000000000000000000000000000000000000000000000000000000000000000000063269109800000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x121a7e8fca0e0300241020d32e82ccb41329684c07800e3c8418710b496030018a8012082181068263580380b00a3129a25442603c0071e61ccb0849a801800c540090410c0d441316401c058051894d12a21301e0038f30e65841ca18042165388490620e6a2188a8004030029e465a5719095b932b42468f60d80083587421a4f63d8ec01250e941662ec028baa4a712586608d02e6814b8a032de78dc291697a170bc99d4f25dd3b9254ea49139976b3a955ca96399a34dc311797c4ddbf16096c645bd15f9644d9bc15e960640389481482640380b21e0069a25442603c3793b2f6a1d591a4f76aa5d6ad775eb61d9ada776b79e42c3770b75de2df0006bdbbf1e4223b00106d1ec1ac3a48c2b51ecaa06f276001bb8707105d5250020da2b8358749106e63d9530de4ec003770e0e10b9a050041b45706b0e92205047b13e1bc9d8006ee1c1c2171406008368ae0d61d2441b88f65483793b000ddc383842de78c0ca7d2849ed01a7f511e1c7c0000e09c93a2764f05e4ce80421652c848d620e2ca0907321a4f40200c01250c018ec61c1ec0380b21e0068b9650006bf8f2118f65dc760020d6634368ae9165664404c63e78d8e29f844532109042180108394321267485a050e2521c291697a171c311797c4dc5209941692a8ca4b41a4668da4d41e46e8fa4f0de4edddade564693ddaa9770b74001af21c844bb8092860108694c20e50c8499d216816119e3010030018eca2e5950801841e95d06a56416954028c4a689519695c63c5658b10d6245598815561c1ecbb00a2f2a3d0980f21e0040380be3ea253c9214ee39d3a9204e647cba9542e654cb889f2de54a4cacf914636411328fc6263e187afcb023d0740d400836ad12f6a1c3793b000ddc383796f6dfdc3b94b3a9540210b13441ca190933b06d4d00801800c7610d3f945c8c00701643c00800e3cc3d8b80441483107a570084241910728705d4b00801800c7610d3f642ccbd172c801c0590f0020038f30f6260110520d4ac7820a043010030830040063b0869fa2166588493ca2e6f80380b21e0040071e61ec440220b4aa06108a5741e95906a5541695000212a689500ca7d2849ed01a7323e9d4902771ce9e490a7f511e1c7c0000e15fcbca8f2849f00c9780149ec7c977329e1c7c27f5105ed438000e05b8b81722e89c93a2764f1c7d449a4562c2d57b0a55ac2555b08552c1d53b0635cc355aad6f76aa7c38f8000ac8d22f0f0e3e00027f510bbfc38f80005ed43aeef0e3e00006f276100d48bd34e514d28ff346356570491480005084b13e022e11ddb82235561a4556a2554a8854ea1d57af635600d58af735a1e78f00e566be0d793bea43e0d8ad57567dc51ad2776b79dc2dd56ab58007871f0100d391534a3fcd18d595c1245200013e0745085b352c16e2a90b74a24d793b35a1e4d5803e3c03ba90f854ea1d54a88362b55d59f7146b49de2df766b6bddaa9001e1d55a890806948a1a31ab2b8248a400027c0e8a106e6a5821a760571547db65106bc9d9ad0f26ac01f1e01dd487c2a750e6c56abab3ee28d693bc5beebd6c7bb552003c3aa951012657913148000d104013e1a850868352c0cd3b0134ac02e5a92b68a1cd793b35a1e4d5803e3c03ba90f87567dc51ad2362b55e12e175ab5fddaa9001e1d53a875d58a161800790b0d74e28586001e22e25d18a161800784b8573e28586001dfae05cd8a161800778b7d72e28586001ddade5c78a161800770b7570e28586001dbadc5c18a16180076ab6d6fe28586001d9ada5bb8a161800762b656e628586001d7ad85b58a16180075ab5cfbe28586001d59f75e9eed5480056ab5979fbb552000d8ad55e5eed54800146b4975fbb552003142c35ad8896ab0e3bf8956b806326d0954e275b1c780703a5d8dd961e293efd487c06e5daea9697865ea28978e1b5b38756de1f5bd8857162b5c8003ddaa9,
0x1142090d48bd34e454d291434644cd7899770b7451ad2362b55d59f7564693ddaa90006a85235095e584201af15c6a45e9a722a6948a1a32266b4a3cae0926c56abab3ee0001e9aa14a564c94ba0fe2800031a53a29469d22381330dea0e030cb0542112b20080620d32a024c0a0b2790c083425169078598070174d12a21301e27c04cc1026edd6e0a35a4f2161bbc5be0038f0046406ac8490624a9f49238306adec17b7d022ac45338400b6fc34db719b6e40e5c0010278000a112ed44233613e72e83fcb20832d019c54367190db9ad068c6848b12074c5014b1c3c4cb06235518c010060a51a1160a880314f30122007017d4c075344a884c07c1606506042c1e16708081c25168024a32b2348edd6e3af5b0ec56cbb85ba28d693bc5be0038f1ab21250c1eb21248494bc30c0006b3a92b04f8494760716200013e17924a0083685a0e25124482c2e8028b99602e257cb795e2f2508bb95b0d60a93b9254ea492c681eb3aa153da7c4f25d1399d8b221083793b2f6a1c0003d642d518ab606a0e15be37a7049f4920020da62c3899f90c43c3793b000e093b06a2e65800106d1921c4cf47e2141bc9d8006f49d0351712be008368750e28224010c0de4ec0037c4e41a8b795e4121c0a17871f00001ea7d2f25080106d0ea1c587c801bc1bc9d80062adf13d06a2ee56c000a127029469cc22c5330deb2254acb05409f012008064c1026014f20070174d12a21301f09882c3020d4a0b352a38828d693bf5c0f2161bbc5be0038f1ab21202108b202b201c9d94927ac54a19fe2825049f8fc28a01ba980e001c7884a1148c904ab14927401ca19fd2825009f8b127a3e8a2806ea60380071e2129191f95502a91d372454da90d362414d68fd35000490cb6b4148008434d390b34a42481c253cb0849480021cc75909060124dc1cb1e2b32fc1f48a31b7080a3bb5bcac8d20002ee1acd589f70e4c80d31621b2dc424822656e812bb35b4ac8d20002ee1acd589f6fe43420b122ad2cc66c7e3136d817baf5b0ac8d20002ee1acd589f6f645c16b102ab2c44b47c30f6d0173ad5aeac8d20002ee1acd589f6f2458cea795fe9dd7f2755fa9cd7e7871f0000381791d8a278f0ae2ea928b9a052e280cb79e34f25dd3b9254ea49139976b3a955ca963712585c311770a459bf1606f457dbc15e0e2522668d39823425f13797a1725b1919644da581906ec8dc52099790b0dde2df776b79dc2dd766b69d7ad875ab5fddaa9564690004af35e2b80106b3141b47b485465230adb19538c80c08083f28380c20d32e82ccb4251af0704d90a008424571073c0434fd2111d884c0790f002df11dcb45a6e011f4b83eae3d23cc75a85d805175494e24b0cc11a05cd029714065bcf1b8522d2f42e17933a9e4bba7724a9d4922732ed6752ab952c733469b8622f2f89bb7e2c12d8c8b7a2bf2c89b3782bd2c0c80712902904c86f2765ed43ab2349eed54bad5aeebd6c3b35b4eed6f3c8586ee16ebbc5bef0970bb55b6ec56c80035eddf8f0ae0041ad6306d1ed20518c8c2b6c554cb20302020574251690604286f276001bb8706fadfdc23882efc790810915c95c0287362c4358707b9044ca3d0740d4008368ae9101318e1fba487068b91841c0610699500e02d0980f82635a101034164f03793b000ddc3837f7085df8f2102120205725700a1cd8b10d61c1ee411328f41d0350020da2ba4404c6387ee921c1a2e4610701841a7f10586c012782101028262c80380b42603c3793b000ddc383796f6dfdc238e2efc79081073c0958028736245598707b8fc6263d0740d4008368ae9101318e1fba489468b96400e02c3793b000ddc3837b7085df8f4128420210520d3f803001a9e00a7880000684202292b1c3f6008359870dab323e9559248d5889e064ca9a0a0438565343793b0001c1bcb8e2ee41c049e003083cfe20d3f682cfd21301e0038f210,
0x1022df03a86c0041ac241413464fcd1143295234304800f85140335406930004b8803f7100eb5a051318113b15b2ac8d206f276f0970bbc5be003a91ad6846a84fb462f09f03817133a0341b8590724ae2c8878942d89e0072766541d81228a018007526aad6da314227c501a403c32e0341b8930722a62f8888982dc0003a6b6d201e13b32a145a40a996a0701c00d06e24edc01107a5862f8888982ddbe15e27401c358772828489fa1127a840a1b199262881d81228a019ad02898c089c7023b941a9d8ad9564691e12e1001d48d69aa13e5e13927c2de5e0051770985c4504890625d4a217333e5bd0417b50e001c2b1d2f09e1392760e2510a113b32a504bc75332c29424bab3ee0001ea7cb6d2b8a11420806ac019ad0f3c78071af13268cb19a52ec69cbb9a93026c56aab2349eed54800149d4ccb1255625e0d683868c3b5a102689641e238b50000f7a927cb6d2b8a097824aac4bc1ad48cd695e3461db31cc845f11112cd700007bd493e5b695c5089d9950002841089f0116c8935c132aac0929ad070d081344730e514030a509228d693ab3eeee16e80007bd493e5b695c508a013a28461ca08b588c099a1838358495589954fa509c18356f60bdbe811b7e1a6db8cdb720725d07f9641065a0336342458903a6280a40200c276640018a7012080a192484a2d20f0b38302160b03282635ae000898c0898782763805a5e01064004e6000900e02ca2806ea603b8f803564691dbadc75eb61d8ad9778b7ddc2dd784b840003d95c27cd590924801c9e88628241c9f9af8aa11a250ed6a0299a39780000f6e09442844eadb2b132a01ca08db27e2709e8868b231a2a8466a8109a801eb201dac602a0d4509c2005b80021c401fb88075591a4778b7ddc2dd0000f44fb0e63a510a113a62adf1bd3824fa508a21740141c0011772b65ccb01712be5bcaf06d2629ece82771ce9d49027323f60874d7e0a4d1876b4204d12c83c4716a5000393f1384f44345508cd400f279183630ca9792845ed4386f2760001eb8561cc74a2142274c55be37a7049f4351420041b42d07158b2241647f4605d0051772b65ccb01712be5bcaf27b3aa9dd3c2754ee9ccea06f2765ed4380070ac758ab7c6f4e08bc06ab186540c20d32a83d8a2112ac82c9e00926e420021073229e49086b0549eceaa733a89dceca752e76003957e0a56340f5903b45e4a110d41e42c8027c24a91ce6ab114d574e5b5456ed442334425490103c5910f150434492a0e1002dc0010c700b4bc020c8009cc001243c00a1301fc7c01bbc5beee16eab23480001e89f285d49a19ac356c389e93c0145d4a217333e5c4cf0700045bcaf1772b61b46437d022de4175b90396d44b4b40672c016b14052c402b00401800c490090410aca6c1805705021c13164c9845cc604401c05f1f0065ed4386f276ac8d23b15b2eb56bbc25c20004f9ab61c5e2c0a744ec9c93d06a4f041cc886c4140600482041e83106a0b422836098b220c01086a0e2161e88495548e9a10980f21e0059308b61e09f8f803ac6738d516147c8180003d95d31ca113b3201b1050180124a507a0c41a82d08a0d8404088300463805886a0e2161e88495597804123a5b13c00187061142092a59c721e0050980fe3e00ddc2dd146b49d59f70005089da3f3562925798d00027c080a10492f4224ae07028d693b85baeacfb800686d40521ad3120e0d604095e584d498134e5dcd297634658cd789914a565a102688e53da88468a8364d8ad5f76aa5591a40000f49d9aa2c201c9fa1b27a6a4001442844e8a044730e0005083f13e0425f24197a8fc51ad2776b79dc2dd000290d498100027c048a107930521cb647828d693bc5beecd6d00014869cbb80013e0245083698290a59239146b49de2df75eb60000a434a5d80009f0442841dcc748b2c11c0a35a4f0970bad5ae000521a32c60425e84413c000d6040,
0x1142086e281fb6406dc4ac96ec19a4615a8f655051ad2778b7dd59f7564690000a40e25d4aa00013e02050821b82016d901b70a0c5bb0669106e63d953146b49dc2dd7567dd591a4000290389732a60004f808142086e0805b6406dc28316ec19a441b88f654851ad2770b75d59f7564690000a40e25bca90ae3545640003d14a565048701d80001e97930e100d498134e5dcd297634658c5295935e264d8ad50000f4d61aa2ca010838432120ca0a85682e0e80210463805a5e03db82015c282a0d4008368f2b1a07abf0520e21993e1426261058882d6ee06edb8379660da5883bb660845000013e4f25786114a2b8048208262c887801e3e64c039df6a211a2a086770b75591a40de4edd7ad875ab5dd59f7146b480003dea4d0d871423584f48510c8f46ac431872822d49d94f88c594a194b076048a2806001d49a1d4a0782d40aa474b49152ca433909052c23f38e0012430ea9671c7e94000e9100a93f1384f44313b1b291d322434c69053123f4c3154f65595625140324902e50ca5800ea40f01cb1d6a0750039411b64fc4e13d10c4ec6cc593df154f6355378d45204c11a12f42e0a400027c66cb2146ef16fbb85ba28d693af5b0000a20a068f6dca103935a7040106b5821b49806f2760023d870afedd8d48020d67d0368c90de4ec0047f0e160dbd1803524f083c463cf128c2800288509a1b4706e5980c2112cc83c72a0d2354a551d212fd474be20b0d9090d341c0bb060159060084248310f00284c07b150672d44bb190c52e4670a000027cde80201801c05f1f006294573b55b628d693b15b2000d58080084308532020c061078e541a46a9097ea3a5f10586c8381760c02b20c010849066426f885a4b21a4110891c8406029212821e0050980f61e5e98a83396a25d8c8629723385000013e6f40100c00e02f8f80314a2b9daadb146b49d8ad90006ac0400463a410361060088280c10916883ce120d4a509053d2854443c00a1301e4348242030042d25a112394909430f2f40038f008006c75909be29a42c6b90d2090a84942414f080c0326116c8009b1c02d318114c00132f00810f003c7c01bc25c2ef16fbb85ba000d580313e6f4060050e600cbd00701704c5910f00345c6b21301e0038f00861e5e8060050e600cbd30e0c2025054ae09201c05c1316443c00d171ac84c07f1f006eacfb8003562945704995e2b8520997567dfddaa9564690001af1320004f81014a6825e844146b49dc2dd000d41580a035a6bc0009f31e295054ae04e28d693ab3ee000048a0b66c3cd59ae0806a4c09a72ee694bb1a32c6294cf9b15aa001532aa5506b9561ac35467c201a962269ca29a51fe68c6a9b15aa001562a6554aa0d71ac354294cf80728241c9f9af2766b8001442844f2259070145bd0817b50e003a913d2ec9f0b91742e05e0c68042128608394d0004388510c8565340009f0122841b4c10692c851b553e0d189583801a0dcc48a50932bcddb432cb16443c522111285b13c00e4fc9fd5d399558e554b3900ec0914500c28d693bc5beebd6c3ab3ee0001e13a88c50ba914035a90cc480013e024509929820d25d0e36aa165a71eb146b49de2df76eb70001adaaf14e2c0a406e624068395500dcf38000791181d54a686594c394116a000a214227511cb201548ebed22afa486be5209fe47e7f524817001d481e1432966365702747c818d5161274460a194614a51ca2806ea60380400c00a1ce8b8d642603c0197a8262c88780100e02c0030fe3c6b41e94730e5045ac4604cd0c1c4af0482800009f04531c1435b3e5178c48a528eeacfb8a35a4f09708002886b41e9422744600c2112ca83c8c20d2c882cdf00042545c6b00421a84c8594b212358838b200043a098b208cd40c4c5410cd081313c00f11cc394500dd4c3c8a528e4fd1314144e000d683d275178a118930e4ecb0c4604c0f0cbb490a32d40e5b8,
0x14200608589a41e46e0d8c3a3e5f48780142603c0071e010014841064148318b12655f13cd8b4b0c850003d871e64ec6cc821bf15423172014d400f1750596301548808ee1002dc007b2f40b31d208014a393f28c5bc9313d16d12d563461d01a80158210c1b47947b3535f829009040c7c1cb7f04ac5c0d27c284c4c20b1105addc0db0f04f2fc1fdbb0b72dc1e5b706f2cc1b4b10776cc10caf0485e4c394500dd4ccb0a52b304c5910f002d081344729fc7c019aa1da5c43a07137050c8c17b50eac8d23b85ba1bc9dbbb5bcecd6d3af5b0eb56bbab3ee0001e9761423640210d29842c4d10906441c21c2354106c61c170750542b00021cc418931663c014a38042162688483220e10e0d8c382e0ea0a8560084118e0169780f6e080521ac59c282a48e982c681eaa45a5a8846484c3a2a09c6220b65883b626106598364f850adb83762e06a5b83c0120818782795e092098b221e0078f8033543b5dc2dd564691d59f7766b69d7ad875ab5c0003d2842843593f28c01c9d9902826b49f9ac98c1ae2412ab9608da287271e1dec098892628a3e10928a01ba999614a565bc82eb6a1a13e142b6e0de57824784b85591a47567ddd7ad875ab5c0003d2842843593c2de4980517509a5cc5d16f21322c7ac851591f4c406a0056384658814b6003906d1e4d495ab4c560d109557e0a515d114514411250e27c24ae1c0a31f072e04183190c4de41731105aac49337703770c25cbf07f6f467cb919d6d4344b10776cc108a000027c8c1ad0712bc30b0f3565e4c3f5332c294acb4204d11ca7f1f0066a8769710e81c4dc17b50e1bc9dab2348eed6f3b55b6eb56bbab3ee28d6900007a5d8a19180145bc511731765d416492199230654880b41b00106b05565c2a5910856340f27c24aac45335b3e4d546335108d179144582a3150d9b8e046c9845b8803ec8009b8400ac700b5ca0d5318115c403b30004dc00112f00817930fd4ccb0a52b25c43a0713706b41c4af0c2c3cd5b4204d11ca7f1f0066a87697b50e1bc9dab2348f0970bbc5beee16e80007a5d8a189f23001086a1a21653a188a8004030849a820e50c028c465a6de329f36c0922660d213c0005082495c0e1a1026a689518794788e53d0980f21e0040380b01251b8f9f8284460d6165276584a2806ea665852959790b0c51ad27567dc0003d3543b4b727c294d0c1c1422315f8ce9ac2ca4ecb09ab10d60cc037b05f6dc1bcb306d2bc120a03556cc3a47e2151ec4f97930e5140375332c294acab2348ebd6c3ab3ee0001e8702e21d04310d41e42c802474bd5392ea4040e4f08394343b12876b471d29f0929ad070ac49334204d11ca7b0f04ec4c20f1f0065140375332c294ac80007b1ead94ae965608d58861b31542313a230d40d79ac24a50ca52b124c9f42934204d11ca7f1f0066a8ced7f1e41b00106b090e200fdc403a2780017930e5140375332c294acc8d0c0ddc0ddb30e81bc9dab2348ef16f8a35a40001e8702e2280d517a61c6a8049462845909d94f28a01ba999614a5640003de3d11ca782688e6a9a185261e51d3e14ae3e7e0a11183585949d9612f261ca2806ea6658529590000f4b8d7e354674b727c33ad0c1c3471466b0b29ab243661675901952cc66b903bce200fdb605f5f9614af31f730fb5c403ade8af86c0042780006b0e828410b7650c5e4c3f5332c294acc7b13f2343049546c9cccd2751fcebd6c2b2348eacfbbc45c4ef16f86f27628d697871f00001e8702e36cc3a00727a4f09fa29286544a08db2766d4d68388c2afa2c8c66845b9ae2836a81093e0194f67418782764004ca2806ea6658529599800253b8e74f24853fa88778b7c0003d4e49d04fcaeaff646cc9ab2420004f808142086e0805b6406dc28316ec19a440a08f627cb800a2ea550b99532de548bc98714a56451ad2770b75d59f7564690bda870000f4bb0713700004f81d,
0x1066c602bb140530702ec18056418021090e850430b5311963c7ac8a1c0c7832d260c68400c20d38c82ce2d2e3cd0aca690b13483c8dc1b18747cbea1301e0ec0914500c50ca5f5301cc9845cc60444349e80401802473b200273000490f00200cde807017c7c01b87264d400f58c054d50215900ece200fdc403ad682a5960cee3811dca0d49f00ca7b0a01c418c88098c700b4bc020e1002dc00109e4382770de9cc36a750dc0f4132b2348ed56dbb15b29fd447871f0ee16ebc25c2ef16f8003565dc4f86b62c318068370b20e454c5910f1306c03d04c0001d3556904f44319727e119a78c069214ec58f4b0a2adc18356fa045a38e9b7e1a6dc81cb06602432339741fe400de9680ce3f10b6342458a0296240ea0f0b38302160b032076048a194bea60380200c01239d90013980024878010066f40380be3e00dbd9176a810ac807671007ee201d6b4152cb06771c08ee506a4f80653d8500e20c64404c63805a5e010708016e00084f21c13b86f4e61b53a86e07a099591a476eb71d8ad94fea23c38f8770b75e12e1778b7c001ab2ee27c359402121d0068393da0dc77c563691546d03d04c0001d3516a45043080d06e1641c92f8b2276291b207a0980003a6aad389f8463535f8293770369f00cdb335c9ec280a10481c4d0cae04f1e86e0082f4c3830a790e09dc37a750dc9cc3697608cd081344729fc7c019aa1daac8d227f511e1c7c3ab3ee0001e82600b7001eb8508f2f40b4890fcc748206a004014a386d2621c43331f072c5c0d37b05f60843313082c4416b770372fc1fcb70796dc1bcb306d2c41ddb30422800009f0e91ec3d8090412bc308a52b304c5910f003c7c019aa1da5d8232b2348ee16e86f276eed6f3b35b4ebd6c3ad5aeeacfb8a35a40001eb0e0c2046dc81c6f856e5a0336280a60c02b20c0108589a83630d8b8740d80083591fafc1493e0194f614038944008031c2005638058849240066f6e0008978040bc98700e02da102688e53d3986d4ea1b93b86f4f21c0bb04695e1848693d012082098b221e0078f8033543b5591a4762b643793b4fea23c38f8770b740003d61c27c3a0256fc20edd8849041f65b01a3543b4bb046564691d9ada0000f44f86d62e1d01c1ac08d2bc30b0f2f402473b20026c700b4c00132f00809e0002846c8a52b243c00b4204d11ca7f1f0066a876bbc5beee16e8a35a40001e97608c1c9a212ab023222489c0d80083591fafc1493e125562119bc82eb6a25a5802d27a4f18807428a01ba999668409a2394f0e26e09d99095e1858797a01239d900139800258e01697804087801e3e00cd50ed2864626302213c000508d914a5643793b564691d6ad7784b8451ad2770b75de2df0000f4bb1ac08c01ca09ad27e6b0001442844e89e44913801ca08db27e2722c8c68aa119aa0c26a0298a2806ea665ae0008b880749d99095e1858797a01239d900139800258e01697804087801e3e00cd50ed2864626302213c000508d914a565e12e1146b49dc2dd778b7c0003d2ec4f1588462044189bc212520008731d6420247380728236c9f89c8b231a2a8466a8309a80a65604953e852afe1d1c3814b860f9c18357020c25f039b7e1a6de84a63c1965d07f97018a930636342458c05742092e0f10183826c8500421a4f4838432766408492482a1589e93c95e1840200c61e5e8a2806ea66580380b21e005a102688e53f8f803286462e0008b88076630220066f44f000142364529593543b5591a4776b79dbadc76ab6c51ad2784b85de2df770b740003d2ec6b1880080e8028ba84d2de2e64584f90a2b4b99600d80083591f4ee39cbc9872e21d0389b813c000508d914a564bda870de4ec51ad20000f4bb4ae700e09c357f0e8486cc2cdb201d8d50ed71007ee201d72077ae61f64e647d3a920564691e22e2778b7c0003d13f2babf86b23e7e90893d001c780410d27a4f486004,
0x12c05bcaf1712be1c0010a515c5dc2637d0236e43c38306b6fc57a734e29dd3906d262dec17db706e5ed4386f276ac8d23af5b0edd6e3b15b2000d58a1b069d0bc06a0e801c9e89e27e2e22d8aa89e3b81c00d06e3189d9956b4152cb0cc71c08ee506b9262f26388b64e24a1594d2161d0a08616a0079aba7e6a6231a586469214ec605ab26b2ac7934b0e256c28940d800835847708016e003d97a05a4487e4f80658e9040040313d85021a4f4029470e219a3d87b012081c585570e0518f8396fe0958b81a6fa045898416220b5bb81b61e09ee38d1b8612e5f83fb7616e5b83cb721e2598369620eed982195e0905000013e1313c8704ee1bd3a86e4e61b4528ae00e02e098b221e0041d81228a018a194bea603b8f80307a099591a4784b843793b770b753fa88f0e3e1dfae0776b79d9ada762b65d7ad875ab5dd59f7146b48001ab2ee1309fa4202a4f803a414ce8fce713d36c91c40a45101588f8c5e1275602c14500c9240b9432960f413000ea4c71a89406b64e81b8c60b00d806d591020e4412460f51202f13a00e4fc6c93d10cd5021590194e200fdc41ef23488cc1026c8453c251ae5140314329600806007016d1439581190de4175b50d0d2429d85128df408db90f0d2c3258712adfc12dbb0b650430b5003d6302d35311963c9a06c0041ac23b8400b7001ecbd02d2243f31d208014a3b170352dc1e3130832cc1b31f0732fc1fb1105b2c41d80904104c5910f002e1c0a5c30969f00ca7b0a01c4333770376cc10c7b0f6c3c13caf0482800009f098294572790e09dc37a730da9d43703b025d4c0771f0060f4132b2348ef16fa7f511e1c7c3ab3ee28d693bb5bc1bc9dbad5aeebd6c3b35b4ee16ebb15b2000d59772161d012b7e1076ec424820fb2d80d31624c8348d20b49c424429070574754bc19052c546306c0041ac3a0040181c4188091cf22026320026e1002b1c02c00cdecc0013700044bc02001c0590f003c7c01ab2348ecd6d06f276ef16fbb85ba000d597713e13008db9038df0adcb40669ec280710632202631c02d2f00838400b7000406b0e8ac8d23b15b3e1c7c3b85ba000d597713ec54630c5aa42fc1c00d48c0541b8ef48a3f5219984825051f9408aa368a0074696192c38f39041f58b0c66a007ac602a6fe4341d81249205fa980ee3e00d3e0194f6140388319101318e016978041c2005b800213c8704ee1bd3986d4ea1b81e8264fea23c38f8564691dc2dd0006acbb89f0d61d00393b1104f443c5e1271602c83601a0e43a14500c50ca5b5a0a965833b8e0477283513f1b2d2c325871e72083eb1618cdfc86b540856403b38803f7100ea7c0329ec280710632202631c02d2f00838400b700042790e09dc37a730da9d43703b025d4c0771f0060f41327f511e1c7c2b2348ee16ebbc5bef09708003565dc4f86b2801d06eb100ad1f4c441408760039106008d104110b0f51202f13a00e4f46da4717f54c6294500c50ca590d27a010060091cec8009cc001243c0080337a01c05b7922c4fc6cb4b0c961c79c820fac586337f21ad50215900ece200fdc403a9f00ca7b0a01c418c88098c700b4bc020e1002dc00109e4382770de9cc36a750dc0ec0975301dc7c019090e89fd447871f0ac8d23b85baef16f83d04c000d597713e1aca00390e8045be0abb72072400de9680cd8a0298300ac83004b0814c859006902181d81228652fa980e21a4f40200c01239d90013980024878010066f40380be3e00daa042b201d9c401fb880753e0194f6140388319101318e016978041c2005b800213c8704ee1bd3986d4ea1b9591a4762b653fa88f0e3e1dc2dd778b7c1e8260006acbb89f0d64212313d1b60341b8590723ba2c89d89c2e01e8260000e9aab4a27e364068370b20e42745913b1403893e00e4f44313b32ad3452b490a762456585156e041837d0236f4255b9039210ac4b80c52006f4b4,
0x15c0eed6f3b75b8ed56dbb35b4ec56cbaf5b0eb56bbab3ee28d69000356c700b00a2e637cb790990620e3e8c72f6a1c001766f0df8bc1742e01b4458154864fd208fc47e2c49f0072761e89e9002145361509264c22e6306bb9608dc7867b2e151ad8c648e20522880ab0161a801eb180a8a280628652c8693d0040300294762e06a5b83c6261065983663e0e65f83f6220b65883b012082098b221e0040380b06c0341c8744f83b43890c2f236da18b5a9671d8782795e091248176ee06ed9821708016e003d716156e38d170e052e184b7060d6df8af7020c2de8cf6fa046dc8786f60bedb8371400004f81014a2b8bb84c97a0581d812ea603b8f80307a099e12e1564691d7ad8146b49dc2dd762b65daadb76eb71ddade77eb81d59f775ab5dd9ada0006ad8e1400d61d04413a18d17849800ea4c70a00376a2d6c6314d21635e1509284829d9308b64004e6306b9803dee5823b8a07dc78777121203515f4ea3fa4991291a181bd82fb6e0dc8693d0040300294762e06a5b83c6261065983663e0e65f83f6220b65883b0120818782795e092098b221e0040380be3e00c3890c784b85de2df564693c38f87567ddd6ad7776b79d7ad8766b68001ab1425c48b09f2e002a3d0662ea550b99532de548528ae2ee130bc8db6862d6a59c761e09e5782449205fa980ee3e00dbb81bb66084bda87564691d59f707a098001ab1421c4860194ee9d53d8eb4f29f6c58f4b180aac998e0d457d3a8fe4e666a471ba90c438b800a2ea434b990c2de3b53fa88f0e3e0bda870005d98e37a6f8e01c1386714e14bc27c0e03b40106d09e1ac23c8a09b2241606f276001c33850e05d4868194f63ad3c8c1b180a8351604ee66d3aa004e67fd3fa88f0e3e00031c704e153e0702e64300ca774e69d4e927b1d69e460d8915961455d8c0541a8af2733332105cc802189fd447871f00018e37c700e153e0702de3b40516f1725cc8797121c5d41648515921c7a48808e1a80107120c1b44aa753a76286058814b6183234e25ed302734a1dd148d94500e31385c13e00e4ec7693d0e8514031432965dc2637f04b6ec2db810616f467b8306b6fc57b8400b7001e9791b6d0c5ad4b38ec3c13caf0489240bf5301dc7c01b770376cc108a000027c080a515c5ed4386f276ac8d23ab3ee28d693b85ba0f4133b75b8ed56dbb35b4000d5cbc2800e53e8740145c4cf1752a85cca996f2a4294571770985ed438003565e13a07120c548b700a2ea550b99602e257c380020d63b4368c84ee9c13aa6fb10296c2053b001c9a604e6902a5a20828a017e260b7890178bb84c6f20bada8686f60bedb8376fa046dc8787020c2de8cf7060d6df8af708016e003d2f236da18b5a9671d8782795e09124817ea603b8f8036ee06ed98211400004f81014a2b8bda870de4ed591a47567dc51ad2770b741e82676eb71daadb762b65d7ad875ab5c001ab9780e53e93b1da028b98ba2e21f0b790c2ea0b2428ac9022ae440472f6a1c001766f8e01c2978b0b624358ed4a74c553a104970b10c90a20cca534b2139a9180aa451cc90cb4d6557b5755b55b1e154c62b5d508d54ed353118d2c32599505644b9d8f4f561ce9a740e9628605840a760874b4e25ed2054b462569047da3f1f51488444c1b11285b10d27a0080600528ec5c0d4b7078c4c20cb306cc7c1ccbf07ec4416cb10760241041316443c008070165e46db4316b52ce3b0f04f2bc1224902fd4c0771f006ddc0ddb30422800009f0202945703d04cac8d23ab3ee28d693b85baeb56bbbb5bcebd6c3b35b4000d5cbc0729f49e8740cd1ed170701d8001bb3422f236c0517321e5bc861712145d4164871e920455c7f3e92202386a0e85dc2637b05f6dc1bb7d0236e43c38306b6fc57b8400b7001e8a000027c080a515c5ed43ab2348ee16e8a35a4edd6e3b15b2ebd6c0003572f2c1d85b169d0bc0740145d4aa173,
0x107cd400f5c20296302d38621b224161742125c43048c1941b0011791d884c07a4902ee1002dc0010e200fb0f2f44349e86b0e8424194170748348cd1b2f6010820091cec8009cc001243c00b1c02d1306c4522108fc7d2411f76442127c24a6b47134b25b13cd84b6034c584d75301dc7c01ab11857100e89e000284138a515cd542cc5910eac8d23b75b8ec56cbbb5bc1bc9dbbc5be28d6903d04cee16e800356c481b93d0e04180210b20241c15c1f12306414b1b0fec5419cbb0d32d40e5be06b6e008b82316df03ac8621d2003e1702125d4164880b41b0011791d81c461a752456340f5831d09f092ab114c6b4713511ded2c96c551b513cd894000e4fc8334730b12c8394500c50ca5b8400b7000410d27a1ac3a10906505c1d00420802473b200273000490f002c700b4b6034c584d3601e31904e568290cb0724cc1a4278000a104e2945724902fd4c0771f006edd6e3b15b2ac8d206f276f21618a35a4ef16fbb85ba0f413000356c481b93a2782984dc1d0ae428023190c441c21cb90950542b5bc060c4416b8015b2c44b4841736d01716e014de0459770984349e90906505c1d00420802473b200273000490f003c7c01b1c02c5cc6fc83106dfc12dbb1092d80d316134278000a104e294573b55b6ac8d23ad5ae5ed438a35a4ecd6d3bc5be000d5b122f01b4ba17021226e0e8572140118c86220e10e5c84a82a15ade0306220b5c00ad96225a420b9b680b8b700a6f022cba82c91016ac681e6a2162ac880488055238bfaa6ab8b88602e637da586491832a41883b0e254360022f23b0388c34ea48ac8842b063a13e12535a0d1588c26aa1652193f4823f11f8b18b2276270b82ee131c2005b80021c401fb880748693d0d61d08483282e0e80210401239d9001398002487801638059bf825b762125b01a62c269b00f18c8272b4148658392660d213c0005082714a2b924817ea603b8f80376ab6d591a475ab5cbda870de4ec1e826790b0c51ad2766b69de2df770b74001ab6240dda313f20c574bc1069324d5ca127ba04e44f00014209c528ae564691e42c3146b48001ab6c29d0388c300e5051693f4584f51593b454514031432960f413000ea51904e2232742709e9508b4ae2241e806c0341c9d46888bda89106ac8d0bc00a2e2282472cb8f8b12448312ea550b99532de54838109716155c3814b8e2c2e183e98458a5f0397020c1be8116f20b99118363c196de84ab72072da896a547129306397018a5a0339600b50801863015d8a0296201590586c8381760c02b82810c830042162690791b83630e8f97d42603c1d81228a018a194bea6038bb84c708016e000821a4f48483282e0e906919a365ec0210401239d900139800244f00014209c528ae21e0078f8036380581e8262f6a1d591a477eb81ddade76ab6dd8ad975ab5dde2df146b49dc2dd0006ad89316134028b98ba2e21f0b790990a2b6408758fa31c360022ea434bc8ec2ee131c2005b800204f00014209c528ae0d61d0bda870de4ed591a4770b7451ad20006adbc37c700e18381090145e47616f1445cc5d9710c01c4189750592483bc8c09122023977098e1002dc0010e200fdc403ae3811dca0d4278000a104e2945717b50eac8d23c25c228d693bc5beee16e8003561ac3a10400a51c0482063e0e58b81a6261058882d61e09e5f83f96e0f2598369620ee578248262c887801e3e00d8e016776b79d9ada75eb61d6ad77567dc001ab14209d595591020e006a4602a0dc77a451fa90ccc2412828fca04551b4d400f1400e96301506a0041b44597122c9f07697521a1c4861791b6d0c5ad4b38ee1002b8b0aae1c0a38306ae041837f04adf408b7b05ede417377036c3c13dc007b71c68dc30976fc57dbd19f6ec2ddb90f16dc1bdb50d16cc10caf0482800009f0212f40b0a515c0ec0924902fd4c0771f0065dc2603d04c1bc9dab2348ee16ebbf,
0x1000284138a515c5ed4383d04cac8d23b85ba28d69000356c480d0fd488054a000748259c9e8d8aa2ab6268a969214ec28946fa0451fa5cb72072a6aaa9680cda28726280a6c09918300ac8300421692d08863a4e1958f83997e0fae101470c4353aa014e6670ba1092e2321238bf4865a49f8b8aa6316278ee4f2305a5864b189e53e0962760b53d8ea4ee292c38950d8008bc8ec28a0192481728652dc2005b800218797a21a4f4358742120ca0b83a008410048e764004e6000921e005bf825b762125b01a62c2684f00014209c528ae6a07501c00d06e2981d81263805ba980ee3e00c1e826564691d8ad9776b7bc38f80de4ec51ad2766b69de2df770b74001ab6241c00d0042164048382b83e2460c8296361fd8a8339761a65a81cb7c0d6dc01170462dbe07590c43a4007c21a4f40210401239d900139800244f00014209c528ae21e0078f803638059dbadc762b65591a4778b7c51ad20006ac8406d2e232015c190524180231506642c804b503891d8bdb80229e00cb7c0ea4f04b2751fc9cccd4800f85c08497518650ca5f5301c4349e90906505c1d00420802473b200273000490f003c7c01b1c02c5e4762771489ec7558712a1b00106b0e8dfc12dbb1092d80d09e000284138a515cc584d13b05aec56cab23489fd447871f028d693b35b41bc9dbbc5be0f413000356c483827c12c671390194f28093aa01f0e3e13fa880001c13b27a4f85d46180728268c9f9a228a018a194b07a098007522f04e93e13c2e2259011742129e00ca753a45c43e2732df6144a4810eb6046437d022de4175b90396d44b4b40a32c0709ac24aac54534a1869f416b48152d104144c16f1202f03801a0dc5303b025d4c0771f0065e4762771489ec7558712a1b00106b0e8dfc12dbb1092d80d09e000284138a515cc584d7871f09fd442b2348ec56cbad5ae28d693b35b41bc9d83d04c000d5b120e04ec168578381758c86220c0125c84a2161eade1dc48e2fd58125aa6314d68e228652c8693d2120ca0b83a008410048e764004e6000913c0005082714a2b88780163805a5b01a62c269a604e8a017c1c00d06e2981d812ea603b8f80376ab6c1e826778b7c51ad20006ad8913b4f8d286185682810d8882d20c012588962161eada02e48e2fdbc0c8aa6316c0072696190a194b21a4f48483282e0e80210401239d900139800248780163805ac38956fe096dd88496c0698b09a13c0005082714a2b9a20828901781c00d06e2981d812ea603b8f80375ab5d591a407a09851ad2766b69de2df0006ad8906d2769f416815482c4921b1348e726a69e968a1c90701862015ac09914161b20a04320c01085a4b42218e9386548a2018f839ab01625f83e6a007ae1014b18169c310d4e66724482c2e8424b8912924330360022f23b0388c34ea4893c9d64f63a93b8a4b063a2cb854b1e5cac39234f849558a9335a389ad8936a6acda592d47e4fa2f8888ae88627a1e890179a398527429a2590727a419b00f142603ca280628652dc2005b80021c7023b941aab4148658392660d249205d8797a21a4f4358748c8273a980e2120ca0b83a41a4668d97b008410048e764004e6000913c0005082714a2b887801e3e00d8e01696c0698b09a776b79591a4f0e3e03793b07a099de2df146b49e42c3784b85dc2dd0006ad8903714c574bc1449324d4381064ee2913c9744e65bec3923b2210ac09d14f8495588c235a389aa8596964b5a29e88b221e279b08925418e016b88075c2005b80021ca127ba04e65b01a62c269b00f18c8272b4148658392660d213c0005082714a2b924817ea603b8f803790b0c51ad2564691dc2dd778b7c001ab6240dc9e90639555cf5a4202ad3c602472d162cc6551258e0c1ab490a76fc34d851292e83fb7d022c68f0db9039488e04b40668380c31405282c364180564180210b49684431d270ca9144031f0735602c4bf,
0x107cd402235a05131811354069300049432965140303b025d4ccb0a50b92f0083571146b0cfaad11b700042ab120aa447aa711d7080a38609f22826cc31617182ab8a19723850807017c7c6a00502cac8d23b75b80f4133bf5c06ac019af132ee16ebbc5bef0970bbb5bde1c7c0000e05d43689f21c4e80d01547e2c52198927c01c9d87a48e5ad8f065a4c18d0824b21405a239846862d6a59c761e1cd2481748a39aad8f027a27a2d8aa4825b6af9860700341b813282185a984597e0f9a80446b40a2630226a80d26000928652ca280607604ba999614a1725e0106ae228d619f55a236e00085562415488f54e23ae101470c13e4504d9862c2e305571432e470a18262ca8b8d642603f8f8d407a099591a477eb80d580335e265dc2dd778b7de12e1776b78000702ea1b44f90e00a0580210910a41c15c19052c54b827a1869f429d85128df408db90392d028b4832a4e80b2771300ec0975332c2942e4bc020d68141ac33eab446dc0010aac482a911ea9c475c2028e1827c8a09b3181110d27a0241030f0e745c6b21301f04c5971f1a8ac8d23b15b20f4133c25c26ac019af132ee16ef871f0000381750da27c87005214058b8b180ae9e861c1c0ba9f46010600962499d8b31842482b81060e0c1ac273056f4255bf0d2c8d334b81132e871a4602ad302734e08c8fc58c500e290cc493e00e9dc4c2451cd56c7813d13d16c552412db57cc335711530c585c60aae2865c8e1424349e80904111cc203801a0dc099410c2d4c22cbf07cd402235a051318113540686b0cfaad11b700042ab120aa447aa711d7080a38609f22826cc001250ca594500c0ec0934316b52ce3b0f0e704c595171ac84c07f1f1a89240bf5332c2942e4bc020ac8d23b55b6edd6e03d04cee16ebbc5be6ac019af132f0970bbb5bcefd707871f0000381750da27c870052144e80b0072762209f89d27a21e2f0938b016400144284d55ad94006e04c068370b20e42745913b1403893e00e4f44313b32ad2428cb50396e008b7c129610b827a1869f53a34d11362163cb9094e00bcc852ae9dc4c14500c50ca5b5406930004b5a051318111410c2d4c22cbf07cd40221ac33eab446dc0010aac482a911ea9c475c2028e1827c8a09a0ec0975332c2942e4bc0200f4133b15b2ac8d23b55b6ee16e9ab0066bc4cbbb5bcf0970bbc5bfe1c7c0000e05d43689f62b6f40724c41c0628d2954161b20ba1420c01085a4b212415069c342218e13982a5660e938656465898f8399862c25f83eb8c156e101471432dc310d91c284ba00a2de0b4b98322e242a3f8c90d8008bc8ec0e2039bd82fb6e33659041624068358740084108693d61e5e8048e764004dc2005980026e000813c00050827638058bb84c42603c8780114a2bb8f80377eb81ddade564690bda870de4edd7ad8778b7ddc2dd146b48001ab0060b5399990e203bc38f80006acb782d00841c2e90b20242459c1d0af07c48b190c4c6c3fcb90952ec34dbc0616f81ab8015ae08b02773372105d10d27a010820091cec8009cc0012278000a104e2945710f003c7c01b1c02c1b00107101c1ac3a3b55b6edd6e2b2349e1c7c06f276ef16f8a35a4000d59730640108589b2122148382b83a15e0c8296321898a83397212a5a81cb780c2dc0117002b5be15e9082e48693d008410048e764004e6000913c0005082714a2b887801e3e00d8e0160d80083880e0d61d1daadb762b65591a40de4edde2df146b48001ab4e45bc1680d06e3c41c9d46c2575a89102f0028b88a09324d6448312ea550b99532de5481d8122ee1318e016708016e000872849ee8139ad0521960e49983484f00014209c528ae49205e3209cea603b8f80307a098bda87790b0c51ad2564691dc2dd0006ac3880e0145e488171141224189752a85cca996f2a41c00d3503a80e00683714c0ec0975301dc7c01977098c700b38400b7000409e,
0x148272d22880b2c19eaa92eab87baac05871c08c1b00db941ac1c88298e0a11f93e8a017e2405e6b665c9d00727e3649e8866a80cac998eb1e3d4a08616a0111c585570e051a984569a225a58be692145a38a368a3865e03db8e346e184b97e0fe5c8ce96e0f25a8979660da5883b1400005281028652d2481728a0181d812ea61e64504d91c2853b898b7a5e5c098a90a55c4f808b82015c28470d40083680e9120b1591a407a099e12e1770b75dfae0776b79daadb766b69d8ad975eb61d6ad7146b483793bf0e3e0000702ea6b40816848c056a892c4823ed1f8fa8983609e00727e1c628841486626239642760e98a02962015a0c02b82810c8300421692c8490542218d8c01a84e60a9386548a20002032ab01601b00d0720e48693d61e5e80483342603c878016409ed919db63e75f8f8f94f430d3e842b201d9c401fb883de608344ee260a280649205ca194b68a3865883b6921465a8976962fa5b83c69a2265c8ce6ae22a61938282185a984597e0fda80449780f41d812ea61e6c78f570e052e184b914136c998e716156e38d114000052810b7a5e5c098a90a55c4f808b82015c28479120b0350020da03a470a107a099591a4778b7c3793b77eb81dc2dd146b49ddade76ab6dd9ada762b65d6ad7f0e3e0000702ea6b5aa03202a9047e24723c8fcb513e00f5549713d43e5140324902e50ca583d04c003a934c2800dd2231927490a2884102a90c8ea412ce91ce4d5525d5449654d3d28fc9f4500bf1305bc480bc9240b83d04c003a9344690d301ba446224ec1d1b527405a2c9ef000510a134a6ac501aa03907201085a17212858869a720e69a112a184a7940031e642438048330cf65cbab8e046c9c495ca0d70aca6cc705042c6bb5b18d09053b1d37c0080610d27a50430b5308b2fc1f83b025d4c3c80701643c00f1f1f2ac8d23c25c2eed6f0000d66b450b514f6c84020370100c80c20f1ca82cdfa0d38684431d212ff4acc1d270ca0018f322424c600281a00e4fc5c13d13d13c7745b154000a2142694d58a013a072058ee34c47aac0d04b83eaed56d800b786b452810184d54de2b03406b0201a917a69ca29a51fe68c6acc11a12b8248a400027c070a1096aac482a911ea9c475c45237080a3881ece1827c8a09b230ad1af1326ac019b15aaef16fbab3ee28d693bb5bcac8d20000e05d43680e00e4fc3893b0bf1442734d14b62499b810616f40727c186c514c27b1f2018c9f1e0024380b13d13d16c5503801a0dc099410c2d5c4535308ad6814354068d40221432965140303b0246b0cff5332cab4468a50b930c584bf07d318114c0013700044bc0209dc4c5c60aae2865c8e142a9c472a911eaac485c2028e1827c8a09aac8d203d04c6bc4c9ab006ee16ebbf5c0eed6f3c25c2ef16ff871f0000381750da27c0701841e3950691aa425fa8e97c4161b20e05d8300ac830042125248587a422471239cfa484a1938270040308693d0120b58a9706325c58e0eb4f430d3e853b124cec28947020c1be811b7a12adc81c9702265a051ac4aeda604e6906562f8888a017c9d01a00a0590980f00e02f8f8d44ee262c605a7080164482c0700341b813282185a984597e0f9a80446b40a2630226a80d0d619f55a236e00085562415488f54e23ae101470c13e4504d980024a194b28a0181d812ea66585285c978041591a476ab6dd8ad907a099dc2dd778b7cd580335e265e12e1776b7bc38f80001c0ba86d13e4380b00421a854859a521240c83902838a6e109290004398eb180120b52590a29a8448e42a125490940020184349eb0f2f401c05f1f1a80008700463ac9c0402701800cdf0091cec7075a7a1869f46058b318e0c1adbf0d2c80b64ba1c69180ad5c3e0d382323f1631644ea433124f803c472c89dc4c58c0b4e1002c890589240ba451cd56c7813d13d16c552412db57cc303801a0dc099410c2d4c22cbf,
0x10a32d44b9430585ed4386f276ac8d23c25c26b00803b024ec56c83d04ceb56bbbb5bcecd6d3af5b0eacfb8002e41c0b80a12769f42101548e20522880ab0161a804d9121f98e9be0040300483300a51d9011163e3818b87d62642d888dd21e0040380b91832a4584f90620e3f8c98fa31f8fa892ec028360022de5793b8a44ea9fc358764f25d1399d8b0e48ecaa80b221093e04c71007ee20f79820d1acaba6aa119208fc47e2c62ea2506c0349f0070720592198988e590bc8ec2ea039bc82eb6a1a1bd82fb6e0ddbe811b721e1a58be96e0f1bf825b7616da78e3976649c3814b8612dab88a9864e1248172f6a1c3793b564691de2df3580401d812ea60681e8262860b0a280677eb81ddade76eb71d9ada762b65d7ad875ab5c001720e05c0509402784e81980570a16ae003db1a07a5e844564691dc2dd358040000a14fa1b64435009a028b7a112ee0e4bc8ec2ea038bda87ea6068001720e05c09fa7c09849906a502122cd059bf20e176919e183e2469097f83a15c00318e3cc598d00800a11c0a5c307ce189a4be08b638463520c25000393d16d12c95b470824fc3893b0bf1442734d0569f00186c0041ac0c4473080e006837080d6814354069318114c0012d40d789e000ac5022b2348eed6f1ac0200ec091430585140306f2760f4133c25c2ef16f8a35a5eed548002e41c0b80a46842800c1316f60bec10e9b6e705591a4358040a182c28a018000a00721b53eb470825e1399992dc028bb8392f23b0ba80e35600cd6010ea606bc38f82f6a1c001720e05c04fa7c0060653d8504f21c13b86f4ea1b93986d4fea23c38f80001c13e1770720c1c0133b7a12ac40a5970225591a476ab6cd601000027c36a7d69a0ac0aa43312904ab23f2aa4eca490800842c4d9070bb0742bb192b121420b4c05691cb5a451cd56c781410c2d4c4658f1eb2287031e0cb49831a10030e1c0a5c30720101390d27a02473a7c032c703f326178c8088a7b0a043c00976015c7d4496f1449cd40a773b29d4b9a791832483bd960cf230245900ed6301548808e5e47617501ce1002dc0010e200fdc403ae3811dca0d40e006837080d68144c6044d501a4c00129240b9ac021d4c0d1430580f41303b024ac8d227f511e1c7c17b50eef16fbc25c2ee16e8002e41c0b809f6a3118358181f69000a93c00e90c8ea3f2d44fc3893b0bf554f545109dd4c0d03d04c9240b94305851403000072501222466980ac08b7c1576e40e5840a72d028b4810c4f00394108691c8f24323a8fcb513f0e24ec2fd553d51442734d0832006f314053060159060084245a4842b1091523182ff4a4e15201ca8380c20d38c82ce2d2e3cd0aca690b496d501a4c001284c07b0f2f44349e80404e02473b202232302438803f7100eb261792483bb8e0477283531c0fd22023b8400b7000410f002ac8d23b15b26b00803b02450c1614500cee16ebc25c2ef16f80013e0e435f1e2ee9f50801802a9147ea412829240bf530340f41300047c909231410860c1c00acb7a12ac40a5970225591a476ab6cd601000027c35a7d90ad34208da28004e2a0ef2860b0a2806000d45aab5b06e100b935308b639644bf07ce19471ac020eed6f2b23480004f86b4fb70c1c89cea60680046406452c1e826ea60680014305805fa981a0009240b806ea60680014500c04ba981a0000ec0907935804000753034100d498134e5dcd297634658c5284995e040d789935600cd8ad57567dc001ac020100d48bd34e454d291434644cd789935600cd8ad50006b2578100806a45e9a728a6947f9a31ab2b8248a400028425dc23baab0cf9ad02027c042ab51aaa5462a751770402b8508e1a80106d01d224161af1326ac019b15aaeacfb8a35a4eed6f3b85baac8d206f2760003817501c09c0281a01239d0980f21e0059317564676d8f9d76405b18c91e6382078f93a4f430d230154fa151219cc,
0x1776b780009fb872fc1f03d770b74000a1b812f01e808770b74005c013e02057bb75b800050dbf0a61a5dbadc0012ec4fdbf0a433ddaadb000286de85119ced56d8001432e42804a76ab6c004b913f6f42505b766b68000a1b7613c1e3b35b400050cb70781e1d8ad9000286dc84d12eec56c8001432d42601c762b64004b513f6e40e03775eb60000a1b6e0dc1b3af5b000050cb306c0edd6ad70002865883b042eacfb8001436cc108247567dc000a195e09093ab2348001ca5d109208d591a4000e3ae58230aaac8d2000b8ce2c2281f56469000388b8a07c0a2b2348002e1387028015591a4000e12e080506aac8d2000b7ce0c1a830564690005bc7020c012ab2348002dd37f04a045591a40016e1be81105eac8d2000b6cdec1781b564690005b26ee06c141ac02000263b5a050228d6010001309ab8440686b008000982d501a045358040004be6a610c221ac0200025eb5008438cd60100012e9a78381126b00800069b2e0198be358040004b66960c8289ac020001a4cb405c28cd60100012c9a38201c26b00800068b2c00c838358040004ae6860600ca7f5100013c2744ec9c93e27a02e055248170008f92024248c9100a80a2f6a1c001782e45c0ba1762dc0280394500c50c160002804e89e13e00e0005280e146b48000a013c0000106f2760003806a0d80080683d04c0ec0900006c0e006a04358043ddaa914a038002b102c0341cabf06e599b0a4968c8e9a11bb99a34e5913695c1241d81207a09a320322860b0a2806358041e42c375eb61d59f7000294070a22dc02a490772ee370350028f66a4368f26ee06ed998f61c71dc7023afc14a57038a942d53e003b941a9a101813c000bc8ec2ea038508162f6a1c3793b564691d59f749205cd601007a09ba981a784b8451ad20005c83817014800c051770725bd0927d040c7cb5d5b5680d8068393da91821b510c290ccc23f281158da14002cd4c22cbf07e5e47617501c5ed43f530340ec0903d04c6b0083bb5bc000b90702e02840b02371e332e506bb2e152638286b67c6b19cf9262f19382700a51c048206381f98b87d62642d888dd61e3724404d90620cbb08b8fe3263e8c78f64c0360020d60aac681e2f23b0ba80e6ee06ed98216f20bada8686f60bedb8376fe096dd85b708016e003d97a112098b221e0078f93a564691e12e13580403793b770b75d9ada75eb61d6ad77567dc000702e0285a824706ec793e8200b0d4026d591032243f31d04e014a3809040c985e31f1c0c5c3eb111bac3c6e49219922c27c831065d845c7d18f1ec9806c0041ac33d970a89f02641316443c00b8e046c4d2ff1f27572835a4602b31c142454cad6c49d5f57353d55a411f68fc7d45f36d1684f44a16c0d80693c0660e40b2433125e47617501cddc0ddb3042de4175b50d0d1c51cb306cd2c5f4b7078dfc12dbb0b6e1c0a5c3096d5c454c327111cb213b0841bc9dab2348f0970a4902e6b0087530340f41303b02450c1614500cefd703bb5bcecd6d3af5b0eb56bbab3ee000b90702e0284a001631a5dc1c9791d85d407753034000b90702e04f53e04c0ee1a8014931441b44596e0145dc1ca7d084e3811dca0d731c1435b32a5e47617501cde4175b50d0d2428cb512edfc12dbb0b61bc9d97b50eac8d23c25c26b00803d04c0ec093b35b4ec56cbad5ae000b90702e02849d8421035602c2460f4d402690a29b2243f42a124c741390d27a00806009040014a3c13164c985e31f1c0c5c3eb13216c446eb0f1b843c008070172486648b09f20c41c7f1931f463c7b261c7d449760141b00116f2bc1ac33a793ac9dc522752449ccb7d970a963cb958724760c745813a25e47617501cddc0ddb3042de4175b50d0d1c51cb306cdec17db706edf408db90f0d2c5f4b7078dfc12dbb0b6d4c22cbf07ee1c0a5c30960d8068391051202f3451c32c41db8e04772835cc7050d6ccab49,
0x1e3e650bb00a2e227e3d0666ee06ed98211400004f8010e0008ba8072e6018b78030005e0008a80040321814e00a31085004a68950849a820e50c8693d61e5e90980f21e0040380b65a570049a1e3e650bb00a2e22824c9359120c5ca049708016e805bb80020380022ea01cb98062de00c0017813e00437070004000ba8070da1c0010002e601836070004000b78030045c4070000e00089a3870281b0015c307c1ac2458e1192f821b8803ed4830dc403ad400b09e0002840494000c9f003c8d1765c8018000e05c00100570a0aae003db1a07a5e8426a2184351606a610dc183597e0fedf8534ee194b90032e20393e0072800180007014202411b8f0cf7282d5970a931c1435b04c4fc093540693002adc503ee242406a2c0e0c1ab4b064d24173470416fc29cb70792d4264b306c2800009f00d2345da770ca5c80197101c9f0038000e05000304700809c0482d21e0058c97162e3a9931756369db8f8f94f405d3c8c1b180a98e0ed708016e003d97a109a8858ab2026cb067ab87b9c702306c036e505a07220a63828890179ad82627401c9f81227a1bdaa034980156e281fb122b2c38f3712122c58f40d4581c584570e051c18357020c1a68336fe095a58326fa045a482e6f60bda382068a066e3859b8612edf853b7a1465c850b7613e5b83cb721365a84cb6e0de598369620ec5000013e018bb8392821a8bc8ec90437e420ba90c43e468bb4e618d3a8644ee194b90032e2038000704f801c0210910a42c4d9070bb06414c1d0ae0100600337c4349e80905a43c00807528c7040b202d8c54b431923dc7c9d3110269180aa451008fc2e2412cf5449644c16e90c8ed5525c0d8068391051202f4500be001a23486984eeaed5901201c9d85f27a4222884e27e11a2992f69a0cda783897212a5d852b780c2df0357002b41c00d7045803600206e018358486b40a1c401f6a80d263022b88076600099082ea468bb4ee194b90032e20380007028027c0302e69009a5a81c68e042dc011b6c0bdbe075070035bd15f0d80081b8060d6121ad02871007daa03498c08ae201d9800244f000142068a086927e1a13e80e4ea18a468609001f0bc8ec0001c0b880e04cd68143540693182d4c00ab72c11dc503ee3c3bb890901a8afb4905cdec17b470412d4265b706f2cc1b48d0c124c890002e29d09f14014206802b850557001ed8d03d2f4213510c25000393b0d64fc0913d0ded68143540693182d4c00ab72c11dc503ee3c3bb890901a8afb53086d2c1934905cdec17cbf07f2dc1e4b50996dc1b8a001d234304932249d4310000e05c53e80e44916c5514004cd5c2234905c4fc38cc30ad2d40e45109d71822db8022d1c20b4d056e2865b7c0ea0e00686c0040dc2006b090d681438803ed501a4c60457100ecc0012d400b09e0012003e48d0c1238dd0000e05c53e8a001c00c5280e0005c8381700060eba981a000d11a434c06e9109db1102604ca28062860b0003552800ddad8061b20ec090006aad289f81210c0ec090006aad209e86f0c20ec090006a2d48a086108c0ec090006aad389f8462a8294070000e25d43715314a038000712e61b4a90a501c0003896f0d8704a28062860b0d6010000281a3839b6e040d79ac020ac40b000140d400b197ea6068a182c07a098003466b6d55a414027c098ca83b0240f4130006b6d209d86b631d4c0d0002e65e0a0a7c0d468fa981a0005c4bc27c2821a4d1753034000b89784f84fc3419bf0e3e0000704ee5cc32a00f0e3e0002752e6190fff871f0001399730c63fbc38f80001c13a9710c44f81e826ea60680013b47e1709cbc8586002e809f0b61ade12e1000286e54c60b4089e12e10013184f8221a2efd7000014371c2c8b077eb800009fb8f30c2b0f7778b7c000a19817102a81d778b7c005c413e07404bbc5be0026009f01212dddade000286e184b07eeed6f0001432fc1f83e,
0x10621c00138400122000800000016e0000000e10001102f0005a80030012200080813c000005c000005850803000d400180014200c0009e00036dbb81b686062d982195e090bc0010002840197a61c1ec049a1]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_3 (List.range 16) (by decide) unsat_3

def F_5 : List (List Nat) := enc2 4 4 (rowFun 4 f_5) (List.range 16)

def c_Kw_5 : List Nat := [
0x10000000000000000000000000000000000000000000000000000000000001830800003900000000000000000000c14718006080018180000000181000000180001410000000000000000000301042000be800000001802ff0000002a000376000000005fc000000000007c8dd0003e200000256000000000005fa094000e20000017e1f03debec0017c000000000000000000000000000015a5528000000000000be8000000005ec002f9000000000000000000000006cbe0bd000000000000005ee000000955ec44400000000000000005ea0000fa5427e7b8002f422043c8710d000bcc9f2530004f49e13b27400000000000000000000000000000000000000000000000000003da1fd7925200000000000000bc4000005e0bbc002ee000001288945da9400024f000000002ec06000086000372938000000fc934dc24c2f2000000000000017580049600000000000000db85f5d45e0f6000000000001b65d2ba0000005ce00000000184b98bb9eb5ca385720000006d5719ea000000002e200000085ae12ecb80000005be000001b44945d56f000000000000002726cd24add49091d23245000b709c13748890d6d8000000000000000000000000000000000000000016d0e0000000f4ad9000000d92d83d0000000005ae37c001b1000b58002d506a000d81af0000002980026c00000000000001212d4000000000000002a849800000904001e7000001698000000003ea400004d40000000079800000000b48000002680000000035c000000a95a28fd682cf3ca000d6ace3c8428f19ac000b35662cb5940000000000000000000000000000005920011f2c8000000000000000011e8de0000000023c476b1c000000f88e91ca38000b191bac50008d86e9e23c2780000005880000000046a37000000000000002c30000011a00046600000174584000d58001824ccd51df0004c8000c03528c8d40000000000000000000000000000000000000008c4000000000000000000000000000000001608000000640002e00000000000000000002c02120015f8000000000000057c000000130000bc0000000000000108000af4092bc0380002f05d0000000013106800029000124000000000005cc001de4600006d800000000000001b40015d8110001c835000000144000005743640022f00000000000000000001720908b82322d0002a0000000000015c86900036000000000000000000005c41fab807cadc0000014e000000002e00a91616f1ae41c83105122000001dd1204101896e0b81c438045000ad9158a634ead55a2b35640000000000000000000000000000000000000000000000000000000001589a6000ac0981a5000000002af3b8001570000000015680000040c00102558aac000000004042816d14a23d55000000000520d604800000000000000001a44548a4000003460011400017e238239a234223400000000aa4000002d8000b58000000005f1db0003540000000000000227000000000bd3400000000025e898001da33e00000000000401128003b2000970005504b43785b2d45a4b416700089000223444885100000000000000000000000000000000000000000000000054e7603d8d40000000000033ca990f8000000000012c43c1a00019d54a87433866548000002a307aa890e21b000000002a100000000000540a7c5e16643419400000000000ce0001760000029e4320b4cd9d70000000000000034c460000000014ea9c046a6c0019a0000014d29909e000eb218256594cc9640006607f92a2c600000000000000000000000000000000085c6906e3aa65cb10fe2c20010b1d42525800015f0f4080af0002ba57094127000000000001a24985d15b146568000003a6854cb000428288caa130000014c0fd24a0014b9d209c744002123a04902d00052c564918b94221900b81b02c0600400701a02801005,
0x11423ec0000000000000000000e540000072800000000000000000000000000000000000000000000560000000000000000000000000000726000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a50abb9200000000000000000000000000000000000000000000000000000001a08380000000000000000000001c8800000001c838f0000000000000000067800000000000000000000000000000000000000000000000000000012239ea4d490fa41a0000008b522650908f9240001c71ce520a3d4728d0000000028c516e34000005148308fb8c1f018c00000000000000000000000a0ce512e2dc5389710734e60000000000000000000000000000e1dc3385000e11c1800704000000000000000000000072d4428750ca15059561ee3d87a993702a11c037f506a09bf37d6f8dec0000000000000000394a05052804129fd042076f42e05bb7919ade1bb8000000000000016c9f93ea7c40c724e406216a555bb1c714002dba8104f69e8c900f2a89e5ba19100cdcdb9371000001b836f6dcdb4000006d8038020030000003c80c00202400153072dac0036a000000000006d20000000000000000000000000000006d0000000000000000036700000000000000d9800000000000000006ca00000000000001b2000000000000006c600000000000d89b0800000001b00006be00000000000001af000000001aeb5c00000000000000d6c00000000d69ac800000001ac2786aed59aab540b200000353000000000b42a400000000000000000000009dc0000000000000000000000003520000004f800000000598586a200000151000000001c64ecd400000013c0000000013a15ca80000000f0000000001582200029e0000008a0862c8000001e8000002750000000020523c3cc000000da000000000801080034f000000c820469c000000001e4000000380762c400000000d34000004e89ccc78000000008e8000001041b8cc000000000890000004e0291e20000000004cd300001e05863800000406d2c0034a4e432da49c540400000000000000000000000000000000000000000000000003480000008e271000d1c8d98d0000000000068cd14003443889c0000002349bc000002323c0c6000000135a1918000130258000000000009b0503bd3726d4020000026c00062c003424d645d350001949a4648001340880000000000134116386d0400340000000000b00f099c0020000000000000314220ffb3f000cf8000000002647733d00062533000000000a70ed3fccf0c41fd0d8cecfe14d130994a604a296000640001d83ac751fb000000000000000000000000000000000000000000000000000026467400063b39670000fd0af000000003370000019b14a66a0019a00030e00199b322921dca40000001840000000021c433313f2000000760d651c002630000000033000000000262000cbd970001d20013080015c0cd96800000001960c63f000000000656001300850747080032a652000000000001d4e08000000019400000061819185000001938004bec988a884380c940032412e978a3323000001910c515a00000000188000a280000000000000000000000000000000000000000000000000000003210000012e800000c818f8490e8610a200000000000000000450000003eec780031d30650c619f6000c718d800634c640e9f51069718c0824b60018bb1630400000000000c54fa3140001cd2d0e8626605893112262b0002590000000018062000000258156c3d871121ce00000000000c340000000020586000000c2cbf800614c242a800000000df9be1cc5f8f98960000018430702a6f413800000000a101a00095c728003780000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072c00000000000000000000000014a80000000000000000000000000000000000000000000000000001080fc41e00000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_5 : List Nat := unpack 11 c_Kw_5

def c_P_5 : List Nat := [
0x1512018858fe2124a4839628625100100400ac69968a56424024c8ca91a45c360090d6124868b58f691404a0ba508ecbb0172eaa1dc490798253cb9a712e29b1c18d99763c8b7a4770a5ca5e8f32f29193c93c4ee4ed3a93a4e64e6cea4472a4c66685870c4c25f14e6fc5c65b0f16f45c25911c6f05be580880e24845201300e02087800a68b250980b0de718bdaf4564843ddb3a75ad59d7b57766d65ddb5d790d2ddc35c76cd6dde35e0006bdbbf1e4229140486d22e1ac24c8c2d91ecb486f38c001bb8707105d5438090da3203584990c6863d9680de718003770e0e08b9a710121b46406b093218d047b2ce1bce30006ee1c1c11714d80243698a0d6126441a28f6598379c6000ddc383842de91c31a7d3949ed43a7f5ede1cc80000e09c93a2764f05e5230062165608492220e2e20902621a2d40200401282c0194161c1680380821e0028b8c00006bf8f2118f65dd228090d69b0368c8916356430be63e7d18d2598445720f8b92180188391e21282c85a890e2485c18d99763c9c313097c538520134166aa8c97341a8ca8da3341e36e8fa340de719ddb5d564843ddb3a76cd6c001af21c844bb8094160188695c20e47884a0b216a26119f401001001941a2e3010801a41eb3106acb416b28028c3a68b25968a563c3558b1da6248958822461c168bb0172f2bed0980b21e00003808e3ebe93ca474ee9193aa454e6910ba9692e65a0b89672de59a4cb489149b2411ff8fc6223e187afc52e3d0490d402436a712f6bd0379c6000ddc383796f6dfdc3b94b3a9100310b14241c8f10941706d2b80800800ca090d4fb45c9900701043c00000e3cc3d8b80441483107acc00c4242690723d05d8500800800ca090d4f842ce451735201c0410f0000038f30f6260110520d5966fa0a0590100108300600650486a7b21671c848b4a2e7780380821e0000071e61ec440220b59406908acc41eb2d06aca416b2400212a68b2431a7d3949ed43a734889d522a7748c9e523a7f5ede1cc80000e15fcbcafb3949f03197802e9ecc897701de1cc827f5ec5ed7a0000e05b8b81722e89c93a2764f1c7d7d0172ea5a4b99682e259cb79668f4124350090da9c6ce2f92ee038bca79e3c014bdaf40de718003770e0e53a9af90c69e49e2772769d49d2732729f53d27b323c7802a7f5ec003a9d9c5f2841588cd55ea2156b8a556e2554b8854ee1cd738b56ad57ddb3af0e640002b2420dbbc39900009fd7b36df0e6400017b5e8db3c39900001bce301535216cd392034a3e0d191f95c0945200c1422244f83fb84bf6dfafb55884155af9552bd953af455edd0d580f56227cd680ae3c01559b7535e71ba9190362d51d5a77146d4dddb5d76cd6d5ab55001e1cc801534e1c0d28f834647e570251480304f8551420dcd4b86b8abfedd2f935e718d680a35603f8f005ea464153af4552bd8d8b547569dc51b53778d79d9b59f76ce800787556be40a9a50de68c8fcae04a2900609f0aa284201a970a69dc1dc55fd6d97b1af38c6b4051ab01fc7802f52320a9d7a1b16a8ead3b8a36a6ef1af3af6afeed9d000f0eaa57b02595e1105200c3440544f83f14226cd4b8434ee08d2b81b7ebeada2f435e718d680a35603f8f005ea4641d5a77146d4cd8b5476cd6dd6b56f76ce80078754ebd1b4e28696001e434b6d18a1a580078cd89b3e28696001e13616cd8a1a5800780d81b2e28696001df35f6c98a1a5800778d79b1e28696001ddb5d6c58a1a5800770d71b0628696001db35b6bd8a1a580076ad69aee28696001d9b596b78a1a5800762d61ad628696001d7b576b18a1a580075ad593be28696001d5a776e5eed9d00056ad55b8fbb674000d8b546e1eed9d000146d4db57bb6740031434b6a9889a9b0e379895aa806070d092ee276adc780283a0f0dd99d6294efd48c806e6d6ea9a5f866e6289b7e1b6af875ace1f6b9885afe2b6c2003ddb3a,
0x148a4d921a434829091fada00092196d683e6018848d121674c868b920e5661504884c50a0f0ab0004398db2364e00cf891690c89dc102469c042df03f9741044f00c14a2295921076cd6c51b53000281580712f26b4f80172f2828bab7e2e6df4b8b7b2dede8bdaf4f0e640001760e09ccf78172ea5a4b99682e259cb79668f47ec360090d652ebf9dd2f2918bdaf40de7180017661c1c1bbb424f09d93a2723dc18d3dadc4fa6c93faf6000c39a12784ec9d13957f3ba6edb08bf560228d6015356a40d499334e480d28f834647e66858362d51e434b0006b9532a8554ab1575d114a68c048714d21ac2486d19521c46c7b0b526052b1b156c3c0cb2c288008c553459284c05c1317107cacc302c41bce3000e3c41dbbb82708de5bdb942ee6280d21118083c9951604c8351280400882caa0094481c4fe47a0dcc38c500701084c05c1317108068000e3c41dbbb82708de5bdb942ee008c52658f83fc38009620254368ca0080124c0a50d612404814658a263d85a00e022098b8828164379c6001c7883b776f2e50bb80261c628f85c03e2ac0453843146b00ac88346d44ee9ab462c718a30f04ccb06180400800d2c9a90b668c221a72406947c4cd0b12b8128a40182852ad2847745c60210034d3cdb31b17c27c1faab3deaa4f720d46c83cf9d8b4d121c645bf04801c0453459284c05c131710609241c32b080684242ba6bd3e00923cac9081b16a8f21a5bab4ee28da9bb66b60038f1074145dd3e86d704320be355578ac0451ac02a6acb6dc4600e208bc8c200c3c0cb20633304a79a30886a42dcae04a6c5aa2b2420ead3bbbc6bc0020942535c5dc36d2914a690d30034b2054d68103561c4d489134e29cd28a63462425d06c97e10a5b83a9660da58828362d51db35b776d75d9b5975ed5dd6b560006badf31a69c2852a8f39787745200c358054d596d1420acd485b34e1c0d286f346111dc35c146d4cd8b547569dc001ae13cc39a8caf3ba7c15808a6a2774d60153565b4d184435264cd392034a3e25e8f395c0945200c1429cedc17a6f821e40226628c2d8781955a95401004b807c402980708966911e0a38b09549ee5567bc4f83fb7e0918d8be90e320d8b54770d71d5a77146d4dd8b58564841db35b00001a094198426b8041770dae0906a363e0ac0453513ba6b00a9ab2da68c221a932669c901a51f12f479cae04a290060a131eab52adbc2f7700f8b8022ae10c5484551220d1b1861ec3c0cb1c3e6008020053014911b5223c348161aa93dcaacf789f07f6fc1231b17d21c641b16a8ee1ae3ab4ee28da9bb56b4ac9083b66b60000341283b084d70082ee1b5c120f3e6010019f300a6018e9a36362fa4498a90e320360090d69f292236a447850701a41a89505954012890bb0172f29193c93c4ee4ed3a93a4e64e6cea442eaa1cb7a472e69c4b8a6c422915ca93171241dc313070a5c9c18d96fc5c5bd1706f05bdbb1dc0e24866685898253e5f14e97a3ce5d8f296c3c65911c9602225702514804c0380842602e098b8840340379c62f6bd1e434b778d79ddb5d770d71db35b766d65d7b5775ad59d5a77f76ce959210001c78839af4f8b300282662c7698705a9047fe3d049a2e4c80071e824dddbf9774148310786b4f8b2c028266248958705a8fc6223d0490d402436a59a2e6a4038080de718003770e0dedc13842efc7a0942101082906a2500800cf9805300c74d1b1b17d224c5487191488f0524588001c13842ee01a1080841a1b52c8090d661c368c88fa892430be6226f98d2598281660f9590de718000706f2e08bb9070128900d20f4fa8353e20b4f684c05800e3c84086a7b40a8380d009028834e420b38f04cac2130160038f21061c42d7e804006510048148604a60992200e020028c3a68b250980b001c798732c212bec020032880240a4302c504c5c00701001461d3459284c05800e3cc3996107,
0x12729f51059d488e5498b8f580e2d5eb86260e0c6cb80572df8b8b7c570de8b83782dedd8ee4cd0b131da8cc369f2f8a74bb1e52e1a74b61e32d1a64b22392c0444ae04a1c4908a4026ac466bc8696f09b0bbe6beeedaebb66b6ed5ad3b36b2ec5ac3af6aeeb5ab3ab4efeed9d2b242000187f52686d80d61af24201c9e87a27e4aca08bb2761922f3398b4cce2932d6b67b1aba5069e6dacba70b269bac5a680d802435a200780041c8ea8c887c1b8c428675623a17076008a28030de718000706f2df5c0b8270ee29c77524fad8187b4344001ca083c27e66c9e8d227613a2bb308a2cb226b28892c99a924c698ba1a42e2688926c726db10d02c233eb00cec003796fae05c39444fa5081e86b44001ca0a2227e8849ea2027687c001442851910f81534e174d285c3521a4d185098010e5d04113c03050a3b3560c257a2435e04d8705a362d51de35e76cd6c51b53f76ce959210000d0cbbc7b35829112015352244d38a734a298d189097e10a5b83a9660da58828362d51ddb5d766d65d7b5775ad58001ac35c6a850a3b2715fd3227c0c61a804a7b2aa9ccc92751e89dc7aa791ec1b44ba7f5ec1bce3787320001a19778f6dd8382362715fd3227c0c61a804a7b2aa1c48b48617c1b44bb82048c6838b7703d6f81fcba0836ccc689e0186a80a8a10566a42d9a70e0694379a30889ccc92751e89dc7aa791ec6bc09a7f5ec1bce3787320ac9083b66b6ead3b8a36a66c5aa7bb674001a19778f66b0524af448059239c948aa0121a094829fd1fa0828401c1eb232824a89f96427a6609d96328a00d2480d000d0fa944742e01ca092a27e590a1a1727a6609d96388c5141c00106ec86a59ee076008a280349203400752078d0d871fc02c91d66a453c690c84a413c48fcd5800490c3aa59ee00e50d0b93d330000a230e2804f89d447326890a092a27e5909d96389cca6230c406c0041c8ebad07cd8b8bd658698bb0172ea118b98d42e2678b792d90c9a641b3f8fecf63ea65706bf1bf2546f4bddbc2f5930d2adf8e1b744fedb179b68440bcaa772a959b08bf69eae9a522d68cadda222b68440c1e9ce56022ae89a335e486668589763ca5b0f19644725808895c09452193492034a2803076009579cbea6028d60f88f67f15390c5524355590e55a43ed901e2f6bd159210790d2ddb35b766d65d7b5775ad59d5a77f76ce8001aa6ee1c47c12061e1b93c8f64ee3d53a8f44e6648bb0172ea5b0b79a22e6684b89a091a62e44a0090e459c40207086e5c102468623cbc9f0b88156e0204b7c0fe5798d5627304f00c1420763d9fc3583e2d901ef0e640bdaf4564841de35e770d71db35b7569dfddb3a146d4c001aa6ee1c45219300c434cb90b1fd0c4a20020084257d90751201461b2d14b265013941c97405989e018294451ac1f00247c8700121b4fdc7b0b41aca59763dd5fceeab13da43c0053459284c05f1f07001cde0a103b6c80f2b2420f21a58a36a61bce33ab4ee000d530e6ee9e13b2744e4d089001534e174d285c3521a4d185098010e5d04135e04c4f00c14a3e05081d362d51de35e76cd6fddb3a56484051b537569dc001aab661c4d60f802a6a4c99a72406947c1a323e6bc90aa7218aa486aab21cab4879b16a8000d55b30e26b0528f802a6ad481a932669c901a51f068c8f9af242291129ad3e05e00b97551e5cd4717151a5bd460703ddd4c02f1f07001cde2a7218aa486aab21cab487aaf5e62840eab13db6c80f1b16a85ed7a2b2420ead3b80061cddd3c2764e89c9a11763dc01ca0a2227e8849ea2027687ca1a238ca3a41b0010723aeb41f36c2ad5961a7932808d5015728390d385d34a170d4869346142e80b399854660043974104d781313c0301d80228a00d2480d07aa44d8b54564841e434b778d79db35bf76ce851b53001d48500712f26b05222500e50d4e93d334000a23162744f8a044f44805923adb,
0x16215355421f2866723294a8b251c001446aad859083d54e87ca199c8ca52a2c9470787f18786e8f68d99004f2ec05cbca682e6290b888e0e2458ba8462de2324604a90c085bb81e6c06a1c40206a8045c1024b6663666151b8815660043b7c0fc4f00c68440c5082b28a00fa980a2f6bd1592107569dde434b778d79db35b146d4c000a435a1ae57a3627cac0453422066b00a9ab2826bcee1a90b669c381a50de68c224ae04b6cd299b16a8ead3bab2420001bb0a53b802003141e3e03c000a53565040b9731485d42316f2cf230251712d121810b8a0bee20103820497184e5c40ab6f81f9794d05ed7a2b2420ef9afbbc6bced9ad8002ec1c035b786f427d509668f41acbca91000dd8bb03d0e2a44039416f24fdbc13d6ee51401800ea45089d23f52401ca0a1c27ea2e2c947078a249ea880721d6ad135076008a28034868c4007522844e9203556a49154506627c01e2c0852829f81b001076008a2803001d48a113a6aa9141c13c078a240083710a0f5454590ca0001d2406aa0e09ea880020e43003d5151643293c00e4fd1883710c50503d5d35e0ec01145006003a9142274901aab524868c4fc03c16f15d50800ea4d492193f46201c9eb8e2828189f8b628a00c9d8ce2869ffa9805001c7884a0f48c904b68090d61283687791a292410d40de7180037e7121c0b99690121ac2506d1db2344747e33c1bce30006f4e24381712d0024358ef0da3b247aaa8f84b4379c6000de1c58702de59c0b9752d25ccb41712ce5bcb317b5e8000bb1788f65980310d32e42c7f431288008021095f641d4480518643c0053459284c05f1f0700000330e010cb0a201a42230107acca2c50506acb416b280100400a30d96a3162c8b1892b66203598716d012a4a6685896c3c65911c96022257025a68b250980be3e0e1e434b766d65d7b5775ad59d5a77000018d58a5282054d191f352418d390534a4105200c96088050a3b13e71553b0135ea20d69cbb92c09570622869ffa9805e3e0e003943362d5051b53780d83ddb3a000c91231764f46a88f8090d670c3689792276e3d06e0de7180030f0e0dd9c6b242eea753a89e0193155f0a5524f01b00a36a600004b241406ad4001648aa0121a094829fd1fa084920340075248c50d3f8172f24b0b9aaf2e2aacba96c2deaa63d06b926d1e47a6f91a62cbb8f92f6bd000009684dd9c4b8b71e1c5480090d670c3689792276e3d06e2ec1893da6955e72cd6220356990d781314a220379c6f76ce95921075ad580030f9605092337671bc79920704fa02435b430da532caaefafc920379c6000c3dbb38d6481c13da6948c9e54327750a9d542273415e1cc80000e05e53400c1429c84f8419681a25d810690701a783206c0041c8838a61922608b8901389d0072828189f8b627a332a82d1076008a2803ea602851b53762d61db35b000290d6b442840f1209e302c914f1a43212904f10004909191f54b3c4059238a848a78d219094827891f9aba9a452a51450700041e94a8c887ca19d506e31223a1768a0a41d80228a00d2480dea6028d6220356990d781314a22159210f76ce9d6b56000c3e583116c2d0d328b50126f50827b82a8448600621696484a220067c483a2164c0b59102e6383698d07198c15e610569784765d04113c0308780000e0205082b6225bb8f80f95c0c052888784d85df35f770d71db35b146d4dd5a7775ad580030f9606ad320c042006a8b02641e814020040126f5069c841671e0a9cf8265600380842602c0030fe3cc400110b4b2069088c041e4ca8b02641a184020040126f5058b482a48e0992200e0210980b000c3f8f3100044251100401260402895006066100d0828166098b8000c3d8800663a41d1081534e174d285c3521a6600439741044f00c1428ecd189014a220d8b54778d79db35b146d4dd6b560006b0d74b0354881231781ee9e49e2772769d49d273,
0x10ba6942e1a90d268c285d016730021cba08201c0471f01cac9083af6ae1bce31b16a8f21a5bbc6bced9ad8003586b8bb808b3905e1207013e5c40609f1662840edd13776c89f0a36a6f21a5bab4ee001b00a4686ac4b800c13e6285081d6365bed901e004011bb14c00a5c4360090d6711ca1700e27353da52afc4e2ce93d35e04c5291c21a539889212f28aa4c0a568425a239930780041b8e98c8844a28030723aeb41f3658510048148262e08780061e56003808e3e0392480dea61e01d8c7146d4dd5a77564840379c6f76ce8001ac6c05dc8427d24264ca092a27658c0014461d11cc996427c64c0030e2745122394032688ca121f00051196c6442264ca092a88c2589db8c27ea2c0014461cd092123e07a6f40a9a70ba6942e1ab0e26a4349a30a130021cba0826c5aa3bc6bced9ad8003586b98d09f314054d385d34a170d1850356144d489198010e5d04197e2c44f00cb8414c5083770c09edd02a91428dbf07763c206410bda4c1ed8b0e6420bf60d0a12140188385982a254d781321e0008694ee3e038d8b54778d79db35b776d7451b53564841d9b59f76ce8001ac1485dd873102101b40297100c42c509070b306c7341512a010020032dec689131708a6a91dcb70742800606a01227c5986d195744721af02726052b2c2880240a41317043c00007010434a771f01cecdac8a36a61bce33c8696ac9087bb674000d60a42eec39881080e0e50b82fd214019088dc20e5669111283c2ac87800001c798710c210c6c0196f048e0c10dbe0d921c46cbb0e2ac9083b66b6000bb86b1426ad8d1221704249100021d04c5c0303548ee5782b1400304f8b3ba2391ca958b3a4f53e0634f65564c9a60e23e5968ac0100100289586058a0a05920c0188694e216964018198262e084930622484bc92c6868923d06e35e04c5291c4e66493a8f44ee3d53c8f600e02087800e3e039d5a77146d4de434b5648413faf6f0e643ddb3a0006b1b017761e5600486d6921ad0086f38c00038498b38e54ac0b50126f50827b82a8440071e620434a700621aa548595820e2e00010e21104c5c01900488a09922001c7987b102124c0e206a0136749e86d1d89f07b871316de44a2b1376e50723880416d4785d01677102a89e0182841448c2012c154b205571f07ff530f00ec639af0262948e06f38cac9083ad6acf21a5bbc6bc28da9fbb674000d63602ee5e188921008024fa8030330940fc132444200310b56ac3957805186cb452b212012646548d22e1b00486b2424353dd3459284522a1301643c0000701041cc571f5f45d80ba792789dc9da752749cc9c97550e5bd239734e25c53659d488e5498b8920ee14b93831b2df8b8b86260de8b83782de5e5341ae02a1c47c1a90b669c381a50de68c223763b86aca0ccd0b1304a7cbe29d2f479cbb1e52d878cb22392c0444ae04a1bce317b5e86c5aa3c8696ef1af3bb6baee1ae3b66b6ecdacbaf6aeeb5ab3ab4ee000d636014a470020093ea00c0cc250f304cac00000cc800230f216ad4031095f642d7e90f0004353d800e3c4190832c61cabc90b42364c382d57e2971e824a7c1eeac466f530f00ec6397602e5cd389794d05c5363831b32ec7916f48ee14b94bd1e65d543b8920e6b80a9a308869c381a90b669437cae04b304a78711f06aca0b763b85ed7a3bc6bc6c5aa3ab4eeee1ae3b66b7eed9d000358d805286b242054d581b346142600439741044f00c1420a0d490634e414d2904960aa4d7813362d51de35e76cd6c51b5375ad5bddb3a56484000311358c80522ab5e56752227c1eee5498b7e2e2e189837a2e0de0b7ab119a5e5341ae02a1c47c1a90b669c381a50de68c223763b86aca0ccd0b12f8a74b61e32c88e4b01112b812fbb6746c5aa3c8696eedaebb36b2ebdabbad6acead3b800ea46b1b08a5554880d596e000c44d61ae960aa40b2475a09151f0004908f920242,
0x12e1744ddab01ee5e49c27d2426bc098a5239d4c3c03b18ef21a5bab4ee28da9fbb674ac908000358d806380106e3a41c8eb07a25a32211ad07ce2399365869d8783028a00d2480dea61e01d8c7000d81a14ae99a6ac9ca460e2e353ca864eea153aa844e682bc39900009f0bc93828f160ce35405e50803d900984f50dc8d149158fc17202ed4c3e97504763c4d48b04e5054e13f5364ed4d3870a712993dc31625bccfb472152f828c8110f60c4c1712d0c7840b7d2f4dec1ad260f76e4c75b71968400d4b41af2c81ea0f1b6c50403120a947c88a0d0c20100200915482c5a41b3290607e41609a4209e31708b2dc585ba054df89d06c0125e5340712720f0008371d20e475c644235a0f98033e284c0590f00001c0432c34ec9816b2205cc800df1f01e1ace21aa02ae507238e0fee20101a70ba6942e3820486a4349a30a0c68c55d0167330a8dca1653182bcc20ad7102acc00876f81fcba082278060a12716749e94500692406f530f00ec639af0262948e1772425ed7a2b2420eedaebb16b0ebdabbb36b21bce31b16a8f21a5bc26c2ef9afbbc6bced9ad8a36a7eed9d000358d813e92100c42cad10d42641d0941f0e50685500827843c00000637c799380262c4209e0b54209ec8600620e4ed078db2162868f9118363980200400e02087800000c6f8f327004c588400827806906a3d4223729725ca44c49059548561b60f95942602c0031be3cc9c0400541c41c9d8172ea118b893b2de232430c9b16179a7b2e8a44ea2732a696306c38af2e65a4bca682f6bd0001442ec9f58db83712e3d9083d0e01b5bf13a00e4fceb94333917d31c5928ed683f35405f6588dd9009924c97c8d11c4eceb13d3345050c0002889f5c4b8f6420f436c4f2e24ec0394353e4fcb293b3ac4f4cd141430000a231b89f1489d0172eaa3cb9a8e2e2a34b7a8c2f2897a987807631c5291c2ee485399394ea4e93b93b4f24f2ce93d1424e0bdaf40006b1b027d0e24e40310b142424269070b306c734170a90544a80400800c9c03c0020dc748391d719108d683e6cb0a200902904c5c10f000434a70071cac3d3271f01ec5c22b1307ac45549aa4772dc1d4b306d2c41414500692406f530f00ec639af0262948e177242ecdacbaf6aeeb5ab2b2421eed9d000358d813e8a127005cb892f2e64064918c91c3bdc707f71417ee509eb8c2766382d9860b99384864650a1586d84e57c830062161e61201c64006e6003bb8a081c49712ea118b788c90c085c1024b7c1b25d8716365bc849586f60d6db8406fe0aadd83721e0038f80f2f29a0350090da532bf13868425a2399361e992588280e2a45bb81eb66074bdaf4564841e136177cd7dde35e76cd6dd5a770de719d6b56766d65d7b57000510bb27d1426ac8603d0064e00b9732d25c4b41794d05bc4617508c5ed7a0002ecde9bf07090ee24b8807286a889ea1b8ac7e1a987db1e3ba4502327e75ca0a1c276a8cba0178be98e2c9472de691ad07e6a80be4918cb2c46ac804b2e65a4b896871c1fdc4020b9427ae203b98e0b66081b64e1219081c8563461281f6f60d6db8406fe0aadd83763e1465f84270e14ee18892f29a0350090da532bf13868425a2399361e992588280e2a45bb81eb66074bdaf4564841e1361778d79d5a770de719d6b56776d75d9b5975ed5c001442ec9f4509ab07a00c849580417101db890953040dc8d09ec840e0020081a8048050a81b4a631307addc0f1aa4772cc1b5b303a2800609f2e21c4e6c2503f05826a7b4a442090d7e2716749ea7c1eeac4b834212d11cc983c0020dc74c644225e5150391d726052d683e6cb0a200902904c5c30f2b043c00007011c7c0714500692406f530f00ec639af0262948e2b2420ef1af06f38cebdabbab4ee28da9fbb674000d63602ee4841adb7196de876cb207b1f8973120a8010020030381b004b200361ace21aa02ae50721a7,
0x12e0018858a12121348385983639a0b85482a2540010e620c498b10c00a5602a41609a0100210827800cf8b2605ac881731a4ab3184f4c213b6fc70dcb1c771ca034f064d6c573570ec0d80083910717c69c5b0cf14c3244809c6bc6683b00401c043452216d44db1307b2cc1b31708b2dc1d00902904c5c10f001c7c0783d12d11cc9b0f0612bc15945007d4c4fb4327d6cc0ebc26c2ef9afbab4eeecdacbaf6aeeb5ab7bb674001589ab1424eca0006216834848ce274560a1a7f48e5c1059aa20e1668c9f282a254020040120508694e61e99188aa996251c1c00106e4f4019f107aa9dad0e364c0b5ab1406440b9aa17c64006da70e163462ae50b298c15ee309c98415ae205598010edf03f6c031cd78cd076008a2803ea627c038088262e087800e3e03cd511c784d85df35f778d79db35bf76ce8001ac56227ca393f694212dd8b0aa41f25b04562c4f08484d82e151899700067c59302d98c15d9102e98415887800e3e03dd9b5977cd7de1361000ac4d589f6360e402a472e05e5a3185b6e32ea71339640f5d7b57000ac4d589f07291d8997007ac482a4b319705826db62f24200334606242c67c4a0444f00393f2b0504ac9450060e00083727ad6871dca164d58a05c6138d3870dbe07e0ec010040080240a30f4c92c4a3c1317000cf8b2605b3182bb2205d3082b10f00001c0471f01e8fd4975313eebdabbbe6bef09b0bb66b6001589ab13ec6c1e10c20c8289d14248c5603da1003549c40a0f1b683430b1f0a347c889082792fc58b1708b708dd4b7160d49455ba27e9100b34a07290c5ba4116d1381624901a84c05b542f97102a8380020dc9eb5a1c7728593562817184e34e1c36f81f83b00401002009028c3d324b128f04c5c0033e2c9816cc60aec88174c20ac43c00007011c7c07a3f525d4c4fbbb6baecdacbbe6bef09b0bb66b6ef1af0005626ac4fb1b0788289d14248c4fcac00620e3408595a21228a1098183e1c80415821aa4c9f00727a51ca09592866649d84e48e2a11f9e489220ea691468a442da8f0620358a280321e0038f80f63836a5e11d0700041b93d6b438ee50b26ac502e309c69c386df03f07600ba989f75ad59db35b77cd7de1361770d70002b135627d8d83c96251c031071a04245142130307c39008008014a390b19e434ab007010c706d4bc23a00cf8b2605b3182bb2205d3082b10f001c7c07a471515348a14333312441b452216d4783101aceb5ab3be6bef09b0bb86b8001589ab13ec6c1ccb127a51c0b2454fc90d03a4140c92406800ea40f11f2462825643da1003549c40a0f1b683430a0b168c7c28d1f2224209e4bf162c5c22dc23752dc583525156e89fa4402cd281ca4316e9045b44e05892406a13016d50be5c40aa8fcf22471515348a13b09c50cccc491060e00083727ad6871dca164d58a05c6138d3870dbe07e0ec0175313ed14885b51e0c406b00400800cf8b2605b3182bb2205d3082b10f00001c0471f01eeedaebb36b2ef9afbc26c2eb5ab3b66b6ef1af0005626ac4fb1b0792c40413f2b0018839242121360c88082e1518a8d76260f65a98e96632edc2f8b6c5e5a407468c0c4858cf21a55a260d289408887800e3e03d238a8a9a450a199989220da2910b6a3c1880d6762d61d7b5775ad58002b135627c1ccb100a4f4a39c928401d230162822ec9e87a27e4ac9d8674827a1219b048a2491fa408a40ca2f0ae8b41dab11f9abc522ab0ad28a00d2480d001d49a7b576b60f01b93d0992344706c0125c00b86b0965dc7a9755065cd415913701bce317b5e9e1cc80007125e03816e4ee4e80b9771e85d5bf9735025c5be17b5e9e1cc80002f01c0b72752727bcbb992f0e640000704e6485184ca4ec6880a89e0186a4831a720a694820a14772c1101af19a2955575313ed8063bc66c46c5aa0a36a7eed9d000358ac4d511c4766ac9cccc6a52bc158a001827c59b43,
0x163651c25d9105ee20103550c17101dd5d0693040db210390940f9082dec68b816f2d45cc6a48538520d3306a0121c48e06d15e9ecf558836b61860b4c18ad281cc590cd140cdc4e0584f80394128e4f488145007d4c02f1f01ec3c184af056c5c22cb7074dfc155bb06ee04bddbd31e5e49c37703d6cc0eab2420ef1af06f38cead3bbb56b4ecdac8003569f4a113a072285a110c00691c8806d8541208300664c0b48587921207e6309e848072e587f64006dc798c9800ee4992fb8a080b80177125c4ba84690c085c1024b7c1b0bb9229761c487800e3e03dbd835b6e101bf82ab760dde1361564841de35e2f6bd1db35b766d65d7b570006ac5090c0065e03806b2e45b98d17013362c2f382048d3c745be0d955c54cbb0e2c6cb79092801a8048712381b44d27b4976383eb520d51581e453177c7c07b0f0612bc15b7703d6cc0eb1f0a32fc213870a770c44ab2420ed9ad86f38ceedaebab4ee000d5a7d072284860032f091ca094702e5bcd217709f248c648c0945ccb49712d0e383fb880417284f5c407731c16cc1036c9c243210390ac68c2503edec1adb7080dfc155bb06e5d411c8b1dc1a8048712389ed25b1f0a32fc2137703d6cc0e86d134e1c29dc31125ed7a2b2420f09b0bbc6bceedae86f38cead3bbb36b2ebdab80035628401978b1e424a006b8f64b0381caf0e6400027d6ecd08bc9382585e08e47a0d61c00486b09764417b88040d54305c40775741a4c1036c840e42503e420b7a7b5bec688806d1316088534606316432c4a045c7c07b0f0612bc15b7703d6cc0eb1307b2cc1b37b06b6dc2006f38cac9083bc6bcebdabbab4ee000d5a7d072285a110c00691c9e91044e5e08e48722c1c08827b2eee08125be0d92ec38b7703d6cc0ed8a36cd3930452432ac9083b66b6ead3b8003569f41c8a121800d2393d6344400310b0f2424689070db0900e42a090c800db261bf3001dd6218d7141035a0fce24b8d96235218109772441a80490f001c7c07b7f0556ec1bc5f0f41b44c582214d1818c4a044dec1adb7080e08125be0d92ec38b8e0ff7288827b2ef628db34e4c11490cbbc6bcac90806f38ced9adbaf6aeecdac8003569f41c8a121800d2393d6341c0881662ee7363d06b000dd93d1780e2470b31795585dce6c7a0d723d378700121ac2586d4e164417d963d8e282fb880417184eb550c17101dcc305d5741a4c1036c8ca132103909ce9c250f24280335a670424689070db5896cc2a090c9816b8f60b3184f10f001c7c07b7703d6cc0ec590cad599945a43a1bce32b2420ef9afbbc6bcf09b0bab4ee000d5a7d0722848600348e4f53d5ca2203dcbc93856227c001acea49f0719c948c9fc0075207850c709c948c058a10072820f1229354864d09f82c4826b49e82247e7922b86aab61d6a988489e0e6a79858960c6a69140700041b8e1004010029582765001e89621a5380481488e64da99ba6964fd8b84568e5e58983d68a44188aa96864f987830b86226dd83796e0eadb8409660dada89b9620a2d981d95e0ac5000c13e51e098b821e00003808e3e03cd511c14aaa92480d28a00c1d80235e337a989f6c031dddb5d766d65d7b5775ad59d5a77146d4fddb3a0006b15889f02c90c5ba4116c4f80393d19e428031070db0a82432605b3184f5cb1c6d6cbe2471529144923f48050d4f14117755856c52064d3870dbe0d92ec38b1b2de424b824901a43c0071f01e0f44b447326c3c184af05651401f5313ed0c9f5b303a4eca03c26c2ed9adbab4ee001589ab142430018371c22dd2101627c01d209e827a1eab11f98bc2b8a2803492034007520784e81b9402848f9222466b65f00b2455148fd6c14354891c1a24335e904d75623f316042d5c10cd6871b542f97284f5c407731c16cc1036c9c243210390ac68c2503e92406f5313ed4cdd5c31124eca03c26c2ef1af3bb6ba001589ab14200c1b909,
0x169611da983368e0f9a28299620a25983696e0ea5f842776d75d9b5975ed5dd6b56000284a20392846b4e381035862a5d04176cd6c0031a35cd384f9c40182850189f0ad2e1174c305c294a08a36a6ed5ad3be6be001913193566ec6f55e30c9186745b0ce4e8880380020dcce356126d5017d922316402583b004e282fdc613b30c1727c1c650c70f5300aac9083be6be0038f1ab212285c4b223580f1a906b3742ea288c52744401c00106e671aa02f6ac24ec804cb244664684f91e408bb0172ea08da69b591609ec4a67076009c097bb7a63dc3853b862253e0e3286384b79676f2252da89b71417ee309d9860b8b89686f60d6db8402e65a5c4020b880edbf82ab760dc5000c13e10e6081b14a504bdaf4564841d9b59146d4dde35e75ed5ddf35f75ad59ddb5d76ad6800752356c81911ac0785e1a90700da6d94524402c4ec33a4135c91c6f2433608fd6ac5a0ed5704355e29092406800ea4c88a13526aed541b99c0182841b09f0872c81ecc1036c482a321333058269083008443d809104434ae52710308d2d0a528228da9baf6aeef1af000e3c6ad8f0053000188395421671d0501a41a6010799c21e0010980b001c78d58052180210810830015c4f00c98e0b45083664e4ee5903d20c0198d180624c20859c8a447828d23221e0005294141e671e1361146d4dd7b57001c78d58052180208420d30015a6182e13c031919f61420ea1395f96c1148300662c44485a05a563768f0db21e0005294177cd7c51b53766d640071e3560148600821083cce23a41c06a9431b41a185058b484a07d0980b001c79908050108408499927ad683f356126d382f5962356488c58a132003a927d706e2dc783c06e1acc90172ee2f4b888e2ea118b788c90699a4604a90c084350090da2bdc1024b7c0fcbca682e65a5c4020b88154bdaf40de71959210778d79db35b00027d8b8706fd61cbc81a41e36d0887ba3e4469388141a184020040122a9058b48366508413c00e0210980b001c798db27004c798b16d00c41c9210909b064404170a80100200928ec546bcb531d6e0bd37c313610da31307ad203a4b319642c6790d2ad130695b606a4f003b7a2da504ac80701051401a3f52450c70f5300ac706d4bc23a00cf8b2605b3182bb2205d3082b10f001c7c0793f05913c1cb4b18361c57bb16b0ac9083af6aeef9afbc26c2ee1ae0003569f41e13a07227d8d86d6fc918a380620e340848a28426060f8720004398db1d2184280494702e5d4b616f3445dc5f1733425c4d048d3172250048722c5e512f5300bc7c07b1a3146bc09b820496f81fb84373701023880417102a89e018294a097b5e8ac9083bc6bc28da9bb86b8ed9adfbb674000d61ab1401c45f1662ee16a3d06b0e051c3696d282565239102f24e00100400a5608694e6867f0048146fe0a98b8456f60d58983d622aa5bb81e61e0c2dd83796e0eadb8409660da58828b660765782b00e020d781314a506098b821e000a28034f838d1fa92286387a9805e3e03d59210766d65d7b5775ad59d5a77f76ce8001ac3560f09d039142440afc262844180332205c42c3c90903f3084ec2403971c2fb20036e2c77cc007723c80dc50405c8b83892e25bc464860425dc9106a012e08125be0d92ec38b1b28e43c0071f01edec1adb7080dfc155bb06eef9afab2420ef1af06f38ced9adbb36b2ebdab8003569f4a113a072284860032f09183607028e01c9f82c27a08a278398960c5a58c168e42ac38afb06260001444fa5089d0396f4df8a006d2da024368af0d612ec30c1b220bda50846aa8c6a91347100812101648a4d6e203b4825b6ad87598206d0701a6a61f59081c422372c794041a185058b484a07e911122105bd0980b4920351fa92ea6015bf82ab760dc0481461e0c25782b8262e087800e3e03c379c6564841de35e7569ddd9b590006ad3e9422740e45090c0065e123070,
0x16a7eed9d000005658d60a49624bc0310d2bc41c6810b2b442451425185084c0c1f0e40018db1d642438048d028d568294560789180b14000e9154513d0ca90cd7a4135c8fd4913f25716042d5c10c4ec9c45a0ec0d80083936cd24da585312df4bd5b931d2d06bb141010607e108278c5c22cb7160d5849b5405f6e8155922336402637e2d323c80c8d1485c80b97125e5bcd21771465d411b530fb2488dc8b04f63c4d06c0121ac8d3870a6e383fb2605ae282fb880405e5345c3162c68c55ca1653182bdc61397102a87117c278060a10852f828b1e3000100200902904c5c10f000c3d3271f01e01c729aa440c455483b00451401a4901ad6cf627c1c66bc098a5554d80639431c2ac9083b16b0ecdac97b5e81bce33bb6baf09b0bbe6beef1af0a36a7eed9d000005658d67520792c0d2007282a989f9d727a3489d88b8becde26874000511ad1426900e4db0172e6404b892f2de690bb8a32ea08e4711992446e458270d80243589970e14dc707f71417dc10242f29a2e18b1b942cae309cb7c0fc388be13c0305084297c1458f18000801001938b2e1fac9893b16179ad8ae6ae1d9a78324f838e298648b619e2f8d300e39588aa9012052098b821e0038f80f61e990d522035e04c52aaa6c031cbdaf40de71959210776d75e136177cd7ddb35b146d4fddb3a0006b3a903c2772c01b9380873040d89e018c840e0a13910940f9082706a9101af0262955536018ed3c194530c8d4d3145743565c3f35b15d17c69a7c1c6ef1af0a36a6ac9087bb674000d67520784ee580370064e0b31770b51e835870394e383fdca13d31c16b270910ac3690600c42cdb06b1325e49c38a0bee08123870a6dfc1537b06ade44a37703d7184edbe4ab70c44dbb06f6dc205b51376cc0ecc305c2800632328427cc5427392c6cb790f000434a771f01ec4554b433f8c3d321aa4406bc098a5554d8063d8b0bc9f071ab2420f09b0bbe6beeedaebb36b2ebdabbad6acead3b8a36a7eed9d000359d481e4b069cd4acb0032104e00b97734a5d41197133c5cc6a49223722c13c7f1db20c3b96f2ce1b00497b5e81bce3000b2cde1bd37e70ce2cbc06a64ce3c381ca36c1b0048712389ed78b2663f4b9643210388417ec2a42d0943cf1f01e5e49c3433f8c3d321aa4406bc098a5554d8063a7c1c61bce32b2421eed9d000359d481e4b06a565801b226ec1a8859b600c42ce99072be0008710c21109ce49712ee8a6430c99109ac36009b1aba9c21b90e2471a8a61b809d13daecab29065e8da644c718eb13a548f292ac5420069079e170409291b10b7c9558d9c80d612dc4020b220bee203b6aa21a6081baba0d19081c48c339068614162d21312884a07e0f0a22863850980b6a698a2ba1ab16179a78328a6192c98936ae1da2d8676f60d6db8406fe0aadd8372f24e1bb81eb66075a19fc4f838c0100400a5618983d9660d88694e62e1165b83a012052098b821e0038f80f61e990d522000e39588aa935e04c52aaa6c031c379c6564841dc35c778d7bddb3a766d65d7b577569dc001acea40f09dcb006e284849c8304c88db52b1ba1b004a0e0341c48e2111b89ed74d2222484c05f1f01e1bce3000359d481e1ab6a5629bb178006829063200d4c6ce42a8486b3d20ace0009218823ea9a6e8dd388040c8cc15c40774ac6ecc1036d4c3ea0e034c840e2111b963ca020d0c282c5a42503f488891082dec68b81732d65bc96c853851f4fe86a0121c48e06d29a9ed6ed8836b600d9b4c18ad1041c501751202713a220434a71792706a9103115529f0719ad38e50c7083d12cd0ca2cb1050ddc0f5b303ade44a5b5136e04bddbd31e6bc098a504b2bc15a1301752cf724901b11cc9945007d4c02809028c3c0cc1317043c002b2420ef1af06f38deed9d3ab4eeed5ad3ad6ac000018a1e3c0e4c980727e0b0a083c27a0889d84e89e0e62b86a8960c624883,
0x15e8ac9083c06c0ef9afbbc6bced9adbab4ee6c5aa3af6aeeb5ab7bb674ecdacbbb6ba00187f1e142419239082825900310d32e42c7f431158cb09ba462c64f4a510926250c7083d12dd4c0290723c82d650080080141351718084c0580303304c5c10f00001c0413f33a00187f1e142c462ea3e4855a49880621683486b9127401ca095921e000a28032863841e896ea60140071e20c4f91f108278918b1a8a6a80452201627633a6003b48e4dee282065a2b1c49318604a52480d6a60cc3895168623c0400400a09a8b8c042602c018198262e08780000e021bb81eb660741b00107271ca2803076009209e368a0a4a18e107a25ba9805358054d489197e108d38a796e0e8d7813346242588283560c0d28a69660d85282595e0adde35e564841d5a77362d51d7b5775ad5bddb3a766d65ddb5d000c3f8f0a16231751f242ad2424989662f24b0bb8f98f41ac00342012dd83895100c434cb90b1fd0c45632c26e9189910f000000a171e0135a49e9062105280310b19e434ab10f000000a171e27a418842462645c4bb88d90c084350090da4c5c1024b7c955ac33569e2b6b02d7aae2492201671a9f52393765a2b1928736361ca181298503f60f0a2492034a18e107a25a588286ee07ad981d6f60d6db8406fe0aadd8374e6484379c6564841d9b5975ed5dd5a7775ad5800752e3cc3c04a3e4846b8508374815a62eb896221c0849310c69dc7027b2e89f5782795dc9d576d8715f604a6d9568ade44a5b5136dfc155bb06e9fd7b2b2420ecdacbad6ac00050b114e4e31ac86d26209c3600991408c358212e805e439712e65a4b89682eea74b79672f29a038a9071c1fdc4020b9427ae203b98e062608116b62b9c60e271417daaa888be1eae4150b8c2749e00770409262908986048a083cb7c9549f82c276139ac9496ae5222b94669e2b6279c18926feb09b1abe37aad052aae2a6a907ca982a1c38536a60cdbf82a69611dbd8356f2251a28296ee07923016b862265f842b760de5b83ab6e102da89b9620a2d981d48a4d920a42140032b48e913e5441b00199a6a01c8ea0760092480d8c887ca18e107a258a280335e3345282595e40c379c62f6bd159210784d85de35e780d81df35f776d75d9b5975ed5dd6b567569dc51b53790d2c00752684c3c04b1162ec698fb226488f9211ad6c03a40d21118083c9920d35282cef00042545c6001a4223010793241a6a5059dea2c09802004006065871bd6864c6098b842602c8780000e02004a0c4868251fa08e3e9e0a109628a00c0075207a258060a105627ca8cae11f334d40a539c6b063b6129519108b2c288c3ceac4742e02506007011c7d3c14212c514018a36a6ead3bbc8696003a903d6864c40609f2a228415ccd350294e74ae11e6b063b4212cd84a54472551910f8a36a6f21a5bab4ee000a203d284258039412544fcb213d3304ecb180028850a2392a0020dc748391d6d845f83d39d3342c3c86960001d1adad3194528eb11429009ab119beed9d2b2420000d69af19a4c5ca2f935c054388f8346111bb1dc99a162570251484bcd490634e414d2904960995880e561c6f0d580f00c0e1a125de3c0141d078ea4605b00c7362d51e434b7569dc00002b2c6b09794401283196a1128487e3294a61e990038e5078690d5220622aa65892f35e04c52aaa28a00db00c7f76ce95921000000acb1acea4604b9d182fa840ccc152464209e31708b2dc585ba054df8b497202e5d411c8b04ee1c29dc31632f828b1e300010020091a05dc7f97125f1f4764922365bcb39794d043c000070101b004b2605ac800db1c1b41c45f3101adc7c0786b2346a80ab79128e383fb8a0bee20101a30a16d47831a315728594c60af7184e5c40ab30021cbc23b2e82089e018284141a920c69c829a52086bc09bb36b2ac90817b5e8eedae86f38c6c5aa3ad6acf09b0bbe6beef1af3b86b8ed9ad8a3,
0x16ac0018780948ec90380a112008e458272e805c360092de59c3582171417dc1024b8c276df06c98604a5d81090e5c4b99692e25a1ab87669e0c9c40208b619e29864b880ec9d007982044a083c27a089aa8868ae51a25984aba0d2ad052a9c4cd908c263c2098917e8485761192682e740bca686f2252da89b6f60d6db8406fe0aadd83770e14ee188968e0fa598366a60ce5f84206c0041c9c728a00ca18e10760081e896ea60178f9532f6bd0379c6564841df35f76cd6dde35e776d75d7b57766d65d6b56000025238701426b4bb13e20e65c8f45c43cc40a713a3024300310f001c7ca9a3f35690c84d4a35800187a472142849f10820c6500310d426424ca1074240008710a836544039410784f41145728d12cc255a0a553899a46298c9439b21184c78413122fd0a0b04242bb08c934173a04180310b4b24251110d29cc448f13f33a8fca534707cd4c198712a2d0c478080080141351718084c0580303304c5c10f00001c0437703d6cc0e8360020e4e39ac02a6a448cbf08469c53cb70746bc098a504a68c484b10506ac184af056694534b306c514019431c20ec0103d12dd4c029b16a8ebdabbab4eeeb5ab2b2421eed9d3b36b2eedae80061fc7850a42275174a60090d61283689791a13e3d06e2ec531c1024710082df06cb880ee5d810982045a78ad6aaa2aab8924880592480d47e529bb81eb66075bd835b6e101bf82ab760dda983306c0041c9c728a00c1d80248278da28292863841e896358054d489197e108d38a796e0e8d7813346242588283560c0d28a69660d85282595e0ac379c6564841db35b778d79d5a77362d51d7b5775ad5bddb3a766d65ddb5d000c3fa90a10e09089d320648918a60090da53035821afc922439714f447c379c6000c3cd53766f4df83832448ce25c1976298a489db762863841e896001d491f94a0e6c913ec281fae3071108295720a813c00f3148413b174d64a4c513ee91cd614140f5a121d613cf5516954b212d346c4b94061c4a8b4311e0200200504d45c6021301600c0cc1317043c00007010ddc0f5b303a0d80083938e6b00a9a91232fc211a714f2dc1d1af026294129a31212c4141ab0612bc159a514d2cc1b14500650c7083b0040f44b75300aac9083c06c06c5aa3af6aeead3bbad6adeed9d3b36b2eedaebb56b400187f1e1424189f2432623a59287364644d8f0826361c98b0aa8503f61312884649e0f0a28366508418127613a249bfa982a1230166c27e922936ad24c52480d68623c1b00107271ca2803076009209e368a0a4a18e107a25ba9805358054d489197e108d38a796e0e8d7813346242588283560c0d28a69660d85282595e0ac8391e416b280400400a09a8b8c042602c018198262e08780000e0209f99d7569dcd8b5475ed5dd6b56564843ddb3a766d65ddb5d000c3f8f0a16231751f24223c01886a962167460b17e6264cea79848940889e0072825900400400a09a8b8c042602c018198262e08780000e021a383e06c0041c9c7358054d489197e108d38a796e0e8d781314a094d18909620a0d583095e0acd28a69660d8a28032863841d80207a25ba9805362d51d7b577569ddd6b56564843ddb3a766d65ddb5d000c3f8f0a120c4f92393a2106041386c0132281186b0425d00bc872e25dd4e96f2ce5ccb49712d0e307138a0bee20105c82a17184edc4077314844c302530408b59292d5ca435510d584d8d5f1bd5741a3250e6c8c89b211850a0cb42642b090af10c00c42cadb82049088415be0d8c7c294bb02156ca334f0651581e453176de44a5b5136dec1adb7080dfc155bb06ee1c29dc3112d4c198360020e4e394500650c7083b0040f44b75300a5e5340712a2d0c479ac02a6a448cbf08469c53cb70746bc098a504a68c484b10506ac181a514d2cc1b4af0560200200504d45c6021301600c0cc1317043c00007010ddc0f5b303a1bce317b,
0x100650c7083d12dd4c02f1f07001ca1c7a0dc9f031a791ec9cc90a7b2aa9dc7aa751e8ac9083b66b6f01b006f38ceb5ab3ab4ee28da9a7f5ede1cc800061ec901d3173541c0522462ee6b4530e8aae24a298644880589d0074826b49e822a9e6162583168e42521934aa6211a584796e2c2dd02a6fc1dc1c0010d80241b93d0d670dad018718389ab01269c0409f8a698c15ee41c598415a5d04128a00d2480d286384a095947e5281e896ea60178f83800e50e410bd92276d3e0634f23d9399214f65553b8f54ea3d1d9b59564840379c6784d85e036077cd7ddb35b4febdbc3990000c901d3173541c12317735a27c530356f4262db8cbb0442a5903e564841d7b570009f4d689f0dad1c848634f23d93a9392ec47cb78fa4f65d93e8c14ee382c39796fe0aadd8b096c11da503989c0b0bca684e64841c00106e4f5ad01898c15dab012984159a70109741041d80207a25ba980a4febdbc3990564841d9b5976cd6ddf35f784d84001ad6486a98b87013e9189f8a600e5055013f0cc4f432c5465f16030354022d4117d5d0684ec274c00872f08ed59482c84614491062780631d443090aeb45052284e390600c6b110109444434a71af026c45329ab4c8294444b114c918f13601d5528a28380020dc6200303304d8310b2c243cea4283060ec0124901a8fca546443f11c951431c20f44b145007d4c02f1f07001ca1bbc6bcee1ae0a36a7eed9d2b2420eb5ab00061e0259234311001c9d86727a1962d1868b0182af8deaba0d19191364230a132158485789f99d21801a2e33621249c839266b0421ab0126a8046110829889d66105698010ca083c63e1484f00c8ae1aaad87514a161a98a66888ae660bf3583a4d5a801420a0d490634e414d2904216584879d485060db00ea8c887eb09b148c78aa51450700041b8c407600a2392a2863841e89628a00d1f94a492037a9805e3e0e003943780d81df35f778d7851b53790d2dd6b56000c3c04b246872c4532309949d8d101513c030d781314aaa9e3362362d5051b53f76ce959210001d49b09a434c6a0501aa3583a4f81782ccac4e61771f31e835b771f02942c07014d3305fb601d51910fb4a1095483e2463c5528a2a3f29492406b1615506ca890b2c243cea4283060e00083718911c951431c25140183b0040f44b75300bc7c1c0072866ad400a1051eed9d3c8696eb5ab00061e02592343962d4da29ad14c3a658265694211a1322688451a90756c03a81c00106e24521909ad24dead052aa41f2a60a8a946b01d8028c887ca18e107a258a2803001d4987b11012c5d8d31f644c91961aa48e244140a01d2eb5ab00061e0258d324354d85a9b45687d49a5cb11d27c0bc166562730bb8f98f41adbb8f814a160380a69982fcd60a7f76ce9e434b001d4987809634c90d53616a6d15a1b4b9622807498a13c030d781314aaa851b53f76ce959210001d498d3611406b0538634ea4e53c9784ee3813e9b34f69a4b7967b1e26ac38afb02535c38536fe0a9bb81e6f2251c60e271417c36009b862c6dd8b0b66636da8f0b90716e309c0d68d84f00c14a162660bf97c0ce5b04795c23cbca684e64853faf6564840379c6776d75d9b597569ddd6b56780d81df35f146d4de434b000c3d923616a6d15a1b4b962280381ad14c3a4d60c76c27e9a18c447e52a2392a2863841e89628a00c0075261ec4404b17634c7d91324ad09081b8913f55a49bb601d2cb456323226c784131b0e4c40984302530989442324f0785110832841ccb93f05913ce097753ae30715c82a1314843592920d800b4b08e0e4e3b4311e6b00a9af0266a4489a714e694531a3120ddc0f1ab06029412cbf0852dc1d4b306d2c4145b303b2bc15a3f35690c84d4a3580ec0114500650c7083d12dd4c02d613635483e31615506ca890b2c30a0c190f001c7ca9ab2420f01b01b16a9eed9d3ab4eeeedaebb36b2ebdabbad,
0x1044df4835b92f72d0343480e80e14435402330021a411980f44b03b005d4c0544c1a4001231ad4844f43817613ee183695d00c41c9210909b064404170a80018931421c430850053787248481f84c50a1201c000c859190e21800ca106527801e2c06027e2deae9af28a00ca18e107a258007526aa0e4a013a4866bc29dc3162e1813cbe06722811b525145d00ba4402c5c45016f1f49045b13e2085e53424901a8fca51431c20f44b3540233002193b372d680c4c60aed58094c20acd38084ba083d4c050000e06b45209f48c5d93e06d2e49088223e48805aa632548233224a986884109e00728a00d2480d2863841c00106e4f41d8022825651f94a07a2589d9b96b4062630576ac04a6105669c0425d041ea60280007035a2904fa462ec9f0369724844f8820164827a1219b048a24ab10c6abc61aab0e88be34e2d8678a61912480d47e5281c00106e4f41d80207a2580075269ed5dada462766e409ab2421eed9d0001486bc099ccf76ce8001ad148ac4db1cbf76ce8002af35a640aaf87320000381774f65547b787320000bba791ec3d7c39900009dcbb8f51e9e1cc80004ea5dc7a380f0e640000704f25d4d8a83f0e640002772ea6b141787320000382772e66ad40f873200013a973352161e434b00133452858166f21a5800ba027c5989e784d84000a198d7284f0b2784d84005ca13e2c82bbc26c20026309f0aed41e0360001314529a82a0f01b00001437226215038af01b0000b9027cd209d77cd7c000a19857184e89c77cd7c005c613e2702b3be6be0026109f0ac53dde35e0013045294f076ef1af000143302e203b0aaef1af000b8827c2a843778d78004c013e10c44bbb6ba00050dc3112109ddb5d0002865f842162eedae80013f2fee18b11e6ee1ae00097a29479a74770d70000a1b812f0cea04770d70005c013e6608ebb86b80025e09f23a3c9db35b0012ec528f20d8ed9ad8001432eadf06c07eed9ad800b7c27c1f84176cd6c004ba13e104c7bb56b400050dbd31e80ddab5a0002865c99769aed5ad00013f2e6de9941e2ecdac80096c29478837766d64000a1b760dc1d3b36b200050cb70742c1d9b5900027e5bdbb1609cdd8b58000286dc98e4e4ec5ac0001432d4c698e762d600009f96b6e4bd84075ed5c000a1b6e1001b3af6ae00050cb306c32dd7b5700027e59db719626dd6b56000286da89b050eb5ab0001432c4140f075ad580009f9636d4780257569dc004ae14a0940ebab4ee00050db303a0add5a770002865782b31aead3b80013f2bed997a4acac908000ba0e54a28e456484000394ba23903fab2420001c75cb0fec1159210001721c69431c4ac9080007197247105f5648400038ab8e17c102b2420001c45c504014d59210001709c3853372ac9080007097049b82456484000382b7e090bdab2420002de38123e0a9592100016e9bf82a4a8ac9080006fd6ec8a17a564840005b86fa4181aab2420002db37b06a251592100016d1bc89403cac908000b64ddc0f25356484000376b6641431a7f5ec0013a2764f49c93e2780c6054d8b54000690d51ac35c698d41a202a05cbdaf40005d8b91782dc5c0ba01701828da98001482804f00c0121bce30000e01a83600902e5c4b4175046dec1ac8b04f6dc65b870a72c81f5c3162d1818cbe0665bcabc4a044d494513c00e4ec2724402d12441a413c65e534145006924069431c2d5008cc0086e20105c40aa0e00083727ad38084ba082d58094c20acd680c4c60ae0ec011412b28fca503d12dd4c0517b5e8ac9083af6aeeedaebc26c2ef9afbb66b6ef1af0000e06b45209f48c5d93e06d2e44f9213442083a4d490634e414d290496088050a3b6c031c007523546b8d60e9048e0c4cdbe0d962c2f4bb020d3c194530c84e8a62433cf1719a560292d60844c42a01a804dc91c41b44bb8d4fa0d800b7703c0e4e3cb10516cc0e8a001827c53145,
0x1001d489e13e8a630c19b524992fc58d8e4db70829b8618722851b1e1f0c98d2b22204c8027b1a11b248c648e1df23025486042e383fb8a0bee2010382049728595c61397102adbe07fc7c0727c0c69e47b27b2aa9dc7aa751e81c435a7314a000bbb0e00a1acd689f1643750713ba547d88300684e72484999216bf50887b21a57293881846968048148262e087800001c7987005636c8591b2763c3e00393f16c4f475a4002c90cd793b3725041e2470a49149ac570d556c3ab530fb63c7731e1aa51401a4901a8fca51431c2d38084ba082d5008cc0086d58094c20acd680c4c60ae0e000837324e08125be07ee383fdca164e282fdc61389f031a791ec9ecaaa771ea9d47a03b0040f44b75300bc7c070710d69cc528002ee1acd689f70d22c618090da7ec358490e21ac0047aafcddc5f1210e21ac0027314a9a03886b0005e44780c14a5045081d3543e2d901e6ec1ae3d85a61e2f84f8b3ba2391caa02930295960c3a68b26098b842602c8780000e020048f9e3e038bb08f0001c43580400a098018190123e4038088262e087800a2e3010980be3e038bb08f0001c5878be056280f84ae11e6b074f534f26bc09ab127c5e08e0a53b96cc82b771f06ac07a7b323c788b34217c0003897611e59a3d06b2f27c1bb8f85626d8d59a714a162660bf35829c50828960995968ac6361c9882598603fa0f15a214018869962123f4839608521cd92088010011b00ea00a09801819070005871fc06e3122392a8c887ca18e107a258a280307600a8b8c08262e3a980542602c8780000e021a10be0001c4bb71e22c05cba96c2de688b99a12e26824698b91280243916710081c2137704092e2055b80662df03f2f27c0d60be13c030529415627b45081d3543e2d901e6ec1ae3d92c0001c4bb34217c598bc92c0005d9a147b2580640100461c510028c300002003412a6acb0619bc0080118aa26006508048d09027f98992e6444099004f6388a58d08d6fa41a3fb3c91c3be4604a9109aa430216f60d6dc97b0d4026db8cbb086d25a0680da426c110a9640f9a407468c0c41c28871417dc40206a8045c2137704092e309cb8815660043b80662df03f13c0305094c4f818c858cf21a5588780000e0213d9554f23d93b8f54ea3d38f80e2ec5753992189408a260d2aae248528ebad04d9220164823301e89647e5292480d8c887ca1a7f28a00c1d802ea60280024635a4e92113d0e03ac689082df0a8240022dac98d2b1a11ac5c5eb1f1472488dc8619320c3bc8b04e1b00486b096e081238e0fee20105be0d97284f5c407762c2f4bb02165c3f4c703164417cc1022d3c56b5b15cd5544036002e1c29b7f054c3ca603938f70c44dbb06e0ec0114500717152c5f0f49046603d12dd4c0571f01c9f031a7b2aa9cc90a791ec9dc7aa751e8000d69422749089ed560e05dc860a129805cb799f2ea08e4088791609c360090d6086439712e65a4b8968704091c4020b7c1b2e203b9760426081169e2b5aaa8806c005c38536fe0a9be9066f60d41c9c7b86226dd837b7263adb8401400304f95daae248528ebad04d9220164823301e89647e5292480d8c887ca1a7f28a00c1d802ea6028bca68000918d693a4844f4381762ba05cba8462de230b9aad90c086481c30d40243695d2e25a1bd83570e14edb8cbb862c65903e97c0cda30316a4a281c288718389c40206a8045c1024b90692e205598010edf03f076008a1a7f894089220164823301e89647e5292480dea6028bca68000918d693a4844f43817613e5740310925041caec2722709461008008014de00328442c6790d2ac43c00007010c54f4b132ebc7cc8b2249ec8085a7a0c76488cd900989e4bc2773569d4d4c8f2032345258531360c4c58f1345c88227d21229475d6826c9100b23f29492406c6443e50d3f9450069cc90b880417102ab8a0bf7184e37b06b6dc65cb207cd1818c4a,
0x100451401a4901a8fca51431c20f44b75300bc7c0731f14722c2d0710d69cc528002ee1b4d689f12214dc309ab862c6c707d97c0cc0027d0da6b44fb531140a9bf0afb762c2c30c196c11c0027d0da6b44fb4b1100041c8ea06e311b08bf68440e6685895c0941d8028c887e2392a2863841e89628a00c0075235a2942c3036b2afd5808a358054d790735216cd387034a1bcd1844b9050cd594198a6a26094f95c095c6344148459c41170d802435891920aba4610064860d902b58525848508800a09987014010168038088262e087800a2e3010980be3e0383886b0005de4585a27ed2916ab01152d8788a417c6b04889f1676ec8a5d11c8dfcffb95402c6c3941e2b520ced3174af06850c9934ccb4564301fc428440080b4000bbc8b0d62443313e1864f54445810b148192413c60d800b45052d507c83938ed392acb10502800627c0c69e47b27b2aa9dc7aa751e80ec0114500650c7083d12dd4c02f1f01d6fc1238304321c469af19a6b0488710d69cc528002eec683589e1482f91d9ab2446bc098a014e2955536018fd4c02f1f01c000bbb1a0d66b0488e935a298d781314a771bb94b0d402436905afe6c923891686220d59bb65a2b19287364644d8d872630961881308604a6140fd84c4a20f0a283a8508400620e2f98b0aa8365453e0634f23d93d9554ee3d53a8f407600ba980561c052098b821e0038f80e21a572119f40101698f0d50e21ad398a50005de4590a110054d790735a40cd485b34e1c0d286f3461126094f95c0945211671045e461006407d61281f3566ed9191384c4a18c25883a851a188864a1ce140fd61c0500405a8262e087800e3e03800177916424369051d26b4819ab2832b8128a422c1b00486b17cd0c443250e66bd3e4282c1d4c02b0e0280202d41317043c0071f01c1c4358002ef22d8b90717c298d60e93560c12389095e0ac5000c13e2cc529dcba2391bb94b72a8041d802ea6014d7a7c932699968ac86058abf9b268622192873850581870148262e087800e3e0393e0634f23d93d9554ee3d53a8f40e21ad398a50005dc04b1720e1ac5f0b54200688600641e8e506a384168dc8595b21249c83926a4cc5a113150041688780042602f8f80e63c354001779160202d00c13e15c5084298e0b65f05164eac0d50e9926414d68b20d40243691635e04c529dc6ee2fabf9dd8f6169a19fc61e098020044ea3d13b8f54f23d8038088262e087800a2e3010980b07a25ba9805e3e0398f0d50e21ad398a50005de45808004168d793b3729080b14107891c2924526a904d6c570d556c3ad4f30a0e00083727ad4c19b5a030d5809354022d38083472126b00a9ab0a269c2e9a50b86a4349a30a12fc58cc60af3082b4c00872e82089e01828444dc20a6e1813a7c0c69e47b27b2aa9dc7aa751e80ec0124901a0f44b23f295d4c02f1f01cc786a9af0261c435a7314a000bbc8b1481b48b00727a3309f8b6480059219af2766e4a083c48e149229358ae1aaad8756a61f41c0016ac24daa02f69c17ac78ee06e64ac9118b2012ec509970e14dc505f710081c1024b862c6e309cb88156df03f13c0305084297c145c73466b41f8d50e9b2c4bcd68b24f818d3d955076008a28034920351f94a2863858f0d535e04c529dc6ee2fabf9dd6867f01e896ea60153b8f54ea3d13c8f68f6169878268262e087800a2e3010980be3e039398a50e21ac0017791600802c930d64143313e1871604293d510d507cc52064d387c2413c60d800b450520e4e3cb10502800609f1649f031a7b2aa0ec0114500650c708a53b8ddc5f57f3bad0cfe03d12dd4c02a771ea9d47a2791ed1ec2d30f04d04c5c10f00145c60213017c7c0727314a1c4358002ee014359ad164081c484bb880eec882f9820440027d0d66b450b541f2091c1899b7c1b2c585e9760400027d0d66b450b4e1f001ca08bb276190a28032863841e896,
0x115c5099102e64006e6105698010c0010e35600c8609f12e5e84f00cb640785082b6ec25e570308f41b8d50e935e04c52aaa6c031cd6891ea60178f80e0005dc36b0f0dc0041b8ac07264c500a70760081e896ea60178f80e35a244001770da4f8018ac2844345cb2205cc800dc1e1573082b4c0086c685389e01843c001aa1d26bc098a5554d8063f5300a0038f1ac00628053820b880edc484c98206e4684f6422cecb87eb220bdad8ae6aaa21208cc8be1e89e0072822b09d93807264e588284f818d3c8f64f65553b8f54ea3d01d80228a00ca18e107a258d50e935e04c52aaa6c031cd6891ea60178f80e0e21ad398a50005dc3693e0060dc508ac13d72c3fcc705ae3ce5327090e282fc2b0db7184e90600c1ac25cc305c42c3c90903ee208bb232850900e48c20043c001aa1d2de44a5b5136dec1adb7080dfc155bb06ee1c29dc3112434a73115532c4141af0262955536018fd4c029ad123c7c0717911e1c4358002ee1b4018a1b21659908b319321c46b8219082caa31b2de4180310b0f24240fc24038c800dcc015962c2f34f064918acc531769f031a791ec9ecaaa771ea9d47a03d12c8fca51aa1d20240a30f03304c5c10f000434a73115532c4141af0262955536018fd4c029ad123c7c070710d69cc528002ee1b4018371425045602f6aa21ac804caba0d24684f71008190abbb880ed3e0634f23d93d9554ee3d53a8f43543a4d781314aaa9b00c735a247a9805e3e0383886b4e6294001770da0dc50a479802b0103890997101dd9105f30408b5510d5741a48d09ec840e42503e420b7b1a11b21864b820496f83658b0bd2ec082462b2d3c1914016714c6193f17e4f456002008014ac10d29c0240a31717ac4c973111fec3c374830ef1fc76c7d1d91ec4b836002dfc1537b06ade44a37703c0e4e3dbb06f6dc205b51376cc0e8a001827c488a50b001c0427c0c69e47b27b2aa9dc7aa751e904c5c10f0000ec011450068fca51431c20f44b75300bc7c070710d69cc528002ee1b4d6891284c888132009f2388cc8c098e282fb880417184edc407764c49cc302564417cc1022d5c3b35510b16c95c590cc9f031a791ec9ecaaa771ea9d47a0360020e4e394500650c7083b0040f44b002008014ac10d29cc4c9747f1dadec1adb7080c447fc7d1d8de44a5b5136c5c5ec830eedfc155bb06e0240a30f0dd1ec4bb7703d6cc0e8a001827c488a50b1d4c02c1317043c00007011c7c070710d69cc528002ee1b4d693f17e7c59110264c72a47119634235c707f71417e430c9b9427ae309d704092cb87e98e062c989398604adf06c6b62b9ab8760d63e2c585e9760422f8d38b619da783227401e298c34f818d3c8f64f65553b8f54ea3d1c3853b862241b00107271ca28032863841d80207a2580100400a5608694e6264ba3f8ed6f60d6db8406223fe3e8ec6f2252da89b62e2f6418776fe0aadd8370120518786e8f625dbb81eb660745000c13e24452858ea6016098b821e00003808e3e0389e8ac2f223c3886b4e6294001770da6b4a013e1660188386d2161e48481f8541221201c64c6959004f92446e4604c71c1fdc4020b9427ae203bb2e1fa63818b220be608116b62b9aaa888be1e93e0634f23d93d9554ee3d53a8f406c0041c9c728a00c1d80248278da28299620a0a18e107a2580100400a5608694e6264ba3f8ed6f60d6db8406223fe3e8ec6f2252da89b62e2f6418776fe0aadd8370120518786e8f625dbb81eb660745000c13e24452858ea6016098b821e00003808e3e0383886b4e6294001770da6b49e8ac2da00cf8b261bec886f56218d578c345f1a716c3393a00e5041e4570d4c5c3e353114c6854a4602c914495561d114c61a432684fc1655310913c1cb4b110904d693d04553cc2c4b0620e00083727ad680c356024d38083472133182bcc20ad2e82090f0009f031a791ec9ecaaa771ea9d47a03b,
0x106e0d80083b00450c7083d12cabcc81ac1d3d4c02f1f07001c7397701c1c43580035c1ac50b1a0706a9203200dc265c1024b165dedf2554f4189a783248e0d229858ab82181b001076008a18e107a259579903583a7a9805e3e0e0038e72ee038001ae0d62858d038354901903550dc01c9d8ce2825652383427e1989ea88ab821a2c0856a80466003bb8a081c485a48278cd60e93561b99198268ac92958dda9a6e90701a64207188b0741a1861281f82a48ca18e12105bc1b00147e5281e896492034a28030760098781907264fa98058262e38f9524268d5088dc41677c0487221e494868b9a4444a0f0ab35e04c000031481ac50b1b0b41b2df824976169c18212e65a4b896890e5c5bd835b6e101bf82ab760dd579903583a4d7813ea60143886b2ee038000a40d62878f038640d11911aa712168ce3530fad5017b561269f031a7b2169dcdc27549b6488c590096e282fb880417184edc40769e4bc4c305d3040dd8f2800d8008393260ec011431c20f44b75300ac840e42503ec8cc152b1ba8380d20d0c2420b7b0f03304c5c10d173c7ca910f24a0243941e15682cefa111b884d1ad222249cc5297911e0000186b142c6cd586e0bf7184eb8b2cf30c0916e02ed5ca417536357c6f2780c69183127b2169dcdc27549b64025b880417101da7d1f330408b550b11481934e020904f19ac1d26bc09b791296d44d8360020ec011431c20f44b75300a1c43597911e5dc0727314a0005206b143c781c320688c89574bb2e05c8d505a1864fc3313d511160428360020ec0103d12c003a903848114daa8582cc5e44797701c0023d84f024d5cce036002d4c19cc213ad507c8393272fc210a001971c2f89f0aae2c77dc504123c81389094c8cc148d09f4ac6eb210388380d20d0c30940fa111b882cef9082df4888931a11a4342d1ac1d26bc098a53b8ddc903433f8c3c0c8020080242c0051586ac4886a0121b4371431c20f44b03b00504c5c27c0c7d4c02a1301643c000070109ecaaa791ec9dc7aa751e9c7c0727314a1c4358002ee038125be07ee0c1089e17d21c4686a0121b4370a53b8ddc902751e86ac48a771ea9e47b3433f8c3c0c8020080242c00515801c0441317043c0003d12dd4c02f1f01c9cc528710d6000bbb1a11a2d50827be3e038048580005dc8685a0182844809f0aa918535c50402942c3890946b074c8d09e6bd05b250e6c84613161548413dc2832d090af41b2a24305390b2b70884130e02904c5c10f0000ec0175300bc7c0731f14722c2d06a0121b4371ab1221c4358002ee0242c01314a770d70e96ee481a19fc35a2c9878264ea3d13b8f54f23da098b821e0028b8c042602c1e896ea60178f80e0d40243686e356245398a50e21ac0017700a2b00310b2b64249390724c0008710c84629c0310d2bc42cad90924e41c934251850884100800800c53b20122014c000701043c0071f01cc7c51c8b0b4000bb9ab1222d50827b21825c4f00c14229c0481461e066098b821e0038f80e14a5040017735600c5394e2185bd8896e63448a588280d40243686e61e066098b821e0038f80e21207e1201c6402443886b0005dcd580314229c1d8a00197141009f086e24254c10372342786a0121b4370a52821c4358002ee6ad900910417101db890993040dc8d09ec84a132215d6441790d29cd5442836002c4554c590cc0e4c9cb10504f8560a014e00802009028c3c370053006a8749af0262955536018e6b4488070109f031a791ec9ecaaa771ea9d47a41317043c0003b0040f44b75300bc7c0731f14722c2d0710d69cc528002ee1b43705fb8c275c59199860ba47902b2624dab8768b64ac9f0ac06c0041c99314029c010040120518786e8262e08780000a600d50e935e04c52aaa6c031cd689163e28e4585a00e0201d80207a25ba9805e3e0393e0634f23d93d9554ee3d53a8f40e21ad398a50005dc36b22,
0x135bd48a0872114d483527c41f1581e14000e4f432c580c15741a2460c44ec5d13f0589ec85c5118b13c1cb210380e000c2503e50c7083727a420b783d12c5140183b004d346c34b08ed680c356024d3808354022abcc830f033d4c029ac02b04c5c71f2a46ac4b90f24a4345cc1e156c68374b93292dc585bc23f6e815590098e008ab7e2d3234524842d66bc0986c0121ac174c20ad3182b9a30a06a434cba0826942e1a70bb30021b880417102a97911e5dc070710d6000018a413e5cc370b52180190801a416b1c8386d2161e48481f41e8e906ac6a5cc7a150488480729431864c37d90034ac431aae06048c3ae2f87a8b21949e0712762e92193427e0b0048148a2316a988489e0e587819070006098b806e4f41e8960760090980b21e001a68d869611dad0186ac049aa011ea602b8f83869c710d618a00e39e6004398415a630570e21ac0000335c27e5b4b86341b84434a0729f05044e0584f83893b1164f41144d0e912c188380020dc9eb5a030d58093490d0d1c1f34e3886b0c531b0dc0f44b7530f00ed2f3450b52d4bdcb31976e0835b606adf043b7a2d12005e1af0261b00486b05d3082b4c60aee20105c40aa5e4478710d6000018a413e5c42d0a948c566ab0e828001e298c328a00d1f94a2863841e896001d498d34f0724f09d13e0e2229a906a4f83ee2b03c28001c9f8668b0182ae83448c1889d88b27a0893d90b89a1d2258316420701c00184a07c1b93d2105bdad0186ac049a70106a8045a486868e0f95799061e064d60158262e38f95235625c8792521a2e60f0ab35e04e6105698c15cd18503521a65d04134a170d385d98010ec804c91a23a598cbb6c0d5bd168710082e205596a5eedc1066f821e400bc0d80243582e28a00ca18e107a25ba9878076979a285a2f223cbb80e0e21ac0000314827cb8b1b0dc01ca08fb27e2809d88b27a0893e9b389a1d225831b025341c0016f2250a18e106e4f6da8f007a258a2803076009ad0186ac049a70106921a1a383e9600a7a98053580578f95235625c8792521a2e60f0ab634168d781398415a63057346140d4869974104d285c34e1766004396632edb0356f45a1c4020b881565a97bb70419be0879002f0360090d60b8bc88f0e21ac0000314827cb8b450b401ca08fb27e2809d88b27a0893e9b389a1d225831b025341c0016f2250a18e106e4f6da8f007a258a2803076009ad0186ac049a486868e0fa58029ea6029a71c435862a6105698c15e598cbb6c0d5bd168710082e205596a5eedc1066f821e400bc2f223c3886b0006b83689f2e2d158d05a02e5cc5217111c5d42316f11923025486042e20103820497102adbe07e278060a105c5dc0717911e000018a40d60b814b440dc6b0749ab05dd4c02f1f07001c73b1b0b52c4141af026000018a40d62841702e98427591942b8e17d9001b7163be6003b91e406e28202e45c1c49712de23243021704092df06c21a53a5d8716225ba588286f60d6db8406fe0aadd83721e0038f83800e39c3886b2f223cbb80e00000c358a16346ac170768b619dab01227401e6109d2823ec9f8a0b8e17c9ea882e005dc59186a8044b99abb2693a6003b4ec18ee28204ea4e53d9774f27adc49712ea118b788cb1426643021704092df2554fa3e1a787221207e1201c6401b9209e33583a4d78136f60d6db8406fe0aadd83728a00c1b00107264c1d8022863841e896ea60178f83800e39d8d85a2f223cbb80e0e21ad398a500000c5206b142d10d506e4a2c9c245962350ac36b8e0fe418995ca13c4f061cc70304fc5bb5b2f89080b27a0c491c54a451245045d93b0c955856c5206492406a3f2940d8008393260ec011431c20f44b75300bc7c1c0071ceabcc817701c0000186b142c68d51ad480421a787215b55c54b4e4aa918315bf0489ec85b8304364025c872e2e20105c407730408b550dcdec1adb7080dfc155bb,
0x107a2591f94a001d498fb52282110453520d49f107c560785000393d05c4ec5d13f05914462c4f0720e0009431c20dc9e83d12c5140183b004d346c34b08ed680c356024d38087530152e820cc20ad3182bcb71612e4ca09e0182841bdba054df83bc821a96f08fb8022b210b597911e2940e0002e61b4d682e16370829cbe066e184d3520eb638bc55a0a49e031b1e2da9ecbab1a622c482a41e1450582690800c42ce910732b074bf90d11a0100200904b60c4c37b06b6dc65b261be9f484cb207d5886334606317c3d44a0449d4d4a77356c5c3e3193cd5559580701043c0071f2a69180f93b17514462b4d1b12e4ca5bc23ee008ac842d690c9a5531084fc1644f0720e00083727ad680c4c60aed38084ba082d58094c20ac0ec0103d12dd4c0534b08f2dc5809e0182841bdba054df83bc821a89cc528030322940e0710d6000b986d35a4f41721621454615b208342a80031621cc9c0482500e4f4759412b251401a3f29450c7083d12dd4c050710d6000d693e4844e92301f0322940e000006064098a5038000d7813320ab8d19ac02b740a29af1b2e50653824e32615997202e5c41716f03e5d40e06c012ab487aab21caa486aa72181ac24db203c6a42d9a70e0694379a3088dd8ee1ab2832ec794ae04a1c43597911e5dc0747b09e0005281c320ab8d19ac02b740a29af1b2e50653824d9261594bb1e46aca09a3088694379a70e06a42dcae04aa9c862a921aaac872ad21f6c80f06c0121ac24b763b81c435c7b09e0005297105c641571a3358056e814535e5c9ca0ca70891e4c2b197a3ccd5941346110d286f34e1c0d485b95c0955390c5524355590e55a43ed901e0d8024358496ec7703886b8f613c000a52de07cc82ae3466b00add028a6bc83b94194e2143c98569304a79ab28268c221a50de69c381a90b72b812aa7218aa486aab21cab487db203c1b00486b092dd8ee0710d71ec2780014a5d40e0172ea08cb98d42e2678b792d91609e418778fe3b63e8ec70e14dbf82a6f60d5bc894b86226dd837b6e102da89b1400304f8190d80243582e0e21acbb80e2f223c00003148064822470689f44455c0c0d281ca4316f1643344e0584f80e3210320e00083727a5043903d12c0ec0135a030d5809354023d4c0534e3886b0c531b0f05cc371710b53182bcc20ad300219af0261b00486b05c5dc070710d6000018a413e0643293c187160304521d15741a557152918388380020dc9e83b0040f44b7530140018d1ad69ed55abb5b280c809f01c0f44f061c5e18d148745631bf55c54a460e24fc48b270910ac3690600c42c3c90903ec8ca1424038d5008cc0086504391730dc5c42d06c0121ac170380020dc9eb5a0313182bb4e388d58094c20ac0ec0103d12dd4c051ac3146bc0990d11a0240a30f03304c5c10f001c7c1c0071cec6c3c0710d6000018a413ec840c8eb4866bc9e0712766e41c00106e4f41d80207a25ba980a0e21ac0031a35ad3daab576b65009f2460e2411238de4fa222af1866940e5218b78b64ae2702c6ac04a6105607a25ba980a2ee0383886b0002903689f2e46b41cb2227e2445aa104f60038f00821a234822470689f44455c0c0d281cc590cd1381613e00e4f446a4335e4ec3c1410e4c9c243210380e000c2b1a30940f9431c20dc9e9082de0f44b1450060ec0135a030d580934e020d5008b0f033d4c029ac02b04c5c71f2a46ac4b90f24a4345cc1e1566bc0986c0121ac174c20ad3182b9a30a06a434cba0826942e1a70bb300219710b45cc3717701c1c4358000062904fb1b0f00d2ae06048c3ae2c8650e21ac001ad6aa0e59013a4844f4468dfac4319230ce8be34ca18e107a25ba9805001c79ad909072c989d87804722c1397402ee1c2996f41d70c58a7d1152f819b520d51581e0380020dc9eb5a0313182bb4e0212e820b560253082b03b0040f44b17911e5dc070000da27cb8172,
0x10d6000d68a1e3cc4002b1306ca50350094f418c368274f26c53b9ac91408cba0174ea4e4b7a0e2e23ed231592800d89f85b07a2591f94aea6029c3853b862259099901205187826a2e3010980b8262e10886521e000bc88f0e21ad398a52e60b8bb80e0006b450f1e62e0158990941e9f01b04b0d4025c4020b2242c36827b880ed3d06291408e6081148e1f0ba0176aa162a99c12de3e8b88a08a45962702c55e641a584796e0e9c3853b862241b00107271ca2803076009209e368a0a6588282863841e896ea6028d582b0e21acbb80e2e60b8bc88f14a070001ad143c798bb204f84fc2db8f27801d2101f2763392385b68e0fa598366921a25a98d06c0041c9c7286384a28030760081e896ea60298a0808303f0001ad143c7802b1321283ca013e06c544859d1834c360b309a3e8d28da330004398b80562684432b9027801d2101f2763392385b27e13d3e8492821118f081a4c1ed0801a628201068618303f0840064166a883859216285078dba327c98915882a2560d8e6a3e444020040120c1a383e9660d9a486896a635a983397e109c3853b862241b00107271ca18e128a00c1d80207a25ba980a00e0208780042602c8694e006064001ad143c798831606001c9d88b27a08a269c0896612a81e5a9c4cca28032863841e896001d49a334806ec4d8a94027c91c2d8eeb1c6dc350094f418c368274f26c53b9ac91408cba0174ea4e4b78fa2e22803886b4e6294b982e2f223cbb80e001d49c331f4f84fc278172ea08cb796a2e25a24582790a455c40200d8026e203b0d63e6608116aa1622916527c01c9d88b27a08a269c0896612a81e5a9c4cd230624f65d6c1ae055e641a383e9660d9bd835b6e101a486896a635c091fb7a63dc3853b862241b00107271ca2803076009209e368a0a6588282863841e896ea6028d582b2e60b8bc88f2ee0383886b14a070001ad143c7989b152809f4249512169660d0aa61c052098b821e00001819001c79883160120c00a00800904c5c0052b0434a710f00001c0431307ac44b730f060c5c22f1f01f2bc15cb10512cc1b4b707400c0c8001426ac158f84f883da783228001e2985827619c9f86627a195209e38b41da2c08568a0a5ab0126a8044d605a06c004a18e10721241e89628a00c1d802ea613e588289842766003b140032e385fb8a0804faa17163bdc484a6f6621bc9870d40243682e91e406468a48fe7663e9d82f223c5281c2ee0383886b0005cc17082010012118a700a5608780021a538038e563e1458983d62e1178f80f622aa4d523b9620a25983696e0ea5f842006064d7813000284d605a4766ac079ad015c78029af02600050f5309e71ca1b9535838ca28031400304faa16f66223f9d96f261c350090da0ba3e9d84fa124bc88f14a0703886b2ee03800173073d48249103548ecd69c72762e8a18e18a23141e89628a00da69b5ea69eac49c270247ede98f1400304faa16f66223f9d96f261e3e9d80d40243682e9085acd78130e21ac5281c2ee038001730729f42485248c05aad87548aa281c058276139218b74822da29165892a649f049282111a49b468e42ac2989b06261be9066f60d5a987d96235adc97bb6e32ec789a6225f65a0d79640f5c3853a325cd8a080624152e18b16a80bca18e14206660c0fc82c1360a92397c144020044f838d1f94a07a2592480d2104f18f16d012343a980521e0000380864c0b59001b6383698b845e3e03d8d18a354054d682eb20131c402034e174d285c3521a4d185096e2c263057b88156600439784765d04113c03050837b740a9bf077904352468a4006064d781314a070001730da0b80393b1164f41144d0e912c188380020dc2403b004514019431c20f44b000359d49aacb068cd20a013e09201c9e8652764e22c08528a00ca18e107a258001acea4d565814027c0dc2414606c006ad0520721a9231598ac0f01d802,
0x1216bf50887ba4e2058f9b7b1e3b8a0a9491408cba0172e2124b792d8fa7f6c01744f418d3b84227613a249bfa982a0a28032863841e89621a23587826008010038088262e087800a2e3010980b2f223cb982e2ee039398a500606400752688de1a434c700e181ba7ce3cc440406b4f09d1238425828380d5182fa83430a0b16905491a130160100200701000c0c800e3cc4404210212164039411f64f5ca13f140514019431c20f44b17911e003a927c0d691c9d27b2e2124039411f64fc5013d7265c00b96f2d5214e11753596217314500650c7083d12c5e44797305c5dc07000ea4e013e06b48e4e93b84233f204ff16e273611708710d65e4478006f81ad3a83a1864fc7d13d2ae5b80b9712d0e20105c407730408b550b11481934e0212e8365bf048e0c4c97536362cf5b7b06b6dc200360020e4e39450060ec012413c6d1414cb105050c7083d12dd4c0527d03c5e44797305c5dc070710d62940e00035a28435a7906c18d3c9784ee3813aade4f65d2c789ab0e2bec1898b02535398a5000de1bd37e70c9f18886d0605c6430c9710d09c10240d8026df06cb16178358f8976041a7832b20bae298586a8079bd835b6e101bf82ab760dc1b00107271ca2803076009209e368a0a6588282863841e896ea6028bb80e0e21ac5281c0006b450a7d03c05cba8232de5a8b896891609e4291571008036009b880ec358f9982045bd835b6e101c091fb7a63dc3853b86224b982e2f223cbb80e0e21ac001ad1429f5aa01e092c51863122fc9f027c1952f05ce8b1e1044280342314e4f8c09412c84ec2710d32c4247ec4937f0a439d4c150c904824603c41c2cc1537cc380a3450532c4143870a770c448360020e4e39431c25140183b0040f44b75301504c5c10f000c400e8710d6000d68a1e3c0240a21e8ba4789d01f4864c49f81e4fa926c01744f41895799047e528a18e107a25ba980a68a0a65882870e14ee18893560ad870148262e08780020e1660a9be620074bb80e0006b450f1e0129180f0a784420886a9363e13ca18e107a25887800001d49c371e0129193e13f03c986acad36a08bd22016978675219e7b824deb014970ad05ac1080d4026621500da262e48e2b045d6c6a4a71a9f53d06248e241928736245f98ea218505820b9d020c01885a592124c1870140100100283021a539579904920351f94a6ee07ad981d6f60d6db84006c0041c9c728a00c1d80248278da28299620a0a18e107a25ba980a3560ac038088262e0878000e21acbb80e0060645281c0006b450f1e62007427a7d5ca4f8b1d862ec4f49927a0c491c2132263ac7840d2a4794983db182fe8417ec1c3a44280310909b05c2a31306c41c2cc1512ac3c132af3208fca51431c20f44b753014d2c23cb7074e1c29dc31126ac15c1317043c0051718084c0590d29cc581817701c000d68a1e3cc40028301dd638db86a0129e83186d04e9e4d8c8a0469dc9d17402e9d49c96f2ae9f42d9712d0e20105c407730408b56662d554445a43a4f00393b1744fc164513ef13ce0d543cd5483e55e5acdec1adb7080d2c23cb7074d346c4b932ee1c29dc31120d80083938e5140183b004904f1b450532c4141431c20f44b141088d4c19cbf085d4c050710d69cc5297911e5cc1717701c2940e00035a2858bb1963ec8d2384202e5d41196f2cf22c13b8a4dc1b004d924a01ac7cb791296d44db870a770c449712d0e20105c407730408b7b06b6dc2017305c5e44797701c1c43580035a285aa3574fa16cb8b8804121864dc4076e08124c10221b004dbe0d8d544358b0bc1ac7c4bb0215741a34f064918acc5317650024a7c06c8380d314100c84cca0d0c30607e10800c42d7ea110ca8fca537b06b6dc2037f0556ec1b8360020e4e39431c25140183b0040f44b753014434a73160600240a30f04d45c6021301704c5c10f00041c2cc1512a82cd55193e45dc07071,
0x10d62940e00035a5009f17103e21e400bc0d8024b80170d6264ba9b1b167ad3c0634ea4e4b79676fa419bc8944f65dadc97bb6a3c18b23f9681a258029aa497da407468820e279d689822e2404e27401c9e81d28a00ca18e1704092df03f71417ee309c0700041b93d6b40626305769c0425d0416ac04a6105613c030508140760081e896ea6029230162820793b8e027e0443886b2e60b8bc88f2ee039398a514a070001ad4f9619a581d04321c2306a0125d00b86d0e45bd071711f7d4c053820496f81f89e0182840a0710d65cc1717911e5dc070a5038000d6a7c2820780b9753625c4b42780c6dec1aa7b2ed6dc65b1647f2c81f2752735492fb460625bcabc4f335128113880417102a8380020dc9eb5a0313182bb4e0212e820b560253082b09e0182840a03b0040f44b7530149180b2771c05cc1717911e5dc070710d69cc528a5038000d6a7cb0cd2c9e81d3328443d90800d49c4090732a42c50b1f0a5074bfc1b1cd56c3a90d11a01002353066024684bf162c712531a2ef70829b195cf63135d8a192e1813d894cec5cbb06c012e048fa7a0c61ac10dbd3289e4d8c8a0472251448708cc801a4b81b05d00ba752735703034c18a5bc7d17114116433450336e08125be07ee109bdc0330d5008cc00860e00083727ad680c4c60aed38084ba082d58094c20ac278060a10280ec0103d12dd4c0500701043c0071f01a9180b2771c000c0c8710d69cc5297305c5e44797701c2940e00035a9f2c313f0228a24426a2e805c350092de3e8b88a00da4113e8c1b0e059a503989c0b09f01f4866bc9d9b92825651f94a7084dee01986a8046600430700041b93d6b40626305769c0425d0416ac04a6105613c030508140760081e896ea6028b982e2f223cbb80e0e21ac5281c0006b5230160c49ecf51ab458c5cbcaaf32050c70f1f01adfc155bb1612d823b4a0731381613e03e90cd79412b28fca53540233002193b3720e00083727ad680c4c60aed38084ba082d58094c20ac0ec0103d12dd4c0509e0182840a17701c1c4358a5038000d6a46b0e05827a7d182e1c29d872f370c58b7f0552f819dbb160d49454b608e9100b34a0729045b44e0584f80fa4335e4ecdc9412b2c792db1661c91ca980607092406a3f29450c70b54023300218380020dc9eb5a0313182bb4e0212e820b560253082b09e0182840a03b0040f44b7530141c4358a5038000d6f1f01a19c9d0078b41d89ea886ac049aa0119842766003bb8e17ee2820716461c484bb2693ac89b84ec18d3a83a4f20d83500927e13c368302825658f25b6203953d99148e54c03038e3c0513e81e48278c1b00170e14dbf82a6fa419bd8356f2251a282907271ee1889b760dedc98eb6e102da89b9620a01d80228a00d1f94a2863841e896ea6029398a50e21ac5281c0006b45081400c42ce7909247050bed192e684013107056434468040080240a31003a43c0000701000c0c80035a2878f01400c4242c90b5fa43446b0f04c0100200701104c5c10f00145c6021301600c0c800e3cc44041064200986ed2a3ec8380d32249e8351ed922314b92e38a0bec9928dc613b6588d4c3024e383fb572917284f55f36131c0c24202cd6cbe2451244ec3255615b148192110f6d38085271032e83631f36f6fc1258f1dce0c10c8a04721c2317402e5c45e4813fd610f4b1410082caa42b0db09cafc1824892406a413c684c0580400801c041412b28fca516f25b1f4fed802e89e8312470849d41d37d20d6e4c727906c0240a0360020e4e39450060ec0138123f6f4c7b4d1b12e4cbb490d12d4c6b450532c4141ab05650c7083d12dd4c052af3201a80486d060c400ea7d03ce1c29dc3112dfc155bb06edec1adb7080de44a5b51365cc1717911e5dc070710d600c0c8a5038000d68a1e3c41c1580727e66c9e8d28a27de269c0aa879aa81e56305fd8a0808386560c12420c01884859,
0x100e1b00489e019c7c07803032c980910d01043c00004008e200a0710d6000b88010904fcb283600314c2c0390ea904d755a0a55716a35405f6402648d11d2c46b3112fb054e790a378c546bcb52f76e08337c10f2005e31307b2cc65db606ade8b414103bd4c029ad0060ec0103d026d4c0d31e036c80089aa01a01002519016278060710d6e200a10f0004340406c0129f0038002e291c01844ea60158f01b6a60680014103a1f53e007b1e0680035303408e4581c0005d40e09a0d8025c381a00163c0d0270d8025c381a00122c0e17342002c0051901614ee181d000e1c0d13b64c04b8f80f008010048106340610781c00041c0801a42602d0581e41e0710681f000840058b113c0325f01d00170c0ea39a4c0700020f0388e29301c0008340fa37a4c0700020b03c144d500d63c06c004be03ac5c020048460718f01b0014980e0a721e0008680800108c0e180e3e03cd500d0080100031e0361facb00a4f801c0035a014387a980507a04c0014302c2378f80f0120400010d0100100380800606404810000010020f735a00cbc88f56201fa98050009f00394aea60140023f02a25ba98050000f409802ea60140003b0043419001163406087800638040000090200178f80f001d4c0280be3e03c002130160038f80f00043c00008e3e03c000070100b6630163540340032602406e600123540340032002236a5e0103540340031c02003cd500d001c7c0781534a074d181c35a00cd781334e078d480d0006a8068090e21ac358110001b004820b88050003880281766001200069c0f05c980048001a503a1a65d00d0006a406850974034001a3038628d680335e04c4f00c000c680c01113c0300006b02215c4f00c0013180b05513c030005c402810c4f00c0013000911d13c030004bc0201044f00c0012e80680c14a0705080d0002780605a35a00c000a101a4bc0181935a00c0059601427cd6803000ac40387caa62118b02627401cb881f27a088a083c27e0b2258318ae1aa2783968e425a988a696220360090d60453e00d48c0581c00106e4f5ad0186ac049a701098c15e610569741044f00c142050a18e107a258a280307600ba980a0e21ac5281c0006b4018172e2238ba8462de2324604a90c085c1024b7c0fdc4020b88154b982e2f223cbb80e00027c3581100e4fc7d13b7244f4ab96e2749d831a7b3d4c5c08a795c89d571d8601a5040f14500650c7083d12dd4c053880417102a89e0182840a24602c5e4478710d69cc528a5038000d6a7c01a2c25b047b740a9a50846fc5e6a907c0700041b93d6b40626305769c0425d0416ac04a6105613c030508140760081e896ea6029230160e21ac5281c0006b6c3b170226f18a9e96265d4858a1b0a626c18988363983600921a234020046fa419bd8354f418c35821012096dc97bb6e32d3c9b190e119930df9681a25903e2e805d3a939ac4319a407468c0c4b79578be1ea260d28940889e007276098b881f62e1f2a98846960749f8114ee380a2803286385c1024b7c0fc1c00106e4f5ad01898c15da7010974105ab0129841584f00c1420501d80207a25ba980a00e02087800e3e035230162820783886b006065398a52e60b8bc88f2ee0385281c0006b53e58601a09c3600970e14c35821b862c64502390e11a5f0332e805da90752de59ead0526f22518f16db6a3c1930df6342a658029ac431aab0e868820e2f8d38a61922404e704092df03f71417ee309c0700041b93d6b40626305769c0425d0416ac04a6105613c030508140760081e896ea602b8f80d48c0583886b2e60b8bc88f2ee0380181914a070001ad62c5c09d8261171343a13a00ed243413d0452d4bdc4b0636e08334707cdf043cb31961b004db606a1ac2537a2d123447480178514019431c2e20105c40aa0e00083727ad680c4c60aed38084ba082d58094c20ac278060a10280ec0103d12dd4c05071,
0x80621e0008381021a02085801212008000003a5074008002160047e419004000848022fe010023190020020e801100010023150040020c80245c6a806cb90020018c8011ae6a806cb50040018a802328278065bc0020025c8012f6278065b80040025a80223ee0000800b780048337c004002dc00222a1b004c84002001c000110e1b004c80004001be0022d45b800800908004cf96e0020024000202e5dc071750385e44797305c5c4008002dc004be0360029154483928e4f46793b41a91c01b7f0556ec584b608ac589e10909a428de4170a8c546bb1307b2d4bdcb3196d5017db820d6d81ad90098df043b7a2d1234474801785040e94302c8fc0ab5a0140f409f5300a0ec0131a0306a806a7c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW_sound F_5 c_K_5 11 c_P_5 (by decide +kernel)

theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_5 (List.range 16) (by decide) unsat_5

theorem eq_2_0_0 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_4_0_0 : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_0_0 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_0_1 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_0_0]; exact lower_3)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_4_0_0]; exact lower_5)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (14 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (12 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [eq_1_0_0]; intro t ht; have := lower_2 t ht; omega)
    (by rw [eq_1_0_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 6 => (24 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (25 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8 (by rw [eq_0_0_0]; exact lower_1)

end PEqualNP.Outside.V_meta_105922__k9.Helpers

theorem PEqualNP.Outside.V_meta_105922__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254260848765147369439232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920937254260848765147369439232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_105922__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_105922__k9.Helpers.lower_0⟩
