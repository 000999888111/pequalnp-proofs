import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101679__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282345450106417098671471208022671360 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18441395967545573376 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4210751488 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (61120 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4278123520 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (61152 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 4 → Bool) : Bool := (65504 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 6 → Bool) : Bool := (18445899635892420608 : ℕ).testBit (tableIndex x)
def f_8 (x : Fin 5 → Bool) : Bool := (4278122496 : ℕ).testBit (tableIndex x)
def f_9 (x : Fin 4 → Bool) : Bool := (61056 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [6, 0]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [11, 14]⟩], 15⟩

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


def F_3 : List (List Nat) := enc2 4 3 (rowFun 4 f_3) (List.range 16)

def c_Kw_3 : List Nat := [
0x102c000000000000000006400000000000000000468200c60000000000000000000000188000000000000000011807c308000000000000000022c0f08a000000000061f6000448fa06a000000f9000000000f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f70c03d8000000000007a8001e80d000000000000798f2000000000f1000000000001e000000000110000000000003bc000ee05a000000000000002f800000000000000000007685e00000000000000000000000ba00000000000000000001d817000000000000000000003ac438000000000005b1d4000748000003a07380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cc00000000000000000000000000000000000000000000000000e510c000000001c800000000000114000000000007180000000000085000000000001c40000000010800000000000384000e01060000000000037c22000000000000820000006f04300000000000000000000000b400000000000000000000000cc00000000000000000000002100000000000028016374000000000000e80000010400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c8000000000000000000000027000000000dc1b600000081000000000da00000000000000364000000000000000000000005000000360000001ae0002c0000000000000000000000040000000000001ac000000000ae00000000000000000000000fc00000000000000d50000002b00000000000000000350000260000000000000000000000000000698d21a234000000000000000000000000000000000000000000000000000000000000000000000000000000000cf00000040000000000670cd00000066000000000000cb0000000000000000000000000000000ca1921fc000000fc0000000000000000000000320000000000000000000000000000000000000c7000000000000000006300000000000000000314000c418630860800000000000000000000000000000000000000000000c000000000000000000000000000005f8000000000000017c000000bd00000000000000000000000002f000000000000000bb0000000000017400000000000000000000000000000000000000000000000000b9000000000001700000003e0000000000000000000000000000000000000000000000000000000000000000000002dc000000000000000000000000000000000000000000000000004a000000000000005b0000000540007d0f8000000000002d40001c0000000000016800059824000000000000002c8000b10101ec000000f4000000000aa000000000000000000000008c00000036000000000000002a00000000000000000000000320000000001a0000000000007a00000000000064000001600500c0130240440800015e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000570000f2000000000f00f01d800000000000ad00000000000000000000000001dc000ac00014c3b075062000000000001d0000ab000000000000a400000000000000000000e62a8000000000000005100000000000000000000720000005485009e138268000000000000000000000000000000000000000000000015000000000000000000000000005380014c0000007109829400000000000000000000005204b000000380a30de000000a200012800000074284500000000004f86e00000000030000000000000000e40009e0580e01786d01e0ac0080700a01006002,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a114128000000000000000000000000000000000000000000000000000000002749f800000000000000000000000000000000000000000000000000000013e000000000000000000000000000000000000000000000000000000027a4f0000000004ec0013a1381b0000002724e09b936000000000000004d40000000000000000000000071342664c89893025e000000000000009712d2580009592a0004a400000000000000000000dc3586a0d21a04d89a1322609412724c494000000000000000000025c4b0951284909192212619c00121092248018000004801b11f23c4740000023846c8d1190000008c02e0120a80000022e45800115000000000000000000000000000000000228000000000000000000000000000113000000000000004480000000000088800000000001100000000010f21c0000010d00043000000000000858000004288480000000000108000000839060000008289120840c811010000000000000000024047000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000660000000000008c3fc000001fc0000000004405c00000000000480211fa0000008f000000000000000007e02911c000000650000000000d]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x106a0cc689416ce0edaf0736b814403829af6009340237280a0e68ae554102360474f00f5d20464dc091cd04553c09a300214d8051cc0165300262d00c4cc01dc901551a096278344b405c9b0002722bc9780f26a04898810266045639075924210006c0721209d90257e241651095a04316910d5b83e96610a000e1c339040744044180100a10c0181c6581259182e194010668a30122112d01700e0a469808af60089b0002722bc9780f26a048988102660449d902000e1d33a691a0990670a30546645c197174fa86e3f51bc01000803038654491930ccc8c1ba5a02e01c1499b05b5ec011360004e45792f01e4d4091310204cc0893b204001c3a640103345180100a0c80181c64c0bd91837198010658a20122112f8314c214dc586071a1862903e8a81594805b5241701b00b06a0cc6894019e271b383a6b41c9ac05000e0a469808af6009340237280a0e68ae554102360474f00f5d20464dc091cd04553c09a300214d8051cc0165300262d00c4cc01dc901551a096278344b405c9b0002722bc9780f26a048988102660456190558a4190006c0721209d90257e241651095a04316910d5b83e96610a000e1c339040743fc5100100a1640181c6501b59182e4b405c03829af60089b0002722bc9780f26a048988102660449d902000e1d30008196288020cd14632c250001a4338683300940106584a19a2899888465e20c000d24ce9a4670d00122101e25c082e24448040031402a80910800c0e28e10ccc025324070c8c17036016328020350583449f8cf27c3349eb61060d583880705234c0457b004a6004c5a0189a011b94050b04822000d80e4242cc214b288480026e96c339cc2080e87e8b100c4041d8ff07440c290fd060d9819b600580d00583b162414570371d071c659c90fe72c3f1c50fb0706242e19b0c06742819241c358390900012da8c4cea6536a9f4de9e5559cd15c018819382024dc7f9361fa4d48386b000710e51c838c4101d8b11f00e81b37215d6b41a8004f2aace690515c0d88200639833c818771fa1d8808751fe1d21d8f76ce3d1b18ef6c23b81b00b06a301558b753e2d54d8b35322c41d93c74a401cc8fe72a239c988d5182bc3600db5a0d48386b0721216e0fa5a04316610a594426ef8e94001b0003872722bc1b1cc01c410031cb186724611c71827146010309e404270ff09a3f42641c1ced50735ad06a73c4d9070d60014683a06a300071cb1a4724689c71a0714679cf136000e643a19e1b0ff9333fa4c8fd9313f24c0fb92f2704d101903bbe3a6d68350008003611ab5a0d4001cf136466d683500041c35918b5a0d4000390900009a8122664e49889b25e1adc30050d800c3488f0ce0322f0d98b635cfe06c3f6354fc8d43ee34cff89126e00900920272122bd0352764095f8900d64056790b594425019030016b41a8002660449889b25e1adc30050d800c338210d22309a92d8c236e2b0d52721209b802af40d4fb8d33f23509d90257e240359015a043163907bbe3a4005ad3f6354001310204bc35b8600a1b0018670421a4459352584cc954611b51486a1390904dc0157a06a7dc6993b204afc4806b202b40862c320b77c74800b5a7e46a00570e03c3600325c0003380c0d22289a92b2664a4989288b635a280d32721209b802af40d55f8900d64049d90259442560904bbe3a4005ad3ee34c8a4be1f40016e0fa2272f87d0005ae438894be1f40016910d2232f87d0005a0430884be1f40016790b21f2f87d00059842886cbe1f4001651092172f87d000592420854be1f4001639072112f87d00058a41883cbe1f40016190520b2f87d000582410484be1f40015f89023d77c7480040640c8eddf1d20009d90223977c748000d64048addf1d20025f0fa2052e880a5a0152f48180622ca3074cbf1215e81a83822eaf87d5ac23e1a88dcb32092d4834b72132e4864c121c002ef8e9,
0x120eb0c82ac1208001c303702a12c6600466811c6584932e2e4cc8bc65a10df98dd7f6388020014d62d001840012211cb8fc19e0f62f0804ca151318225383c9c886371e18a160ca8b015e2b03f3940394b05e528174e492738e498e29256bc1cdae0512000187f84d206084e684c1fa1141b00b06a030688461a60200380a4d8051340234cc01ebd8024b604c9b0002661f09887b26a1e897879730059ca0287240549c80d0da014828360760956790b4001b16490858e41ce789bb5a0d48386b0721209d9025a04316610a594426ef8e957e240003860ce030020cb0da33417b290b2c9c192610a697c18b8d0c2e2c300040031502b45207c00c20009108a482e2900b633c4e35a0e4d602826600ee480aa68046e501426c028e600b0d30115ec012c520cb0c82a000d8b40862cc214b288480020819c9b8061a00dce60ff09a038e589a392264e389838a25ce789bb5a0d40003a39840c108062020ec7f83a2061487e8306cc0cdb002c5300262d00c53c09a3002120e1ad0006c5a043165109000410338350180106682f1960e19383264a104020010061000488419e0f53184e4be1352e84c4cc01dc90154d008dca0284d8051cc01600e028698081a211abd8025a04316610a5944240006726e968e68370980fd4a0ec8ae18a120c771c0890006c58e41c0006726e7341ba6309c0f9480eb8a6182100c67140c50006c5864140006726e7341ba5f09a1562888951c3a9c403c83c3150006c5824100006726e7341ba5d0980a8c986632a2f4660047f838c658a41a6020cd82d0015e9368d019c014cc19666811c008030880142180904ecd43832c142c8c158ce08a9942a2610a6e4431b8d0c31602bc540aca582f2920b8d785535a15299803b9202a9a011b940509b00a39802c01c050d30103442357b004b24842c520c800362d0218b30852ca212000339374b40dc7e84512c6601500904e65c4a99512864c49b2313a66c168004b55e8688460083344f0cb092ca42cb2d08601000803080024420004ce9a5368061a4981320ce1a0114020cd09632c37334088cb8410004ce9b4690ce1a000c200010061100284201209d9a8706540e59182b00e0280025a4da9886783d00c40c3b8fd0ec4043a8ff0e8d9c7ab631e0d8443a9e04ca686c29801318010c5c1f7168060660061a44444e04aa302d06d00ad541e90506c41c35a000d8b40862cc214b288486b202afc4800070c0ec1280620613c8084e1fe1347e84c20e1ac001046aa0f409a5a1504d8003540b44d40d9330344c40c92f030a3412b97040e3c0fb8b03ce240ec4f1101a00186707a0e81b1cc01c72c351c90d271c341c50ce4e40686d00a4ec812000d8b3c85ac720eb0c82ac1208afc4806b2036b41a9cf13777c7480070c4141b0074ce2ac9b0006c221c9987c2621ed4c00926a1e89787973005a2d00c7240541d036398038e586a3921a4e386838a19c9d9024001b16810c594426d683539e26c0013820a19c1e80e3961a8e486938e1a0e286720820ce68ae5541013c03d4dc0914f0264d80514c0094cc01d468258d811dd20467341163002173005a2d00c724056278340cc00c3693a4b405c9b0002722bc348f926a048998112620409780f39e26ed68354001b16e0fa5a44356810c5944255f8900d64049d9020007f9c383400c40c2790109c3fc268fd098d502d03a106a3412c4f06841c35a000d8afc4800070e19c8208301c72c4d1c913271c4c1c512e408031011063fc510fd162734572aa0811b023a7807ae902326e048e6822a9e04d18010a6c028e600b2980131680626600ee480aa8d04b13c1a25a02e4d80013915e4bc079350244c40813302273c4ddad06a41c3593b204800362bf120b2884ad0218b4886adc1f4001c38672080e84180101220c028420060719706f6540e59182b19c28d318224ca151c786272218e2b03f8b015d4a05d52c1781b00b,
0x40080700e0240300500000c010000003813380a65c000000050000712d00264600c000030041bc67000000cb80002b19c00000323006000688030003380002a332258cb89532a250c9893336026bd803012018000d1006010668371960b99101c004004028e16601293480000e01c048064b400869808000338680001644d80039500a001348001604d8003930140013380a11cb308506c00a001ca80511ab288486c00a001c980a05b5ec018003360240457b006000698080535ec0180000e01c9d86c00a4d800000012018971fe01577c749360000003600502ee18011360000012d0021227f805000af600c0013b2044cc031390124d40392f0064c40280026c0001a386004000ff00a15ee1801000272024093860040009a807022e1801000266018083860040009880501ee180100025e00c1090200c734661010763fc1d42e1e6d9819a9e04d1807eb990289b42200200201419335096c98178cc00832c03809102cac140cf04e3f4118340160dc0a8d108c34c0400701498c1125f0635ec0125b0264d8001350364cc0d1310324bc0c397040e3c0fb8b03ce240e86800619c0603b04a4141b13901a1b4029070d6800362d02180e42413b204b3c85ac720eb0c82ac12081ac80ddf1d2afc4800070c008921c601c3f8031c90fe40456c301ecda02faa00b0734641cb0fc7143e9030a518832c281dad801639b048a6004a6f10b16832002002e4c0380508299c0b33714ac901c10506c9741e00701496c098340160dc0a83b04a3f411809102cac142630444d800131032e2c0f12f030e240e935036e5c1013901a4cc0d38f03e1a0018670181b402dad06a73c4d9070d6800362d221ab2884ac720eafc4806b2024ec815df1d2b3c85ac1208b0c82839090001c30cb00e010668a019627c698081a211abd8024b604c9b000262065c581e25e061c481d26a06dcb8202720349981a71e07c340030ce0303680519e09c9d90258e41d5f8900d64050006cbbe3a56790b58241161905000e199582817f00c72998054008009972460142100904e65491193242ce853b2a072c8c15a630449cc5b39f1fe01c0525b02666c16d7b0044d800131032e2c0f12f030e240e935036e5c1013901a4cc0d38f03e1a0018670181b40293b204b1c83abf1201ac80a000d977c74acf216b04822c320ab5c8700070c33c138010062140284201209d9b8a66540e59182b19c01066823196059370244cc01dcd065724192318588b60255085f5320b1b48786c20c13182200e028698081a211abd8024b604c9b000262065c581e25e061c481d26a06dcb8202720349981a71e07c340030ce0303680506802c1b8150760956910d5944250006c0721209d90258e41d5f8900d6406ef8e959e42d60904586414003861fa08c1519717c6645dbfe1c8fd86f80200265449005064024139930ccc9817b2306e97c1880701496c0999b05b5ec0126600ee483245b012a64163610609b81239a0cb18c2c2a10beda43c0340160dc0a83b04a4d800131032e2c0f12f030e240e935036e5c1013901a4cc0d38f03e1a0018670181b40293b204b1c83abf1201ac80a000d977c74acf216b04822c320ab4886839090b288480070c3f46682300200c4100508202413b2f0dcc901c32305c9741e00701496c099360004c40cb8b03c4bc0c38903a4d40db970404e406933034e3c0f86800619c0606d00a4ec812c720eafc4806b202800365df1d2b3c85ac1208b0c8280070c99c6581600c40c561010a23fc280fd0e2d9478b5d0bad642db5710c4141b28f0ab1444529107d14c45a9507f15c4629d10117c4786800619c0606d00a41c35a000d8b3c85abf1201ac80ac7]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 4 ≤ t :=
  size_of_unsat2 4 3 f_3 (List.range 16) (by decide) unsat_3

def F_5 : List (List Nat) := enc2 4 2 (rowFun 4 f_5) (List.range 16)

def c_Kw_5 : List Nat := [
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000630000000006201a0100000000000000061000000000000000003005f0bc1742e0000b61682c8000b015c00056000000000000000000000000000000000000000000000aa150298520a21400000009e1382684c0000002584a0001240000000000000000000000000000000000000000000000000000000000000001200000000011c0000000000000000000118000000001142200008600021000082000000000001000003f07c0001e80c0780ec1d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039070000000000000dc1b000000000000000000000000000000000000000000000000000001a834000000000000000000000b014000000000000cc1900000000000000000000000000000000000000000000031060000000000000000000005e0b8000000000000182d00000000000000000000000000001600005600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052000000000000001400000000000000000000000000000000000000000000027000000000260000940000000000000024000000000000000000000000000000000000000118000000000000000000011000000000000000000000002104007c0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000038000000000000000d8000000000000000000000000000000000000000000001a0000000001900006000000000000000170000000000000000000000000000000000000000b000000000000000000000a8000000000480800e01800014026048088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000281000403c0080e]

noncomputable def c_K_5 : List Nat := unpack 11 c_Kw_5

def c_P_5 : List Nat := [
0x4000390040dc1d0350020cc018000000d4f984250400400035002024f60404fa00c0003300606864001000a08008181900040027d0060046683b19600c6280518601063806000320008000660dc1a83150a06d3d01606e0e81c8023e810cf583f00031c030000660241a82f4fa05d3b01506e0e81c8023d8100f383e000314028000660cc1a82d4fe0653a01406e0e81c8023dc104f283d00030c020023c602d398040000e4010011920206380718a0186180519600c6683b0009cc0200d0060a80282b3a2070048625220e41c05f00e0293000c5e00110002c8460a4ad00300032c0180e13204c4b81212a044498101360300026001803c9482024e07c9281e24607495821000bc0020042b2178ab85d2aa170a985b194180ae83c8460a5f98030005680184d7e600c0012b042131f980300026c0604b7e600c000070140046480818e1846280c18600d390020700001a8360660298902761a094ac0042ae08caa8222a6084ad85419614c6683b3c602c1b83a3e6108f60402ba0f0003f30060046380718a030618034e40081c0000660e01a8321921698a82861408ca98212aa0886683b3c602c1b83a3e810cf583f8460a4000ca2ae08c008c500c30c01a720040e0000330140d4180c90b231c2bb0d048c18111530423341d9e30160dc1d1ec08079c1f4230520006515504400939805070000610010660d01a82e1921606385618a15587826608084f180b06e0e86683b3dc104f283d8460a4000ca2a60842436c0580010002c08edb0160003e810c2336c058000f984208adb0160003dc10421b6c058000f6040082db0160003d60fc1fb6c058000f383e07adb0160003ca0f405b6c058000f180b0a308c148002ba0f0284230520006683b09f08c1480006e0e824c23052001b602c076da81d1b2052db405806094788163f20a40d827363078d941f367080da42136f08800211829]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW_sound F_5 c_K_5 11 c_P_5 (by decide +kernel)

theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 3 ≤ t :=
  size_of_unsat2 4 2 f_5 (List.range 16) (by decide) unsat_5

def F_6 : List (List Nat) := enc2 4 2 (rowFun 4 f_6) (List.range 16)

def c_Kw_6 : List Nat := [
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000860000000000010a064000000000004208300000000000000000410811001fc3f07d0f81ec3d0000f21e000077000000000000000003b0750e81cc390710e00003786e0da1b03586a0d21a0000000ce19832864000000318620001840000000000000000000000000000000000000000000000000000000000000000000000000000000060000000000000000000000000017c000000001782e8000b80002d8000b416400000000160000570ac0002a8180a814c2900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2140000000000000000000000000000000000278000000002704d0000000004c0000000001702c000000000000540a0000000000000000000025800000000000000000000001302400000000000000000000940440000000000002049000120000000000000000000000023800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046000000000000000000001008a00000000000110218000000000000000000000042000000000000000000004100000000000000000000000000000000000000007840000000000000000fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e00000000000000000000000000000003d0000000003c0000001d83a0000e4000000700000003700000000036000000000000000001a8000000001a000000000000000000001980006400000000000000000310600bc1700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b40002c0000000002b0000000000000000000000000000150000000000000000000000000000000000290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800000000000000000000000000000000004e0000002600000000025000090000000000000000e00000000000000000000000000000000000000006800000000000000000000600000008c1100b01402400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021000000000200000000001f000000000000000780e80000000000000000000000000000000e01b0100680380600400c00805]

noncomputable def c_K_6 : List Nat := unpack 11 c_Kw_6

def c_P_6 : List Nat := [
0x100801c0500900000c008050040000003e48601cd900100000c008465e0040e88020000140108507000065003000024000224e4004650030006c80082819400d48802000744010084e4004000ca006145000480700000029100400cf181707000000272002018ad8812b2200ab87f2aa1f8a987d194000ae8548460fc000380000084a81f1260812604449c1140100400a10c4b8711321d16d02a24c0149281124604c9480f012038df03c3780e8dd8373720d4db8343660c58704e61812d858146121298381260611c1a0000660553f8264fa090640012b42086180b18a0306380d1360580380a7e60249581848601cf705a3d8164f58583d215cf38563c605c1b85219a14c00038194000010930da264390970de2543709b02cfcc0480001048c0980212a0744981c12e079248414961084c8750080100180f5ba0b04d8167e60240380a0006e0dd1bd0104a40780213206c4b81a12a01c498191360580024300e0084a80712620d2100e0100100180f00a1004c87312e1c16e82b5ac0a44d81600e029f98090006c8db1bd244494088052520c09382f24a0b89182d256060002f00200001984f06a04d418274f40341b8523e416cf58580000e06380d0000cc0a8350229f411a760180dc291ec0b279c2b000070314060000661301a8104fe0953a00b06e148f705a3ca1540003818602c32bf3012000958180c8fcc0480013605831bf30120000380a00231c068c501830c05a7b0269dc08a750203243e0340000e401a730100cc0b30d072560031570305541995306456c360cb0d6334299eb0b079c2b1e50ab08c1f8370a478c0b9ec0b25742a0007e6024008c904231c050c501230c040cd0a6000652730100046380a18a210618184e400c1c0000661401a8141921ed8983d6140d8a98322aa0cc668533c605c1b8523e416cf58588460fc000ca2ae060008c501230c0c2720060e00003302c0d4090c90f431c3c30d070c1819953064334299e302e0dc291ec0b279c2b42307e0006515506600d39808070000610010661341a8491921e46387718a1d98783b6080c8f181706e148668533dc168f28558460fc000ca2a60c83036c090001000480bedb0240003e416c2f36c090000f705a0b8db0240003d81642d36c090000f58580b0db0240003d215c2bb6c090000f38560aadb0240003ca1540bb6c090000f18170d308c1f8002ba1503442307e000668530cf08c1f80006e14830c2307e001b60480a6da8291b207edb40b8060c4788243f20d40d8333630a8d942b3670b2da42db6f0ba0021183f]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_6 : ¬ FormulaSat F_6 :=
  checkW_sound F_6 c_K_6 11 c_P_6 (by decide +kernel)

theorem lower_6 : ∀ t : ℕ, HasCircuitSize 4 f_6 t → 3 ≤ t :=
  size_of_unsat2 4 2 f_6 (List.range 16) (by decide) unsat_6

def F_9 : List (List Nat) := enc2 4 4 (rowFun 4 f_9) (List.range 16)

def c_Kw_9 : List Nat := [
0x1000b60002d7000000002d60000000000000000000000000000000000000002200000000000000000000000000000016a80000000000000000000000000001a0002d4000000000005a6b480000006e00168800000b4167ace59a0004800000000000000402000000000000001480000000166200596b29648000ee0000000000000000000000000000cb000000000000000000000000000053000590000000000007fc0000000040800000000000000000000000000011eb1c00000000000000003fc0000010158c00000000000000000003fa00052995200b14fe00000000000000000000651fb588500ca13f27c000000000000000000000000000000000000000000000000000011cb0cfd00027a7e5612c10000000000058000000000000000c98c957e2915f1f857a7dc0000027800033abc3ec7d4000001feaecc90003e8000000000007cc162ba190198002b95700002b2b7322000002b6000000000a30000000000056a000000001447c80000032063d5a2b30003f8000fd000000002b25620003b00031c0000000031a0000008d000ac000000000abcf8800276001570003e07bcf71ed000ab5562ab554aa554000000a9c000000000000000054c00000000000000639ec274a940000000000000000000000000000004e4001eb0007a8002a41420005018c000000f48001180000000000000014055000000000000ea000001e83cea8c000fc000001510000000007daa1000000000000004e0000005407994f8001f4a78000003ca0000009f53aa70000000000007c98b3c8a6d4d299000a614ba9652a00000000000000000000000000000013ca5000000000000000000000000013752678c0018a26c6254900026a00000000000150c4291000000f12903c20000000051e001470003c03e146a8c000000001df000001458002680000028a0000009980013a3187b987000618002890a6000c2800000000000000000000028800000000000000000000000000014380000000000000000000000000560001b286000000000000000000000050a00000000000000000005080000000c50622c000000006100018300077805a8206a000c1181000000001320380007b0000a4000000000003d40013100c77421930502a013f8000000000900008400000000000000000004fc0740004100000000000000000001800a200062800000140000000000013e81900013c00000000000000000005fc0b0001e89f00000009c000000002fc0c00002f4f60000000009a0013d27925e0847997d25c4b49612b0007700012a4f00000000000000000000000000002770000000000000000000000000000000000000004e2760e81cc000000000000000000000000000000000000003b64a4001da000130002750004a0790f111412c00000000000ec97c0e49d000000000760000c40e209c618f01de0000000018449c000c10ca9cc00000000499392714e09bc92800000000921234dc48936a6c0000000017b4d600000070180000000002f45e4000000c89a8000000002fcbc0000000004d8003ae759348be1dc2f4908ed0005dc002684ce99932800000000000000007540000000000000264000000000002ec0d131a62000000000004c2000000003a898000175000224001d300097c2506f4bc0000025d3a400000000000744000404b896d2d0000000000002607e74000000000964318000dc000002584ae480001cf000000000004ac2f0440000007392a80010e9500000039a730001cb04a000002534a49452824f49c934e51c93900000024c000000000004960000000049421924a4800000123800000000e397438c0f8001c523e0f48f00038870c00246000708b991d1d8000001722e2470000002e09145d8004883ad219c1000000000ea174908002411729011f80047c0008da3d478268b78b838007c0801102a04c0200a03003c02808,
0x1000001b391a0000000000000000000000000d98000000000000000000000000000000000000000000000016c0000000000000000000000000d9400364000000000006c6000000006c4001b08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002396c08e00000000000000000000000000000000000000000000000000000001af9190000000000000000000000000d7800000000000000000000000000010a0000000000000000000000000df8000000011b8000008d8000000005adaea356b83a0df000000460b51bd2d245c73800468398de1bb3748cc0000000000000000000001191b92d0d6cb383c000000000000000000000005c8c51835a6b2d61ab800132000000000008bc00000000000003566aad50003536a4001a880000000000000000000001b816ed41a7b4e69a260b31161ca390db9b645c8b4dab4c6968b115a2a00000000000000000b29b4366590d90e31c42d8709b12c66c0421af1c000000000000000d722945089cd69622c237c6f049694581a4862690091131ac0da0504195f68e4540db4668ad1000000686d09a0b400000019f809002008000000d8038018070008942433e000cf4000000000019e0000000000000067600000000000ce80000000000000000672000000000000019c00000000000000000cdc00000000000003360000000000066acd000000000ccd9900000000000000662000000000000019800000000197b2e00000000000000cb400000000cb19580000000195224652ca193b262bc000003250000000015d1ba0000000000000000000648c8c000000000000000000000191000000000000dc1b62d400000000000003210000000000000057000000228000000001042d0ad8000002cc00000000184408002b4000000da040564000001000000006b0000000006012e0000000000044c2f91200000000320000000d58b22b000000000354000000d903488c00000000c7c0000022211d8f000000000ab8000003600f15600000000155000000aa0233520000000002ec74000b1066888000002a600000000638c6d8d152632c60000000000000000000000000000000000000000000000000062e000000d7044258000000000000000000000000316000c54000004420018a0000bc1746b0000002c0001510001a823000626000000d512a6a0001a7128000000930002bd1003b05a001890006221fc190d4000000003100000010f85c1a6001878002200000015029e5380014d0000000000015c0e8d300061c000000000001f83e94c00043c000000000005687c296c34d2a1e158c300014a6160018505b612c200000043ac1cd23060000000000060a00000000000c1000000000c0c00000000000000000000010e0d208a86c00000000000000000000000000060486800000292000000004324390c0000002ac00301600344680005fe0000007b42e0000000019e000000aa000bf80003921a00000000000338150cd5fa000002fc0000017d8382180000000042cbe97ca155f068c00000000000000004281e885af75ec000d10005ea520851a1000000001a000084ca383133e0000000001a1e4a3109000000000cc424bd17980033c000ce800000bc800000000000000000000017880000000000000000000002f0422000001452106700000000000000000000000000005de51177107336bb4000005d81688321000083ca1aeb0008382ca0d334ba800142000000000000d2ba4000005d0b9d730585ca001062e400082c54ae3414825712e1000001700a85be00000208124b796e941332000002dc5b60000000000024503800000b68cc00000065c82800000001032055b2000cb204000000000000ae80c3c00000000053904000000818004040000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da40000047600000000000000000000008e800000000000000000000000000000000000000000000000002dc5b47480000000000000000000000006d000000000000000000000000000000000000000000]

noncomputable def c_K_9 : List Nat := unpack 11 c_Kw_9

def c_P_9 : List Nat := [
0x18fa5de471da622815912ed82846a1383d0de57c000706f2e28bb9070128140820f45083513a0b44c84c06800e3c84086a0c358838080090ac834b0a0b2c104c4ca1301a0038f21061c42cdc009216724849c820e71e1899c00401c0294265a4a590927932c6a469500d80383585a21a6b63d9b801259e941892ec048ba9ef71260a6095a2e67b8b89ed2de70dc28f497a1fcbc9b74f24fd3b9934ea4f93993db3a7b1ca98599a575c313197c565bf17f96c6a5bd17e964559bc17d9605503896a1480b40380621e00a9a2944260343795f2f6b35591bff76c2dd6b2875eca5d9b2b776cbde431c770cb9de3300006bdbbf1e42259c0706d2a01ac2d48c1e11ec7686f2be001bb8707105d4f780e0da2b83585a91030a3d8bc0de57c003770e0e10b99ee01c1b45706b0b522077c7b2401bcaf8006ee1c1c21713da038368ae0d616a440ee8f63b03795f000ddc383842de70c0f27d36e9ec5b27f59de1c8a0000e09c93a2764f05e4db8092162648496e20e2de0907721a6b40200701259c018a661c2f40380621e00a8b89c0006bf8f2118f65dcdc00e0d6698368ae9165ee440c363e8318e2e884470e109c1218024839672126e085a310e25a9c28f497a1fdc313197c5645202d4164ca8ca8941a4ce8da8a41e3de8f9df0de57dddb2f5646ffddb0b770cb8001af21c844bb8092ce024869c320e59c849b82168c611a0c01001c018a6a2e2710801041ea5d06a96416a540299da68a519692963c5ed8b1226245e18817761c2f4bb0122f2c9d0980d21e00803806e3eb453c9ef4ee7b93a9ed4e67b0ba8ed2e62f0b89202de3b24cb1991469a4114c8fc43a3e1a4afcc263d05a0d403836b1b2f6b343795f000ddc383796f6dfdc3b94b3a7b00490b1d441cb390937106d0380800e00c5310d45145c6280700c43c01000e3cc3d8b80441483107a970124245c1072cf05d6c80800e00c5310d44e42cb0d171ec01c0310f0040038f30f6260110520d52c8160a11a01001c8300900629886a26216580848dda2e6180380621e0080071e61ec440220b52a04108a9741ea5906a95416a5000212a68a500f27d36e9ec5b2733d89d4f6a773dc9e4f7a7f59de1c8a0000e15fcbcb2736e9f00f1780249ec36177027e1c8a27f59c5ed668000e05b8b81722e89c93a2764f1c7d689bf5628c157a2f55ad6555b58552d5d53b5635cd695ab27f76c2fc3914000ac8dfb41f0e4500027f59cd03c39140005ed66b3ff0e4500006f2be050d492d34e5a0d291634639a5701614805c508d913e17ee1200b827fd561bf556b3954acd54eb4557b4735608d58b4835a1878f01a566d24d795fea4450d8b2675688c51b25776cbddc32e56ac9c00787228050d392c34a458d18e695c0585201713e180508d8352d56e2aceb747f8d795f35a184d5823e3c06ba911454eb4554acd362c99d5a23146c95de330766cafddb0b001e1d55ace028694959a31cd2b80b0a402e27c300a11ae6a5aa1a76a571566db63fa6bcaf9ad0c26ac11f1e035d488a2a75a26c5933ab44628d92bbc660ebd94fbb616003c3aa959a05a5792a14805cd101413e20450953352d4cd3b5134ad42e3ad1b687f0d795f35a184d5823e3c06ba911475688c51b25362c99df33175aca3ddb0b001e1d53ad16798a18e000790c719de28638001e33356758a18e000788cd19ce28638001e1b336718a18e000780cc99be28638001df33166d8a18e000778cc19ae28638001ddb2f6678a18e000770cb998e28638001dbb2d6618a18e00076acb197e28638001d9b2b65b8a18e000762ca996628638001d7b296558a18e00075aca111e28638001d5a2368beed8580056ac9da27bb616000d8b26687eed85800146c959efbb6160031431c64d88992b0e4058959380608ed083c627651c780d03a0d6dd985e29447d488a06e67cea98e78668c289a161b65387595e1f65d8859962b668003ddb0b,
0x100e018bb0122f24c78fad14e67d8b784b4ee7d53a9f42e6224b884a4f2194388932ea09ac905d91c172c8069918116c603a9100b13facef0e450bdacd000d2dadb4d69ee15c4b8b6fce39c03820d68080820d3c082d46a1113a83c7bd234154856fd2f28947ca0000424c5993318634014f7843b962d1c709598c0aacb08d6b41101c00406e33e2f0338b21249f1b72827b5a39ec92426d93144a5c2750801041e4d63f179a508398910441a379058dd84a0f20b0b84260341d801ea6069aa00a980201ab00b9842cd900f1918115c4036b88181591bf786ccdde33077ccc40071e35a1ac1e1422ee9f5a235113e014041093dc51ea70f90700112300f06e431228e2486385208b547e3822a83f07600524808001d481e351626d18a09ed11d6dcaab7a2972c80ad820eaac8dfbaf652000d686b4fa27e3fb473d80101ca1606e4322b1d18aa0fc0003a078d45a91413860101b8cf072bde2c84989c47c0003a078d55a513f38200c9e886276092259098920c01c00406e6a41d80128a00000752078509a23556aed18a013e36e00c9d88827a1ba2d10d8b033c00144284d55ab94027c0dcd4982286948a2800ea606b8f84700e8080030e88e698038054060242b41423504c5b80000cc398800220e6900490d3824241e10b2e641c1ec205c90902c4260b20008731d642c8c019930065053393f4cc4f53293b4c8000a21428c8614019414a24fd2813d49e4ed2700028850a2398201c1aca68713752089086f2be002c3a766fc1b0b997f01c1aca58713731f83186f2be0013a5836f41b0b897e01c1aca50714651f04d06f2be001395816f01b0b797d0581a8074890e01c47286f2be0013d31c70a1b0bb97b00e00d6d8055b80000341a0114798b9780064ec4213d6ba50cb194116a4fcb1145001d4c0d000e3c42508a464825dc07a47558915552435529055423f54e0012432dad05a80490d38842cb910923909482c210d00008731d642418049671eac78bdcbf2b1228d35c211eeed97ab237e000bb86b35627dc394c188c58914b7445208a65ba14aecd95ab237e000bb86b35627dbf9221e6c48bc4b32ab1f8875b611cebd94ab237e000bb86b35627dbd95905cc40bbcb13511f0d25b4200eb5942b237e000bb86b35627dbc95036e9e5a7a7769c9d5a6a73699e1c8a0000e05e498ad1e3c2b8ba9ef2e67b8b89ed2de70d3c93f4ee64d3a93e4e64f6ce9ec72a615c498270c4c5c28f46fc5fdbd17e6f05f43896a99a5766095a97c5665e87f96c6a659156960551bb2781480b5e431c778cc1ddb2f770cb9d9b2b75eca5d6b28f76c2d591bf0012bcd78ae01c1ad8706d2a121538c8c24ec6570b2041e020d620e020834b0a0b2c10948f41c2de4280490915c41d0290d418844b3a1301a43c0137c4f92d18f3804fb2e18fb8b50730cad9760245d4f7b89305304ad1733dc5c4f696f386e147a4bd0fe5e4dba7927e9dcc9a7527c9cc9ed9d3d8e54c2ccd2bae1898cbe2b2df8bfcb6352de8bf4b22acde0becb02a81c4b50a405a1bcaf97b59aac8dffbb616eb5943af652ecd95bbb65ef218e3b865cef1983be662ed5963b1654000d7b77e3c2b80706b61a1b4a84814d523093b155b4c810780815d0941e4181d21bcaf8006ee1c1beb7f708e20bbf1e4204245729700a1dd8b12261c2f64114c8f41683500e0da2ba440c363889a92187a2e3150701041a378038064260360996e840471058dd0de57c003770e0dfdc2177e3c8408480815ca5c0287762c489870bd9045323d05a0d4038368ae91030d8e226a4861e8b8c541c04106a2741612004a058403ae098b700e0190980d0de57c003770e0de5bdb7f708e28bbf1e42041d02a9600a1dd8917861c2f63f10e8f41683500e0da2ba440c363889a92290a2e3d8038060de57c003770e0dedc2177e3d04a1080841483513807006b9402ae600001a10808a4ac711300e0d669036b13,
0x149828190a0363809d8a93748c03d2189f48262d22854aa242aae0d0ab00e01b0046228e81c83047e37e260878900909d00327a925910a3b24175c5067b8c44e6180b27e705ab9874920238f86c68a0be5882268e0565981d6920625a8466961425b81928270c1e80c88e608a28006a606e5f81f076007a98615646fddf331776cbdd9b2b762ca9d7b2975aca0001ad0d69eda10a16a2c98a13554063ac831678421a00411a00664c87802001c7993323620c518eb21406024848e920e468858858322420aa0385641c0200721a6b40380621e0080071e64cc418a0020104680203719e0e484c590dd12843000074d181e35527a92407a4713c90c4fa413169142a54d33d570685580708fc6f8360084e8018390604f4e503b00251400249010003a93446a25081e1406aa4f988c4947419ee31137161766180bb26321ab9876a88bda981b68e055a58506a0015a282f6864b8d6014352144d58c434e13cd284d3461325e06a97e07e5b8199660765882295e0c85001735e0b44f85fea6895591bf77ccc4d8b26770cb9ddb2f766cadd7b2975aca1d5a23146c97ddb0b000c5c35dc04fa29118836b882c9c486998202ac893b5646fdde3300001ad3e8a135ad51178a6e3e578049bd624735881cc642749919d363a741871a628460a251a18b68662419f8b285e2a8ce88c0301e22f28a00000752684d11a8b4a68cd49abb5530e0410798741aa4905a91a4ab9e95aeca52508020a64228c4038064260340030f638c8990311627c78040a602083c62a0d52d4585320b52a0080380700c84c0680061ec4589f1e010840020a600e014a100314d4a0c4d1713800187b2000c02108a3101e91cb224536690cd92412c68fcd894236e4fce09413860ec00a49010003a93446a2d29a33526aed541e22f0245e4989710c85bc921750e61c48797724721c18c850b724c10c8329c5ed6680062edf9c73807045c836a0c418844d6800e3c020869ad1bc830081080128444e90d4934bca242b20e43c0121301a83c7bd1f28042c7541b3300038f00800a4190531664c8a40a1a330669cc09a53006a497cc2167300404bc12c6ad1709e02e6b44c1af45e6c5933be662ef1983b865deed858a364a000502af1488a0184480480e00203d0184e80183735311cc11411d04f4b593f23250d1d03b00251400000ea4d09a23556ae5e13e16f3fc7ed8717c55c5a4d501435a081a18ff5607f4d78ae34e5a0d49bc34a458d18e695c058d8b2675688c0027c2f0aa9565b2550a98529fd047c780d1aa029d48b31ad22e6bc574ae02c6c5933ab4460013e17814a688d21a834cac0fe823e3c068d5014ea4598d78ae34e5a0d69173526f0d291634639a5701614805d539fc13e205549fdb6ab16e3867b6eb1958ac76f2c31c585c6f6439a52225567fa3fa6991e12ec0aae14289ec22b14e807939a29362c99d5a23146c95df3315646fd3facef0e4500027c4ec9e0bc070b74ab0b7a7a0d67f00706b34a1b43db7d202de4805b92216d4a9c7c1352005f86f2beac8dfbb1654eb5940000e05bec28a144e0793aa2b4e68a93facef0e4500027c4ec9e13d0702e28986fa3e01e0f50aa476c6915b12436c2905b044f39c4e801a7403c5047413d2d64fc8c9434749cd14945000924047530d60ed7c9792629fd67787228001a527c4ec9e13d0700d65bd110122ea9b4b8a6c2de9acbdacd0005c8bb17890683c0f2756969cda527f59de1c8a0004f89d93c27a2e67240b89f4442943fcb60a12f0980a364aecd95bb865c00050351b76d2cd69c80124352610b392424e410738e0008743038e2853e01eb0e53d3d8970d8039398e34ea3913b9154f25953facef0e4503795f000d2dbf06a2ee1c1029c020c59e0d09101001c029ef6363058c92564e26d8b92390e34e428d29262564194db14156c40a2b2c236c30a100664d3e01e6444a1900f16381c13d89742603487802,
0x14827909e886ab61eaab8cd8a60a6a8a1389a1e6a7947896424a09c30700101d80128a00124808001d49a334869cd441b3520786e48d0030b00242b42523d04c4c800e3cc9987310628c848599d0245c43216f24921c69c851a45ccda06a01ce04655bd354e0c3b5bf2256215a58a56a5d4da97722a5ed66f872281bcafab237eedd96bb5658000bc0a10d89dc3819c01242cb91071d60008710c211080c90070066700299d86071c87802a68a510980de3e11c00006010cb08309391030c380972ec048b996d2e25b0b78e82ea8e53e992b2628cbc8b64f46e58e027ab02a5c78437080a1a8005b962d2e005f9782584f01714207e6302a97c06dad0446a8c01a92168bc5d62c25e8ac7462a83fea606b8f84700e4185295b6ac02fc39142f6b35591bf786ccddc32e146c95ddb2f77ccc40032235b30c1ca472822d80f2751c89cc719760249e49e2773f05d439d971ad24c109732da5c4b616f1d01b1271792621c4dd27d373d4c0d71f08e01c8338806d7103027f59de1c8a17b59aac8dfbbc66000191357282d55ad89f6a2e393d1b90245d4781732da5c4b616f1d12346a9794665dc7297b59a003a91417129e93e071374048bca742e66e8b89b92ea6ee468d52de8c8bb8e50e09393b9f74f2194368d64eab0539ac0b2464ac61f2b2c235c4036b88180bdacd5646fdde330000c89abb556b627da8b8e4f49f4dc8122ee4a0b784b2e6224b884a2ea09a4705c9181164402c0d4038bc9317080a2e005f7100dae206071419ee30812f6b343795f5646fddf331778cc1dc32e000c884f86c0e093807a451c490c70a4116a8fc701400064f4e514500092404753035c7c2380720c001911ad9864e89f1420780e5231ca1ad6584686c01c1ac2e27c03c1c472c8f2509e4b2a7722a9d4722731c65d81da7b49ce3c21b8711f72c5a5c32b1318154be036d6868b520f4d150934328b5889cd5a1175354dd4b3c691007a4313f570553830ece50813925aee2833b540156fc88dd02b973991dc61033004009e02e2840ecba0232c80ab4e052d1884a411068fcd74590dd1481f44a10d124e5249010abc4c0a52b66ac4535601711cc1145001d4c0d71f08e01c8306f2be9fd67787228ac8dfbc3666eed97bb765af218e3c666aef998bbc66028d92baf653eed858006446b6619420780e52313d39401c0199c00a674048e765a4a4bb0122e69da4c9522e26e64bb170e0938baa4c2de7f83585d4fa6493cabd4eaaf2c98a32f22dba981a86071c87802a68a510980de3e11c039062f6b37c3914000c89abb55716e4dcab82684d11c338e4f6938091710c85cc3948706324c1097712e1b00717916c5ed66f872281bcaf800704e393d86a2dc5d03824e1069000793c00691c9c2433d48fcf49434be4fcba13b1109142a03d19c5041fd5e43116886d580711508614500092404000ea4c89a8b5706e8c00a1ab1146a4289a709e694269a309930889cbf03f2dc0ccb303b2c4110a002e6bc1689f1026c5933be662eed97bb3656ebd94bad65028d92fbb616ac8df800645718d60a43fa050d5834352144d384f34a134d184c9802ca5f81f96e0665981d9620885001714a7f555ad5552b484f86055ab3d53accb66b10d7a30b9eb5ae3ad3b8ab415816635a7693e8c8b24af8bc8b6b22198d8b26778cc1ddb2f766cadd7b2975aca051b25f76c2fc3914001d49aa351684d79ab3204f69d9919da0245c43216f2485cc90c870632142dc8329c5dc4b86c01c1c4ed1754981ac34b8a0cee201b38711ee0c3b381194dfc52dc6227710595c31b36fc895bd3556ec6c0a002e2943f89f10130c05cbc2613040517916c9e55d97b59be1c8a06f2beac8dfbbe662ef1983bb65eedd96bb5658ecd958a364aee1970006a8d45ab27bb209d9919ad3b4768bb20f91ec50b99ba90443c001784ecc8dbf38b0e27680706d1281c4ddc8a0e21bcaf8004f0e1835175,
0x14f891d3d2320245ccda17536a9d8e4a794665bc8c9794645ed66f872280013e070ea44fcb82474f45d9190122e6d9cba9b62de464bca322f6b37c39140009f03875227e5c1239764f28cd169740249d1199733925e5197872285ed668004f85c0b727a2ec9d93c1c929e1b0ce58631cdfc52dbb1b0ac8dfbb3656000bc0701429dcce0122ea8b0b99c94e4078bca322f6b37c39144feb380027c2e05b93d1764f09d13b2332621c5198004f85e5190143568b8d68983461325882234a1365981d34e13e5b8193521465f81f35e0b45281695e0c8d8b26f76c2d591bf75688dddb2f766cadd7b2975aca0000a155e8b80821113883c62a0d1ed4583b80400e82c240032060243430e44b08075c1316e4191931c3a201c0321301a0038f3211429e8a014297a5d95722501242c8f1090790902c00200e0151910d35a024b380700c43c0131c3a20038f3211429e8a014297a5d9571064647bd8c8406361059383562e310d52324260365b8199722c65d85e98e369e1b3376ecb5dab2c766cac0071e1429e8a014297a5d957106218015190092165bc848e983a29e0c8906323ed8a937aaa42ea890a8a01b62608727400c9fa4227a8c81b1096a0015a781169a071a5850692061a38156b60a92303b358050878024260341d80128a003a981a96a11a5c8b197617a638da3461325882234a1365981d34e13e5b8193521465f81f35e0b45281695e0c8d8b265646ffddb0b75688dddb2f766cadd7b2975aca1e1b3376ecb5dab2c762ca80071e1429e8a014297a5d957106218014d52323dec9c6331b0e8c647db171f558d0d55719955485d5334517819c5204b1403144e23e0010900548ed69a534c69c0dc9fa4201242cb890917107c54417208c6c3a3131f355c6654f3411481f44a10c0008710621801523b4669c0dc9ea320064fc3113d1764ec124512171348544933c0d884d541f75409bd4c13cd4002b4f022d340e349030d1c0ab4505e9181d9ac0286ac1731814ec50483103480100380341a82c240090ad0705d41817304c5b80700c84c0683b002514007530352d4234b91632ec2f1a30992c4111a509b2cc0e9a709f2dc0c9a90a32fc0f9af05a2940b4af064c70e89b164cac8dffbb616ead11bbb65eecd95baf652eb5943b765aed5963b16540038f3211429e8a014297a5d95730e20e8946855d1400d884a46076d4002b54014d3c08b49030d1c0aaaf1306b00a1ab0692d4234bb0bc68c264b104469426cb303a69c27cb70326a428cbf03e6bc168a502d2bc1903b00251400753035eed859b164cac8dfbab446eed97bb3656ebd94bad650edd96bb1654000509764f53065ef1e2845019021602084429a0f26a834c45240af4a10680042482990b1d0068341c03621356413b5000ad3c08b49030d1c0aa460766b00a1ab0852d4234bb0bc68c264b104469426cb303a69c27cb70326a428cbf03e6bc168a502d2bc1903b002514007530346c5932b237feed85bab446eed97bb3656ebd94bad650edd96bb1654000509764f52f78f142280ab98e1d10124352190948441ce000021c42a0d9c004e91807d58152914710380080f4d0a431c29045aa3f1c11541fc4b4a850084837460d4015d8c074e10145c00d52f42131d0af49429a10020c8c2ca0b09109c1e9060124241e20f26a834c44240b14a106802234434d683b0025140024901043c0121301a42cceb1509d2d42331105d2c41130f1e52bc1932706b31c6d71f04650ce6b131e72cc0ef5344aac8dfbb865cebd94bc3666ead11bad650ec5950001421ad3eb46690d38d5b216ae020d096407a6852300f896735229b34866c92096347e6c524808001d49a33122867340193f04a4ec4393d10d14c14c4d0f312c848380080f467454374001a334869c0e8a235106c500a11090064fd2d93d4b44ed2c800288500a14543745912300f28400d2288b48679c9f82547ea789d887,
0x165a5db8f95e28461632b08000511b083d26224e441d77080a1a8005b8017e5e09613c05c52917358050d78ae1420c8d492d34e4b0d292b3464aa5715a5623fed99946ee8763d1d6684550d58f40e04c5591bf770cb851b25362c99d5a230005e47a014352144d384f34a134d184c97e07e5b81996607658822140558d782d35a4b8528163563d1a1154362c99ddb2f766cadd7b2975aca3ddb0b5646fdd5a230005e65715a02868cc19a7302694c01a925f30859cc01012f07309e02e6bc169b164cef998bbc66028d92ab237feed85800354290d60a02ac015a89d73580524489334660cd398134a601c20283524be610b3980202e005f9782584f01735e9e45281695e550508b0b64291bb0ab8f6754381313563d0d8b265646fddf331778cc1dc32e146c95d5a230005e5a115430a50cbb4653460d802039438d84edc992a55a0b5394204cb0c25d02b93306e09e02e2940b4af2a8284585b2148dd855c7b3aad0c7a03d49e1c09883b00251400249011d4cd5ab237ef218e0a364aead118002f26ac7a11635a0804fa211422c1d5a23000d0ad9caf2a85a45201755e7ec50832b66652570f26ee8744f8f461c5523d1d60e04c451b2575688d591bf0005e4d5b431e878d2398aa945141c00406e32e239a607a93c1d801492023a99ab0005e5a1b0e2a81fc52017978399dc32e146c94001ac13c2808b17628460a329a388c32c1b004072871b09db93254ab416a72840996184ba0572660dc07a93c38131076004a2800492023a99ab5646fde431c0005e5a19ab13e3d165aae2d2c74ee1aa0286a4de0a402e6bc7a09f12c69d401a54fe68d3f2ad3fee10145c014c6c5930a364aee1972b237e000d60a097839853323504c493db104f40251a30e2f8c8540b1d3b9c7c119aa0286bc571a925a69cb41a522c68c734c32b7304ad4bd0ff2c8ab4b02a92b80b0a402e27c2faab594aa564aa75906c5933be662ef1983b865cebd94bad650ead118a364a000d60a0b80298988716b60001e97949e03d229e3486a6920a9947ea600024848d52cf18732e8686498210d803838a430d64a3a981a6ee292d98b06f623adb8d76fa406dc9106fe296dd8d87061dadf91270e23ee18d971e10ee58db88e699c2028b801aa5e84263a8350584820c0248483c848160869ad00401c048918367008599d62a13a5a8466220ba5882261e3ca5783221e008029ef64e0d6638da6361065d85e6321025c8b162e3125b81900e0190980de3e08c3795f5646fddc32e766caddab2c76ecb5e1b3375688dd6b28762ca9ddb2f75eca4001ab1420d990b8b4fa5e0cea0f2e62f0bba7590443e3d0ab924c58003766fcc99c71780e290c15d8c124d44dcc890e00f406176024d0c9d3531fcd247eb4f0aad1c3a96f17e5c4319730e55fca4d8f1a961456d8b0fd60c3ec810731fc3e4930425ed66800ea4dd9bd37c704e19c744606cc71c2a7d2f05d0369a1342d3c2ab491fad1c3ad8b1a7614d2d83297218324800df1f8319700245d4131772505ccec96f096d58644880592382e5920badec475b71aedf480db9220e0c3b5bf224c8c2cc2707ae10145c00d52f42131d41a82c241060124241e4240b0434d680200e02448c1b38042cceb1509d2d42331105d2c41130f1e52bc1910f004014f7b2706b31c6d31b0832ec2f3190812e458b171892dc0c80700c84c06f1f0465ed66ab237eee1973b3656ed5963b765af0d99bab446eb5943b1654ebd9480035628590b8b4fa5e0359280245dc7896f17e5c4319730e523057c810731fc3e4930421b0071754981ac34b8806d710594c1068dec475b71aedf480db9220e1c47dc31b2e3c21dcb1b65ed6686f2beac8dfbbc660f0d99bbb65eec5953af652000d597814364038278640908020390880dc67b5b054d50050000751622f83c983318d6a3303c9e4b2a7722a9d4722731c65d9197872289fd670000e1d489f970,
0x114039a5f05197a4bdddb2f0006b0d48512ac2840c8a502d2d827caf258ecd95bab446000d51ac34e13cab0a103a2940b4b209b2bc95baf652ead118003546b0d284d2ac284110a502d2c0264af254eb5943ab446000d51ac3461300a1a90a269c279a509a68c264bf03f2dc0ccb303b2c4110a02ac6bc169ad25c2940b4af18aead11ab237feed85bad650ebd94bb3656eed979b164c000d534318a0101cb0606e32e3218588e608a19546c2a201eb5c99a5745201713e314a2800076007a9861358050d78ae1420c8d492d34e4b0d292b3464a9e431c146c94d8b2675688c001aa6872bc6281e4ee7e13c9f34ea631399f04fa4e93daadb2e35ac78d4b061f6c08acafe5243600e0d680838a437061d9c08ca70e23dc7843b7e446de9576f6239bc900b86562e58b49740465c01cb6e556da9a897c06dad04498c8cda70296980de590159600bda907a8bc0ce2c8498a40962806268c51da2146ab47a09f164a9c3e6a609e64ebbd8f19962e81d891976208121508584670a0d0ea82e9020aa3d214314868f60101ddbf8a5b76721a516861c62b8f88248c78ea51450700101b8cb88e608a195407a4c5bb8a46c0149af2876b8a19c50677100d9aa00a7080a1a8005b66886660dc994c8a64321b8c206610b3b8818260080b8017e5e0961420c81d80128a00124808ea61853face0de57cbc8f45646fddbb2d76acb1ddb2f786ccdd7b2975aca1d5a23790c71e3335788cd1df331778cc1dc32e000d0e579ad13e3140193b1104fc2493d0dd168a44581545045b55f27157450323286c8482c2638d090e2145001d4c30b56016000d6cc36aa5081ca470124347b0722e4832498210d8038388ab8f627035a0270232ade957970071a603771e10e2806d7061dae58b427400edf91198c0a89f84927a1ba5d0116b43462c0aa69c336b10c6aba282ab07464c8419090563482e15a478484760f91b20c024848c52820fe2a0a9ab209d8e86884056da8005978259c2028b8017daa00a980201c4036b88181c5067b8c204a195407a4c5b0052998370a2800ea61858b09183670087802e3e2083795f5646fddab2c786ccddbb2d790c71df331778cc1dc32e0006b44fb7607291da5b7e012428860c50e45c9064930421b0070711571ec4e06b404e0c3b5bf2232e808b4e052e3c21c5207ce04655cb1684f001dbd2af3181513f2e84ec444b8038d6868c5a290d317d56218d57c9c5541f6c9908323286c617042b491098e2c1d488e10145c00bee201b5c40c0d5805cc2166e2833dc610250caa03d262d80294cc1b8514007530c21bcafab237eedd96bc3666ed5963c8638ef998bbc660ee19700035a27dbb03948ed2dbf00962e500848c51ce1c0071760241b5851751da5cc5e1712405bc7606f2be5e47a17b59a001bb0090d51ec4e0b72162660910300401c0287721a6b40380621e0080071e61e0203b89c4200428b07741e6b106961416582098992143140380621e0090980d21a6b40071e61e0200287702083c62a113be8354620b5174583bd1e2f104c5bc1b380c587b00061e018872120104300290a18a0410889c41a3d90598641e3de8b077a3e5000200700640e098b721658c0030f00c43909008218c587b010422271068f6416619078f7a2c1de8f94000801c019038262dc8596321a6b40496462e3eaa9a1427e7041d80128a000a195400e018878024260378f882001d49a8b556bad7c1e03948ec3da5168012424b710716e0008710c21504c5b8032767509ea638c4c1230302acea9ab2aa52820fd95af1652bc22a0a985c92e1624aab209c851c063a56a0d09121e00b8f882000511a8b5d6be5081ca4727cc580496400e014cc003207068754131320018780662c020859633244248e00021c4321015b38042cb941a1230843400062cc74870092b403d2396448a6cd219b248258d1f9b14920200075207850caa10600e018049bd,
0x16fe296dd8d82f23d1591bf766cadd5a230006a85080905a5501e9bd001d480494309aae53d02d63809f8f88248c272c684f48a152ac03828270c1b1b907a0322398228a003a986b0761e1a18c568e0565981d6920625a84669a0725c8b169e0465d85e6a606e5f81f6a00165e06ab820a1c284d358051dc32e5646fdddb2f76ecb5dab2c762ca9d7b290006a8508090e05081680f4866c12096247e6bc9f0032762709e89928a00124808001d49a434c69c5081e0372809112309c01e90d50a413cb55485d512148fc6fc500db13043a49010003a93486980f01ba4448c4ec4e1e748403eab8cc48220d1f9ae8a40f924808001d49a703c06e9112313d13200c9db6427a5acb70122e212a4604527e47dc403689e68ae20b2aa43ea60a1662c5698e1d148c0ed90a2521e009578986961425b81906c6e5a7811976179a481896a119a3815966074a09c307a0322398228a003a986b6a606e5f81f0761e1a18c52ee144ba9b62e61ca49895b2c4f13c01e4e6add3e9f26a00165e06ab820a1c284d3580513b99c4eaae2c684f71e10ee58db0d40b5870562f23d0bdacd5646fdde330826131e1b334feb39dc32ef0e451ddb2f75eca5d8b2a76ecb5d9b2bf76c2c001aa142024381424f5c781681e4f625d3c9654feb3bc39140001c13b2724e89f0bb851230428e013a0070684893d4924fce0b17462d5117a4704e9f00f10f004c7461a7b12e9d4722731c7c7c0997609f2250fa790ca2940b4af040d2c284b70329dcce06a05ac382b1413875601c0363720f4064473045140034f0232ec2f3530372fc0fb490312d42334702b2cc0ef530d60ec3c34318ad4002cbc0d57041438509a6b00a27f59de1c8a3b865cac8dfbaf652ec5953bb65eedd96c130985e47a3b3656ead1180035428404870285634278697100dac8866b882c990967982028838eb6aa80e1086821e009939f963831f8f86c4f413ecb8959241ccba012686315c7843b9636d3b99c6a00165e06ab820a0d60144f2194b78ee2e23bcb98c291287dc284d0d40b5870565646fdde3302f23d0bdacd826131dc32e786ccc001aa14202438142b1a5d827a166428978f84700eb76601dd62e8c5aa22f4f87255789814a05a5782028270c1e80c88e608a2800ea61ada981b97e07da80059781a8d60140761e1a18c5770cb9ddb2f75688fddb0b0006a850a760d7700a12782dc5c0bb27a09e898b81c92de8893e84f4f61b0bb813286579891976208138f00282e9060aa3e21c71e18a116581353c865b180e9a585096e064d60144ee6703502d61c15a0984c2f23d1d9b2b0006a8508090e0e142682427400e24a3a27a9249f9c12827b5aa22f6a00ada282f962089a3815966075a585096e064d601407a0322398228a003a986b0761e1a18c5766cadd7b2975aca0001aa1421aec6b116265093e84f3925bd1117144c9f464a7b5865dd3bd9c2a32618c394205741924cd0a4d8426b4b0a12dc0c9ac0289dcce4880589e432d8c0741a816b0e0acac8dfbc863904c261791e8ecd958003542840487070acb0268040724201bb05a943e2b4aab48c1341e93128a003a986b0761e1a18c561c15a0984c0006a804d8d912cb1b084d01e914712431c29045aa3f1c05000193f4704f5af93b46e430c91092390843431c09a51400249011c7c238075e443d26c305e650caa7530d60ec3c34318a000d5009b1b2259603c48c1341d9770e09ec63aaf1306b00a7bb616000d558d913c78a12466381345b90f4784351d90b1320020984c0245cc391750e25c43196f13524c10c8b1291fc3e47d0f65dd3406c01d1ec4e3771496cc583792016d4a9b7b11d6dc6bb8711f70c6cb8f08772c6d9791e85ed6686f2beac8dfbc3666eed97baf652eb5943ab4460005080961e1c03502d0286a4289a709e694269a30986c5931af05a000d51ac02805a578ae1480b5d5a23f76c2d591bf0006bc1681f,
0x14f81453a8e44e638f8f813076005bc878b6a329be8a4b72401c08aeb7a409c1876b7e441c7843b9636d3b9630e22ac1e80c6863162398228a001a3815966075a481896a119a681c9722c5a7811976179a981b3580525f81f00050ba90a10106a8bb967050e14495c00d563415cbd00a000509ad4fa1b6443502ce04107a8e41a77a90adea3a819058488382ea0c0b920c024849202166e087802426034869ad61e1dc00008e3cc618a31a006840b328f41c04291ae241a379058dd83c5c10980d0000238f31a006840849201bc8300810801283c9b20b3c441c1ed2a5d70982c90f00484c0690d35a42cdc30f0ee0000471e006841918bd050e141d5c00d563415cbd00ad44c3b56178d5117b4318ad1417cb1044d1c0acb303ad2c284b7032d4c0d9ac0292fc0f800ea4284d527d0d62f033b8b0bb7188959319130c058001426b53e86b6ac2f03bb0e17bc7c0980905a5d8091ab06a5d4769731785c49016f1d8c98b347a15731c6d3770d76cc2b37f14b6ec6c38f08772c6d8001421c45599d2f23d0001ab1420d93eb217163d1219791e8001bb37e71cc98389663425e47a000ea4dd9bd37c704e19c74462e8e158e0360da9f4b29282f23d0001ab142c85c5a7d0d64a1211791e8000d58a10e09e2c83202c8670bc8f4000284382772c67f8bc8f4001d49a127c688d5daa96f2c27f0bc8f40001ad3b2780e16e95627c4f45bcb020f2f23d0001762e520cafb682f23d000143ea49f0ba95d4725e47a0004f6507a927c48e0e4ba95c2da5e47a0004f9d48a09732b45b0bc8f4001d493e1412e2560741791e80013e7522825bc743662f23d00027cea44fcb89572325e47a0004f9d489f96f232d94bc8f40009f13ca47ea44f4b89562d65e47a0004f9d489e96f2aa598bc8f40006b3a92b04f84504c7bb616001579ad13025fc39140001c13d97712e457c39140009dcbb9151c9e1c8a0004ea5dc720e3f0e450002732ee38cdb787228000381754f254cdaf872280013b9752808b7c39140009d4ba92f459e1c8a0004e65d4969b4f0e450000704ee5cc9622bf0e450000702e29d495a2af0e450002732e24a8ae3c8638002e809f238371e431c0013304f8dc1b6f0d9980014372c6d8da786ccc000a198e3685a3c36660004fdcb98e2d1903c066400050dc898844c89bbe66200050dc698444840bbe662002e309f1022cddf3310013084f8b3164ef198000143712600b20c0ef198000b8827c30080778cc0004c013e2006cbbb65e00050dc31b207dddb2f0002865f81f2b0eed9780013f70e5f9110feee19700097a2943f86a770cb8000a19797003505f770cb8005c013e17c4b3b865c0025e09f12c449dbb2d000286df9100bcedd968001432ec2f11176ecb4004bb13f6fc819aa76acb0000a1b7a40858bb565800050cb916255ddab2c0012e44fdbd202361d9b2b000286dd8d8032ecd958001432dc0c910762ca8000a1b72400233b165400050cb508cc75d8b2a0012d44fdb91ee35dd7b29000286db8d703aebd948001432cc0e95575eca4004b313f6dc7595375aca0000a1b6a328113ad65000050cb10446a1d6b280012c44fdb5160059d5a230012b852816160ead118001436cc2b03275688c000a195e0c82b41309800004b0e098409591bf000e52e88c3086ac8df800b94e3c21ad45646fc0038cb922dc33ab237e001c55c70ce0d9591bf000e22e283611eac8df800b84e1c478285646fc00384b820a03b2b237e002df3830ec329591bf0016f1c08ae14aac8df800b74dfc529015646fc005b86fa290472b237e002db37b11c401591bf0016d1bc878148ac8df800b64ddc359945646fc00376b6613c0f27f59c0013a2764f89c93c27a03c048bdacd2f23d0001742ec5c8b717002405c51b250002905009e02e0383795f0001c03506c01c83cb98bc90443cbb8e78f42ac3802d286137a986b0761e1a18c56ee292d98b0,
0x1084c742bd250a6840b331b0832ec2f3190812e458802234c44174b1044c9c1acc71b4c54274b508dc7c119aa0a0000a17521420213e86d0e41453a98c4e67c0bb072b061f6c08ac0d8038358a36f21e2da8ca6f623adb8d74ee58c388ab0002858e3852e09f0519602dc724bb8704f631d3c8659100b2c603ab7636156a00b863653b9630e22ac000a1638e14b827c0d628d7eb513720e0020370a1150dd1411465bc741712d81a80706d0e49f45e1772ced4c0db4f022d240c34702a0f4061ac028d0c6283b00311cc11450012cc0ecb508d2ec2f4bf03e1c455800285d485080835414016384051224135c00d45d0094bd00a5ccad3513860ec00b530372fc0f86a01c1b439071156003a90a135a0f0bb27c2e05b8a08a30124241e10707a42d234240b10982cc285dc00803b2457ec88518053dec803310d35a84c0690f00401c0359462b6482eb191f6c5c7d31b0e89e91932718dc7c415900d2e305bb8a0ce9184e38806d72089dc62249149cdc4165315424c301758d0d4c1466d6580b5721b55c6655521754cd145e0671753045b2e916424c5204b1403144e23e4f80193d2144ec9783b0020f40634318b11cc1145000d240c4b508cd2c284b7032d340e4b9162d3c08cbb0bcd6c151ac02931c6d27d1781a80706d0e45dcb38711565c4b6000285d48508083540dca005022571c33cc3016e2c2eb5746164c51b232aac6c3a3131f2c549bb1c04e9184e2450a95601c35000a434d690f00401d74cbc0d4c803371f0d8c7cc8dc10509e80f58f34ee14162792a69cc96c8a0e3224131740245cc44a753e923022d900d2e201b5c4165304055571995448554f340d5524c5207d1305dc4a10c0ec00b8711f70c6ca772c6d1c0acb303ad240c4b508cd340e4b9162d3c08cbb0bc5c4b616f1d01a80706d0e41c455a7d1785dcb383d018d0c62c47304514001ac028000a1752142020d50372804f48516b00801c8396800664c000086420188710c63ac518931a64655551a46138c80ed55d5fe9142a3554075601c35000b2f035322146c9cfcdc10509e80f59712ae14162792a69d497c920e7224131740245cceca733ed2382e5920bae2833dc622530c05b5f606d5c86c633a916c444584bae3c21dcb1b69dcb1b490312d42334d0392e458b4f0232ec2f16f1d01a80706d0e41c45583d01911cc1145000000a1752142d08d69764f85c01b9402764bc86836008d58058390613088945b111120125c70ce4e801b8b0b85047413d2aa4fc8cc8f0960ec00945000d1417cb1044000a17521426b41e27c0d65bc7422564085b8f84700eb6188a3a6a00165e06ab820a1c283ab1a1953c01e4f65b2ae0d0b241741b00471419c1c830b8c44a2402498602c9d0036ae6dc9ea496a802a600b2b8a0d9c4845b1634ec29a5b065f8a09584ea4ac9f9574e64aa4684a90c1924006f07600557a2e6f623adb8d76fa292dc9007061dadf9104ee58c1e80c6863162398228a001a282f962089a38153580525981d4fa2f03500e0da1c8bb9670e22ac00142ea4284041aa2e25b0503210b0918424250784200490b2e70982c80200e014b59072d0434d690f00401c03322146c6cc83151f8c4cc6f1f0d8000a1008b05612c513bb275753d96c01242cb890917107c544172080018931a21c430830052d601c0185900a2421383d8302e400008628c8c031072d0048b98722ea1c4b88632de26a498219162523f87c8fa1edbc878b6a329bd88eb6e35dc388fb86365c7843b9636c000a12ec1b4390122e61c8b88632de26a498218fe1f23e87b2ea9303600e4f27cc358bcb1eae9bc878b6a329bd88eb6e35dc388fb86365c7843b9636c388ab6a606cd601497e07c007521426a8bb27d1782712382748a152ac03828270c1b1b96a059e4487063a15e928534205980111a6363058a97a6324959389b6222fa438319020e64285b9260863e87b0d8038358bc,
0x17080a2e005f7100dae20602821c1238f8a964201c00406e2658e86884056c8685021e009ab00b9842cdaa00a980201a80059782584f01714a05a57820358051248080760058704c07a031a18c53560c85082d88e608a280062465e0ba3f63482e0f91b6424161211d00050ba9009e3c41d208b201c1b43e86b0d3608c6d910cc9e81d977164abc4c1ac028000a11aa70ae278f31c48cc4d8db206f4e08380b20632186086c2f69ec4b80070ac718db820e05dc5900327637c9f9af27a6b8a280000050ba903c2808fc5180f47e7a52189f48262d2382748a152af218ab8342ac038000921a8b556aec701b8993229e81dd8f1a85dd0286c01c1c43938711f70c8886b4052f80db830ece04573520f4e3c21dbf2076f480b7f14b56845dcb1692e808cb80396ece424401ed68224c6466d3814b4c06ed28e0a43360904b123f35f17819c5909314812c500c44f8019410e04f5af13b23091c7c54b2100ec00a49010c382603d01911cc1145000abc4c35000b2f04b3840517002fb540153004038806d7103038a0cf7184089e02e2940b4af0406b00a34318a6ac190a105ac78ccc23384000a1752013c78858390e457cb9a732ee39e4110f914c48000096fce183887201e914712431c29045aa3f1c092404000ea40f1231410e00248597320e0f40010e218422138653944fd1c13b46e91c7b0380080dd18323287098e303b0020f4064473045140035000b2f04b354015300403560173085989e02e2940b4af040d0c629ac0286ac190a105a000a1752013c7886850308cb508ccc1b90c0e389e02e43c010a5469c7c11800140024d58321e46a816b0e098020284af064000a17521420b4b4106012c88fe90907971c33c240b0e2c941ad260c801a3500573005927c03d7141b27b18e9e432b8908b6301d06a01c1b43e2752569cc9548d0951f8319700e0e10145c00d442c42cbd0850accdb1d0af4b84ed250a6840b3002234434d690f00401c0332706ac6c20b19080c542731105dc7c119aa0a12c4114b508d2e458cbb0bd31c6d0a502d2bc1937b11d6dc6ba772c61c455800285d48508080a009d2300fab02a5228e20700101eafb486385208b547e3822a83f8a2960a00bc06e265a68a2b1234a420b72ee1c0ba8266a00ae4402cb180e83500e0da1c93e0a3076005248087022bade9020e22adc2028b801aa5e84263a15e928534205998d8419761798c8409722c40111a6220ba5882264e0d6638da62a13a5a846e3e08cd505000050ba90a10105c0380c02e404a438d32de89ec5055b083f5a70296901e62903e8982ec9e00327e1889d86d8a20dc1c00407a33a2a1ba076004a28007061dadf9100e22ada68a2b1234a420b77022bade90200050ba90a12e09f435b512e85d81b140178341aa13baba27ec816448403d908584825de1283c210024839686447f6e38677161724784b2dc048b98c047ea8a438d3aacbf2c505569c264a083f48e09d228548a8432ac0384920205281695e0c9c1876b7e4400380621e008869ad2162161599ba5c2753c86535a4c1a802bb180e9a68a2b1234a420b72ee1c0ba8269100b1c08aeb7a4083500e0da1c8388ab4f828dc2028b801aa5e84263a15e928534205998d8419761798c8409722c40111a6220ba5882264e0d6638da62a13a5a846e3e08cd505000050ba90a10105c01b89937c41804a4001e4244223f1be4e80193f4aa90d4fc4c5eb5417b3481384f44ca4901043c0103d018d0c65c4730451400000285d4b8f10c422429a6037488918a034e132048b9a6f2de490001702e85da420b713891c13a450a95601c141386d4015d8c1240d8b283d0192243834f0aad247eb4d144d4c7f1750e2d0c9d1760e562c3f58515b6250f58f1a922c4a57f2920ec00c47304514003770d76cc2b37b11d6dc6bb7d1496e48038115d6f4813830ed6fc8838711f70c6cb8f08772c6db84051700354bd,
0x12ea09a4705c9181164402c0d40383884c71419dc40367080a2e3081b88182e00a613c458d683200028036176064048ba8f02e6308b88ef2de3ba468d591224c0017670ae243884c0245d4781731845c47796f1dd2346ac891261c00706b040e201b384051710305c00be2780b8a502c0005006c2ec6b4190122e6224b884a918114b784c2ea0c9c4036b881804f01714a058000a02ec6b43582018ad08101ab2d32b80b2af130000d68a502c3fda102056045e5701614805c4f881b8e19ed984f716171bb85a91e12e3d8ec000280d686b2de1307fb42040ac08bcae02c2900b89f0bf704145b309ee14163770b52241347b1da000501ad0d65d4190122de12cb98892e2128ba82691c172460459100b03500e0da078bb813e3c130388bc71419dc40367080a2e3081b88182e005f13c05c5281695e080d6014686314d58321420b400142ea40240f1c86947c6dd0a54f8079bf14f4f263d3aab34e6acac30724ee245a8005978259c5067b8c204388bc7100dae20607080a2e005f13c05c5281695e080d6014686314d58321420b4bb8134f61b38f04c00050ba90090da078020373520e43913f0a00ec00b54015300403560173085989e02e2940b4af0406b00a1770269ec361410e091c4171e0980f40634318a6ac190a105b11cc1145000000a17520121b6c30723925c5130000e05d93d2764f85b93c09a1616d03c4b005ede03db442c31f04d3540153004035601730859800ea4d08d689f0da9f0b78992585c80916f0965c42548e4412305797528164cfbd913ea001c4b8b0e05d836a7712254d3c1c92e82dcb886f4fa230b789a90a16e40839b022b23e87b7022b9be8a46f21e2de901b723deda8b09700725a0189600bda60376901e5a20308a01b6260878900909d00327a1a09f8504ee638388bc7100dae20607080a2e005f13c05c5281695e080d60142ee04d3d86c47e28d218b52821c123882e3c1301e80c6863162398228a000d58321420b400142ea402436839b0c1c89e5971ac9e00f38f0869cd5827d0ea9d4c65cb16961456d830fb3181537d148dec4735a1a36e47bdb71d75889ccb40312c80aa4401ed203cb4649290441c4c1760ec00a49010d50054c0100003a91ad07827d2327a47c1b41ca424ec4f43413cb2e3593c1c971e10cb79192e255ee58b44fa286632336947062f0338b21241d8016a802a600804ee6380075235a0f04f9764f41b6c313f0a0830b99217061d9c08ae906539c7843b7e40ede9016fe296e58b49740465c01cb767226323369c0a5a60376947062f0338b2126290258a01883624e27c72991943276212131c5210024838b262c2460d9c048e3e085872a964201c00406e2658e86884056c8685021e0081d8014920218704c07a0322398228a001a8005978259aa00a980201ab00b9842cc388bc7100dae20607080a2e005f13c05c5281695e080d6014686314d58321420b400142ea40278f04c129228ec06c2f65d81da7b1a0e1c47dc32232f80db520f556845a4401e9045932120ac78ccc2423b08d22aaf1301c45e38806d710303840517002fa3f14690c5a9410e091c7c54b210c38260380080dc4cb1d0d1080ad90d0a043c0135601730859b540153004035000b2f04b09e02e2940b4af0406b00a2490100ec0083d018d0c62c47304514001ab06428416800285d4804f1e20e2c80706d1a81ac34d8e323644330007121c18fb2070c9ec680122ea3c0b98c22e23bcb78ee91a356448932ee39c0000970ae24388bc0064ec4413d0dd168a44581544fcd855f3d55744f83d01911cc1145000d50054c0100d5805cc21662780b8a502d2bc1034318a284169ac028000a17523540e4a024316a048b98c22de9c8baa702e29ba448932ee39e43311908c3c380b27022bade901970071c18766f6239a6037b7e40edb8eb8a01b65d0119640549d00369c335a314727a20c9f962aac79aa71e4,
0x120c024859182122109d00327a20d2000f48e1a51f8a348a4e521aa42825d49f833ac63462f8446b6236cb84900801c1c00400664c1e93106e171900f16c0149ab00b6a8029a802b918114d605d6385eec603a7100d9c202864493a660dc9842cee2060980202e005f076004a28004920200380621e0090980d21a6b78f8130120783500e4f625d3e0514e638d3b9154ea390bb0321420b400142ea41b03809f074041068de4164c8840092162150889d41ea4e8c99520e69215907a5e5118889864e31887802426034869ad61e1dc0200700e01b8f813000020bb86b4fa27cd6802073589238693dcd15091080135354e107348c444c2460e1124e59400e44ec4990b10b0ac83b2713724c4ab8f08772c5a13f0d33181535a5842841690f004434d6b0f0eee201b5c40c00100380903c01c0371f0266ac248380080dc2e35601730859b500576301d3840517002f83b0020f498b600a53306e145000d50054c0100000a17522ee1ad3e89f6466b4015970920be588b068851ada078a98279bc09f0005dc35a7d13e6b41ca476222603924316a000a17522ee1ad3eb2335ad541c805354d6c9f326274500390be6206923e94a20c025bc878212212da8b048e7aec008c9600beb121b6880c22fa618900900380621e00b8f813000508bb90c61c1ad3e9ad13e0081cb5b64c4289d8930372fc88b520f570847d5a116e184c24401edec872473d71fcf6562436d1924a4110717d3113c0060ec00a490108fc5183d262d80294cc1b82780b8a502c28416945000000a17522ee1ad3eb5535ac8c028396b6c989f1404844e8392027061d9c08aeb7e40ede9016fe2965d011970072dd9c869c0a5a6037694706290258a0189c5067b8c205c7843b962d26302a13c05c528160000e85006b712d55c2b5135a0f01cb5b27e1a45959611ac9942b5a08931919c5e0671642493e1305043913b126e1ca637b2b20ec00cc03ba0f498b600a53306e09e02e2940b0a105a5140000400e0240f00700dc7c09800285d48bb86b4fad54d6b230040e4d584915ce00695bd20321092cb8080c6053c1c1744185e327164c5c91c8329b65846d8814561850b5a088d301bb4a38317819c500c44f84c1410e44ec498380080dc2e03d262d8064b5619001003d9c2a36482e803326e5061b8a0cee1ca637b2b2c89275d023971840b7f2442788b1aa0280ec009450000240f00700c43c0171f026c8078c8c08ad509dd900d2c70bda7b12ed4015d8c0741a80727c0a29cc71a7722a9d47217606428416800285d4836070712e14d605d1ba8291490801243c0110d35a42c7541b3300000471e00ac599310617810dc7095b962d24909b98c0d4001770d66ac4fd9764e2c89920a0e5464ca907348c444fa460e113d2b30f0eede4a800400e01c0371f0260f498b60193670a8b941877408e145000003a90082ee1ad3e9ab13e0081c9410e4231a2146b0252aa609e8f82f8001770d69f5bc03948ec444f80f48e7a12288bab61e9a98feb1e69e451d863c506931344200410793641678a9519a84e194848b841a4ce0b904a36659899798fe52d2189fb041d6ae0aa68c925208838b21b89e00347e28c1d80128a0012480821e0090980d21a6b78f81301207800142ea45dc35a7d6aac8dbd38600a0f01c93a27c5004c0092164608488448e1c905932a32654839a46222fa3e94ab00231a203089e73a2402421e008869ad61e1ddbc95000801c03806e3e04c001420105dc35a7d35627c0103927624c4ad9611ae3c21b5a1a372c5a492137588634c606ac9914b171f554d0a34b14361c3971f026dfc910000105dc35a7d35627c0283989c419052470e4a82a92f862e48da51f1906534001770d69f5bf03989c91ec38723524fc2494107f16067c54218000a11446aad45ab8370b80101c94506e32c0003a88d5281e3430b4629231e30009218754b09e048b784b2e6224b884a,
0x121a6b48780200e0193b9154ea391398e3e3e04d2480888e608a280001207a5e0969842cc3883a0d805dc4036b88181c2028b8017c4f0161420b400142ea45dc098092165c4849700004388610683c1743b5bf206e0818cba0832186080013e1b4bb9ab636130a7b7f14b61850dbb390d28c3b53098d1c24b430b40f498b450d2d8029356016d500535000a0ec009450012f04b4c010130859ccc1b82780b000ea51185006d4fb528d684911ee186a5c32236387f4be0360004f86d4fa6b5a984c11cde83edb71d76083acb202a0004f86d4fa6b5a38490065043813f0c44f45da4713c4ec1245106f1343cd4d28d124180380080dc2e34d038d240c3450d2d5805b54014d400283d0186b00a34318a6ac174b92032d47bcb11616f0575b81496d03c3800b6df01cb780f721092c802f51f05f31814ec5048310348010038030930705d4181720ec00c47304514004bc12d300404c216601c0330f0efc7c0980903c9f028a751c89cc71a7722a1c41d06c02ee201b5c40c0e10145c00be2780b0a105a000a17522ee41c180b648c728a000327e0949e83e276092298298920c1a7855070012c587e06e171c184c68a1a5ab00b6a8029a800507a030d6014686314d588a90e499918596368201d80188e608a280097825a600809842cd3e0514ea391398e34ee4543883a0d805dc4036b88181c2028b8017c4f0161420b60f91b84e0f400142ea45dc838030922d9231ca28000c9f82527a0fa2982969e156c587e706132439266368220f91b20c0248585d646166138652121249d8248920c1a286900401c028450700101b85c6ac02daa00a6a00141e80c358051a18c53560d01d80188e608a280097825a600809842cc0380621e008869ade3e04c0481e4f81453a8e44e638d3b9150e20e8360177100dae20607080a2e005f13c0585082d00050ba9177640114ba94000717c2213f04a4f41f35b05514c14cc7168d3c2adca08762c3f38e042e0c2649213721c93326336c6d04d2e13b48cf0a103710a842b0f0ee0080380508a0240f00700dc7c0993b049124183450d29f028a751c89cc71a7722a1c41d38806d710303840517002f86c02e0e0020370b8d5805cc2166d4002cbc12cd50051ac0280ec0083d018d0c629ab0693004009e02c28416c4730451400000285d48bbb2021617454d5904f1541fa460ba5000193f04a4f41f453052d3c2ad8b0fce0c2648724cc742bb1b41349429d233c28402480200e0142280903c01c0371f0264ec12449060d1434a7c0a29d4722731c69dc8a871074e201b5c40c0e10145c00be1b00b8380080dc2e35601730859b5000b2f04b3540146b00a03b0020f40634318a6ac1a4c01002780b0a105b11cc1145000000a17522eec80848490f0de0565b5161600464b005e0004f86d4fa6b5a28690064ec421410e051400000285d4b8f03c2124f09f2460ba045a72b697640ec5310b7c1d80009f0da9f4d6c86706130e513b1084fc12a470e914c14d5719ad3c08cbb2076f83b38206321860b1a240c8c5e86c02e0e0020370b8d5805cc2166d4002cbc12cd50051ac0280ec0083d018d0c629ab0693004009e02c28416c473045140000200e0142280903c01c0371f026000a17522eec8084a10092424a09ed69e045a481868e0565d90396a3de598ebb7c1dadc0a4b6c239c10316f80e5bd07c90c3064017a8fc5e58d0a86282418910483c5c20c0e982c2e0840092166e10898920e4769494284aba81d8010d805c8780221a6b587877e3e04c0481e07a031a18c588e6081b85c6ac02e610b36a00165e0966a8028d60143560d26008013c0585082d28a00000142ea45dd9000508a19ac80af64249d3d0e52ec132468d5000e15c486d0e20e8a907007526094b2c20c01c0371f0265d81900903ce5061dd02382780b0a105a000a17520d805c0b1ac22c2900b8001402780b0104226f907a3641a8d505848,
0x14f254d3b8912ee04c3883a7080a2e005f71419ee30817100dae20602de265a185a07a4c5b00529983701d80113c0593e849a9613d87877e3e0ec0481e492020360171420b62398228a00000142ea4c6cd69750520f89e0038a60a49d86d69e0449f9c18a20de5d903696721a681cb7c1dadd0a5972405c10316fc53ade0ae28256a430c0904485c005b2e404a420b72ee04c1c00406e171ab00b9842cda8005978259aa00a980200b78996861681e9316c014a660dc0760044f0164fa126a584f61e1df8f83b012079248080d805c5082d88e608a280000050ba91ad2e05d00e0b72e21be4285b9020e5c08ae6fa292de901b723de5c01c968061a60376901e62806d89821c9d00327a1a09f8504862d6c398f0700111f8a32ea1a53c09a2de2641b85c2821c13e8496ac02daa00a6a00141e80c358051a18c5a9678d8d2e335608d3d86c48e208030470760052480888e608a280097825a600809842cd3b8912ee04c3883a0d805dc2028b8017dc5067b8c205c4036b881804f0161420b400142ea5c7c1d80327673c9e9568a41152303b4f02693d86627e55ca0958b202bcb803f91a194ba869634481918bd42214e9205763809c840516421621283c2de2653e849358051a18c53560c2a584f00401d8787721a6b403806e3e8912480888e608a280001207957a2814a1fe5e0964ee244bb8130e20e8360177080a2e005f71419ee30817100dae206013c0585082d00050ba91060084381380f48e1d1209e6aae335a781148a22d218b547e28e5d903ab61e8a09c3b7c1d9a981b7041fa5f911b14642e108f4f4269c324c4f254d248084ee2443883a7080a2e005f71419ee30817100dae20600d6080bb8132de264360170700101b85c6ac02e610b36a00165e0966a8028d60149802004f0161420b41d80107a031a18c588e608a280000050ba91aa4f8c6cba869022d3866cbb2075583a5be0ec9181db820629ec334861816405797202523432b8806d710302af4502943f9770265bc4ca7d09352c27b0f0ee0240f2490101b00b8380080dc2e35601730859b5000b2f04b3540146b00a4c01002780b0a105a0ec0083d018d0c62c4730451400000285d4b8f1aa640c6cb817407e2dcb886f90a16e408397022b9be8a4b7a406dc8f79700725a0186980dda40798a01b62608727400c9e86e2820fe2c0aa8a82a49f850aba282ac827b0e63d2303b4f02693d866b202be468652ea18957a2814a1fd3b8912ee04c3883a7080a2e005f71419ee30817100dae20602de2653e849a9613d87877012079248080d805c1c00406e171ab00b9842cda8005978259aa00a3580526008013c0585082d0760041e80c6863162398228a00000142ea5c78d532063809c091731125c4250002ec5b8ba48d0ca31d3d09ab182493c953912098003850da1c0bb2764f85b98e1750c431d3d09ab182493c953912098ba0122e6300b886490e0c5c1876b7e40e5d01169c0a62905163a15e928534206e191859214026138654ee244bb8130e20e9c2028b8017dc5067b8c205c4036b88180869ad2de2653e849a9613d87877e3e8900481e492020360170700101b85c6ac02e610b36a00165e0966a8028d60149802001d80107a031a18c53560c04f0161420b62398228a00000142ea4418870032101448c13a39491c2293f04a0e0020370b8d5805cc2166d4002cbc12cd50051ac0293004009e02c2841683b0020f40634318b11cc1145000000a1752e3c6a885b228a41444445a2904e801d5f2705045b0380080dc2e35601730859b5000b2f04b3540146b00a4c01002780b0a105a0ec0083d018d0c62c473045140013d07c4fc12800285d48d53228a491c228092164788483c0004188710c84a0f0c9b22114c801a31c0852f04b4c01013085980013e438019ab06001c0199300a2a18e04283c1758d84c644228d501435a12483830640116a584f4f814587877,
0x10bee2833dc6102e201b5c40c001c0321301b0605ca0b0904180486b0405dc0996f1329f424d4b09ec3c3bf1f0760240f2490101b00ba4316a0e0020370b8d5805cc2166d4002cbc12cd50051ac0293004009e02c2841683b0028fc5194104a0f40634318a6ac1244730451400000285d48ba8031f8c504858515a01003b7d14800d06db91eec80504b4031570553480f31643744c1764f00193b4a71297a54f53ac4cc6d830fadec475b71d72c80ab4604e01c0321301b0605ca0b0904180494104ac703127a1349e4a996f1329dc48b8a0cf71840a7d09352c27b0f0efc7c1d80903c924041770261c41d38806d710303840517002f93f06717c2235b05531c5a5ca086e3810c920e61b00b8380080dc2e35601730859b5000b2f04b3540146b00a4c01002780b0a105a0ec0083d018d0c629ab04911cc1145000000a17522ea91c13aaf620692c08ac006165bc878644116da8b08a673e5802f27400da21b727a9240380684e0f4830092820953d09a4f254cb78994ee245c5067b8c2053e849a9613d87877e3e0ec0481e492020bb8130e20e9c4036b88181c2028b8017c9f8338be111ad82a98e2d2e504371c086490730d805c1c00406e171ab00b9842cda8005978259aa00a3580526008013c0585082d0760041e80c686314d582488e608a280000050ba917548ed181389a4f254d3d95c2e8071230702e25613b8912ee04c3883a7080a2e005f71419ee30817100dae20602de2653e849a9613d87877e3e0ec0481e492020360170700101b85c6ac02e610b36a00165e0966a8028d60149802004f0161420b41d80107a031a18c53560922398228a00000142ea45041299f0787b6249cb280091a3875b061f5bd88eb6e3ae590f362465a8d13341804108934a4e5058f8f597e445a288cb8423da802b4f8269c3094b182493c9539141c6448262e82de4285b4f63f0b886f2de2fec08ac7022bac28ad9020e5bc878b7a405be8a4b6a2c107936970102dc8f79600ba9519a63029e5a04e620690020076285a00183064422a610b34ee244bb8130e20e8360177080a2e005f71419ee30817100dae206013c0585082d00e01887802426035878778382ea1383d4161208300901207b8f83b00050ba91ab04800c9f8252760909e8868a63322499e896682ab074a9827aa70f948c27122854ab00e01e8ce06c4262a1ba076004a28006a00aec6092912099a48fd68a232c08ac6f21e2da8b09600b9881a461e1dda68a2b12879a3875b061f5bd88eb6e3ae590f362465a8d13369e156c587e7061dadf9039741058d20aa44781060104224d29394163e3d65f911b8423dc30949141c507936a5466a1383d4161210980d4f82693c9532e82de4285b7022bade9019701018c0a700801c0183021e00a0e0ba2e21bcb78bf9020e53b89171419ee30814f63f2c28ad6fa292dc8f79681398a16864422a610b300e01b8f83b20c0240481e2ee04c3883a0d805dc4036b88181c2028b8017c4f0161420b400142ea46aca00241ba42004a0a02042c42a112690ac83d27282c9c1ab1f1eb31c5a4bf22372821dc211ee3810b8612924839c8a0e25d01ba0f26a834c452841cc801a1aa0286b414b1a1510941e41e0ba01013cc01002780b0a105a1b00b97702643c0121301a434d6f1f0760240f000285d48830091d242004c1912042cb7b1509d07453cb51eec64205b81492e480b7c0736f05748017ee002d96e0252105b9710c85cc60487062e0c3b5bf2072e820b1a1510782e80013e1b4bb10e218418029ab2e80dc84b4f022d240c34702b2ec81cb51ef2cc75dbe0ed6e0525b611ce0818b7c072de83e1412b1218324800df1f8319700385d4148370b89f424b56016d500535000a0ec00c47304514004bc12d300404c21662780b0a105a1b00bd4b09ec3c3bf1f0760240f249010000a17526366b4148767041fadf903b146425d0414f4268d5069,
0x20ad3e003b18005a880000000049489008e100106c002002c600119c0f004454000001a880001c1c40306b00a000360013a050800b1c0000022a00005922402384004000358050846a806cbc0000018e00005170001000708008731ad02028400000978000531ad02028400000b800087f3525fd63cd386a49915d2e38711ec7c7adc31b32fc0fa7c0060f00448a00a5d001279000508009aa01a000508003765d0012790000003880627f674000004f200064b610009f001800b3a000ae942003d4c019740040013e0030e25d0010009140141317400400244804050e14bddc00d45d8094bd0845ccbf96f2fac742bd861425c4bf5801181b4a4a7b3f49d49f27327b49429b4a42b6083ab4433f5f89d59d192840b344f4ae0088d34639b124e627c2289dcb1b2706ac6c20b19080dfc52b17188c542737b11cc4c79b790f0c44172b11feddc3587115731c6d4bb0bd2e458dbb1b12dc0ccb508d6dc6bcb303b6d4654b10456cc2b0a002c27c011aa01acb00783c010d0806361001c7c0280901250800f530066b4080002e80087287001c5d81906d0049ecfd06b2a22847a59d1929f08a2b1402e5061b8a0cec801a5d023971840cc0100cb0078370086a806b61001d4c019ad020000ba09f0041e2da8b06f01ee5802e8f82f9881a420c1760f8a8636130bb0122de12cb98892e212a472209182bdc4036b88181c5067b8c204020070060c2c893b6aa85e2c1d26400d260080b26321aba198b474d9108a9842cd3e114562806e811c3540358780b00e0188680a21e008d6810ea600db0800078020a10010120240017413e1b40112e684032578100006b40817c61e02cd500d0012bc080c5684030001aa01a68e3200d6c2002b40040000dc0200c07802223810000d080616a4920119600f0015a0021a661e02c004470204180480900e0180032c01ec1db08000780200046401a4c4a2800078020003610001dc04809e3e0140030f0166b404809e3e0140010d01400b8f80500043c01006e3e0140000700c137a980328400400009012553a98032840040003c010578a1001001c7c02801ea600c00142002023a980300092402000ea600c00145000050d582335a1878f01a001d4c0190969e045a481868e0565d90396a3de598ebb7c1dadc0a4b6c239c10316f80e5bd07c90c1924006f8fc18cb801c2ea00ca082506e171ab00b6a8029a8005358050d58240d805e610b39802025e09613c0585082d28a0001d80100050ba900140cc547e00200f6145680546b470ef37d148830085b91ee844df20f46d2d00c13a006d210993d107540f2a4001e91c1393f06691445c5f08956c3d35b054d4c0dcc71692fc88dca08770847a7a134e3810b864989e4a9c920e69dc48871074e10145c0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_9 : ¬ FormulaSat F_9 :=
  checkW_sound F_9 c_K_9 11 c_P_9 (by decide +kernel)

theorem lower_9 : ∀ t : ℕ, HasCircuitSize 4 f_9 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_9 (List.range 16) (by decide) unsat_9

theorem eq_2_1_0 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨1, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_4_0_0 : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel

theorem eq_4_0_1 : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_6 := by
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

theorem eq_8_2_0 : (fun x : Fin 4 → Bool => f_8 (insertBit ⟨2, by omega⟩ false x)) = f_9 := by
  funext x
  revert x
  decide +kernel

theorem eq_7_0_0 : (fun x : Fin 5 → Bool => f_7 (insertBit ⟨0, by omega⟩ false x)) = f_8 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_7 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 5 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    4 (by rw [eq_2_1_0]; exact lower_3)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 5 ≤ t := by
  exact size_ge_add_two_of_restrict f_4 ⟨0, by omega⟩
    ⟨(fun k : Fin 4 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    3
    (by rw [eq_4_0_0]; intro t ht; have := lower_5 t ht; omega)
    (by rw [eq_4_0_1]; intro t ht; have := lower_6 t ht; omega)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [eq_1_0_0]; intro t ht; have := lower_2 t ht; omega)
    (by rw [eq_1_0_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_8 : ∀ t : ℕ, HasCircuitSize 5 f_8 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_8 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_8_2_0]; exact lower_9)

theorem lower_7 : ∀ t : ℕ, HasCircuitSize 6 f_7 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_7 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_7_0_0]; exact lower_8)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (36 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (21 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (21 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [eq_0_0_0]; intro t ht; have := lower_1 t ht; omega)
    (by rw [eq_0_0_1]; intro t ht; have := lower_7 t ht; omega)

end PEqualNP.Outside.V_meta_101679__k9.Helpers

theorem PEqualNP.Outside.V_meta_101679__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345450106417098671471208022671360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345450106417098671471208022671360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_101679__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_101679__k9.Helpers.lower_0⟩
