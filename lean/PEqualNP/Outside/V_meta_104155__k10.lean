import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104155__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282365732454368189872682487399841792 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18445894086792577024 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4274845696 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (64224 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4277991424 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 6 → Bool) : Bool := (18445894121152315392 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 5 → Bool) : Bool := (4278122496 : ℕ).testBit (tableIndex x)
def f_8 (x : Fin 4 → Bool) : Bool := (61056 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [3, 6]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [15, 7]⟩], 16⟩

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


def F_3 : List (List Nat) := enc2 4 4 (rowFun 4 f_3) (List.range 16)

def c_Kw_3 : List Nat := [
0x1000000000000000000000000000000000000000000000000000000000000000048428688002d500000000000000000002d400000169800000000000001e80008b2d25a20016800059e0000000005a84c5d80059c001668000000001a80042400000000598b2d652c900000108800000000000000000000000059006000086000b1c00000000b18002c502800050800000b10002c30000001080022a84107ac2000b0400000000280001a1000000000000000000000008eb015f8000000000000057c00000034000560000000000000000057a0000d8d31e627d5e20e10a2783a09d0008350600000082d0520941000000000000000000000000000000000000000000000000000000003c8002bb0000015d00000000000000000000000000000008a2b940e00103000000000001570e6ae102a042ac554000002260015b8001e2ad95aab40000015980000000000000000000780465643bcd00005625500015307a548cf91233c80cce800050670cdab0000544000000003b957950000000002ae0000000020255a000000005580000006600080400000000000cd0000e43b4001990e23484e0d1000aac002003fe7f955000000000000000000000000000000000000000000001fd000000cc000000000000000000000000032e7f0a7aa929c000002a829aa9cfdaa6000000cb1fa1d800000000000000000000000000000032a340421f954a650000000e01940014c000000321f80001bc000000007dd52000000a8c00000000a89508005400000014b32600000000324000001f653ea794ea9c000a6d4d2995300000000000000000000000000000000000014b80000000000000000000fa80052c000001f43e60014a8003e400000000000a5149a92000000c8a910000000014a5200000000019e2e8a4948000000001f10000014780051c00000147000000a3000222440a29f000033800000288a35460000000000000000000000000000000000000000000000000000000000000000000000000000000000050d4585a0000000000000000000000000a280000000000000000000a2431a88284a1c001ef0007b8000eb000a181228502e000418000000000014119a0002c8003200000000000063c00000000000f680000000000000172000f602750808000000000208000b8000638111eb0201b94186d504000000cc03e0000718d000500000000000014090f0000a8000000000014000000032c9fa7f3d400000000318000000001d4204000294fc00000000316000001e908a9f41e13e16e328648c8000628000620000000000000000000000000000000000000000000000000000000000000000004f80000027b4f4000f413d0000000000000000000000000000000003ce000c4a793cc000002780004f07490e0761b0c40000000009d9e510000000000000000002774ec000000000000013a80027443430a742180b0001870001ac5b0b521626c740000009cc1f89a0000993900000000000139000000001864e2000000003c8614000001320000000000078c850000000003f8000007889c0c71ce318628b40009c00026f4dc784f0000000000000000000000000000000000000000000000000009b4ef8b3000000000000009b0000000009ac7318421260c0026a4d24dc590b130400000000302001340000000000000000099c000003009983017f2100940013600017c58033188000001353bc110bf000000000001dd3b84d0be800000994002644c60013100026676ced17c0d4000bda611301f84b896000000bd1792f0000000000000000000000000000000000000729d900000000000000000ec0003ae000001d64c04c92f8002ee000000000009780025d3aa0012e25b3a82bc001d34b42b8988003a40e8e89760000000010715a00000259260000002583a04183e80039e4bc7209539c1780981a03c0340180900a0180580c,
0x13985d40000000000000000000001ab80000000000000000000000000000000000000000000000000954000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d59aa9cb00000000000000000000000000000000000000000000000000000004a838c0000000000000000000000000000000000000000000000000000000560000000000000000000000354000d4da90006a2d400000069e0000012d39494cba094258000000930f8174348430b0001291051c4384820e00005cda734d2e4944000004a0724b8b4c696d2800000000000000000000002b856692d21a3b4668a5c1a20000000000005c00000000000000d0da1341000d019f80067c0000000000000000000000720b79c738c93ce29c4386938619c249acf52633c496704e033b000ce80000000000000000206ce525249490308959026702ac952472dccdd9b0000000000000020291922a442da400b612937e37d9a96b09e0599a004486ccc6f03937c4a199127014cc59832f0000019732d658cac0000065404800807000ca47f80f004020000000f6ca0003270000000000000000000000000000000000000000000064c000000000000000032500000000000648000000000000000032300000000000000c88000000000000032100000000000000c80000000000000031f63c0000000063a0018e0000000018db1a00000000000000c6400000000c618b8000000018b24262ac5189b1224c000003110000000012537a00000000000000000000000000000000000000000000000003100000006e800000000340fe61e0000000000000000000000000b50000006f0b48aa00000092000000248000000000c8118002d0000000380aa3f400000482000000000000000024047e59c000000f4000000000320c43380000016c00000000054088001f80000004e03a0dc00000000c380000037610848800000000918000001349130d00000000166000000260301200000000005ec300001c0a84840000011e0000000047c59585a3d000000000000000000000000000000000000000000000000000023c000000b2000000000b19ba0000000000000000000000000001850000003ecdc96261200090000000371841b800036c258000000000008e1825840023b00000000000000c1c0030660a47c0000011a8e8db8000f21043c0000002a5820da0001dc298001f4001818520802311ca38000000000001b2478db302000c0580000000bfc542fe46e8d8001b50000002888b5fa0011aa34466bf1190a7462000da02e094000000005f6229180005f400000000000000000000000000000000000000000000000000005f2000d98005f00011791d00000000000000bdc000000008b97b000364298600000006c4b015f0006c17a9af0006b8528005e8000000d835a000000005e60000000000000000000000225168001108b1790002bc0f87c91c0001d8002f100035c521ac17e8ad780491466ad778005dc8a8002ed3543e000000000bb1758005d400000000000000000d6000ba48d887000000001a906c6a114800000000000be000000000000a00008d000000000000000000000000000000000000000000000000000000000000000174000000000000d50000000000000000000000000000000000008a0d3ae7000001730005cab9113ae3000b88aea26000000002255c200000000448000002e00000016f80000088d6f2dd5b8000002db4443dc001a65b48856c95c000880adad80564647b0f50ea0010f95a000000000000002890f000000b5d6b0000000010e8000000010e15900086cd28d40008690c8002306905e8000000005e1a30000008b8000000000021842e8590a800,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004ae0000000000000000000000001ac800000000000000000000000000000000000000000000000000009725639a0000000000000000000000d600000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x101c0038f30e65841ce40082165e48497820e5de1891900402c02a2665a1859093b932592469b70d80143582d21a4023d9c80125c2941f32ec030baa4f7123aa609232e68e8b8a257062e25d9662de791c08b7972198bc9c74f28293ba094ea82139a07b3a8f5ca8cd99a495c314097c59dbf0cb96c3edbd0ca964489bc0e99605943892c1481580380721e0069a2974260383796a2f6af1591cdf76bedd6b1475ec55d9b17776c6de430b768c61db319778c70001af6efc790897000a1b4db86b05b23086c7b1cc1bcb50006ee1c1c417549e014368d90d60b64210a8f63143796a000ddc383802e68e80286d36c1ac16c862171ec6206f2d4001bb8707045c5128050da3643582d90839e3d8b30de5a8003770e0e00b79e40ba9f4e3a7b2dc9fd5ef8724c000382724e89d93c17938e0208592e21238c838948242f08690000802c049700062ed870c600e01c87801a2e440001afe3c8463d97739001435a3a0da366459e49081a98fa256306961117683a7488600820e5c0849c821693c3892c7022de5c86670c5025f16714815905945a3251906a8da36a39078b9a3e3383796a776c6d591cdf76bedda3180006bc872112ee024b800821a5d88397021272085a4f8468940400b0062ee8b91042006507a9a41aa6505a9800a13e9a29765a1858f1e462c26589184620425870c62ec030bcac34260388780100e01f8fac24f21c13b8d14ea26d398d02ea398b98c52e2310b78b3932c2a4523a9048de3f2358f88d2bf1b38f40b4350050da8f4bdabc0de5a8003770e0de5bdb7f70ee52cea3d01042c1c9072e0424e441b5ae0200580317643522d1721e01c0390f0020038f30f62e0110520c41ea680410925e41cb84175ac020058031764352210b1ff45ca200700e43c00800e3cc3d898044148354ca1b8281f00400b20c020018bb21a90c8596b2126fa8b9ef00e01c87801001c7987b1100882d4c019422a6907a9941aa6105a9700084a9a2970ba9f4e3a7b2dc9cc682751369dc68a790e09fd5ef8724c0003857f2f2b0ce3a7c0ba5e00627b1ba5dc1c78724c9fd5e97b5780003816e2e05c8ba2724e89d93c71f584030ba8e62e6314b88c42de2ce3d02d0d401436a3db38b00bb8382f2ccb8f0092f6af03796a000ddc38394ea6b002ea794149dd04a754109cd03a7d4849ec6ef1e0129fd5e800ea7671601cd56215557b4855ad1d55b46552d1553b4435cd2d5ab13f76befc3926000ac8e6b2cf0e4980027f57acafc39260005ed5e32af0e4980006f2d4074d48b634e1a0d284234615e5702e1480105083713e052e12cbb7ab0d561cd556b0154abd54eaf157b3335600d5884e35a0578f009566cd0d796aea4498d8b1275690451b11776c6dda31856ac4c0078724c074d38c934a108d185795c0b85200413e0c45084d352d0ae2accb74b00d796a35a054d5803e3c027a912654eaf154abd362c49d5a41146c45de31c766c5fddafb001e1d55ac003a694641a30af2b8170a400827c0a0a10986a5a09a767f6f5615b657a6bcb51ad02a6ac01f1e013d48932a75786c5893ab48228d88bb4630ebd8afbb5f6003c3aa957a0ba578c7148010d101d13e0605084b352d00d3b3e34acf6dfac5b68af0d796a35a054d5803e3c027a912675690451b11362c49db31975ac53ddafb001e1d53abc64d8a185800790c2d92e28616001e131f6498a185800780c7991e28616001dfb1d6458a185800778c7190e28616001ddb1b6418a185800770c698fe28616001db31963b8a185800768c618de28616001d9b176338a185800762c598c628616001d7b1562d8a18580075ac5120e28616001d5a41661eed7d80056ac4d97fbb5f6000d8b1265deed7d800146c4593fbb5f60031430b62588988b0e347895898060f4d08d3e27629c780483a1fcdd97de29483d489306e652ea985f8666228996e1b62b8758be1f6358858e62b63c003ddafb,
0x1000510a12404848f92203d3a0020849d020e5d40010e2144320d97532148910a1003200805a0f2d80251100700e84c0720b46b0792d20d1fe428041093a0434e89072ea43c00800e3c0120db1b4b4618bc00c90a1dcbb9042ea384b98e02e240cb78df4e63413a89b4ee3453c8702f6af00057f702d353d071552030bc9732ee410ba8e12e6380b89032de37c3824eb0c09da50be89e4d01e1024e63413a89b4ee3453c8702f6af00075248e9f6bfb8362ce05c337e6349e9bd06c286a48061772185bc1597304b218204831165c53e06a00a5d53f1794885ed5e06f2d4001c1b8170cdf98d37a0d961c3824e38e1c528a7938c9dce2a7549c9cce2178695e1c93000359d495827c38e0089ea53276388a1a482824049f92928a003a9809001c7885a46482a4409247554914ffa433fc904fea3f55200196a48ad0a38508044ff06083000632c5188006212a340410b0724248310715906c3a41914201140800632c6d90b146200188710c62ca08058031ec0241541f15d06cba90601042d2f9094fe0018cb1b642c400310e218c5802281200024ac2104130552b800e3cc4086a5701600cae0092b10952fc1539e00190b1000c01085a5f01600cad0092b107456c1520a0018cb1000c01084a7f00a1b46006b0a52283fc851681bcb500070ce04381754fc014358520da29e4289a8fc2603796a000de9c08702e29f00286b3721b4454932791f03f06f2d4001bc38f0e05bd3b00821a5d885839212418838ac846b820d8748322840010e628c598f0052ec074d498f34e4fcd298b346628d583b97e1525b81c9664865882f95e14cd8b12776c6dd9b1775ec55d6b147569040030f35c6b050a4538e9e4e327738a9d527273389e1c930000e05e5222bb55c1ed8713d354074d6a433522d8d38c934a320d18c795c0b8d8b12756904001aeb64295218f2560249a127c95c0b9d5a410016c8529ad486af95809268c9f8d601d3561ecd485c34e1a0d284234615e591221480104f924b6eafee89166f6c01ca88e0e090c5081b55e835568845562755487354e272d901a8fc78cd7a379081aa3d8c6362c49d7b15146c45e430b564735d5a410005dd89b0e63326641c816ee78c0e9a727e68d3f9ab3d26b4224b706d2d4484b36192bc9009e008294331a90da694364b8486d08765b608d6e04fdba0416f16257e462de853b7c23adf81fb801b29f02e86c00a9ece1a733829d46127749a9e4e147e3c66bd1bc840d41ac168a10376c80d1b1624ecd8bbb162cebd8abab48228d88bb4630ac8e6a7f57a1bcb578724c000bbb1363320e40c7a6ee1c1218a0560249a698d358074d485c34a108520043567a84f81034ea08d1a815521cd5688414206cd8b12146c45da3187569040031935d6cedecb8486014368d90d60b5c08b76ec7a03892c97219a5702e1481583796a768c61d5a41f76bed591cd0011ea429af46e0208596b2126f887801001c788310c4168d4719080110485e10b2d945c8790f0020038f1062180218780541e8d00ca0f53482d4c21301c0038f21061ec458ba0c00886d4d005178c584cb0e18d2091bc7a05a1a80286d4374914951721e8380ca0d46882c6f009415080ea41c26104c4a00700e84c0706f2d4001bb8706f2dedbfb80704e10bbf1e42041d0529900a2f18918461c31a3f2358f40b4350050da86e92291a2e510038070de5a8003770e0dedc03842efc7a0941d8420210520d46802c01ade00a56d8ea766321aa44b0690a364003807085dc0341d8420229286d43601435a340da6da3e90990c4e588a1b634b760a07c83e2b83796a0001c1bcb822ee41c04a0a03283d22a0d48882d21a1301c0038f21021a824b620e0320248ba0d1fe82cb5c1325c84c07000e3c8418710b41002c0191901245e1817882638c0380700a13e9a2974260380071e61ccb084a0701600c8c80922f0c0bbc1312801c0380509f4d14ba13,
0x135a6600286d4621ac1686f2d4002bf0708f4ddc6885d4fa3b13d9984f21c13b8d14ea26d398d04feaf40030e6855fc6800a0728a01b8bd07601a239f528a002a598f492047a9809e3e1e8039a30000f18734331e030bb8e82e21acb787e2ea1fcb982591812a3eafc9165824188b0d4014bca440e2a6dc402cb8824660816642980368a64f66613c8704ee3453a89b4e6342c0065b1c44ac3027afc1c53e1c770e0d1bf8206f20cd588f26ee06ae1837b76136da84bb6606c5025f21ad5085a9135a110a19726a4bcda8af269e221a611b6942f9a20d54805c5a103535e1585282e88e7d58783b28a003a9809e3e00e2497b89e5f6288328a441e2a2668ae99cbdabc0de5a9591cd778c71ddb1b766c5dd6b14756907ddafb0006ae5713d48c0f52f80c2f25ccbb9042ea384b98e02e240cb78df2f6af00003d4e49d13b2784f41c54d81770693adf2bb6363d838aa983e2b9c001320c022de05a2124c65c80f8485718c98b6220a25882f6f611adb84c6fe082dd84d70e0d2e183700402c0297663e1625f85462a0a65a8410120a98b80d96e0720d97521e00403807e3e00c368a66ee06ad981b564735da318756905d9b17762c59ddb1b75ec55d6b140006acd734369a428860a1aff61d3d3214c04a106019210021089f141e2e50594520e1f293a24a3e3d28c9a482a34c0482a008a058f85862e0358882897e3f25b83696223ee1034b74082da03370c235bf0516f0140360050d6c1438aa94f6662c0065b1c44ac6ab2b0c09ebf0714f871d900167088415888570004d8c00f98008ae023fb7c062de0149700404f004634a900380742603ba980961e0ed5785b14a0b8d68448365d487801e3e00dddb1b766c5dd6b145647343796a778c71dc31a76cc65da318146c47ddafb756904001ab95cd0da2b4b69ad39a83532144305025f00827c110a12433040b4b23d2c8553b125435394fd5d54a28d88bbc638ebd8a80035629120a473d20bc502a49600a18d9946206492325faae64ea619147c9438f80375ac50001ab61cab81e9422769406f20a0320248ba116a4835a720f69f04c4a106010434e510b1c44245590f00284c07000e3cc38a113b47e9192f802286980a089727e1f49e8962762540030e28911cfa81248e7d522a9e486a7520a9c47ea6c0030e49152cc7819422525079f241a7c29021fa50b868ea1d00402d058de8302b00482a20c0220d97521697c8780142603886a57212a3403807001c798831462c0118cb21316074d3882346204d486d34a1b2600229740c25c01013c0105093f14a90cd79e86ee068d8b12778c71db319768c6051b11564734005b23586a8c501d35263cd393f34a62cd198a97e1525b81c9664865882f362c49ddb1b766c5dd7b1575ac50001ae3586a85093f05d2bcf40a40acead20fbb5f6ac8e68006ec6bcf401d35607cd498f34e4fcd298b346628d68449741e65f85496e072599219620be5785314001052a4313e060d8b1276cc65ddb1b766c5dd7b1575ac51d5a41146c440031ab64d0edf1ae576074d3882346204d486d34a1b0d684498008a5d0309700425792013c010d785614206cd8b12778c71db319768c61d5a41146c47ddafb56473400343b666a8522aa00827c180a50f72ec0f8a3622ed98c800634ab8501ab5480089db35282cdc9fa4627acd8a2800001d48a103c47ea480114112e4fc3e93d12c4ec4ac464500e00503d3a091475a3f3220dcaea433f09055214352556cfcd4d32552cfad5719e0ec03145001d4c04f1f0f401d6e3421d8c3d229af1706b4f5b4e08a9f02ea7b1dc9e4382771a29cc68275136c44144b105edec235b7098c5c06cb7038dfc105bb09ac7c2c4bf0a81b4533770356cc0d8a000827c184bb03e2943daaf58d6f963ab239aead208a3622ed98cbbb636ecd8bbaf62aeb58a27f57a001c0b1aaff62dc1b8635691ce8002282d349fb4c27a5c49da50,
0x1766c5dd8b1676cc65de31c77ec75da318000ac4d583c27c27e29942340008a1a6a27a2c0a085f2760922d1b08b02922903d0005109f35769ed55910374c240923012284009219fa48265c9e8b048a20d1f993ab86b6b122e8b0292ab15d06c0281c94e27e918a085f27609229261076019248116b4686e506707a7b9aa0bab880c5a7085b7c061a60a0b78050a2800ea60278f80363003e5c010768c61db319778c71e131f00027cd5ab16ac9180924720490d24a3f48e5080124529c904a693d21157c52c5b17e51400249022003a903c6ac4e8a013e0725394110d4aec44a554d234d14c93153ed544d4b1701ad25334b706c918095ba228914a734a14557c528380140dc5224315490494a3f48d16458c4e087134edc493b2c680fcba060c800b4c004401c0390f0020ec032490220f4f735417571018b4e10b6f80c34c1416f00a145001d4c04f1f006c6007cb8020ecd8bbb4630ed98cbbc6380004f9ab562d589fa460512c447b103256d0abd4c5d0eb58a00013e6ad58c4807291da2992052c5151cb5121541765b8340ec58b00013e6ad58c4c07291da4a6602491c31a430dd54c2434b2296ec1b4b601ac594110d4aec44143150532c447cb51216d0abdb8340d1106b484624e80124529c904a69411cb57c52c5b17e8fd4903801450cbf83707a4fcbf13d20ec680fcba060c800b4c004401c0390f0020ec032490220f4f735417571018b4e10b6f80c34c1416f00a145001d4c04f1f006c6007cb8020ecd8bbad628ec58b3b4630ed98cbbc6380004f9ab562d5a292610045049b13d20e50c9a93f15e4ec61c592bf14c444511f00018c94469ad3daa83d3dcb415707b644a18d501d352170d28423467b4d39ee552b3956acf362c48004c33586bae30a53da0404f004972084529c935898450968984981ab2f569e221a68f86966ada10358b660e2917e8a02be2704388e1f5da318146c45dfb1d001d481ea7c27e98107316318ab83d9aa03a6a42e1a50852d87d8a400827c54aad108aa439dbb41f7188adb21e46bc2aab038e68cf69a73dc284b41b1624ecd8b8a3622efd8efbb5f6003a927c686d29abcc33589840209f0302840ddbf10b6c8792b038e6b4310a52d228d88bb6632ead20bbf63a003a927c686d39abcc24c00089d97c27a422268f78b62fc001446acd20a114027c0e51890248c048a100248a5389f8434861b8a08e527a42120aa247e646af8a589e28aa98488b62fea89a9a9a4681c00a2768341e83569609da28656861c41d80628a00124811001d4a2357eb01619ab34f6900d93e99131e0f4b9b423c25e00617718c5d47317318a5c46216f1671e91917b578001873760e23180503707a0e44345304912034800074d11a783c2768340ca113e883d4852b5cd48d6d20d251098eb41e3a682d1a90801043c00a1301c0038f322218c688500800641904061932591962070d8014840080d60b483a0a8f6318bb00c2ea93cbca442e68e8b79e42e289485a0821a825ca8cd70a639bf0cb6f03a5c48ea6f43283892c7022ddc18b84225c0d701d352170d386834a108d18573561ee6692598248e5ea4097659a5c86696c3ee591229605945200414206dbb0d255e835568845562755487354e27087801e3e1e8039a30de5a8bdabc362c49e430b778c71dc31a76cc65da318766c5dd7b1575ac5051b11756905591cd0006b04f30eb6668c041091c841c5742a1a90787b0020160241510b07306d2d3260b2c680fcc61b92e83cdcb3436fc42b5b238d3c1e836014014bb03910c4352bb1f0b0c5c06b15052d14abb110512fc2a4b70392d420db50972c4178a00080f41a9aa31429521b431e511c4ac5304917c5903b00dd4d941454c31203490f003c7c3d1af0aaf098fbb6632eed8dbb362eec58b3ad62828d88fbb5f6000d609e27601958db24500281c88606e0f5a288069c09a240698a60900003c0744ee5dcb0,
0x15f60015883c356450c1310502014c931f0b12fc7e5c2422d486bd5a1d69100910d6aa91cfdb2328330c54b1701b578d8dc622ac800b31801f2dc1b35648d300114b8020c695209e008abc2d8a52ae28426dca4276e88a35a5eed28512490228fd491433f513821c5b3071793624125290c5513e20fd4c2700700e43c00f1f006eed8dbbf63aecd8bbbc638ed18c0a3623eed7d8005620f0d58392283788300841406506a95212759089f141e2e40482a2160e695a2784e69a93a24a3e3d20d87421e0050980e001c798b322218c780299201041c5710920b0787b4144300080580905442c1cc1b4b401c0390f0020038f31b62c43188804304b5193a8a55c1ee63b0f784c7c001abb96294abad264aa255707b98ac3852004b90b4c509bb6b0bdae31158b89adab14e2780089d9572826a41c00a06e6084f99235441c1d80628a000a19faea6139e031e146c45dfb1d000ac41e13e20e6805084bb8884ada1576a86b9a20868b06062406935441c1c00a06e6081d806ea6139d6b14000ac41e13e27655cb79ac45029521db313cd0c5ec4712a4e80113d342504c11af0aa514001433f5d4c2709f32401c03f1f0066a883fbb5f60015883c27c0dcc118b00a5d99001663003d8f85862e0358a8296220a26009197016a5f85496e0725a8419620bc5000414a90ee28bab7a282d989e6aa291a68a36862f62c8b08a20ca2389635e15487801e3e00dde31c768c61ddb1b766c5dd8b1675ac5051b11f76bec002b13562781b93d3422e9aa9adb88246ae94c98205990a8221a95d8d01f63003d8b80d62a0a5888289741e65c05a96e0725a8419620bc5000414a90edf885b7a282d989e48c049a783d69a28da18bd48a3052192a4824062985f8a217a2389735e1552481147ea48a19faea61384f99200e01c87801e3e00cd5107778c71db319768c61d9b17762c59d6b14146c47ddafb000ac41e13e06e504c100228225c9e89627660a230bd8b46c01b00a07241dab287358075a109e34e324d28c83522d8d18c7b6490e6116995c0b8521f635e1541d80628a000a19faea6138d8b1277ec75d5a41f76bec002b10784f8d51073024e80113d20f164d714135314d7894500050cfd75309cd54d0aa7138aac4eaa90e76c921b4f3d66b00e9a719268c639af0aa694641a916d2b8174bb2cc290fb3b66326c5893ab483eed7d8005620f09f1aa07241d5534213d6c8c51ad2dfeed7d8005626a8521f6554d084f5b23146b4b78a53426acd00a106eaad652a9592a9d645c442570908b5435cd48d645826d158c01af0abeed7dbbb6360015883c27c0e4a09a903a6b5429a916c69c341a508468c2bcc12472b8171b1624ef18e3ab482000d735554caa1551aa14a68566b21508ab83dcc12462900209f324ef18e0a36220015883c27d714501ab340451a5048b760daa906396c0358b28221a95d8a9f662252aa89a9a9a469a4a6668a64a269dc892768a000227660a2d1b1abe7ed2301248292121a4748a20eab0876465041c00a9862a41b83d27a41ee31156b46859001669c2158d01f63003e299a06ac91ae506798008adf0189740c25c010076018a28004920440380721e0078f80347ea48a19faea6139d9b1777ec75e131f778c71db319768c60002b13560f09f09f3242c89d0028bc6c8a0901ac665ca2800001d48a113e6b64f01ca414906089d0028b46c4a092aabeaa0a2800001d48a113e6ae4f01ca4348e0492390248ace121a494829211fa474920440075207850cfd114694122dd836aa418e5b00d62ca0886a5762252aa691a68a6498a82948c04a5a8904867e922864b70682ae1afaa81d5a40f74825b62c8b08a20ca261338925ec9e00247ea492481100e01c87801e3e00d8c00f970041a60a0b780518d01f9740c1900169800881c00a06e985919419862a6e31156a82eae203169c216df0186ac918a280007601ba984e276090a085f,
0x1004c38fa93b12b1181ab430e35fc3da794064fc58d910e5160af1450006bc2b2af0b64f4191410bd1408da733389dccea7b2a36241e27c38e6b410f53013c7c01b4d0aac600797b5781bcb52b239aef18e3b6632ed18c3ab48228d88ab109deed7d8003562901ecb96a81ec1037e07f6ec1b48207d2d806b16174c44793151405d8061750c05bc159730745c435c861192306d86c00b62c2286b0ecd3c44388058e080bb80027148bfdc40636f80c5bc028c695209e0082844f3204d050842b0f0f65e5220715369d44daaf0b71408da733389dccea7b2a36241e13f163160af2794076443927c38e6b410b4d0aac6007f53013c7c01ab239aecd8b97b5781bcb53bc638ed98cbb463028d88ab109deed7d8003562901ecb96a95fc3d8336f022ada88f8f878a58028564735d6b140006ac4f86d2eec447928221a95c0380721e0040071e632c858db1462cc405d09f6f8476dc8909004e25a029564735d8b160006ac4f86d2eec545018b00a5d98f85862e0358a8296220a25f85496e0725a8419620bc87801e3e00dddb1b766c5dd8b1675ac50001ab632c845089e4a04e801145001d4c04f1f0064f4191410bc000d5aae07b1449f30e2842140286b0ec1b453380026ddc0d5bc0296cc9009e0092b81d8a148a6bc2b06f2d4ac8e6bb4630ead208a3623eed7d800356290d6588afe1c18787b5044352bb1701ac5414b110512dc1b4b51212c447dba0416e04fdb4066df828b7c1b0de02806c00a1c554d8604f61076d800cb5f838b4a17cd2114b441aad081aa7b56e1ac6d44f3bb134ee4493b511c4bd910e45000127c38e4f4581ad047160af3550f6e201632002ce0009dc4063300115bc028c695209e0082842a94326a4fc5793b1871447c00700e43c00945001d4c04f1f006abc2dbb362eec58b3ad628ac8e686f2d4ac4273bc638ed18c0a3623eed7d8003562901eb1969a154533770341b002db32401c554cae4bf5f838a473d2d081a86b0f09ed58a402e311c4b58b08a4f00127c38e5049b1ad04d164afb4f3dc51400753013c7c0193b1864fc5794326ac69522af0b72e8183800276f00a38202f6f80c09e0082842ac511f0ac8e686f2d4ead20ab109ced98c8a3622ed18c7bb5f6000d58a407ac65a6b550f67a52325f4805c49e0022824da2c95f6a81cac80da0d4014368a67100b2bf071b882453e1c7982058d684464262da103500a5d8388c688e7d58f85862e0358a8296220a1bb81a61e0ee5f85496e0725a8419620bed981b95e14c8780128a003a9809e3e00c9d8c327e2bca19350de5a9591cd778c715884e776c6dd9b17762c59d6b14756904001ab1480f58cc501421541ac473ead0c7930f48b6cc0d8a000827c429ad2de2943d83c20e514001af0abd4c273ab48228d88fbb5f60015884e3dcd505d34e10ad305031801f71018dbe0316f00a4b80205140075309c0f0839aa228ef18e3b6632ed18c00056227c4284327c008a08e589e6ac9e9de2762ca2da2d2865e9a520f8bcbe1ab2d188e6a2dd20e6b684ee31ed6842798b18c61c4f6e595755c1ecd69c9b6490e6116996c3ee5702e35e154a2800ea61381e107354451dfb1d766c5dd5a41f76bec002b114a1ec0e9a916c69c649a519068c639ad3932b8170a43ec6bc2a83c20e6c5893ab483eed7d8005626a88a2f0070029a698d06e2f4d601d684278d48b634e324d28c834631ed924397219a5702e1487d8d59148a02be2387d27c41cd785507601ba984e362c49da318756907ddafb000ac41e10702491c37a450c95506b34c1416f02d4b901ec64c58052ecc800b31f0b0c5c06b15052c44144c01232fc2a4b70392d420cb105e280020a548627d235c51756cc4f357360d545234317a0d80503922843c00f1f0066bc2a83b00c92408a3f52450cfd4470fb16458c5b30690494a431544f883f5309ced18c3bc638eed8dbb362eec58b3ad62828d88fbb,
0x175ec54001ab14364036b201e40a58a11596a104500716c08beb428e65813e9a29742603924811ea60278f803762c58001ab1480de32d88b21659392764f00143880c2f2624b890b2de37cbb9042e6380ba8e193223a4391e0e01c53d951728459c101763003ee8124b7c0625c010634a904f00455e16cbdabc564735e430b76cc65da318146c47ddafb0006ac52588b21659392764f0d8450071040df81fdbb06d2081f4b601ac5838b111e45d80616f2785d45a1730745c435c922c72105448c1b61b002979489c7c01b1801f2e00832002d3001138805971018b8e08f7283386b0ece0009dbc028ac8e6bb362e5ed5e06f2d4ed18c3c263eef18e000357622c859613ec6c380710185e4c496f1be5dc821731c05d4709712072644717b578001392764f0d85caa7a4e81c48b97663e1618b80d97e1525b81c21e0078f803776c6dd9b170006ac02b14142454050371480e451459163138218000740f1aab4a27e450ba90b39f0687ac144340100580343347c6751928c01c0390f0020038f10c62ec440421120e21588071001c798d90c632c8593b1617440004917420826099ce001c798710d14c06506a96422642972e7a44b6d058de8567620f8ae20c0208487b41e2e40482a2160e68f8f48361d00218221e0050980e001c798db2762cc448608528c8400cd184348349420b37d05482a1301c0038f31100a021071090f652508019a408810692883a2b48400841e2e4858394165140495820e1f28f8f48361d28c9a482a34c0228121a95c0380721e0050980e001c798db19642c59880710185cc1d16f4ed2302538e08ee20165ca1b971048cc70b33040b3271a8c84ae0020170ac724252620241510814106d2d31a0f65dc5ac840a41a80286d14d5f838a7c38e6b422179488d081a9754fc5c53e0052ec4352b87118d11cfab80026e1c1a31f0b0dfc1031701ac5414b7b08cde419b11050ddc0d30f0776f02d5c306f2fc2a5bb09b2dc0e4b50836dc265b50972c417db30372bc298a0008c64f509f0212e42a80700e43c00945001d4c04f1f0066bc2b17b578ac8e6bc263eef18e06f2d4ac4273b4630eed8dbb362eec58b3af62aeb58a3ab48228d88fbb5f6000d58a407a154ee9400051385f1432e44f52fb4b04e91ce858749d6283c38202f6f95d93b1864fc57c511f0d301e5880ec1a80286d14d5f83887118cddc0d27c38e6b42234206b11cfab0f07651400753013c7c01ab239aac42706f2d4000d59ae07b2bad937a6fce19c0b1a0f6030ba8602de0ae4304070405edf2bb636280bb8e82e60e8b886b918128350050da299c402cafc1c6e20912f2911a103500a5d884a8d21a95e608160e231a239f563e1618b80d62a0a5888286ee0699089e61e9165f85496e0725a8419620bed981b1400104f8854ea552c81568b257daa07bb120f13e1c72821789e83235a0862811b69a1558c00f00e01c8780128a003a9809e3e00cd78562f6af1591cd0de5a9de31c776c6dd9b17762c59d6b1475690451b1156213bddafb0006ac5203d9721547b41f15c008059060100241510b07306d2d00700e43c00800e3cc5886108008c6c5000c2ee0f8b98259060fdbf820b760da5b00d62c2e98a8296220a25a89096223edc09fb680ccb889a2ea180b782b6f8361bc0509082a24308c0d8014bca440e2a6d3c870b16116c20edb00196bf07169e221a4229688355a10358a45fa269db8927662387d27c008a1a690d61d99001670405d8d01f70004e60022b7c0625d030b78050a2800ea60278f8034e66713b99d4f65449d9812f6af1591cd766c5dd8b1675ac503796a778c71db319768c60001ab07ac649e1404fb6222c27413e214061750c05bc159730745c43597726f2184648c1b71ed1806c00a5e5220715369d55858b08a1ac3b34f110e201638202ee0009b77035148bfdc40636f80c5bc0296cc9031a548278024ae07628522942,
0x1276430840543f2918791ad10156875d571069109ab4410c50cfd03d0abd4c04f1f00712034cb105ec644f31f0b12fc2a0a0548c6c9b2af0b6eed8dfbb5f6eb58a0003562900227d276430840390a87b25e23e63a88c4f0048407500400b142070830080065665b00d2160e58b0a08369680380721e0078f803770c6851b11766c5c001ab148010861086364d82cb271a800805cc61b90acec00905572c2390601106cbab8f26a42c7124719f55843b4e08b6283c3800261a802dbc0b41b42807118ce080bcb901ee1c1a37f040c5c06b7b08cde419b77034c3c1ddbe0f2c644f5c306f6ec26cb70396dc265b50976cc0dcaf0a72ec0f8a054801c0390f002abc2d9433f40f42af53013c7c01c5304960032b4410d12034bc263eac8e686f2d4ed18c3b6632eed8dbb362eebd8abad628ead20fbb5f6000d58a40089f49d90c2100e52231a26a9209e96d4800492186e27e10ea984889e289ad0f169609ecb162b0e938350054920451fa922867e83796a001d481e37a6fce19c0870634e0dc7a7d48c0e52206c26a05edf0797061e25d81f0d40158d8a00da140388c662e035bc8336ee06987a4596e072da84bb6606c5000435e158528d000a56e0e130826252c5845b001948300869e21da208621a728858e22122ae298248901a487801e3e00c4f81097203d591cd76cc643796a766c5dd6b1475690451b11f76bedda3180006ad8c27d2840e4d6246aac4ec791a200402d8713d01294a5702e00e01f8f803756904001ab824010528d034400805b0e27a025294ae05c290680052b707098413128418045800ca434e510b1c442455b4441b6181393a004d3915b4a0904fc555563f15483700700e43c0083b00c514001ad31b2e4079410bd14057a3f52450cfd753013c7c01bab482000d5b184fa0f01c93c69a919218af02f6f83cb8349d2ec0fb1b1401b42807118ce0009b87068dfc1031701adec23379066ddc0d30f48b6f02d5c306f6ec26cb70396dc265b50976cc0d8a00086bc2b71f00627c082b239aed98cbb4630eed8dbb362eebd8abad628ead208a3623eed7d8003572e0d6587210432c08041483400924325491c37a450c8904a59400055503a93f15e4ec6194500092408800ea45091f31869a0e49e45015e030ba8602de0acbb8e82e60e8b886b90c1024604a0d4014368d070405edf0797100b25d81fb882458d8a098205884a7f642278038076220a25882f62e0365b81c21a29b8f80300a4558a82996a104bca440e2319bb81ab6606d8783b95e14cbdabc0de5a9591cd76cc65de31c756905d8b16766c5dd6b140006ac50b1913c008a085f27a2c22903d8b02901b191276835a704527e452c508c6a81c9ab91369609da48ed68a1964390c4f8174bb00c4f6810ba87f2e6094b88982de1f93b9504f23c13aaad4e6666c80f2b263ea458c09060fe3f8a78fa22ac3851b1e236c28d8b021401d8066f20ceda84b6f611adb84c6fa27edc9ba6fe082dd84d70e0d2e18377163cee39bb88e7d4a2800afe341a198f2867e81e85514a0bba98092f2910388c66ee06ad981b642279c1017b7c1e65d81f63628084a7f00e01d888289620bc0291562a0a65a84121a2998783b95e14d8b80d96e0738f8034feaf4bdabc564735db319766c5dd5a41762c59d6b1477ec75ddb1b75ec54001ab142c64368d00185dc5a97304a5bc3f48415120c1fc7d1141b0029754fc5c53e06b0ece0009dbc0b52e407b790676d425b7b08d6dc2637f0416ec26b8706970c1b9794881c4633770356cc0db0f0772bc2997b5781bcb52b239aed18c3ab482eed8dbb362eebd8abad628002c41ab142c609002c71236ee209191a3a2608162ec030b88988fe29dbd846b6e130b98259060fdbf820b76134ba87f916301c3834b860dcbca440e2319bb81ab6606d8783b95e14cb787e8fa229bc833b6a12d591cd778c70bdabc75ac51d5a41776c6dd9b17,
0x196d2fa6131715e0492094d48a3ad238634861baaf8a5ab635ea98480700281b85b47ea489f914076018a280049204400317ea4d35a7b55694d49ab1422800f04f0022760909e8328a40f6280a3000d35a79442845009f0370b60a58a11596a105d8b160006ac028a10a8030bb9c12e66fcb7b394e41753e8544ee542c39352ea9f8b8a7c70004cbca44b78168388c64f24453aa024f667a5c80f70e0d1bd8466ee0698783bb104818c89eb860dedb84cb6606e5785314016dd5a4175ec55ddb1b768c61591cd4feaf7c39262f6af0001ab1480101d8022821789e8328a01d49f843aaa1be278a248c2bc1c00a06e3c92090569609d229296980f09d854076018a28002867e81e855ea60278f80321a162c41206322785005bb0e4d4001ab1480113e8541a800805c2b1c80241510826d06d2d31a03ec982ccba0f33186e5bf02f72c23b83080e3d3b4870565b80617304a5dc5ac831172102906a00a1b42880700fc7c0190d0b0de419db5096c5c06cb7038dfc105bb09a5e5221714f8dec235b70985d53f3800276f02d4b901ec644f38706970c1b87118cddc0d5b3036c3c1dcaf0a62802dbb6632f098fab239a5ed5e06f2d4ead20bbb636ed18c3af62aecd8bbad628000d58a400961c9a8124862bd2481147ea48a19faea60278f8030006ac1e0a14fa0e52024448c2bc6a0020170ac720090544209b41b4b4c680fb260b32e83ccc61b96fc0bdcb08ee0c2038f4ed21c1596e0185cc1297716b20c45c840a56181386a00ad288a06d11a4f80158e2244f4193545e8d486bc500ea50460d5c54d56875d550c801c0394500050cfd3790676d425b1701b2dc0e37f0416ec269794885c53e37b08d6dc261754fce0009dbc0b52e407b8706970c1b87118cddc0d5b3036c3c1dcaf0a60e0050371e4d301e5882404ec2a10d0b0c644f0a00b60ec03753013c7c0183d0aaed98cbc263eac8e697b5781bcb53ab482eed8dbb4630ebd8abb362eeb58a0003562900227d48a4a40113d2da5048093f252514001433f4003a903c2749048280c2de9c0b98252ee2d6409b590622e420520d4016c20ed0da145a40f7b0c09e261336941209e0afaa41b9be89fb726e9bf820b76134bca442e29f1bd846b6e130baa7e70004ede05a97203dc3834b860dc388c66ee06ad981b61e0ee578536980f2c4120632278bdabc0de5a9d5a41564735ddb1b768c61d7b15766c5dd8b160006ac1e0a14fa0e52324315e2a92101227c0092386f48a1912094b2821789e832aa835a280a328a0012481147ea48a19fa001d481e318274d341b8f2016025118032b50812e41d15ac70f631801e4209b4bc47d2e00831a5482780200700fc7c01aaf0b64342c3b8634ed18c0a3623eed7d800356290020a00b60884f0049820585082f642b965802801040188257420826121d5e3e00dde31c146c45d6b140006ac5210d0b04818c89eb120f0502a469a1518d9362121615785bf76bec001ab1480113e93b2181500286b2c41b4285971e360032b5b364d10430380141c4630371ace3823b77034d301e3790677286e5b33466b4cc5882416d4258a000827c085633f931c2cd550df2e407cb14fac9c6a30f344c64ad311430008058094452e941b1a0b091855c2b1c9078e9c1d15b05482c131c601c0383b00cabc2d9433f40f42af53013c7c01c480d317c5906f2d4ac8e6bc263eeb58a0a3622ed18c7bb5f6000d58a40089f49d90c21216005803410024d2b23282c644f4c32d02815200700fc7c01c1d15a41c3e41520a42d2c41625eefd8e800356ab80210c212c682c1f04180668ea1d00402d08b5341637a0c0ac0120a907b5120c0220d975484048858e248e1bd2286448252eaa0d606c0281c85462e0358a82963227a5b81c96a104502a46364d80380721e0050980e0760192481155e16d1fa922867e81e855ea60278f803766c5dd8b16f76bec001ab1480113eb4d,
0x10da0fca28004920451fa922867eba98fe0de5a80003c0720e93eb81706e25c7b176fc1c2418f64904f4b69433f40001e039ea4d6c9f2411c8351ab86269243a6196896a105dfb1d762c58001442846b41c93e14210472c5b17e501188002840e4a213e6acd206a05d4f670d3c9c24ee935399c14feaf7c39260001c13e2742ee30c020a105e27c184b01012ec1334410cd3c43c480d314c120a3622eb58a3b6632000521adaac4ec1c8af17d13c9a03c205d4c04f1f37a00123b1669450c5700821239086a5b20e2ba150d483c3d80100b0120a8858398369680294163e6559199664c7f18d0cf48c0492186e48a20d20a48aa6122ad8d7abe296b11b2aac21c9e97b07002a2f8b28a60922406906e16c9d11547ea489f91407a30da581e6a6331ab8626b4509aa02369c099a60212824b4a1a5635871d2481128a0001d806ea602487801e3e1e80391862e2be5b83697e3f2618a998c3f6600229740c25c01013c01052a43b74082d98d235e8ddbf03f6ee3464210a9040963d8c52e4030b89362de4d450837b8c3cee10347143e9c308d2ee708baa4cb24816c70f0afe1c0bca44562139d9b17776c6ddfb1d784c7dde31c76cc65da318146c45591cd2f6af3c39260009f03806d4f21c0ebc2734c430c900062cc898f71e00a5045010d3a442456c1c2b40080580905506d2d71f0f401c8c00062cc6d8c80427a0104f81414a90ede81335e7a2d98d27022a1bb8d190a26a3d8c4afe1c2c49111420dee103470c236c70f0146c45da318564735ddb1b0001c036a792e24d80209f03029521dbf02f6cc693831186bd1bb771a321c15c841cf1ec59d7f0e162ccf8a106f7081a38611b638780a3622ed98cab239aeed8d8000e01b53c96f26a0104f86714a90ee5847b66349c796335e8ddbb8d11421324993c90839e3d8b3b6c118b700c6f4bf8b8b3a2ee308baa4b2e6702cbab9b04aaebf89b2f291051b11784c7d591cd75ec54bdabcf0e498000700da9d44d80c2e60e8b782b2ea2d0b889a91812a43040908148350050da4a0bb9c370004ede01470405edf0187100b2e20312f2910bdabc0de5abc3926564735de31c76cc65da3180009f3a914262c27c3803963291d3d9290044f5ab13f3965c0061732405d43016f0565042f93b0492184645210f62c7755719ec6c501094fe0148d10d4aec447c145001c7c3d007230d3010cb8020d38134ba0606b0e3b8202f6f80c5533ee5ed5e2b239aed98cab109ced18c0004f9d48a131613e5e01cb1948e9ecbb06d2505f6272ef278009a511527ed5ca280014a248d61c7276090a085f5621380027cea4509a697807291ea927b8a65cc901494200669022041a4a20e8ad2100210594520e1f1078b90120a885839a326920a8d3a3e3d20d87421e0050980e21a95f8f87a00e46000316632c400291a01041c5610b07306450c1b0e8010c590951a4352bb111f0c54a7a7a0ba9e502d931f56146c06c00ac80a62774941ac2555c35e1c43bb8b1e6df44fb88058d5011b8002771c54db912171018cc00456f00a10f00201c0389e008c5c31b180dfc7cde8a1082918092450c9308314b421c90c375540ead585fb481ef54c240380140dc51c5a211164584510651309993c00490482c842152341d27337e9d4e0145000924089ac38e8fd4903d187d4c7f03b4549fd5e86f2d5e1c932b239aefd8ebb162cef18e3b463028d88ab109c0013e173148d28a114069a4f89d11511f6d019cb0100de0283442356010054c294eb58a2b239a000d683948e27c36a7b6223e00113d2fa4ec61c4e17d1447c13f4c0514007531fc0ed150004f8d28a114069a0f46180227a7809d9df27e98232849078278a092d286958a28006ae189a98cc696079aa02369c099a60216c050fa9815358074d580d9986f0d286c3521b65c0103462065d03034e20a60022362c49de31c76cc65da318790c2c001ae13e9f0bc173,
0x1b880c6df018b780501d80607a125b00898c8150a28004ea30a4206a0de5a9591cd776c6de131f778c71db319768c63c39260000e7a9142e3c5dd8da4769a5018c9ad13e1a41b5ba0412d80f37e1ecd284f48207cc584331f32b56c6b83d092d8044b4e457558ca38202f6f80c3540473001138805971018b8e08f72833a7c1861c43bb800276f00a4840d49d46132332d57c52b571a11902a1450000ec033b362eac8e6f8724ced18c3c263eef18e3b66320001cf52285c78bbb1b48ed34a031935a27da90e21ed2081f31610cc8cf337f0d323cb086a00a1b47d31f32ae2c79d5b1af71c54d92226d4c684c20c40f424b60112e080bdbe030e20165c4062e3823dca0ce9f0618710eee0009dbc029210352751841bcb52b239aefd8ef8724ced18c3c263eef18e3b66320001c83a8cbc78bbb1b48ec64d689f6ae340351760185e4b71751c32143b9731c09e88b9712065bc6f8701a09e488a7756a9d55a273567620a95922276388938706970c7e4be198e2c79dc71533083134c0432e0083800276f00a39422d7409217b579e1c932b239af2185bb4630efd8ebbb6360001e0396c20e9a9b57e3c6b44fb196369f4680f69040f98b0866fe1a5919e663e4e8bb00c2e60e8b782b2e226a479619165824604a90c102420520d4014baa7e2f2911c0013b78051c1017b7c061c402cb880c5c7047b9419c3688d2f6af03796a564735e131f778c71db319768c600003c0720eb8f1ad13ee19c53196369f6c7d930e0340a080427a0038f319636c799131610c079a519b96e0dac3238b74081d9b17564734001ad13e9f435b7f0d2008a0a6e27e9b49e9e027677c001442851902a00821a7388592e21238c838948243400284f65aa32669251480a69a29742603887801e3e00de430b000278d58290a80101d8a000828d8880013c6ac520290185e4c496f30e5d53c9772725cd399712172644748d23f24d1dc8723c1c0143605f55a14732c516c680f9aa03a6bc2b39422ce3823b8805869c4138202e68c408a50cc6a4369a50d9740924cc37972833dc4063300115be0312e8184b802092408a7c38fd4c7f17b5786c5897bb5f6ac8e6bb4630f2185bc263eef18e3b6632ac4270000780e41d1ac13e0a00616f0565d45a171135218204840a41a80286d0a361813b4a0505dc1f17304b20c7b179489d4c7f3800276f00a38202f6f80c38805971018b8e08f72833b7f0416ec1b4b601ac585d31801ec982ccc61fa4342c0a50cd2e00832002d3001131a03f2e81871f0065ed5e06f2d4ac8e6bb362eed98cbbc638ed18c3c263e0001e0390749f44f9ab0e00a00ca0f6a08446720d29082ca39060114787a90915706cba93a20a42d48a40024914142470c690c3755309092408a3f52450cfd00407643c00a1301cc585d31801ec982ccc61fa4342c0a50cd2e00832002d3001131a03f2e81871f006ed98cbbc638ed18c3c263e0001e039ea49f44f9ab0e0d28140ac8322848300862a0a48493196a242122e3b7027e949f26f8361070190d8015088ce41a521059470d61da8f0f5b120f2c20ed8365d5a68756903dc85a538a20ca261332780089d828282306ab883aaa190a28002867e9c0013b780500203b21e0050980e27e10e278a248e18ea984862c2e98c00f64c166630fd21a16052866970041900169800898d01f9740c38f803762c59591cd0de5a9db319778c71da318784c7c0003c073d493e89f3561c1a52450500ceda88f6f0142580280d8015880d30d61e20a07cb16116c006520c021a7887688218858e22122ae298248901a5c1017b7c060868580080ec5286697004087801e3e00d591cd75ac503796a768c61db3190000e4a127d13e6ac38246aac4ec140022760909e8328a421e28075282306ab883aaa19122012482391238634861baa984827e451a58276a81c9a70456980f1ad0f1b0e22ec80dab141e2c4076b2c58835005,
0x12aecefc39260009ccba951495e1c930000e05cd3b94a381e1c930004ea5cca29bff0e498002732e650492bc8616002668a524ac41e430b000286e84cc26c491e430b0017404f924378f218580099827c9a8dc784c7c000a198d7286e067784c7c005ca13e19c7ebc263e0026309f1fa5a5dfb1d00130852933376efd8e80014371c918a977ec740009fb8f30c54923778c70004c114a48848bbc63800050cc0b8824418bbc638002e209f062089de31c0013004f8222ceeed8d80097c29490837776c6c000a1b860dc7e3bb6360004fdc397e3f1203b86340025e8a522e599db3190012ec529160f2ed98c8001432eadf079030ed98c800b7c27c0c03076cc64004ba13e0c0333b46300025c8a50cc169da3180002865c5bc0b4051da3180016f04f814020ed18c00097027c080fb766c5c004b614a3ec26bb362e00050dbb09a071d9b170002865b81c06cecd8b80013f6ee5b83661aec58b000968294891ba762c58000a1b72408483b162c0004fdb996a240913af62a002590a51fc131d7b15000286db84c242ebd8a8001432cc7996575ac50004b014a39025bad62800050db50960bdd6b140002865882f11eeb58a00013f6d65888f05cead2080095c2941701b756904000a1b6606c29bab48200050caf0a6459591cd000e52e88d208eac8e680071d72c238f3564734005c6716340162b239a001c45c50580d1591cd001709c383402eac8e68007056fc0b81356473400380b7a04c102b239a002dd37f04027d591cd0016e1be89f08cac8e6800b6cdec23033564734005b46f20cc0d2b239a002d9377034349591cd000ddad98690ba9fd5e8004e49e13a2764f49f02e81d362c48001aa35c6b0d31a23486a00e80c2f6af0001782e85b8b81722ec030020a36220005209e1400100286f2d4000350700d80142837906760032db511ed1106cb03304e8011410bc4f4194500eb55437a460dc4fc8a34b1441b00286b0a49f061c8516a1c48f3190d32189c83b00c0f424b601129d46134c0432e0083800276f00a34e04d2e81838202f6f80c3540473001109e008284208a51246b0714640a8514002b239aeb58a06f2d4ef18e2b109c28d88bb6632ed18c78724c0001cf52285c78bbb1b0ca081bf051b760dac302796c079591cd766c5c001ad13e9f436b4b144a4e922df42082610a5d0084f4860ba62e0f99327a6403a18e27590622e491b991812a443040d4014368516fe082dd836b0c09e5b01e6941b9238694f830c388779081a93a8c270004ede014708842e023f7100b2e203171c11ee506713c0105084114a248d60e28c8150a28000de5a9591cd766c5de131f56213851b11778c71dc31a768c63c39260000e7a9142e3c5dd8db190d20089e8322762be28075282306ab883aaa191220124823912186e27e452a98480760192481147ea481e8496c0226320546980865c0106a808e600226b450a630fd13c0105084128a00052892784c7d5884e146c45de31c768c6000039ea4508d6a466941b872c5b17e50034b571a00ec0334c0432e00809e008284208a51246b0714640a8514003b4630ac4270a36220001cf52285c78bbb1b63291c348a289c10da581e27c1065b81c766c5c00039288508d68a10828f5ca8cd70c501bf0cb6f03a5bd0ca35c07438a33352170d386834a108d185799a4965f16796c3ee591229605963d137148011871a314206dbb0d255a2115589d5521cd5389cb64628d5829b388304f8284f871c1d80607a125b0089362c49e430b776c6dd9b1775ec55d6b14146c45d5a415647355884e0000e7a94652ee6b0710a289c10da581e27c1065b81c1400104f86914a248a2800766c5c51b1156213800039ea450b8f17763691da69406326b4348f69040f98b08663e4e9bf869916580350050da235c3834b863f2c711297c331a90e264665aaf8a56ae3413e0c30e21ddc70477100b1c101770004ee5067,
0x10651605245207b14051b54046d381334c043300114ba0612e008145001d4c0a80035a5081b89f1202d0ba087908148350050da224bca440e237d3b9554e654d3c9114ea80ac8156b143bec41527100b1aa02370405da702670004da6021b880c660022b7c0625d030b780525c01013c010bb8651421045284e28a003a98150006b4a103c4fa0e44489fb72241be0d896843ac20ed690351ab88927e451a58a2076019aa0239800884f004142104a2800ea60545284e0006b4a103c4fa0e4368891a0e287d5c715364889cc20c4000d6a7d13e1b5ab8890185cc1d16f0565c44d48c095218204840a4000bb381706e24bc1740d621cca31a49c91843b7b46cc5c7b06a00a1c46fa732a69e488a772aa9d4aa5834021b45158604f62877d882a5640ab27c112dfc105bb06d2d80f3475d2e1c1a34a22912d31dc31f84f8014be1984f4193521ae4ec57c500ea50460d5a1d755c41d550c953d5003b00c5dc32b4c0432e0083800276f00a34e04d2e81838202f6f80c3540473001138805971018b8e08f7283389e00828420945001d4c0a8a509c000d69420780e5228750185e4c31712065cc701751c25bc6fc850ee000bb34d7029d13b2784e41c46f80c2de0acb889a90c102420522e6094350059063d8baa7e2f29100003a0780e4bb381706e25c7b866fc9f4363170e03d80616f2e85cc1d1710d65d53f179489230240711245dc32b800276f00a000ea45081c89f27ee193e0890185cc1d1754fc5c4e596f2e9230240711249f413d8755e5e49327a693c7c3d1ab31801c8c2af2ce5dc32b800276f00a09e00828420945001d4c0a8a509d2d80f00035a5081c93f696e192331610e62ad99a33560a40030e13c6b03700821241885a5920e4c20c8a183a56c0210462a53ec28d86fa27edc890968439a40f763433c86a578985f2ab0876324a5888f82744562992062e18d2306e27e452a98486960788780196e0d990204e3e376dd0204f4175bf03f2824b539941904094b900c2e23893b955b2036d3c8704ea26c360050d6128ba90d2de61c528666980865c01069c09a5d0306a808e600223580a01d80607a125b00898c8150a28007100b2e20312f2910388922ee19400039ea45084fa7c918120ae002017094988090544205041b4b401c03800e3cc858b10c636010820d46ae189a490e9862a65a890b8c342dc09f7146e1be11d27e72e471e5900614d60280760181e8496c02263205428a000bca440e2248bb8650000e7a914213e9f0369711c4030ba90d2e242cb990a2de39e4691f90e47a428772f2945c0013b78051c1017b7c061c402cb880c40017613e9f0388922f2428ba90d3a30c48cc1a2b20080580509ec584cb2d0c32087c809127264470701869f48237f0416ec1b3941a52d80f5d0248d283709e0094d14ba47124284208a509c84c0710f00201c03b1b0ca6b071275185c7c1c4640a851400000073d48a11770ca410380054f63b8368a2b143bda70269740c03584070405edf01890e4300017735ac684fb4b4fa4105106c00a9f06187123f2309db20299570d7b4a2291645893e1245042f93b15f14843d5719e0ec0303d092d8044a75184d38134ba060d5011cc0044e20165c40621ac20487218e080bdbe030278020a1082294271ac1c51902a1450000001cf522845dd8d2471243eac91130d80153e0c30e21de4206a7163418c06fb8e2a6aa07598418a288326ac5389e00207a125b00894ea309a6021970041c0013b780504f0041421045284e35838a3205428a00000039ea4508bb86a48e4e8a013e1242495884e0006b45284e38eac427000ea49f0d61680acac8e6fbb5f6000521af0acd0fddafb000abcd69672dde1c930004f65e4931c6f0e498002792f2598e2f8724c0013b9792ca713c39260009ccbc95f185e1c930004ea5dc6124cf0e498000704f25d4ad33cf0e498002772ea56125f8724c0013a975,
0x111c020839c821281d96861932239ca0d2ba04904f0d821e004868cf01224f8f838142136dd0206fc3e64189962e350000712ee429870d70140e4328371e450cfd13b330d301083d06a6b00eb4355469c411a3102294331a90da694364b111f300114ba0612e00809e1b06bcb85b20346ad5237618d11cfab1b442c3c5db1943e008058051af48cc852129345c8800912601c0383b00c51400753013c7c1c0a109aabd60dba040df87cc83132c5c6a5b4066de0da47d212000389776208446304e148010d606e0002818709e1b0138520043581b9878bc13e492098e3ba23488400872a2388387c9301848583982a34d9604f8361d087801a68a5d0980e21a33c04893e3e0e05084db74081bf0f99062658b8d40001c4bbb10a2c0146b84e148010d606e13e491878bcba234a0992e72a238851759301860d0f565813c0200b00687a8f8cea2e441080d714212eda0336f06d23e9096223500380721e0069a297426038868cf01224f8f8380001c4bbb171a84e2409e36282858921c6ec3198c2d883041a0b12f61e8d29028f2100210701920e1f10694841651e4c06182a34e8f0f565813c0200b0065660d9752162200380721e0069a297426038868cf01224f8f8389040f9888d40001c4bbb1742035c271ac0dc2900209f2482840ddd11a56c80d39511cdd8634980c2c3c5832c09e010058032b306cba90b1108448380700e43c00d3452e84c0710d19e02449f1f0700003897762ec446a1004208240071e01043467a3441c0650594720e2c106948a3c3d60d9752162210890721e0050980e001c780431700ac458790c16043d07019a2c2f1058de8262510980e001c780400561e841061071600650796c41a3fd0596b4260380071e010840858881fe4280420c0324243da0f468434ea9074bc844f9a0b5290957152944c01057a1301c43c00b12308c849d809126c4084b16133c7c1c1760185cd3c1794e45c53897521a5bcc3c7e5ff1f0da30e18d23984c821f32348f87010ce20165c412330411b55148e2c6837f040d2c0f37b08cde419b7703571c91dbb09b2dc0e5b70996d425db30362800209f12050cfd03d1104ec1245207bd4c0a8a509c000d6b4f2800dc430ce42086e8f21e41aa640100b416a6003807000c3f8f3176220218980415e04dc08a8b7816ac483c972086428b569a3c98c98b6403a2460db00a5dac887262e0f98f93a62a4e1889e24f830c878012ec0338fac22e60953b9502e2260b787e4e6664ba87f4f23c24183fb0e1464091d8fe29e3e88ab02142458c0b1e2353a89b0d8014358862f2911bc833b6a12dbd846b6e131be89fb72409bf820b76135c3834b860ddc402cb88246608236aa291a581e96e0709d8241400104f8902867e81e8888a40f7a981514a138001ad69e5001b87010c3c9a602163221a5c05a6468198fab6b7a04d3d05db26586c79607029f93c95a4e6546471889141fd8d0cfe3e6f58b8632e803123012aa66a8b79744862aa2704327c2bcbb8c34ee5553a9542e60e8b886bb2036a4604a4fa2892481147e64d22883aac5752090570e0d2e1837716342e39237100b2e209198208daa8a469607a5b81c2760905000413e240a19fa07a2222903dea60545284e2f2910001ad69e5001b8700d621809b814fd6f02d1740192e41096f4a8d342d93c0045140038706970c1b9794885c435973075230251771869d4aa5901b4e20165c412330411b55148d2c0f4b70384ec120a000827c481433f5d4c0a8a509c9f45103d1111481e80035ad3ca00370e01ac9f0af058e246d5c4123644394c1046d54521410be4ed06c5207ad385103b00cd14404b105ed2c0f4b70382800209f12050cfd75302a294270000d66b41e0374fa2880113d1604fc8a4581480ec0314500050cfd000ea40f01bb4a274501aa8a402ee0c3c5be0f362c22cbb04c000359ad1429f5a70a20044fc5893b0485042f13d,
0x100c0dc069433f40f40b75302a6b00197905c1c40380013e1b407836b740825b01e6fc145a509eb0c669a6021970041a70269740c1aa0239800893d05d4ee5613a89b4f21c1399516ae18a618a9b8c341c51b891c620a09808ae6b1a98cc97e3f2e103470c9f8ba00f2e23893e8892867e9c0013b780501c00a07a0581d806ea6054d600306e0343880700027c36b17020020859792125e0839778624640100b00a13e9a29721a33d0980e21e00596a6f0124af8f87a28415003ad98ca1258c9ee6980865c01069c09a5d0306a808e600226c050e6613528a003a981535800c0009f07a058cc4b111e4e8015b40664fcba13d4a8504e63784ec5b8061730752302427d1125dc3283801450cfd4ba060e3823dca0ce0ec03145001d4c0a9ac0060dc0697905c1c40380013e5d0b803c01e7e81e849284242322f9ea6055b014335800e6613500027c1b80d0c69180955335490c5544e0864f80113d3bc904cb9410be4ec122451071788e56245d1481ed562bad6878b4e08b658b1d8a11924c9e4870565b806171135210189750b6d2c13d870a21b00286b0a45dc1f17304b20c1db7f0400d8055bb06c0e4144b601a9f0b42490225140003b00cc585d23f52450cfd753012c680fb1801ec982cb2002c4342c03d0abc7c019aa03b3187e9a50d86a4369a31032e81838202f6f80c1a71053001138e08f728339af0ac294334b80205e41707100e0004f9ac0062ca2f11c274291ad0f16a81c8a085eb2c58ec80db8a028e499e791a1ada603c2e0032c40a82de39dc0013b78051c402cb880c5c7047b9419c1b00a0720a01d80607a154b982569609ec38510d8014358522ee0fa4183b6fe082dd83696c0358b0ba63407c868586400598c00f64c166630fd4f85a3a9809e3e00cd501d35e1585286634e20a6002234a1b0d486d970040d18819740c0ba85b2f20b83880700027cd648406218d23012aa66a9218aa89c10c9f05b2821792286448252e280a3aa8359a70456980f2c508cb102a24386090a2d1c0013b78051c1017b7c0611fa922867e8a28004920441b00a0720a01d80607a155a5827b0e144360050d6148bb83e9060edbf820b760da5b00d62c2e98d01f21a1619001663003d9305998c3f53e168ea60278f803354074d785614a198d3882980088d286c3521b65c0103462065d0300e201c0009f3585d42d8b42e821e4205270004ede01470405edf0187100b2e20312f20b80009f2ec1ac2905e28016e280a327e451a70456980f1a58276a81cac5078b101dac388bb20368350050da0fdc0013b78051c1017b7c061c402cb880c4a19fa28a0013e16806c0281c82807601ba980907a155bf820b760da5b00d62c2e98d01f21a1619001663003d9305998c3f78f803354074d785614a198d3882980088d286c3521b65c0103462065d0300e201c0009f35920c1da440e201c0017905c1c40203b06c028d501d0720a232054b120f2c8872b2e3c4d68262867e9a69866aa9ddada7b69e9d01e9734f25993b9654e657cbc00c2ea434b890b2e6428b78e728a0001d8069268ee4691f90e47a4287735e15ba9a4271c11dc402c34e209c1017346205c001314a198d486d34a1b13e092b9419ee203198008adf0189740c2de0149700404f02e2ee01c0007100e030bc9e12ea398b98c52e2310b78b38f48c9bb81a686110d613fb6606e57853140010d785614a0b8d58292ee01c0007113c0b80e9a916c69c649a519068c639af2586b4274ae05c000389aa14a0b84a4121784180430e1ae42c1cc1b0e84243d80401683c5c803432c406351f19d464a3517220840473171a84346790f00201c03809127c7c1c0000e25dc0381941e43d069444167be8b0bb00402c0284f65a1864c88e72834ae812413c01052a4335e7a2d98696ee8ce3d13761c35c8588801224c03807a68a5d0980ee3e0e05084db74081bf0f99062658b8d40001c4bba10,
0x12867e93e0c34ea3081d80628a003a9809e3e0e0bb00f356034388070001ac1e01402c5d0062460245cc969714aa5bce624518290c952412025000a27d1440d80523f5240e4209433f40f40c00501e924089450000ecd3f5302ad2c0f34727cd14403430892dc0e4b31e72c417caf0a6280020a54866b0c51af3d16cc34b7705b1ec0817905c27c019ab01a0003597601e531230ab642410840a021a33eae1ad2742900482a6a808e0da5a9802458d0eee3e376e282c62e6693d05d71212ac388b4ee5293a94591a0ea410252e4030ba8602de0ad3c99f4e654e43040b141e1c1017b7c1e65d8262e2051a78866fe082dd84d4fa2881b00a072104a19fa07669c1e81800a03ca2800ea6055a581e96e071a393e9663cda28809620bda184495e14c5000414a90cd79e835862ad98696ee0b63d8100e201cbc82e3560344f8030001acbb1400282bd8b134624991881320124af8f927284009871f528225c9f87d27a2589d89589c2fa252ea89035623035000d09a23466945100203d0302c0868cf62c4d1881320124af8f927284009871f528225c9f87d27a2589d89589c2fa240d588c0d41e00f6861125785368a2025882f69607a5b81c14001052a4335e7a0a2800ea6054d618ab661a5bb82d8f6040d580d13e00c0006b2ec0140780f2867eba981535862ad98696ee0b63d8103560340006b2ec0141e00f02c5d0062460245cc969714aa5bce624518290c9524120250007a7d1440d8050390828fd492490225140003b00c6b0c50a0008295219af3d16cc34b7705b1ec0817905c27c019ab01a0003597600a0f0a175201e1753c95a4ee5613a9574e65453db582f20b838807001d48359752829f1238160ba9dca527528a5c8061710289e4cfa732a69ec079750c05bc15c860816283c38202f6f83ccbb04cd3c4327d1440d805039082280020a54866bcf41450000ec031ac3156cc34b7705b1ec0807100e5e4171ab01a27c018000d65d80283c285d48a000f1651788e13a148d68a13540473186e4c012372c23dc5058e3cdcb8909524cf3c8d0d6d2c0f4b7038280020a54866bcf41ac3156cc349ab01a27c018000d6dd81e75206e500b8814110428042113e8434eb9071580256a90925f4ad13c2734d06450c17438c8d0331529ec4d565932c3614dad835fb238f2c8030b1f84c1700185cc12c83117618cd31601e43c00f1f1badec235b7098df44fdb9204dfc105bb09ae2c685c72465bc159750c12182038202f6f83ccbb04cd3c430360140e4209450000ec031ac314280020a54866bcf45b30d2ddc16c7b0205e41709f0066ac068000d65d80283c285d48a027b01e030ba8e62e6314b88c42de2ccbc82e0005da3d81015691c3793a1e55506b34c0432e02d5bd026420043810ec41c3e58933d05469b19234c44078360140e4208a00082942703b00c5140010f00242c1c90d19e0241541b0e9c7c6e89f0060003597600a0f0a17522809ed8b1ad01e246e282c98208dc484a6aa2924683a2762c8b900c8bc470b89856b450a409b598c372c214fb9611d8a0a171e58a0c0acb2eae88300864e2148487b21e0048583941e2e68f8f421a33c0482a8361d38f8dd6fa27edc90269607a5b81c6343bac50782de0acba86090c101c1017b7c1e65d82669e2185000414a138bc82e13e00c0006b2ec0141e7522809ed8b1ad06ec440782913e00c001ab01a03cbb865070028a19fa07a0581b80d07601ba981535800c0009f0060143680f0d61483880700027cbb00f0a0de419d804016d447b102340109ecb03304e80113f15490809247250c5c0824129a4f48414130157c52c5b17f15cd63570c4d4c664c31532fc7e31833cc68775c61a17081a27a0bae28dc58a119620543864fc9dcac2732a3238c44870c12145a17401e9e4381711c49d44dcba060e0009dbc028e080bdbe030514002490228fd491770ca9143aa7d1120e00503b,
0x1418001775533eed28cdb1707d61981246024914ffa413fa90cff56945ed850627c2d16751eb862812f890b7a1952c87f3781d32c07237e1972d87dc640a8514000360140e4329760185d527b891d5304911734745c512b831712ec8b16f3c8e045bcb90cc0ec0323f52492408f53580e54669ae03a68c2baa713869c342ab13a694212a90e66a42e2ad109334928a40082840db760d36c8c51ad01e1b0029ab01a1c40389f0060f40117905c000a1482000051a7045b1404e4390c6360413e0c32ec030ba87f2e6094b88982de1fa458c09060fe3f8a78fa2281b00a70e0d1bf8206f6119bc833072106e1837b76136db84cb6a12c5000428a0001d80614a13ba98150e201d3a80f2f20b83600507a0084f803000508d680f0bf1481e94010c0001b9ad69e0503cdbf02f2ec13383118d3c77a7c1865d8061750ff22c6038706970c1b97304b20c1fb7f0416ec269711311fc53b7b08d6dc2616f0fd1f4453790676d4258a00082942706c00a9d40787100e27c0197905c000d6c86b1404c55a470de4e8795541acd300848516a4205031927a0d8050390825140003b00dd4c0a90d14cc3c9bc7b460ddc0d5b3036014bb31f274c5c1f3152705d80648123adf44fdb920443c00f1f5849e47858f11a5cc12c8307e9dca85870a2dfc105bb09a5d43fc8b180e1c1a5c306e9ccccd810a05bc3f47d114de419db50965c44c47f14edec235b7098280020a509c0f40107100e1b00289f0069d40797905c000a11ad63604009b811516f02d5890792e410a7c1865d8061750ff22c6038706970c1b97304b20c1fb7f0416ec269711311fc53b7b08d6dc2616f0fd1f4453790676d4258a00082942706c00a9d40787100e27c0197905c000d6c846980400114112e4fc3e93d12c4ec4ac4606ad0c224af0a6280021450002942775302a6b00a14302027c0180007a0080113f1624f4191410be4ec124582bd1408dc52458d54ab34d2a4d3c77a7c2d05140075358164583d8960762d1cb9519ae247538116ee0c5c1ae03a6a42e1a508468c2b9a70d133492cc12452ec8b4b90cc290020a1036dd834aad108aac4eaa90e6a9c4e5b231450c0807100e1b0029ab01a27c0180007a6b00a22c8a6995a78ef6364e6c5a3990e6d9c18b82ec040d701d8f4344d485c34a108d185734e1a25d916afe3b0520046866a05081b6ec1a5568845562755487354e2722317a4f85a2d918a61c1b8d6814ea60278f9270d8014d580d0e201c4f8030000f4a1810160c409930e3eac58570040311206ac4606ad2c0f34727cd14403430892dc0e4b31e72c417caf0a6280020a509c918b910d19e02495945001d4c04f1f24e27c0180007a50cd68141361c40386c00a0013a80f00a1c40386b01e00036005160c409930e3eac58570040311206ac4606ad2c0f34727cd14403430892dc0e4b31e72c417caf0a6280020a509c6b00f90d19e02495a462e45080b03c02851400753013c7c1c17601e27c018000d603c7657e366d0cd43760d3118bd5b2314c383727c1869d46117601e0f00a14202c6ac0689f0061c4038000d66b00fa88716c20d701db26ae0d485c34a108d185734e1a2611336ae8b4520048b43945081b28005ad918a35a07d56a1755685954a1554e852e88d272a8f2cea0b6c2126320544f830d3a8c228a003a9809e3e0e0bb00f078050d580d13e00c388070001aca101626c280024cd2862942709f006001b05d035a07c0113f0864ecbe13d4c513cd5c4d5db12d75b4a336d21573464036191c5846036091b37e196df14037a1946b80e9a90b8694211a30ae69c344b61f72d0894b21fc290020a10376c8c52a7428aa50aaab42cab50bdd11a4e551e59d416d8424c640a851400753013c7c1c03c0289f061a751845d8079ab01a27c0187100e000359422806b00b00228225c9f87d27a2589d89588c2f5a10ecafc6cdbb069b64628d68a206c0281c865,
0x404f1f003d48000000007e81e8022840000075200049ca1000001c7c009a583a2b40400b210020018bb2163fe8b9444180000284f20e82886a09a68a5d089704260388780100eb918c86ae3e0e1968616424ecbb00c932592469b72ea93e428d92de790b9a3a2e2895ca8cd70a639bf0cb6f03a5c48ea6f4329c08b77062e0d701d352170d284234615cd386899a4966092297a45e5d91697219a5b0fb9643fa580e41480105081b6ec1a5568845562755487354e272d918a61c1b8d680f0e201cbc82e0d8014d580d13e00c0014200006507a9a61c1b80284fa68a5d0980e65a1864c96472a336669254168d483a0a6fc32e5b0fb6f432a590fe6f03a6580e470a63a5e91721a82508970e3e0e18b099904000bb00c2ea93dc48ea982488b9a3a2e2895c18b8976458b79e47022dcd701d34615d5389c34e1a15589d34a10954873352171568849721985200414206dbb069b64628d680f0e201cd580d13e00cbc82e0d801400142]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_3 (List.range 16) (by decide) unsat_3

def F_5 : List (List Nat) := enc2 4 4 (rowFun 4 f_5) (List.range 16)

def c_Kw_5 : List Nat := [
0x1000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000144000000000000000000000000000013c0000000000000000000000000000d00000000000000143800000000130000000000000050c000000000000000000000000000000000000000000001e80000000000000000000a140017c02c000eb800508a0c00282000000151d6000000ea800000a04000000004000000000000000000000000000000f200000000000000000005000000003f00000000000000000000004fe0004927e4fa0013e0004f60013d0000009e400000000750e99d23a200000000000000000000000000000000000000000000000000000005ec00278000000e80000000000000000000000000000000bd0670002a80017900073c000002680013b8004ec000000001529d47fa742f0000000000000000000000000000000000000001770009cce70000009c8001cd07c7302c0784e235d380000685d82b9334de2a000000000001371cb00000000175000000990004da000000004d8000000fe0004c400000000000000002e89ad35000394724e41c70009a4002684ce99932800000000000000000000000000000000000000000000d60000013200000000000000000000000000003f5319c64c49840026038a000e225f4bc00053a5d2600000000000000000000000000000000004bce1a5c0005cc0025b0cc1952d0914b200012a580005c800000000708000000000000000000000000000000000000d54ae958002554a8000e08000000000000000094d292514a000000000000000000000000000000049e938e024d000000000000000012612e496928002491a80000000014c00000000000001242470000007e000000000000562e25c0df80025a190b7a4600000000000000000df245488000001bd000000960002dc4acde1bb0004a80016d03e5b0948000000000000000000000000000000000000000000000000000000000000000000000000012180000013921128000000000000000000000000000120800000000000000000000000c00011000000000000000900000002a8001a600069000000000001270349003b80024c000000000006e800000000000dc8000000000000011e0000003a000344b596a2d213400063000494058fb0521d91f8d047c0011e88e02233c469b82d03391e167000000000cd476330000000000000000000032c26000000000000001f40000000014a0711d0f9194000000002480000008c0586dc7c1661ee3247b0f50008e40006236c8e11ba3646a00000000000000000000000000000000000000000000000000000000011a233000000b292300000000000000001190000000011880000022c00122000184001b50006d0909b33648c000000000000b21b11908bc000000000000022e000000000000000011680045858c7a22b2402280016245431c449611485807980000057c3a8a3452289142270000000015e000000001b00000000000000047c000001e40000000044c894aea240000003a0000005707885435e318d711e00088c00222442880d68000000000000000000000000000000000000000010f800000000780a1000000000000000000000043c6b10e8c54382200000000086cd58ef434000002191408610ba160000000000000000000000000000d5215000180000c43520a0618182b6000d41a7184090770c100000000000000850ad0000000000000034c000000004268480021113e0000015923a5608e1570000008d9a5348000000000000000000000000000000420558d189e00083c00000000001070ed2aa3000000041a688000002a83b0000000000010620b342000001a00002743984b0a6078a999f1d61284e0390000000019e2340000020a33a8240019c4105485f8000004647511833609c080170320480480800801c0280e,
0x117c0000000000000000000000c3c00000000000000000000000000000000000000000000000002a20000000000000000000000c380030d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c32e000000000000000000000000000000000000000000000000000000054000000000000000000000000000000000000000000000000000000003920529e5385ea0400000101996616c28ca9940000018480061000000000000000000000000000020232653583b0617800000000000000000000000cd82b04606c0980b000004540000000000000000000000000005febf97e8005f8bec002fa00000000000000000000003242ed7caf85eebd8218ba1d22e4742f55e880579af2400bc4001ff32200000000000000000230921202104122839c730e510e5305c2f03fc7f400000000000001903f87ecfd1131c838c389f916ebbca5aee006bb40a80031e3881c1125d8bac8880d5d4ba574000000b9d732e55c8000002e3026008050000005280300101e0000001b5c400170800000000000000000000000000000000000000000002e0000000000000000016f800000000000005bc00000000000000002dd00000000000000b7000000000000002db00000000000000b6800000000000002d95b0000000005ae0016b0000000016aad400000000000000b4c00000000b4968800000001681f859eb3966acc10c000002cb0000000014910a00000000000000000000000000000000000000000000000002ca000000880000000004d8e100000000000000000002c9590000000001c00000000016c0c84d000000b1c0000000017c1b80021e0000005e0621c0000003ee00000000000000000003ec1bc000002900000000016a0741b000000210000000000880a000060000000b404211c00000000b180000058a51c870000000006f80000020c232c400000000099000000410401660000000005eb0c0009807ab080000010200000000582379600003ea0000000000000000000000000000000000000000000000000000000000a300057e0015f145000000000000000000000057aaf0000000dc00000000100174c70000004340018d000aecfa0005740000005c1647cc001f200000000000000ae4000000007c400000162000f80000004304bab80000b95b89600016c4a8000fe0015b02d0787bcf710b00000000000288428000000000015a800000424a1ab4000630001ed000000580943d8000f5800126acc001422100015905206a000000005625055800000000000000000000000000000000000000000000000000000002af0000006e800000001571070000000000000000000000000ab400000280ab1558003161f800000000629552a9550a9c9f8003120015306d1b8a94002a400000000000000000000000000000000027ca8d510003102bc2d0000002b950aa00001f41029f1b661d4f03b08a418001ea53a000000003d26180000000000000000000000f40000000000029c000a6c828da3ce0000000030aa68001e6000000001043ca0000000015a000f20000000000000000000000000000000000000000000000000000000299000a606ca973c6000c21e252c0000000000000000000000a540013d3c2a50f00003be40c00293000a4948800000409481de278000000ac51e0000028e3ba000000000000014680000077146000306000000003b660836051276768c09800001f03597f0561649d06a0f600000139000000000000004e0000000007654580051400000000000000ec17e000a24be937000000000000d24d86c000000000808ab0000009a8000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189207622c400000000000000000000001030000000000000000000000000000000000000000000000000045ccd19900000000000000000000000006600000000000000000000000000000000000000000000000116]

noncomputable def c_K_5 : List Nat := unpack 11 c_Kw_5

def c_P_5 : List Nat := [
0x1392018359ea0da7be3e95c90c8ad889d7634a2e0a0be83e2703794a0001c1bcb822ee41c049c802c83cfda0d3f482cfca1300a0038f21021a71c8920e02c0243420d1c682c7141323084c02800e3c8418710b29801c8591a212690839a386278c0100d00aa41968616426ce4c8dd91a630360060d61448698f8f64000494ca50920bb0112ea6b9c488f982264b99b02e26b5c188e9761b8b799270218a5c8352f26453c9d34ee7493a9d14e6742ce9c672a4a66688570c49a5f10e6fc2365b02f6f432a590de6f0292580980e21c45203200e03887800a6893d098050de528bd99356466bdda9975ab35d7ace766b41ddad4790ac9da2d176cb49de2d50006bdbbf1e4224000306d3181ac28c8c3651ecd706f294001bb8707105d4d70060da2543585190828e3d8c50de528003770e0e00b99b000c1b4f786b0a32188fc7b35a1bca50006ee1c1c117135a018368950d6146420f28f64743794a000ddc383802de6481327d3229ec5d27f4fde1c880000e09c93a2764f05e4c8807216460848e920e45e090d721a63c0200d0125300190061c14c0380e21e0028b96d0006bf8f2118f65dc800060d67c4368959166c2420c663e7758c05084454e0e84a21801c8394c21264885a010e21c5c08629720d5c312697c438520324164ae8c9bc41a90e8d9bd41e18e8f92c0de529ddad456466bdda99768b44001af21c844bb80929801c8695320e53084992216806119dd01003401900a2e5b50801641e94906a51416940028aca6893d9686163c6c18b0a26244798815c61c14cbb0112f2a010980521e0000380ee3e9fd3c9c94ee7213a9c74e6718ba9ae2e6314b89ad2de4764cabf9147c64110a8fc62e3e1eaafcac63d0510d401836ac02f664c3794a000ddc383796f6dfdc3b94b3a7180390b09241ca610932506cbf00801a00c8010d3f745c9500701c43c00000e3cc3d8b80441483107a5200e424ce10729905cec00801a00c8010d3f442c71d1737601c0710f0000038f30f6260110520d4a275e0a0be01003483007006400869f9216388849f8a2e6e80380e21e0000071e61ec440220b4a005908a5241e94506a5041693c00212a6893c1327d3229ec5d27338c9d4e3a773909e4e4a7f4fde1c880000e15fcbca803229f0131780229ec7097706fe1c8827f4fc5ecc98000e05b8b81722e89c93a2764f1c7d3f99a562c1157b0355ac0955b01552c0153aff35cc195aaccf76a67c3910000ac8cd2e5f0e4400027f4fcb93c39100005ecc9ae3f0e4400006f294060d48f634ec24d299434664e5702e14800c5085d13e086e1285b7aa095619a556a0154a7f54e9f957aec35605158aed35a00b8f00c566bb8d794aea4440d8acb7567dc51ac2776b51da2d156ab3000787220060d38c834a650d199395c0b85200313e178508b3352bfae2a86b74a00d794a35a008d5814e3c033a911054e9f954a7f362b2dd59f7146b09de2d5766b43dda99001e1d55a800306947a9a33272b8170a400627c108a11046a57e9a75f76f540db64fe6bca51ad0046ac0a71e019d48882a74fc6c565bab3ee28d613b45a2ebd677bb532003c3aa94fe0ba578f414800cd101813e2d050881352bf0d3afa34abe6dfa84b689f8d794a35a008d5814e3c033a91107567dc51ac2362b2ddb2d275ab37dda99001e1d53a7e5c18a159000790ac96fe28564001e12d85bd8a159000780b5d6ee28564001df2d65b98a159000778b556de28564001ddad45b58a159000770b4d6ce28564001db2d25af8a159000768b456ae28564001d9ad05a78a159000762b3d69628564001d7ace5a18a15900075ab34fbe28564001d59f75d3eed4c80056ab31747bb532000d8acb5cfeed4c800146b0970fbb532003142b259988965b0e26b89566806034d094ce2759dc780603a292dd9596293efd488806e5c4ea9617865d42897361b59f87568e1f5a98856b62b5b0003dda99,
0x127e08ea983a89e1101c004076024a280149204ba980c001c7884b17284d35a50362800f11a02248c03c1ea0348a121218474821051f8404920480075201250d1496d42005a8b0d741a1c2098e92108d5079704166fa0e97fa4260109805001c780430f00ac60b691721226e090aa8344e00031761e438860034340101c9e707a612251a588e46c0034268c0e81b13d3500209d89e27e08e248d989e1101c00407a164a19a827a05c003446940e8a234d6300d8a045131c0209d85f27e6a8a19a828209c9e8178a42ba2c13e8a007c0014469ad55a7b1806e5940534d2c26b00c48512c6bc191a71a268c2638002a2941a9a90ea69467cc006d2e80e5bc0432e0099b1597eed4cab2334ed168bbc5aaed9690003541c4bc89f2b6a0d8c8fa55c6565c83514800c4f96514225ede17bb64245c02b76ec24a42a298f656d2300f69a07da190348a44d218e64823951f8e48b086a2882788e470a011807a53524812ea6639da2d1146b09d59f7564668000030e25e41b9ab2306d1aa2a791a636ae25f71019d900d2b8817a60036564669de2d50001c4bc8373571652389f2ca6058d0d083e2725d01c20c01c4f165216531878aa82645d0885521a12a9007b8381a98c23621e0038f8142128d1db2d200000c3897906e6aca011800e42c8c10722e0008710821904c8b807216460839178242a98716521a12a0e23513e04e5c82821e0038f8142128d1da2d100000c3897906e6aca031846c020a195827e55c9e91b27655a2310368456e3d0926ee246d989714000c5282e95e594a2801ea66395919a7567dc51ac20001c4bc8373565004f30e2ca63c860070121408585220e54887800001c78843188388d4e3a1131e0038f00821a63c041432b05048e13f2ae4f48d93b2ad11881b422b71e8493771236cc4b8a000627c098a505d2e4144af2cac643530f1550740ec131d251400f5331cac8cd3ab3ee28d613b45a2000018712f20dcd5909468044bca382ee184baa372e68d8b8a352de8d0bd993000cb5b0c9845a00c5094614a2165a0cb9985ad8a1376582b29a24f4260178f814146b09d8acf790ac8001ab83227802a2b01a014ec8030d40000341c0114818ca0229e4e8041430805047213f16e4f4fe945003d4c06000e3c4252323f40203d23a6848a99d21a664829951fa6400092196d683f6018368b10d6252450c790a5803794a000e19c08702ea7e80306b1281b4a14852bf1f87886f294001bd3810e05c4fc8060d67cc3683b91a6c6410a10de5280037e7121c0b99f800c1aca206d12724c9147c0e61bca50006f0e3c3816f3e201c869532161248499d20e46611a8e8361ea0c9370004398a31663c014a9818352494d38cd34a3e4d19233563de5f83096e082598459620fe5783c362b2dddad4766b41d7ace75ab35d59f7000c3cd71ac1427bcc8a795f09dd7ba755ec9cd7af87220000381793229ed5719561c594d501835a7a8d48f634e320d28f53463d25702e362b2dd59f70006bad90a53d49f1582026846da5702e7567dc005b214a6b4f51d6560809a6924358060d4b0a34a650520033563e84f81334e8f8d1a3d5529e556a7a14225cd8acb146b09da2d17567dc0031935d6cedecb8328018368950d6145c08626ec22c388719720d65702e1480c83794a768b45d59f7f76a655919a0011ea429af3ba01c858e22127e087800001c788310c41675c7490800f0486b90b22545c9510f0000038f1062180218780541e725290051aec585130e0a72088547a0a21a80306d39349123d172548380b20d37682c5b009391080d041c2a504c8b80701c84c0286f294001bb8706f2dedbfb80704e10bbf1e42041cdda5100a35d8911e61c14e3f18b8f4144350060da72692246a2e6ec0380e0de528003770e0dedc03842efc7a0941d8420210520d37603401a8c00a5fd8ea2d63231a44ab890a254003807085dc0341d8420229286d,
0x12ea6300390d41c425051073410a54ac213b843c00324480c70dc71f0292f0facc458ef016bbb85a60000489f2146acab8112ea8a0b8a272de898bd9930005d8bc1729065580413f1884ec6014104e4f40bc5a0fb138f4c5003e001a5b4d6ae510a1037236020a091c27e55c9e91b88c40c9d95606c0101c9408c86b0a1a2928a0041d8096c25b1a423a6846d81ea04ea6008d601834e320d594e99a2165a2c595c0b8d798b346598d2a3b35259cd8acb790ac9d8acf7567dc0000996e2948180407236c1b81f6a60662b09f8a209e5f8302808f41ea37696040500036988d8d624614a0bd3e0264f6108388bc4f22e53b8e84e639d3a8b8076024a28012868a7a980ce3e0de3d0f062e5fa0d0496321ae0e052776b5051ac2766b413fa7ef0e440000092eec3c8589e96c5f80390933842c24c173b106cbf31223cc585147e3172088506a00c1b4c610d38e8448010f00041ce471f06e5d80897535c5c4d69733605bcc938911ee0c473810c4df846b7a194de0523761165e4c8cc11332ec374b906b2d817cb21bd2c04c4ae05c1c4388a40641bca517b326ef16abb65a4ed168bb35a0ebd673ad59aeacfbfbb532ac8cd0000126bcc580407aa701b903898566239560000e81c3436924ecab0072168308481d848a4a0e0506426cd8c8c691a6324289520e721bc0a49602608780021a71d08900e3e0dcbb0112de648ba9ae71223e608992e66c1c08629720d4b89ad70623a5d86e6ec22e5702e2f2644388711480c8bd99356466bdda997567dddb2d2768b45de2d575ab340000935e1b4c60082828849fa2027a87c9d9ac000510a1464358644bc0112e26b4b99b02de648ba9ae0e21c4bba4772a4a5bc0a4706239c31266f4329c086271223dbf08d6ec22cd70183523d8d38c834a3d4d18f435653a668859822665f10e9761ba5c83596c0be590de9602625702e148918d6a436c0501a793d8c86b22985f2740209e817684796280adaae4baa51c0aaa1952323e0700101ba3d63676d8c86b83c67e0e05261c1a08500782645c8799e21a3a88489b20e0e38f81a8340a80385807a8dca1a2928a007a99490766189fa382f664cd8acb790ac9de2d5776b51db2d2768b45d9ad075eb39d6acd7567dc00009694d34a031647a71ace2784f80993d8420e22f13c8b94ee3a13a8b84e639d3fa7ef0e440000096c2dddbfb7b70ede5ca17748e060d38d1346130d58283521d4d28cf9800da5d01c97004c4f0031427bcd7832362b2dde2d576cb49da2d1146b0bdda995646680030f6306b05224600627c0e0a107829417cbb0732b815cb719c28d613b65a4eacfbbb35a0001a534369c6b5218082766589eb0b000510a113e281c7885a4647c6589d00848e1949e817aa81f22801f000510a134d27c5038f10b6300dd1e807216148868ea21226c8383883a1ae0d02a21e0018c06562e0938f91148c03d22864aa6416aa07c06c0101c8444862192094b47e2de270234920481ea372868a4a2801ea65241d986000025a534d27e8e00413f1845046093d1da4ec604510b31386d000288509a534d07a8dc0306b0b41b483b8002addc48dbc1076cc4b8a000627c09cb90156241e86f294ac8cd3b45a2eacfb8a35840003827d35a2923db4c46c0912300faa64152188647e2de2702327c0209da3648a1912089028209c9e817aa81f22801f06c8d0a280149204ba980c14a0be5b8ce766b400071e284c5cd6b4a212c441e34d4680fc5000396006c4f81c68879a5d839a98351a78ae48c53e2985f890279d6acd146b09db2d2001c78a11ad148425888372768d81224601f54c1d2452260e00203d1b490c732411ca8fc7244f1825011a03b012924097530180038f10962e509a6b4a06c8d00413f1844f47693b1811442cc4e1b40f11a145003d4c06000e3c4258b94269ad281b1404681912200faa82b520aef8a205c9e00827653d1fa0148e09121971,
0x1768b45d9ad0146b0bdda99000024d6b1862c6a8a017e2ac5e4af1731472083f48512c000bb34a6fce04389c00225bc399731431f449c830761b00306b0b5624db1753f45c4fca7b3665e4c8943453d4c011772fc428039070710681530e0d104c8b90f0e44240e90d0950702837907d6d440b7b0f16dc4137f0536ec59b8704b70c2eb8002b6f041cb9014d351eb4b020280018a505f2dccf97b3261bca52b2334ed1688a3584ecd683bb5a8ebd673ad59a000049ad630c584f14048e1c0db30c2740213b02627a5409f8bd4e6640b70112e66d53e83d4f21dd3a8d628a004bc9914fe9fbc39102f664c007522845d8a034c48e1c13d1702e9624db0264eebc539af04fe9fbc39100001c13d2744f09f0b99b547a5048b34c0145c808cb81065d4639711e25bc39dbd02b22cf947f5671f4f5b810b41a80327d4d41b4a0d890af6387f5824d96009857e4d3d4c013102fb05503b1251505d04b1e27708c759772fc428039070710681530e0d104c8b90f0e44240e90d0950702834b020d0c15caf078ddc48db312ede41f5b5102dec3c5b7104e1c12dc30ba280018a505f2dccf9793225ecc9bb45a2ac8cd06f294eed6a0a3584ecd683af59ceb566bab3ee000049ad630c584f0704f66cd1f14113e4fc11a4738115c6dc4f08952cce14500250d14f53005c7c0d007274c383441322e428039070710681510d0944240e90f0e50702834b020d4c0ccbf060280018a505f2dccfbbb5a828d613b35a0000049ad630c584f03933800c5290314208051ac2766b400000913d2dccf82c0d801ac30330d67d13e0269326d53d8420e22f13c8b94ee3a13a8b84e639cbb18c6fe0a6dd84696c041a523d2826801c00407a0d01b9657284d1b001e6a8151a703969802ae8148998212600369740725c013076026321ac2868a4a2801ea6009969e48604688500720e0e20d02a21a1288481d21e1ca0e0500de5293fa7ef0e4415919a766b41e42b2778b55db2d2768b440000935ac618b1aa13e6300306d20e1acfa47a1e1264da8711785d8c637f0536ec234b6020d291e941340ddc48b94268d30055b3583740a44b8026278018a10786ac940a510b2b81583d069330b63423cad80a046435850d14945003d4c0130e0d104c8bb2d3c90c08d10a00e41c1c41a0544342510903a43c3941c0a01bca52b2334ecd683ab3eef21593b45a228d610000126b58c316a960e4ce1562e628e4107e90a258bc95b0e0631c0015b780855919a768b440000935ac618b1aa13edf8bb18c3385d4c6143453d4c0171f03401c9d31b3b7078cfb1e27708c75b275310a8aa90a00e41c1c41a0544342510903a43c3941c0a0000049ad630c58d509f6fc5d83818c0ca91807d5415a91489a431cc90472a3f1c914413a49024003a934d078c601c941340044b89642de2264914490c42c350060da670b99f87041e6df0b471019ee205e71c13ee509a2f2644bd9930de5295919a784b61de2d576cb480000935a6a84ff1e62cc618d3262ec1c0ba37e338044b895f2de2264202d90c2c2c4857b169c93d0bb48e672c382c55e451c0015b78085c1079b7c2d1ad04d98c3801c00406e595aa0549800d9a7039974071a600a97004c1d80907a0d1b001e998212321ac2868a4a2801ea6008bd993790ac9da2d176cb49de2d5784b615919af76a640000935a6a84ff1e62cc618d3262ec5e0ba37e2e41b4ce0112e2454b78bd4fa0cc9f0086948f49e8ef2826a49d85f8bc3722913dac6356ab92e28a004a1a292f664c00009ea4d35a7b5b62cc69930392ec5e0ba172b0c91cce0a648c2eead86c4f615da9819b100b65f86f0d801ae10250d6251c31fa90a58157914700056de0210700101b9656a81526003669c0e65d01c69802a5c0130760241e8346c007a660848c86b0a2801ea6009ddad40de5295919a790ac9da2d176cb49de2d5f76a64001ad2846a84ff1e630c7cbb070,
0x1776b51d9ad075eb39d6acd7567dc0000935ad34509a82fcd4c0cb47096d140db430560dc8e13f4700f51bcbf0612cc22cb107f2bc1e34b02028001cb733e0ec0494500250d14f530042941acb8248eed6a3af59ceb566bab3ee28d613b45a2000049ad69a2788e11721a3a88489b8241a20d02a21e001878f062e1d38fa7f2ec0453c9774ea9acb7873b1e16ec19088fa24e3d9079060ec360060d61693ba704e69bec49b82e66ccbc9912ea7e8b89f90e21c9c001570e095bf8296f61e1bc83e6ee246de083b86176dd8b3b6e20ada881b6625c5000313e04e5c80a2868a7a98022f664c3794a564669da2d1776b51d9ad075eb39d6acd7567dc51ac2000024d68a46981c8830362fcd6826c5f1400f4c44c621e4e8044570a172c2793d2a0504cc13f17ae3cf896e0225dcdb27d07a9e43ba751ac0ec04945003d4c013430572bc1e3450372c41fb7907d6d440b470972cc22b530332fc181713f2dec3c5b71045d4fd38002b6f041cb9014e1c12dc30ba5e4c8bc25b0ac8cd17b326eed6a3b45a2ebd673ad59aeacfb80035a509a60a10e05cac49b804c9ec212771d09cc73a7f4fde1c880000e09d13c27c2ee6d80390b0a44347510913641c1c41d0d643c0041a054c602bf1f1c2c5c2b27a36a9f41ea790ef6202d38002b6f041cb9014d34d4353032d1c25b45036d0c15cbf0612cc22cb107f2bc1e0a0006d2c080a53d52dccfdb34fa27c2f3770a361cf75c50ce1a8033893f01b41dc821429d4ff9af3bb21051c7b18aac8cd3b45a2eed6a3af59ceb566bab3ee28d613bc5aa1bca5787220000b98700126b5bf1b32fc0dc8e13f4700f51b83b01251400943453d4c010000126b5a5342688d19a934d3500183585c0da0ee47921904284b90112ee670ba98c2e2580b79f1714139c38256f61e1bc83e71c13dc1079b8c37ee185db6e20ada881b9443edf14714000e6384d9760e44f8316b6419a78ae2f26466180b8be2822985f0e21c9ab93b2740218b23d6fe0a4a082727a05edd91c8a007ca28012868a7a980214a0be5b8ce27e8e03794a2f664d5919a77cb59ddad475eb39d6acd784b61db2d2146b09d9ad0000024d6b4a69a0dc8e07f0d401ac98660da0ed3e0269041d13d8424f22e53b8e84ea2e1398e70de5293fa7ef0e4400037e62ed583838b2ee6700306d1621ac85c8a18f21c7986f2940003838370c5d4c60060d6510369429265923f0f10de5280007071ede8b89600225d4b01712be5ecc98002f05b8b917690a57c0414113e4ec4f4571b71246c8380084f4d4000074510a1342688d19a903c27c0d8bf00827621c9e8178b41f62801f000510a134d27c501ab8372768ba452b92e4559c38252f257ae185d6960405000396e67c4f821b7a055c08729041f8bb8bc564669ddad4146b09da2d1000024d68a46fc1c43900827617ca082727a05e290ae8a007c9fa38696041a703969802a5b8469740725c01313c00c508b328a004a1a29ea6009d9ad076cb49da2d1146b080000935a0dc525bb23804e5c80a13c67da696196c040bc1566947024107e2ee2f0b98a390a259da2d1000024d6871702df83900827e85c9ea16276854001442845022b8500062841809f3eb2f83b4bd370294a71aa238c789db1d3b908c75c20416428039070710681510903a4342510f0e5070280a3584eed6a3b85a6000049ad630c58250a648c03eadaa448a44c1b00407a611218e64823951f8e48ac27e2391c2805f81c99c6a6065a182b97e0c25783c14000c5282f96e67c4f98c07602524812ea60098f13b8463ac8500720e0e20d02a21a1288481d21e1ca0e050776b51d59f7146b09d9ad0000024d6b1862c6a88e0bb48e6d93d9b30e2701c0015b7820e5c80a69a8f5579142868a7a9802e3e0680393a2ee5f88500720e0e20d02a61c1a20991721e1c88481d21a12a0e050696041bf829b762cc5000314a0be5b99f13e6315919a,
0x19265922f8a02e00449d0082de180a082727a05e4706d8a007c3600606c0103587f0720eac9866aa4091ab99f48c6741d80928a007a980c2f2644bd9930de5280071e62ee2dc790b2e41c0ba176284d341e27d6944f8b200827a3bca09a927621e2f1068a42ba2d07d06c0101c83aaa40912319d27e08e279bc07a6edad17a6ac199a7176b2c516c906db142c24992291e182438892dc57da98a86960ce4202db1e16ec382c0d80183585ab120f53e3055627581d80928a007a980c700054bc9910de5295919a0006b38f317b7ae0dc5b8f6fc42dc31720e05d8a134c3521f62d8c406c0109f008072110a08c127a3b49d8c0076024a2801001d48a134a6ae0f2279bc0a050460c563111386d000288509a535207a6ec1124601e0f42ca4509090c23a410828fc20450186508d534b066d5099b4c07b61cf75905756202d06a00c1b41dc820e8d58ce27c36c9e45ca75170924097530181bca57872200038f317632e05c4b8b6fc42c381773720101b93e0721122c9aa89c08c9f19f07a8dc1d80928a007a980c001c798b90b6aed35aab4a2846a8139402771400f8360080e41d552048918ce83b0120f51b945003d4c06000e3cc5c85b5769ad28a113e33e391218e6482394a023e28a007a980c001c78859420784f92319d00627c1b0a104130468cb619a28d613bc5aaecd6800014869cb480313e04c5084597233e590f9146b09da2d175eb38000a434a5a00b20d37e8447dd2e1b1488c120b16d0ac4ec1f138418b3b26226278018a107f2c07c3102cc83c3180905442c24d1f0d306c3d21300ac6868317119c7c0a0a50dd2e8801a719a28d613ad59aed96900000a6b25b1ab2266f108016a30a210687082a5448400741675c878004260148698f0000178f10a010839889062ce8098c028a421565c0134200584f22b41a1c20e81d830674840074164ac838bea325f20a93600e038878004260148698fe3e051da2d1000014d590a010839881662a643c00315196c7c3b317119c7c0d1aa03001c9a9a924a68c91b0f3df2fc184b528d2c41f8a00066bc190a505f2dc8009f03869cb49a52d06c565bbb5a8ec567bad59a28d617bb532ac8cd3b35a0ed96900000a6b25d10000e4243810b1c68300b20f392c3829c7a0a282ceb86a00c41cdd86d57c8448010d31e84c0290f00124919f1f06e5d8089733605d4d716f3245c4d6979322e3d2138911ee14dcb810c4de865378148dd845b7e11ae0c470710e26b80c1ab482c98ec4c75933044ccbd3ed2e41acb21bd2c04c4ae05c2900180933e284101a92ce68cb31a52d069cb489f0381bca517b3266c565bc25b0ef16abb85a6ed168baf59ceb566bab3ee28d613b35a0ed96900000a6b25d4b72001c10601621001d059d720e6ecbb0112e66c0ba9ae2de648b89ad2f2645c488f70a6e5c08626f4329bc0a46ec22dbf08d7062383887135c060d596b6582b29a24f4260148780042293907a4d21a83c85955e3e06a97a9685678803a9734a5a0d3969346598d496701267e5702e960262590de9720d65e9f69822666688514800c5082013e070bd993362b2de42b276cb4851ac2766b41de2d5770b4dda2d175eb39d6acd7567dc000053592ea5bb263b000c4f836142082608d196c334d31c814a1b851ac2778b55d9ad076cb480041900ac98d64bb3903e4d2018966114d5a2b14000c4f913346130d496a35e0c85286e362b2dd7ace146b095919af76a65db2d200106402b263592ecd31c80306ac939a519f318704b802668c261a92d46bc190a50dc6c565bc25b0ed168ab2335eed4cbb65a4001931ac9766984f91301e91489a3f1c892409000079d49232424805047200f47e7f1238242740218b23d48a4bca089fab61b22b8db28a005248122868a49fa384865c6a983a000027a934d078d281c93c480d48e39a86a6065a581068e12da281b6860ae5f83096e082598459620fe5783c,
0x1028c60144b8026ed16880035627d8b80421432851482214c5d0d06a00cc382980201a1b44ac7a3ba434c790f00001c0748418dc7d3f9760229e4e9a773a49d4e8a733a05c4d6d9d38c5d4d71733605bcc9179322e5494b8911ee189337a194de052376116df846b8311c1c4389ae030014801ad224e04bd9ab1f46a47b1a71906947a9a31e96f46880920733442cc11332f8874bb0dd2e41acb605f2c86f4b01312b81706f2945ecc99b1596ac8cd3c8564ef16abbb5a8ed9693b45a2ecd683af59ceb566bab3ee0018c8a514803d2382248a121218474821051f8402844492481228a0041d8096a48fc1ea04694339b096cea600a5b02f97c43a66885790ac9ddad4766b40000a535a4482814118315951c4e3d20d802039281190d60006c0d2c1e353074510a11120c46b8bd4b906ae000abb45a2ac8cd000b7ac64528d10306b4081af4786ac461a71a268c261a90ea69467cb708d3001b4ba0392e009dba0526c565bb35a0ef16abb65a4ed168ab23340018bb7f69627c6782248c03c1ea9e48a121218474821051f84089c69d24812001d498bb4b28638c1124601e0f42ca4509090c23a410828fc20450186508b234c07ad2c19a7c04c9ccff1700225d479c8633e9e43ba751ad62016a7b0ac9dc53c852bf61c1616f23a1b00338e09ee28273820f21accedca1357185adbe168278019a72d2694b41af064294ca179322924097530196f0bdb160f4010068030f74842aa1002c83c8920d1c682c7121300a02435c1c0a401c0741a0929fd3f7872205ecc986f294ac8cd3c25b0ef96b3b65a428d617bb532000381762e5c7885b81140c65bf0e22c80f51b945003d4c060000e05d8b971e216c5dc5b8f2e89f5a534d2845901124601e0f42ca4509090c23a410828fc20450186508d5356016d502a1ac0306ac3b4bf0ded301eb4b06770812a7c04ce18fd2734e25d008d8a1605c48fa49025d4c0631e15749852cc006d308189a90eb2e0099a30992e80e3820f36f85a27714e9ec2b3160f4010068030f74842aa1002c83c8920d1c682c7121300a02435c1c0a401c0741a0929d46b2790ef62016c852be1b00306b33a5e4c89b1596eed6a2b23349fd3f17b3261bca53b65a4ed168bbe5acef16a8000e05d8b971e216e058c9ae3486984f96eb0d218cf8060d642c3691d90e2243794a0001c0bb172e3c42d8cb7e7176f5c196f23a234d717a96c0bdd9ad0000c65bf5bd14a650ca5b23d52e41abb45a20018cdbd14a6b8bd0112ea7e8b89f970e095bd878b86176db8822f2644bd993564669ddad475eb38000702ec5c9c096e142554ca5b23d52e41a8a400627cbd0a11036d01f1af3bade049c841e51f039c7b23ac583d41a092c98f142a2aac785580401a00c3dd210aa01c0752614a8400b20f22402435c1c0a483471a0b1c484c02bb45a228d613ad59aac8cd0000e05d98c972e3c42dbf38bb7ae0c3696f23a0881eaae48c03e2f21e48a121218474821051f84028467dad17a6960cd3e0264ea73ecb14571c13ee509a49204ba980c4ee29d3d856b0e0b2499224e66413c9cdb142c2438894fe9f95919a784b63c39100001c0bb172e3c42d8bb2763edf9c5dbd7061b4b789f2f45901ea3769867ca2801ea6030baa238f81ccd79dd9083ca3d91d71c13ee509a564669e12d80001c0bb172e3c42d8bb1f6fce2edeb832de27d3eb4a28467c37cbe0ed708129aa030e18d49ad014694679a90eb2e0099a30992e80e1a71a33001b38e09f7284d3bb5a8ac8cd1b1596f096c3bc5aaed9693b45a2000381762e5c7885b1763edf9c5dbd7066b84f94269867c4496e2bf21885c84128e000adbc042e083cdbe168ac8cd3b65a4ed16880013e5c8bc1760d667407a470489143255320b5503e0360080e42224310c904a5a3f16f1381193e2c80ec04a49025d4c06000e3cc5dc5b8f2165c8381742ec509a683c4fad28b217ab2c515ad906,
0x1335e1c883bb5a828d613b35a0ebd673ad59aeacfb80035ad344f27b6321c035a7c2ea2b80390934441c4ec2a1b14bcbfb262f683c3190b09284452d1f0d306c3d527156010068032f4c8854d920fee28275c61bec5c124c301691807d5320ad5cde24310d1381193e0108fcb913b0be914322411205041393d02f558c3c5215d5503e45003e9240900701c43c0021300a434c7f1f1c20248e03d46ed2c084b7040280018a522451400f53004ac8cd3be5acecd680a3584000d6b4d13c9ed8c86b284c79a783715c059069bf4169300021242083a9797f21f72c27cc709ae3d5eb5b55b65d3bd631aaf096c2b2334000d68a14f61ac1ba4764c5ec0390b1d841c5f90903b0988141c0d40018c90e218c8c0197a10c9080793e0108fcb913b0bf558c3c5215cd381ca470cb2e8a3b193976fc3ca7a2c8e0cc61740225c48327d39892409179322e1c12dc30ba0f51bb4b0212dc10145003d4c0113d02e50413c5003e904482450c95503e3b65a4ac8cd17b326ecd683bb5a8000d69420e05d9a697214364cb7037b105c00b20d0e084452a0f2e082cdf10846b49c55d21301074bfa1300a0000471e630c780296c20cd6826c5f1413188793a01172c2793f22ae3cb0145003d4c01179322dec3c5b7104f096c2b2334ebd6700035a508380a106e4f0a027c2e2418132795e89d50027339c9dcbc27f4fde1c880000e164d3e27a2ea5900306b0b81b41dc8f2432085086f2940003837e7165ccac0930d801a3e0730d6168b7155b126e1bc83eb6a205c0015b7820e5c80a0de5295919a768b45d6acd0001c0bb0a135a509a61722580881e98448c03e2395848a121218474821051f8404920480075261cd08a192a02c83c9520b374835252114960010952aa2e46c020370fa0f42cc5b357140619422c80e48da7b0ad61c1606c00c1acceb4b0205dca04b71c6c8cf031426ec409b42717f0608cc1417c0ec04f530194ac96979322abcea5bb3aac5834b8a09d7185a9733f0e2033dc40bcd30053560166b00c1a90eb2e0099a30992e80e1a52d06bc191a72d229452318301480b820e02c834b721125882d22a1300b3081886f294ef96b1b1596ac8cd7bb532ed9693b45a2ef16a800e3c0168f8706fc6a84f9071c662aaf8fc06c011230bb07a8dc1d80928a007a980c001c79571aa69ad5d911766949e81c1422c82ed2382428669ea983a89e1100071e62eab8d51766949e81c91b0ee9e01358805a9d4ba27321d214afd852865bcf8b7d1fede41f5b921b6d4594b41992c00db483d0d10825503835306a2461769f419a7b0ac9dc53d870581b00306b33a5dca00380080f41a037236d800f38e09ee2827356016e000ab4c015190d64cc1097284d5c616b30818dbc0432e0099431c6278019ab194d28670a10400ec04945003d4c062af2285e4c89733f09fd3f2b2334ec567bad59a1bca53c8564f096c3be5aced1688a3584ecd687bb5320038f31162a290d6b176441c1bf38996e38c0306b0b81b41dc8f1152083a06f2940018bb220e0df9c59772800590792d4224b10696ea547828f1394162da138bf8360e08311d00832804957216345c504e64410d900d27000558c028b8c2d6610319800dade02197004c4f00314a655579d44260158b1b7e3e05050820b767555919a77cb59de2d5768b4451ac2766b40004b70e0df9c49ab194059089bd41e910002124148328d92602c83c69a112594a148d1e2728343842534306c4d90800e82ceb90f00084c0290d31e0038f3176424280400520c474089755e45c4ff17b327e1c880002f05c8bb16e4e643957c643580d80203d29a50c718395605e0ab34a380d851697718c5cc51c991012144b4820fc0ec049450035a0fda49024001c0b956fcc5d8cb2dea41c46f0e22ee6e4b99f80002838f317632e05c4b8b6fc42c380d100e41c1c10903b0689c41c0d40080690d31e024ab80701c43c0071f,
0x14f691cd48112e2664baa052f664c007520725e0b91764f691d3e16e2826a437cbe03370812b520d8e182dd5a14d6387f3bb5a8ac8cd00035a0e44f86d4f691d8f8fe186508d64510b31941a000632511a6b6107a3a81a03c009190d60390d850cc00372f6d4c0cb6003cd5805b4c0146b00c1ab0ed2fc37dc204ae182dd5a14d6387f31e1c26bc191a52d069cb48a514930818ccc1086a43acb802668c264ba0380ec04945003d4c0671f03401c2c1b1596eed6a2b2334ed9693b45a2f21593be5adeed4c80063227c36b162149ed23b231c20d2321ac078010a198006e5ec1c9046c0079ab00b698029a281b358722588b264e362da03ea5e5fe1589d830465bc0af42229483167a98352c0130a4e2ad881a797004e5d01c9840c6660844260141d80928a007a980c41e18e8f8690080340197a21a63c0482a8360e087800e3e0680385875ab355919a790ac9df2d676cb49da2d1000c644f86d62c4293da47646c78708b296006eda03e688411bc0afa98352c013062069c0482a8360e18f8a6ab61b1a981997e1bc858e2b840958c05770c7eac402d2e80464295f2e2454b78bd4fa0cd8b856b0e0b0360066fe0a5c00150d6676dd846b780844f003142081910fc96c042af13f6946f01c00407a1662d8c48a030a270232f22e887800076027a980ce3e38452912698654bb84275ab355919a776b50bd9930de529d9ad0768b4451ac2f0e4400027b0e05c8d694206cd5d2393f13601c868ea21226c838380004388541b0701c10601621001d088a54164ac838be41e18e938aba325f20a936a3e1a40200d0065e88698f00e038878004260140071e646c598c90a63cc40041a700627c098a12592e4050a522428d613b45a2000381762e46b4a134c32a2b8b99580e2652c41cb6301958b82448c03ea99052de2f52188647e2de27023492049bf829b762cdc504eb8c37c1e9bb28a004bc8ba48224122864aa81f01b17e6a60665f8306960425b82068e12e5984568a06e5883f6860ae5783c14000c4f83114a44ba98027567dc51ac277cb59d6acd75eb39d9ad0776b53c3910564668001ad9845093da764f8d349f9052ac5dc5117360f2083f0006fc5e13b3160e265011c4f0884f8bf0380080ec0483d37651400800ea4d09a2346694d48a10362fc08c9f17e89e6f01ea372866001b97b076024a2801001d49a6b42688d19a5352646d5cc202207aab12300f8b48752284848611d2084147e10124812001d4991b572866001124601e5080424338a8fd3013f1884ec43a450c89044803d0b25041393d02f578c545a0fb5503e45003e51400a49024003a934d6ae0dcbd8272804ee2801f06c5f89f82389e6f1ab00b07a8de610df2864aae384e61e2a9c587f82645ec98a92120759197a8381a81d80928a007a98026860ae5783c68a06e5883f68e12e598456960425b8206a60665f83021e0038f8e177cb595919a776b51d9ad075eb39d6acd7567dc001ad69a2853db192181ac0193b1bf71c274c3016e2c3fb572f364c54b232f4008068052a6c7c7f315394c5c2b58f4e961536d872ea9f05706a00c1b55b3812aad24664b528cd2c084b7040d4c0ccbf060280018a5224c602b80701c43c0010d31fc7c708092385dc213be5acac8cd06f295e1c883bb5a828d613b35a0ec56780035ad36c489e4f61c0b916e15c05c9e1068a007c1b17e07a8dca1b1027e454a09992e0044ba8ae076024a2801ea6009a182b95e0f1a281b9620fda384b966115a581096e081a981997e0c05000314a448bc8ba2ee108bd993f0e441ddad4146b09d9ad075eb39d6acd7567dc001ad69a2793db190e05c8b706b4f82b811c4f0884f8bf0380080dc5734e0732e8a3b1f1fc0f51bdbf0f363cf9143622e0cc648a18e0ec04945003d4c013430572bc1e3450372c41fb470972cc22b4b0212dc103530332fc1838704b70c2e8a000629489179174ed9692b2,
0x140a9f4543521b71584f9400a163d39b1f1fc5e4c88380080ec0489e006284ca943045d4c010a52245dc2117b327e1c880a3584000d683c48e1c01b27b6941b4280e12161258c16c8361e80200d006389910a96409dac906db204324792191a6c4b905021a63c04a3d00e03887800e3e445a600a97004dc4067b88179c504eb8c2d58b824aa60e98f8fe13c00c50995286088529120700101d809ea600851ac2564669df2d6778b55da2d10006b41e2470e00d93db4a0da50028007212684858ec20e2fe1228f84c4080010e218c85918031c415d8ca5ab100b6aa89090a57d200502de3953e8e22f2645a600a97004dc0015b78085ab00b9840c44f003142654a182214a448bb84227e08e2784462e092a983a0700101d809ea600bc391077cb5851ac2564669da2d10006b41e2470e00d93db4a0da500b90501c242c71322152c602bd922f3620e671f222e000adbc042dfd5ac832ac5dc2117932361c99787220ac8cd3b45a20012387014027da6b574f6c58369724fa388cf90a35361c9931704921c79d530745d008b4b1cc5c58745102f13c7693c0a0c602bd8805b214af96f1ca6bc191a52d069cb4f1f2220e00203b013d4c0138002b6f01093f136d5805cc20621b00306b33a5e4c889e006284ca8a52245ecc986f29428d613be5acac8cd3b45a3eed4c80035a5081e2474801c0bb0364f6500b927c0a067ec393221469d8b82401271ea983a69639a438f32e8044b89af6224c240909b022bdbe8ff6f20fadc90db6a2c9910fc9683325801babc4fda41856883662d88789e302261598902789d00835e0c8d296834e5a78f91169802a5c01327e26dab00b9840c5a9aa5ab69718f8fe0700101d8098ae140a2801ea60098c057b100b64295f0d80183599d2f2645c0015b780844f003142654529122f664d5919a762b3dd6acd768b4451ac20de529df2d6f76a64001ad2840f123a400e05d81b27b2805c8b713c0a00b2c30566fe0a58b257b7611aa929d96c0415919a766b40001ad48e0e44fa7b0db139a58e60104ed8693d2a051400800ea4509239780729eca013e4f85bc7280f48a121218474821051f8402842dd24812ea6008001ad06c0f03817648c2dc5e96e22a9f45458f0b61b00338704a1accedc30de5ccfc4be032dfc14b520d96ec2355a25f2d80824401ed28de24310c904a5a3f16f1381193e0104f40b93b373140d5356016d30054c20632e009b5a09ae2033b540a8d381ccc61c17102f4c006d2e80e09e006284ca8a522451400a490240e00203b0125e4c89411c9d4c0106f294ac8cd3bb5a8ecd683be5aced168bc25b0ef16abb65a428d6100035a0d81e0702ec918a10b71c890c732411ca003a903c48c5047217e6a6065a581068e12da281b6860ae5f83096e082598459620fe5783cea6009ddad4766b41d7ace75ab35d59f70006b41b1421426540ccbf0ded48365c204b56897b863f49100797402290c4317122a904a5a3f16e4f80413b3724f40bc50354d6826b540a8d381cb8002b318704c006d2e80e5bc04251400a49025d4c01179322d30cabbb5a8ac8cd17b326f096c3bc5aaed9693b45a2000d683c0721c0bb2462845c9aba7c2dc5004f91501e90531a4338a914e15621b95789fd5627a8fcfe45f14116c43c530be92409000ea40f01ca466aed3dad93b37270d2100fab86251f9fd8b23b9228644822409e008aa82b49f8c2276568a280149204800752072918a134d280d56281aa2fe8442aa0f1a74b8c1d200f74a08080201a014a9b15395614a1b7d1ff6e486b261aac80e24b41995886e55c312d20c2c5f1df1647744c4264f004141352c7c7f16f0c09f4bcc8e0db64c54b231c251400f530044ecad13f184d502a4c006cd5805cc2062e28275c616ad6826cc61c084c0280905506c1c10f001c7c0d0070b0ac8cd3b159ef096c3be5acef16a8006326b4a10398a05e0b917613e1b58b10a,
0x176cb48000a19756f87f0b476cb48005be13e2d00e3b65a40025d09f0380d5da2d10012e452835106ed1688001432e2de083042ed168800b7827c10813768b44004b813e04c17bb35a00025b0a505e2cdd9ad0000286dd8b3040ecd680001432dc102c4762b3c000a1b723b4a33b159e00050cb51d6435d8acf00027e5adb91cc209d7ace000286db88208aebd670001432cc2289875ab34004b014a26040bad59a00050db51020fdd6acd0002865883f164eb56680013f2c6da8b205ceacfb80095c294170977567dc000a1b6625c1e3ab3ee00050caf0784d15919a000e52e88e509eac8cd00071d72c27a875646680038cb92384272b2334001c55c709c19d5919a000e22e286704aac8cd000b84e1c1287956466800382b7e1e40aab2334001c05bd02a0a55919a0016e9bf8291feac8cd000b70df46f078564668005b66f61e01f2b2334002da37907c2455919a0016c9bb89104c9fd3f0004e89e1392764f49f013018362b2c001ac34c6b8d21a23506a80c0112f664c001702e45d8ba1782dc044018a3584000520a013c00c0306f2940003806a0d80186f070194dfc14b94268e2033b8002b6ec235d02917102f5bc04227801b1636e284104b62266a80c1a92d468c264ba2006bc191a52d069cb48a5148ac8cd3b35a0f21593bc5aaed1688a35846c565fbb532003a931900acb4d60460a44280390d41a424aa1072a509d4a41d0d6000873236320246d97a0040348698f00e03887800001c7991b190080206c80407a3a81b97b6c0079ab00b69802a660849840c65c013076024a2801790ac9df2d6768b44007526326b41c09f182034019020121ac0287a84e3b20e05283412400006646c658b10b17a0e0858eb8344e21128d004034028ac62c69804a0363c86196a2289c368a12378ac622328340780101c89f69636da98c168a2f41d80928a005b001e9982101b97b6ac02e6103169802a5c013768b45df2d6790ac80000621dd493ed3535a27c3689f13e9149783d5368fd29d5b0d91246cd4d208003a927d35a0d836b446a4d281c89f052df8165bb08d61819cb6020ac8cd3b35a00013e9ad13e1b5a58db01e91c1124108290cb894213f54c1d249024003a927d35a0d83683947c0f12234a13e1e1bd108b6eb0ec113196412da31e78946949e00828227e2b8db6a63049d89e892365a28bd27e08c4f00389e11050995070010a2801ea65241d98614a4495919a75eb3851ac20001b5a527d078508d683613e095c305bb861bec70a897c0655919a776b500006d4fa6b44fb531820f9bc0afb6a2cac00fd96006d5919a75ab340006d4fa6b44fb4517a6d93c8b94ea2e0bb09b4fa0cec382c6fe0a6dd84696c043c3910564669d9ad00006b53d07013e1b4b9142072d2c4d9982800209e95027e2f4b70c027626ca2801ea6008bc991700056de0214ee29d3e833b0e0b1bf829b7611a5b010564669d9ad0768b44001ad4f41c04f86d2e45081cb4b2ec26c132790ee9d46b58805b214afa7321c9fd3f0004f45e1c086d2e49d93e1762dc3003ba7804d62016a752e9214afa7321d614a196f3e2df47fb7907d6e486db51652d0664b0036d20c2b441b3130acc4813c5e4c8b8002b6f010b8e09f7284d27714e9f419d87058dfc14dbb08d2d80827f4fcac8cd3b159eeb566bb35a0f096c3b45a2000d6a7a0e027c36972072d2cbb13b136020a08c127a3b49d8c089c3983600627e26c3599d2e67e1bf829b7611a5b010694140bb84228a004bc9910700101d80971019ee205e6ac02e6103113c00c5099528608ba980214a4483794a564669d9ad0f0e441df2d6146b09de2d50006b41e2470e00d93d8503f05c8ceb7f3da1a80306d0a161c9931704954c1d1793220e00203b012e2033dc40bc278018a132a50c11753004294891770841bca5787220ac8cd3bc5aa28d6100035a0f12387006c9eda50500225cc8b16f3305c4cc975,
0x1426014a28014920488698f0700101b91800403403935076027a980ce3e0501e94d2f0558b98c52ee14e3d0926ee246d98979041f9bf829b762cc000711426ad87004010c64560809308b5ca0e56c007ae810f9982100032d0e26b44f89e1236cc4bb7612428001c7b18a27c109722ad6f40a9792bce04e04820fc00038976148df9a50951a9534f324632c4284ac4813c4e80413f20a9f4ba9094696182b31223cc40ae4c30165041393d02ec58ca03d46f1f95a47c3d8d5cbdc5003edfc14b4b020dec3c37907cd140d83632b6ec59cb70416dc415b51032c41f8a000627c87dd11cae54404980c2cb03bc300754d12790d31e5e45d21300a43c0000701c0245e27a6109dc7471f06e29489145003d4c0100069a6b4a10712ee1589351a512834b720b16d05d0451e2724180380401a00c9c41b07001c0710f00084c0290d31e0038f00862ec4c8410a12a034019e300a2b00000800d4d618b2c0ee01c8591a212690839a3000438864300747b435006b0e5d43689fa6893d3e1b64260148780000e0393c8b94ea2e38f8372ec0901b97b6ac02da58cf9840c44f0031422cedd0296fc0eba980214a4480031769a6b4a107004808d8c08864450242094714139a7039700056e30b5974072de02113c00c508770d40183683b9041d38f8372ec0e852912000c5da69ad2841c1bf03a09d7186fb8b33930c05b572f60d8caf530045d81d00062ed34d69420e0df85087704c9ec572790ee9d46b5882e09f4332772f09cce716f0c16483fc8e0b81a80306d12ae28275c61bf30c05b572f6e1c12b7b0f0e046083632b70c2edb71042800189f075d4c010a52245e4c89730880018bb4d35a5083837e2ec0e80897518e5c47896f1e522c58c7f2852144a8002f05c8bb3806f4e18368951369ec2b0380080f41a34a04961c160372f61b00336003cd580586b33b330424c20620ec04c6435851400f530045e4c89730880018bb4d35a5083837e2ec27c1d03aaa40901c00448c2dc1ea37076024a2801ea60080031769a6b4a10702ec0d9a50240b8e282706a00d7186f86d12730c05c8f0c11f039b572f6de41f16e2aa0d8cadb5103d4c0100069a6b4a10702e45d9c08a118202dab97b98437c1b19514000c4f85eb8e13ae2867716561c49f8ea600852912000d34d69420e0df8b984402e4f00413b373140d51411c891c1213f04754c1d44f088d2c084b71940f475143300d800f35a09ad5805b540a8d3005038183330424c61c130818cc006d2e0099450026b02332c1594d127a1300a0106c8091b643c007530180038f323632d3d8b89f04626c360064f61403599d48c2dcbb914642474838e3a3c4e60d838216344b99f8356329bf8cf69433887800070305c0015b78085c4067b88179c504eb8c2d41e8ea28a0045099506e5edab00b9840c5a600a97004cbc9910e22024c22d6c007a6608435811ba980c6582b29a24f426015ca0e5ba043c0071e63202002b1713e50a5b8ca00c1acf986d077234904820e80018bb890e0df9901772280c95919af76a64000a435e0c88a7bb532001579ad2202ebc39100009ecbc8ba085e1c880002ee1c13d842173e1c880004f25dc5c8e8f0e440002772ee3a05c7872200013a97717039fc39100009ccbb8e75e7e1c880004ee5d499200f0e440002752ea4c0fff872200013a97325e643c39100001c13996f22a215e42b200133452885594f2159000143332e8111290f2159000ba027c87884790ac8004cc13e21087bc25b000050cc6b944384d3c25b0002e509f134381e12d80013184f8e0590f016b800b9027c868df77cb58000a19857186f8b577cb58005c613e2d418bbe5ac0026109f062265de2d50013045289958cef16a800143712600ff0bcef16a800b8827c2f036778b54004c013e0d82ebbb5a800050dc30ba0c1ddad40002865f8300deeed6a00013f2fee186f0dced96900097629437147,
0x1086e000adbc1072e4140a000627c231ad0ec2944c4b1192000d5b10644c61a21771425f8a192a06e595a98a868e4c5a28fd6865cda583369c5d9aa1336980f6c785bb06422c08afafe506c382cb142c2c810cb100b4360064f86da4396291a482428880d62b13c8b94ea2e1c10792ec556df0fe2de7c65d8d071c13d8d9dab9443a918fb98e49d0801664e784b99f841a1c2159a271019dc001521001ee20ffb7820d0792d416924858ec20e2fe608d29720a2951de84c409908e263236487800426014a2801ea60303887e61e7bcd78326ee246d98976f20fada8816f61e2db8826fe0a6dd8b370e096e185d21a63c0100d00a44e5b82014000c4f84614a262588c935a1d80380ee3e050001ab6200219188c1b20246d80508ccb094322086c60144cc10930818cb802643c00753019c7c0a0003566b04f8460c6838b351f0d20106c90b17ac5c118091b6c8821b4e072c60144c20632e80e4b8026278018a10ecd140d80701c43c0071f0281c43f0a51312c464800356c40d687613e1b00327c36c2785d06b1589e45ca751705d8509730ec0d8bf143254d4c0cb4b020d1c25b0f1eed0c15cbf0612dc104b308b2bc1e00701c43c007530194d127a1300bc7c0a0003561c0d6b441421d871322086c80694c21bf3007fdc709c0080690d31f71433b8b2b0024d9b893f001c0737f0536ec598052a6c5465cb51d6c7c3b4bf060c5c464b704043c0071f028000d587035a284b98760225d4b217120c9f43316f0c16483fc8e0b8e28275c61be9ec9dcc30165041393d02ec601400201a434c7b572f71400fcb8248024d434c25801c07143254d0c15b0f1ef2bc1e753018014a9b151972d475b1f0ed2fc183171192dc1010f001c7c0a06a00c1b439979322000d587035a2841b9762e42840897518e5c47896f0e65cc50c8b1631fca147d12720c1db7907d6d440b7b0f16dc4137f0536ec59b8704b70c2e8002f0284bb06d0e6471a600a0102ea5c0fa6302f0360060d62b13e1b64f22e53a8b80006ac381ad1420dc4f1771740b6c49b8700055a6924b7820e428889720a0a192a6860ad878f795e0f3a980ce3e050b98a19062898b88c96e080360060d62b0001ab0e06b4509776302f036b8a09d64c335c61bed5cbdc8f11530c21b4c014c8c6ccb81f5d4c060052a6c5465cb51d6c7c3b4bf060c5c464b704043c0071f028000d59ad1420dcbba7d0da0218c8ba1b20246db18174c88560052a6c5465cb51d6c7c3b4bf060c5c464b704043c0071f028000d58a12ee1ac56015702252de08390a2225c8280006ac509770d6c605d04e716172e30df91e22a618430006ac509770d6c88560532ec2563d0926fe0a5a58106ee245878f7b762ce5b820b6625e5783c14000c4f8ac3581f8001ab1481c43f12865a27a660840006ac389ad13e2b06c8091b60142332c250c8821b18051330424c20632e00989e0062843f10f001d4c0671f028000d58a40e26b03f11721a66c849518241a20a17d0101f8878006223e002913e3e051879ef354060d7832352494d38cd34a3e4d192314a0ba5f83096e082598459620fe5783c0001c4d60a10fc03d23a5648a95520a54a98a6a248ba4869651fa588a2a7eaaaa069a58642896700056de0839720a18c8ac0700101b918004035888f89620fc0393507a535a22252f0558b98c52ee14e3d0926ee246d98979041f9bf829b762ce3e1ec6f20fada881076024a280149204ba980ce3e050000711426ad870040101f8041434245050893d4204ecad13f184001881448a11245d02248c03ca100847e9749da19abaaa62caa86aa6d121a5b27e8524698daaea8a29aa171019da7a2cb883fe439f0982349c1079642406df0fe2828709ea1b48a98920a61a5234e5d8d08b6aaaafaab41c0598d9816ae8c1058b683e27247abb20c01dc504e216532e30df4221550696f21207661843a401ee0e06a64636487800,
0x171c13ee509a2826813d8508a02b6aa86548c2dc1c00407a0d2321ac28a005b001e9982101d80906e5edab00b9840c53e89f0d8018358232f26469a24f426017a980221e0038f81a00e1618b8240e20b1a600a97004c0009f35a5098c17690c0cc089753645c48f9731465bc791770ad234c6c873e12144b1792b6e000adbc042e083cdbe168e2033dc40bcd30054b80266ac0600013e6b4a107105815508016a407650687083a074840074164ac838bea325f20a93662205107863a3e1a4020d921a63d0980521e000858bde3e0680385862e091a600a97004ca19806ac02e61031ea60080000813e6b591b190e0050bfa111f74b86c522304c991931a2c5248a24862161a80306d13e9f0db2791729d45c17616e91c6a54d208d140dcb1028c509bc2b13b07c4e418232418b3b820f36f85a38e09f7284d0380080f41a46435851400b6003d3304203b0120dcbdb5601730818f5300443c0053449e84c02f1f03401c2c20f0c747c34b17048d30054b80260000409f35a5083810a00ac440a1324ec300ba0112e60a13a9742e26bd3e89fb0a50e409090d8018358236fa37adc8e6968331a41e8aa07053d85048c2dcbb8142de7c5bc83e6888e6da8b2700056de02171c13ee509a0700101e8348c86b0a28016c007a660840760241b97b6ac02e61031ea6008bc99121e0029a24f4260178f81a00e1618b82469802a5c01300027cd69420e001588c2a62b2c40a00827a3bc9d8a08bc372b18d564e3629797f422296938ab63e29aad86c6a60665f86fb84095c305b27e65ec71772824593c1b56b4136630e00700101d8092f264507863a3e1a53d85006e5edab00b9840c41e8348c86b0a28016c007a660844fa27e9a24f426017a980221e0038f81a00e1618b82469802a5c01300027cd69420e0016152470da9d0b98284632415e17233ae3070dc821a0004f9782ec1ac119eb0d401ac00fd0da24d3e1b68f88913c8b94ea2e000070622d15bc1770285fd088fba5c362911828562760f89c20c59d07863a3e1a4858bd0083658b82364c49d91043634341a70396300a0d604698c382610319740725c01313c00c528859985ad960778600e88698f0120305083f9603e18802ca6893d0980521e0000380ee3e050001ab0182f58b82464410d8c0286980288515735811a6103197004c4f0030e21f85294e2868a40380eea60338f8141420fe580f86200b0001ab0120308b90d336424a8c120d1050be808058c3cf78a000627c231ad0ec6bc190a51312c46490f001c7c0a000356c401600f48670d20a5e48e4b9229c247e5caae2a6aac61c1b17e2864a9a98a868e4c5a28fd6865cda58336a84cda7176b1e16ec1908b022bebf941b0e0b2c810cb142c0360064f86da4692090e588358ac4f22e53a8b871019cbb011b883fcb89602de7c4ba98c982349c704f7041e590901b9443adf0fea5234e639279763410701664e7858d9814162da1589d83e270830072165310885541a5bc8481da401ee0e06a630284b995871413ae30df98610d9188c0040348698f00e0388780042601524812ea60338f8142f26443887e61e7bcd78326ee246d98976f20fada8816f61e2db88200a44e5b8206fe0a6dd8b370e096e185d14000c4f84635a1d852898962324001ab620020160afb003f4360064f86d9a20a10d62b13c8b94ea2e0bb0ba700056de0839720a03887e6f20fada88171413ae30df98610c5000313e118d687614a262588c90006ad883226302842e48f0c01a80316e0221b4399793225ccac37f0536ec599713f2dec3c5b71045d4fd38704b70c2e8000e0285c5b812ec2e8bf1432540dcbdb53150d1c98b432e6d2c19b560ccd301ed8f0b760c8457f28361c165920db6201686c00c9f0db48f1152144406b1589e45ca75171d4c0671f0281c43f30f3de6bc193771236cc4bb7b0f16dc4137f0536ec59b8704b70c2eb8a09d7186fcc3,
0x10005dd8c86b69a0100d87269a6a052826358030500030000240c812ea600800249024007a98020005140081997e084d600c000d4c0c01096e070d600c000d2c0804b966050d600c000d1c0a01b96204cd600c000d140982b95e010d600c000d0c0200235803000753004060d580c3520a4d782534a0a8d382c3460a0001ac0180c8528260006bc12825b86090003870484965f8210006a414829b760800037f0403365b81c00069c160deb720680037d0343e6598140006941512396204c001a3050246d9809000ddc0482e95e010000a504c1745000300170c1203014000c004bf0422cc500030016ec1002014000c004b70383b4500030016e40d04514000c004b30280fc500030012c40989714000c005b30120f0500030012bc0205283a1ac8503821e6798c04a8340a98b8240e20b0a1a296981cba9802358060d184c3521d65d01c97004c4f00334e5a4d296814a024d798b010010d580c0002800190396c0bc0000914a0250d316144c3829c822151e82886a00c1b46ec980c2cb03b9760230c01d53449e5d4d71733605bcc917135a5e4c890d31e84c0290f000e5494b8911ee0431376116df846b8311c1c438f1f034008069ae03001c9d0052006a47b1a71906947a9a31e8c64521ad22533442cc11332ec374b906b2d817cae05c290021ab01800050008008141230b707a3a98c057b100b64295f2e6484b786091c1b6c98a94f4010360060d608cbb8332f26443889e6581de1803aa6893c8698f42601487800e3e0680393c6460501b97b28a005ab00b698029b001eea6008d6018714138d184c700054d4875998212e30b59840c65d01cb780865c01313c00cd396934a5a0d7832356030000a0010290021222dc0fa491452ea4c0b992fb2e73d3a00471c13ee509a4fa27c360060d608cbb8332f26443889e6581de1803a21a63e9a24f426017a980221e0038f81a00e4f1918140000204f9ad4f40100390713a424aa10b0930a8144273bf06c3d00401a00c1cb261aac80e23180cb5886e55c31355056c5f1df1647745102e4f00413b10f1689f8380084fccbd5f1f80f41a246176c5c124643585048b14340c5c86016f1132185827714f62ce6d874dc9e01338002b6f010b820f36f85a2af220d800f4cc108d502a4c006cd6826cc61c00ec049450020dcbdb4c0152e009b5601730818a7d13e1b00306b0465dc199793221c44f32c0ef0c01d10d31f4d127a1300bd4c0110f001c7c0d007278c8c0a1ab0180000409f35a9e93a0042fe83c69a110ab4b8c1d282034803d800424c6590b270060e43016e07d2383697526564cbc27604c5ccdab8002b6f010b8a09d7185a86c00c1ac119793220004f8702ec9f13d2744f00988a96e1809c8131793225ccda8007021c0bb06d4f89e93a2784ec0980306d13e1ac2e27c04d23c4527b0849e45ca771d09d45c2731cee28275c616bd4c0110f0014d127a1300bc7c0d0072780004f9ad6441c0bb83300c1b44f86b1289f0134851109ec212791729dc742751709cc739760674d127a1300a43c0071f03401c2c319028c5c1207105850cc038002b6f010f53004d30054b8026d5805cc20620000409f35ac8c0a17f41e4b5088fba5c60e951dea447680100d00a5b18f8a6ab61b1930d56344b9a9819ac4372ab13d97e1be2f8a08a617ee1025274021c305b27e65ec71774f06d53a92f2e40f8ba8f32de2264303327a05d3e89f8a02b436006aaa1953d8500d608d230b769c0e65d01c6b4136630e02f2644a09a06320501c00407a0d2321ac28a005b001e9982101d80906e5ec87800a6893d09805e3e0680385862e0903882c286601ab00b9840c7a980269802a5c0130000204f9ad6465d81990cb229d646a2f4ec300b8011700056de02171019ee205e00027cbc1764f41b53e16e2e85c81f1324ec300ba0112de7c5bc83eb6a2ca5801b688639a589b2e68a8b891f700056de021,
0x114000e6180b001718058278a00340014101a05e2800d0004f40701c0d4019ab8020009f40100b358031ab80200130c0581f6980041b0090011400697bea6009a600106c02400357004111bf820358031a60010e2010a18080005cc0519535803050003286020000360121641e0228a030d2300f6300512284848611d2084147e1038faeb698007a980249204800143010554b9a062dec3ca119506e0053e83db10169c0015b7820e5c80a0e2010500032ee003a98022f2014d600c0d40180034c0026ad919802840062d07d6ac02e610dfb8e139c58ba700056de08397202ba9802358030500032ee00038804000d301b80127cd502a4591dd3007f93c0117143394122ce24fc1722589f41ed880b44ec4393f1891683eb560173086fdc709ce2c5d38002b6f041cb90146b0060a000651400f530045e402b7f0401c4021770001a8030006980dca10010465e4029770001a80300013e01c030710081b4038000d4018399770002800197900a000368073221c4020002f20144ab4b020dfc100a504c5dc000000e201033b892197107fd912673042a35527d1647713c010504722471f84fc6213b10f578c545a0fad580f48d240c8480d291a68380b20b16c4180390b2988442aa0d2de4240ed200f7070353231b2c600d80201a0f4dd83632a014a99432549f0db31f2c6c5c3a3152bac3c7807110122c58c8307720484c7b20ee506e86c02726030b2c0ef0c01d53449e434c7a1300a43c0000701c9e45ca75171c7c1b8a00066b006145003d4c01009032d4c0c34b020d0c02387048dfc1037d034ddc048002ee0002738b0db7186fd930cd30c05a7c36c1c4403941bb26030b2c0ef0c01d10d31f4d127a1300a01c072751709e45cc8f114c8c6cb18036014a9b1f2c722c58b152bb20484b170e920c1d86c02643c0071f06e280019ac018dfc1037d034e1c12009032000bbb5603c2192100f27c0211fa0127653c840072163b0838bf84c4099108a91c1b5c504eb8c37ca082727a05d2386548a19120890b2619a6180b8a007eaa07c6ae5eda601b90a2213e1b60e2201ca0dd930185960778600e88698fa6893d098054ea2e13c8b906c6541e9bb2864a9878f08f641c0100d00a54d8f9639162c58a95d9024258b8749060ec3601321e0000380ee3e0dfa9802492048a280114000cd600c012065bf8206fa069c3824696041a9818686011bb8090005dd8c01b02ae0416dbc1076241ecb90149f0db071100e506e86c02726030b2c0ef0c01d10d31e43c0053449e84c0280701dc7c1ba751709e45c8a00066b006009032000bbc8469806c054b8106d34bddbd02ad580e3811281a80327c36c1c44947b0a6c3c0d83632a50c0a485110c6409f1f06e9d45c2791726b0060a0007d4c01377012000bb86c026034018aa00a5b40380e82606c04819001c798c30f03645c848e921e0008698f0120640071e82606cd33174351386d00201a0f0110052da91807b0e2549142424308e90420a3f08001c0710f000434c7b4b0200240cf53004924093430080038f31828605007a470449142424308e90420a3f0800f4751420acd800f34c01533088cb810774472dbd02ae544038112c1c009c8418d26030b2c0ef0c01d10d31e43c0053449e84c0280701dc7c1ba49025d4c011450026b0060a00060240c8002ee1b18c81302ae042d5bc1076241ecb9014d3409b560381a80327c36c9d45c279172280019ac018000bb86c6321c0098d782645e8b91b2125518712aa56a4e139df2846559198406e5ec0201b21e0010980521a63f8f837686013a980214000cd600c68a04da9818696041a3814012064001776321adabb4d026139c587fb8c37ec986698602c500033580300027d0d6d580e17b06c655ab00b2864aa610df61e2aae384e82645dc585c2120764788a8381a9918d90040340380e21e0008698fe3e0dfa980214000cd600c68601004819,
0x4571ac0185cc0516f01627c03871008d3000a7a00562000000000590388044fa00ac90062e80140027a0045c0d600c286020388042ee001a60012e602850003b240181b0092de02c00588000044bb8002e6028bc8052e2034b780b0005d00286091c0380016f0161fc3500671402c0059200c1703500671402c0048e01c13ae300b000e2805906358030a18080e2010a080d06c0245000327a0393e8020005c4068df]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW_sound F_5 c_K_5 11 c_P_5 (by decide +kernel)

theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_5 (List.range 16) (by decide) unsat_5

def F_8 : List (List Nat) := enc2 4 4 (rowFun 4 f_8) (List.range 16)

def c_Kw_8 : List Nat := [
0x1000b60002d7000000002d60000000000000000000000000000000000000002200000000000000000000000000000016a80000000000000000000000000001a0002d4000000000005a6b480000006e00168800000b4167ace59a0004800000000000000402000000000000001480000000166200596b29648000ee0000000000000000000000000000cb000000000000000000000000000053000590000000000007fc0000000040800000000000000000000000000011eb1c00000000000000003fc0000010158c00000000000000000003fa00052995200b14fe00000000000000000000651fb588500ca13f27c000000000000000000000000000000000000000000000000000011cb0cfd00027a7e5612c10000000000058000000000000000c98c957e2915f1f857a7dc0000027800033abc3ec7d4000001feaecc90003e8000000000007cc162ba190198002b95700002b2b7322000002b6000000000a30000000000056a000000001447c80000032063d5a2b30003f8000fd000000002b25620003b00031c0000000031a0000008d000ac000000000abcf8800276001570003e07bcf71ed000ab5562ab554aa554000000a9c000000000000000054c00000000000000639ec274a940000000000000000000000000000004e4001eb0007a8002a41420005018c000000f48001180000000000000014055000000000000ea000001e83cea8c000fc000001510000000007daa1000000000000004e0000005407994f8001f4a78000003ca0000009f53aa70000000000007c98b3c8a6d4d299000a614ba9652a00000000000000000000000000000013ca5000000000000000000000000013752678c0018a26c6254900026a00000000000150c4291000000f12903c20000000051e001470003c03e146a8c000000001df000001458002680000028a0000009980013a3187b987000618002890a6000c2800000000000000000000028800000000000000000000000000014380000000000000000000000000560001b286000000000000000000000050a00000000000000000005080000000c50622c000000006100018300077805a8206a000c1181000000001320380007b0000a4000000000003d40013100c77421930502a013f8000000000900008400000000000000000004fc0740004100000000000000000001800a200062800000140000000000013e81900013c00000000000000000005fc0b0001e89f00000009c000000002fc0c00002f4f60000000009a0013d27925e0847997d25c4b49612b0007700012a4f00000000000000000000000000002770000000000000000000000000000000000000004e2760e81cc000000000000000000000000000000000000003b64a4001da000130002750004a0790f111412c00000000000ec97c0e49d000000000760000c40e209c618f01de0000000018449c000c10ca9cc00000000499392714e09bc92800000000921234dc48936a6c0000000017b4d600000070180000000002f45e4000000c89a8000000002fcbc0000000004d8003ae759348be1dc2f4908ed0005dc002684ce99932800000000000000007540000000000000264000000000002ec0d131a62000000000004c2000000003a898000175000224001d300097c2506f4bc0000025d3a400000000000744000404b896d2d0000000000002607e74000000000964318000dc000002584ae480001cf000000000004ac2f0440000007392a80010e9500000039a730001cb04a000002534a49452824f49c934e51c93900000024c000000000004960000000049421924a4800000123800000000e397438c0f8001c523e0f48f00038870c00246000708b991d1d8000001722e2470000002e09145d8004883ad219c1000000000ea174908002411729011f80047c0008da3d478268b78b838007c0801102a04c0200a03003c02808,
0x1000001b391a0000000000000000000000000d98000000000000000000000000000000000000000000000016c0000000000000000000000000d9400364000000000006c6000000006c4001b08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002396c08e00000000000000000000000000000000000000000000000000000001af9190000000000000000000000000d7800000000000000000000000000010a0000000000000000000000000df8000000011b8000008d8000000005adaea356b83a0df000000460b51bd2d245c73800468398de1bb3748cc0000000000000000000001191b92d0d6cb383c000000000000000000000005c8c51835a6b2d61ab800132000000000008bc00000000000003566aad50003536a4001a880000000000000000000001b816ed41a7b4e69a260b31161ca390db9b645c8b4dab4c6968b115a2a00000000000000000b29b4366590d90e31c42d8709b12c66c0421af1c000000000000000d722945089cd69622c237c6f049694581a4862690091131ac0da0504195f68e4540db4668ad1000000686d09a0b400000019f809002008000000d8038018070008942433e000cf4000000000019e0000000000000067600000000000ce80000000000000000672000000000000019c00000000000000000cdc00000000000003360000000000066acd000000000ccd9900000000000000662000000000000019800000000197b2e00000000000000cb400000000cb19580000000195224652ca193b262bc000003250000000015d1ba0000000000000000000648c8c000000000000000000000191000000000000dc1b62d400000000000003210000000000000057000000228000000001042d0ad8000002cc00000000184408002b4000000da040564000001000000006b0000000006012e0000000000044c2f91200000000320000000d58b22b000000000354000000d903488c00000000c7c0000022211d8f000000000ab8000003600f15600000000155000000aa0233520000000002ec74000b1066888000002a600000000638c6d8d152632c60000000000000000000000000000000000000000000000000062e000000d7044258000000000000000000000000316000c54000004420018a0000bc1746b0000002c0001510001a823000626000000d512a6a0001a7128000000930002bd1003b05a001890006221fc190d4000000003100000010f85c1a6001878002200000015029e5380014d0000000000015c0e8d300061c000000000001f83e94c00043c000000000005687c296c34d2a1e158c300014a6160018505b612c200000043ac1cd23060000000000060a00000000000c1000000000c0c00000000000000000000010e0d208a86c00000000000000000000000000060486800000292000000004324390c0000002ac00301600344680005fe0000007b42e0000000019e000000aa000bf80003921a00000000000338150cd5fa000002fc0000017d8382180000000042cbe97ca155f068c00000000000000004281e885af75ec000d10005ea520851a1000000001a000084ca383133e0000000001a1e4a3109000000000cc424bd17980033c000ce800000bc800000000000000000000017880000000000000000000002f0422000001452106700000000000000000000000000005de51177107336bb4000005d81688321000083ca1aeb0008382ca0d334ba800142000000000000d2ba4000005d0b9d730585ca001062e400082c54ae3414825712e1000001700a85be00000208124b796e941332000002dc5b60000000000024503800000b68cc00000065c82800000001032055b2000cb204000000000000ae80c3c00000000053904000000818004040000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da40000047600000000000000000000008e800000000000000000000000000000000000000000000000002dc5b47480000000000000000000000006d000000000000000000000000000000000000000000]

noncomputable def c_K_8 : List Nat := unpack 11 c_Kw_8

def c_P_8 : List Nat := [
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
theorem unsat_8 : ¬ FormulaSat F_8 :=
  checkW_sound F_8 c_K_8 11 c_P_8 (by decide +kernel)

theorem lower_8 : ∀ t : ℕ, HasCircuitSize 4 f_8 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_8 (List.range 16) (by decide) unsat_8

theorem eq_2_0_1 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_4_0_1 : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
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

theorem eq_7_2_0 : (fun x : Fin 4 → Bool => f_7 (insertBit ⟨2, by omega⟩ false x)) = f_8 := by
  funext x
  revert x
  decide +kernel

theorem eq_6_0_0 : (fun x : Fin 5 → Bool => f_6 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem eq_6_0_1 : (fun x : Fin 5 → Bool => f_6 (insertBit ⟨0, by omega⟩ true x)) = f_7 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_0_1]; exact lower_3)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_4_0_1]; exact lower_5)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (20 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [eq_1_0_0]; intro t ht; have := lower_2 t ht; omega)
    (by rw [eq_1_0_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_7 : ∀ t : ℕ, HasCircuitSize 5 f_7 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_7 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_7_2_0]; exact lower_8)

theorem lower_6 : ∀ t : ℕ, HasCircuitSize 6 f_6 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_6 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [eq_6_0_0]; intro t ht; have := lower_2 t ht; omega)
    (by rw [eq_6_0_1]; intro t ht; have := lower_7 t ht; omega)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (35 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (22 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (22 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [eq_0_0_0]; intro t ht; have := lower_1 t ht; omega)
    (by rw [eq_0_0_1]; intro t ht; have := lower_6 t ht; omega)

end PEqualNP.Outside.V_meta_104155__k10.Helpers

theorem PEqualNP.Outside.V_meta_104155__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732454368189872682487399841792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732454368189872682487399841792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104155__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_104155__k10.Helpers.lower_0⟩
