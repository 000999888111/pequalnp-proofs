import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104134__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920900985010521363328551354368 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446736312636573696 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4291616768 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (64128 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (4293714080 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 6 → Bool) : Bool := (18446740762222692352 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 5 → Bool) : Bool := (4293844992 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 5 → Bool) : Bool := (4293845152 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [14, 4]⟩, ⟨.or, [15, 13]⟩], 16⟩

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

theorem eq_2_0_0 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_4_0_0 : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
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

theorem eq_6_0_0 : (fun x : Fin 4 → Bool => f_6 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_7_0_0 : (fun x : Fin 4 → Bool => f_7 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_5_0_0 : (fun x : Fin 5 → Bool => f_5 (insertBit ⟨0, by omega⟩ false x)) = f_6 := by
  funext x
  revert x
  decide +kernel

theorem eq_5_0_1 : (fun x : Fin 5 → Bool => f_5 (insertBit ⟨0, by omega⟩ true x)) = f_7 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_0_0]; exact lower_3)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_4_0_0]; exact lower_3)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (13 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [eq_1_0_0]; intro t ht; have := lower_2 t ht; omega)
    (by rw [eq_1_0_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_6 : ∀ t : ℕ, HasCircuitSize 5 f_6 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_6 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_6_0_0]; exact lower_3)

theorem lower_7 : ∀ t : ℕ, HasCircuitSize 5 f_7 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_7 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (7 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_7_0_0]; exact lower_3)

theorem lower_5 : ∀ t : ℕ, HasCircuitSize 6 f_5 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_5 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (13 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [eq_5_0_0]; intro t ht; have := lower_6 t ht; omega)
    (by rw [eq_5_0_1]; intro t ht; have := lower_7 t ht; omega)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (34 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (11 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (11 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [eq_0_0_0]; intro t ht; have := lower_1 t ht; omega)
    (by rw [eq_0_0_1]; intro t ht; have := lower_5 t ht; omega)

end PEqualNP.Outside.V_meta_104134__k10.Helpers

theorem PEqualNP.Outside.V_meta_104134__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900985010521363328551354368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900985010521363328551354368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_104134__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_104134__k10.Helpers.lower_0⟩
