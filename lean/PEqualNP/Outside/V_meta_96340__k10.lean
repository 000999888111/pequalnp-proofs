import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_96340__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (67745443044887685681943804318551 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (217020879565427543 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (56038231 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (4951 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (50533207 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (4447 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 6 → Bool) : Bool := (3672487826263 : ℕ).testBit (tableIndex x)
def f_7 (x : Fin 5 → Bool) : Bool := (3609911 : ℕ).testBit (tableIndex x)
def f_8 (x : Fin 4 → Bool) : Bool := (1879 : ℕ).testBit (tableIndex x)
def f_9 (x : Fin 5 → Bool) : Bool := (333077 : ℕ).testBit (tableIndex x)
def f_10 (x : Fin 4 → Bool) : Bool := (887 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.not, [15]⟩], 16⟩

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
0x10024761000002460000000000000004446e9164490c000001a000002f800908940000000000000000000060e410000000000000000000000026078bd4410f00019000000018200181000000000000000060002f0006006d002400023f00000000005fc00000000001700000000005f8005f50e000000000000000000001257c434000000000000000000fc008f83e8f63c8ec008ea390000024c1f2497b244360d40000000120005e8258e237000000d0000005d0010c0f50b8d800000000cc005e4000000b8d50a0000000000000008d2332ec0000000000000000000232000000000000000000008c4008c10900000000008be2e5e1085dd0700000000000000000000000008b5764183c5d4ba8b090000000022b000000000041400000005d00023e2a8a62800000000000022700000000008980089400000000000000224002231b22223a210000088000170000021f00000000008790423573875032e4000000016e1c0021b1ac00000000005a86a19862175c8005c400232165c0595bd0200101002155b96d40000000000016c0021400000002132e0ff0000084800000b75ad6a00000000005a40084400000b62d46a2d0690000000210000005a00083c00160fe59d6600000000000000000000000008388b59400000008356411c8a2cc0058c00830fd3f1620020b584b23ed6015c0057c003e8f91a20a000b18255e576083e0000015c56cf73d8f50020781a058100000000000b00000000089000003d15a0000000000000000000080cf380846000000000080400566007fdfe0000000000000000000056000000f2000567f4000003b0000055c55090f13c000000000ac00000007f1fb0c8003bcee3b4af3b02a03c1d01803024050040201008,
0x10000000000000000000000000001200000000000000000000000000000740000000000000000000000000000000000000000000000000006da8a800069c0069800a7c000000069400000000000000000000000009800000000000029e000000000000000000000000000000000000029d000000000000000a70000004ca6c00000000000000000a68000011fa640000000a61a4a5e96000140000000000a540000000000000002d00000000000000000000000003140000000000000000000000000200000000000a5293a4a910029047800a3e8ea368ca2c000028a00000000000000000289a2000000000028700000310000000000286a16840000068c000000000000000004751c00000a0da200000002820000000000000000000030e8100000685a0a027f00000000000027e000000000046c00000009f40000000000001cc00000009f0009ec0030a7a0027900278000000019f46800000000019e00000465180027700000674000007245c000019c000009d800304c00027566d9a66674002730019845a729c40065c00000000000000196002700000000000001959be6e00000000000026d000000000025d949b26b0026a00000000000000000000001150000000000000000000000000000000026900000000000007164e6899c00000006484b002660000000096256656451464000990700000000000002631298f98a6144c009802c97e5e9765c0025b96a5996000000000025700000002560000063800000000000000000000009558d9525300000000009480063000000000000000000000000000094400002500024f000000018b00000000bf448000000000000628000024e0024d624006218761985000001bc370024c0024b92a4992000,
0x10000000000000d8000000000000000001430003a00000192e8b9c000002f000000000000000200220000d0000009c531fc00000100000035c000000018c4405400001de00000001dd1487e00000358000000010c0ab9ae50000000000002e43540000000b8c000000000000001dc002e200000b86e0b7d4200000001dbb7add00141000000000000000001da001d91f400761d7502dc4fc517580000000002dbb68000013e00000b653db62d7001d5000000000000000002d6b56d400000002d3002d200000b45d4b413c0007c0013b4e9390000000138351d300000000a5002cf74850001d14dca400000b39d028dcf73acd4d800000004d534735cc72dca00000725c834ecc3483971c00000000006213c0000000002cb00000001c6002ca002c900000001c54cc00712c80000070ec74cac6001c2000000000000000b1400706c413800b0d3170130b086100000000000012f000000012e000004b40028800000d100000000000000000000001bf00000b04002840000000b007b001be4b042342bf4adbd000001812a4a400af9bcaf5286eccfaf0a0338cd330cb0000027ebb32800ae9ba1e89e00041275b900000270006e0000e2b900000ae0793240049c00000781dc00000006dc000000000000addb6001260000000000002b66d52500000001b4000000000000000ad4000000000000002b41d800aceb2ac4006cd240000000000ac2af00000001b2ab800001b1000000000000000000000000000000002ad00000002acaac0000000aa85f0000000000001b06bc9b00000001ae3200000000aa45e26aa800123000c72644d00000001ad48800000001d400a9ea66b0c6002a56ac00100000b80000000a9021002a3a880000000002a16a9a948400,
0x10000000000000007d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccc00000000000000000000000000000000000000000000000001f30000000000000000000000000000000000000000000000000003029000ae3af32000007cb31cc1f1550ea0032fcb8e93a0e754c00cb72c7c1ef7b8000000000000caf2a0000000000000000000000023038e6394e438ce23840000329ca32700000c9b25c9000c8f22c8400c831f0031e0000000000000000000004ce0549515431d37d4f5394d7b40000000c70000031b0031ac640000000000000014c378dd52dec19c66194887adea7a4ad52b18000000000000317c5b15c5149c4f1252000371e836de70c5e621c0000311c40ac51f0f518abc3b0dc30000030bc2b09c2000003070c08621400003062a8da51400000a9c1704000000000000000001e5003030000000000c0800000000000000000c04000000000000c0000002ff00000002fe000000000000000bf4000000000000002fc000000000000000bec00000000000000000be8000000000000be6f80000000000002f7000000000000000bd8000000000000002f5000000000000000002f4000000000000000bcef200000002f1bc2efbbaed00084000002a01c0000000000792ec0000078c0000000000120000078883bac00000a700000784000000036544001e000000002ea000000000001c00000450a08200000044000000000000001df0008100000ba40000000298540001600000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf33bce80000000000000000000000000000000000000559fa555f900000000000000000000000000000000000000000000000000000000000000000001f87ddf600000000000000000000ce738cdf36cd400000000000000000000000000000000003347d40000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x1000b280da473c80851c2f0000290d18e900ab3cf8b3065e7c0a98e90006b9582a6550ab9552ac14a898008da38e5e03eaec5c61b8419e4044cf0f2800afe1c2ce1af3ce0393919722a9c538000490cb6b417e0023a0f38da5ae2385d8805e8b511317e02abcc1133c3ca000d79753cc004739e61b4b74838bd14cbe0280b904a0197b022678794001af2e63ac008e61d63685106a08e03d772de21044008af9044cf0f280035e5c54a8010163696d1043020417a85011e094032f6044cf0f280035e5bd43329154c40f88df3520a4d41e73cc3ad3e80b044cf0f28005606bd3e2850045158e1ec636c698cb18352000382734fa004058da2786805d8805e8b553e97e02abcc1133c3ca000d7a793ce004058da3b4a145e8a65f04f8d082500cbd81133c3ca000d7a773cc004058da39e6702380f5dcb7d43110022be41133c3ca000d7a751d63ad7580d1ca390718e21c2cf1951a9000ac8f2b093520013f9a86106a40017b28ac1cd48000de36802acf1b40c04301602abccf81531d2001650a75687903fa971d6bacf39e63ca2a8a29a852aa8178000f0e6a402acf1b4ca192b22678060032f62a6a5474aa0000b28539a93c82954eaf4001e1d559a800ab3c6d327648c858fb3c0320457c8e9540001650a73507903fa965e0003c3aa952a0400b80559e36993323640c798eb3c5ea001650a72407903fa955e0003c3aa754079475aeb3ce799501a935048055145001e1ee82b4606ad0003c93c87915a00078ebe980ab4000f157cb00568001e12f85fead0003c15eebf55a00077ebd97e2b4000ef17aafb568001dd2f45f4ad0003b95e6be55a00076cbc97c2b4000ed578af6568001d92f05eaad0003b15debd15a00075cbb979ab4000eb176af1568001d52ec61acf0002b55d6c319e000362b3d85b3c00028d65304678003142b45fcad0540aa5d8bc8f22eb614bdd67b06604b298294561cbc177aee5da003ddb3c,
0x102abcc0c0065ec06408af902e0417a9fa3a21345a879160021959ef3dc7b400144622c558732265a9012124447cd0c1e97a000b282917a5de0248480559e0899e1e53e27c0a98e95d80018ab0e358290fd000050b281381d5ec1441e2ed0000f5abb4435a744039ac312a912600000c0218931141a6a80e0a962cc558a313001c780410d33ca952681c1525218931100e510d51fb001c780431121661c039210546a8fd00000c02188b122126180725e4ba9712d80049091aa595a0105687b0f5000510a113a88e3b8e899e12204c3f2ef3ca000d6a7d0da27e5a8ed59a9d8149a833ca08eb19f5b0674e8a7d434008a297311c4085c04f002368ea000624c7dbdb870e0d25be38a2f12287617039207cf280228a3a84713d48e1a85197126a00004b145616cda1b796f6e1c388ae0083b8768ec15c0008741330a010770ed1d82b81680746a3651d8215e08fc29af40001f51a2ec594148bd21e5de51151a431522180030f3566100e18730c614c200042545d218042b06c41d09a1e03bd5400021cc558bb1f0128d41390f0ea1151b08615cbd80000c120bbd6505146a8704ca435da001879ab628878020d91dc3b51b0860ba3c10f00061e6ad8a1064860705498730c614c202d00e2641000061fc798a0088248d80000c120bbd65082486494442f90868d82602a00e264910201d8010ab054046bb80030f356c508341943c01c3a0312443bc100ae000c5187b1100c41d0e00044c3ad48291528a4949aca04c04c5221c5de1fc8f13843c795780000e36cd583142e691ce42380246a4008da1a20013eb0e6ef5f83823e0060dd5b8000740f22354a6868e80415a1ec3d47a00028850a2644747252c9396001c0bc6e8dc2947ac00752628d20a1a150045150a96f0b05b88080061c5e23da38000b280da4a3c80851d2f0000290d49f1000b280da493c814d1f2f4000290d39f0000b280da483c80851caf0000290d2953,
0x12a49e83908639a45c0017668ad1850b48698ded3e8e9004514091a92e84fc0d0445ec2343d84b0c6bc4810b809e04c132ef3ca0046d0002ec2853e86a0e02180900b352a1406b3c004515879e61d6a554300559e0580aaf30300197b019022be40b8105ea57043000e3e6b01100559e0899e1e53e27c0a98e90006a8d60a42b8020ae95c0005089d13c289124b600559e0899e1e510c7c4f81531d28695f8b23a2134340791eea985400007bc7c9d9560102150a8301623e8939ed31e7f07a9ba2260000483635a291a4314aa02641504c0de2787c024086bb80221c07e614248402b8020b19ee046150ab05d21a5097916c0781457695a05e0dd1c80a012bb0002ca0360d8309fb10a8541805613e790019ba1320000483635a291a43142780f0fe1575589a16020d010118021fc552648de800012510a110a2184389e039274d3d23b4d8a07b90e03f30a1242015d01011820899008364558540461742a85e0e04ac00009288c50a113c0724e9a2a476985b0019ee13e57c00036074d212013d1ea000060915deb280d83609c454b61e4012029020cc32003817a3b1661e07a8ac0f44a8449495d8003a91aa6289189e83747e000060915deb281381d25e9ad7b009014810662645d8000d53148b60dda134c48a8ec02acf044cf0f29f13e054c74a1e0006a98a3483588100e25a4b29612b8004254d10180440880c0010e21842a1823459c230011450246a4f30eb52aa180080b1b47408ca8501acf04900559e2401a834018bbc1980f5dc0c80a2ed0006b052b4862887899859004514091a93cc3ad4aa860b8004058da2741c94280d6781201caf100ab3c850350680317783301ebb8190145da001a61ac14ac450d00007243178aca0a407977809014bb000342698d24d6a14010850b696c000510a113a8c87ec0189c21605176ac11780197b0000780eaa6d5e35a294fd1e718002c8e9c6200a1406b3c00ab3c87016,
0x10fcbbcf281e13202804aec00035cbe0a0114bc96502703abd80003c88c0e5b0b5748e0d89f9ad2ba008a28ea1d039c731520000253a2764f09c8bc0712ac724b8012352001a1b774fa5e4a302935037ca895029e6a4a31444fa54c9380007291c9fb776f6e2804b7c4f83d0011451e8cccfa0a90000e52393f4f85d8ba17828c0046d13f2e80e0b78006eee28381752880a4d40de1d4538a694c3d86a4000094f85dc93829350ce19bb3666acd05480007291c9fa7c2f05cc7a234060819028008603b8770841e8000a144705e0384294b1ba370548ee1081584f83705e44cc7abb0064980003c35a291a18366902651b02b1502644a95a10a2a8001ad1480d9a4550a960bc178a900092442885152000a28841082a40003b24c80c55800a683d9218ab00145c6c985060002098aa1542a0007531522a4540004262ac6c8a800043c18144150000038220002992093116cbe1650820da7105baf90120281b95a05e2ac7b15d00649c4203028c08976000e3e2a00d83609c5f81783024c2a0b69e40000185e0600d2bd9650530d83407e95d044bd00071f06e5180002859409c0e84d0d2bd8a110d37c228ae8225e40038f83d24e0205892703c149778fe5901b4412f90062103084e2fc0bc930a83f62141814606c06cf21560446740071f27c574040850605182b92d0d814d7a06719409021aee0000a1650222ba6740071f27c280ab00319219cbc80f5dc70c7f0082ac91008af9000b280480a4742107708528c674ad02f0602ad76022001c7c9f0a00785740702f1561983286410e0c011000e3e0f0a09560064b8b3980020bd4300681780197b0005945740480a474210ab0f42b40bc180ab5d80880071f2766742717e05e498540ff06c06cf20032ac2101809f0ac078292ef0440038f93b1425740114565c5c8520b90d428c4787c0005d9be38a6f69f0389530045150e8a4026099779e51d066c388e74f6398ce919,
0x1072e19c427d2ee1ac04005214838a091e3a416c2505f0023689b8c10000e523c4e0e0df93e97769643c040844163ec001422744fa278e750a0359e00559e0580aaf30300197b019022be40b8105ea5703f8e72503f020846140228988b62ba184fd8600102105a0b30000f2231422740e5aba4764716874009212bb0b803f154610003233561fc878275ec0016507f5e0570731a35304789c21f536a7169a2534a698d39d8458a654d2d0446048d496d51e305420c34f8468f28000791181cb616ae91d91b4b69ad3dad9ac4fa39c05a260001c5552b0550ab1572a614a398128065ec8994f920542b951928e53c698d19a534e7608295c2e01fc8f1380b69e19680228a3a0738e62a479578156342471419570000f2230396ae91d919ac4fb676c3d8bb2e9d13c1782da008a288b5960046d1c7180ae12f9e61d6a554300559e0580aaf30300197b019022be40b8105ea570c203f1545e02101f2da795760000791181ca476466b13ed87b1765cbc0702ae36c0e0ab31a6cd172dc17a2997c18a35a941558040600e86385b3a455d552245a25f46baf200e088ba19e1502309b092018bbc359390900e5788011b44dc1f02e5e0008a29e61d6a554300559e0580aaf30300197b019022be40b8105ea570b80006466b2c3d8bb2e5e03809e0105e0020300462602a9ae08a48c00323218c558c8032e801018023130240062ef1106d1210115f22bcdaa453c6be8038222de6785410a028bb51b80f5dc8f0172f0000b281390f5ec0019189e0106acb80040600e86382a2420c462800218c418931600a5bd1d1260562fd1f1841e80001e44648e6b13e8706ee5b402acf2f01f57601602abcc0c0065ec06408af902e0417a95c0006b1bb9aa1e8008a2905326b083494445eb814411f5d41b4e20b75f28ad6d91c20c500398d85f0004ab198332669398c028c368768f403e108160625dc068408070440b46c8201540ac1b813,
0x15da3044e9b8224270000a53580e5a210e21c1fc004c3356468070852963746e14a1520001e23e286304bc0c125299461ac64da03842920076141339bd1121c89d048072bc45609d1524484e0c81dc2e86a0011b4b488d0a02c84e07b9b81760243eaec07c0b97802500cbd8370833c85f46baf20045140900b352a1406b3c3cc3ad4aa860000e4529ac6886bca10e81903b85d0d42f00ec280011b44dc609281f84685008a1864c45b0123520001c89e3581c1bf38b72a9f4bb93f1761401d80228a048d49e61d6a554302500202c6d13c184a1406b3c1760156797f14215c402f421c3a0070850cc274648650c82a4041121380580aaf30300197b019022be40b8105ea424309fb1080001c9422744f1a213e2704e0a90006c2d105210900e0fc550220ee1d87b0ee49606cf2000594024849845d8570000a4358548002ca0360d8f2051078bb400361688290d6938000b281381d2602597b0510785703f9205da0001c942274d109f2476463a002030404acc1d09a09417c7383d042bc01504c0de2787c80804810d770310e81240382205a364100aa0560dc050095d80016501b06c184fd8843c85703f9200d23a09819301c214c726a4c010064a690000f22314227557c1c93c68a478b6207108000a113a892324040840ae284bf8805e819c6497900ab3c8f07f06a0d0062ef06603d77032028bb4001422740e523b2327c2949000810815c508c227819c6491839e0046d1200b80517684701ebb84900c5de1201caf11762017a181020bd4370833c86449490f1ce0f8172f00045140900b35279875a9550ca1406b3c0005089d03948ec8c9f0a535e4783889c4c47302c96f0b47388c0c90ce0204211e07431cc51ad00e088ba19e150320770ba1a82309b06b272000a113a07291d9193e6f0de9beb8170ce21caa7d2eec583592028e0705598b3605cd6b0c214215d28aaf0080c0cf0a8400ab9152d95024b907800,
0x10be0f410af000e088168d90402a8158370140257613c2a400c9300e10a1983286410e2a40044689c505a2836078d34520c2004515169241e6010181ff3fc7f5569440b00e0bb1062801cc6c2f80025593f99f3361c53f0c228c0280481f084bb0f28da1da001a2b5335a27dc54b5012c793e93801c2149000324c26c6483b0a0008a29e61d6a55430665862d08d93e04a0046d1340e255c2e00559e52c8d0065ec0d41a00c5de0cc07aee064051768650c821c54808108000a113a27c4f13e9780e02949b80313a4989c13705e324fd8e7140020420002844e89f13c68855c0182824c4e0858145da4dc178c93f639c50008108000a113a27c4f0529ad296b9cbd9525e20016500013cd345213c0007e88f2ca0360d8309190921009c00324c4dc178c93f639c070850cc1e8500650c821c54808108790001422744f89e09e6984c50d152000d31889ac23236c0e0ab17c4446324e35e010180231308782a9ae0d64ec39048072bc4038222de6785403f15422c690f44341685104701ebb82d8d307c0b9780011b47408c8cb162248062ef0045140900b352a1406b3c3cc3ad4aa8600ab3c8d01602abcc0c0065ec06408af902e0417a9522621e04d9bb01c2143307a25419432087152002234488cb13a2814106e4dc011452887dcfb1f514e9f4a99270260997781a0880b06b0245dc448dc8f903e354052ec3ca1742a0040603c84412532a4c90906d104be42287512c4bc5a01d04ebd8002ca0420f5780070441dc3b0f61dc5f84284e2120e4862f11520023294106ed09a234a69891cd69310526a06f9512a053cd48004f89c8bc8a7466b91510a73c8794ab28b518a354511d1d03445f800684d11a534c68c285b0377012c553e91209e40c4301304cbbcf28011b400050b154fa1a8380e8010210b18890005089d13e8a2280b20a0270000a113a27cd11a70391383a002acf2340197b0350680317783301ebb819014,
0x1444218258635e2794008da0002858ca7d0d41c04c8011b41ec468380b0008a29440c27cc53a7d2a649c5480027adf1c038a6ee025bda7c0ce0046d04f2040e0b70006f8ddc381710c20e84d04a0be3ec1e8215e00016505203cbbc020301e21542f0702560c43a049080424308070440b46c8201540acad08506e8507a8ac1525480192600111a2446527ad301e0a406c15c0114524e5100fa294503b00987e03cbbcf98a70ae2640d08103a6fc59af60980a8020f32b2490ca1c22d424ca1af80621d0248401920f028a7d15c8d41804a0be39c1e8215e0450961660c800c0382205a364100aa05656842a3a24c328338240860bc7033c08402804aec2a4310ee2ed0581897709714abd09e066254280f28a90ca000a113a27cd344380228a048d4a1b5980b0312ee2881601c01f084bb0bb1062801cc6c2f83ca0046d0ed03c000d689f692c7dc50706249f42b89c2160517697c1aebc8018280ae498001422744f81b0a50cc0ec9000e10a639308401922b0a48a90ca140128011b44d03890e006020179fb1084982e00228a048059a950a0359e1e61d6a554300559e468032f606a0d0062ef06603d77032028bb4001422744f81b0a535815cf38c036e474e328501acf0004468ca6bc3803d010048d493750a0359e00b00ab3ca591a02c0557981800cbd80c8115f205c082f50c81e85012d0ae020420b10005089d13e2781942986c2a4bd09e00069ad48520640080c07885e0e04ac1d09a09417c1e8215e00a82606f13c3e4120435dc0c43a0070440b46c8201540ac1b80a012bb0988c205e39ca90a109210001926136324ab80e10a1983286410e2a4040840005089d13e2780f0588123524dd4280d67802c02acf2964281a834018bbc1980f5dc0c80a2ed0005089d13e278c44528a1004514a201f0847dcfb1f514e9f4a99270261f97782c0c4bb89c0a10ae0684081d37e2d17b1e503c8d41809419c2c44c84a,
0x1104be4579b632c714b59833c4be8dc8f800e0883b8761ec3b8bf08509c0d80d9e41207ec420a903e3540507805e00c339260821184c93c5d80016508a2a47940014227491c520400080c0ac1b12284b07e86c0a6bd07907512c478448460541303789e1f009021aee0621d0248401920f028aed0061e00382205a364100aa0568e8930671321f41780a012bb00014227491cd689f114338fe089006498680fd0d814d7a08a0461502e88708c19ca90661f4250004468ca4fd23b14120010180550bc1c0678af36c658e296b3067897d0005945480186724c1042313c0004fd238a40124288609e11401c110770ec3d87717e10a1381b01b3c8001650030824f00480a47449815a361502a8a92ec00111a32c5148ec505203c01021c002ca04e074268695ec508869be1145497900027e2901e8670061046793c0120291d1262a4bb0004468a2292a55550781940182824c33865891018bbc3280088d19626314aa0294330e601000c930ce1968787180d1c4390728e16780156789006a0d0062ef06603d77032028bb4004468cb1318a55014a6b0328941988791f8a90ce220da25556a8c170a873863f88824f35e1ac9d8070445bccf0a807e2a8458d21e84642d0a208e03d7705b1a60f8172f00023689d072090008a28120166a54280d67879875a9550c0156790c072bc48d01602abcc0c0065ec06408af902e0417a8661380bc649fb1081943d0a010e000a113a27c2646d81c156444630040606785402313000004003210831083150ce2550f0cd0011345283735891da40572ea1f0ab19c22e9dd3c9bb1f6681400d02cc9d48b0990bc154688bf0ce04c132ef09618d7881a0880b06b0245721bc2602a0080c02a0230ba2546695f4281143a89625e2cc0e8275ec01c110770ec3d87717e01c214cb91509c4244d8ac2922a57701f1aa0283c2ec000b28a18933825a82b9525f0794004468911949eb4c0782904e07b,
0x13b8bb49e04116406c0192601c794001421480f0090293500486f9512a053cd4a7d0001c0bc84e0023683d88d070160003777001c0b9849002368278b80704040037c6ee1c0b7846004514ba8600d03a8bb9410e6780499c12d2be1238e0678420ed91f3c2be44787c0341117b04603e354002ca012029761e50ea114020300a808c2e8550bc1c0678871fe2c84a8cd0ac8503c02f0c8340b281b2a40d8001421480f01b80e0045142c1010700046d040288068222f60c204c132ef3ca49c5380e4fa001a10a16ee0259187008c008a288d0f612c31af117013c098265de794000a12e85c0bb1780da1009f90510c068222f63ca0046d0d117e001a10a16eec8c3827d01c039362c442090174af7000b29330652263342b2140061045913c0120291d12605e568429525d8c5c5481b0005085203c48c0d89926f01c7a8f49e81522dc368825f2001650030821189e0090148e8930672b4214a92ec0920bcfd8841320d80014227406c0d828018bbc172f00800022346527e91852849002368ed0c358a9b8070853d47a4f40a916c2f4532f83b2688e0168006020930bb0121f57603e05cbc01286e1067900114502402cd49e61d6a554328501acf0c11df5ee0156791a00cbd81a834018bbc1980f5dc0c80a2ed00111a3293f48c294d60400e4af8c913b0d65d01d9d7236180348070445bccf0a807e2a8458d21e81649985c028bb42d0a208e03d7705b1a61201caf1002368ec9a23805a00192617614c402f407c094370833c8008a28120166a4f30eb52aa18c11df5eea1406b3c00ab3c0d9ef3202544802f3f62104c80c5de0b97811a02c0557981800cbd80c8115f205c082f5080000a113a48e0d8019262503f11e8cb1f42440013f0792d65b1ad0360046d07b11a12c31af107016001145288184fa0a74fa54c9381304cbbc0d0445ec0b06b0245dc4484d8c957a1284d03a0080c07885e0e033c4412532a4c85b86d,
0x1332660e427d0023681c2380402a82701f084bb00901b2a40bd7b00c3ca0000187001e51c158a80382ac5f11118c948d90040600b81189808a48c0000362ac8c0697416a1340e8275ec0b90a8a903c149778005945490607a2780bc0d81200000c4f00c1cc020ad8201544003b0f61dc0487180d1c4390728e167801567828036468032f606a0d0062ef06603d77032028bb40000314a0bccf0a80560008682e6620480d8000120ad960120360012302518200c0900007806c6e8a90240012280e1b82a409000486028a50a9024001208093d62a40900047e00c0180a24c4b8b3980020bd4300680362f0032f6012038001420243185f01c156630d91474acad84a0cc0ae158f90040603c89183b3ae2bcdaa315c4a2564a1348c78d7d0070445bccf0a807e2a8458d21e81649985c028bb42d0a208e03d7705b1a60f8172f00023689f11b0c01a00d8030144980928501acf01280228a138059e61d6a554300559e4680b0155e6060032f60320457c817020bd4a90002846b007004060cc8f900e2c211c07aee07c0b97801b0623142c9cc00e088ba03b0a0094cf0a81903b85d0d40dc20cf208c26c248062ef0d64e4240395e20046d1340e24394280d6781700a2ed0045142700b3cc3ad4aa8600ab3c8d01602abcc0c0065ec06408af902e0417a952000508d60390244615d26339c168b799125243c0044e0e0de9bf27d2ee0e435b102180152380e1cc020178ff03638c068e21c839470b3c00ab3c1411a02c0557981800cbd80c8115f205c082f5012000a103d014744268680f23dc0d8122a4000a10a40120046d0ed24e7290ca1c004514271440342040e93012c1d4228041e6564921943845a4499435f00a82606f13c824120435ec12425ae62f6bc4308460261f80f09f0acbbc0f8ae46a0c02505f2c20f410af02284b0b286400e088168d90402a81583705e0d87033c08402804aec2a40b0312ee12e2957a0c4,
0x10023682790303e08c9e09d4100842702209618d7881a088bd8160d6048328af027024bb8098265de0001401b594078f28006466b40100228a554fc9543f03a4100a902400050b4c68cdeda29782ec08c0114515a06c2d2213a62e4350a311e1f00037c700e2989b7b0e20880114515a1649a97214804c132ef172420ed91f3c2be44787c0341117b0221887741e0791600497680005006d6501e3ca000d6b110420a4d40de352ced9d33904a008a29553f2550fc02109c2a40927d000285a23790e0088e59161d007c000a1688de43827d04272c8b029350378a714d2986a53e8011b413c8181f05408c258635e2310ee83c0f22c1768975d01b096a0e36062d7a0733c024d63a113666340e0ab318ac8229aa1b60101802e30e2a0c3022056084060125f004c132ef0000a00daca03c7940032335ac481380228a1390c21742c729139d404e00050b7970e1c0bb02a080554aa086152048270011b4000508702ec1a81380228a2b40d8592ee41ca0a203a65c49a800700c45bcb8771e1c4118be54e08c0f81c156520158a80080c01702a2420c462989358620d580c000c49880212de0b8580790781457695e19409021aee2c46f01e8215e006c0900c0006b44f81e5780780d8006920810501f0240022601e07a6f0b10c70740101802e1e03bc9100c036085780005941480f215152bbca906602803cb00121280940031403e6dc0a01b000d080e95b01a04800447028400038120011900782d1b22a80600061e0343b8ee0180019600700e0ac1101d000010060a4118008a28ad0362389e89714abd1238425d83819e06a1460b0312ee208754d21de5ea04c3f01e42a2a40681402454817aef018794078000060741d87c0342040e84d16a048a902f5ec008a28ad0362389e89714abd0839410e63617c06a1460b0312ee208754d21de5ea030f280f00000d910140347588e08103a1345a80d42a2a40f0ed0526a13a19a,
0x2520158a800a000000000080c017002006000850000382ac03000002001070053100140020b0020c40080020e00d0080300042401254004001088064a60080020d0006ac0000c001464028c500003000415002ac00080c00109c01ab10020300052b0045e84201f01a004038090140380181d0360018880000ab3c0007f02c0557981800cbd80c8115f205c082f52a4008003230020200a00f01606c000a535e000e69170526a06f14e29a530d4a7d]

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
0x100000000000000000000000000000000225000000016900000000000003e1456859d02002240000000000405660000000223596228840040000002200000000000590000021f000003fc00000000000087800140008742758e1c0021b000000000058800868000016100000000008640000066000000000000000000001142d580000000057c000000013c008603d57a178580085614000001942084e1230e118415d570000b00083cc23fa0e00000834000020c000c1110c082c000000056c003f400828188242b00000000000015a00208564fc5615700000000000000000000000000000000000000fb0000081c0000000558bf002063e887000000000000000554008140000000552040000054c00002030000080a01000003e4005480021a0021551540be00000000000014f000003e0000000053800001ff7f8bd0000000000139fd5354c52c0000000211fc000f7001fb000003d9fa1354a524f50f0000000013000000007e400000007e083208007ddf6098007d400521f4204bc2ec8000000001f37c9f12e8000000000000000000000000000001f07bc00001477b9465143b7b400001ec3d1eb51000000007a80050c0000000001e900000508005040012c00000f3000000000000000000002e400001e85013f2e07f2dcf24f8b60e8002d4000007e0013d0000079c6418de64f1e52d1e44ed3a1f4f1000b3001e3789e10e5e02c9df779dd77062001db769d976000000000000000000001d7001d6754b12c061000000000000000000004e4000000000000750004e000001d3000000000000000001d23c000000000007c00000000ef000007447b181374d800000002bc000000000000129d03b8ed3b0ae3ac380501b0400301807004020340a,
0x10000000000000000000000000000ca000000000000000000000000015989622789dc000000000000001870000000000000000000000000001860000000000000000000000276430009d4000000000000000000002f000000000000274002730010b9ca71000000000000000000000008d000000000000000000000004600000000000000000000000000006b00000000009c0009be6e0000b000000000061400000000000000184000000000000000000000002e070001a80060d0a4250823000608119b66c001816017f5f97d0017c41c000026b9aa690000000000000000000000000002680000000000000000000099c6900000000009980000265990000000098c00000005ec0000000000009880000000000000000000000000005ea61000009825f9780000000000000025d00000000005e4000000000000000000025c1565b96a59002580000095c00000000025600000001781500000000002559500022e530000000252000000008a14c00944000000094000148c9001061a0c8224000024f0017793a4d930000000000000000000024b000009280000000925769200091c0000000002460024500000000000000000000000000000000000000000017591000000000000000000000000000000000000000000000174002430000000000001730024200000002419023f00000000008fa3d8f23b8e80000105411728e63840c00000c78dd715c236002358d2338c8000000000000000000000000000000008c4000000000000000008c000000000000000000000008bc00000000000000000000000022e00000000c600067000000016f00000000c52200000000000008b40000000000008b22b5b96d5b16b00000310198a96a002298a22789800,
0x149c0000000002c6000003700000000b15b6000340000036c333680000032000006d4000000017029000210000004822364000001d00000b100000000b0cd81040000076000000009e35c9d0000010000000001200e002c2000006d0d66cd26b040000000000000000000000000000000000125b0000000004900048ebf4880035475002be0000000000af5b2af2bb00000002baae5b1002b86c00000000001af00000add2100000ad9ae2700000074ad6b400000001ad002b3acab10000000000001ac000d400120ac11fabcd30011e4751c00000001ab26c00001aa0005b0011bab847ab51a6a6ac00000000d21ceabaa8000c400001196a09a4609969da6aa40069517aa00045828a9c0000000000303440000000002a6000000000000000002a50000000000a9000002a31caa2a86a0a7c00a7898a75a4000000029ca6c000029a000000000068c0000000454000000000000000000005a0000068a9968400001a000000000000000000000000d0000000000067c000019e25c9600000001146769844c59000006729766c0000000000cf002960019aa56942549444999a4d9844400000001c40000000a48ce002911c0cd24c002480000000a403fa3c0044000001976580000000000000000000000000000028e0000000000000000028d24400a3000000000009000000a2c0000000000000028a0000000289a200000000a1c0000000000000000000195a18000028500000000000000000000000000000000000001940028443c00000000019300283000000006f439920000000191a080000000a046e33280001900008f32d8f000000027f63800000009f800238009f46d00000000001627c1b000000006350d000579ee7a00000002796318b62800,
0x10000000000000002a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4800000000000000000000000000000000000000000000000003110000000000000000000000000000000000000000000000000004ca9730a84d45f000000a8ea4d0e929c7a003103a0792985e72c000000000000000000000000000c3ce700000000000000000000000170970ec370cc2f0a4cdca725324c5c800000c2708c1c00c1b05c1000c0f020030100000000000000000000058a5398e53913071f00bfefebf40000000bf000002fb002fabe4000000000000000a438ce2384a3be2f7bdaf5719c571000bd0e00000000000002f3bc9c3709c1bc6f0701bf6f9bd37dbc031bb1241a002ef10d2f0deee4b824bb6ecbac00002eaba6e8b9c00002e603c04054004b5ba0200507ee54b0deb92e3000000000000000002e2002e10000000000b80000000000000002df0000000000002de00000b740000000002dc000000000000000b6c000000000000002da000000000000000b6400000000000000000b60000000000000b5ed60000000000002d5000000000000000b50000000000000002d3000000000000000002d2000000000000000b46d000000002cfb3acdb32cb000a200000284091e00000000002ca00000000000000000000000003752b0000000000078000005d10ac90000000077000006e52a00000000a00000000000000006e2c86dc000000000000001294a03600000b1c00000000d4230009f00000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031400313000000000000000000000000000000000000000000000000000000000000000000000073dce734ad0000000000000000000000000000000000000000000000000000000000000000000000000ac00000000000000000000000000000000000000000000000000000000000000000000002ac0000000000000000000000000000000000000000000000000000]

noncomputable def c_K_8 : List Nat := unpack 10 c_Kw_8

def c_Sw_8 : List Nat := [
0x10108996c028428b38000a434a84c002a50108956c028426b38000a434692c07aaf0523a4998e814c1e4001ae560a99542ae554ab052a1e1241846f8050062897a1c35e6003a934247e6ec09a4e2ec9352624b00092196d682c20043c1bb1bc26c4204f06ab495894e2c227968816628628001af2ea6e8008a53743784d0f609c0c5672bb2a84003b2d502cc50c500035e5cc750010ba3a86f2b82a43fc4fad40e83e41e81d5ac0598a18a0006bcb89b60020486f1ae1f0878db2d30e82181e81d5ac0598a18a0006bcb7a551cc08d7702914862c1b9893766e8751bc0240598a18a000ac0d7a7c43a0089692f5f8bed7d2f95f062c000704e66f0008121bc6b52f84f06ab495925c2c227968816628628001af4f26ec008121bc6a92a84e062b38d8a622001d96a816628628001af4ee6e8008121bcae5308ff13eb506a26507a0756b016628628001af4ea3a8752c9048c358630b614c258a30e3160015918a5d062c0027f312b9cc58002f64b57318b0001bc6f00f55e378058482c0279688e814c1e4002a5140a296c05b4de3a9649bc3766e81192d3146253c2ce001e1cc580f55e37898b0860ac50b20765aa298c48794f0001528a0316b601a2735a4003c3aab31403d578de260c1d8230262858c4fad40f29e0002a51406296c05b4dcb3800787552624db21d01eabc6f1c760cc0d80b00628b4c002a51406256c05b4dab380078754e9e0dd0ea5926f0dda78316628c482325a003c3dd0514b8945000792b616fa8a000f156bade514001e1ad65baa28003c15aab6d4500077cb516d28a000ef169ad9514001dd2d25b0a28003b95a2b5d4500076cb416b28a000ed567ad4514001d92ce5a6a28003b159ab494500075cb3168a8a000eb165acf514001d52ca5d8c50002b5592bad8a000362abd7531400028d52ae36280031428a5b8a286e823594b4170ac95d2b5557ae55c0a94dc92d5dab3966acc596003ddb14,
0x11ba00002f1f30800014aa524e3f88a1411cc1a43803800a00c560ab1542a5698002f05beda83d1409f3a917f0044b453882060800ff1fd5603e0d78006220f5bcb896fee0c3897d0044b4538e720a1e0338a518e1744405139493cb60980a406c3a800150a946b0435966280031561cd0c1eb4435a9f4b680225a054c59f91f4490648dc5ae530690451b4b3c7a03b08c02808acd3140046f00062a2853e86a0e05b00d0075e4bc4e11c1001c780410d2d604d1b1702de8d40024848d52cb50053ba770ed8002885089d4471da0183d05f15e1800010e8330ac7600225a214422052423d01d8460023783980063ee1c3837c71c5e2450eb3e86940818a0044b49a084240898fc2ab04a0c000009628ac2d9b436f2dedc387115a018768ec1d62b40010e826598030ed1d83ac5686b01243002216050b390d8225a40004e208594a9410a112fab340f18c26a01c2400061e6ac9b01a2da5b0b596a00084a8b93500c4dcca0ee3224d89aa800004398ab1763e024860412cc2403017e0902b56b00004030966aa51ac828be0cb218b2c0030f356c50be8060083b47617e0901b49b17d000c3cd5b1420c4300d0072da5b0b596a0d60246590c000c3f8f314011048bf00004030966aa5082598480af5ac35d0698e15c0246598f2183ac031d00f417d6600061e6ad8a1068325f404a7d09263c9a90c15a0018a30f6220188397c000878dd17c2fa610bf17f54a0440505a292b341a02e2402100112d44c1752a1ca4a6629690000e36ccbb1785616118a2270008787517c2fa610bf17f54a0440505a290b342d86a2363d8c52ce0001c6d9ab06285cd131a442a054c58011bc4540027d61cddebf07044a03048a8f0000e81e446a94d0cf30a319c7980980e1c4384700a2001d498a3482867cc0112d3e62005d8ba0fe001871788f6854002a50108a16c02842ab38000a4352868002a501089d6c022434b48000a434e850002a5,
0x1064b3cce93e00a00c560ab1542a4448430eab2c8b8f503e0856683b0161946d88c1a62f00092310c1542e2d61bc2641282d314b40748002df6d0508e811606c7418a20e954840002de6b07480f55e8690a2134963a4001ac35ca98d510701eabd0820f040b350601c5981e4001ae358a98d50a51d20055407f3026006f09904a3a03a0863109d88081d5ac3a4002a520e034151365946280016f3586ac84055246218bf85c5ac6280016f358c385090731e5fc1802526c2992a82d314000b79ac6f23a007aaf43485109a4b304000d61aeb6a6a85300f55e4cc848e82102988395a080b2c001ae3596d4d50a53046085f8405963a4002a501a0a965000b6ac38501ab31e0401387f0023782303b0140441f82a01eabd2a968254b5caf03259e570ad82159ab28c50002de6b03830e1425fc731870b81403883a00a2b0558aa1521056b17f05a628c78030fe003a90052f05bdbc83d35c018b58571dca045a0580786d0351a93f4b387790e17033c328db11834c5e2d001eabd2a82a0d64d4039660086101f81004eb2911223082b5910a20252124360b200a18c671775580ec0501159a3ccd1a64578810c31b85aa7bd5226757e818648dc5ae0e038052130004180251bc6b07b90a24cb44e518a00051002c7a2dede41ea7d31e018b58573a23bc870b800a1282c8260440e02486c31e9c80083004a378398bd05c0d16907d0b00f0142ce27e33c329b55a003d5782a01ab28002a543485109a4b0e03e03593500e5980218435c9541698a00051002c7a2dede41ea7d140728c10bf1d203d578a82664247410814c41cad040596000d75b507a294d700f55e10c6b2cb0540356500054a8690a213496001871ae140d10520f80008792aa742287a13a9ae1f041cc018122c144490ed210425528110141181dacd0680b95aa600b2128028b20702f4c52d20005beda83d622a98369444fac389f13c89063c35a2a5c873c95a7b,
0x114c0941693610cb280501159a1542e2d631419400752690de5580a16849081bc518bb531a924021cc50bc0a90044b4aa9210aa1716b0fa2483246e2d7314194000a12f0c9cb81720da0ec1b989190414338c7110690008de04e8540818a3781fc1f817076b2800752690d08bc379628ac050b0e10c0089684c2921680501159a898a591f08a3696798a0ca000bc314560286d98710fe1302d00a022b3513a250203201f82a14c0941698a59414c73000ea4d21a11786f2c51580a161c6b01d840416b2c0b314314001bc9af04a014018ac1562a854a6657c155640502120b06c8451a452967ad62a2098110d602802c0f8d80141181d8010600940d9081bc1cc5e82e068b48c52cd02e0356500010ca947b8e90fe000b786537a068038c410e2383306e00c010b58360be328f981f1b00282303b59a1ec868b612a0b06c8451a45280083004a3783982e068b3c0485e3262e06786536ab40028030941643e8580780a16714253287d63ad40701c0218e835c02ca8826044b480008654a3dc748bd036420c50002de0f43f8ec0080d8651f311e5180485e3262e0678651b6230698bc5a00140186319c3ccd1965252b54a203a0e26b87a90901607c1082c064b3c280415ac05c1f81004e1fc0083004a06c840de08c0ec0501159a629650e90005bc508f7026038518e21c2380510f7001d49a434c6b4d0c1e10900a7b4a2a9e3ca6640603e1da00c6b2a1001d49a434c6b4d0c1e1421ee030cc93b07c1840003a690d0c1e13b1ac0303883a0a01056b0142260e41603259e6749f0050062b0558aa1521484c1f718002c328db11834c5e0010600940d9081bc6b07b90a24cb44c52d0000219528d65963a40016f9603a0348c0080b2c840291d2000b78a510c0055a0f74e29c10c89e5a23784c82505a1d04318830e59c0ead643c954459303924c4e43141d2001528e813ab2cc50002df6d08400c0e20e82804102844c1c82c,
0x10880cd6790624a30c50ad81e04e49d0f30a64643202059a1a06a03d03ab580b314314003a931362a0e1a306b4fa6bc7b80c54c33c0a11216a01401800ea40e1a6b612744f8a01421ea014018b30c61884a07c07425c06111330003a9313070d19a4b5b8943cc03004384bc0df800011c788320d1dcaa82580225a054c59ba1d46d8328010243786888a43a0918a02b1563f40e2cc0006b052b476263ac03004382bbcdf1bd001c780420b1d2069172842dc6411627e4569f000212620c798931600a3a05181301c90d4c24152c8e4cb9bb0169b06582900a128d021c06ab483e99a42e0c56707c2208380e2cc070334600405960001c944078294d686b0121acc600000d04a8b00861e398031373287fc3982e068b48771913f66a43505b59c4e144a0356e614dbad43a6a1900ab62164a1698000529e53d2a5010060558bc26c15cb32d83140240f19632a2f4038b8008109039b2000d8435977b3ae506d9c63160dcc497b4d49a5341b3378008969591f655cab0d50ca001b0b940e01b4698053e47c4f80b9000510a146419e82535829138b28001adb662946581a4688cd1923100084a9a0bd002379539470ae5987e09c594b00ac28e1700102100225a0540918b43a090dd0ea36c194618a15b00598a18a0006bc048bc00c768ec9d83ae000874301700001021259aa9406817594001a13481406b45608b14c41c001ac35c6a8558053d6514f5143000510a145e8b82a409a4848e0012423e484c9d2056210c1ecc91733380b0192cf14c0941698a26c0183d05f0da5f8959662f82188181301c5c4549bb196000509786f3d49a124206e4398a2b0690901a945d8a22a80a85a1ea0dcc48a41ca3907192f316001a437c2f21fc0112d102410d308004e040008de0762407615029e3ad429d200c1e82f86d0f6648b999c0580c96781301c5d8680b900a7b0f98f11e62d40c0085b0408bf12b2cc0b9630265a41fc1f817,
0x13141940003d2862813e89c0002f55282103e338312cd0500f02c07d0fc0a96700007a4fc490e603c5980213500e0d82f1de1da77c308920000f5a10962101844905122c444450d11f82716502b038b300112d02a62cdd0ea36c194008121bc4742a02c43a0902203359e0598a18a0000f4d782a01a0a89b2ca0002f5528081522ad6c00007a6b0d707e01a0a89b2ca0002f5528081522ac959075b00001eb4d0584e4228d93141f8028030161282c826044b48000a854a0c8162cf27a1f0499090722588e00007ad34d692b06e624520e51c838cc59372666f095800ea4e00a183d6309f09c80225a738e69cc0ca003a91434f85d8bc13706e624e32ff5fcbf4c59bc0009f0381772660089684d23e738e69cc61e1940003dea4e00a1b184f81c49580225a29c73a590fc1e12c0a54a22282ea57200040238b119805c06aca00a00c0c84a0b2098112d227a1f0499090722595725b08a364000a854a0c8162cf3141940003d69a6b53e91c42a054c58270023780037761c9f43607020015cb300426c3cc24169001330d58a915200c0c87e09a4702203359e008968153166e8751b60ca259510681a80f40ead653898cd89000ecb54008121bc3444510905607166016314874123140000f5a69af20e3d4dc998220418928c3142b609c93a0fc1348e044066b3c008de2103c0888fc138b281581c59800896815024058c518b43a0918a1ba1d46d88386512c0001eb4d68c424769e43c612c390920a24580003d27512d3eb766f45dc369082d23cc2b966008120042d8000a940682a26cb28558b817a0001eb4d68c6b8838ec0083286102059a23c8081d5ac024e581e1d001c240bf080b2cb10355a43f40e2cc2ba0c5670ab1500001e9ae14a2f4002a50640b1678d7182b300034669a290d68b801243ccb19517a01c5c004001c780432c1e628c4b07e09a4700112d02a048c59ba1d46d83281301c388708e01443d42a11d,
0x12185c8cd93c0780a167174342030cf8f204c089690e603c5980213500e4b86316a01c7980a00b0541840b80d5940000e967058b59528002766b45003002a62c1b9894a0260338c7110454de00225a204be0063a82c14617515c6391e1a61002ec5d0270200046f0d30ac1dc0c02f172b605690c2e466c9e03c050b38ba1a11e4098110e603c5980213500e4b8630910c204c0723b474a48780b82260e5232a01be4c98a04702e0356501b13ab2cc1ac25980b81a2d20001ac0601412e0e80180b054a94c50650004ecd68a06b60b01802c0000f41500017aa94208500e20e96b1271fc450a080516e24c7889216a2543f02a5a60001eb4c0600c04101b0ea10d6593326e5b4588cc12c1c05906c092018b58b014e160540090bc078460043e608c1b1460e214020ad60fe07c1087e05402808acd0b26280003d28624c0112d0fe028088e720a2c4660780ce2946385d1101444b16c3e608c0f82159aaa52909c3205b80d00718aa08df9be306b0c60893166634570090bc0781b10d0f62d84a82c0fc0a9660593141940003d2864245401a00e3113f8ec380018ea96b15e18074800e3c0218a8054190ac538605168c077000e3c0219380541a1608d8830d46d01e058168b38999370460d83f81f0421f81500a022b342c98a0000f4a1a7c62e270760ca11e0008731564e00c46037312290728e41c662c9b82306c4cc4e1bc1500001e9431401640505a0984dc4e0a71b007cf982311c21c0d0c50cc1b85b0950583a40485e03c3a0038362fa06c4eacb2164a16986a0b6231622d0280164130225a42cc498c11aeb305a0580780a16707e59a0005e82a54a6280003d286280388a80044b4538e74b41503c06744c4c98a05d1101448001008eb29569770143600f9f30322384381a18a198370b612a0b0748090bc0787400706c2c8380f81623304b1400b2098112d216624c608d75982d02c03c050b383f2cd0002f4152a5,
0x1038b304189a09c0c567044066b3c558160600c80d9180a4204c50940c40013e837684d10bb86d6204fc1c875086b2c56000684d12da34835a0c8000332beb3d528750860e09106817c0c845897288150890b513a06c8c052102629658004fa0dda21770dac409e80f01eabc1e81d5ac058b009e5a25903b2d52c627d6a0790600015338e3580e0e001a18a198370e900c010b587b21a1348f044066b3c3008f0122f0468e800e1084289b09e0d56904b0e40ac0e2cc1062682703159c2ac14a7702c0015285c0aa484aa98a5ac000bb86d620a984f35ab10c9c190053c4784f003a000508a24490580180216b6228fd49853234030150142582dc1c8cd070224d382515e18047809178234740070842144d84f06ab48258720560716608313413818ace002378d404c0582081e0be0c80816680225a0540918b43a0918a1ba1d42ac0b0300503e4190650005089d83a0180a80a12c16e0e46683811245c4b83a0d03501e81d5ac004090de1320950e8246282ac0b0300500009dc7d078030150142582dc1c8cd070224d382512e0e8341220020486f07407a0756b21d048c50558160600a00013b9240c87b82332e8f5880eb0023783904b31a2b80316b16029c2c0490d80245e08c0083744680225a0540918b3743a8db0650560716621d048c50558160600a000142276c5588327058024e581e1d001c5f8405965881aad21fa0716615d062b3846004090308102cd2020756b00014a6ac0b18f13ab2c002a526c0b007aaf02cc50c521a42884d258003582901800f55e058103143142a4042d82d04a96b95e064b3cae15b042b34001ac1420b1481032f815cb310f00c1e82f86d3aca35250f32c23405c818010b60218750362a83f80a0223580212e480a509d81301c91524aa33dc890952d71be4c83b31403e08566a4453467c79039314b2c0602a02802d4d9432ca4a56a8300004ecd68280da3b0480861be5c0b7a9f,
0x16280c8050160005081c00c0d2300202cb05a02c6582904a000a103835a0280112d1002ec5d0270200fc008de0664cc0b01b08a3696787f03e0840501159a628798dd21e584070d019e060042d8000a940681707c3b40183a0180a80a00b060b28328002840e0520250044b49a1fc290168a591f0ca001be3802f00243881b2b0584070d019e060042c10ac2816c00225a1fc0f8210140456694e566428932d12a8af4c31b85aa3e4918550b8b58002a501a05c1f0ed0060e80602a0280641801b5946281c0650005081c27d02c1a43782c0060301501405a064658291560481c0160005081c27d14a06c3486f0580b465a1e38e4c0e4931390c50002a50660046f00d02e0f8768030740c80d8153160940602a028064142ca0005081c27d0e00e00112d1f4490648dc5ae530690451b4b3c7a0460140456698a0ca000bc06d2ec284198160602ac001ae3580c80112d3743a8db0650005e0bb1af0363d42a11d0880cd6790624a30c50ad80c418c4a053232190102cd1560581802d0204546403e1da0e80d8980a41bc1600331403015014032000a10384fa1ac140f52be0cd67a29142b60002a507e05c23aca0c418c4a03207c3b41406f05800c0602a028000a1038ea56cada1ad05a3b03696c1200ec0a98b3ea7d87301e2cc0109a8070848940803f0000a43486f0580b55280d02e03c4c8820700046f2ca3143201f0ed0060641d0002849f41b8702ee1a8128a604a0b4c5016060001bc9ac01e0686208711c1308d0530c8081668660dc1348f0542243c42203359e024468e800e2144d84f06ab48258720560716608313413818ace1d21085e0ab02c0c01901b2301484098a12818c0283907c3b40786f05800c0c83a0005093e8372ee1b58803852e9080980e2eaa743412217c23002038116714151c43860642a11e09a1b83301a18821c4704c23414c3202059a3a4048bc11a3a00384210a26c278355a412c3902b,
0x10044b40080902201002865314b280014200e060178cf6240040480b0180216c00000ca942381004e2e80518a5940c8db0002845c40281805e33d8980101202c060085b0000032a508e0401388000a62965032374000a11750085a8070c61cc078b300426a01c9a1330122447683a02e0356500054a0200c02f19e00c118425b00c00300c000508bb81106e624520e51c838c9798b0009f0bc80100246c7b06a0b6b386f0d52ae1583b80000ca940401805e33c0180b0180c8752d8314000a106a2e603c00aba2a4614dbad41bc354ab0560ee000032a5010060178cf00602c0603236cb60c50002841a8b880a0024804202e068b486f0d51f61583b80000ca940401805e33c0180b0180c8dd2d8314000a106a2ea0140112d4043f8939af2164a16994718c5a8070911da0e8d281008e1e03385102e035650a54bc1752e97904c089690011bc6cc2b077000a94040180600196c18a00a5ec178cf006064060650005093e8090044b4ac8db1f66c82b0772a053c3982e068b48002a5010060178cf00602c0603000cb60c506500050ace86b00a00c3580c05402c02800284294030912d43b40183a37604c070192062088b88952203cb8a3846e0505e03d03ab590c2c55a03fc4fad40044b40a98b3743a8db0650a64643202059a004090de00c0ac0e2cc09c0c56704f06ab490e8246280c806000284294d600500a00c0c84a3405e4d687d334958d507c2202286880c074000a137a6fce193e86d00c4e1439533605e8d11e900c124361040260397b82a5ecbd402803032044b58b014e028060e90b00e88100903c230020420986a05f0740005080438f6fae09c527d2ef531a486b028018021841de438a69ab2f0678f38490d84100980e47ca54311c50547100c9020000e5c127d2ee432a63490d60148513f0220680398445ea20a99b02f4688a122d506534d597833c4fc00039704e293e9774141ac02a0c27a0290e824,
0x10260000300500800c0100000028c1500100e001238061c40040380048a0147080100e001218041c00040380048200c5100100e0011f80201c0040024900008c00000ea60041b007001c7c0000054a0200c02f19e00c0580c0600196c04702009c5d80f]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_8 : ¬ FormulaSat F_8 :=
  checkW2_sound F_8 c_K_8 11 c_Sw_8 (by decide +kernel)
def F_10 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_10) (List.range (2 ^ 4))

def c_Kw_10 : List Nat := [
0x1000000000000000000000000000000001ea001e90000000000000000006414de84c530000000b0000000079de6001e500000000000000000063229e478de27843c00000000c4000007800077c00000000ec00224007792f0012e001dd000000000030ddc000000003a76c00000003080000000000000000000000000c10000076800000000000076400300007612d0012c75c00759d500000148514ac2b2fc8821d2a4a4002180075062140be000002f4000012800127214840e5d3749d12f0000a800185d073c60739cd7312600000000bb2e9cb729c97200000000000000000000000000000000000000001c700000719c5710834952413cb90000000000000000000000000000000012300082000b800000000b7001c300000488007080070400485c0001bf000006f8000012000000000000000047c00000000000000000000b600000000000000000000000000011e000000011d000b50e0b42cd1c46c006f5bc2c91a465182c40000000000b045caf2b9bb45800000001384d2b48145514001ba6e5134491144000000000000000000000006e00000000000000010f001b71300000000001b66d5b46cc000010e0010d00080001b2001b100000000006c0002b0000000000000001af000000000000000001ae6b400001ac000006ac006a8006a400000ab00000001a869caa2a50c2a0006990b695a41fc00000a768da268400299a0429094219f679070019d6719b418000000000000000000000066800000001f87d000000000066400000000004b00000000001f00041400660000000000000000000000041000000000000029400000a400000001031ec4a1240065d960dc7a00000409950d8006507906c2928c0b0380a008090300500c010a004,
0x100000000000000000000000000014700000000000000000000000000b8000000000000000000000000000000000000000000000000000035800000000000000000000000000051800000000000000000000000008f00000000000023d000000023c000000000000000000000000000000000000000000000000000000000000000000000000000000000023b00000000008e8008e6380000f00000000008dc0000000000005145400000000000000000144000d50f8000000050cd434cd28d8008d41c8d233000008ca318c22f000008ba2d0022c8ae2a000000000000000000000000000000000000000000000000008a48e00000000008a0000000089c0000000000000000089942000000022500000002240000000000000000000088c00000008880000000000008840000220000000000050400000000000000000001400000000000000000000087c00000000021e000000003d2361d870000021b0000086a190013f000008600000217858004fa1585213000000b612000d134211840000020f0020e8360c82c0000000000000000000000000000000000000000000000082800000000000000000000008260800207000000000000206000000000000000000000000000000000000000000000000000020500000000000000081000000000000000000000000013d33e0380a01800007fcce000004f0000013b4e800001fe7f5fc7eccd331394e0cb001fa7e5f87dc00000000000000000001f600000000004dc00000000000000000001f500000000ca00000000007d00000000000000000000000001f3000000000032400000000000000000000c84d800000007c9f14d400000c77c13400000319334c9ef000003148c0008b001ee7b5ec7ac00,
0x1a357a000000028c000000000000000000005e400000000000000000a2cf4000000000000000264460001e00000090121ac0000045000005e000000001a84408c00000f3000000006907414000003c80000000164430028a00000a2577a22875d8000000000000000000000000286a140000000000000000026000a12833c40025c9600000000000000000282000003c000a0680000005d4ef5d00000000000ee9fc000027e00000001735c800001710027d0000000000001709f000000000027b9ea790000000000000009e16f9dc0000276000000016e9d400000000004200274160419cced254ec000003ae725b6719c0ea3a4000016c000009bd6b1a0e839c0019c305aa6e5a4405a26d000009b1679ac00000000026a000000000000000002690000000000000000026819800000000000099ce699a650000000000000000000039400002640000098ce49880000000986600000000166000000000059400000000000000000000000000097c00000000025e5900000000974000000097163000000016200000000005840000000580e315c0057ce20025b578e15765a5725956c000000025258002579595a00000000e00fe5595000564005625355c000000000093194000000000000000000000000000000000000000252002510000037e5093c0000000938de00000934000024c00000000005580092c000000000092928000000092648554000015491c00002460000000000000000000000000000000000000000000009164400000000000000090e4254c000015200000000009040000000544dd046400002f000dc540db53cda8fd4e244000014d364000014c000900014b3600006056154000000000013000d700000000000023e5294952000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e240400000000000000000000000000000000000000000000000002e12880000000000000000000000b800000000b7c00000000000000078000000000000000000000000040000000003fc00000fe00000034a13f4fc0005f000003ed93280771784800000b7addb72db0000000000002dab64000000000000b60fa00000000000000000000000070d6d7b5ad5b52d364800002d2b46d000000b3eceb3400b32cbb2800b26c8002c70000000000000000000027cf96459063ec606822084200d18eb16c4b0d8db098c002c1b000000000000000005d1d8751d0733e2bfaf98baf6bc62989aeeba00000000000018861d8661472170711c09e0cd842758360981042b9002b809cf716eb73d85aadab5ad000002b3acab1ac000002af0986f60000000320200605c0000031abaad000000000000000002ac002ab0000000000aaaa90000000000002a80000000000002a700000a980000000a94000000000000002a4000000000000000a8c000000000000002a2000000000000000002a1000000000000000a800000000000000029f000000000000000a780000000000000029d0000000000000000029c000000000000000a6e9a0000000299a6297a5a950017f0000011c160000000000002940000000000000000000000000a4e92a440000000054000006e1b4f50000000290000000017e0000000000064000017d1b28f000000940000000000000017c5ec9c00000a38000000026c9a0001f00000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_10 : List Nat := unpack 10 c_Kw_10

def c_Sw_10 : List Nat := [
0x114868d068015083e8c909f0ec1742380035cac1532a855caa9560a54180004e02f05204d4a2861885f9510065c45200057f0e1670d7a0b07c4195c80b0dc1c8c5189574003a934247e82806a0e41a83105a0a00092196d683040016e1821385c490088136a713d91f1840794d8065c4520001af2ea600002db3002713a11d17e3cd4c0ee1021880c29e00cb88a400035e5cc510005b42884e16c1602142229612a13831814540019711480006bcb8a1d0000304e0ed24230c1229d1dc2dc3101853c019711480006bcb7a171f21655b8fa1f0524051473046005118301801971148000ac0d7a7c3b00207aac5066b08c5ac057e524000704e660c0000c1385c910888136a70b7a1f1840794d8065c4520001af4f26080000c1385b50e8bf1e6a60ba2240c40614f0065c4520001af4ee6000000c1389c50b885088a584b2270c6051500065c4520001af4ea28851293068b596aad45a6b49712d7292001591485625240027f28eac0a48002f63d5579490001bc4e001508270c080f0720794d8760ba11c0126908c93151098472289499833046002c8f529051d1ea98001e1ca480150827168ace596b881d81853c174a384747a00934846292a884d23c538003c3aab2900054209c5a0b35652c85c40ac0a2a008e8f40126908c52151098470a600078755251cbc1d8002a104e2cf598b2563ac65c4a640126908c51d5109846ea600078754e8f4c00a252660cc123d292520a38591ea003c3dd0498ab126000792a8954a4c000f1550aa7498001e1aa054c930003c153ea912600077ea7951a4c000ef14eaa2498001dd29c542930003b9536a812600076ca694fa4c000ed14ca9e498001d929853a930003b152ea712600075ca594da4c000eb14aa99498001d529456ab88002b5526ad171000362a1159ae200028d34aad5c40031424c54a93018059528a6955a93564aa1422ae5549a4188f556ca614ba9652a003ddae2,
0x1001c798a30f216668018da06c0b8248120340018a30f00cc4c848d80063601a81005c12009028001c798a30f62241c9800433866ccd10500043a181000000304e02f0580a47608c3b00d171051002a10301ce026a504388603aa5c5e04452c2ec11295000d0da430f14a3fce682252a3f000a841fa59c8782b028a801d02453a4c043087022a5c9519e20cb60498a504e158708a7000d0c1b3482844ec7f20b058031169d8068b88003436c0294d78fd01201c7f8fe1fa0c8020052002843b9391067f0078002844ed1fcb00106ace68321b00d41c01c52a024038ff1fc3f4020052002843b9fa0be1094a0024d232807801508019711483a8834001422768fcd31a81406b0521300049a4361301bc1f15001c0703601a83201201c7f8fe1fa010029001421dc6702a3fe03c00a8400cb88a419d3b87540ea972524a14a8002844edaba3f6892d0cf0024d21ac44a9e0382114a8006aed10521ad33a09c7207f1c229c0003a690d581b13b20c02c8399e33a4180014428511ce600400a03c8107a1b80a808a9706c3685e84a2aa78835a9e00002450cb33564500009c08046c1f914000dddbe0702e244c0009c0804681f913000dddbe0702de658040f51582001f8001383c0270b8000dddc71780e05da499951bc1f40200501e658ca87929c4c0362a00043f13484317aa58000096246ace5806026a5171148002a10e79cd39872c928006846aa5791d0127e4fc1f73ec00109534130009060a245c8bd1b2304629a41180e0822c94b8984749d48e94853000038db3560c50b99ec0cc7584f149000270b40004fac39bbd7e0e07ac13a532ae0001d03c88d529a19a60b8388d300d04a1d43a0730e4003a931469050cf50081ea1305608022844c0030e2f11eceb0024d2054f6aa208a7594c0001486a4ee0024d2054f62a21327714e00014869cea8024d2054f5aa208a7554c000148694ea0024d2054f52a208a7514c000,
0x105204d4a0ec1187601a2e20a2005420a009e21c4301d52e2f0222961760894a800686d201eb1314a36800a8400cb88a40dc0ca12c7007e01e770ea9d441a3fc2a8301c409c7090b0164e4811cc0dc0c42b0fe000d0c1b348284334020055c2b80668f63fa4ed002d91b459c880650963803f000686d20a113d07bc787100302e0a07f81611e0d44182252a244251e1002a107e8a00720794d83b030a78158145400e81229d1c4001a1b4807ad81adb46e3c41c6d17a3bc9243da9d0049a48a0bd09e36800a8400cb88a40dc3b8754ea20d000d6da371e20e2907105f0a84c4048073e27c11f0320501094a0024d2a44f425133200c0b14c0f236950800e3c41c521ab0102f4019cb1b292ccc1e42faa7c3209800e414450155440093484317aa580071e20e290d5b121b4005420065c45206e1cb1b40d8ee1d53a88347f8170341bc048075beb784e800686d20a113d482d6da3246e3c424668015083f45004f19a1114b03903ca6c1d81853c0ac0a2a00740914e8e219c4e80034307ad81adb46a9953ea8a471ec00934811054a5c0e038002a10032e2290370ee1d53a88354a8006b6d198ab10148388012690d8149500430c2a580035b68c290d68dc0049a40a88b2cc449510430c256c669a4002a10032e229072c0182e0920480d0d802c0100299b3343d86e1a1278578139dc3aa751068ff198698068251ee38854abe57a6281885652c001a1836691118a09390049a40a88b2cc445510430c256c669a3002a10032e229072c0182e0920480d0d802c0100299b3343d86e1a0278578139dc3aa751068ff198034128cb34caf0710a85766241885652c001a18366911189f9020049a48a04f29c1e40e038002a10032e229067531a082aa1280181005c120090284ac4e4980f63b8754ea20d52a0022403948ec51878a420e370c38dc2040240398630a6100071e628434cd8c50a800c080120f0024038711b81e82d870,
0x171c1c1bc96e2e05d84f00a28e2787c19031e638a49830001c0bc8fb0002702011b0ce6e80037c0e0de4b88f60002702011a2e06f80037c0e0e1cb78b80103d4e20ae15a19c0009c1e01385c0006b4e38383792ed24c4780900e31c9a8db0062401b06f13a0109c8ff00a3f42d0a61262100e2951ec3642f1a82c24b022a9800050d8a83d61cc48d689f06a0207a8fb3845cca297b1023bc8504e170414a32903d29a0dba503ea024038c92a81ecd8a613be5e94e8c82a4290d5a5c3b2a294c8320b400c478355424080d8585280b47a0520ca439500d551c2247210d1c293c2f0a61262100e29553c5200014307ac38d689f64c41c9c80a28e2787c19031e638a4995306001bbb8e2ed24c3810a01451d142821a033d0820f0cc0004e03f3ac714c1897000c39bbb5b71ce29c817692441512a7f0002701f84c01451c0c8971040841001f0665240030e6eec99c73577145dc8100311e0d46e87c0083f80000621c0218910c620429938ff0062401b0dd0fa00003008624c9c848fe01201cc398630a6100071e0104347e80348028ca787a000c540300862c42c7b00311e0d44884a0000180431064641c708024d20441529708417d4a00062ac38521ab1b4009348110547a94b8420be4246f801508019711481c2770ea9d441a3688515c0b8034128750e81cc390314b2a500034369050da30e20103d47d8b1214570758b30822042709705a1b5500b71de354be29e1c403811a971ac118299772906e13608b02aa88012690861854b00068650c1eb461486b4708081ea3ec579a24ae498598b208203811a9738ca14a32925424547403d1e4a54a40002860f4d68a10e32c06e0081ea6ec748ba394724e41c750e0004e2881c260c6e000686d19be3946f6cb4380e201451d1622b4548a40032d4e49f2ce0e10103d44f1491745d88c1171d444ccb02f0580004e26f430001a1b466f8e51bdb2d0e09f46e0000182701782c,
0x137e2384d29c290630f60580049a40885052e64409860528b8849ac1316524003436926b4bb1731400207a9bc06e2cc209ec1603ac8a8e8000ac2d9b7968ededc3b7c6281c43d04d0e4094d317f0f44b022a983981b81a9811ce06c2c0081ea704970992409f44709a5382c82080e0d42c0758530d2a589097328a5ed4e948198008098605289a40885052e001a1b4935ac54498800cc33c040f51f6634a480a28e87053a1a0ae0004e09307a1a14a8a60a43d01689e140a80c191332c06c2c29401c1a828297290001a49ad13ec54380cc0103d47dac4318524000702dc5c0bb27714e0004e05707825846800692df03838f6b49f453272078028a38190420800f9493060004e040168001a4b7c62a1c0bb8a00103d47d9242464280037771c1c0b71702ec2780c94901451d0a2134245a8c18081ea3ec570ad0ce001bc8702dc5c13e06b12602c55965154584858a72be001a4944696d4ca103d0f4034660cb2704dc65000490c3aa58720b857cd380d04a1d43a0730e4001a4f5262a50c1a8021409a43d03513c058029091be694700e21fa2102d1ea0bc170068250ea1d039872062158668006860d9a408f1fe20c1129525e005420930720794d83b030a78158145400e81229d11e001a1b4862a0188700861cc488610a3582780000c1380bc16029026a507608c3b00d17105103aa5c00343690294d7893002a10032e2290368ee1d53a88340031561c6b05208f002a100301d5c4520478840b4178151e00d6a78ed1795364a49401152e000a1b1507ac485087a47e31c048070e216c3800302c53c3d000e3cc540410b1085a90a80a28e0641082003e524c18001381005a09e05a1b45c08e51a4b8b29af48a7cc048073e89289a14d06400c4884a0083f8868e41121ad4f29c1ec3701e8f210824c530ff1b20147e85a0bc438328520d8a814a80e046a5ca4000286c541eb1235a2848508f0103d47d92424623c0035a,
0x1290001a1b496285ddbc806002a10032e2290770ea9d441a000d61aa1480c0019142ee0404906413001c8000501e2280aaa20040745f2974d21a54b0006296d8d582e0be134738425280b80103f28406d198f90b20981e21b5ba10c8e269046038208370c0350a19440ce2bc1814852e001a1b496285ddbcb7b0ae0701c001508019711dc3aa75106a950040fc2194205e0b13482301c15c1e00a28e0641082003e524c18001385214b800686d24bbdb554c1a9880700c000542029026a50c909f1a61d86905d1a211c001acb6aa995737714a0fc00a841105c4e024632e26d4e09f1a61d86905d1a2350239432880093482301c5214b82e08615c1e00a28e0641082003e0cca48001d02707491939600c0809006c0480d00400a66ccd13004c16030916000d0da4b142eede5bdc7d06000542006044b88a41d23a27400e29524a1094a000358df4d509f05c024038c63de4cca500305c120190170500100299b0600fc2a860000c5188b0e0b0318a58031ae404048070e205c3c05b0e00c000006622c388583f18c52c018d72020240387102e1e02d870008014cd8300201802c03f000c5188b130c200c0b81a0aa0b8248d73280018a31161c4243000302e0a02a82e0905303c800628c4d871070b00100299b334360980300200018a311626c3c1f80400a66ccd0d8020464748530d2a58980260980fc0d85822c19c1e86852a0004e057078028a38190820dc4982104007c1994901c1a8010130c0a51348110a0a5ca4080000d0da49ad0860100299b3343609f0ea2304c0180101a01989e96b15c0004e03f158028a38a60a43d01689e036a80c68a7586524040f51f62807b0b83061e8c8ae20b00f4342950c210c2986952c2384d29c01c1a8010130c0a51348110a0a5ca4093000d0da49ad2ec200020053366686c13e1d445c2986952c4c0180101a04f4b58ad07a1a14a80a28e0f02b80e0d433c330800360004e170,
0x109a39c0d8f101ea508383e00c6d1321e52faa7c258650a41b1500274d641808050022a5c4486b53c9a8c102f0382e5448d608c5201508b02aa88012690260c0188001481c41700b0586e48911122043c0032d8c8070040f537a76cbc83006247d3e23b518a6c4084e12e0b436aa016e3bc6a97c53c5200e0024d204c000a42ec0a84f02d0daa80cb1130363c407a9401c08d4b948000284bb07003810807a9400027c0991d00c0c4004af01e0100280f20854c9689953828ca892b08aa60012690220a94b8490905400e0da0260b8001ab062828158060008fc128250560012482f0dc0ac001450580c408000ea60ad2a0060000ec0805c1be0c42b00d3f632c9c13719455ce619f4a423c158006860180200501e410a992d132a70519512561154c0024d204415297092120a801c1b404c03010000d0da482b01201c629320a800c0b0120341bc4e80400a3f4420bd01e04c00315356c3c0401c1fe0580284f088a587e883044a544200f1f84bc0a2a0000c54d58a502602cda9b64ce2344b0633666c932a2650279947a9f34c5fce606e06a01839025570135368001380bc161d8068b88148135280207a8fb0186005121d42e0054203903ca6c1d81853c0ac0a2a00740914e830086001a1b493540407d80c0103d41e1801448750b8015080e40f29b0760614f02b028a801d02453a0c02182e000d0da4b1400c13ce59140060404906413001c8000501e2280aaa20040745f2974d20701c00652a0018a1ab05c00ce58101200d8308120340100299b3344c007858000c50d5b1100c72c018101241904c007200014450155441841c0f20040745f2974d21a14a82e0861641311c06e8d41e806290001a1b496285dc1e02f0583e41a2e205204d4a0000182704a05103aa5c00a840720794d83b030a781581454011c180006866b3a94802f0a98d502e002a109382252a27c698761a4174688d40740914e8300860b829857,
0x100c09c080150000d8a100a1f6030088081ea028c00a243a85c00a840520c41702d054090001420720545c95620000c0b05400401c0900f00a098ba8c4028000060015080a41882e05a0a8120111385a42681a060000a10392ee028048c52644c4f700042545c010371080107e81701e0141300202a25028813002a101483105c0b4150240002701a80a28e0647304c0600841001f066524001420725dd8701a1ee0f8ac00605603417a044ba4ec1280b0586b4b19404f0479221030063743e8c10381f8ad0773fc9610ca701623f82a8170342084a863030214070015080a41882e05a0a8120001380d405147032398260300420800f833292098001420725dd871090046201f15800c0ac0682f27495502a6040696c1280b0586c12fa234fc2d92387b186088d516227e9d85aa4114800c4884a18006c5295942c9b8578e10aa05c141221dc18811927004005420290620b81682a0480004e03501451c0c8e60980c01082003e0cca48002840e4bbb0e20e0540582c156591111721100785516043c5b45f81535858ca027a182070d496227e9dc6001b002a101483105c0b4150240005081ca7d0da0d40582c156590ee81e154580eb8150fc568e980e14a564930020005081c9ad052010c98780340a00010e82603c7d23200c8d0a40015080a40783105c0b415024022001bb83010e04c001a905c2180980034e0b45e00e000694150bb004000d18242fca88088009980500a2a002200263018030a780880098408c1229d02200260822136a700880097e0780f29b0220025e01d516a6808800976070bc2990220025c81b1e6a600880096e0540ea970220025a013088a5808800966038112950220025880200866ccd0b408003811a973d61f43e0de3863c01686d54000c0b0920c82600390000a0985d1761ac119510001385a10880601451c0c82e0420800f83329206c7880f528009348132900a8000a402202c16108,
0x100000c05000000324010004220046400100083c00248000038005290049080100e001484008b6002054003210002d400015000c64010ed0220080048d0025b80600200121400000040270008000d80080582c0206b92f2202de0708604b1ca2344b0210fe38ca097403a0500c8000d60044a88249c4d83e0040100082d86f00e00410800040270b60b129a4d0070150260010680300601c0300d0000100700900a0380900f0140000180d0080200107013a0c80380100082c050040100085087700202c160101522a0ae9880140ac0682f19c80900a5a1189cc0a01904a1ecaa0c916c3b4088000402704a0371b631c0d81500000d0880e0080200107100e00481a433e44793c80e148548640b52dc030000201382501b8db26a06c0a80000683c090f70140ac0682f40e819312094cc0940582c020430258e511aa0c3f8e3282a00910e100c528998040100082d86f00e0040e8000402704a88249a4d80a8210280640000341a03c7e80100e0008680202e0580100001201c5c95600e00c0305401e0480b1750300001009c2d213418015000c3c0100200a0028b80f01e0200041302c4000400086001c0380100084c028050020008780802c0040000700c0980a800e3e004040f500207c0f01a00c000bb0151f608000179002760008150009f00a0c40280540039403018c0c015000e38108620460540038a03a3080e815000e100e0c10380540038301c21407015000dec098510260540037c03630c11015000e24088c0036054003810180300a8110001c41018002a000ba81f1440540017303c8740a8002e20690b8150005bc030345c4054002b1002005420060620b81682a048000d70150160b0080a915057495013096394f38180fe38cf1823032000d680607c0540300007a028050100000d80c9cc0580400044702a00c2f0160a80080381201e0142d10807c0182e00d05e1d43a073056094001430200f8e602c,
0x202402801]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_10 : ¬ FormulaSat F_10 :=
  checkW2_sound F_10 c_K_10 11 c_Sw_10 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨4, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨4, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨4, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_8_eq : (fun x : Fin 4 → Bool => f_7 (insertBit ⟨2, by omega⟩ false x)) = f_8 := by
  funext x
  revert x
  decide +kernel
theorem f_10_eq : (fun x : Fin 4 → Bool => f_9 (insertBit ⟨0, by omega⟩ false x)) = f_10 := by
  funext x
  revert x
  decide +kernel
theorem f_7_eq : (fun x : Fin 5 → Bool => f_6 (insertBit ⟨2, by omega⟩ false x)) = f_7 := by
  funext x
  revert x
  decide +kernel
theorem f_9_eq : (fun x : Fin 5 → Bool => f_6 (insertBit ⟨2, by omega⟩ true x)) = f_9 := by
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
    ⟨(fun k : Fin 4 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_5 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨4, by omega⟩
    ⟨(fun k : Fin 5 => (18 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_8 : ∀ t : ℕ, HasCircuitSize 4 f_8 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_8 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_8
theorem lower_7 : ∀ t : ℕ, HasCircuitSize 5 f_7 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_7 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_8_eq]; exact lower_8)
theorem lower_10 : ∀ t : ℕ, HasCircuitSize 4 f_10 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_10 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_10
theorem lower_9 : ∀ t : ℕ, HasCircuitSize 5 f_9 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_9 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_10_eq]; exact lower_10)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 6 f_6 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_6 ⟨2, by omega⟩
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [f_7_eq]; intro t ht; have := lower_7 t ht; omega)
    (by rw [f_9_eq]; intro t ht; have := lower_9 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨6, by omega⟩
    ⟨(fun k : Fin 6 => (17 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (3 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (3 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_6_eq]; intro t ht; have := lower_6 t ht; omega)

end PEqualNP.Outside.V_meta_96340__k10.Helpers

theorem PEqualNP.Outside.V_meta_96340__k10 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (67745443044887685681943804318551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (67745443044887685681943804318551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96340__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_96340__k10.Helpers.lower_0⟩
