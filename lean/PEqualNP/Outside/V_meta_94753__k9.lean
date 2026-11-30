import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_94753__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (9590318634440660758995467628411574135 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (519980452064745335 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (123164503 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (1879 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 6 → Bool) : Bool := (519892489792325495 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 5 → Bool) : Bool := (121046903 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 4 → Bool) : Bool := (1847 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [14]⟩], 15⟩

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
0x100000000000000000000000000000000225000000016900000000000003e1456859d02002240000000000405660000000223596228840040000002200000000000590000021f000003fc00000000000087800140008742758e1c0021b000000000058800868000016100000000008640000066000000000000000000001142d580000000057c000000013c008603d57a178580085614000001942084e1230e118415d570000b00083cc23fa0e00000834000020c000c1110c082c000000056c003f400828188242b00000000000015a00208564fc5615700000000000000000000000000000000000000fb0000081c0000000558bf002063e887000000000000000554008140000000552040000054c00002030000080a01000003e4005480021a0021551540be00000000000014f000003e0000000053800001ff7f8bd0000000000139fd5354c52c0000000211fc000f7001fb000003d9fa1354a524f50f0000000013000000007e400000007e083208007ddf6098007d400521f4204bc2ec8000000001f37c9f12e8000000000000000000000000000001f07bc00001477b9465143b7b400001ec3d1eb51000000007a80050c0000000001e900000508005040012c00000f3000000000000000000002e400001e85013f2e07f2dcf24f8b60e8002d4000007e0013d0000079c6418de64f1e52d1e44ed3a1f4f1000b3001e3789e10e5e02c9df779dd77062001db769d976000000000000000000001d7001d6754b12c061000000000000000000004e4000000000000750004e000001d3000000000000000001d23c000000000007c00000000ef000007447b181374d800000002bc000000000000129d03b8ed3b0ae3ac380501b0400301807004020340a,
0x10000000000000000000000000000ca000000000000000000000000015989622789dc000000000000001870000000000000000000000000001860000000000000000000000276430009d4000000000000000000002f000000000000274002730010b9ca71000000000000000000000008d000000000000000000000004600000000000000000000000000006b00000000009c0009be6e0000b000000000061400000000000000184000000000000000000000002e070001a80060d0a4250823000608119b66c001816017f5f97d0017c41c000026b9aa690000000000000000000000000002680000000000000000000099c6900000000009980000265990000000098c00000005ec0000000000009880000000000000000000000000005ea61000009825f9780000000000000025d00000000005e4000000000000000000025c1565b96a59002580000095c00000000025600000001781500000000002559500022e530000000252000000008a14c00944000000094000148c9001061a0c8224000024f0017793a4d930000000000000000000024b000009280000000925769200091c0000000002460024500000000000000000000000000000000000000000017591000000000000000000000000000000000000000000000174002430000000000001730024200000002419023f00000000008fa3d8f23b8e80000105411728e63840c00000c78dd715c236002358d2338c8000000000000000000000000000000008c4000000000000000008c000000000000000000000008bc00000000000000000000000022e00000000c600067000000016f00000000c52200000000000008b40000000000008b22b5b96d5b16b00000310198a96a002298a22789800,
0x149c0000000002c6000003700000000b15b6000340000036c333680000032000006d4000000017029000210000004822364000001d00000b100000000b0cd81040000076000000009e35c9d0000010000000001200e002c2000006d0d66cd26b040000000000000000000000000000000000125b0000000004900048ebf4880035475002be0000000000af5b2af2bb00000002baae5b1002b86c00000000001af00000add2100000ad9ae2700000074ad6b400000001ad002b3acab10000000000001ac000d400120ac11fabcd30011e4751c00000001ab26c00001aa0005b0011bab847ab51a6a6ac00000000d21ceabaa8000c400001196a09a4609969da6aa40069517aa00045828a9c0000000000303440000000002a6000000000000000002a50000000000a9000002a31caa2a86a0a7c00a7898a75a4000000029ca6c000029a000000000068c0000000454000000000000000000005a0000068a9968400001a000000000000000000000000d0000000000067c000019e25c9600000001146769844c59000006729766c0000000000cf002960019aa56942549444999a4d9844400000001c40000000a48ce002911c0cd24c002480000000a403fa3c0044000001976580000000000000000000000000000028e0000000000000000028d24400a3000000000009000000a2c0000000000000028a0000000289a200000000a1c0000000000000000000195a18000028500000000000000000000000000000000000001940028443c00000000019300283000000006f439920000000191a080000000a046e33280001900008f32d8f000000027f63800000009f800238009f46d00000000001627c1b000000006350d000579ee7a00000002796318b62800,
0x10000000000000002a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c4800000000000000000000000000000000000000000000000003110000000000000000000000000000000000000000000000000004ca9730a84d45f000000a8ea4d0e929c7a003103a0792985e72c000000000000000000000000000c3ce700000000000000000000000170970ec370cc2f0a4cdca725324c5c800000c2708c1c00c1b05c1000c0f020030100000000000000000000058a5398e53913071f00bfefebf40000000bf000002fb002fabe4000000000000000a438ce2384a3be2f7bdaf5719c571000bd0e00000000000002f3bc9c3709c1bc6f0701bf6f9bd37dbc031bb1241a002ef10d2f0deee4b824bb6ecbac00002eaba6e8b9c00002e603c04054004b5ba0200507ee54b0deb92e3000000000000000002e2002e10000000000b80000000000000002df0000000000002de00000b740000000002dc000000000000000b6c000000000000002da000000000000000b6400000000000000000b60000000000000b5ed60000000000002d5000000000000000b50000000000000002d3000000000000000002d2000000000000000b46d000000002cfb3acdb32cb000a200000284091e00000000002ca00000000000000000000000003752b0000000000078000005d10ac90000000077000006e52a00000000a00000000000000006e2c86dc000000000000001294a03600000b1c00000000d4230009f00000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031400313000000000000000000000000000000000000000000000000000000000000000000000073dce734ad0000000000000000000000000000000000000000000000000000000000000000000000000ac00000000000000000000000000000000000000000000000000000000000000000000002ac0000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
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
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_6 : List (List Nat) := LinkN.enc2 4 4 (LinkN.rowFun 4 f_6) (List.range (2 ^ 4))

def c_Kw_6 : List Nat := [
0x10000087000000000000000000000000016786e1a0021900000000000008409a18599650000000000000002d463002170000059000000003dc00000f600000000002d00000163000000000000000000003d4003d000858b358961000f35815f0000057a15000008515d000000000000213572128455b00210000000020f000002c8000000000000838003c8008348356a0c82c0082a090000056417820b1560b02be07818003c40055c623c205559552ba0400203001542b55380800002012b000548000dc1b544470d8611805f00200001ff095fe7f5fc7ec00000007e800000000000000000001f9000000000000000000003bc243b8ed1788200000001f87dc002ac0000000000002a800000007d80000000000a900000000007d400000003b1503ac0000000000007d1f3000a80000000000000000003500000001f2000000014f00000000000000000000539f17c0ea7bdee000007b54d07d4c52ce93a000000000b1ec7adea529e900000000e77a1e7799e552400399e429ca6294a428ca2001e3001e278548780000000000000001df0000000000001de77400000e551ddc1744600000001db114000000000000518002840000000001da0000076400760001700000000000000000000000001d70014500000759d551000001d450c002040039000000800000074d427485b280e3505d11fd403893f1f93e0009f7413d73c004f0004ed3a384e02789d001ce73539730000000072c0000000729c900000000000d05a000004e1c80000071c0027000001c60000037c0016400001c50000000000000004dc00000de000004d8004d40000058000000009b0acdd371c470dc208dc100000000000a8007009a4d09936c1902c1600811018080040401403,
0x19d00000000000000000000000002730000000000000000000000000062729c400000009c26f9ba6d000bd00000000000000000000000000017e00000000000000000000000009b000000000000000000000000006800000000000026b00000000bc9a800002690000000000000004080000000000000000000000000000000000000000000000000000000bb00000000009a00099e66000135f665000002e97c5ee6498c000004b000000000000000000000000021800000000000000000000001281d9897a986602e4b82dcb60025f5e40000000000000000000000000000000000000000000000000000000000000097849000009765c96c00000005e00000000968000000040400002590025895c0000100000000000000000000005dc0000000958000000000000000000025500000000000025400000000000000000176000000000000000000005d6530000094a5194000000ff19e4f0000000000000003fa4e000009364c000000017492c000024a926480000091cfd00173198851940000172002469164490c00000000000000000000000000000000000003f171000005c2420000000000000000000000000904000000000000002400000000000000008fc000000000000000000000000000000008f8000000000000000000000000000000000016f000000023d8f23b8e800000008e56e8e2378da350016d8d00000000000000002e0b438190fb002338ca318c0000000000000000000000000000000008bc00000008b800000008b4008b00000000000008ac005b22a8a40000000000000000000000002280000089c00898000016b00000894fa8900000000000003e40000000000005a8003e22388a21000005a448001680022087e1e87400,
0x1346c1000000000034000001ac47ec0000006ac0000000000000000033c7600000afc00000001d43f0003e000000801a0c0000003d000006a8000000024c921d000001a9000000011e47414000006a000000000a00c000ce00000001a7af9a61cc000000000000af4000000000000af000002bb00000000001c800335a51c4003304e0011c002ba002b9001a4ae2b700000002b6ad51bad000acc0000000002b246800000cb00000001a3ac6b0001a2abcca0000000000002aeab40046400ab000000000009100000000000000068400001a0000000019f462abaa99e6747000117324900011623c8e00000002a92359caa19b4540000000a9ea6a96a46691413400231993200031c3c6600000000319131bc0000000a8ea200000000000000000000a8400002a000000a7c000ee9ea7512444004408b0008a000000029c0000065d0f000000029b438000000000000a6800a659600000000c5000000029843400000000000000000000000000000000654000000000000a5e9643000000000019400000a546e00000001936480000000a50c4a4e92a450b002901b489a3c0064590428000028e30e8d0028c63d8e000000018d4268ba280000000a24271b00000000000c263000000000000000000a20000000000287000000028600000000001ac000000000000a148800284a0c000028200281a027f000000018b420000000000000000009f8c1000000018a000009f589300000000000000000000000000000000009f27b00000000009e90700000000009e588000000018700000001862fc00000006144c0be78001060018421d0500277001040e8000000040c000000060c6a00000000002f98207000000009d83900069000000000000275605805fc00,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030e00000000000000000000000000000000000000000000000000001bf6f8000000000000000000000000000000000000000000000000030d000000000000000000000000000000000000000000000000000cdbd15c001f47c00000369bc1584410c32000000030cc2f0a000004c80000000c24000000000000c230700000000000000000000000074c706c1704c0f023640000301c02ff00000bfafdbf000beefabe400be2f7002f600000000000000000000360d7bd6f46eef3359304bd2ebc80000000bc400002f0002efbb8000000000000000551ec7a150536e9b94b52c4ad2a4a52835527000000000000079260d434c976e1266deed6d9b5349b4079b30a5b2002ec056eb496ea49010ba6e8b9c00002e6b96e4b8c00002e20280903c0048db10380d04ae100042b82df000000000000000001b0002de0000000000b76dc0000000000002db0000000000002da00000b640000000002d8000000000000000b5c000000000000002d6000000000000000b54000000000000002d4000000000000000b4c000000000000002d2000000000000000b44000000000000002d0000000000000000002cf000000000000000b3acd00000002ccb2ecab26c8001af00000104226b80000000002c700000002c600000002c50000000122b10000000010000000211489600000000780000048477b0c00000510000000000000006b520254000000000000002c20005000000000000000013c310009400000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004cc0000313c48000000000000000000000000000000000000000311c430f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_6 : List Nat := unpack 10 c_Kw_6

def c_Sw_6 : List Nat := [
0x1000290d2a08000a8410a1c35e0f9042cb000290d1a42006344cc151026b1cd296835c6bc033132fe002bf870b386bcfa908138498028080a44ac940d4001d49a123f366028b8a4548890d21000490cb6b415d006c2cd98d15603a87984f59eab05395d126b38033132fe000d797536400d851b21a245c748f10eab2d5b8aa1681dd690066265fc001af2e636801b091b43455a1f51ec1416884d0ba20c1fad300cc4cbf80035e5c4fa003064345589f42c42516804d10220c1fad300cc4cbf80035e5bd2830601ebac6c8d6300060bf1b3364368da03200cc4cbf8005606bd3e20d02048d792f15e0bbd772ed3000003827336800c190d13449547984f59eab52a15d126b38033132fe000d7a7936600c190d133c9407887559668d2c8b40eeb48033132fe000d7a7736400c190d156a9587b0505a232d2d08307eb4c033132fe000d7a751b43696313060ac1181b02602c4d83980000ac8bfae43000013f97e5c66000017b246b88c00000de34400abb1a20741415c126b3821842062001508405046bc3a2671b4b18da1b336403c9197f2fc9d165800f0e60000abb1a2c017eafa62658c3bad20845f818a74000a842018035e139352cf001e1d5597f002aec68aff5f8be57bb13166141688314e8001508402fe6bc3a266596003c3aa92fc6a9068015763457f2fb5f0bd97ab13598001508402fc6bc3a265596003c3aa74e86c86d2c63686cd3a1802fe5f807923001e1ee82825bca08003c935e6bd4100078eb556e282000f156a2da504001e1ad35b2a08003c15a4b5d4100077cb456b282000ef1682d5504001dd2cf5a8a08003b959cb4d4100076eb3569282000ed1662d1504001d92cb5a0a08003b1594b3d4100075cb2567282000eb1642cc504001d52c75d0c4c002b558cb9d89800362aed7331300028d50adf626003142825b0a082080f58eb34d7ac65cab6d5dae15baa84d81235d2b2d652c9590003ddb13,
0x1542064582ca0040449c09836a6106d9c9050000d58a420e59517a7b1ba4081480205c4146d93813001c0618b05059cb28003562918a1c90f012c4d01501a25c698d2001c798a10d31602c2301b1ee0540689636e494142c7000a8490a1950a7240104b0540b89c0995a8000d58a462842cb396731687c068b80180a0109af000a8405846070b1c001ab14904801938000a841096731687c068282706bc058460704cc011cb05c4146e2c70006ac52314212594002a10a2594350335a624502104044b24001ab148424049cb00e734e61383960008743017001c0602813412c580195944dd41a160ecb48198590d459428ad3000159508b604eb1d3081c226394081230f88c1081f13c65fc000090e2d0c5b9f3428b0000abb00cc4d0e209410908648bb1a0b38000b55425fc000712f2279581aa16c0055d8321b22bc5703d5942b41e2c91561cd640000e2ac0d50a516a0055d9b206c04d638560aa2e0218b70842d8188b50921305200054207c0906f296b28270671943a8bfacf00002438b432ea8c000abb1b40d809ac70ac1545c04316e1085b03116a124260a3000a840f8120de5296507417467c7497f596000048716865cd080015767d01b01358e1582a8b80862dc210b60622d42484c1440015082002e1c42ead3124128469492feb24000090e2d0cb89f1002aed28036026b1c2b05517010c5b84216c0c45a849098284002a13564048c1f159a474429142905fd640000121c5a196f3c6040919e314828c510a10005d9a147b4020002b2a123c8416691c402b2000009636c40d5a2f02a8c918a3045e0010953443e22d050d730000c688c60009f587377afc1c10f004512a200003a07911aa53433a2150619d10140243d0790a614800752628d20a1a1d02048c528a41462885080061c5e23da0a000a8410a1f35e0f9052cb000290d4a1c000a8410a1e35e0c0792cf000290d3a09000a8410a1d35e0f904acb,
0x159c2a88d8bc240b482e8810e205c102d3000394c08b5542130bf8000e25d8190070b02fcb084f59e15c5f1590eab2c110391de0a4349520042dc9c00c08255cad0cf59a5901fad3002aec1903636004d638af15c0f5650ad078b24558735900003880614a39400abb0640d8d801358e2c02a97b0865e8598505a23d04a2d0000a840f8120de520bfaca0980003897661e2d4a80e933e2e83a2cb1d43283384e59e394d811303809d6397f0001c4bb09f0980409185d1021c40b8205a60005a8b02f86715095029452c2617f0001c4bb30f90252008123292234250925925208a08523ab20bf8000e25d8b91742f027ca80015760c81b1b0026b1c578ae07ab2821263062988000713556e0528b502654163960000c3cd58b016c09d63a643d85f0ce0494c0070898e53605fc0007161f204bc84c2c06ec001ab55c1240812316c29c648bb1a0b385511b1784816905d1021c40b8205a60015080b0340055d80662687104a084842d4bc849098804999bf160b1cbf8000e2d08d80f70182604c81b0041f008a752ce0340a0000e2c3cbb93300a4e470108088224310760b80e8128516106cc020c50dc574049650106c14502419a1a0200102462d8538c9176341670aa2362f0902d20ba20438817040b4c2382135e0015080b034b1c00abb00cc4d0e2094109085a9790921309997f16000038b4261c6fc029e23c2780a39df00051196c642ca01c9b1060542181985910e00087315636c9c019384022940034261d1ec99a013e4ab934a6842624d6704c09297ca801358e6ecb017f0001c5a11ab160008c30574160f96581103659c0682808c02d63800542064581c95944e04c9330006ac5216000e160c4960060b3ce580202206cb380d08c02d63800542064581c95944e07b80c050594001ab1484289980737e4cc0010e20c42a098f702a3dd11221440001095172ce054068f703611805ac74528a13e1c42c00c167800,
0x1596280870f523eb444010b1623396600054229c00abb00cc4cbf960438825042421ca0440a032102000389420800b4999d101c380d800a0126e4dc12c2560140400f0280c838840098000389420782040500905a4cc1902c3a20386f9b02544a494122286508000710784fc3880a0120b4998320580dc319d101c270d812624450c400000e20f09d84c014024169330640b01b9d101c274d81271a8488eb1d50001c41e13d0807440700f0802741693337c014e813f0562342509259200072811028a845397f0643849f13d0986c000071216174028082584a43e9bd0a60280496d0562342509246e8d91a1900081000700f51a18448ac9000a84538015760198997f2c087104a08484394088140640003890b8941300906f03c0bc0b21d10c0a8011882d6054068960f86dc928eb19419c2700501003c2d8c41640c16787f0da2081f2cb1404387a91f5a2200858b119cb3000abb00cc4cb021c412821212ca00039408814064a845397f0001c48583d0803e53b82a02a0344b0071020881c8290d23e08187e110184b498213c308560050b430c0b019088224310765a41702283a04a1440200e18a1b8ae8092ca0200782419a1a0200470426bc00abb00cc4cb003c592554aa2000ba80c260020f80449c00c0280783781203eb281a1182026ad668230e205c102d32fe0c80007114229c0a80d0f01f04b8d31a4050190000e22848688100a73c7311410a6a16413c51854c220890c41d96905c08a0e8128515a6010070c50dc5740496501003c0a02419a1a02003208e084d78015760198997f2c00f1649552a8131030195942ac000711432c02e80527e0ac468e151c558220890c41d96905c08a0e8128515a6010070c50dc5740496501003c0a02419a1a02003208e084d78015763c0251a95925fcb003d4304856a20f23cb3456a05032b28000711432c8260102462d86c00157601989a1c4128212116014e3245d8d0,
0x1122b240d001576019899600260d43005f0bc02d639af2fe10000002e3d0c60910913e224081233fe7f4fe1fb3f4000bb361930204028e01be2744e00028850a2387c0721f8440020f6150050090f41e42985201e04400002e3d05da39430981503d80a0f41e4298520f80944a8170e03b8350335a659961a725747e1431c80060c86899a3d64100104c01c0200482209424964ad4002aec033132fe580098350c017c2f00b58e0000143182401ba951621227cbb86f008440a32943a60143886f0baa800d0460102c4672cc002aec033132fe580098350c017c2f00b58e003a909f64ed69ae1420f8010881db04c37c0003a686d681e13f0e23ec8880404c0280482c06e7454e89d24e35000752686c9dad03c27a1bc0229f3b80984e000074d0dae03c2761740285b1882c8182cf0fe1b44103e596280870f523eb444010b162339660015760198997f2c004c1a8600be17805ac70005104f94207a1180287e0721686181605e0484794c20a37165044112189610bc5707dd409c75a41f444061122b24ef2a2436b1539abc3f2a1ce5007386708e09c05aa0108906e2ba594239ad0d0698ff0c10060c86883b14a070139af002aec030136265fc2301b06a1802f85e016b1c004318254581d14449105c4f97700a130da0320009cc201b00800003883200e0302c0bf1d63283384e59e1744d907152ad8be9ac5a2378600a85649ad60ad0000395508a72fe0085b8110280c83e0000e2d0c2006f3068740784c08001c060140644d82e8dd20c1c4000710061f0ca1442b6afc809180680c96680054229c00abb00cc4cbf960438825042421ca150050090f41e42985201e1053d0400001c58d07102a3e5119b60f80c9762e044800038d1d2121bc3781e282a4c2a00a0121e83c8530a403c2001205e05800abb00cc4cb021c412821212ca00039408814064a845397f0001c5a484c00a0200785b1882c8182cf0fe1b44103e,
0x10005d836c922f0c501885406c03c2082e3780055d849172154bd8432f4109368314d80015081f5941e8001aeb72c52e585e00a5188807104a255698e22804280204601c0983e00843a03c2082e02c0bd6501a002aec248b906a1802f85e016b1c001aeb72c52e589f0f40055d85303458027835016b1c7915f2bc0c16786e4e25fc3d1a4000c51a11760db249c70810305f86b8321ac9712d9ba300100005962f21e93821707eb4c6c80157614c248b90aa9bc21a6e166141688f4128b40002a103e048478472feb28003142ec1b6495ca13c5e0370102463b4760e81ce000bb4922f1200238d6300060bf0fc0ca2103208b080040918ed1d81c0740e711e00c190d107680423800219c798a38e6f8d09bb86800e0a8258330b21a8770700063446300205c06cb380d0700840621e1f8060bf0d525e4b8969800800c80010ce3cc51c73426ee5dc238f71302640010e8260840200e2241b8b89650103042382135e001508015760198997f2c087104a084841a11c039001d4a1894207891e0bc1913c0143c8050101683606622a560221962ee68c5a0775a41702288a09032c4183f5a60100718f1fa66c018d11180ac081231ae0c8c01b21b47d1280f041a4c189801576150778af15c0f5650ad078b2455873590003a9142078c4ea78a50d00140405a13e1b10383d5947754f21a588b50ea29542233d6680401c1a0007522840f0529ad0a8040919b21b47d1280002ec5e0d785300a0201b12c25249c007520784e9208520140242a07a0f214c29000ea40f0a18360a802804a3e52e5b8c923531e6cc1b01358e0140405b21885427acf0fe645060755961f484956078b249d98d2a61cd64000ea40e45283c35a1a00c17e4bcaf52c27e1361952bab32fa6b16886418c07013803064344d30810de1a0d684722451c028e127c4f4c816d2080080881b2ce0341680a0120b01b8631f47440204601c0983e00801e13011061,
0x113e0040c17e1fc3200902f2e44e8c601a016144328840c822c018321a20ec2a81c04eb1c002a103205800abb00cc4cb021c412821212ca2fe100001761480f5a48461861b81d05c1b0c4c0b01959400150846010074001ad1480f4a1051002aec2895c126b38b18775a42cc282d11e82516805f0006b8d6081002aecb021c4128212100035c6b05205f014024b618e4748e54880401c1b0370360cc454290450be5d155173548398348291fe464540c01bc01c110390c065cb28083623045c17834a00c190d122e534c296a0049d8438560182584b814000de1beb956fce20bbb5b4fa0218932741e1e82f09f0b4000a21428bf134370050100d8959281a8498007520788fc3000a0125b0c723f5305b8c916f482a7002299114001adf52622d281e3446a91782f8070661640010e2144321585600440c7c28445c00003008624c9d0682800e1605f96109eb3c2b8be2b21d5658220723bc1e2c90521a4a90735900082b1811604e0060282ae0f56515a19eb34b203f5a6000529ab0a20006caa10a20956980013cac1ad9ad0b80142e045000510a113e28117c2f010246124520a3144284001768f61540c17e1ae0c86b2f45e66e8c00400005e424810246530768ec0e03a07388f000c55be38e2f01b42381501a1e04b8d31a41084f0c21c61b49207b1c80e92e9a40305f8b9065108190458030643441da0a2746300e02758e5fc200460005e18ab8e13ed0da2b4b2880f4218070ae2f8448b80420a4348020220d40600062a27d88316e3c0219390c08401c150860661644380062a4399390c0060d51e290008098050090580dc318fa3a2a483e00806c0018af52686d201e00f00a4f0e728b466408148073160a8258891700080d96701a0e01080c05a0280482c06e18c7d1d1158471640e22804280204601c0983e00843a03c2082e02c0bd650015761245c835016b1c7915f2bc0c16786e10205c2f05302423c2397f,
0x159405c102d32fe1242000035a0f050b1504a0a825829008098448b800406cb380d0700840602d014024160370c67440707c0100d80d00b58e1800e83a316104170250006b41e09f0029386401205e059650182fc0040781d03402c328840c822c018321a20ec2a83a03809d6397f080000d683c13ec541289502e1c01884930836c038030643441d85503809d6397f04a4447d86a0ac031752d30006b44f83948e42004976218428148070b0624a79a10ce1396785730c7c0ce8ba0e8b2c378b803a0a4811e73322148eac80040440d96701a0e01080c0282941d81c04eb1cbf8030643441800035a0f04f9770742540b8701dc5fc129111f61a82b02a09662c078010305f86a83225e4b8969800800080881b2ce0341c0210180501680a0120b01b8633a21800200e04c1f00403603a06805ac75a6000d683c13e5dc368300243207f02f02cb28bf80035a27d3e86d692004640fe0305f86a92f25c4b4c00400240bc0b2ca0060c8689a129e75c620b20601190e81d0021443384e59e128bf80035a2901e81002048c990182fc925242470804c4f31e53c86658724a546214d40ac1842781f0020441309c00c288650ad91e59a0a0089240f61f8440431c80e82e0d862638c3684259000c190d108e8740b01902407d65017040b4c002a12fe1240e8510006b45203d13c1280c17e26493125b112620d8081233d47a587a4d54e7a0cd04a3521856480306434423a1d03a0580c81203eb280b8205a65fc248400006b4a18a168c10c0c17e2649458913106c040919ef620948f71ed33a93d548ba57c2096580306434423a1d03a0580c81203eb280b8205a65fc248400006b4a18a16941083c01501a5a8c296930401c0605717c0a434800e3c02002b102108318b03e02a0343c0970500443f0880c2245648d2084278610e30da4903d8e40740944a8170861240d00b58e2b08e2c81040f9659d22825fd6980035a0f4a1b15,
0x13108acc50a9234400869450388a93e8070b02fc75aaf2ec4302d8191bc300541191fe654ec810034008358090481c8100252700440f08e0260d0480180461340f8060001ac840392820b00a80c0f08986980f00e4d49a18744a9e0a71a02ea64ca101002e008358090481c8100252700440f08e0260d0480180461340f8060001ac8403927e0983c80906c050110dc04c0001e00548e4241500738c4944d90736a03c0a80c4586285491a2004345001c0044e00881e11c0d0480180f4004098160341206582804a1ac048240e40801599b1fa4243e81002408c2681f00c0003583927a0a4b380c00145c1082102200209827170044004300120240a000492020040140005140700e0280001d80d01a03c002130180300780021e0440880f00001c1296804a0000039404020c10000000e380f8b403e0000038c03a3d80e800000e2c0e162038000003890343cc0d000000e1c0ca12032000003820308380c000000e040b8f102e0000037f02c5600b000000df0098f00260000037b02480809000000de4009510020000037701602c00ac700027c131b1020003a98140280180071f01e6b8d780f0013301283f5a603c004c60401dd6900f0013100f8505a203c004c303a2516800f0013040e04f59e03c004bf03433d6680f0012e80c9aa59803c004b90301d56580f0012dc0b83d59403c004b402c0f16480f0012cc0987359003c004b102404d6380f0012bc00a0d0020000027c02014c248000005d8030066265fc0000014803c9831300000158801102004001ae00003c0000035a004090010006b41e00f378040001ad07a000029da5361883b2d20e21706c3131c44280b0195940101307c0101740700f04a59890ad40001501b01d542000d689e0780483418b0820b80b8205a60480faca03869c0d2c72fe000d68a1628d08078182fc3f06a9804020ec328840c83180e1a703403c0e816032b1c018321a211c0901f,
0x1006094008000000000d82104e010000050020e01380400000c001390020000030e0081ec000080000240187c01c004001420004200000800111800a4600204000343000090b280e32e5e0fa800020020390200060c8689980160180057f002070de80706c0502b01131603c4380217a09c530c70160940285a13e1b03311603c004118cc0900240f80602600c190d10340400200d02e0001e008014020039b93700702288a0245bc8780401a05c300140000f1ad80909043cb800401a05c660230020240301f0060c86881a0200001e24700e6d8078150183e4c1a2d50089d3c807022268431374fe7d95c97732c1100e8dd20c0d155a5352c8f4050082e043c240cc0460580f1160cc1b04f81303e4a8300140080340b8100300085e82714c31c0580604a014018321a20680003c4804fc091031f00641588c0240180006d00a0140c8280562300900217a09c530c7016018128160001b58ab2700200402887012058010190500945e82714c31c0582b118048118cc0902282f00e06c0500200d02e0400f8030643440d0060000f09d14027c0704d08606a0440000364ec540b06651e8ec0200d02e4580f00602600c190d10340400003c48ec5004807022c34df00f0661640014227b0ad230010440e41588c0240f80786b182024732a50025348b81600c00036a0c00a0640280e06c0502d90c2ec6880c87f3225d0cf0160fa4247eaa80244ecc697354c004018321a2068080000780e40b92a0140212029a0a41800280e28a4348011a15241c4d81c0200a58602a0041ac048240e408012938022078470130682400c02309a07c0300f05a0100681706c0500003c0d60683700e1141206581f0d81988a813020000a106b06e05c039c51802a08c8ff32a7600d13526861ca71a02ea64c4000501c0b01302902005c0106b0120903902004a4e00881e11c04c1a09003008c2681f00c000a106b2100e41689601e0540616b,
0x802]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_6 : ¬ FormulaSat F_6 :=
  checkW2_sound F_6 c_K_6 11 c_Sw_6 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨3, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨3, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 4 → Bool => f_5 (insertBit ⟨4, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 5 → Bool => f_4 (insertBit ⟨4, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨4, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨4, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_3 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 4 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_2_eq]; exact lower_2)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 4 f_6 t → 5 ≤ t :=
  LinkN.size_of_unsat2 4 4 f_6 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_6
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 5 f_5 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_5 ⟨4, by omega⟩ true
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_6_eq]; exact lower_6)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 6 f_4 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨4, by omega⟩ true
    ⟨(fun k : Fin 5 => (22 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_5_eq]; exact lower_5)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨4, by omega⟩
    ⟨(fun k : Fin 6 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (3 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (3 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_94753__k9.Helpers

theorem PEqualNP.Outside.V_meta_94753__k9 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9590318634440660758995467628411574135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9590318634440660758995467628411574135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_94753__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_94753__k9.Helpers.lower_0⟩
