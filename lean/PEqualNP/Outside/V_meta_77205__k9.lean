import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_77205__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (16908950244396410880 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (3925911552 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (60072 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 5 → Bool) : Bool := (3936921768 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (60072 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [12, 13]⟩], 14⟩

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

theorem upperHalf : HasCircuitSize 6 f_0 9 :=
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

def F_2 : List (List Nat) := LinkN.enc2 4 5 (LinkN.rowFun 4 f_2) (List.range (2 ^ 4))

def c_Kw_2 : List Nat := [
0x11012e047000b0b2dc218000000000000000000000000000000000007047560610b0004c0a900000000000000b0800000000000000000000000020596281454400171000620000006460020492296c382040a011b60c000006443e8f8381b0434a03cb5b02002c0000000000004b4000000000000000020312f80a329c057f192362bf0005360011909f808344854030f20000000080475118ad58020009ed7d966000e9d7c4102456a072084106594b100000169987460a69bf80000032000000af6b482d1c00f0dfa00321af4134005795a237c56a072a068cd11bf3428be581be3407bd902995a0b3c0037d7fe584639bd3a47441700000000000000000002bc000000000001ee5307409737c52e000000000000000000000000000000000a5abb9600004f0005760015d5170de4c63e4603fe00000257ace33e4edfecae7f800000000ae95cc00000000002b95717f681a56cac1ae29d4ad707f55bcf69161d8a50464ab000002b731f3d800116d6dad8b358f56b29e21c3e08b7f2a4eb50009555a4a73f87ee6f254b7bad09884c0dd2744b4af81d95159d30a6014c8b16625f3767ae53bf6596de98eb1caccde5faa92522b282c800000002b2d64000000004a6000814dd4a5948000000000000000000000128dbc25e7e8536514a1ac6dddf99b9258fcab1000636532503f1634000005610000000000093e000003764565792ed60abf278c3375164a4000000633578f53f06e9275f7a8f2724ad2e14b0000024e55d9366792dbee6e69694728d4081324d55c7da96564a5833a002adc997d8359f5a8c5164840e0000000024c000000faa4bd5a7d200000000000002acd586e46e1154966e28a4f4a28aae4264abe85900000000000155aaab706de3416380058cc6113a57000001b7317515550f41cf58a420004947ce79cdbd5344c958b8058aa524ea8d50a9f2491281f062040c28cf0140480d0bf1b801402011,
0x1b727da6ea36b71372dbdb666620a6d9f5b6aa92155b40004cd51db3852e7800000000002d900000000000000000000001195c436a1400046a83c004da6641d26c9454d8001708000006b66c5b10016c213daf001098a204f6623107116884a00000167660e766bdae0010900000005850c7e1db5c0a896fa0e00034ca142335883535a6a7396b597cd6736e69ccb989aaa8478000000000ed00000000000000000000001abb58a81970000000000000000000000000000e5ed5b2d000b78005aa9a83840020c4d2000005a972ce56115a8b4e00000000b4c00000000000229ca4214d06aad280084043d1a4d34ce000004d283f691c980000168d4f8921b2506d10009a3341c94cf83ccb0000001868ce0eda1b405000000099ccadc8b9071e00266918b3f67a0e59d3193320d800000002ce000000438aa59b00000000000000000000ef53c45c0059a4cc17854599b304c89fb8e0000020d59700000086b8d0d8765c65961dcb7461000000e2d954cb00062c5803d353654002dc652b6c0000065059aca4ca000b6993c19b26000ec00064c175329230007d000000000000001c40010601980003305c44cc999131d9280098c000004160000000000000000000000000000e184500020c000b464964800000000000000000016440000000000000000000000000003841ac000af0003ec0000000000000000262001c503f0000c8000b3001642c7cc5000000ba90cb1c09a0a9f39882860a413986002610000016340000000130400000000000000000000d800035000332c60002e85940000027c00209046980078000aeb1654cb2000000000c51a8b141ce5f9c1b1258ceb989416000d38007120820881bb102202717397d2f4000002e432e5e0519767580000000082a5d0000009900c1f201f2e440d875b2b614e8ed000000d3023538149c420970f04207c0e81a0016b8001826956b1a470ce15c2383001618001f1,
0x1688002f6bb72faedaf617c76a00000000000000005eb8a0000003b424f13c932ee1eb3fe2723e552ece7f44d68713025bb27633f40044b6857a80044a4e47e8fc91a8933f15421305f3ed76c489f4ec1762eb000ba9d797b322409a0cf911e0002f800000eb80bc47000000003ad88c002f4c45bd077a7c44400179ef34f79ed7940000047a001a0000000002f2000000002f180000178800000000000000000000000000000110c002a7bc20000000000000000000000000005e00000000000000000000000000000003acbbeeac00000000000004f500110800000001778003aa000000000009e800000000000ba6eec41000000000000013cc00000000000005dc000000000000000000000000000000440000cfc0000000000000000bb600000000000cf8003a9000000005da0013caec800000ba000000bb00000000000000278800000002eba3cbac5e8005d5000002ea5d387e0000023bba53c000000000000004ef9dd3b67600067b744b4cebba0002e7800001738003a8000e9e1f1790010f400000000e99d2c3c876000a30a94e271c004ea678ced9d3390005e01dc3a16a000e34398710dc92800000000005cd001730000000000000006786c7e00023a0010d6e580000000000000000000000000000000000000024e749c5000b9c005cab92002e400054c1ba7417700064273c34000e90000e43605da19dc70007dee35c5000002e25c3001708000000000000000000011dd19369cc6bc000007450c8000005cc14e18901b824d5728007420000018f4e0ce000000b8000218000000000920373ba2880011135c84a17c2e00038caaa119ca00000000000cdedf8000523d02bdbe4df0b6724e39c4840000992204d152ce12003cc790f11fe0011c8fe66d0b1372e45c6cd40026d0b76f47ece09bf0ad1c0000016f0004de00000000000000639d01dc6688ddcfdbb000000005ba000000000000000000018d,
0x1400000003d079f1d000000000c140000079c72e3980000010000000a491c8ae4711584e2380000001914027fa460d0140000000000000000000291000000c100061c14a2ac4ee1bc358640000000000000000000000003cdc3185c7c0c617585b0ab03000000382ba7980005204a000794003cb1d02e4ccb526a385000000c26000000000018480027e0000004286d0d11bf08a210000002b46e4fb8403083a0009f00046d3c841d5cbca6a041b07800090880ffc6c054084002b80011aca48b82d6d3da70003fc00181027048171243018d40e4000d50f44155ba1f2525aa90d20600f247bab633091c73aff8d225a341caa3e24022000000003070000000028f000a3af228e2b520844ce4c6778e0000000000000000000c1a0028d800001830ad937305468002fe78d82c893c54f71986287f5fa7f7053c429065de1afc69a000000000018270400000181c0021e8caf085189532d81a8c9b5a318146a5175691904207b8c691800516390acde0e048c42a93d5150ec914da21d0c0141e0181000d30ad3bf69780ddf2fb0fc870a385407c1955915977a0b4d9a441cc78f015140eb187009e200144cac34ac00000f0ab1bfe600004606924784e5120017f800000000000000008bf179de0001ca78121dfdbf800000000000000000000000022eafa6917ed3c97f5f200288bbb8b80010d8000014408e97e560908cac5ba1e906fd45a8b2002fc80000000000000bf0002fbaaf4354383e8b73291622baf855c000fe50d8ad1548e0ce68e9028650b5eed1afb50aa1264cfdaf647f7d53c2ad0de55d7aaacbe94217a2abbe741e83219136251a28f61346493ba18000089dd2f3000000002f23be40c003b9001150940550000010ba76be4000d95f1362ee01280000141400000000002f85044ea85978def23714d0a8005e00000000000000000000000002f72aaa0600066d024e914a80a145de55a802738a20001c0b6,
0x1cfe00000000000000b7800000000000000019fb3ee7c7c7504000009135000067ba7e000001202bac433d14a2dcf88c18be39a000002876ce00129251448a1800679446c3d2824f49cb04003662dad95f0be03980029f53da78f7d110000019e29db64ceef787587700000000000000000000000009358753aced9d73a673ce400338e70cdf4e73766dcd99af35538cd39a000000a6f99f33000a6d99732000cc7988006610000000000000000000000000b0244487a6b4d299d327baf724348590920f3065fcbd9772e65bcb54c72ce58a6195f2b655ca8000000000000000000017a66986b636c4d843886a0cc1a44b96c618d81edc8290320185b5f6140000000000000000309ca74be9747fa5b1fa3ec7c57eaf95eb0849818c000000000000009e178d7a960b16bb4ad5e47b10d949ed52a00f944186500c40508a8bb09280c1583c6b83a80a8e925593e9480c01393b26e4c00000325e4ac9392000000c8e04c0100d000f650100600200c0052823e0200581622949c076460019140000000000000644000000000000000032180000000000000a4c00321000c8200000000c80000000000000031fe3e0018f4000000000031e000000000000000018ec0000000000000000c74000000000000031c800000000000000000031c000000000000000018dc0000000000000636c6a000000000018d319e3200000000000c638c00000000000317e2e00000000000c5ad6c00000c58000000007b0d69428000011e800000000a1125e2b0000031500000000000629000f5f14000c4ed663c8000000000000000000000000c4d894003d6000003123d57a8000002bb0000031180000000311358000d5c000007a71e1e900000188400000c40000000000000000061f0000030f5258ee000003070000030e80000000183283000d58000006ab1d9aa000000928000008ea000000004928040028200000140b537a200000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144c916db24247800000000000000000000069fd3da774e69bd35a6400000000000000000000000000000000000000000000000000000016248e7cd53800000000000000000000034c697d2c000000000000000000000000000000000000000000000000000000000000000000954e754d0000000000000000000000d2ba534980000000000000d240000000000000000000000000000000000000000000000000254d220000000000000000000001236a6690000000000000000000000000000000000000000000000000000000000000000000a96000000000000000000000152b47d49d1d5218b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005470000000000000000000000000000000000000000000000000000000000000000000000000031558694cdb0000000000000000000346e8cd17a2b44e88000000000000000000000000000000000000001b6288338000000000000000000000000343800000000000000000000000000000000000000000000006d666c000000000000000000151b43685000000000000000000000000000000000000000000000006100000000000000000000f96a2be4918c518980000000245b6a00000245369a88001b40000000000000000000000000000000000000000000000000000000000000000000006240000000000000000000000000000000000000000000000000000000001888db0000000000000000000684d06003410000000000000000000000000584798000000000000000000150ea100000000340e80,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_2 : List Nat := unpack 11 c_Kw_2

def c_Sw_2 : List Nat := [
0x159217a05701900a52b52a47a0100153ac5920008de3cf3d100428b59d00f4cc11759e59d00029267464000918216c3643e03df1cb0001be03f2f62f82fa2fc2fe07563f01100014b2af1ef53b3de2210030022f132a03064023063f22f63e1291bf51263d0056170fe0f00f10f20e80c00ac0ce52862e20202a3853843833820000aa5b56f95b75b95bd5c55d28df6411e934601100047d3de2210030022f139000091418440540d03a2c02c22c564019d2f401100047c2bd2210030022f138f00091418440540903a2c02c363f21804b01100047b2bc24b0030022f138e00091418440540703a2c163e03039a3993983970002ca2c86aa63d2245d32bf4875d20f20f10f00fe0000aa6f93341f562e2bf5d22245d30ba2020ce52804802a0080000aa1e81ea1ec1ee32c32e3303329156170ce52811404802a00800b1a21a11be1a01280db3d94714910004710aa48e94b5e22245d30130ba20200800b33b33a33933800094b71649149162e30d53967567467367267169f6765d20003705d86495d200033b5d36485d20001f75286475d20000a93d918462c3d900602f0612d81ff62d2502232850be6273d24f26362485d349162e65152965064f00800b5285d85e26176310009815d218462c3d953853753653569f2d71ff62d2235e22856170be6273544f06322485d26310009813675d818462c3d966d66866666466269f29c1ff62d2856170be6272804ec62f3055d86330009813655e22ba4c418462c3d966c66766566366166069f6370be6273cf3a762d2835e263b0009813636176446170004c463c6436170004c263b6426170004c05255256170004bf63a63f6170004bc63963e6170004bb63863b6170004b863763a6170004b76366396170004b46356386170004b36346376170004b06336366170004af6326346170004ac6316316170004ab62f62f6170004a962d62d6170004a763064d69f00037362e64c69f00022f62c64b69f0000df62764569f0007aa61762c63552562764a63d61764664151b20163c34711e6402f000d00800b52864e63363263062e0009b769f,
0x164121e30034d34f3504701a21a11be1a01280db3d947100036e4710aa22a47347547647947a48148248548948e7175b70031573791de2c800003c40542203e1815ac00315731c1de25700003c40542203e17f59200315731b1de19c00003c40542203e17d53b01153c53b3de2210001862c02c22c42c618403f52b6003f53080009144222c93ec18551200f0ed52b0c104a6440100155a60073724a24a55a71cc01114b2af1b945e14c45c04b2180035924d559e1e10005ac51200047647a48294a0a59148de3391f345940540740940d41541941d4226ab5b600463f0015b62e25b726d4dc18c2f937745129d00c2441431970fd52a12346b2071fa28e02e03c00047648294a0a59143391f345940542203f18500328f52b2790860700090013142c22521b519901e01264362e60452b00094a9141853d444030052a5171150700090013142c22521b519901e01264362e60452b0fd52a2e560f2312ad49d00047a94a0a59143391f34594223ed03f1853d86440090010693142c22521b530c00094a9141853002fd64300900106530b2c22521b536200094a9141853002fb62e00900106835f4802521b536100094a9141853002f96041b50090013600963da47f35e00094a9141853002f752b51633101e01200463f0013342e22e326d33560419700094a4593ed03f40f4446e052a01900a52b52a47a0850008de00828b5a700f10d15311a1160cc4c94f80002923d03e23e60055a60114a62ca37931c31b3490001864054226ab3ed03959203032a2f14215a75a645900359200003c1862ca40540740940d41503a2c859e01153d14b2af1e934619d2f404b21800018640740940d4152c803f5920113ec2582c825719c0001863ce5495810194983eb0d500014e14c53053a4865d262e0000aa6f91f53ac01900a10834358167753a3630100153ac2d900f59e40059237e59d37d4536400072d514f0005b55b75b95bd5c55d28de1f164236d3b001900a0bb53a3630100153ac3260008de3cf3d700428a28c28f59e1e62ec01900a35d35c3630100153ac4180008de3cf3d300428a28d,
0x122b64800094a4584223ec40443b44c4563d03eb43d0745bc0bc01e0125bc4df4de42a4673343c80091601c90046472982cf2ce64646800100094a4584223ec40443b4563d03eb43d0741b86480092600740dc1580001be40443b3d043d1b81b21b41b606f6470091bd1ee2cb25e1ba0740040f60000721be4584223ec43b0741b859d6460112ca37931c31b0001841865666450db3d93cb4071281a20004710aa4821ef6440db3d927c4021281a10004710aa47a1ed6420db3d91fe4b11281be0004710aa4761eb6190db3d91fe4b01281a00004710aa4761e960f01060f1a33b81270546400075b600a00022d4718de3ec1f16142245d32bf4874865d20000aa32c32e3303321f555a6421283002631ff62d34d17128162f34f18935563235017435663624c69f5d80db3e13d955a00a00022d4718de0095d21f160f0191e71ce1f82d31fe1a62496312262a840327c13d30663301b2754b727e1c328463b24c69f5d800022d14e0091f10a755a0fd3341cb19b0009144221830751bc1b349800916c42b13a2fc0f80bf3c52a52b919b3650fd00400c3c849812321f17727f3ad4921f81e714555a00110f0d41af3ca1ef4593953431080192281e82ee4d350f3f24083cb01b2752a03482911f027e0100151270546400075b600a0e832e3492ca0db3d91280ac1de2582245d33dc3db5d233b33a3393380004710aa47347547647948148248c94a7169144221832c90391f360000926019e22b0743fc4ad3fb34c0001be40443b3de44b06f55a0090010bd36426d0044682443302fb42836b28719b14142219955a00094a91418340400943b4404204563cf3d53de41444b6e04983fe2fe00900116c3643e03df1cb4981412a201e01226d2e32e233400094a40443b4204563de41444b6e02fe55a0090010bc19e3c322b2cb25e1ba24300400c2fb00094a43b3de44b3016c26d207449801955a4983eb0d500014e5305b60031572ca1de2580115ac59253b00252b00039739839939a51232e63d0055b66170fe0f00f10f20a83dd5e21bf22f2301ef40961440b6190c00ac0ce5283ac642,
0x10be6271ca63040f40e40d40c0003ec4223394700e00aa5eb6473041a563024c69f5d800047022d64618462c24c69f5d802205120847204d17220063116328263332424a63b0be6273cd63000043b3cf40572f0e051215764500352b0005121e127623203000539a3993983970009143ec3d04074226aa60001900a01410834319e34c36d3b01eb4611e62ec14d3bd05717a0dc1580092cb25e1ba0740001be1bc1b800943d44343f44b43b06f4680041b314e1f81ce12321f4611eb6475bc56e00c10f0d42a52b95170011af3ca1ef45849f0f33011bf21728c15446a22f50549a26f46c23050941e3b036d0192c52262a841f45437423127c01b2752a03482901f027e0100151270546400075b600a0db3d91280ac5ac0116006464682631ff62d17128162f1893556321743566361c328463b00b1450ce52855a33833933a33b6140e832e63d0053490031e11576450006441302ba63764213d30663361960f11f1a624963124c69f5d800022d47171633918491442203e64800427a26207422b00007243b44c0741b956e00427a2622a52b907422b64756e51f2e546d2a82265bc51700126f46c2305083ef1af3ca1ef4583f00f33011bf21720315446a22f5063912ec1e60191e71ce1f829e2ac25b2071fe01b2752a03482c91f027e0103b81270546400075b600a0e810f0d40db3d91280ac5920004710aa47347547647947a48148248c94a33945803c42203e0392c93ec1f317f6460092982cf2ce6460000721be4584223ec43b0741ba1bc1b864701e0120bc19930c36236136000094a0741bd5bc0042b31ec3bd14d0000724443d23d943f0741bb56e0091bd5200bd13a2fc22c4621bb3bf01c2fa0001be45842200944344b43d43f07551700900156e0bd0eb0f83c508b5172e546d02d2fe5bc10f0d42a52b917727f27501b0f33011bf27623217a0570191e71ce1f829e2ac14a2071fe2262a841f45428f23127c0103b81270546400075b600a0e80db3d91280ac53b0004710aa47347547647947a48148248c94a33945803c42203e0392c93ec1f317d46800446827a262074,
0x10a730140d6680e70e31471322e83d10256365d80002290710db3390a730141565203000530865200091403e2c02c22c41856671480e215916623a3d005062f5d80002290710db3390a730140966602602805302b33c47300e62d5d80000710db3392290a73014076650033451e915612a00003c40c40b03e1816642f64d103000552c47d47c47b00350b1561380009143d740c40b03e1836630be35a32563c6273543531a763200045944373722b6620db3d91e32b80005bd7010aa4786612245d369d69c69b69a69969800094a1bb3011f10711f433866001e01216b30b35f3da00900100b36b28719b0009141831bc2fe1ba07430065116919f07000094a3ed4592ff1bb6500304cd32a39038f38e0002ca3ce68d64f4184600008de42303f5e900f00713117c64c3293412da2eb64d5a70614fc5e94a60001f10050db2270a764e23a0b72993d01d562f5d80000db2270a71f13d364d2e80b83803d11f26365d80000db2270a71f13df64c2e71062d43531c06325d80000db2270a71f13d74a60ce52830e24f24e24d2c00001f21f432c32e3303323340ab3790101cc0151270546400075b600a4a60110000082ca37931c31b0008de03f56641800f0072d932641844601001544564a5a70008de3cf00864b00f0072d932641844601001544564a5815a71cc0114992582c825719c0008de03f54955100900119907014900b00831f2980f62d60ce52854f0e93853843833820000711b42ff1b21f20ab5d25500103e10151270546400075b600a2d50008de0ab5d21f154f0920f70db3d91371a42245d33dc16d3db4854844834825d200044f03f42248f4841f354e00900106916b08a0750e101f20063108b0d326b0452826330be62735804410323663a00094a0e022b0711bc0741b22fd49201955149255054f54e00051364a03e1112a30bf00900130b4810063576370be62735804410339e63a0000e022b0711bc0741b21ba2fb6490ce5282bf5d21a41a31374443d704104002023b24863107803933d30563304202723c28363b5d80db3d907909829b18462c1a51221f335963c,
0x11295e946000042318603f69966d52e47e01100067966446867719400091440640840c41440b42140f03e69800324014b15613800041403c40b03e18367900309904b09b05800040603c42103e17d6770032aa19d0cd0b100040803c40f03e17f46822b0744680001be43d43b43f44344b1bc00906f6765b600a1021f364b0610003cf60922754f2cf0f654f0000ab5d24583021f242307133401e2385502ce0f626d2e32e23343c80001f20ab5d24583024231b407154f54f02a0000ab5d21f167553b0ac0380c003f4443d763c5d816d67304b14a05800003c0db47017d43d4720a61f367409905905b0282245d33dc3db4854844834825d200319209002023b24863109b07f02723c28363b5d80db3d900003c0db54b54f56443d4720a61f30aa67338664b6793046300008de0e122767203039450e0253d12e80b80d163632d0e40824784420aa12f5d863a0002ca2c02c82290db03b0a72c21ef66c03029f0e40824784420aa15163a3922f60723532e710613c5d86320002ca2c02c82290db03b0a72c21ed4d001044729902408d00000651652e0045d15b81f14ce00900107015f1360920f73ab3d30ae2782dd6380d609404608443f47603407c1a90304d039139c01e01266c0b75700134231594ce41d5076341bb3be0e214823a3d005062f5d80002290710db3391f40a730003b54c2c01e81f22f61b21bc0744096713912990ce5280410400470360750e108a00900106916b01323b2486310c70304d04ce41d2dd2780ae3d33ab0f709215a2355d86380002290710db3391f40a703b2c01e81f21b21bc0746915b81b42fd66c00900106530b48100094a1b21bc0741b42fb57001e01207021d23515a23420e0a209600900101315f1360920f73ab3d30ae17e14c6380d60a618366c57009404608443f4760340b615d6345d802f00003b2290710db3390a717f66752d66700091403e2c42c018566d66709a13f0f532b2f33922f601100003b14b2406521e934566819d2aa66604b09966500003b2290710db3390a730166c1e318e1c71ac2e73530726325d80002290710db339,
0x11f043c4724803360ab6ac00900156e00c0063892ba63715c12c15e1584ea6aa2861ba07429b3046300001ba22b1bc06f0e16ab1f11682861ff62d00022b7300e16aa0ce52809004104004703623b47401f6310c70b723a2800be2814bb0e262f6275d80001f022b40a0da4400a71f41e86fc3396a901e01230a35e0002fe94a0742fa2fc3001b56a81bf1fd3790003344724061f432c32e3323300ab6a718462c24c24920063169f5d832424a63b00022622a2202222242280db6a632b2f36a400506200334709b0580002c891403e42140841041817d6a503032c27826707c0002c82ca4104182c02c203b6a469c22e03603a5bc0041690a800c0001ba94a59d7176ff7154450703396a00ce52804104002023b24863107803933d30563304202723c28363b5d80001f00a51f21f40db69b0ce52805902a1704d000502f0e81870c504c02333c47300e62d5d80008df2292c02c203b4070db4841f40a752c3792220003341f432c32e3303323360ab47d0094af31f2982cf2ce0001ba1be42359c47c6a00015bc00400c0001ba94a0db0a533907007447b01a23e0d80300052be2bd2bc02f12a2006310be6275240340b622a6340002c82290e003b03e1813f003000552c47d47c47b0002c891403e18331c42145a3f069b15731c27725b0300052331fb0b101d30724b02f0002c82295f503b03e17f6a30300052331fb0b120b21a12b3070002c891403b03e2c040f41717f6a269c01f20063104528263303224a63b0001ba1be1bc06f0db22b6a169c03602923b24863105206033d30563303a03323c28363b5d80001ba1be1bc06f3390db0a56a001e02b23539e1034db15a20d0530002fe30240743c45244e07169d0090eb08a04f08b07a02d0430001ba1be4414454571bc06f69c0300052331fb20b21a12b0313576370031940cd0b101d2826330be24941063162735205069a62f3072413f024b02f0002c822942340b41417f69b23e0d80300052be2bd2bc00319415612a0002c891403e40b4141815f30300050d814006e0035f32aa19d30724b0002c891403e40b40817f69a645,
0x15e26b80080fd3351ee52016c0100155a600709729551a4e86151ed51c43561a00918213a2fc22c4621bb3bf01c2fa0111ea41814b2af1ef3501e934623034f19d2f422f34d04b2181bf3000ce5283ac21e14f64b5170010131455b711f28630d1a624963113d3066331302ba6371c13d56381c23d663a1d735a63c5e926f3c91893556321af3511743566360f32472631ff62d15434e17128162f1a21a11be1a01286461c328463b24c69f5d80008de33922d0a503f07552a46b12352a0132071fa28e0009143394760a503f1f33001853d46b82bb00f0070af03c02e5a701900a1e71ce4fa0008de0080031463d55e26b81a46990006170ce52802a64464261960f12821e0db3d96411820141c328463b0013dd5e255a33833933a33b5b730d69f1a511f2631ff62d17128162f1a624963118935563213d3066331743566361302ba6371c13d56381c23d663a1d735a63c18462c15c30f06140f40e40d40c30463000003f0750e18df6b92fe02d6b717727f0000751bc1ba47648248c1be3390a764164130034d34f3500008df0aa4794734754815d25b56f90a56b800907b27912321f0f80bf3c52a52b90000751bc1ba4764821be3391b20a76b70be3666271ca05163020001a0ea11e2f563100040a4051bc3003361f236c6b603000532a39038f38e2f20031de6b400012931c0e811e2f500040a4058df03e6b50112c825719c0001861841825496b400315734963d0050e864512900011e00003c8df03e4226b30ce52853052f5d20001f01f21e81ea1f432f6b20093f82920001be1bc1ba1b81b65846af0092622fd03e3576372931b40452826330be15c6271ca02202c6b00010066303f80a96af6ae0001ba22b1bc0756b100922b2cb0001ba1be1bc1b21b457f6b002202c25e0092cc07b08a2796ae1ca6300be15c62720001f6310001ba22b1bc0754406af0be15c6271ca02202c1ba63020001f0a929263100022b0751b36ae00402c2cb07508a05f00007243a4416c81b76ad00913b13601c03d0001ba1be43c44e1bc1b81b60715800ce5282d12223ff1fd4064b45801e4000,
0x162d00022c60622a4052260dd4380103ad64a0155a60803ce62d0fa3d46380b335863a0546400075b600a4980215514162081ca6301d535223a28062f1c04752e73546321f24772e83d263623c4790be67262724a63b5d801300003f0754706063398de22743755a5325335345d200032c0aa1f54360ce52855a20f0264364374380de10408d0630d10b813c1060c70b704c0230db56b3d903300003f4053ea3ce47047247447848048d0757146b80ce52814916d14f24f43824e43724d4361a003800003f3ce4700757140ab56b0ce52814916d40024f43824e43724d4364b227b3ac56b00003f4053ea3ce4703d24743d64783de48048d3ed94a0753394980ce5282bf5d20de10408d0d10b813c1060c70b70420630db3d90330004053ea47047447848048d3397140aa3ac0ce5283ac0de2b608d0d11980e31fc19e13c66118e2451eb0c716a0e218014d0420270db5171240f00f10f21c53d907909802c0a549800100094a03f4053ea3ce4703d24743d64783de48048d3ed07533971556b0ce5283ac0de2b608d0d11980e31fc3fb13c66118e24556b0c716a0e21804a80420270db51712442e0360a96af0f10f21c53d907909802c1ba0091821bc1d11d00e603a0001be03f4053ea47047447848048d0753397151ba4980111ea4181b549819a1830d239b1cb0080090010131821600881bc1d11d00e603a05861a6155e90215516b828463b0008de03f07533922c71560764764765000605c35963c16c5e93a64720be6271ca6305d85171240f00f10f20981c51600e603a02202c0a564b0bd6b11820008de03f0753397150e022b6b80be6726273d40fa2a92296383570b221322708500f00754053f53e01900a0da1e516e2a01d92210111ea4183780882912902c96370008de03f60756422761a18462c0511ca6300a04776361d647563220935262f0be28463b62752032400042240522c60722a2266156a616328263317204d20063112235963c00042222a2260db5200ce52814916d30e24f24e24d2c000003f07532c32e3303323340ab5175221772fe0c61f02b03f402401b,
0x13d763c24a23c28363b0be6273cd3a64c84ec65000b0081275b600a16c02c0a564b0140bd24c69f6305d80001bb07500503f0e04ed0be15c6271ca02263035905c63c00007545843b22b4ec0104530540000080065316753ec4eb49843b17830d69f4ed4ee4eb0be6272804ef4374ec02c4c618200164b0bd62f55a5e901414e0a900003f07594a1bb43f44122a56b21f1a62496310db3d952a18462c30f6722514ee2504ed29c1ff62d2854eb0be62728023a56b5175be0e20f02111ad1230ff25f3bc0985d862f55a5e901414e0a900003f0751bb43b43f44122a3394ec0be4984ec5d13a43a543a6273cd3a64c852a0140db3d91485d863000003f0751bb22a0da3396fd0aa47456b0872006315200004223d422a0db55a18462c30f67225125022328500003f8de22a36422c3663683620e149849838664b0bd6155e90215510144c700003f0751bb22a22c4704c80ce5280c716a0e218014d1d535204c05b02807d0dc4384360fe0de0215512b623a28062f0400410710200a903602923b4740875e201b0240880103ad64a0165a60070803ce0fa3d46380b335863a63133c3cf62d0be30463062728323c03363b0db56b6476464c73d907909843702217802c4c618200100b00806120843d5d800003f0752275ea4704986af13912c07d02805b04c0ce5280c716a0e21803dd0000751bc1be3391f40a51f24724741ec1ee1f05841ba4386af3f73f60001bc1be5841ba5833dd5315d24993dd00022a94a36e3384373dd17802202c4c600100b0084991246b84162081ca63033c3cf62d23a28062f2e73546322e83d263623c4790be67262724a63b43743818243c02155149864643d5d800003f0754706064c76b00a51ba25e0001bc1be3ce57f4c643667800032c3381f549918462c15c3664c84c74c64b928162f0be62749924a63b0000751bc22c6068de40536c2264380a564b0bd02c0221ca6306b14380000751bc22c6068de4052260dd4990114991292582c825719c0214386b10141820610be6b962724a63b00003f07522c6068df49818462c0511ca6304c84c74c60ec3ce,
0x161c6330007380dd5f43053056330007380db2822826330005f40db3553556320005f20e13543546320000dd7374754756320000dd5f33533536320000db7375f32492496310005f10e14744746310007340dd5f02482486310007340db2002006310005f00db28128162f0005ee0e128028062f0000dd73335235262f0000dd5ef3d03d062f0005ef0db7331ff1ff62d0005ec0e13cf3cf62d0000dd7313ce3ce62d0000dd5ed47347362d0005ed0db7313043046300005ea0e13cd3cd6300000dd72f1ca1ca6300000dd5eb4724726300005eb72f0db3ad3ad64a0000093ce44644664a0003cf00565644544564a0003cf0035d05e85d800074c48f4444445d800048e74d23c23c5d800048c74b5be5e15d800048a7494424425d80007464895285df5d80004867453ab3ab5d800074248551c5de5d800048474351a5dd5d80004827412e82e85d800073e4814ed5dc5d800048073f4e85db5d800047e73d43f43f5d800073a47d33d33d5d800047a7392e72e75d80007364794b95d65d800073447723b23b5d800047673523a23a5d800073247533c33c5d800073047343d5d05d80004727313a63a65d800072e4713d943d5d800047072f2242245d300032e33233433832c33033618418462c00022422222021e22622a22c2280ce0ce5280001ee1ea1e81f41ec1f01f20be0be6270000e00da0dc0db0db3d90000aa0a40a64a26164e851a29540945c4a20cc11600f00710d15311a5be1c23d663a5a70bd0111ea41813812a1fa2071fe0b12ad23127c0582b01f027e1c30ce5282bf5d22d51275b600a15b1d735a63c6441302ba63764213d30663361960f4c728463b1a62496311c13d56380db11f3d952a43700b00830d69f18462c15c30f6720142d82d729c1ff62d4b928162f4ed0001bb07500503f4a561b43551c1ed40b45e4a50001bb07503f4893390a71f31853e75be0193e949600014e14814652a4ee0ce52843607f1e061a64e0410400470360a914e55a23b2486310780550521b41ec0ad2825205e933d3056330420630db5170fe0f00f10f20ff0983d90336474371dd,
0x113d5d10c064864624c15b1d761c4a211f2472633cf30d00091403e3d93397166fa22d52e66d52e47e00091403e18524c24c69f5d80000e022d30d30d69f00036f22d53953969f00036d22d62f67069f00036d22b62d66f69f00036b22b62c66e69f00036922b53853869f00036722b62b66b69f0000e036d22962a66a69f00036b2295d266969f00036922953753769f00036722953653669f00036722753553569f0003672252bf2bf5d20003390aa1f54874875d20003371f54864865d20003351f55345345d20003331f55335335d20003311f55325325d200032f1f55315315d200032d1f53dc3dc5d20000aa3371f33db3db5d20003351f34854855d20003331f34844845d20003311f34834835d200032f1f34824825d200032d1f362965f5d20000aa1f133562865e5d20003331f162765d5d20003311f162665c5d200032f1f162565b5d200032d1f162465a5d20000aa3331ef6236595d20003311ef5305305d200032f1ef6226585d200032d1ef6216575d20000aa1ed33152f52f5d200032f1ed6206565d200032d1ed61f6555d20000aa1eb32f61e6545d200032d1eb61d6535d20000aa32d1e935a35a63c0006090e161c62b63c00074c0dd6083d73d763c00074c0db35935963c0006080db28428463b0006070e147947963b00060674a0dd28328363b00074a0db24a24a63b0006060db52562a5250006050e161b6295250000dd7486046166285250006040db3d63d663a0006020e161562663a0000dd74735835863a0000dd60347847863a0000db7476035e86256390007440db5e16246390006000db3d53d56380005fe0e15df6236380000dd7433d43d46380000dd5ff3d33d36380000db7435ff2ba2ba6370005fd0e15de6226370000dd5fc7405dd6216370007400db3573576370005fc0db3563566360005fa0e13d23d26360000dd73f4774776360000dd5fb3d13d16360000db73f5fb5dc6206350005f90e15db61f63500073c0dd5f85d661e6340005f60e15d361d6340000dd73b5245246340000dd5f74764766340000db73b5f73063066330005f50e15d1,
0x15393591dd1ca1780008de45843b22a42336f3990db5d85391782001793582a63c72974374ec39965000b16c02c0a564b3970026340051275b664524c4a50000082eb2da1251d80cc1160a914e4fb1a80e61601b14cb2fa09708e0572451eb44a4ca2891b41ec3422561fc19e3b638d2c72fd22d4502274ee00a2bb00f00710d15311a5a70140bd4520001bb0750053e639a6983490503d00723530253d101a24801801d0ce58a1731633053242835be0330cb4760db3983a73a624743e4f12e70604f32e80a34f723c0ab20023a0294a26302700790983d963503603a18e3a35c45c50e34e606d5c00524ec52e0080a80f30008de0753ce45843b00503e4233d33db3e34404563d13d943c44344444b44c3393990ce2512502232856723660008de22a22c36236436636836c0e13980ce0a03d11731644760ec08000e47300022a3d122c4070dd34900315734900003c6ab03e56742239703032e39a3993983970002ca3ed6aa63402923a2006340080db5d81ca6302700008de07522a00503e3d33db3e33d13397166fe7146fa70170270932c32e33033233422c72f42363514947d00007532c32e3303323343360ab6300be0410780424870406306332494b91e35dc4ed0e704723a2000552e72820635be24a4a200091422a00503e3d33db3e33d13396fe7146fa70170270922c0db0a40aa6340030b622a12e06c33d3060cb15612a01100024c6311610c551c2ba0fa4681860b733c1ff1d567705902343d3040806a61633551d60a063209e00207f09000091422a03e3d33db3e33d16fa0db0a75f25fa5bb5bf5d11f363300317e25d15613800003c03e40b41818363133c1ff0500b718669805902363107202500091403e6fa0db0a75f25fa1f340b40f42122963200e1bf30130443d0006fa0db0a71f322947363169800e30443d0230770501ff33c0b729907202501a28101852501d6a664d1633551d60a000091422a00503e3d33d122c0db0a75f25fa1f16300ce1621525d118820a35467226461c0008de22a22c72f4230e15d80be6441305de61960f1a647443620f64240327c,
0x10f10f20ff0982700a803a0e61601b118b34132912506b0521b41ec44c2dc08e0570e218014d3af3281b60360a914e2a71070e31fc19e3b613e2c701900a0bb0b00bd5c443700b3994ec16919f02c0a544532639700263400545311764524c0000080144a50001bb07500528f5681623540db3d10ce4134124c24c332400022a3d13de22c0da2284a60ce0a01731644760ec0804730db3d200022a3d122c0da2285fa3240030b615d12e06c33d3060cb0cd0b101100024c6636641d31064b92491c009067705902343d30408000207f09e0be4a60ce04d17216335532452530d4742813eb0400410470780552e72820420635be24a5dc4ed0e71ff33c1484a202923a20000091422a00503e0aa1f47143d73db7023d16fd6fe7090db5590be07705902343d30400e3c501a28101852502546805000201d35500091403e1f43d10db0a71ec1ee1ea1e85fa5ee2293eb0030f50c25f315612a01100024c67967709300091403e3d140b42141417e4063c52f34cf5f300317d1b80116790255dc4ed0e70e31fc19e3b613e3e701a4680505c04360400410470780552e72820420635be24a01d67700e30443d02602807d0dc34016516f4a202923a2000185250316a60b235616335517204d28159c03a0e61605f01200521b41ec44c2dc0360a914e2a72c45596300fe0f00f10f20ff0982700a81543bf5682ea1e62a53c50dd4ff05d1e843700b3994ec16919f02c0a54453263970026340051273eb64524c4a50000080140001bb07500528f1495c40be2991864ba0b733c1ff0001f43d30db2290a71ec1ee1ea1e85ef5c04a234e1712802b91305de30d0000aa6fc70b22d5590ce1621525d118820a35467226461c0db5590080008de22a03e4236f90aa7147023d36fe0da22c59c69800e05007235302501a24823a0290182835be03301d3052e70604a20793d91ca0ce0a03d11731644760ec4731d53d000091422a03e6f90aa7147023d36fe22c0dd5590195593e800014e14c14a52b59a3e85ee59a01900a35d35c2bb0008de0080053e728d4cb00f59c18b4cb00029228a67258a0db5d8,
0x12a405147207909802c0a564b0140bd43701747300b02f16807d0dc4533ce3d91ca0db3d23eb0001bb0750052295fa3af0be0410c716a0e218014d3af2db3e633c35204c05b02843d43604007109002023a24801a69800e0503d00723530250182835be03303a0e61601b158a01d3052e70600521b41ec34231759a09d00f0075681a85944fb4ee00a2c41072a74a54a26300fe0f00f10f20ff2a405147207909802c0a564b0140bd43701747300b02f16807d0dc4533ce3d91ca0db3d23eb0001bb0750052295fa3d432623e0915f312a00317d1b801100024c67901a2814680501ff33c1480e218014d3af2db3e601909d00f5684cb39a2c42a714e0a903605708e01d35567700e30443d02602807d0dc4534a26300fe0f02111ad3260ff09843903303a0e61601b158a0075a74374ec02c0a564b0bd1dd65000b02f1275b600a01416c3595be24a1940250185254a50313560001bb0750052295fa0db3eb4b924907269800e30443d02602807d0dc0505c04362ea1e604004104708c06f06d2fd22d2722652e835704206303a0e61601b158a5be24a02501852501d3554a51e318e2451eb44a38a31601909d1ce4480af00f0075684cb39a5a708627912305708e4534a263042d42e0f10f20ff0984374ec02c0a564b0bd1dd65000b02f1275b600a01416c3591dc01a28102923a2000001bb0750052295fa0db6fe3263eb4360400410470780552e72820420635be24a1ff33c1480e218014d3af2db1b64a202923a2000db3266300fe0f00f10f20ff0982700a803a0e61601b158a30d3d20360a914e2a71070521b41ec34225601909d25516f34032700f0075684cb39a5a74373994ec65000b16c02c0a564b0bd3971940256340051275b600a01464524c4a500002f0001bb0750052295fa3d14536983490503d007235301a24823a0290182835be03301d3052e70604a20793d91ca00091422a03e6f90aa71422922c4143d16fe7020dd3266983490503d00723530253d101a24823a0290182835be03301d3052e70604a20e74ed4770db61c2644a652e0f32fa0975594366300fe0f0,
0x10f909002023a24808702e0af09e0392e73050ad04a0ed0275be28308802401b4ee00a1b72730ee0fa3d321410d0b34780be04c4b361143f5d64c044f41900f59713e38d0008de28a0030dd03e1f40a52275b65c45b85bc1ea1ee1ec6673260ce1731644760ec4730db2fd0a01f217c13100f0075684cb39a5a74ec65000b0081275b600a16c02c0a564b0140bd30d3d24a63260001bb0750053996a616335517228100022a2282242260db2fd00317e14c1610c551c2ba0fa0cc0ee0cd0b13c50900470360a914e23a20007f05902343d30408008e05701909d1ce4480af0872264fd0ed09e0550521b41ec0ad3552e72820be0d10b84ed5dc08c0420635be24a09f06f2e835764c0ce04d2810db3d14134124c230d4531993d90792a23eb43603a0e61601b158a06d2fd22d2722655b23264a26300fe0f00f10f20ff0982703af0a81af2fc2cd4373994ec65000b16c02c0a564b3970026340051275b600a64524c4a500000817c13100f0075684cb39a5a70140bd0001bb0750055fb4a60c015b1d761c0ea00862f5d80008de1bc22a4233362280a772f3000e14530db3981745e44f54f64f24e83514f735923c0ab3d10008de22a4237167085fb0a53af0be64461960f1a647464213d5d14b53cb1305de0c015b1d761c5d83d90db3af0793d10008de22a0054236f90aa1f47143e170a2285fb4150a73eb0be0d108c0420635be24a09f06f2e835764e6a641241304d2810f90b84ed5dc00022a0051f471470a2285fb4150a74710db3af0be0d108c04206303a0e61601b158a5be24a43609f06f3800f90b84ed5dc4a26300fe0f00f10f20ff0981754141af2fc2cd17c1310a306d2fd22d27226500f0075684cb39a5a74373994ec65000b16c02c0a564b0bd2e83570db61c2643970026340051275b600a01464524c4a500002f3d13af0001bb0750052293260032aa19d0503d017d12b01100024c67966407235301a24823a0290360a914e32667700e1940250182835be03303a0e61601b158a4a50315dd2e80a306d2fd22d27226500f0075684cb39a5a74a26300fe0f00f10f20ff,
0x102003602923a24801a69800e4730503d00723530253d10182835be4a533c35252835857845301d3052e74c80215810000514a203814f0790983d943702247200b02f17802c0a564b02a0bd1ca0001bb0750dd2291f14e81b41ec0d00390520604a203814f0790983d943702247200b00817802c0a564b02a0bd1ca0001bb0750dd1f147b4c869800e4730503d00723530253d101a24823a02004101d3052e70391090009140dd03e0a52294211ef4c200f32716559300029228a6593e62bb00f0072db3282e95a701900a4933e63ae14d1800e216a0c70be04104204007114e0a903602902001b0240c62fe1775220100bd0150143990001bb0754743391f40a51f248c4775d14a60c716a0e218014d3ae1b60191200be12f04215109c0663c72972ef59a00a28b28a1b058a0075a70100bd01501439908d1600e603a0330270001bb0754744883391f40a51f248d4a55be02707f28301869800e4730503d00723530253d14134120009140dd03e0a52291f345323a02009024801a0000dd0a52291f340a4132e703909e30501d0000dd0a52291f340e4120032aa19d17d12b00003c03e40841717f3240032aa19d18617d12b0116790f96641d309002023a24808702e03c67705907f0275be28308802401b4ee0cf0f406b0cb2141530b34781210be04c0df0492e85dd0b203705d00f1313263af43605b02807d0dc32443d3ce0c716a0e218014d1d53d033c3520d11980e31fc19e1f24ed47713c66118e2451eb1c03534b94755a70ce0a03d11731640ec4734a26300fe0f00f10f20ff27039700263400564524c4c830d5d34760000a86500546400075b600a01001539916c07909843702247200b00817802c0a564b0140bd3d91ca0001bb0750da0dd2283eb01114b2400f91e93451d300339a00024c12146818609e0392e73050ad04a0c167705900200807f0275be28308802401b01900a35d35c2bb0be04c0df0492e85dd0b20370a70008de0080030dd03e1f40a52275b65c45b85bc1ea1ee1ec28d3af0111850cd1b817d00018618440f41717e17c03939a07f6980080591861d3,
0x101b0240885e20870008de0080035f16072274a633c1ff0500b71860000db0a71f32294094984ed5dc0250b80f90000db0a71f322941543b23e0915f312a01100024c67919400091403e40b17c3d403b17e41443a69800e30443d02602807d0dc05e3e60850501ff33c1480e218014d3ae1b60722494b91e318e2451eb2712890255dc4ed0e70e31fc19e3b42c74a22fe6340050fe0f00f10f20ff0980ab0a84371dd23c35901a01852501d3552fd4ec65000b0080546400070d501001539916c02c0a564b0140bd04d2813980001bb07503e2261473eb39700264524c5170000c003f3791490009140756ab48f32c32e3303323340ab2fe0db2fe4a60001bb0750da39800352a43700b5390022f264f1de5810000ac1284a564b4a211f3983d93eb15c6340050080546400075b600a0100bd01539947961c67201420a1881525d116235443a0001bb0750e12fe01b0240c62fe17727f1c35e208627912321f1a647443700b5393983d93eb15c6340050080546400075b600a0100bd01539947961c67201420a1881525d11623540001bb0750e10a743a64524c00039700200849843b3a43a543a5d80008de22a6ab0e172f22c3984435d84443981d761c43a43b3a43a50008de22a0e172f48f4c83dc4364690be1a21be1a01a114f0003ce4711f25b54b44360fe21e4690be1a21be1a01a114f1280003ce4711f20a54a539700264524c4c70002640ce64600091407522a6ab60660822621e2202222244703eb01124c6790253d166407235301a24823a0200403240503d00315dd2e804909f0be4c24c804c05b02807d0dc05e3e60075a701001539943d3ce4e867700e4733b90182835be4a533c3525283584364534a26300fe0f00f10f20ff2a407909843702200b17802c0a53d91ca02158100002f64b0140bd0514723eb0001bb0750da0dd4a669800e4730503d00723530253d101a24823a4a64b60182835be4a533c3525283583e500b43661d40403447601d3052e70390784a21e44b44ed47706c0d733d52402158100002f64b0140bd0514720001bb0750dd2291eb4c80a914e071,
0x13d440b41741417c17e0bd5220bd00091403e3d43e040b41741417c40f4f74f70f91f61750d11e40b80e30e74ed5dc10b14713201e0120704cc0690650680960060001bb0db0a722b07141552e0e021a12b6a20030020cd0b124b00091403e3e041740f17f5220e021a12b6a20030cd0b124b49f47401a28101d3550313566773980dd00202f0185250001bb03e3d43de3e00db0a72294fb23e09131c1380114fb0bd00300239a00024c00091403e3d43de0e022940b40f41717c17e49f39545a49f3f000003e3de0e022941503b1814fb3eb16c4940001bb1f23323361ee0aa3384f74363dc0000aa1f54940be3e554d48d00b0080140001bb1f21ee3381f01f43eb1846256286246260003323360aa3381f116c1846256276286260be2c33e504c48d16c43620f1fd00b02f05902305602643d30400e0001bb3d45900db0a72294073980be04108c06f06d07e2e835704c4871fd04007104703604f08600400c66501e0120704cc06906506809601323a20005902343d30400e0001bb3d45900db0a722940733916c00319443a39a00024c00091403e3d440b40f41717e41417c0bd07269800e30443d02602807d0dc05e3e60501ff33c1480e218014d2e93280255dc4ed0e70e31fc19e01a01801d3552494b91e318e2451eb2713160190b000f4943e71084f24e85a73eb5e95204a22fe6340050fe0f00f10f20ff0980ab0a84371dd23c3592fd4ec65000b0080546400075b600a16c02c0a564b04d4a60100bd0150143992815253980001bb0754cc02569800e30443d02602807d0dc05e3270501ff33c1480e20722494b91e318e2451eb44938a01a01801d3555dc4ed0e70e31fc19e4e83eb56b18014d2e92db27908602e0af4a22fe6340050fe0f00f10f20ff0980ab0a84371dd23c3592fd4ec65000b0084eb5b600a4cc16c02c0a564b04d4a60100bd0150143992815253980001bb07529149401900a35c2bb0008de00814614c28d3e700f0071315eb0bb35d0195564943e70008de28a0031463de5234f209d00f00713e38d17b5a701900a4943e73b40008de0080031463df4e8,
0x143514f0383d91ca6ac43d3ce4ed4770003ce43c0dd3360ab42e0be24f1f61af34c19e24d42e2c042d2d62b523801e01207006906506809624e5ca4353c62d51ee03f23c3592221dc01a2fd04d0874a202903643701f28117904f0860044cc00c3d822e59323a20050e0001bb03e3d43de3e059d4235960db5594fb55904b14a05843d4e31241774e14e202811012324414356b5be24a46726c43716805302b01e0120704cc06906506809600b30400e67700201852549f47401a52200801403135601d3552fd58550e04d0872810001bb03e3d43de3e04230db0715930300050d81402bd2bc01100024c31c09123e00300243a04e07508601f28114a57a5220080140811110dd03e35601e0120704cc06906506809600609e0392e72824a203f0c023c3595780001bb03e3d43e04230db0a607122b58543d30401767304b05805302b67700207f0275be24a4a201149c24c04813812a01e0120704cc06906506809600603f0c023c3590001bb03e4230db0a607122b1f317e54f57a4fb1ad1241773a02e504535521111012301f28156b5be24a0325255680001bb3d40db0a607122b1f257846f58549400048d4573391f556b07102023a20069b4a23790003d40db0a61f233232c32e3303341f44fb4fb5560001bb0711f233856803f0c023c35967300003c4230db0a654b54f56443d4721f35594993dc0003381f555666001e0120704cc0690650680963eb2c300b0080140001bb0713381f21f44fb0620300050e00d806e20b26811c01100024c1381561b812b17d00091403e3e040b41703943a0300050e00d806e20b26811c00300209904b4f706243a04535504e0750811110dd03e35601e01207006906506809652e0044cc00c00b00801404f08601f2fd4fb04d0872810001bb03e3d43de3e00db0a750e3eb0592c366002802657a02343d30401705302b01e0120704cc0690650680960060001bb0db0a722b0714074f70300050e021a39450e4d250c4f700317d12b30724b0bd11e1940001bb03e3d43e044507140b41741417c43a1b817d00343a01100024c67919400091403e,
0x15b201e0120704cc0690650680960130ce0a03d11731640ec4735c400a01459c3eb30d5d34760001bb03e6630033d43e052a1f20710a51f41f01ee0dd5c55be0270420be08c09f0492e85dd0b228308802401b4ee0cf0f40cb47600014e6630033e052a1f20a51f41f01ee0dd2275c443505002500091403e3d43e05ee5fa41740b4062295c00ce0a03d11731644760ec4730b20313323c45dd2e80a306d0003013e00713390a522c0dd22a44c5b22e80a306d5dd03e11108143500801404e07508640069d01747304447806a3d31661590ca3d013214710b3d101e0120704cc0690650680960060dd0001bb03e3d43e00713390a50dd22b59c23a02903624801f0003390a50dd22b4404003eb04103602907102023a24801f04f0864a24940384610740a53d91ca0db3cf1f14001580001bb03e3ce3d43e05804230da1f20a606f5970be1a21be1a02d01a114f0003ce1f243a5b54610be24f1f61af2fb2a202524d33615460232f0503d02c020f0f340127b4b947524e42f26f6034d707235301e0120704cc06906506809614f0383d91ca4a202903643720121b17923a24801a59704f08607e0dd0ce0a03d11731644760ec47359c0db30d0bd0140001bb03e3ce3d43e04230da1f20a606f43c22a4000be24f1f61af34c19e1f23d124d3361543bd14d1d53d02c020f0f31580dc08047340124e42f26f4611eb4001c035327b4b94754a202903643700b00806117904f08623a2480870001bb3ce3d43e01f20a606f22a0dd22759c0ce1621525d118820a35467259426461c0008de3ce4231f20a622a0e10bd0ce1623541525d14bd4bc6725940db58520121b4100bd0080008de03e3ce3d43e00da1f20a644044c43c22a40b5974a211f4a56460003ce1f20a60e122d5944a242e1dc02903643717923a24800094a3ce0a644043c22a40b5f00dd5854a242e1dc0360a306d43700b3a92e85dd03143500e0503d00253d10ce04d1721644760ec4730db08730d47400091403e3ce3d43e00da0a644044c43c22a40b5f10bd04b09900343a0bd32419400091403e3d43e040b406408414417,
0x103a42d49404c02343d3ce0c70b733c35213c1064b94750d10b84ed47728303209505a09b0580c602401b58f01044645022701900a0da1e516e00d1550114a037631c0e011c03b1b812b17d2f10010bc02c1e20134a20385960d20e53d91ca0003ce0dd0713e00a433943a03e3014170395a54610ac0003ce43a4045b559658002802643d3ce0920f751c3d413a1960e30e74ed4770d609404608433d5240001be0dd0713391bc1ba0a72f10ce0a03d11731640ec47308830d5d34760182835be06303a09505a0c642d09b05802401b43620f0f304c02343d3ce0c70b733c35213c1064b94750d10b84ed4774a242e14614227641c0dc05e3e60075a74460a143a1231b314e2f167d03000520b26806201900a0da1e516e01401100024c31c0e011c03b1b812b17d58e0d20e50dd0003ce0dd0713e00a433943a03e30103922a0031bb58f0be08d07f0004203ea1f41e81ea1ec1ee5d142d06d5732e84372011b23a91110815dd42d0003013ce40422a0dd07143a3e05900a441658e4a20380ac3d91ca06f1215550003ce4040dd43a3e00a441648370a5730be0d10b84ed4770c70b733c35204c02343d3ce4363a313c1064b94750df06f4a20384613d91ca0003ce0dd43a3e00a448370a1f25550ce0a03d158f58e0ec4730b230d5de03100022a0dd3e04165fd42d0be0410c70b733c35204c02343d3ce43642d04007109004703623a4a242e14614227641c0dc05e3e65c15f75a50305a920b2680625c36075735ea59600f0071a82121075a744655501900a0da1e516e0140114a037631c0e011c1b812b17d43700b17907504e43a0862485ca03b30d5d347600003e3013ce03922a0dd0031bb0713e02900a43d44172f10032f22f100003c03e54868c4055c55c549407104102023a2485ca0080140811110dd5b230d5d347659c01e0120704cc0690650680960135684a20001bb03e6630033d43e052a1f20a60710dd0aa5c05c03d03d101a00e0ce04d1721644760ec47308700091403e3d43e00dd22c22a4175f15ca02903607504e08623a24801a43500800e0503d00250811110dd,
0x10f20ff1c65e91450f619f4eb4460165b600a6400070dc0804ac0cb14d1d53d05760fa3d32e85dd0b222d0ce0a03d11731640ec4730510790983d91ca30d5d34760224725c500258100064f00500801414158f01e0120704cc0690650680960130000dd0711bb3395903ce43b47d00f0af03c02e08724823a0200410c104a0ad3052e70391090000dd29228a2270030a51ef45c25d45c5b860b40a3cc51c3d40111ea4180143761b812b45b3323c432230247d04b21814214642e01e0120705170690650680960131840000dd0711bb3e03ce32c32e33033233403f33658058a5825924830ab43c0380ac0d20e501e0120700690650680963d91ca57562948248348456858e2625735bc2011b202c1e243c0003ce0dd0713e00a443a3db2b222c4a01a73534373db00100094a0dd0711bc3381b81ba58e0d609433e5245801683ce3aa3d40001be0dd0711bc1b81ba36f3db1844853db0003380aa32c32e3303321f357513a1964404775801683ce3aa3d44374a05750dd0f800094a0dd0713e01bc33859157313a19610b3d158001747306a3d30001be0dd0711bc1b61ba22b4a05dd03e58e27a2e857333201e0120705b40650682f10014a20385965c50025a55bc01302c1e210f58100064f00500800d1553d91ca5b33c406d4a00e50003ce0dd0713e00a443a33943c4a22221040de0ea00843c1330d205102155100d0164723d91ca0003ce0dd0a46c21bc6f803f5a55bc3d83bc6b00a54a71ba25e2430003ce0716c243b58f4a22221040de0ea00843c13310f0d205102155100d15558f4725bc01302c1e23d91ca0003ce0dd0713e00a43396c244d43a4a04a01110dd01e0120700690650680962f10015bc01302c1e24a20385965c500258100064f00500800d1553d91ca0003ce0dd0713e00a433944d43a03e58f01100024c14b2401321470e30e74ed4771e93451ac1c718e1e34b94753241661590e214833c35204b09969d1f45b502802643d3ce0660a45283580920f751c3d44a20385960d20e53d91ca00300203b5a50810003ce0dd0713e00a433943a03e6d53014a05be063,
0x12864ea3660db3ce43d02304c0be1701870c55ee51a0008de1f41f01f222c0a748436c43c6fa0da3665f30ce2514f42502234412853a76726aa3a63013203660db4754b910613c0008de22c0a774236c6fa0da3661ed5ee18d0e41aa1c81ed11a10d00f0070e806b1d812508907c5ee0043990000724464521bb30107018428a00517e03b2c95f018d1df1b901100003b37525c50d3931c81ed11a10d00f0070e806b1d812547a1180043990000724464521bb30107018428a00517e03b2c94115ee18d0e41aa6a224b1c81ed11a10d00f00701406b1d812547a1180b615d00300203b0cd0b10043990000724464521bb30107040f41703e28a00517f5eb26002c6b15e45d800094a0db22b40443c43a4524461ba5ea69c00101f2810453550325255bc00400c00094a0db22b1ba0700745e40090015bc21d1cf1120d60a609401c03d00094a43c4524461ba0715d800319225b0a102923a2000020ba0cd0b11000602e728200033703a17f0db0a523e0d823e12a0300052be2bd01100024c31c00091440b03e17c03b2c017e2c85ca01b0245e20008de3eb3d50080035c30be24f24d2c024e67503f23c3594083022e83570000db1f433033232e41732c0ab5c15dc4ed0e710b1af1756790a112301f28101124c22a15d6770565820020b41770325256991c614505c2840000ba0000db33933722b5540a75b83040170f343d0260000db33922b0a76fb5820be4070780552e42e72825820400471ad23a2000001f01f40a75c61f20db3335b54a20490df06c0c90003e047c3db4830aa1f15b45550a318f4850003ce3e00dd48343a3355581952050044cc0000723db6cf4460701bb47a00f0070ee2730fa3d306b0f40cb4760db6723560b247a01955836f3712290008de0033e028c51f5272275b30192281e800014e14614c5255a909123e13831c0009143d440b03e03b1835760300050910d823e12a2be2bd0009143d440b03e03b2c018143c0112593f228c20309a02b05302805b04c0be45c5a70105a60b347808c43609f0df0490de2b643d3ce3f13ba0811115b24a243c0fe0f00f1,
0x13240020ba5e91c60ab23c35921016a29933c1ff1d52eb2da01044654f28401506104a0c10ad3551760a32e83570001f10a53370db22717c28d4b017e14c1c40b915051c2ba0fa0cc0ee23e3c50ba5e91c60ab23c3590a102923a2000b40335be24a1752c017c13101044654f28401506105e32705605b43d30408037d0001f10a53370db2275b729144100900101315f0d60940460670c933d3060cb1251d813b1360920b915051c2ba0fa0cc11601044654f28401506104a0c10ad3550001f10a50db2271ba3390711bc1b228d4074ed5dc1f21983800001f10a50db2277093df2c043d30400e05b0560000db0a53375b722940724f01e01269e55616c6270704cc06906506809600b00802a0001bb0aa1f10a533824e0be4074b14b010523a2003224022202e72824b53022e83570000db44d1f23e10ab24d0be24f1ad12301f28124d3a02e50453552c05c756b5be24a03252524e5c82d357810523a20044109256851c2ba06a15a0001bb6d70db22b1f20a60714a133d3060350670460942055680c912506b00f0070ee1160cc1500b95a70100155c308d0275be24a5781025b600a0141a313723c35969b4944a20001bb0db22b1f20a607170d4840aa44100f10d15311a1d81250002923da3e628a0053a700f00710d15311a0b31d81250cb0100155c30885250872815a744654f2840008de5f66020db2272bf00f0070ee15311a0b31160cc0105025c308852508604f5a744654f2842bf0080142494b910613c30633d06c0c85e85280aa15104e05f03604704023a2000810c406d06f09f2e835701e0120704cc0690650680960130001bb22c0a733941906f3e20db22a1ed28501124c1381560b10cd01d3554a15100032850340826640020722fd59169952000000091422c4193e20db22a5f25f660240b4172262bf5aa5fa4a103000529f32d0e41a907c06201100024c2041df15d0b60009144193e240c41041c03e18003b2850ce2bf1525d122344151a2853a75cd0db4754f053562b5365f30008de1f41f01f222c0a748436c43c6fa0da3660ce2514f425022344120a354672,
0x13010db0a73ab00f00713117c23e0dd07e03e3563e705708e09703d0285825756294824834841083b52cd1962fb2a252e4a26185835b960c5903d53ab5e153601e0120704cc0690650680960060100155c30c604303252508604f01f2815a701400007122b1bb06f0080db1f339906704657510502023a20062948248348412e2e160533d3060350942053a70070141ed11251a01e01207039906906506809600600007122b1bb06f28a0db0051f30a553606609c1d439f4665285e804457510502023a20062948248348400022b30106f0db1f30a545351a47c4cc1690001be4234590754ff47c3990100155c308d07100116900400c58f5134c901200b5c558100064f00500864b1025b600a1a300003c03e4234595bb5d15d38de43b1f14f801e1411ab20c26a26939b0003023ce4046c34c900f0070ee23e1160cc4c94f80008de3da3e23e13d01460054fc31301e01202b06401c30900b00091417d4071bc0742fe2fc2fa43c06f2c91b34f418c18113b6a800094a0742fe2fc2fa44e06f4191b54f00104fc28908e05702401b0000063d03d63eb1474ea0030b615d0cd0b101100024c6636646770930009143d740c41040f42140640b03e4bd6a80c31670e105f05a08f00900107b08a04f02d0430046b128848600c5d800601747304447803547624e1770322835be0330b40001f10a50aa3d40dd33722b4414204bc5be0330b428301869800e4730503d001a0210514720009145480a55f10dd33740c41440f2294b50ce2511524bd4bc6aa4bf5d10db24800022c7300da73422636840f5f04b00db6722480870008de0da3d47342274415a900a0bb4ff05d0008de3e100514628f23e0b615d1350670c933d3060cb12506b23e01100024c6636643372b82d44b92491c034132900f0074414b05a70100155c308852508728144654f2840a102923a20067705605b43d30408037d0020ba0b40335be24a5e90611c60ab23c3590001f10a53370db2275b74b10b622a0116310a102923a2001c40b915051c2ba0fa0cc1161350670c933d3060cb1251d800339a00024c1000602e7282,
0x108604f01f28100022b06f1bb0080030db4b305f04e01e0120704cc0690650680960136a96980591861d31060f942d09e0550522e730504507a11504a0c100f0af03c02e0be0d10b80d70c806c33d5244ce0161b601b5e21b158a0075a70630b70215810000085d03ac3d91ca33c3524b94754ed4775be28303203a0430c65c30144b349404c02343d3ce1540ca3d000022b06f1bb0080dd3390030aa0a70da3d52e806f06d1214350215810000080145d00de1043d91ca0591860b733c3520f95dd03e07e0dd3d50be0d10b84ed4770d70c806c33d5246a907104703623a24801f04f08604c02343d3ce1540ca3d000022b06f1bb0080dd3390031f40a70da3d44b369805902343d3ce1860b733c3521d31064b94750f90b84ed47707f06303a5be2830320430c64ea01605e3e644938a01949509d2281e80b509e0550522e730504507a11504a0ed00f59905d0a70375a70140215810000485d00de1043d91ca00022b06f1bb0080dd3390031f40a71f340b3e13d54b36125c243f5d658c60657244f4196a914324404f08602e0af00f05d0a70373db5a749404c02343d3ce4a23ab0104460165a600701409703d29513606a3d31ed1121540ca3d04a103859625f1e25d80060174730444780354760d20e50224723d91ca0db3993d500007122b06f3014bb5756294824834845680000711bb0aa3384a15be03303a2830320430c65c301408604f40000022b06f0dd1bb0080030a53393ab64b0146ab4c60746760011f13cf29b3cd4bb28058935458d3d25bc00615c00022b06f0e139933d3060350670460942055680c912506b00f0070ee1160cc2951365194a15a70100155c30c608669b4944a224d3991025b600a0141ee24605c2840dd07e03e3560090010bc0a900607b08a04f01f28108b07a04535502d0430325253ab00007122b06f3010db3d500f00713117c23e0dd07e03e3563e705708e09703d2b11424f71083b52cd1962fb2a252e0100155c30c60865a71025b600a0141ee24605c2840090010bc0a900607b08a04f01f28108b07a04535502d04303252500007122b06f,
0x102343d30408005802d04303a06307f1e061a0615255206990000485be24a00033922a1f30a70db06f3d130003f44a0830732310520550003391f30a747b06f3015be3b608f05a1f003a0630003391f30a748d06f3015d038d01e01201305a1f008f03a06363359900004809009e12e06c33d3062eb2da58b2bf08e05758844a4ca2894c33b638d2c73e73e94525be24a1f51810920f751c2ba0fa0cc11600f00710d15311a5a70102f00b35c306108852508728144654f2840003396fa5932f62f82fa2fc22a0db1f30a722706f5bb5bf6025b90113ee3753742f725b19225c2ae0006071862273d540b40f41003f59900f00713117c1f25dc4ed0e70e319613a15311a0b35e85280a40661121cf1160cc0fa2ba51c0f709213615f59109703d5990100155c30885250872815a706144654f2840001be3d10a73390db22743c1bc0715aa2bf06130633d0840460940d65e85280a406611212d0000a73390db2270711b759912506b00f0070ee1160cc0fa2ba51c0f70925805a70cb30633d0840460940a600901c03d0100155c306108852508728144654f2840001be0a73390db22743c1bc0711ba1b81b659109703d2f100100421b5bc00094a3d10a733906e0dd43c07459017938847428600073522b0e158d31d0a96b14cc00040b22b44107558c2e70550525751e41ef4ed47762948248348409e30504508307369803b1860b733c3521d31064b94750001f303e30140b4144064210a722b06f0dd5895be06303a07f28303208f05a00022b06f3010dd3390a71f34202aa19308969a15d0032192aa19d00091403e4084103db40b17f5833a70c910a00029228a0055c05cc1f15725a600707702343d3ce1500c510a0aa5283583664940de1043d91ca30d3994a20ab0a823c3d751c3d462d0f328405c1970fd5e95c500258100064f00500801e0120704cc0690650680960130100155363ab64b01401747310f02247200022b06f1bb0080dd3394053d559613342e0383d91ca0003ce43a0dd43c6f80ab3ab3d54a23ab4b300022b06f1bb0080dd3390030aa5365c30140c6043032525,
0x11f13d822b0dd3390a406f0a74453ea5ee5be06303a28303200022b0dd3390a75d04563805fa04e0810c45f30b55a900a61702b06401c07301e0120c30e116705f2e00833090090015bc0130a953607b08a04f4e60715e208b07a6020d05f71084f25a70104462061043d91ca5a60071500c551c3d410a0aa5283584ea01502a0772d43800be0d10b84ed4770c70b733c35204c02343d3ce43613c1064b94754a25ee06a3d310f02247220f0f30174734313a13a20354761f61af10b3d100022b06f0dd3390a41f23eb6032e705505230504500022b0dd3390a75be4446020b000f0070ed04a3e75a701900a2263b10008de00800314614c3d95f709a2035225f70003d03d43e040b41791440640f5fa43c13f0f501124c57604b09900309343a5550000009143d03d43e040b41740640f17e5f701125928d09a37428f2f70001863d040b40640f17e03f55523a04703624801f00022b0dd3390a75ba4404e62065552e85dd1043d91ca36600d15543630d5d34a25ee06a3d310f0224723a34313a13a20354764e606d51c3d462d0f301747335603e00022b0dd3390a41f23e044c5f340a3cc51c3d43794e03ab0000dd43a43c44e6f832c32e3303321f20ab5ee5be03303a2830320000dd33922b0a54565e111847a46401e01207009600094a3db4114460740702fa2fc2f81bb5cd09703d5d800094a3d143c4464520715c801e01207026b16705f2e00830960090015bc0eb08a04f08b07a00094a4464410744453001b206f5c75a60070804730fa3d30b34780db6720610000050da2275c20300050c21910d814006e26611b00309309904b06200091440b40f3d103e40617d5990b622a01100321939a00000091418418240f41741003e17e17c58b0a619523457000094a06f1b20741bc4462fb58800900106835f48001e0126a800094a3001b20741bc2f62fe2fc2fa4ca00900107015f1811f50d61950d91bb34a39c00094a06f3e33db1b20741bc44e4463d343e2ff4c36501f328401e01264362e60423708f0090010133142c22521bd2460a85231a423c35901128d28c20309a059,
0x101900a5571b75010008de0080051463e251b5a60075c82951361ed1125d820151b0008de43c44644e45200507146d0d202159c5c30b55a93ea0e501e0120700690650680965d801747304447803547600400c46d0014005e15bc0132e500202247258100064f0050080453052e70390d05f71084f241a3b74e802a44601b0244a203814f5d03d91ca4030001f122b0dd3393eb0034b753669c4465d00001be22b0dd3390aa4414570031bc44506f46d5c308d02727f1775e107102021f12340046d0104462061043d91ca0155a600702a07702343d3ce1500c551c3d410a0aa5283580001f122b0dd3390a74035f338d27f1774ca2370fc4ea2d41064b947508f0e105f58803547603705d07e0bf0090015bc53627d06c33d52407b08a04f4e607102e03c00f0ed0c104a5a702d0433804ce1b601b5f72c53b10104460150d056f5a600707702343d3ce1500c551c3d410a0aa5283580b733c3520042e500202247258100064f00500802a2061043d91ca00c0134030001f122b0dd3390a70a446d69800869d06a3d31661590ca3d01ac1c713204e0750864e607102e0af05a0950c64ea31e2b21a73533804ce1b601b01900a09d2281e80b50b733c3520730d31156020d004a0ed00f05d0a70373db5a70104460155a600702a5c81500c551c3d410a0aa52835801e01207039d14710b3d123420e0a20965d80174730444785a52061043d91ca0e55bc01321d09403547610f0224720001f122b0dd3390a70a40714035c518226002c6b14cc00003c22b43a54868c0752e501124c65114408311519a1835bc5c70130354764e60715e20104465a60071500c551c3d410a0aa5283584ea0150772d41064b94751b407a3b646d2e567705902343d3ce00207f4b702158100000802a2060de1043d91ca6035ee4036020001f15be22b0dd3390a406f0a756f0a70375f338d27f17701e4d914426b5702e008323708f07e0f80090eb08b02d04300f0af03c02e0714e669c11556f38008d5bc0131b407a0105f15a600707702343d3ce1500c551c3d410a0aa5283585a702a4462061043d91ca000,
0x10cc0ee6a81670e113b0090015bc07b08a04f01c0645f101205f08e05701900a09d00f00706b1d81255a736e0cf2ed00094a06f43c44e0050088de0741ba3004412f83da60301e0fb0e116720d0003023006c92f83d16c45f105f04e6a94035890f90b84ed4772aa49404c1bf1540ca3d000022b33906f0dd0aa3eb1f30a740603e0da3015ee00300217e14c18c1812950cc0ee0cd0b13c50215810000083d504e05a08f1323c22cd17c13110b3d102b06409708e05701900a09d00f00706b1d81255a736e0cf2ed5cd60344646d00d01606a3d304447816705f26b2e00090015bc0eb08a04f08b07a0174730730835c70130354764000e65a602d0435e100022b33906f0dd0053ce0a54bb01900a0da1e516e5f000c46d06a3d320304b00321909b0585f124c5ee5f33ab10f02247205708e09706402b4bb0354761b158a0075a704447802158100000864b3d501e0120704cc06906506809601301747300022b33906f0dd0088de0051bb41060302305960343d3ce4a200022b33906f0dd0aa3eb4070a45f32aa4a26035e108f05a00022b33906f0dd0aa3eb3014205f12aa4a23ab2b114210f0740a56035e10db39952503208f05a01e0120704cc06906506809600b5f300022b3394460059143ce28a3eb06f1bb41045203e4064bb56f4bb0730830453550810c403e3560db3995f101e0120704cc06906506809600b67709300022b3394460059143ce28a3eb06f1bb41045203e4064215f305f04e4e609058901e0120704cc06906506809600b0f90b84ed4774a23ab01747310f0224726035ee67709300022b3394460059143ce28a3eb06f1bb41045203e4064210dd5f12e80a306d5dd03e0c408156f46d01401747306a3d30730835a601e0120704cc06906506809600b00022b33944600591428a06f1bb41045203e17c0dd0a55ee2e706005230504500022b3390dd0a54445a65f000321939a00031c58b24c5eb46401e0120704cc06906506809600b00091428a0051bb07045240f41703e44641017c56f0353a246e30633d00022b0db3390a547d5570b000f0070ee1160cc5a7,
0x129c4ff0011a41370a80ab23c3595751240335be24a4e14e24e369b0775866a629c2d72d805b4a202643d3044940db3bf00b6046b14cc4730009141bc0755ed0aa6fb46201c2fa0f361200143753955415c47329c2d72d82fc00094a1bc0755ed0aa6fb2280e13bf6720610000e12272fc00913a2fc1af3511743d222c46226f3c91893541bb3bf15434e1712804a26b74cc1a64741305de0001be1bc0750aa0e13391b222d6126485b71a53cd2631712801a647418913d5d11743d21305de1c15df1c26151d761c43700b5390ce2d82d729c20a3546726b31e124c00091422a0dc5ed0aa2280e103e4226114a252a6414cc1a64741305de1c34790014375390ce2d82d729c20a3546726b915c0001bc94a0750dc5ed0aa2280e103f60c01128d28c20300018617c18454b60b1de2580115ac59253b3873cd00300215764524c30f00026461c0db4c400b00091407522a0dc5ed0aa6fb2296040a80ab23c4a202643d3044371dd4ff00112228435900094a07522a5ed0aa6fb2290db4c45de4c40ce0db2fd00022a22c0dc22022222422622855453e00548a31348901100060419b19a1833613d837a01c00853f0000053002f91b354044e10c11355452612600d0000058df53f00f0073e248867a0305b00851021275b601900a0da1e516e0000052ca18417d2c62c82c48de53e00f00754053f53e01900a0da1e516e00018417d2c88de28a2c15b00193110da1e516e00d10105708e00000518417d2c83d05ae4ea0150fb2de5b05ae0fc42a0193110da1e516e0e90000052f918417d2c82ff54601900a0da1e516e3e40115461b519b19a1830080e901e30905708e5f142506401c6050ca3d003547606a3d30174730db3996a16061670e105f2cc5bc0060a904f00022b06f0053004412f860767709307f38004302d0115461b519b19a18304800022b33906f0dd03e4063001bc0a71f31b309601e01207009600094a3000742fa2fc2f81bb6064472ea39c34a1bb6030e90d91950a66a81670e105f0090015bc0a907b08a04f00094a06f43c43e44644e0053004412f81b21ba6051811f5,
0x14ed5dc1f217c1311870c551c2ba0fa0cc0ee04c02343d30408008e0571510aa5285e80b311a10d64e23a20030a01344e38c2c62bb53f0872810ad3555c22722650002270052911bc07433922a1f443c1ba1b50a744a44a08e0572bb55a5e90ad3550b235638d5be24a07f1e061a53f5255c200022700533922a0a706f1f303f4620b10cd39a00024c00309335d5990009143d141840640f41740b03e4485ca13f14c17e0c20f50009143d141840640b03e17c03b35d0032190b615d0cd0b158b24c00091440f41703e17c1824102fe0030b615d0cd0b158b24c63109002023a20016112104912e0670460940a667702b01e0120fb05326b0d308b0520602a31110bf06d0a32e835730a35e00901c00207f0275be24a6991a413723c35900009e0392e728269b1500b909258000147b0970130009140db5483d13e348447c1bc0743391f443c43a5801b81b60a529c58009703d0920b915051c2ba0fa0cc0ee13a1960e32c00be0410780392e72820420275be24a4940400201a45e913723c35917c13108a07504e1923ee60b05861a52509a02b0535c500258100064f0050084c901e0121ab20c26a26939b58f03602923a2004a25aa08e0572bb53f0872810ad3552722655c200421b0744c60010134452d90002270052911bc0743390aa43c43b23e23e4622fe6340051f323c3590fe0f00f10f20ff09802c4c654f28443729c00100b00820030408008e0572bb53f0872810ad3550b23565c200022700522a1bc07535c6af4cc13912c07d1680a91790001be7357301bc07536f29c07d29c0280002270db1bc0750aa6fa33923e01909d1ce4480af2264fd0ed00f00723e3e75a71021275b600a0008de0053d53d93e11462bb01900a35d35c2bb0008de00814628d3e700f00713117c3e71083b55a70008de00800514628e3de2d801900a09d00f00723e0b23564cb3232bf5a736e0cf2ed0101260cb5e206144654f2840872810000db2271465f62d72bf06130633d08404621d2945e85280a40663c729600915e4a20290360a96af37a4cc13912c23a2000000db2271bc0750aa339581,
0x101246756911504a0ed00f00705d0a70373db5a701044601546d03547606a3d30444784e336601449440330d4a251651c3d462d0f30174734a103859625f1e20d20e50224724bb0064cc3d91ca0db3c400022b1bb0710da5860d307360209e00022b3010710dd3390a71f358840e5696980081661590ca3d01ac1c713214710b3d104e07508646705a0950c64ea5c831e2b21a735301900a09d2281e80b55e10730d311504a0ed00f00705d0a703759c4fd69d0700125a701044601546d01401747303547606a3d30444785a64a103859625f1e20d20e50224723d91ca0db3c44e34bb0064cc00022b1bb0710da0a551624014b2fe1180a213214710b3d100339a00024c03b0811110dd4e64681661590ca3d00730d311504a0c15a667709305a0950c65c35e14a10385960d20e53d91ca3db0370a700f0070af03c02e5a701044625f1e201546d01401747303547606a3d304447802247200022b0713011bb03e0dd4063d54fd2e80a306d5dd03e00022b0dd3390a544c4e63660144944030901432444e630d4a240051c3d462d0f30174734a103859625f1e20d20e50224723d91ca0db3c400022b0da0713011bb4404670191e71f814e1b33884742281e82ee22d27a3895de01b2751601c94174794eb0155b600a64000701419f0f632561c00022b0711bb0e13c401100003b3f519f0f632561c4181851b845b3323c43895de0b12ad3315164115d10582b026c4674174790db4720220e50d202155101400022b0da0713011bb03f4e34a24004e657562948248348409005f04e0001f30aa22b06f3010dd40a4e260606506906800094a0743001bb4bb5f34bb0000aa33922b06f4070053ce3eb0dd4620285aa0015bc00400c00b04846202643d3040802fd04d28157516d6294824834840003d11f303f0050db2280a707422a3ee01900a22525516f3401072a70101193ee05e3e60075a71291cc60b14a0003d118603f54b54e4e104e05f6030920f74464452d903604709044800816105909e05505207a08b2e728212106f06d07e0bf2e835746200421b5915693f73f61bb0be0d10b8,
0x10001bb5b50710aa47147626421760b53b3873cd4b83cf00300215764524c30f00026461c0009140e12292b901114b2af1ef3501e934623034f19d2f422f34d22163e0ac1bf3004a227f0001c34791cc4eb0155b600a6400070be64461960f49464261419f0f61574186110082383c81455b75392633cf1712801893541743d21c15df1c261555422343e23a2504f12514f32e86724c80145860db2822e71ca3d94bb0134a14cc0001bb5b50710aa47147648247a2282a501118512a1fa2071fe0b12ad23127c0582b01f027e00018647647a48c03f1841f30a727f4ee1e82ee22d27a2a52b901b2751601c917727f27446d14e1b312321f1a64745541ca3d91881525d11623542fc4eb0155b600a64000701419f0f60044cc51f59148764410f0d44a21280001bb22a2280e14710aa47e48248a48c3391ea1e81ec4585b43d81410de0be2060a56063d84a70744cc26a20c2695130001bb1f41ea1e81ec1ee5b443b06f5910ec4730db0ce30d00022a0da2282262242222200e05692fd01a04d0872810003d422a40a0db51601a2480ce1731640ec4734414e33d443d3ce5da5240383d91ca0db30d5d30008de5b443c3d444022a40a5f62240da4fd3664940710900474a202903623a51c5d40f34372015141790008de43c3d444022a40a22c0da7424723660aa7354e359a1e71ce1f821500014e3d43e600946d00345f29015612a01100024c67919407000091403e42040f4063d841417e40b2cd03000510e0d814006e26611b00309309904b06200091403e40f4063d840b17d0706981661590ca3d01ac1c713214704e07508601f28105a0950c64ea5c831e2b21a735301909d2281e80b50325250730d311504a0ed00f05d0a70375934fd69d0700122cd19610b3d13970026340054eb5b600a64000764524c5a701044601546d01747303547606a3d304447804535558602158100000801425f1e20d20e50224724bb0064cc00022b1bb0710dd46709505a0c64ea5c831e2b201900a09d2281e80b538007f6980081661590ca3d01ac1c71a735313214710b3d104e0750864fd69d070,
0x101e0125443e30090010d60a609423420e0a200094a9141ba1b81bc03b07130017d2f62c94464f30ea1180340009141f21bc36c3365f66ce4114f10be3853833823840001f41f21f05d24d50090013603da47f35e30900094a0741ba2f74a74ca0e94926495bc0140000e094a0740718df3002f61b222b46b01936f28a1202160ef17f0582fe6512c63b308907c0032195ff4d50765e64854a70015bc46b20121b05301c03d1a31025b60c024c0485e952600074d1f342307107444140f4454174211ba30043c22641000914e4c803430633d6a655706712e16335517204d2810000db1f33390a57052264114bf00908a0750c31f910708b0d314423d25601922525516f1900fb05301c03d0001be0711bc4414451ba43c00914e1b82ff4a701922525516f1905f11071f90c307507b01e01216b30b35f20d00094a0710744413006c41b200914e1b946b0090015bc4bb01334d15f0d609413b13601c03d0001f347243c4073390a507444644e07143e01131c3f02b96a34bf0030022bd00024c0000db91403e40f4172292c817c3070b10cd39a00018618440f41717c0392bd01100052d2bd30700091403e18217c2c343c0a82461ee47b00400c0ab23c3590000db94a3393ec0a50740702635546aa26343d3cf3531881525d11623542b90009147302260e13c82a546b2b90db3a405302b3743ce43d34d0009143d44070711f35bb3013396ff0a53a56a601716335517204d28100e30400040743d7312260db3a42810870db2fc0003d40dc22737443c2bc00003e9143d440b03b18135043c13f0f501100024c57604b09900003e91417e3d440b03b40634f02805302b05b0590000711f33393010a547240734d01137428f00018618418217e55230f0e215916616a1860000711f33393014740a540923b0040e50d20ac0982b604f0360294a21045756294824834840be1a21be1a04941a114f0000aa4774703ce0720743015845b51a60ce1621525d118820a3542fc58d23b1a64740004772280e12a52a51305de13d5d155458622343e2503a42513a56722b90080140db20023a1ca3d9,
0x122b2cb25e1ba0001be4043ce57f4e82c73b44e80000088de3df00359c59a36f3b331723d2150003da3e63d914e0094525a72154523a70070003da3e68de0055912bd01d35503135600018618422903917c0db56c2bd01d3550313560db2b944c00030802f5a817c1313960cc0ee1aa11a10d0008de03e22903917c2c90052914f901114b5f90253d11b924208247814c2f80ae3d300018618422903917c69d6a16a50dd44c01931725600014e14c14851c3f003000554254101100024c3f043c31c02f0008de0052911490e003e22903b2c017c2c82eb2be03000510e23326611b1d911d01100024c1850cd0009143d840f03e17e42117c0392da09d00f0072dc44c2da2eb5a701900a31734256c1e62ea05708e0104f95c30000088de3d03eb3d53d24500b000f0072652722da2eb5a759a3704502bb4ee00a1e62ea05708e0104f95c30000088de3d03eb3d23d93d556c69c01f0450320001be5f56071ba1bc06f5f122b52d6ac3e100047248000933643c0ab3923c82fc0009147300e134559a00a37021318f06f09f2e835728a2162155131100ef17f05805a09502d0090015682546921846201ad04761f52f0a60940325250891aa03000529f0e43922f61a907c06201100024c23f2041df18d1030445e85280aa1511e93451ac1c71a72494b910613c15d0b64f136c5560a203530633d06c0c84a21fd32043d02004023a20043716805302b5260085cf00094a8de3381f21ed40733673003b0710db51f3a70075a70102f05c30008de3d53eb3da3e60085131112a30bf5704ca51f1846201ad04761f52f1aa5e05131795d701c03d1683a93574370354f32544a71690f647c00156803000529f0e43922f61a907c06201124c2041df0825e85280aa1516640020722494b910613c01a28169912228400015d0b60340ea36c55630633d06c0c84a21fd32043d02004023a20000094a9143381f21ed33673036c03b0710db30052600900119956848525469153437b2b433300094a3381ed0713353e64531b22ff51f00908a0750e156c5155af0001be1ba1b81bc0714414431b22fd513,
0x10100155c30885253745a706144654f2840db2fc4080001f22271f41f040d00f0070ee0cc0fa2ba51c0c518706b1254cb0100155c35130872810885250cb30633d06c0d75a706144654f2840002270db0a71eb40c2bf06130633d06c0c85e85280aa1510002270db0a71ed3840be57c27b4061e44a23cb33c3524b947538343d3ce3763d91ca4ed4773840001f22271f41f00dd4080be0c70b713c1060001f21f41f04744781e81ee0a73cb4a20381a20b80d10004704800a41ef3760be4b65843760001f21f41f04744780a41e848d1ee3854a20381a002304c0004704720a41e93830be0c70b704213c1064a246f0001f21f41f04744780a448d1ee5d13760420275be2830884ea0804731c03534ee00a1b72730ee0fa3d321410d0b34780be45c0780392e73050ad04a0ed00f0073831a83825a704002023a4413760104462084720150615c269b0001f22271f41f00dd0a53845c400a03705d2141530b347845c10c38b06b0104462084720150615c269b0001f22271f41f00dd0a528f3833e710721200f18a0af03c5a70008de0080033d465d3825c41d80370a700f0af03c59a5531e71ce4fa45c18a02e5a70610001f40a50dd2270080031f21f03d53760be3853833823842d50001f43ed1f25d230123c5234a221e3590db1ca3d90000e06f80aa7165d247127c0094bb13912c15e1581b51422b10f33011bf21837208e0572bb49d2ad23127c37645b4083cb0100165c33f42b01f027e28e1fa2071fe44600402c4c65ba0011455b73a63c81712801893541743d21305de1c15df1c26151d761c12321f2cb27f2a513d5d11c34794b40d44a211f0db52047221e10f4372011b25391a50ce40f40e40d40c38629b5a85e95c500258100064f0050080008de3ce43a4055eb5cf6af26431f2980f61b30001be1bc4710aa4764585b54400715ba6061422a12df2b15ba46600900113912c15837b2963c600094a1bc07440643d45306f5af0db2b92841224720510009144054222295a85c500263f00136036136230c19958100064f00526002c5bc00b0009143ce43a1bd2cb0092600a5,
0x10db3d133943c0744463e63db07040f01001564e4a21052d323a2005c302a08852537444654f2840db2fc40f0002271f10a440e0091150eb0f807e06d08b07a05202d04303a00402c4c62cb00100c00b3db09816c62740e5810000080793d91ca02643d3ce14833c3520840e74ed47706308d5135be2834a65870550d02e73050ad04a0c106f0df2e85dd0b20370a700f0070af03c02e45b5a70104462084720155910b347802a4a227d37f0cb47633d5240002271f10a40dd40f24014b2fe1761351750032da4682101006770560020b40211330009145486f86fa6fc7047087153d870370b33740e6980562103371750a10b410002158100013316c62740f0080793d91ca02643d3ce14833c3521e34b94750840e74ed4770a452835804707123a2480870550d02e73050ad04a0ed0634ce1b601b37e1d53d05be2830884ea0804731c03534ee00a1b72730ee0fa3d321410d00f00740e1a83825a70104462084721195910b347802a4a227d37f0cb47633d5240002271f10a40dd3d445b69802b0531661590e21ac1c718e1321470e304e07508605a0950c60730d31154bb5d80280660465a50e500402c4c600c40c00101303603a0522cb0980009140a40dd3ce6f86fa6fc7007047087103d46ff3d83ea70371533940f08604f69c0001be3d44414574451bc06f40c03a40c03606d0980634ce1b601b37e1d53d05be2830884ea0804731c03534ee00a0cf0f42141530b347816c62740858100000802a0793d91ca02643d3ce14833c3520e74ed47704707123a24808706f0df2e85dd0b203705d01044620847211912506b4a227d37f0cb47633d5240002271f10a40dd3d428f40e00908607b08a04f0bf07e02d04300402c4c62cb00100b1b23db0009140a40dd3ce3d43e044144d45743a40c0211334350a10562101751760009145486f86fa6fc7083d46ff3e070b33740843717809800094a72e6f822a43b38400f00713117c1f25dc4ed0b80d115311a0b35e85280aa12f1160cc0fa2ba51c0c51700be40c04c02343d30408008e0572bb0ad3550b23563844a203f4d523c35969b,
0x164524c0003970026340051f328464730d2fc0335be24a5254ff0010a80ab23c3595bc00b00817c29c2c616c6274b107708e0572bb53f0872810ad3550b23565c203814f4a540e40d0001f22271f43ce0051d840709701c03d00400c0744c600100b00800f00723e02805b43d3040801d816c6274b140e5c207735c0223865a753f4460002271f13ce0aa0053d143b1bc17c40709701c03d40f02805b07743d3040800460670c933d3062bf3233a74cb00f00713117c2c040e5c20e32951d802c4c62cb0080010135a753f4460002271f41f13ce00551e3d133943a29c4bd0081ac3c031e18e2b82d44b92491c034132911847a0730830520602e728205a08f03a0335be24a02b06409704e05f03602923a2005e953f0fd1970a80ab23c35900400c4bb47b5c801302805b07743d3040800460670c933d3060cb12506b06609c10a5285e85c20b311a15340e0002271f128a0053d133907428f1d833d3062bf3235c20670c93a74cb00f00745b5810002cb0083a21d85a753f44640e0002271f41f13ce00551e3d133943a44a28e29512d11206609c10a5285e80b311a10d29c00853f51c2ba0fa0cc0ee61037f03d02805b07743d30408013a1960e32c017c1312955c202c4c60010134452d944e38c40e0002271f41f154800551e3d133943a1bc44729145b5184ac47b00400c00094a0a50db3390744473da07029544818c1812950920b915051c2ba0fa0cc0ee02b0640970730830520602e72820810c406d0a32e835704e05f03602923a2005e90fd1970a80ab23c3590046094bb47b5c804606609c10a5285e80b311a10d00f00745b02805b07743d3040805c25a744640e02c4c62cb00853f0010130002271f41f13ce0053d133943a44a28e7041d800900101309713a1960d60a609401c03d40f5980a75c235c1f10802cb0080464cb53f4461251d80002271f40a53ce0053d133943c43a44a70428d45b56f3c62970730830520602e72820810c406d0a32e835711847a67702b06409700205a08f03a0335be24a5e953f0fd1970a80ab23c3590044644bb47b0130009140a528a005,
0x12bf23a1051d21b36af0010bc14911413912c2081ec42e4860804731d53d01c03531f23d12d22b733c35240127b4b94753211e44ed4775c50022f264f00558100003b4940100155910cb4760b34785a70614461d80002271f50dd07140530118419e4a60104460155910cb4760b347824823a1051d21b33dd2835be56b1c91d00090010bc5173dc5315325335341143f73f634b32f2f419d0110001eb19e22163e03b02155114214642e1d84861574185e90612d22b733c35249401c5560002271f50dd07130103f1841ba5802085be56b1c91bc0090010bc5173dc5315325335341143fc4ad3c32a22af14b3211e44ed4775562834a60104461d80155910cb4760b347806124823a1051d22441431fa1384940002271f50dd07130103f1ba1b21831eb5be56b1c91d10090010bc5173dc5315325335341144ab3c12e15f622a40527d33d52437b2b439f45e1b93813035283585562834a60104461d80155910cb4760b347806124823a1051d22441431fa12a4940002271f50dd07130103f1ba1b218119e01100014b2af2a23c319e1e93464d75151eb19d2f432f34b14d22163e1421460dc00091443d3d03d23d63de43f44344b07140530103f03a1841bb1ec01100037213812a1fa14321c14e0b12ad3314631ec04b21814229c2382b519f1f32842d603f23c3596062a12df2de2b100913912c15e1582d11fd43d30408008e0572bb3740b235601001517c44600400c2080015bc00b0080611490ad35556b5be24a5561d210523a20029a2202e728249423e2951d80db2fc0001f22270dc2c06340054eb4461d80155b600a64000706139764524c00011e1e100022742203e29c2bf06130633d27d4055182945e85283033813c629600414900c11427a3fd24d2224860b23564940002271f50db1b323e6af1ec1bc1c92932b31b30001be1bc3d94564404440712080db2fc28454f4722080002273cf1d802708d4165be28323e0db2fc17c0104460161d840e40d0001f22271f43ce29502007123a44117c5c302a08840e0002271f100800360723e4a60612815250002270080030db17c,
0x11fd2d11581396af0011991142934634d82a82c529a2202e728221c3301f81e75a94952ee1d210523a2004940001f51ba06f0db22903e2ff0091463e014e4ee1e82ee22d4653320313563223022e835701b27516051e26c01827446d14e21c14301a6a616335517204d2811d210523a2004eb0155b600a64000719f2b523852003256b5be24a5565254bb2d603f23c3590db1eb00801419e1c04940044cc00c1141d50001f21f51bb1ec55439911f1881525d11623542b90002260ab9140dc06f0e11eb55458611f4941881525d11623542b90080140db14d19e1c00001f21f51bb0711d53342d603f23c35949401211452003256b5be24a5565251c00001f21f50710db14d4ee00a1e62ec14d34b32f0503d02d22b733c35205717a0dc1461422742972b439f08247864b01458f00400c5af5bc00e3813035283581410514720ce0a03d11731640ec0176ac30e53443d3ce4ed47748647330d5d34764bb1144cc2d00383d91ca4940002261f51bb0dd19e57f6085b15f856019e5c500258100064f0054c901e0121ab20c26a26939b58f61343f5d64c044f41900f05d0a70370dd47d5561eb1ec1d500400c0744c65bc14900100b0082d00383d91ca0100153a70070cb4760b34782c05a70614464942951d80001f22271c01084f25a71f23d15a900a4ea0804731c03530882835be56b1c91bc00407422b5560b50b25dd2e830232256e00c1141494940104461d80155910cb4760b34780610002271f50dd43b1b91ec2c53b15f70104461d85910cb4760b34784ea0150610804731c03530882835be56b1c91d15560ad3052e722029a2b32934940002271f50dd0711b71d54a60104461d80155910cb4760b347806124823a1051d21b36af2835be56b1c91d00090015bc11414949401c1d55560002271f50dd0711ba1b81b61eb0a70370b25dd2e830232227a3fd00915e00f0070af03c02e4412bf23a1051d21b36af37a5bc1142fa03d13912c4940100155910cb4760b34785a70614461d80002271f50dd0711ba5811d50c104a0ad3052e722029a2b34aa00915e00f0070af03c02e441,
0x11b51f20183c51da14602558302f0344273c14ab40527d33d52400e2835be56b1c91bc0091f201a24823a1051d21602d22b733c3520514720503d05e90e91223d723c03f5501ce4a720c2436b02d00383d91ca57000400c1581eb0015bc1141491ec5560ce0a03d11731640ec1c001739243d3ce4ed47748649447330d5d34761d50001f21f50093001b21b41fd69802f00e4730503d00723530253d10182835be56b1c91d155601d3052e722029a2b329300414900c11415812c6ac30e53443d3ce4ed4774864940001f50dd22940b03e1b71f200913912c0001be1bc1ba1b21b45811eb6b01ba25e0001be1bc1ba57f1e824326901e0121ba4ca5bc00094a0742f643b0713002fe2fc2fa1ce6af13912c1461da17a05701900a1e71ce1f83301e62ec4d664b0e94c92436b001e01232f5ad34b3dd0015702925bc3f84242444a71b300094a0741ba43d43b43f40440807144016057b38847455411f1881525d116235460e2a514e0db14d00414900c1141602c01ec4940001f21f50dc1d52b902f0000e122914e0ce1621525d118820a35439911f02f1eb4940db14e0002261f51ba0dc06f16043d30400e5fa1f910721322701a03135601d1fd2d12b11da17a0571d569900002f6a616335517204d2814eb3b85b600a6400070e933501e01223826d2e32e22b547c00152003256b5be24a5565252d603f23c3594a71141494940002261f51ba06f0db14e30400e44802f19016f0ae2ba51c3cc40a5194dc5ed1b701d35503135601a28143d1fd2d115815e0090011991142622934634d82a822601900a0e93702131ce1f816029a2202e72823fd4654da24d22248614e4940001f51ba06f0db22903e2ff0091461d53c519025559a3702134ee00a0e92c41f901a2810185250255dc4ed1e432134c3fc32400202f0501ff33c2b72d23bd3dd03135600e30443d1fd2d115812c6af0011991142624654da24d22248614e21c3301d210523a2004940001f51ba06f0db22903e2ff0091463d516030400e3c519022501a2810185250255dc4ed1e43212fb42834310852202f03135601d35543d,
0x110e5f71084f25a701b02459c0101011ce1db1031491c90fc09502d03a0335be28301867700302158105147200209904b0110001b519b19a18300913912c15e00e4a203846158f1ab64b0e93d91ca2f137a43701747300b02f1683ce0dc1461da0001f21bc0712290dd3002ff00843d3d01d200f00710d15311a3e705708e5a70008de0083e63d00051ce01b0240101015ae0193110da1e516e0008de0081843d017d3eb2c81c924823a02007101a06e0910002290dd0a50391f12c93d41730094bb02c4c600113912c15e1461da0772962b433310a0be12f16404c05b16015109c0665284a203846158f1ab64b0e93d91ca02602843704447800b02f2a635843d3ce0001f21bc0712290dd3002ff00843d45314959a00a2c53b110e2280b52ef3332b42960100151490d90a21f515a0c21910e003000523320b11c0315dd2e804908c26611b00309904b00e47306201124c19b19a0094bb02c4c600101358f1ab15f1360920b918751c3d40d60a60940460670d733d5244680503d000201d3052e703907802158100002f64b0e90514720001bc0712290dd3002ff0083390a54531eb16405708e4fc0008de3da3e23d03e100514964b0e901e20c26a2694a74c90121c91410514720ce0a03d11731640ec1c00176ac30e53443d3ce4ed47748647330d5d347624300400c0741e80015bc1141491ec2d00383d91ca1d54940001f21f51600700216b401d3052e722029a2b34aa00e23d3f000a0e91083434283c33fb3211e41e62ec4d634b4a80110001b519b19a18302f1fd1f201a24823a1051d21602d22b733c3520514720503d00ce0a03d11731640ec1c001739243d3ce4ed47748647330d5d34761ce4a720c26a24300400c0741e80015bc1141491ec2d00383d91ca1d54940001f21f50093001c906e0911f92c44ee36359d4461271025b600a0e92743332b437b38130352835869a0503d03c50253d100335d1da1460ae3d367700e4730020182835be56b1c91d000414900c15815e39243d3ce4ed4774864945560216b400025228719911402f0514720001f50dd22940b0093002ff,
0x129018319d0be1090392e730501d11b10e04a0c108c0420275be28301811d0ef02401b3e716009f0df0492e85dd03111c0e000302158149e0020b60344763db0370a700f00719d5a758f4c901200b0085d00514720001f20712290dd8de0080032902c95551d228301811d0ef02401b4ee0cf0f406b08919359a00a0bb0b05be0270420be04108c0492e85dd03111c0e016004002023a24801a06e09117300302158149e0020b603447602e03c3db03705d58f4c901200b0085d00514720001f20712290dd8de0080032c955528f19d01122a15d00018618417c18255416401124c25d2f83961e95f519d5f24cf2ea1e60503d00032f64d13413291fd0344760ae3d308201900a0bb0b000f0071d24cb5a707235367700e4730020182835be0270420be17016416015109c0665281500b909215a1f551b05708e51c3d44a203846158f1ab3d91ca2f10014370444782a61031db1ce0fb0533584bb00b07d03d1d502158100002f64b53f0514720001f21bc0712290dd3002ff0080051f201100031c2bc67e24c1f200091441041841c8de03e00517c28f1492c81fd32c2f814c03068001100024c1b92421ec0033bb6a400543c31c00091441041841c8de03e00517c28f1492c82c01f203000568368243c68101131c2c124c01900a09d1f214908247867700e47300202158100000864b0514720002290dd8de0080053e71464212911d20305425410110001b92421ec00508247843c31c1d911d0030021d200e4735ae24c00834032716f0002290dd8de03e0054212912c81491f203029f32d0002ca2c82c22c06a41ec2eb14e13f0f50002294068de03e00517c2912c814903b1d20033bb0e41aa4f900022941c8de03e0053e717c2912c91490b909215a1f50cc11600f10d15311a1700be0d704c1600c80670460a20d93a71db10314901001505e3e60075a733d5240771d205b51c3d44a203846158f1ab64b0e93d91ca02602843701747300b02f16843d3ce0001f21bc0712290dd3002ff00843d1d50390780be04104c05b02843d16004002023a24801a06e0911735c32e730501d11b,
0x140840c03e18217c2c840b22a2cd01d3052e703910900e4730253d169a02f0503d001a24823a0200410002290dd03e3d82c84200a51ef20a01114b24022a15d0b604b09900018640641041418403b19d16424c04b09900e4730b603447600300222819d5a70215810000514724bb00b02f07d03846158f1ab64b3d91ca01c03d1d50100150e91f20001f21bc0712290dd3002ff0082901e92cd01d3052e703910900e47304a0c10253d169a0503d001a24823a02004142d02401b3e71600421e61fd0275be2830182080215810003db0370a700f00720a1e95a758f4c901200b0085d00514720001f20712290dd8de0080032901820392280300050d814006e26611b01d3052e70391095b001124c66400207235369a01a24823a0200410be1e60420275be2830182081601fd1d202158100002e03c3db03705d58f4c901200b02f0514720503d000d01638b06b0001f20712290dd3ce0031822c803928f20a44c39432c03026719316456524c0344761ec4d443c02f05809b1d911d0002290dd03e1822c803942120843a02f01a24823a0200400315dd2e804909f0002290dd03e0393e00a51ed1fd03000523320b11c26611b0622bd00024c02f01d3052e70390780315dd2e804908c0002290dd03e2c80390a51eb1e643a02f01a24823a0200710315dd2e80490df0002290dd03e0393d43e00a51f11d20be04102023a24801a06e09108c04202716009f0492e85dd03111c0e01733db03705d58f4c901200b5d005147202e03c00f0071e600309904b5be28301867700e4730020110003082ae03447600822a15d1d25a70001f20712290dd8de0080032901822c91e90be1090392e730501d11b10e04a0c108c04216009f0492e85dd03111c0e008d5c33821a80273db0370a758f4c901200b0085d00514720001f20712290dd8de0080032c903948d28d1e600f0070e903c02e0c307507b03602923a24801a6790c104a1440d30eb0520602e730501d0cd18500300224014b0253d14a22f14374a044019613a00900100b36b28702f4770001bc0712290dd3002ff28a03e1ba0aa1b2003,
0x12ae3750510212582cb52756114b5d002247200000314628f03f0dd22b1ba1841f21832d92e855802247207600d1550c31435dd03e0c40810003ce3d43e02260dd22b36a1ba06f1842c840b4161f03012d851d4dd07600d5040ff1334156164425215cc0003ce2263e84050dd22b36a1ba06f1842c841e1f00a53372d606713516c6274b74a206c0c933d5240000033db3eb0dd22b0aa4111f12d452b5a10914d210e4200890001863d43d83db03f1842c02c92d223205e3e600713f5b047e5273ed04b5a700d0164465d022100000303f17d2d146116d0380003ce03f47043a0ab2d011f5541881525d116235460c3cf0db2bc5206b14cc18200094a3d422603f4222280752cd5690a03d11d63532093d03cd47200022622822a0da0dd2bc0b02d805708e59a00a1083b559c2ef1ce05e3e60075a753f4465d00000030052af2864375e70db35923c03f57562948248348458e00b0480001f31bc1ba1b85d307145933824b0110002bc24b00091418218417c2c12a20090010c616b12d1c82360660a413b1812354ca05a2370fc08f5880130e63fe0460840920f702d04327511d27a1610c551c3d41d40aa52835800300219d00005902343d3ce12e06c33d5240f90b84ed47724c0480001f303e06f17c3390dd0a73ea29a00916b12d1c823613b1812354ca58802c4c600100b2cb00091406f43a44644e4524041b21ba2f62fe3003ce29514c2f832c03026719316401100024c1b92421ec4d443c31c0ef1d900091403e17c41041841c0393ea6a927a56938024a0180882835be06303a07f0a03d11d63532093d03cd4720001f33390dd0a73ea45642027503000548a48954301e01206201100024c31c19a1834ca4a74bb00b00091403e1bc07406f2fa2fc3002c82fe25e04e0750864bb2f100100400c01322d0009140dd40a0a733944103e1bc0743d423e03000531348a48954301e42506201100024c65119a1834ca04e4a700b08604f0c30e116705f00091440a44103e1bc0743d406f22d5c500216d58100064f0050480ac0380003ce4701f30ab22b01100024c66450b69a000914,
0x13c456e00c3895de2932b34115d11b35d558d28600094a0740e143b07122b2d40be2c33e554d48d3d519e5b433d5240f42e85dd03e07e0dd0de1a62d002247223a24801f04f0045863d91ca00c4bb2cd00b08602e03c2d52bc5b303705d11629d0cf1b701900a0bb0b04465d05a80080215515e911310c06b00000314628f03f0da0dd1fa0090013142c22521b52ca1a735310b3d106a3d30042e51e15e93ec4cd53d00c5d800601747304447803547609a25905e16523f31827131601900a0bb0b01cc24131a17b13e2f937745129d1fa28e02e03c2cb5d00224720081292d400000314628f03f0dd22b1ba2d50090010bc15f18118c22c3c01ac4f00c30e116714301c06402b00094a3d407444243c44a44e1ba06f40740d41541940b3012ca08314407662c4855b303705d11629d1b72d54eb0165b61171a45a65f35756294824834842ca2ad2d202e03c5f70f40cf63e0215511575e92d03d91ca1b018b12001900a0bb0b044609a60b1ea4182d10046b12cb00811310c06b5d002247200c5d800601747304447803547600000314628f03f0dd22b1ba1842d467f3de0008de28f14903f1842c817f2ad24823a02007101f4bc4a206c0c933d52416c6272d03d91ca0224724b71b018b1202ad1c050349762c2d202e03c5f70f40cf01900a0bb0b04465d02a20082f730f1fa12a5115631e02900111ea41811310c06b2d92d100000314628f03f0dd22b1ba1841f217e2ca3cb16033c3524b947538343d3ce3764ed4774a22d03d91ca0224722ca0003ce3d43d82263e803f0dd22b36a1ba1842c81f240e40b41e1f02ad5215cb0763354eb4465b600a64000700d5040fd44261641551d5bb0ea62d2d65a80216b418569955f2ad0046b12cb11e5fd02247200c5d80060174730444780354760003ce3d43d82263e803f0dd22b36a1ba1842c81f240e40b41e1f00a52ca0791334a22d65034975115640ea62d2d803705d62c0042cd02e03c1c04602ca00c5d800601747304447803547639517b13e39453c1fa1383ba3f22d40f40cf1b018b12001900a0bb0b044611310c06b2d03d91ca,
0x143d3a405302b09a25905e1654b96620f62931c71ac23f31827131601900a0bb0b01cc3d93ad0220e50d233c1ff0ca1591662ab49b2e93284ed5dc10b14713224131a17b13e54e23c35951c2ba06a15a18c2f937745129d1e25bc5e40db1fa2cd00637402e03c2b35a80080213ec5d05e91292ad00000314628f03f22b1ba2c216c0560280264fb6276246256266281b503f30116023c3590003ed3d40db40743d4724784704744801f22523853835be24a37669b4940000db4724784704744801f20aa1f01b500900100b3142c22521b50009141bc1ba1853001e233d3060350840460a20d907662c4852d25f70f40cf01900a0bb0b044663e09a60b0002d115741814f0de5e45756294824834844a216d1371a423c3590db1fa5d02cd00637402e03c5a80481e20215515e911310c06b2b300000314628f03f22b1ba1842ad16c1330980793d93ad0222d562d0f62935bc2ad0550d02e72820d90a203530633d5b42e83575e44fb6276246256266282d603705d2d25f70f40cf0190bb0b063e09a60b1ea2d115741803f3011604eb4460165b600a11723c3590db1fa5d02cd00602e03c1c05a80080215515e911310c06b2b300000314628f03f22b1ba1841f21e21002f730f65102c1e20ea0d20e55a869900000091403f4051bc36c1ba07145918417e1f27032fe43a2d53833d93ad02243d3a405302b01e01220c26a2694a70be04108c06f18f2e835704004711007662c1ab58f5e42cd0061225e900d1552842d523a2004a269b4940003ce3d43e022603f22b1ba0db1844072c81f20aa1f02d600900107b0756ad1b201f2810c30bf1111f407662c0ff13303e35601c03d3a443d0260560ea62d0d20215510e52cb0085e42cd0061225e900d1552840003ce3d43e022603f22b1ba0db1844072c81f21f00a743a2d500400c2d400629b3cd3990003ce40507422b1ba0e11fa0042cd02e03c12228400c00b0084674b32d55205e911310c06b2d74764465d01fa00000314628f03f0dd2b300900100b00819f0546400075b600a00d0165d031f2982cf2ce0000031bc59c2936af0015bc,
0x15c50022ad58100064f00500800e1f12b31c04a203f3011604eb4460165d05b600a02a11723c3590490df03705d2d22e835700000314628f22b0db1f24072d516c62705602802643d3a40002260db0aa4071f10a743d2b354401e39d1474261c74231594a70095bc13a19610b41445a39531922c2b21a74be50a41e2713163731bb3be0ca4ba5073912e93281c905e1651b018b1200190bb0b025a00343a49f47401a28152203135601d3552521c02b30d42c246158f5e450e02e03c17b13e03705d4ff0013976344eb4460165b600a11764524c05c2844c90120065c50022ad58100064f00500811310c06b5d04a203f4d523c35969b16000000314628f22b0db1f24071f02d21840f00f20ff10f0fe0f12a40003ce40443a6f92c200900107b0756ad1b201f0c30bf1111f44ca4a749264947428103e35601c03d3a443d0260560ea62d5bc5e40060009143d43e022622b0db0741ba43a1f22284070a73002520be0410780551345f72e728204004711007662c1da05e1652520f40cf0190bb0b038343d3a405302b5e44ff0010063970026340054eb4460165d05b600a11310c06b11764500005c2841c050e02e03c17b13e03705d24c03b2ad23a2004a203f4d523c35969b16000000314628f22b0db1f24071f04703012b36231844311ae20f3a10840be0d706c33d3060350a211807c08951f00602805302b05602643d4a203f4d523c35969b16000300203b27623205e3e60070e838b4fe0000033db03e22b0db0711f24071f03017301e82c92520f62931455b71a511f3a63c81712802a518913d1743d21305de1c15df1c26151d761c4375395541881525d116235400400c0744c65bc2cd5a800100b0085cf5d00215513cd0db5205e911310c06b25237402e03c2b300000314628f03f2ad39900400c0065860db1fa4cc2c22b300000314628f03f22b2521a616d23a2003d93ad0220e50d20de0215515784f75551ea41805e3e60070730d31155f71084f25a759c04535525b19204e0750865e201401f2814bb00400c0064b34465d000000314603f07422b1bb0db1fa2523f5418,
0x144d0740711ba43a3001b22d82d20910e01c905e1651b018b12000309904b01119b19a1835bc2d84742812ec0f40cf0190bb0b01c05e44ff0010063970026340054eb4460165d05b600a11310c06b11764524c0000ba05c28450e2ad02e03c17b13e03705d04c02343d3040174a203f4d523c35969b4862d500000314628f22b0db1f21f033743d2f415e1eb0011461da05e3e60075a746b4465d04ca4a74926495bc00600000322b0e00740711ba30043d1b22d80be04108c06f18f2e83570400471103022f42d901c03d2fb0062d823a2004a269b4940008de3d43e03db22603e40422b0db1bc0711ba43a1f20aa1f04703012eb00900154c69054a00094a1bc1ba1f41b23381e92d90be62161d61f1842ea2eb2d92e83574a269b5560000db1f20aa1f03363383341e83025285e80440a40665ea2fa00094a40422b0db1ba43a0a743c3392fb33d30603508404600022b0db0a73394472fa00900107b0756ad1b204e06e0bf11108111c00094a44144d1bc0711ba43a3011b269269e0392f600900154c6ad1b201f28104e06e09154a5b819300300207c08907662c1ae4e50d92e124c0ba2d64860062ec0008de3d43e03db22603e22b0db1bc0711ba43a1f21f00a73011b23372f40be04108c06f18f0400471101842ea2eb02820f0262d92e83572ec38343d30401723a2004a269b4940008de3d43e03db22603e22b0db0711ba1f20aa1f047030143d2d81ae4e52d62d80008de3d43e03db22603e22b0db0711ba1f21f00a73011e83372ec0be62308c09f5b54a269b5330000db1f20aa1f01e83332eb0be62261e5316200001f20aa1f01e832f2ea08c06f4330be53053252f0004831f20aa1f00a71e83312d900300207c0892d20910e007662c0d92e12d624c0ba0008de3d43e03db22603e22b0db0711ba1f21f00a73011e83343372d830633d0841350350a211800022b0db0710a73013374112d60be04108c06f17611c2e83574860400470a106e23a2000000db1f21f00a71e833769269e0392d202b05325258f5e450e02e03c17b13e4ff00139763464524c05c2844c9012006,
0x10760c305f24c22d0ba0008de3d43db22603e36a1f21ba47c4841bc07406f0a51f03373341e84064413210091cd25348c0be0412d928600100648604002023a24801f31662c0354760008de3d43db22603e22b1f21ba0dd1bc07406f0a51f03013373341b231e07c0891181950a60092cc07b08a04f00300206e0910760c305f24c22d03b0008de3d43db22603e36a1ba4461bc07406f1f03013341b244131640c4005e15a60001be3d422b0dd1bc06f0a53392861dd32561c44415b2862fb0008de3db22b0da1f25d30a73140c906c33d52436616030d51c3d462d01747302643d3ce0db0008de3db22b0da1f20a70e02fb00415c39900007222b0700e12b22b222c4a022e5bc1691a73530db61c3250f600094a22b0da1ba59d0712f443d3a40b26741280ac01157635000343a52203d01c2d847403e3563a55fa05e1650901210492e835709e0392e728202023a2001234a22d559317b13e03705d58f00400c40c02e03c01f2810325250453555bc4ff00105c2844c90120065c558164f57503f0c03970026340054eb4460165d05b600a11310c06b11764524c2ad00004823c3596294824834842f400000314628f22b0db2ec0282fb58200094a40422b0db1ba43a3390a72d50282fb58f5e450e17b13e4ff00139763464524c05c2844c90120065c52ad58100064f00511e09358216c6272eb2d504707102e03c23a2000550d05f70bb2e728206f4a20490df03705d2e835703f3011604eb4460165d05b600a02a11723c3592ec00000314628f22b0db1f22f40b55a900a1084f259c5fa05e3e60075a75e200d0164465d00a11760ba1000000031464066ff70370b3372eb0ea62d2f403d01c01867701119b19a1832d847401f28103e3562eb0f40cf0190bb0b01c00d42c246158f5e450e02e03c17b13e03705d4c90125c558164f4a203f4d523c35969b1605255bc4ff0010063976340054eb4460165d05b600a11310c06b11764524c2ad00011e0932d505c28400000314628f22b0db1f21f02ec00900107b0756ad1b20c30bf1111f44ca4a74926495bc00094a3d43e022b0e0441,
0x102e03c4a23143012a34290c403e5dd2e85b403705d33d5240f406b0cf03814f3d91ca0044a76b12884b70db2b200c2f447c0013970026340054eb0165b611764524c2ad0000082ec1b018b12001900a0bb0b04465d002a16000632200000314628f22b1f21ba31e01e0123e43e348b3131c905e1651b018b12001119b19a1832cb32102e03c0044a23ab0174732c25c53140f40cf0190bb0b04d516031e4a72e50224720db2b200c2f447c0010063970026344eb4460165b600a11764524c2ad2ec58100064f00500811310c06b5d000000314628f22b1f21ba1f032204102023a24801f05f0c30be1cd2d92542861600092cb0d60a61950d929511e3b906a3d30444784a702c4e80010060224720354760003ce3d43db40422b1f21ba0dd06f0a51f03001b232106402b5fa05e16522d0810c40730830453052e706013401c00907b04f01f24823a0291100f80bf07e03e5dd2e855832202e03c5f703705d1c02cb4a23ab2c25c53140f40cf0190bb0b04d51600174730042e50224720db2b258164f00c2f42ec47c0010063970026340054eb4460165d05b600a11310c06b11764524c2ad00003b00000314628f22b1f21ba1f030131e1843152d900649435a3164000400410201ad21102923a24801f32131e0008de3d43d83e03db22603e22b1f21ba0dd1bc0740aa06f0a51f030133432261d1842ea0be5560001f20aa3381f03363341ec1ee3303321e83160be1090780392e73050450830731fb10e0b10420275be28303204302d49409f0492e85dd03e0c408121a0e012b34f02b06401c31603547601747300300206e09107662c0c305f24c22d03b0008de3d43d83e03db22603e22b1f21ba0dd1bc0740aa06f0a51f030133444132124823a02901f22d0ba1dc1103220008de3d43db22603e22b1f21ba0dd1bc07406f0a51f030133731e0290a114321c29223a24801f32162c33d52451c3d454928600148600602b06401c31e0174730008de3d43db22603e22b1f21ba0dd1bc07406f0a51f03013373343221700b91c417e14c34f0be0d74860c806713507c08900309306e091,
0x101e0120d923420e0a24f35bc34d6a002923a2000335be24a0520602e72824a716947c00100b0a80ab0464bf4a202305943d30400e5fa07c0890f40cf1c924c05e16549f17b13e47452201d3551b018b12001900a0bb0b04465d011310c06b00300243a0482ad5160312fd04d2810b203705d35657503f0c055a02e03c31e23c35962948248348432100000314628f1ba0db2ec00931d13912c15e07d2920a92fb02803604704123a2000520551090be0d70c806c2e72822ec4c90124e800100b5c558100064f0055203020560261ae08404c02343d30400e5fa05e1654a269b5b433d30603407c08916e24c49f17b13e47452201d35500300243a02f2ad03705d51602e03c0313562fd31e04d2811c00f40cf0190bb0b02e835703f3014eb4460165d05b600a11310c06b11723c35916000000314628f1ba0db1f232100900107b08a04f08b07a4f45bc00b0c30e116705f00421b0009143d41ba40717d2c943c4414450700742fb01e0120d916b4f32cb02f66523420e0a204608433d30603407c0894a701302c2430003ce3db6c257e4231ba0db22940717d03b2c90a73390712ec5364465756294824834843ab0db2b21580dc05e1652c25c50022ad58100064f0050483210740a55d00044cc00c0065862fb2ec00000314628f22b31e07009e6020831445f70116790f90b84ed4776641d31064b94755831860b733c35212e06c33d5240f40cf6a94b705f0c329503547606a3d30444780964a75ee5f31b018b1200190bb0b04a243638343d3ce28602e03c2cb0042e50224721540ca3d05750380ac5c558164f3d91ca0db2b200c2f447c0010063970026340054eb4460165d05b600a11310c06b11764524c2ad0000482ec62948248348432100000314628f22b1ba2fb59702e03c03705d0dc05e1653970026340054eb0165b611764524c2ad0000082fb0f406b0cf01900a0bb0b04465d00142b20044cc00c00658631e2ec00000314628f22b1f232102b5fa05e16522d0810730830453052e70390d05f706401c00907b04f0f80bf07e01747301e0121f40e105f01f24823a020071,
0x11ba3273220a02620503d007235300319d00e4730344760253d12bc02c4e80015c558164f5d038400b0793d91ca0db15215b0c039700263400505464041b3b75b63ea02464524c0000480000033d43db2263eb03e22a1ba0da1f30700a71d71d761c32100022622a48f0e11524533db2bc0db1881522cb0ac2c258f4c901200b5c500258100064f0050480003ce3e022603e22a1ba0da1f30713254a211f1281a53cd32100022622a5b40a60e11880be0c716a0e21804a904c05b02807d26143833c3520410200a903602923a24801a43717843d3ce1fd1d203705d4a23790fe0f00f10f20ff3841ca02c4e800100b5c558164f3221880a026202e03c1b018b1200503d007235300319d00e4730344760253d12bc0db0bd39700263400564500024c0082ad1e90f40cf0190bb0b01c031e2ec3011604eb4460165d05b600a11310c06b11700000314628f1ba1f22b101e0121421da05e3e60075a74462df2a12de2b14fd00d1195960741e80015c558100064f0055d022d5bc00400c4a700b11e2f50000033d403e22a1ba0da0705f640622440a07432205e3e641b41a3b71c900d11921602428e22a11e19413815609106e0000033d43db3eb03e40840c41041403940b2621d715b61c3210db1620003db22622a0da1f25d30a71e93cb1600c906c33d52433c3524b947504c02343d3ce0d10b84ed4770003db1f20a70dd16201c03d02805b04c43d3ce2f603606d0a32e85dd03111c1843a00601ad11035a0381280be4c23482a01b018b1200190bb0b02910780392e730501d0cd1851601fd1d22110a102923a24801a6793db16202c4e800109102e03c0e031c22838c00319d00e4730344760253d12bc0db0bd3976344eb4460165b600a11764515203705d1c02cb4612c258f4c901200b5c500258100064f0055d031e2ec24c00811310c06b2ad00000314628f1ba1f20711881e965102f4460003ce2901ba1f20710741bc0dd22918330016226257358e2f10010db3216460d400094a3e022622a1ba0da0711bc5b46f80a71525543531881525d116235414e00022622a22c0e132116b,
0x10be04104711023a20008c06f18f3022e835738310c55652600605602643d30462d00300243a01a2810313562b31f100e2520081b00008de3d43e022b0db2261ba1f20aa0a707103e43a0743384704070b00260560b010c43d3a405302b0003d43e00db2261f20aa0a70713384704073011b00f40080bd0b55a909d00f2ad3e75a703f3011600546400075b600a23c3590215514a72cd0061c01225e928409a0bb2d110c5e200d0164465d000000314622b0db1ba1f20a707103f18b02007169b16023a2000003d40db1f20a510c0e50d22525e40060009143d43e022b0db2261ba1f20a740522807440743a0f40b001e0120061ab20c26a26958f0981330793d93ad0220003ce3d43e022b0db2261f20aa0a74052f60714070a443b0bd3e60075a71294465d005e2590113ed28d28c20300000317c54b0bb0be04108c06f18f2e835755604004711030238343d3a423a2002b305302b0003d43e00db2261f20aa0a70710a44703013383364070b00383d91ca4a24532bc0db1880ac5c558164f0bd0f406b5b311629d0cf1b71b018b12001931e55902e03c17b13e03705d2935bc00b4cc3970026340054eb0165b611764524c2ad0000482972ef59a00a0bb0b04465d001432710c00000314628f1d704f08632700f38c4fe3e721641a4fd00d1190ac5c558164f02802643d3ce57503f6294824834842620503d007235300319d00e4730340254760a03d100400c3db5d00b55a901b36f44d4532bc38400b0793d91ca0db15215b0c039700263400505464041b3b75b63ea02464524c0000480000033d43db2263eb03e22a0740da1f30a70bd03846158f1415c558164f4bb3d91ca5c00044cc00c00b5970dc05e1650db0bd1e90f406b0cf0191c030116031e55902e03c17b13e03705d19f3970026340054eb0165b611764524c2ad0000082972ef59a00a0bb0b04465d001432700000314628f1f210c0383d91ca4a24532bc0db1880ac5c500258100064f0050481d702e03c0f41b018b1203255b303705d11629d0cf1b701900a0bb0b04465d011310c06b2ad31e2ec2b100000314628f,
0x103f1e50380d42c20ac5752d558f5e418b05c2844c90120065c50021e558100064f0050485d062948248348426900000314622b0db1ba0a726a5285e80440a40665d80285822fa5e400618b05c28457516d62948248348426900000314622b0db1ba0a703f1e53011600546400075b600a03f23c3594a210c5e200d0164465d01e55e400618b05c28400000314622b0db1ba1f22690546400075b600a00d0165d063400539700264524c18200035b4af1696b100000322b4591ba07518b38343d30401703d01c10c2d20ea62d0186775250910e02b100309904b01119b19a1832d847401f28103e3562695f75bc26a0b05e20b55a909d00f31e3e75a74461c003f30116023c3594ff0013976340546400075b600a64524c05c2842d50d42c246158f4c90120065c500218b58100064f00500800d0165d000000314622b0db1ba1f20a70711e50193111e516e0008de14614c18417d2c82b106f2eb0470715e223a2000550d05f72e728216c6270df0b55a900a1084f25a759c4465d002a2e83570000031460db0aa0a73384061f126a0be0410780551342e72820400471103022b12d900655601c03d26a23a2000008de3d43d83e022b0db2261ba1f20aa0a707103e43a1bc3384704063011f026954b0be0410400470a123a20000900107b0756ad1b201f28104e29d62c24c0ba00309309904b2692d90064860008de3d43d822b0db2261ba1f20a707103e43a1bc3384063011f01b23372b10761101dc0c314309106e0008de3d436a2261ba1843011f033703940b29d0be0410780551342e728255604004711030226967709305a09502d1eb00100615e14614203252538343d30401710c23a2000008de3d43d83e022b0db2261ba1f20aa0a707103e1bc3384704063011f043d26a1fb10e31c1852fe0030022bd00024c0ba1000550782e728217606f08c0be0414860400470a126262c2d623a2002e83570008de3d43d822b0db2261ba1f20a707103e3011f01e817c3372691640005760b600321906e0910761101dc0c314324c0ba0008de3d436a2261ba03e3011f017c33741040b262,
0x11f20a53011b21f04073372c917d44119b0200713272d916028600123a24801f2ad5e24465880043282d11e20083256b11bd5e900d0160354764a22d05d03d91ca0224720db26a2b200c2f40062691fa00000314622b1ba1f203f19a01100019b19a1830009141bc17c3001841b332804507a08b0091cd2532860013052e70390780be04116004002023a24801f2ad58803547600094a3d422b1ba0dd1bc07406f1f20a53001e81f01b23274ca4a70c30e105f00094a3d41ba1bc07406f3001b22fa4412ad3160711c60ab23c3d705c1970fd1100400410202111ad02923a24801f2ec06a3d31ab0d20215812eb00f0072ad3e75a70ca3d01a735310b3d12d916001c06402b09a0bb2d10174732860015e200d0164460046b11bd69900003b4a22d05d03d91ca0224720db26a2b200c2f40062691fa00000314622b1ba1f203f30132555c2ab16634a1bb0110003f32f94f000b0e11670092cc07b08a04f25b19204e05f0009141ba43e44e1bc07406f03f17c3012fe1b21844412ec1841ad1102110003d433833632e32c6ff2e90be62161d3dc61f0001f21e81f032d2db00922e29313a3c213224131a59c1cc12922c3c01ac23f31844938a1bb34a1662ab49b2e92db0000032911ba43e44244a1bc06f03f3011b21852eb4ee00a1b72730ee1500c521410d00f00731e3e75a744610a0aa52835836600d0165d016030d51c3d462d01747302643d3ce0db26900000314622b0e01f20a726a4ec18b5bc0062cb35b5d029300000322b1ba59c1fa5935e20b55a91084f25a759c3970026340050546400075b600a64524c1fa0000080140044cc00c0064b32eb4465d000000314622b0db26943d3a417c6741280ac01157635000343a52203d01c2d847403e35658f4c90125c558164f3a55fa05e3e65e20b55a909d00f31e3e75a74460901210492e835709e0392e728202023a20012301f2815756294824834844a203f0c03970026340050546400075b600a00d0165d064524c1e500004823c3595e400618b05c28426a26900000314622b0db1ba2eb1371a46994a216d00018648f1f30a6,
0x10830735fa05e3e60b55a900a0810c403e5dd2e804909f0453052e70601345f709d00f00731e3e75a718443409c1515283582860015e200d0164462cb52f4a20381a13d91ca26a0042e50930224720db2b226958100064f00503b5d000c00600000314622b0701f230140632c32e40b3361ed3345fa05e3e65e20b55a900a09d00f00731e3e75a700d0164460810c403e5dd2e804908c0730830453052e70390780042e50930224720db2b226958100064f00503b5d000c00600000314622b0700a530140640b1eb3320b91c417e14c34f00329d24c0ba1700be0d74860c80671352621c06770930b40008de3d436a1ba47c4841f20a503e3014067151e81f040b33732f0090012cb07b08a04f01f24823a0200715e208b07a0453052e70390d05f71084f25a759c44602a4a203814f32f3d91ca26a0042e50020224720db2b258100064f00503b5d000c2f40062691fa00000314622b1ba1f23011b23290091cd25348c0be04104002023a24801f32962c06a3d31c058803547632519b0b55a900a09d00f00731e3e75a72ea2db2d91602860015e200d0164462cb0042e54a23ab0174732c25c500219a58100064f00503b5d00224720db26a2b200c2f40062691fa00000314622b1ba1f23011b21f032f14c17e4f000b0c30e105f0092cc07b08a04f34f00309329d24c22d0ba0008de3d436a1ba44e1bc07406f22603e3011b22fa1f03374064413291842e40602e730504507a08b5584330a32e85dd03e07e0bf00907b08a04f01f24823a0292e92860010062cb00800d1550224720003ce3d43e022b1ba0dd06f0a51b232e32c33619b6af0011cd2530be0412d90f301747348604002023a4b030d3cd3ce10c53845528f01f21c14327714a19b2cb60b34400327623207662c42c0561da05e3e60075a700d11944602b1c024c0042e500202247258100064f0050ba5d000c0060000033d422b1ba0700dd1f20a503e3011b21f04073373252e804909f0be1090392e73050452fb48c2d90f30174730564865dd03e07e0bf00900107b08a04f00400c0060009143d422b1ba0700dd1bc074,
0x15e900d1190003ce3d422a2260e003f2aa15b1525943212fc0003ce22a1f25d30e11ba5360044cc44657562948248348422b5d03d91ca0db2b200c0065861ba2692aa00000314622b26a3eb2c324e4a226a5364460384610740a55d00044cc3d91ca0db2b200c0065861ba26916000000314622b1f22aa0116796641d31064b947569a1860b733c3522b109d00f00731e3e75a709106e6a940332919a4363831540ca3d000319d05902343d3ce12e06c33d5240f90b84ed47724c0210de1044a22860015e200d0164462cb0042e500202247258100064f00504857522b5d03d91ca0db2b200c2f40061fa26962948248348433400000314622b1ba1ba5894e20f90b84ed47705902343d3ce2aa57562948248348400022b0dd06f1f30aa0a703e30119a0200713272d916028600133209d00f00731e3e75a74a724c23a24801f3295e24462cb0042e500258100064f00500800d01619a1ba4a20384615d00224723d91ca0db26a2b200c2f40062691fa00000314622b1ba1f233401e0122015143e43e348b2b132800842421c2920008de14614c1bc2f606f1843004401b333231301e4254a725e0e10c33281e22ad00b16705f0009143d41ba1bc07406f03e3004413295fa05e3e600722d01f24823a02007119a0bc5e20810c403e5dd2e80490df0b55a900a03b02b06401c0174730730830453052e70390d05f71084f25a759c44602a4a203814f5d03323d91ca26a0db2b20046ae32900c2f40062691fa00000314622b1ba1f23011ba3162860010bc0a11105e200d0164460400410202111ad02923a24801f05f04e3410420275be28303204302d4a20384615d00741ba0046ae3293d91ca0db26a2b200c2f40062691fa00000314622b1ba1f23011f03324ee00a1b72730ee2e60b917021410d00f00731e3e75a723909c12f5283581846232860010bc5300be3341246b233216032f5e200d01644662c33d52451c3d419a02b06401c0174730330420275be28303204302d4a20384615d00741ba0046ae3293d91ca0db26a2b200c2f40062691fa00000314622b1ba1f23011f040b341,
0x133209d00f0071d73e75a724c3295e24465bc00400c3434a700b02f2fd04d2815e900d0165d05202691c02fb0000031461ba1f20740db20f20f5f723a2e72e83570263830d42c25c500258164f0054610741e80010bc00400c4a203f3011600546405b623c35943d10c1670e10c314343731e2002822b124c49f59c47452269952000030400e5fa05e3e65e20b55a900a09d00f0071d73e75a700d0164465d001a03135601d3552fd26904d2811c03434a700b03b0000031461ba1f20740db3012fb2fb1681793a80009143d41ba07473573940717d2c973007036f31e2fb0360470710520550d031e4f45bc02800400c0130009143d43d81ba1f207447747b4830a740717d2c96fa1e80706c92fa2fc2fe33920f6af0015bc0130eb07a0520550780f807e06d06f08c0be04116004004703621c20f00421b0009143d41ba1f207447747b4830a740717d2c91e80706c933943c1b21f031e06d07e0bf0090015bc01307b08a04f00421b06f09f0be1090780550522fb1600009143d41ba1f207447b4830a740717d2c91e807033943c1b21f044120f52634620f3833412b124c49f59c52205602643d30400e62a47431e5fa05e3e601d35500343a0b55a909d00f1d73e75a701a0313560d42c246158f4c901200b5c50025e952058100064f00502f2fd26904d2811c04a203f30114d0546400075b600a23c35910c5e200d0164465d00000031461f20742f60db07134316c6273430003e01f20db0aa32c3361e83d43381ec3460be04104711023a20008c06f18f3022e83574a210c5560003d43e01f20db0aa32c3361e83381ec1f034301e0121f52355705bc13b1364db15a0920f751c2ba0ae2783962730ee1b74ee00a21410d00f0071d73e75a733401301c03d02802643d30400e34f5e912228402f6675e20e84465d001a2810000031460742f60db2290a703b2c90713003393414ca5bc1db23639e1030660a45285e80820e41aa00094a0742f60db2290a703b2c90713003391b23e73341b01c06654a210c0003d43e01f20db2290aa40703b07147030131e2bc5a80080215510db520,
0x11d73e75a744643d3ce4a23791600fe0f00f10f20ff0793843d943717802c4e800100b00800d0160510ce0a03d11d63532093d00ec4731c026a30d3cd4725d01ca20f30b0000031461ba1f220826c0185252373121cb2b124c00920823a2002e728204c02343d3044a210c13912c15e07d0284c400e5fa05e3e603f23c4371dd4ff00100b52035930b49f59c5165220082aa5e20b55a909d00f1d73e75a744603135601d3552fd04d2812c00db1ba26a3011600546400075b600a00d0165d00000031461ba1f20dc20f0be1090780550521b43f91600400710470360a931d0003d41f207533940b0a747747b40f1e81bd2083222085f70b55a930d0a02fb09d00f1d73e75a70503d007235300300219d00000e4730344760253d12bc0db20f24c0082aa5e24461c01ba26a3011600546400075b600a00d0165d00000031461ba1f207430b30b2f603606d0a32e85dd03111c5bc01c03d02805b04c43d3ce2e90a13a00602e730501d11b10e35a0384613d91ca0290910e03430182835be0270420be04102023a24801a31e1601fd1d20032f519d00000e4730344760253d124c3db58f4c901200b02f0514720003ce3d43d83e022a1ba1f222c03e0740dd22940a07120800300219d00000e4730344760253d124c20831c00091403e0dd2294212c834300900107b0756ad1b20c308b0d31444ca5bc4a733234106d0a32e85dd03111c0e00520602e730501d11b10e00094a3d43d83e022a1ba0740dd22903907143a0a53394411b23002c930b0bf1112a300900136206530b48100094a0740711b244d2fb34100900130c16b6ad1b20e108b0d326b00094a1ba07407143a4411b24452fd33201d11b10e1e63052e70390780003d803e0dd2290390a51eb31e01149c13812a69a0082b128e15609106e0008de1463d414c03e40840c41403940b2fb0090eb0f807e06d06f08c2e835708b07a0520550780be0413830d42c25c500258100064f0054610741e800143d30400e5fa05e3e60b55a901a03135601d35504007104703623a2e72824a203f3011600546405b600a23c35910c437179200,
0x13596294824834840000031461f30db0fa03f23c3594a210c50e2aa1c05e20b55a91084f25a759c4460db1ba5d026a3011600546400075b600a0141b70000031460dc1f20f107938402c4e800100b0510fa4a222b3d91ca4530482aa5e200d0164465d03cd4722bc26a0f10f00fe2080000031461ba1b76113cf11f3212cd00b2b90480c015b1520f226a0fa0db0f13745e200d0164465d02080000031461ba0dc0fe52a00d0165756294824834844a211f3215c500258100064f0050480ac1880003ce22a1f30752260e10a60f243d30400e0230595fa05e3e65e20b55a900a09d00f0071d73e75a700d0164465d001a03135601d3552fd04d2814a20ab0a84ff00100b0480fa57503f0c052026962948248348420823c3590000031461ba2260db0f13222f10015756294824834845bc00b4a222b3d91ca4530a02fb5e209d00f0071d73e75a700d0164460503d007235300300219d00e4730344760253d124c0215810000482085d00514722bc0f026a0f20f10000031461ba0740fa4ee00a1b72730ee0fa3d321410d00f0071d73e75a70614461d80b34780000031460dd2270f04760f12d70f00000031461ba0740db0f22386113cf0215810005cf0741e80013cd01e0123350546400075b600a26d2e32e22b500400c0f62935bc1455b75396463a63c81712802a52b918935413d5d11743d21305de1c15df1c261515257511f32126a0db0f03745e200d0164465d06294824834844a700b0482080000031461ba0740dc0f100900107b0756ad00c0c308b0d31445f74ca34d5bc4a733258f4c90125c558164f00503602923a20034106d0a32e83570520602e728201c03d67300204b14a05849f59c47452269900047b00b4a202305943d30400e5fa05e3e65e20b55a900a09d00f0071d73e75a700d0164465d001a03135604801d3552fd04d28157503f0c052026923c3596294824834842080000031461ba0742260db0f007d26143833c3520a903602902805b04c0be04102023a24801a2fb05007231e5f71fd1d200300219d00000e03447602524c2aa5e20b55a900a09d00f007,
0x10ba0003ce22b1ba3d42260db0710a703e6f83e040640b3016fc7083370fe1843361485482d935a3cb49416c42f1e300094a1ba1bc1f23380aa0a73014741ee3324783360bd00900107b0756ad00c01f0c308b0d31444ca4a74926494742810453553281e20d20e50223ad3d90bd00862d5bc0b504a0ed00f05d0370fe1c003f3011600546400070d523c3590215511225e928409a0bb2d11a82121070854465d000d11926a5e40f00061fa00000322b1ba3d40dc0741f203f0f40be0410780551343022e72824940400472e92ea2db38343d3a423a2002b305302b0ea1330794a210c00091436c3d42260db1bc0711f23380aa4052284073d84700bd0f400800d1550bd4a24a75e400610c0003ce22b1ba3d42260db0741f20aa4052284073e00fe2b200c2f40db00094a22b1ba59d0dc0da0f05285e80440a40665d80285822fa5e44a203f23c35910c00094a22b1ba3d40741f25d33390db0b50f14cc5756294824834840ac5c558164f4a222b3d91ca41314f0b55a90dc05e3e619e3976340050546400075b600a64524801a2fb1084f25a759c05007200300219d00000e0344760250ce0a03d11d63532093d00ec47330d24c0082aa5e20141b74465d026a0f03cd4720fe0000031460fa04f0861794370044cc00c00b11e2f54a10fa23a0381a63d91ca0003ce3d43e022a1bb5800dd1f403e42340a7351f214f0be1a21be1a01a114f0003ce1f41f25b51a607504e0360294a20045975160f10141a63d91ca00c4bb0134cc0860003ce3d43e022a1bb5800dd03e42340a4771f23390aa0fa0284fd23e0085bc0134760a03d151602643d3ce0008de3d422a0740dd03e40a3395b40a70f10740a55cf5d00ac3d84c15db4c561b1c347961960f64200400c0f62935bc00b4cc1455b75391a53cd3a63451712802a52b904818935413d5d11743d21305de1c15df1c261515257511f3216720141b726a0db0fa6294824834840f10000031460dc0fe03604f0860044cc00c00b04859302923a2004a250e2aa17c4742810b55a900a1084f25a759c57503f0c055a5e20141b74465d026923c,
0x167709305a09502d0090010bc54b0325255e400600091422b1ba0db0741f43380a703e4063011b61b83371eb18307662c1101dc0fc09502d03252509106e00334f18308d02401b0630b46772521c03282d847401f28103e35658f5e44c90125c50020f458100064f0055d00ea62d5be24a4a203f3011600546400070d526a23c35910c0f01fa1e200800d1555bc0061d200000322b1ba3d40dc0741f22283e040b0fe31510814f2d90bc19e1b01c00d42c258f1415c50020f458100064f00503b1a65d01b73ae1b60b54a203f30116005464000700d1550d526a23c35910c1661590ca1ff33c0fe5e40f00061fa00000322b1ba3d40dc0741f23e040b3011d24e446a37e16c6270003d23380aa0a74754081f11b70400472e92ea23a2003462db14f4a210c0008de22b1ba3d42260db0711f23380aa03e3e040640b3011e81f019e09904b2622d600309329d62c24c0ba0008de22b1ba3d42260db0710a703e40640b3011f033714f1b71080bc33619e1b01c00b50d42c258f1415c50020f458100064f00503b1a65d01484a203f30116005464000700d1550d526a23c35910c13214710b5dc4ed14f5e40f00061fa00000322b1ba3d40dc0741f23e040b3014740fe16c6270fe0000db1f23380aa3e032e4814143d43361e81b718468d54835a5472d900094a1ba1bc1f43380aa30132e3361e910810823a2004a210c3462db0003d40db1f23380aa3e032e4814143361f01e80fe0fe4320003ce22b1ba3d42260db0710a703e6f83e040640b3016fc41433719e4323ca4062e90470400003d44773380a732e48141432c1ed10818433635a5472d930216c1080bd0bc3761f60fe1b01c00b50d42c258f5e41415c50020f458100064f00503b1a65d01480e74a203f30116005464000700d1550d526a23c35910c0f00061fa00000322b1ba3d40dc0741f23e040b30147448014f3463a318f4b246c5bf27128904004711023a2004a203f3015340546400072020d50fa23c35910c0000033d40db1f23383e03364793351080df06f1764352102e835729d00d15562c00309319d0002d617524c,
0x194a22b1ba3d40db07443a3d83001b20fe3151082d90bc20819e0fe1c00d42c258f1415c50020f458100064f00503b1a65d008a07504e01f5e41b023a2000b530116005464000700d3b20d526a4a224d03e3561b701a28110c0f00061fa21400000322b1ba3d40dc0741f23d830120f0030b615d2d60cd0b114f0b406308d02401b5be24a1000550d02e728216c62720f0fe1c00b530105464000700d3b20d526a0d42c258f5e41415c50020f458100064f00503b1a65d01604a224d03e3561d210c0f00061fa00000322b1ba3d40dc0741f23d830140b21400309334f2da0700009143d403e3d840640b40f42117e14f3151082d90bc49420814f5e40064a210c0008de22b1ba3d42260db0741f23380aa03e3d830140640b1f020f0be0410780551343022e72824940400472e92ea2db23a2004a210c0003d40db1f23380aa3d81f03361e82080780551343022e72820be0414940400472e90560262ea2db38343d3a423a2002b34a210c05302b0003d42260db0711f23380aa4703d83014070fe18f06f08c0be0410400470a12e835707662c0fc02401b09502d0325250e02d20420630b46775be24a0ea62d2ac14a00309904b3285bc2d847401f28103e3562080b00d42c258f5e44c90125c52f558100064f0051a65d01c01b023a2000b54a203f3011600546400070d526a23c35910c0f00061fa0fe24c00800d1550f400000322b1ba3d40dc0741f22283e01b71b76ad1b201f28104e1b023a2004a210c00091422b1ba3d40db0741f23380aa03e43a3e040640a3012080a104707116c6270003d44773380aa0a740a1f11b03151082d90bc0064941b019e4a210c00091422b1ba3d40db0741f23380aa03e3e040640a3011b61f01b70472e92ea0403462db23a2004a210c0003d40db1f23380aa3e01f03361e81b068e2d90bc0be04118307b07504e01f2815e40064860400470a123a20000091422b1ba0db0741f23380a703e40640a3011b61f033719e17e25d58b2d618c15a06a2ba51c0c518700339a00024c1000550782e72823241661590ca1ff33c0b70c717606f08c2e8357,
0x10b023c3590f00061fa00000322b1ba3d40dc0740fe00f0070ed05d0372d847401f28103e3565e40c104a0fe0060854465d000d11926900000322b1ba3d40db07430043a1b21b743d3a467400232803d01c0009142260db1bc0711f33001840a64704071b31b25285e80440a40665d80285822fa5e400657516d6294824834841e500004823c35900000322b1ba3d40db0741f330003f11010e04a0ed00f05d0375fa05e3e61a82121070854461fb0b134f0032bd09e0392e72821210492e83576773a512301f28107f0275be24a07662c4850c314309037407102023a2004a22d558f1415c558164f5d057503f0c039700263400505464000700d1190d526a64500023c35962948248348424c03b0b55e40f00061fa0b000000322b1ba3d40dc0743010f405302b09a0bb2d10285821e500003b23c35957516d62948248348400000322b0db0711f330103f0b50ed04a0fe0223875c50930f458100064f0051b201c03d0174b85e400f05d0375fa05e3e600701a28103135602f1b701d3550f00061fa1101a82121070854465d000d11926a00000322b1ba3d40dc0741f20b000f0ed04a2082b31f105602604c02343d30400e05d0370b01c05e40b50d42c20223875c50020f458100064f00502f1101a64a203f3011600546400070d523c35910c0f00061fa1a82121070854465d000d11926a00000322b1ba3d40dc0741f24071b703705d00f0070ed0c104a20f0854465d000d11926a1d201a2810f00061fa11000000322b1ba3d40dc0741f23011b210e11b1000761340550780be0413830d42c21a61600400470a11b262c00309904b23a2002e72820fc09502d0325251c008d02401b0630b467705602643d30401703d01c3280fe58f5e44c90125c500258100064f0050ea62d20f04a0ed00f00705d0a70370854465d026a5bc5be24a4a224d03e3561b710c0f00061fa24c00800d1190f400000322b1ba3d40dc0741f22281100761101dc09106e0008de36a1ba3d42261843372fe0391f040b1b200900107b0756ad1b201f0c308b0d31444ca4a74926494742815bc0453555e4000,
0x10a530103e4063371e81f040b1d25492d900094a1ba1bc1f40a53383013371e91b70be1090780392e730504507a08b09f0492e85dd03e07e0bf00907b08a04f01f24823a0292e93252ea2db2d92860012cb0fe4a20381a61603d91ca1105ea5c519b04447803547601c0640042e500202247258100064f00503b5d000c00605302b0174730b000000322b1ba3d41f23014071b503705d00f0070ed04a0d00392e730552d2835be02708d02401b1a821210708544626a0df0492e85dd03e07e0bf0090012cb07b08a04f01f24823a0200710042e500202247258100064f00500802a5d000c5d80060174730444780354760b000000322b1ba3d40a51b21f10fe1c60ab23c3d705c1970fd16c6272860011bd6991fa4a22d03d91ca1105e40042e500202247258100064f00503b5d000c5d80060174730444780354760b00fe00000322b1ba3d41f230103f19b2ec06a3d31ab0d20212eb00f00705d03719b1a821210708544600d11926a0ca3d01a735310b3d101f24823a0292e91c60ab23c3d705c1970fd2ea2db2d916001c06402b09a0bb2d12860011bd6991fa4a21101b543d3ce4b947533c3524ed4772d03d91ca0042e500202247258100064f00503b5d000c5d80060174730444780354760b000000322b1ba3d41f230103f1f00fe0300d81403e200f0070f41a82121075b022a21014833c3523371e34b947567909106e0fe2cb2e502247264f00500300219d05613508433d52417524c02158100000813307916c1f60e74ed4770381a63d91ca40336616030d39951c3d462d01747302643d3ce0854465d000d11926a00000322b3d40dd0da06f1f20a711024823a1b040301f22d00091422b3d40dd1bc07406f0aa0a71f103e40a0fe0305a20d81404881d75b028e22a11e19413815609106e00d11938b06b0000033d440840c41403e03928f40b0f405c18b0fe2840f00061fa00000322b1ba3d40dc0b043d30401767304b14a05832803d01c1b72d558f5e44c90125c558164f5d057562948248348403f0c039700263400505464000700d1190d526a1106451e25bc0f4000048,
0x129506a3d309605902343d3ce4a719a0215810000de1044a22860010046b12cb04802247200c5d800601747304447803547657522b3d91ca0b062948248348419b5d000000322b1ba3d40fe0ef17f00300209b0586a50b421016a0c733c3521350670d733d5241c40b91870be51c3d43162860011c502401b26a0330400410202111ad02923a24801f3292d10420275be28303204302d3281e20fe20f4a20381a61603d91ca1105e40046b12cb00800d1195d002247200c5d80060174730444780354760b010800000322b1ba3d41f219b2d916028600132700400c5d801747304447803547600094a22b1ba3d40dd1bc0741f20a51f03001b20fe23a0292e92ea2db24801f22d22a1a82860010fe00d11920f4a20381a61603d91ca1105ea5c51b519b2cb0042e500202247258100064f00503b5d000c5d80060174730444780354760b000000322b1ba3d41f23011083151082d900094a1ba1bc1f40aa3383013361e91a852f0be1090780391842e40602e73050450830731fb10e04a0ed00f00705d0370e021a12b0810c403e5dd2e82141a82121070854460b134f00306e0910760c31431c024c1c502401b26a0335be28303204302d00907b08a04f01f24823a0292e92ea2082860012cb2db1d200d11962c33d52451c3d41b520f4a20381a61603d91ca1105ea5c519b0042e500202247258100064f00503b5d000c5d80060174730444780354760b000000322b1ba3d41f230140b1e822a6231842ea2db4330a30be08c55609f0490001f20aa0a53381f03361e83344832140be1090780392e730504507a08b16009f0492e85dd03e07e0bf00022b0dd06f1f20a51f01e81b52081d262c33d52451c3d41b74862860012080ba00400c5d80060174730444780354760008de22b1ba3d40dd1bc0741f20a51f030103e4063370fe03204302d0046ae00c00603d01c0fe0174732835be02708d02401b26a0b000000322b1ba3d40a51f120f24823a0290a101f22d00091422b3d40dd1bc07406f0a503e33740a2082c945f43932f34f00309329d1c024c0ba0008de36a1ba3d447c4841f2,
0x16272d558f5e400618b05c2841415c500258100064f00503b5d04a21052d30fe23a2000b010811000000322b1ba0db1f23011d205302b2b30000db2260710aa0a73011f140719b0be10907805513404a0c12e728209f06f18f0370a700f18a0af03c02e0fe08544600d0162693021a80bc2d558f5e400618b05c2841415c500211058100064f00503b5d01eb2e83574a203f4d516023c3590b000000322b1ba0db1f23011f01081b54a714219b10804a0c10370a700f18a0af03c02e0fe08544600d0162691c00d42a41a62d90bc2d558f5e400618b05c2841415c500211058100064f0050ba5d04a203f4d548623c3590b01d200000322b1ba0db1f23011f03371eb00300219d00005602643d30401703d01c2d61834a203f4d548623c3590b011d0ef07600d0165d062c1c54390fc02401b2691c024c0ba11005a09502d0325255e40066ae00000322b1ba0db1f23011f03371b31d25dc4ed0e717510b14713200022b0db0710a73013374151830350940a600925469330633d06c0c80be18314611900148600094a22b1ba0db1bc2f60711f20a73383011f06c43371ea1e81b21b512d1120445e85280aa12f58000106a2ba51c0c517069600094a22b1ba0db1bc2f60711f40a733830133743c1ef1831832531cd00600091422b1ba0db0741f40a703e3383014063371eb19b1eb15e0001be1ba1bc1b25811190be1090780551342e728255609f06f18f30205602638343d3a405302b2e83574a20003d83e00db2260711f20aa0a43384703011f04071080090010eb0d31440453550f81111f403e35657760d4dd5ef59b4ca4a74926494742814153d63281e20085bc10804a0c10370a700f0af03c0854461c05e400618b05c28403f30116005464018a02e0fe0d526923c3590b002155100d0165d009a0bb2d100000322b1ba0db1f203f1100be1090780551342e728249409f06f18f30205602802604c02343d3a42e83572b34a205302b00022b3d83e00db2260711f20aa0a440540730110808d02401b0fa0275be24a69b1600000030db1f20a50b00fc08f27567700229a02401b26a,
0x122c3c01ac23f3182712890fa00922e29313a3c213224131a59c1cc1290000031ba44244a1bc06f30103f1b21b41851eb11d27a6771c40f71f70a45283580241100042e502247264f0054ce1b601b26a2af0b733c35200300219d05613508433d52417524c02158100003b13307916c1f60e74ed4770381a63d91ca40336600d0165d016030d2b200c2f451c3d462d01747302643d3ce0f00061fa1d200000322b1ba1f23010a718b28303208f05a5be0630b400022b0dd06f3010a75d033742011067304b14a05843d30401703d2d558f4c90125c558164f24b13901c03f0c03970026340050546400d52d132810804a0c10370a700f18a0af03c02e0fe08544600d0165d026947428104535503e3565e46451e25bc00618b05c2841100000481eb23c35900000322b1ba0db1d20111851fb10e1b821a0e052205817f0ef02401b07662c48514433109e17c0d004a0c10392e728207f0275be24a00343a0370a700f0af03c08544600d01609002023a2001210492e83574a22d558f1415c558164f5d057503f0c039700263400505464018a02e0fe0d526964524c0b55e400618b05c28400003b23c3596294824834841eb00000322b1ba0db3011100b46772b306308d5be24a16c6272d521262c1c03830d42c258f4c90125c500211058100064f0051a64a203f3011600546400d523c35943d30401703d01c0b020f4a73281e20085bc0fc02401b09502d10804a0c10370a700f18a0af03c02e0fe08544600d0165d026947428104535503e3561d20325255e400618b05c28400000322b1ba0db1f21eb0761eb0008de36a1ba3d83e00db2261f20a71842fe1e82c81f021201e01200b3e348b3130009141bc2f63001b317d2fe2c920f0be1090780551342e728253409f06f18f2e83570003d83e00db1f20a71e81f03351eb0090010eb0f81111f408b0d31444ca4a74925bc34100094a22b1ba3d83e00e044544d0740713001b210800319d2d61832bd24c1000550d004a0c12e728217606f0df0370a700f18a0af03c02e08544602a2e835767719b1c00b406308d02401b2695be24a16c,
0x10224720381a65564a50003ce22b1ba3d83e00dd06f1f20a53381f03361b41b222c1646311c40b918751c3d40b61350670d70be2625f429e0fe26967724b33d52400311d0ef07600d01662c1c50fc02401b26a26c1c024c22a0b40335be28303204302d00900125222c2081b72cb1ab0042e500202247258100064f0050ba00c2f44a20381a65d04863d91ca0f00061fa1d218b00000322b1ba1f23011f03372732041df1f709c1515283581640b61350670c833d5240001860dd0a518433717c03b1ed26901100024c6791751980d14ed4770021b91df1f709c12f52835814c17e1c40b917051c3d40009140dd0a503e33717c03b40b1ef2620be6971cd25448600094a1f23010a53381f03371e81b92520200410be25369448623a24801f04f08a00094a22b0dd06f1f23010a53381f03371e81b722c0eb07a0453052e706013404a0c10090010f807e03e5dd2e85580370a700f18a0af03c02e0fe08544600d01626a23e2081a82cb1ab22c1c04a20381a61603d91ca18b22a01c06402b0174730042e50020224720f058100064f00503b5d000c2f40061d21fa00000322b1ba1f23011f040724b1842ea6232db5300be1cd2540090010f807e03e5dd2e82142082d955600094a22b1ba0dd1bc06f1f20aa0a53381f01b233633423e2a231c24c03000523205e3e60070854460fa41c5a059f34400300200800d0165d02170bb00000303e40717c22d28303208f05a0042e502247258164f00500c2f45be0330b417f0ef02401b05860b00034400300227623207662c42c0561da05e3e618a02e0fe08544600d0165d026a02b24c0ba0f00061fa1d200000322b1ba2263010a51f003e40733722c0046b100c2f469c0014005a65e12cb00800d0165d00224720f00131fa1d200000322b1ba0aa0a53391ab0090011cd2530be04104002023a24801f2ec0ca3d006a3d31ab0d20215811eb1a735310b3d12081a81600a81c60ab23c3d705c1970fd4a22d05d03d91ca02247218b01c06402b09a0bb2d10174730f00046b11bd69900003b00c2f40061d21fa00000322b1ba1f23011f003f22a,
0x102247203547606a3d30444781330793d91ca4a718b16c6271051fe2d30fe22a5d00046b128840316027300c2f40f00061fa1d200000322b1ba1f20a728e27a6771c40f751c3d41f70a452835811d0b406308d5be28303208f0fc02401b26a0046b100c2f40030215815d01330793d91ca00219d00005602643d3ce13508433d5241750e74ed4771e20ba19922a5754030f00061fa1d21051fe2d30fe62462562662700000322b1ba1f10a73372ff18b07662c1c502401b03320f4a732820804a0c10370a700f18a0af03c02e0fe08544626a0420275be28303204302d25218b0046b14a20381a61603d91ca22c62d30d2b200c2f401747343d3ce51c3d41c01e22cb00800d0165d00224720f00061fa1d222a00000322b1ba1f21f02730be1090392e730504508314408c16009f0492e85dd03e0c41f400022b3d83e00dd06f1f21f00a51e82ff2086af1cd25323e02023a24801f04f24b0012082d955600094a22b1ba0dd1bc06f1f21f03380a51b225200907b08a0001be1ba1bc1b21b458524b0be0411600400001f21f01e81ea5bb23e3661600260008de36c0da22c43c4724841f21f00a722c4a21ab0381a63d91ca36600d0165d016030d2b200c2f451c3d462d0f30174730f00131fa1d200000322b1ba1f21f033918b0090012cb0eb07a0453052e70390d004a0c10f80bf07e03e5dd2e80490df0370a700f18a0af03c02e0fe08544602a02d0430322835be02708d02401b26a23e4a20381a61603d91ca18b0042e50020224720f058100064f00503b5d000c2f40061d21fa00000322b1ba1f230122a52f0be1090780391842ea2e40602e73050450830731fb10e1850111b812b21a04b09924b00311c0e007662c1f41c024c22a0810c403e5dd2e82141c502401b0335be28303204302d22c04a0c10370a700f18a0af03c02e0fe08544600d01626a2080042e500258100064f00500c2f42db1a82cb03b0224721ab4a20381a65d01603d91ca0f00061fa1d218b27300000322b1ba1f23011f023e0eb07a0453052e70601340090010f807e03e5dd2e855823e0062cb00800d155,
0x114a1ab05a0950c602401b26a03252509002023a20009e0392e72821210492e83574a20bb4a104a1175d014f0b55861101946064cc0650690680060fe00000322b0aa0c15a711344600f5950ed0c10003ce28e66111739700263400564524c00000801455902e03c17b13e03705d19f0541170d52972ef3e81d70000031bb0db03e28f14f1fb10e6a20b114f02e0af00f0072dc44b2560a703718b13f0f50854465d00fa00309322d2bd00024c00800d3b200000303e42140b40f41717c3d81ab01100024c1851fb10e1b821a0e05ca00300243a52200091403e40b40f41717c2c03d83e018b5360044cc00c0060fe4465d008657562948248348419400000322b0aa07011011d27a6771c40f751c3d41f70a452835811060606506906808d02401b26a00300219d05602643d3ce13508433d5241750e74ed47724c0215810000080141330794a224e16c6273eb2c35360044cc00c0060fe4460381a65d03d91ca08618b16000000322b1f21943011600546400070140d526a03f23c3594a20b05860bb5680fe00000322b1f207118b4b30044cc0fe4465d00db2b200c00600000322b0dc07008600f0070af03c02e08607504e06e0d801f2810c104a1150d307311b23303000526719316443c31c0ef6771d911d05a0950c602401b03252500319419d0001180a22fa52e24c00818a4f76064cc0650690680130453555860854465d00140fe26a00000322b0a73390710bb0bb2d109a00000340603f18a0fc08f27567729a02401b26a29503547606a3d304447809605902343d3ce2cb4a719a0042e500202247264f00500c2f40215810000480de1044a21ab57522b3d91ca0f00061fa1d262948248348418b5d000000322b1ba0fe0090010eb07a0453052e70390d004a0c10f80bf07e03e5dd2e80490df0370a700f18a0af03c02e0fe08544602d0430322835be02708d02401b26a4a20381a61603d91ca28e0046b12cb00802a2735d00224720f000c2f40061d21fa00000322b1ba1f218b5be0630b467705602643d3ce0020215810003281e208d02401b26a28303204302d29500802a,
0x11dd00c00094a1ba74d73573974b59d07036f0af00922e37c0e603a3642df3e02a13df1cb2370af06308d07600d0165d00fe0280fc02401b0fa0000031ba2260a747747b48348d36a59d18442157e2c86fa0706e16c96df6c52f83390ff24b22e02d04303a0bf07e06d06f0df03705d04f03604707102e03c1175d004a0ff5bc1452b500400c0130000031ba0a747747b48359d0706e16c93391f17150740af0df0370a700f0070af02e0710476a00132dc44b2560854465d002a0fa06f06d07e0f86af0eb07a21c69c22e0520550d003a0000031ba0a747747b48359d0706c93391f17151bc06f7173d80ff0090010132cb0082021bc1d11d051e1771c502401b0fa01c06400402c0980ff5d021b0000031ba57e0706df6c533943c3350fe16c62711352600b0fe14d04c02305602643d30400e67762a47400300202f09b0580bb01a01d3550313560185250c14a25e900d0165d05202fd1d204d2811c00000031ba0aa1f20a40db07113e34603705d2db02e03c11704a1340551105562e728230205602643d30400e67700202f0bb5e900d0165d052001a01d3550313560185252fd0b504d2811c00000030aa1f20a70db1e83381ec1f01130be1090780001f41f21e81ec1f05bf1100ae6a44f162a47405630633d0840465d842744d2c64ca23639e1032ba51c0f70925801cf12d1120660a45285e80820e41ec0050ef02401b0fa17f32b2f367108625a4a701c03d02802643d30400e6775bc1690f647c00101306200300202f09b0580bb5e900d0165d052001a01d3550313560185252fd1d204d2811c00000031ba1f41f20a70db0711e83390fe16805302b30400e6770020bb01a28101d3550313560185254370b500b08603b0000030a70db03e2290713010c15fa05e16502e03c03705d1175d004a1ab11e09322d00000303e40b40f41742117c0bb69866566666865201a28101852501d3550009140a70db03e22907130133908603f0c03970026340050546400070140d526a64524c16d00004823c3595860fe0861ca3d922b5d01940c100000322b0b557a1a413723c35920304b,
0x15be2830180000a70dd2295d006f3393014200fe1121cf58e2a63584372f10012cb38400b00800d0165d00793d91ca0b50000031ba0a70dd07105d0300053693683671cb0093650fe23a2e72e83575be5d20ef02401b0fa17f00309b05813912c15e07d0284c400e6770024370af35920028224a47c00100b05d1604a213e06202f0bb5e900d0165d052001a01d3550313560185252fd1d204d2811c00000031ba0aa1f20a40db0a704703632907102e03c11704a0d00550520370fe2e83575d20ef17f00309b05802643d30400e6770020bb5e900d0165d001a01d3550313560185250fc08f02d04303a06308d02401b0fa5be2e70a74370af35928224a47c0015205bc00400c00b02f2fd1d204d2811c023a2000000031ba1f41f20a70db07007405d01e4d926b5705bc08b07a2e00834a74bb00b00091403e2c830007406f2fe1b24450371f40c406d0765d218f06f08c0be66c3830d410f0744c60010131a643d30400e67769b4d00050624882e83570ef02401b0fa17f0580bb01d35501852500300243a03705d11704a10901a03135624c02f2fd04d2815e900d0165d05201d21c00000031ba1f41f20a70db3391bc06f1f00a74d00050623e200f0072dc44b2560a70372120854461103830d410f0744c60010131a65d043d30400e67769b0551340765d91130ef02401b0fa17f00300209b0580bb01a01d3550313560185252fd04d28124c0085e900d3b25201d21c02e72820000031ba1f41f20a70db3391bc06f1f03d81094f162a47443030633d06c0c842744d2c607c1a94d00050620ef17f0be1090780550520831442e728204206303a08f0fc02401b0fa5be24a00300200809b0580bb5e90e952001a01d3550313560185252fd0b504d2811c00000031f41f20a70db3391bc06f1f03d82ff11307600d0165d01c51770fc02401b0fa08f0000031ba22636a1842c833906f1f04570ff4e85c500258164f0055d00ff47c00101324c69900003b23814326c2de02b0000031ba2260a742347747b48348d36a40b40f4214072c86fa0703393010fe69c22e1793a833f5bc004169,
0x10430ff5d200400c08d02401b0fa02703a0335be2830181090ae3d30824780033b905147219d0000340251e202f5bc01318a47600e4732bc0b50a03d10000031ba2260a50da0dd33907030007416501e01226b5705bc08b07a2e008300094a3000742f606f2fe1b24451410be0d11980e31fc4ae0d70c806704621d3fa0090013644df3e04de3df42a1cb20d14200400c08f05a00094a1ba1f41f20a540640840c41047c4144804201e81f03394570703010ed20a10e11b0be31e04a0ed2284461850cd01d3052e70391100421414a702c4e800158f4c901201316516008d02401b0fa0275be2830181090ae3d308247800300219d00e4730344760253d124c02158100000800d0160514722bc0db3211c00b56464a55d00b013e0000031ba0aa1f233907117701e1d52cb02f58f4c90120514724460a701323610306609c1515283584261c718e2b813c4b947520e0a20460670c833d5240003ce1ba0aa1f20a50dd2293390712f63001ed1410765d21c514433110e04a0ed22800d0164461850cd11b01d3052e70391100420a733d5245283581461421190010132cb58f14102d09505a03a03308d02401b0fa0275be2830181090ae3d308247800300219d00e4730344760253d124c02158100003b0514722bc0db3211c00b56464a55d00b00000031ba1f41f20a53390713011655d806609c1510460670c800094a1ba0a547c48833907143c1ed0a75be0630b416c1f60e71134ce1b601b2af0b73cb33c3524b947538343d3ce3763d91ca4ed4774a22830181090ae3d308247800300219d00e4730344760253d124c0215810000080514722bc1c00db1ba0b530116005464000700d0165d00d50fa0a70000031ba0aa1f20a413e29504608433d5240920f751c3d40660a452835802d0434a70fc02401b0fa08f03a0635be2830180fe00402c4e80010514723840793d91ca0b500c01305d1090ae3d308247800300219d0000344760253d124c02f18a00e4735d00000031ba0a70dd2295d033911302401b0fa27a11e3bb18a05809b11d00000340641041841c03942110906303a08f05a,
0x11e500004823c3590ff1130000031ba0aa0710db17b12d11206609c1d45285e80820e41ec00900101315f13b1360920b916151c2ba0ae6a40051a907c0009141ba1f33390a50710db2291bc2c003b2c81b24101652950460840920f70660a402d0434a70fc08f27502401b0fa1091610c551c3d41d40aa52835800300219d05902343d3ce12e06c33d5240f90b84ed47724c02158100000402c4e80010de1043840793d91ca0db2fc0b500c00b04817716557562948248348413e05d0ff17b5d00000031ba0aa0a711319d0253d124c0030215810005d005147200202f10900e4730344760ae3d308247807f1130db14e13e5756294824834840ff0000031ba0aa0a722917b07f1091610c551c3d41d40aa52835800300219d05902343d3ce12e06c33d5240f90b84ed47724c02158100003b38d5be28308802401b0fa00402c4e80010de1041d83840793d91ca0db2fc13e0b500c0130000031f33390a70703012271773f402401b0fa2b01f027e27f0002a513d5d11c34793216110483cf0c015b1520db2bc0b513e0000030aa1f30a722822605d0db0f405d0000031ba3390a70da07116543d30400e0230596770020480bb5e900d01652001a01d0313560185256a617c4465d00b516335517204d2810000031f30a70db13e5bc0132791b312321f2a514e2930f61454711522fc0b50000033390a70710e10f42953aa3d402d0434a70fc02401b0fa05a08f33f2830181090ae3d308247800300219d00e4730344760253d124c02158100000402c4e80010514722bc17822400c5d81683ce2a635833e5240db3211c06464a50b013e4370b500b00800d0160f45d00000031ba0aa1f20ff0300053123693683671cb0623280090013651bc1d11d00e61650ed0131600503d007235333d5244ed47704208d02401b0fa02703a0335be2830181090ae3d308247800300219d00e4730344760253d124c02158100000800d0160514722bc0db3211c00b56464a55d00b013e1770000031ba0aa1f23390f40f40503d007235332202e03c1175d004a10e11b01d3052e70600521414a70fc08f02d,
0x117b4a211318a1ab1c00854461d80610fa0000031ba0aa0712271b21171d803c02e44106123a02009006e0d804a0ad3052e703909e11b2330db2fc0000031f30a50da2270392c714b01100014b2400f91980e319613a1b91df1d409c0661121cf14c17e1610b909213615f0090010130d60a609404606712e1b213f0f53280009141ba1f33390a507147c4804844883001841bc07440617c03b19400900101368b65119436b2871640000b63280009141ba1f33390a50714844883001841bc07417c03b2c04101b22dd2781610b909243e07d1ec0050e41d409c0665d800b04606712e19451c3d456706201c03d02805b05943d3ce0ef17f33d52452835800300200806109b05822d1283d91ca18f49457562948248348407f0275be28308802401b0fa0db2fc17b4a21131c00000031ba0aa0712274071ab12d11206609c1d40e41ec00900101315f13b1360920b91616a40051a907c0009141ba1f33390a50714844881bc2c003b1b22c84101941e25bc00b0084c761a0111ea4180612912902c91e02d10000031ba22747042130003f12803c02e44123a02009006e0d800f1313263af1bf1ef2305095a303000526719316443c31c0ef6771d911d07f0275be28308802401b00300219d0001284ed47724c03b18a34d43d3ce0c722f23b33c35245c0070c840418b33d5240db2fc0854461d80610fa0000031f41f33390a50710da22730118f0460a211806712e0001f33390a507147c30141118b0e31471321980f90001f33390a50714803014151281450f62935bc00b0f25d05b75396463a63c80481712802a518935413d5d11743d21305de1c15df1c26153211520db2bc0b55756294824834840000030aa1f30a60710da2282260c311703c02e0c307524b03602904a1440d30eb0090d60a60940464bf1650621b25bc4ff00100b5200a80ab34d43d30400e6a61d216335517204d2811280ac5c558164f00567705206057562948248348407600d0165e34850ef17f00300209b0580bb09002023a20009e0392e72821210492e835707f17c4465d008d02401b0fa0275be24a4a224c,
0x13052e706005207a0eb0090015bc0d60a602d04303a0335be28308802401b0fa00400c00b0485756294824834840db67200d0165d00f20ff4a211313117b0000031ba0aa07458a1b800900101313a3c21320e31980f919d12d1c818d06609c1d41df20413b18118c0920b916117e25d1640000b60009141ba1f33390a54804844881843011bc06f1b240617c03b4101280ad04a11703c02e08758504f24b0b527714a3052e706005207a0eb0090010bc0d60a619511804606712e12851c3d45283581da05e3e60070854460622a12df0ef17f00300209b05822d1ab07f0275be28308802401b0fa33d52401c06402b02805b05943d3ce00400c00b03b5756294824834840db67200d0165d00f20ff4a211313117b0000031ba0aa3010744071b212d1c818d06609c1d40e41ec0090010bc15f18118c4f00130920b91616a40051a907c0009141ba1f33390a54844883012fe07406f1b22c02fa2fc03b2c84101284f00fc08f26d2e30fd5e90920b916151c3d42f93775002291eb18e2b81d323f3182712890e31980f924131a3b42c75bc12802d04303a3ac02155100d0165d033c3524b94754ed4775756294824834840044c73d91ca00c00b0110000482912902c91e007f0275be28308802401b0fa0db2fc19413117b4a21130ff2d10000031ba0aa03f1ab4532bc0db1880b50ac5c500219458100064f0050485d00000031f30a60a50700da2260f20744c65bc0015cf00d0163cd0040f20db2bc5a80215815d06990000b500c00b0480000031f30a60700da22603f1944ff0015201d217c4465d00a80ab23c35947b00b0484a21135756294824834840ff1310000031ba0aa0db17b0215810005d00514724530db2b90484a20c311317b1b20ff0000031ba0aa07113103c02e44123a02009006e14000f1313263af1bf1ef4594212305083ef0c722f45c00740209e46850641d0112be03014b43c31c0ef1d911d00319433d5244ed47751c3d452835818f49457562948248348424c2cb58f4c90125c558100064f0051690f647c00100b00829c67709307f0275be28308802401b0db2fc,
0x13d124c00800d01603c2bc0db3211c00b56464a55d00b004a0000031f207105400400c09505a0c602403a0fe16c1f60e70b40634ce1b601b2af0b75be2830183cb33c3524b947538343d3ce3763d91ca4ed4774bb00b4cc0ff1090ae3d308247800300219d00000e4730344760253d12bc1c00db1ba0b53011600546400070d50fa1314a212824c00800d0165d003c0000031f20a404a2782dd4d00050620ef02401b17f28530d4745002290fa11016004c02343d30400e6770d00550524373a807a11504a1175d014f00400c0c14bb00b4cc0ff1282e728200300202f09b0580bb03c01a01d3550313560185252fd0b504d2811c00000031f20a70db1311ba3011600546400070d50fa0db2bc5a80080215515205e900d0165d00b51c00000031f203f03c1886720b50d42a40de2224690db35923c03f0c039700263400505464000700d0160d50fa64524c16d0000481ca3d922b5d003c0000030ab12835923c03f0db1ba0b530105464000700d0160d50fa1ca3d90381a65d01600000030ab1f203c0300053123693683671cb06232824c1ab00900100b0483651281bc1d11d00e603a0335be28308802401b0fa0db67200d0165d00f213117b4a21135756294824834840ff14b0000031ba0aa02e5854e31581195713295bc1ab0b530d3d443d3ce53544108702e03c11704a0ad3052e70600521411284a70fc08f03a0335be28308802401b0fa00400c00b0482941b85756294824834840db67200d0165d00f20ff4a211313117b0000031ba0aa07414b00900100b03b37c1bc1d11d00e603a0335756294824834841cb23726c07f0275be28308802401b0fa0db67200d0165d00f213117b4a21130ff1d20000031ba0aa30112826719316400003000514b43c31c0ef1d911d0031284ed47751c3d452835824c0bc2946771b200207f0275be28308802401b0fa1ab1bf57562948248348433d5240db67200d0165d00f20ff4a211317b00400c00b03b1311b80000031ba0aa3010741d204619511806712e0001f33390a547c30106f58b4111bf11703c02e44123a02903604f24b04a0ad,
0x11f20713390a70e102429b2d43cd00007194a0e107422b01b6a61c001b03b00835b16335517204d28102f0240001f207103f3390a70db02e01c03d02858246b4742814a70066b10140000713390a70db3008df1bc22b01b0ea4433591c614505c01b1222845bc00b21d0942fa5206990001c00001f207103f3390a70db9140245285e80440a40665c801325960b25c2ae1180a209a02b0530285822fa52069900003b00022607103f3390a70db30101b2830880f20db3453a62470f31580dc05e3e600708544600d0165d024a5be03303a0430c602401b0fa0044cc02e00c00b0480b05756294824834840c14a212804a00000303c00e6770022750430c629a03c00400c02401b0fa4730db2b913e05d1775756294824834840b04bb00b0480c14cc1131280000030a704a2830881945be03303a0430c602401b0fa4a20db35923c1e50001040de27c3cd5cf02155110f0740a50a81970fd4bb0044cc02e00c00b0480b05751286294824834841a45e900d0165d00c100000303f03c0db1880b50ac5c500258100064f0055d045304a0c318f4944a14a205403c4bb00b0484cc02e1280c10000030710b043d30400e6a617c4465d00b516335517204d28134d4a14bb00b4cc02e6770020480bb04a09002023a20009e0392e72821210492e835707f0275be24a4a21280540c10000030710db03c09505a4bb00b4cc0c627502401b0fa1091610c551c3d41d40aa52835800300219d00005903c12e06c33d5240f90b84ed4770db0f44a111312813e24c0480c104a0000030710a705418f4944a14a20c335923c1e500003c05918a5a80215515e900d0165d04bb00b0480c14cc02e12800000307103f04a0f44a11131280db13e0c13ce43d0230000030715b70a703c03a0335be43733f0430c602401b0fa0044cc0ff12800c00b0542830181090ae3d308247800300219d00000e4730344760253d124c00800d01603c2bc0db3211c00b56464a55d00b004a0000031f20c103303a09505a4bb0134cc0c602401b0fa4a10ff1285be2830181090ae3d308247800300219d00000e473034476025,
0x106a2ba51c0f72e651b05708e26e0104464e00793d93ad0220e50d202155101503c30219b05602602e04c02343d3a405302b1c00325250001f20aa07103f0db0a722b3018de40704a05d0010063423f000a22516f3403e60453550325251bd2ff0fd5e905c28407504e1924e125900000809a04a01f2814a102e1e03781b158a0075a70101cc01503c0001f20aa07103f0db0a722b3018de1850880090010061bd2ff0fd5e905c2844f715f12d1120445e85280a42391ce13b13606a2ba51c0f72e651b05708e37221830219b05602602e04c02343d3a405302b1c002d09505a1e03781b158a0075a70101cc01503c0325250001f20aa07103f0db0a722b3018de18540704a12960b00002f19c09a00e4735510210514722bc1c00bb0130c30c108804a0001f20aa07103f3390d54701450f64d516002a1522c00f047c0140080011e111e0b50130db0001f20713390a50da0a60dc0c302155100d1261620514722bc1c00bb0130db0240001f207103f3390da0a70c15d801747304447803547658600007194a0da0dd22b0bb01b15c0b05793203ff3003a63450001f207194a0a59140a60e10b51025b600a6141a53cd64b02a0be1a01881605943212fc0001f20a60e11ea1ec1ee22a0b043d30401752005b02803d09705d00105206003a07504e1924e11ea41803602923a2001e037805e08d0275a709a0541c00ea0084431c60ab1225e92845bc01364730d4742810335be24a52507708e0572bb10c0d00392e72820df0492e83570101025b600a1a313723c35901502a03c69b14d0001f207103f3390a50db0882a01d95b02210113ed28d28c20300003f8de3eb28a54b18405e0732f755e01128d28c2030582b00d308b00907b08a02d09505a00007103f1be3d94454571861bc30154b5851ba42005d05b02843d3a405302b0002260713390a50db3015b74070542bc1c05a80080215515e900d1261624033cb48733c3524b947538343d3ce3763d91ca4ed4770db02402e4a20001f20aa07103f3390a404a6141a53cd32102a3014d516015b1522fc01b0132791b312321f2a514e000,
0x10440a40660000db22b0a73394530bd0b01be1a11a21880db2bc02f0bb4a21e912600d4d549402a0881c00d501b0bd0001f20aa07103f0c15d81683ce2a635833e5240db0b543701b00b5680001f20713380da0a60a59140bb0db32153943700b2bc5a80080215515e900022603f3380da22a8de0880880060000710da22b01b15c01b0db0bb0000710da94a22b0881c65e902a0ab23c35916c6270d569b08805d1c04940001f20aa07103f0db0bd02f2fd04d28100069952000022603f0db22a05d1104940400470a11924e110100d00009a05602623a2000551002f728f3280ba12930202a20204c02343d30401703d01c46b4742810bd4a76b102e00605d4a10d52e72824a20001f20aa07103f0db0a422b0880104464220e50223ad3d90791330215510155910d90a203530633d0841352ae25c1db1030445e85280a41f745d4a301e01239d14710b5dc4ed0e71752413194261c766205c4b91e333723f3734231590ca1ff33c1482102ab25a60b0001e209a0880ea00862d1225e92844a76b102e00656803c0001f207103f3380db0a722b3008de0bd1870c551c2ba06a15a1f551b05708e0be12f2d955615110a0aa5285e80441031db1ce0fb0533a443d0260561c00104464220e50223ad3d90791330215510ea62d1225e928401503c4ca4a74926494742816b132804b2181e200802e0064f70001f207103f3380db0a722b3008de4070885bc36500094a3001bd02e3021a80064a11bd2ff0fd69905c2844942d62ae25c60b00003b12909a04a0d54a202a20202e0001f20aa07103f0db0a422b30105d30205602604c02343d3a405302b1c00001f20aa0713380db0a73011f033440704a1f60e70bd0064a11bd2ff0fd5e90d533c1ff0ca1591662ab25a3763d93ad0220e50d20215514ed5dc10b1471322413194b966205c2841c71ac23f3732d62ae25c60b00000808809a04a4a20001f20aa07103f0db0a422b3018de02e1e02910110000080883f32f918c15a4a445d18d10304b21805a09502d0090010061bd2ff0fd5e905c2844f71cf12d1120445e85280a42391ce13b136,
0x111319316400024c43c03b00022607103e0db22b0a71ba8de3011f017c41041c3d02fe0392c018209d09d00f00706b1254cb5a70f436e2ed01010900a0c312603c0008de3d03da1134ee16f1902c63b327400014e3d03da3e700910905708e51b01050203c0008de3d03e20080ff0111b92421ec14c2f832c0300001862ca18417c41c0392c01822c22c44182c80f23f016f19023d1340551102e72820100150f400a26e0262c13100112be0300053931ae0843022d62fa42043c3754565a44572e13c10030020f200024c03b0c118d1030445e85280aa12f18c15a06a2ba51c0c51700be0d704c0234940c806c33d30603503c0001f20aa0710db22b0a78de3011f047258a42117c4470cf4ee0cf2ed05708e59a00014e3da3d014a14c0050f401125d1b91df14c17e00018618417c41c41803b0f20c30891aa1ec0051a907c0620e400300209b0580e703b18d1031180a205a09502d0090010064f71cf12d1120f20a60940f40c104c02326e02604a0d50325250001f20aa0710db22b0a78de3011f04721bc4070fa2041df1640b600321921760b00024c00003e91440741c41017c0e71ec0053931ae08450d2dd2780620e400300245625c0e703b18d10318c15a2e13c12940090010064f71cf12d1120f213b13606a2ba51c0c51700be0d75340c806c33d3060350001f207103e0db22b0a78de3011f01e81bc4073353d04470f401125d1b91df14c17e00334721760b00024c00003e91440741c41817c0e707c0890c32390a46a505a09502d0325251661590ca1ff33c0b70c70030025fb4a30e74f103b62d05642c0a203530633d06c0d718c15a06a2ba51c0c518739f2b42960090014f71cd25368f0bd0060be12f5341510aa5285e80440001f207103e0db22b0a78de3011f01e81bc4073353d04530f225d17e1640b600334721760b00024c00003e91440741041817c0e732e60063d0053971e164524c00000003e9144073d04220e50c35c82050941ed1120145d80130285820bd2fa0000710db22b0a73390d559a00a22525519021501001559103c0003d03da3e68de0c35285e8,
0x10730cd0b10f811108117d12b01100024c12a15604e07524b0fa00007103e44144544d1be1ba9143011bc4100391b217c1821232fe0730d308b0811110bf00007103e44544d91430141017c1821b50fa2a231c24c0fa00003e91441003941841c17c2c81172042421aa16400024c1930890fa03b18d1036773471d911d05a09502d1190011461425d80060445e85280aa10a0f403530633d06c0c911303252500007103e0db22b0a71ba8de3011f11bc4064100394183d00f22671931640f200000524c43c31c00003e91441003941841c17c2c02c80fa2ba51c0f71c406a15a18c0000710db22b0a730133741909d12d1120445e85280aa12f58000106a2ba51c0c51706953021b520d0530be0d72d90bc07d0064a101c03d0d54940c806c33d3060350fa09d0001f20aa0710db22b0a78de3011f010912f0aa5285e80445d80be1cd2d925414d0090015bc00607d5680d50d60a609401c03d0001f20710db22b0a71f043c4460fa03008929f32d0e41a907c13f0f50002ca4063db41041c03b0cf33d3060350a21180841ae3022d60d50001f20aa0710db22b0a73011f01e83db4110c30be49048f48e36c0d54940061090001f20aa0710db22b0a78de3011f043d09d3021f72390f40a45285e804410318d09d1c00a20cf29467700203b0c10c36b112c05a09502d1190010064a10d51461420fa03252504c02343d3040170001f20aa0710db22b0a78de3011f043d1bc10909f06f17617d12b2e83571104940551000cd0b13c519e4a100309319d0002d618324c03b0c13020d526e02604c0232e72820001f20aa0710db22b0a78de3011f04720744061b64213d10c32041df16400024c03b0b60030c36773bb1180d911300022607103e0db22b0a71ba8de3011f04064216ce41c3d009d2421aa0f431c03b20409d1d911d00022607103e0db22b0a71ba8de3011f042117c41041c3d02fe0390c359a00a2252551902150c30008de3d03e60f40102f01ce03c0008de3d03e60080c34ee16f1902292a90ff2e60f751c2ba06a15a18c0f226707662c59a00a3102c10111b92421ec005089,
0x100309904b1dc1b01f910723a20006f0df2132272b10da1c907702343d30401708d0630b46772b31c003d01c0025be24a20f32824c0080c112547428103e3564a76b102e00606b4a114b2e835716c6270d513e0001f20aa0710db22b0a78de14d4ca49202e3410060000710e022b44d3000742f62fe1b212530633d06c0c90350a20d91131250000710db22b0a78de1f12ff14b3040170530fb43d0230770000710db22b0a71f12ff3d11251ec0054f31393096b14a10351a907c03430633d0841ae1130e40825e85280a42390f426e3020d504c0230ea62d05609904b02643d30401703d01c00300212506232824c0080c110902e00606b0001f20aa0710db22b0a78de1f013e0be12f0aa5285e80441031db0f40d714d0c806c33d3060350a20d91130c219104b05602643d30401703d01c20f3096b15680d51090300050f209d0fa0420630b45be24a0ea00862d01809b05852502e0060001f20710db22b0a78de3001f017d2c003912509f06f17611c2682e835711048605510011b2662e72820001f20db0a71f01e80393372c30fa00900113a19610b5dc4ed0b80d112d1120445e85280aa12f13b13606a2ba51c0c51700be0d72d90065680d514d0c80fa0001f20710db22b0a71bc1f01b21090be57e1cd57d25414d0090010065680d50d60a609403530633d06c0001f20710db22b0a71bc1f01b25c10fa1104860400470a106e0d823a20005510011b2332e72820001f20db0a71f01e80393372c70f22d214020b0001f20db0a71f01e80393372c509d07359904e07524b0d30eb0090d60a609403530633d06c0c913112806201017a0572b10da0c219104b12303e3560fa01f28100101503c01c03d01730443d0230770f24a128849400600300219d00019b1c02d618324c03b0c109d16c6270d51090453550001f20aa0710db22b0a78de30106b00f06b1254cb3a700701012603c5a70008de0082903da13103000500867c67b3e22b10da0008de18417d2c02c800529112808b0d30730cd18524b07504e67900007103e4414451be1ba03c3011bc4140391b21830fa6af0eb0d3,
0x10026340051a331b05c28402023a2000275be24a13723c35902a06203b0bc0770f20002260aa07103e0db22b0a51f13d13010c306e0d853e00503b0c303e35604e07524b0010062050a60940460670c91311280c219104b0540770101025b600a1a313723c35901502a03c55716c6270b409b0580335be24a01f2810002260aa0710db22b0a51f118443a1bc3d130117d2c01b20390fa16c62705605b43d30401703d01c05467700203b05a09502d0325250002260aa07103e0db22b0a51f15b730117d1b30bc09c0665720075a70101025b600a01503c0670460a21180b61645285e804410318d0e41ec43c31c0c213f0f500312301f28104535503e3564f83970026340051a364524c00005c2840200275be24a13723c35902a0bc07d00601c09703d55716c62709d02923a2000602e72820a32e835703b02b05306b0000aa07103e0db22b0a51f13d130117c0f20fa0f20c310900103b00007103e94a44144544d0a51f143a1bc30117c1b21ba33947c03912308b0d30730cd18524b07504e15613812300003e44144544d1be1ba9143011bc07117c1b20394101090670460a21180c93934570000710a51f130133947c0392c94110fa42045712303000543c2a231c24c00007103e44144544d1be9141bc30117c1b21ba0392c42c80f22f614020b00007194a44144d43a1bc3011b21ba0392c50c36a25ca0a113f0c20f50030932bd00024c10017600003e6ff70370b9143d117c40633709d6a25ca0a102923a20013f0c20f50560030022bd00024c00802a1000602e72821760a32e835716c62702805b07743d3040170000aa03e0db22b0a51f13d117c43d06b0300050e80f209d0fa00309309904b0560260620c13280ba3020d520204c02343d30401703d01c12910902e00606b02a14d0001f20aa0710db22b0a704a0300050f209d0030b61640000c312600d30204c02343d30401703d01c43c2a231c0e812967704a0d520205a09502d1090bc4ff0016b300203b05c28400602a14d0325250c10001f20aa0710db22b0a730106b4082a41de6b40006515bd4e450525a432458319,
0x11f00a730017d03b2f61b20743393342fe8de13216b01e01223420e0a24f34bb02e00b00007191430017d03b2f60742fe2c94460860661031db0f40765d24e910253a3110da00d0101015ae03c0a45285e80820e41ec00502f0860002260710db2291841f00a71bc17d2c003b1b21ba3397172c23d003b23d3f000a0da16e13405511052600b62a4740c32e72820101015ae24c03b00309b05811320226e30205602604c02343d30400e67700202f0185250c10bc2fd0fa04d2811c04a269b55603c0001f20aa0710db1f033812343716802800022a94a7306fa43d04a6af16b6864ca20d57024b00136a0116510fb05309707d03d02802643d30400e0f50c208632802e0133070c36670030022bd00024c02f0c101d3550313562fd0fa04d2811c004a4a269b4940001f20aa0710db1f017c0bc0090010132051cf1120660a45285e80820e41aa0f40d60a609404608433d30603407c0891130e80000710db2290a71bc1b22c903b3393d008630205626e02643d30400e0f50c21130e803b3070030022bd00001d3550313562d94a132802e00b0c34a269b55624c02f2fd0fa04d2811c00c10001f20aa0710db1f017c33804a3021351ae08433d30603407c0894a269b5560001f20aa0db2291f02c903b3381e83db03b16805302b30400e6770185252fe01d3550313566790bc00201a28104a43700b08603b00007103e0db22a2290a73010c34401471325dc0250000710db22930136f4150bc33e0a21183060340000710db22930136f41104a12547428103e3564a74bb4ff00100639700263400564524c00000805c2840fb05301c03d0f20770bc0c31c00c108e0572bb10c0d00392e72820df0492e83570101025b600a1a313723c35901502a69b4a204a49403c0001f20aa0710db22b0fa59900802a0a102923a2001000602e728237d05616c62702805b43d3040170000aa03e0db22b0a51f15b717d43d0f212547428103e35607d20d0fb05301c03d06b0000aa07103e0db22b0a51f13d130017c0bc05b05616c62705443d3a405302b09904b0030fa24c2cb64b1025b600a4f8397,
0x10a503c1861840dd2291f017c1e812301167966400003e03c18618440c41417c17e40b0fa11016009f0492e85dd0313240392e730501d4680503d00001f203e0a503c0dd2291f01e817f0ef2042421aa0f41641930891130e800018618441041c03917c2c93d008602307711316243d3ce0db08600b00802a03b01b0001f20710da0a70245394370243212fc0001f207122a0a794a0e108604a00b00802622c00d1261e962a2bc30d43d3ce51c3d40db1521c015b4d51600001f20da22a0a71f003b4ca2cb4a70fb0533324bb05403602923a20005206034102c4e800158f4c90125c558100064f00564b01c03d04a00b05b43d30400e06d0a316c24f0776770020080185252fd04d28103b1c00c10fa08e0572bb4fb6276246256266284940d00392e72820df0492e83570101025b600a1a313723c3594a20ef01502a03c0860001f20aa0710db0c34ca4a70fb05304a05b43d30400e3324bb58f4c90122f264f00558164b1025b600a1a313703602923a2000520602e72823414ff0015200a80ab23c35932802e00b05406d0a32e835716c62724f0770f50c230701d35503135600300256c00024c00802a2fd04d2810002260aa07103e0db22a1f10a53d117c03b0e41ec00503b11332b2f367116c62705602649425a04c20d05301c02e00b0c307d03d2b30620825e85280aa10a0f407702343d30400e67700300200802a09b0580bc0c10860185252fd0fa04d2811c00001f20aa0710db0a70ef30400e0f50c243d02307711302a03b30701d35503135600300256c00024c02f00003e0db2291f10a717c0bc30633d06c0c903407c0890000db2291f10a72c903b3db03b30633d06c0d70be66c4d00346a40e80050ae2ba51c52c13226e0fb03b24c1450f647c4bb00152032b2f367125a06204c02320d05301c02e0c307d03d04a01312302643d30400e6774a269b4940030c100202f09b0580bc0185252fd0fa04d2811c00001f20aa0710db1f008659a00a28b28a2160ef17f05801852521501001559108907c03430633d0840460860083340765d24bb01303c0002260710db229184,
0x11130140001f20710a533947c4881f01e83d01bb12c3be1bb00900156a07b08a07504e03602902d09505a03a0330e216a0c70be0410420275be28301867700e47300213249404002023a24801a12c0c130d2bc1c001b33c3520db0b500b0bb4a20240c30001f20aa0719141f03d03011ba0dc01008e10111107001d3052e703911016004202709106e14300319d0000344760253d124c0dc0a733d5245283581461421190010133fe02d09505a03a0335be28301867700e47300213203c0001f207103e22a0a591433922c0dd2291f03d03011ba40b12c01955222531716f19025623d0003d03d900908e05708e2bb53f0003d03d93d53e10051110e319613a0090010135740f80bf1110815b202d09505a03a0331980d10be08c0492e85dd03143a00319d0000344760253d124c0420275be28301867700e4730021321604ed4770001f207103e22a0a591433922c0dd2291f03011ba1ec40b3e00dc0090dc13912c15e0001be3d01b21bc5811490be20a23d3f031116e1e60420275be2830181601fd2132272b10da00d0101015ae03c0001f203e0a51840dd2290391f017d4203d02c814301900a28b28a12021627a11d05717a0100150e80ef0891931646510fb05313e01c0970860182835be0270425bc07d03d04a01305b04c12343d3ce11700300219d00000e4730344760253d124c0ae3d308247803c0001f207103e22a0a59143390dd2291f017c1321313b32ed14959153f00003e22941c17c2c93da0050ef0a306d1110810bf2e85dd0312bd13208b24b00101307504e03602923a24801a0ef00300219d00000e4730344760253d124c00007103e0a59143390dd22917c1b21ba4211bc30113e0600520d30732e730501d0000710a53390dd22930158840e1321092441430520602e730501d69806d0a32e85dd0313240503d00fa07235300101300300219d00000e4730253d124c03447600007103e0a59143390dd22917c1b21ba4211bc30140b0ef39a01d3052e70391101600400315dd2e804908c23e02023a24801a0fa0723530ef00319d00e4730344760253d10001f203e,
0x100e4730344760253d124c0e00c10bb2bc1c001b0db0b500b4a20240c301502a0a703c0001f20aa07191411201900a28b28a12021627a11d05717a0e001001502a0ef08919316465113e10e0955bc01311700300219d00000e4730344760253d124c0ae3d308247803c00007103e0a59143390dd2291f12fe1b20741ba17c08d02708d2a03485be2830180000a50dd2290391f12c956542010e0112912902c900018618417c56409503a09505a01e0120d923610323420e0a24a702d0090015bc01321d2051cf11206609c10a0f45283580d60a60940460670c911302a33d5240335be2830186770dc0ae3d308247800300219d00000e4730344760253d124c00007103e0a59143390dd2291f13d00e008600024c11700003e91441041841c0393d017c0dc04909f1104940392e730501d5992e85dd03111c2680300050d814006e01a24823a02023e0420275be2830186771e60c219104b0621320bb00300219d00034914630d0344760253d124c0c12bc1c001b0db0b500b4a20240c30001f20aa0719141f00a700900115f1360920b918751c3d40d60940460670d71bb3be0e216a0c723e02023a4b030d3ce53701a06e0911110e011c0315dd2e81394ed47720d05307d1f202e01008e10e11b01d3052e70391104940a710103c14300319d0000344760253d124c33c35201c03d1420dc12c33d5245283580420275be28301867700e4730021320c10bb2bc1c001b0db0b500b4a20240c30001f20aa0719141f03d014614739d4ca02e34106d0a30e31980d10be08c0491600001f20710a594a3394801f01e83001ec2f61b20742fe48313900912c33d5245283583da47f35e01e0122df2a12de14614900113a14324c67713900300209904b00e47304c05b02843d3ce02e0130001f207103e0a59143390dd2291f017d3d030043d14220f31202e00b00091417d2c93002fe1b313a0be12f09c0661031db0f452835831e08e1d51600c80670460a20d91130e933d5240001f207103e0a53390dd2290391f01e83d03001bc43d2ff1390be12f09c0661121ed0f40d71600c8067046094205,
0x10aa22b0dd3381f03db0a506f3011e832c40e11209c2392141760a312f0be08c55609f0492e85dd03e0c40815283580001f20aa22b0dd3381f03e70a506f3011e84160f209f0492e85dd03e0c408117d12b1101600392e73050450830730cd0b101113812a1560001f218622b0dd1841f017c0a506f3011e840b0390c30fd69900019705c28400400c6064cc0650690680bd0c300b06b2fd04d2811c00001f20aa9142280db0c11820b55e400007094a0db22b03f1ba0bd02b67705a08f0325250640f20770bd0970bb10c0d00392e72820df0492e835700400c4bb5e40c34ff0010063970026340051a313723c35969b4a211249464524c00005c2840001f20aa9140db22b03e06b6a25ca04e05f01f28113f0c20f502b06406b0030022bd00024c0730830453550810c403e3560000aa9140db22b03e0a51f13d106f30158117c0bd13f0f55ca04e05f5f05eb0bd5a70101025b600a01501403c0032bd00024c0730830810c467702b0640970bb40c00101f2815bc1ee24605c28411507a0453550dd07e03e35600205a08f03252500400c6064cc0650690680060e00c32fa0285820c10001f20aa9140db22b03e0a711225c4563fa21d60b21726107d0b500300215764524c0004ff00105c2845e40060000709140db22b03e44643c1ba0e067700205a08f09d1dc04e05f4300730834e70810c402b06409701730443d0230770bb40c00101f2810325251ee24605c28411507a0453550dd07e03e35600400c6064cc0650690680b528855616c6270a70c30060001f20aa9140db22b03e0a73380c101008e10111103c0003d53ed3d93e13d00bb5e46b100007094a0db22b1bc1ba0b50be49048f48e36c5566b15e40240001f207094a0db22b3381f00a72c33eb5560001f294a3381f01bb0240b01be1a11a21880240db2bc1c002f11201b0c30001f20aa07108d0cc11600f00715311a10a09c0665c85283580851500b909213615f0090015bc0d60a60940460670c913112806233d52451c3d401017a0572b10da0c219104b08d0fb05301c07d09703d04a05b07743d3ce00300219d000,
0x101f05f04e14903c0001f20aa91422b0dd03e3381f006f17c0a53014067151e83d18de3da40f0ee1312a95010ee0cc0008de3da3e20050c301021559a00a3102c15ca1265910f212c13f0c20f50030930c300024c03c0001f20aa91422b0dd03e3381f006f17c0a53014061e83d18de3da40f40b14907662c1ae0670c814933d5240fb0c21470f502b06401c0174730030020c300010d3281240332ea0420275be28303204302d2520046b114600c00608d1c024c0001f20aa91422b0dd1ba03e3381f017c0a58de3db1391360a102923e02023a24801f05f04e0001f222b0dd3381f006f0a53011e832c32e3db40a10d1160cc1390be13e1240332ea0b615d55600f00710d15311a01001503c5a721559a00a3102c15ca13f0c21470f502b06401c0174730030020c300032824c0420275be28303204302d2520046b100c08d1421460060001f20aa91422b0dd1ba03e3381f017c0a58de3db1ec40b1491421130f400d1011460060001f20aa91422b0dd1ba03e3381f017c0a53d01470be49048f48e36c5560001f294a3381f01bd1461362ea0a102923e02023a4b030d3cd4723ce06b1c053811201f05f04e14602b06401c0174730420271240335be28303204302d32824c2520046b100c00608d0001f20aa91422b0dd1ba03e3381f017c3db3e70a51bc14218443409c1515283581ae0670c833d52452f2690be14213e2ea07c08912c0f211213f0f50030930c300024c4990001f20aa91422b0dd03e3381f017c3db3e70a506f3014061e832c40b14623909c12f5283581846235302620000aa9140dd03e33817c3e70a532c32e40b03b1ef1420671351360d733d5240000dd3383db0a532c32e4111eb13e2e60b917051c3d41846235302620000aa9140dd03e33817c0a532c32e40b03b3e31ef1391845c90b918751c3d41ae3a10670d733d5240000dd3383db0a532c32e3361eb1365c61980d11846235300000aa4803380a532c32e3363df1ef1326a25ca00091403e17c41740f40b03b2c02c812c1ae0670c833d5241842ea2e452f1104990391000602e73050450830730001f2,
0x102a5283580009140dd03e1f133717c0a53d00ea6a40051c40b918751c3d40621a907c13e2ea23e02023a24801f05f1120e80e900300209b0580b40ea62d13a0ee06401c0174730420271240335be28303204302d2520046b11340db2b200c08d06b10112600d1491460060001f20aa91422822b1ba03e3381f014225e1670e100091403e1bc07406f2c82fe3006c911259910d2ea11213402b0001f20aa91422b0dd03e3381f006f17d6c41e832c3d13db30113a23e0d70671ae13112806207662c33d52402023a4b030d3ce1c053845528f00300209b0580b40ea62d01f60754001017a0572b10da24c13a0fb01503c1470ee06401c0174730420271240335be28303204302d1422520046b11461340db2b200c00608d06b0001f20aa91422822b1ba03e3381f08de14959910d2ea11213112806201017a0572b10da24c0c219100300209904b01503c13402b0001f20aa91422b0dd03e3381f006f17d6c41e832c8de3d130114707662c4e91025b600a27039700263d0056450000ea62d20808e2132272b10da0105ae03c11b4a71390ee06401c0174730420271240335be28303204302d2520046b11460db2b200c00608d4a231406b4d55561011130f41c024c0001f20aa91422822b1ba03e3381f08de3d014220f3e40009141bc2f606f1b317d3002c911b09111143a0f201008e07003c0300050d814006e10d2ea26611b11213400300209904b02b0620001f20aa91422b0dd03e3381f006f17d6c41e832c0063d03db3e73011393cb49433c3524b947538343d3ce3763d91ca4ed4774a20001f20aa0dd1f00a41341421262f000d1491460060001f20aa91422b0dd1ba03e3381f017c0a50ee01045213400a01559123909c1515283581842ea2e412452f1105560391000602e73050450830730ee02b06401c0174730330420275be28303204302d14713932824c2520046b114600c00608d03c0001f20aa91422b0dd1ba03e3381f017c0a58de14901900a28b3711202161c52292a90101260c32e60b918723e02051c3d41842ea1ad1242110a102923a4b030d3993ce06b1c0538,
0x109b0580030020cd0050620ea1350670c911333d5241f709c10a0f402a5283580000aa91422b0dd1ba03e1f11bc33706f0a53d012a24823a02007101f4bc0000aa0a51f10dd33722b4203d40e701900a3e94962740f416f1901071f90e700091443a43e44644e4521ba8de1bc07406f3d04043006df1b23d50fc4500fc4c300b0ff11329523764b00091443a43e44644e4521ba8de1bc07406f3d04043006df1b23d50080e703008929f32d0e41a907c0002ca2c03db41041c03b0cd28303208f05a5be0330b400022b0dd33706f0a53014200b607711302a16202343d3ce0001f20dd1f10a70b100300227725b0cd0b101100028736a24b00104f1000602e73050455c700603547601f24823a0290a16b13280e712b24c00091422b0dd1ba03e1f11bc33706f17c0a509d0300050d814006e00300212a0b643c2a231c09d05605b0770ea43d3ce24c00091422b0dd1ba03e1f11bc33706f17c0a540b12b01021559a00a3102c15ca12659110a09c1f70e41ec00543c2a231c24c52835802a03c0009140dd03e1f133717c0a53da40b2c803b12a0090010eb07a0f807e03e5dd2e80a317617d12b5451414a70066b10453052e70601000cd0b101100013812a1560030930f50c232814b30800091422b0dd1ba03e1bc33706f17c0a53d140640b2c909d03e0c40814e75dd2e80a309d1dc0e743013e00091422b0dd03e33706f17c0a53d140630114b3052e706010004508307300022b0dd33706f0a530140e13e0d91950a624b00104f4ca4a70e105f01f24823a0290a15880063280e714905605b0770ea43d3ce1350670c933d52424c6b103547600091422b0dd1ba03e1f11bc33706f17c0a53db0b60300050d814006e0032190b616400043c2a231c13e24c00091403e17c3d14063db41040b14916400030813815619300321907c08900091403e17c3d14063db41040b2c913e24823a0290a101f05f04e00022b0dd33706f0a530140a0e74ee16f1902292a90ff1500b91c451c3d459a00a3102c101131c08600024c3f35100dc0030020cf0050e71350670c911333d5241f709c10a0f4,
0x14cc0650690680060560001f20aa91422822b0f212c13f0c20f50030932bd00024c59900091440b40f4173d140603e0ea01008e11103c0000063d53d93e13d00e702424e0001f20aa94a0a51bb33805e1826b113500412a4005a65e10f21380db2b200c00608d0c10001f20aa91422822b1ba0560116514c30ff1130b106a3d30354760ca3d049a2ab21016a2994500e71e009533c3524a445d1f709c10a1ce07705b05609a43d3ce52835804b05e1b158a00701001503c5a74462062b613302155102a3d91ca1e20fd19705c3d723c0ab1c66990000ea16c6271380db2b20c10046b128855610d00c00608d0001f20aa91422822b1ba3380f20be0d11981752413194ed4770c716a2102ab25a33c35255613c2b833723f3736b602119c0f26990000420271240335be28303204302d2520046b114619214a3ba3f113e0ea62d4b94751340db2b200c00608d0c10001f20aa91422822b1ba3381f010d23e08c0492e85dd03e0c408102023a24801f05f04e1340001f20aa22b0dd3384221f006f1e832c40a4163010f25622722651313ba0f23a700710d1240332ea1924e12595a70101cc01512903c0420275be28303204302d60b00009a02b06401c0174730b12520046b114600c00608d1340001f20aa91422b0dd1ba33803f1f017c13e3281e20009141ba1bc1b317c3000b10b11344a20001f20aa0dd0a413800300227714a58c1de19c12b26107d01747337c0e626002c0224726b100400c12a0134005a65e100007091422b0dd1ba03e3390a51350035fe45f09521760b00024c00091403e40742017c12b5bc0e604369c00100094a1ba44144545706f12a53e0050d814006e0a102923a24801f6050174730ca3d054601001503c2950741e800103547606a3d30444781de19c4a70b664b17a0572b10da24c0c219102d0430322835be0330b467700300209904b09d05605b07712a0046b128855643d3ce4a20b10db2b200c00608d06b16c62702a1420001f20aa91422822b1ba03e3380ea0fc0224720ca3d003547606a3d30444786b11de19c0b608f02d0430322835be0330b40e7,
0x10aa9140dd33803e0a10290a141023a2484b500040c4140dd22940f0a59143375480ee2e80a31765dd0310002290dd0a53374160b62e706010030501d0002290dd0a533740e0b004909f1105560392e730501d5992e85dd03111c2680300050d814006e01a24823a02023e0420275be2830186771e60c20b600402c1e80011460241781ca4370b400c00b08d19104b0620b000300219d00000e4730344760253d124c0561340001f20aa9140dd33803e1f00c101a06e09114324c00309904b2481792ad0fc4ef3523aa3d42a635800d10105147205a08f58802d04333f28301867700e47300202c1e80015291781ca33e5240001f29142290dd0a536f1ba1bc06f03e1f017d3d00b61a81b70b12d914602400b55612313400200024c0560001f20aa9140dd33803e1f017c0b012269900006b2840db2b90b00560001f20aa91422b0b45554e100009a19225702105147269800e4730503d00723530253d101a3884000184175e101d4115a60b41380560001f20aa91422b0dd0b002a13e05e13819c5510210514720560b009d0060001f20aa91422b0dd3380b42885561460001f294a3381bd09d5be0330b428301867700e47300209d16c6270c10046b105e00c00608d1380560001f20aa91422b0dd33803e1bc0b001f05f1120fb0b606401c2520171240330046b100c08d24823a02023e0420275be2830186771e60c20b019104b0ee02400600300219d00000e4730344760253d105624c1340001f20aa91422b0dd33803e1bc1f00c112613a00d1470000aa91422b0dd17d3381f006f03e6c43d132c1f21e83010b613906401c0171a85560b61240335be2830181130f400d10111b4a72520046b100c08d14300319d0000344760253d124c67700e4730560020ee0240061340001f20aa91422b0dd33803e1bc1f03d00b061402a30115b1520b00be6441305de61960f2a549464264613d5d13210db2bc1c00f20c10001f20aa9142280564e100009a1920ea04e05f4000730830810c402b0640970e70150142860015bc11507a5a60dd07e4e605e1380174730db2b20c100400c08d606,
0x13693683671cb0090011bc1d11d00e600400c0700ed0131600503d007235303447633d5240253d14ed47704202703a0335be28301867700e4730020620b60001f20709142290dd0a533903e1f01bc1ba0911e629e32902c0741e80010130360292ac00327714a0be0410420275be28301867700e47300216004002023a24801a0910001f29142290dd0a533903e1f01bc1ba17d30006f07004909f1101600420270392e730501d5992e85dd03111c2680300050c20701e20c102d04303a0335be2830186774a70ee02c0741e80010131910d814006e06200300209904b00e4730001f29142290dd0a533903e1f01bc1ba17d30006f40b0910910e71011430001f22290dd0a503e1840391f017d4206933e13d93d00701414a74bb01314408302d04303a0335be2830186770020520602e730501d07000e4730009142290dd0a533903e17d30006f07440b3d80ee16b07d15811901e0121f42a34290c40090010130f80bf07e06d0a32e85dd03143a00300219d00000e4730344760253d11e20009142290dd0a533903e1bc1ba30006f1b22f640b3e00c10a943800116043d3ce33c3523203ff04c00400c01308603602923a24801a08827a0ae3d308247811d0182835be02704212300300219d00000e4730344760253d124c0001f20709142290dd0a533903e1f01bc1ba17c0b601128736a5454ca4a70130a90e116705f11700319d00e4730344760253d10ae3d30824780092cc07b08a04f0b10a100200024c0009142290dd0a533903e1bc1ba17c44106f08601900a0e828b28a12021605717a08600319d00e4730101260ef08247869a5830503d00344760fa00200024c0723530253d103c0009142290dd03e17c3eb40b08802903605f04e23a24801a0fa0723530253d14680503d008800003c1862290dd0a533903e18417c06f3010a10600520830732e730501d0002290dd0a533906f30140e08801100012908805d1c00b42582c825719c0210514720560a10001f20aa9140dd3380b019c0ee0723532bd0b00b613816c6270c100300219d00000e4730344760253d105624c0001f2,
0x110502023a20005b07743d30400e06402b0ea01a28101d3550313564bb0970bb10c1a31370d00392e72820df0492e835769b16047b0044ff0010a80ab23c35900c0130001f20709142290db42303e3390a502406402b4bb0972b30ea01a28101d3550313560bb40c1ee24611507a0dd07e3a935705d0244a205e69c1792003a828233f24a09d0044ff0015201c01dd3590db2b90560674370b400c00b08d0001f20aa91433805a12960b00019c09a00e47355102105147205605a0001f20aa9140dd06711302a07705b04a0b407d26100e47343d3ce0c906704621d3fa0344765bc00b07108d0560b033d5241380a10001f20aa9140dd03e05a5720075a70104462062b638413502c1e83d91ca01502a03c06704621d29433d52409c0663c72960090011bc1d11d00e603a0335be28301867700e47300400c05a07000200001324c0915283580000709142290dd0a533903e1f11bc0710461950d911202c0741e804e05f0a600900101307b08a04f03602902d04303a0335be28301867700e4730670c91311280620101f91072b10da24c29e2ac00300227714a07102023a24801a09501502a03c33d5240009142290dd0a533903e1ba1f11bc17d06f05a23d3f000a0da16e01001553e00524c0d80861910c102d0434a70ee05a08f03a0335be28301867702c0741e800101314006e00300209904b00e47302a03c0009142290dd0a533903e1ba1f11bc17d06f40b0950e70150e81730c20002290dd0a50391f168e3e13d92c90862920a911900107d04a13505b0770dc43d3ce00400c08607001303602923a24801a08827a11d10e1170ae3d308247809500300219d00000e4730344760253d124c0000709142290dd0a533903e1f11bc17c0910be0d11980e31fc4ae0253d14ed4770c716a0e21804a90503d033c35204c05b04a0b407d26100e47343d3ce49413c2b818e24556d0723535bc09107008d00200000b05624c0b04b94751340001f20aa9140dd03e1f00a103303a08f05a5be28301867700e4730a100400c4bb4cc00007003c18694a2290dd0a533903e1841bb070030005312,
0x10709142290db03e3390a71bb09311301408f0044cc00c04c01330701d35503135600300256c00024c0000709142290db03e3390a71bb17c09102602806402b4bb0134cc09743d30400e0ea01a28101d3550313560009142290db03e3390a71bb06f3d108f33d3060340840465cd07c0894cc06506906800007094a2290db3390a71bb2c903b3db04c12f0aa5285e80820e41aa0f409f04206303a0e60915be24a06c33d30603407c0891130e80ea01a2813070032bd00024c01d35503135667700e4c402807d11900104c00400c00b08d0a105a00201852505d1c00b44a269b4940db2b90560670001f20aa9141f01bc1ba08c0300053123693683670620b126c2371cb00091403e4211bc1ba0751b304c0c51870be1604d051c2ba0ae6a41a907c03430633d06c09f09500506211b4a702c0741e800300209b0580b102b06401c09323a20008c2e72822e835704c02304a6a100101302643d30400e08f0185250001f29142290db03e3390a71f01bc1ba06f0a10be0d71600c80001f21f01e81ee5c009f0ae2782dd66c2ba51c0c51700002ca2290db0a72c02c803b1ef09509f06f06d07e0bf11016005505207a08b0001f247b4833390a71f006f1e81b508c6af0eb07a0520551101600400f807e06d06f08c23e04703604f24b0001f21be47747b4833390a71f01bc1ba06f1e81b21b40930091bc1d11d00001be1bc1ba1b259a09101e01268568401107036a30a00907158808606b0460840660a402d04303a0630420be12f0aa5285e80820e41aa0f40d71600c806c33d30603407c08911300d1010ea01a2813070032bd00024c01d3550313566770930185255be24a4a702c0741e80010130001f29142290db03e3390a71f01bc1ba06f40608f01e0120d91950d62361c812d58848000094a1bc06f0742f63db4464521b23001b70861db1c81cf01e01216b35f00094a1bc06f0742f63e74521b22fa3001b907101e01268c68a68968868700900100b36b2870009141bc1ba06f2c91b23001830700091cf12d1c818d0a61951180001be1bc1ba06f41141d4464521b230106b04a06b,
0x115500d01302402a00800b00c0400001f202f03b1881c015b0db35923c03f6751ca3d90381a664b02a3e102f1600130001f207204000415c01b3990000720da0e122b03b2d420115c29b3cd2b255411f2234f52504f62515e51c014e0db35923c03f4d51600130240001f20721f002f0be1a21be1a01601a10383d91ca0130001f21f00dd02404d2812fd0b508d35b02f1c002447c01400800104c1e111e0404a21380420001f20aa0136171a01be1a11a218803b0db2bc6b133833933a33b0a84ff00400c08d0131c002f10100d1e835b47c0140011e111e69b02a00849404104c0400001f20aa0a50421a521e10f0743cd3210f00db0420002262281ba3d194a33957e59d0a50da06f01312a0134005a65e12bc0002262281ba3d13390a50da06f0dd04204d2812fd02f1c003b0064a204202a00800b0001f20aa94b04c0db1524704914d52bc1c002f00669b02a0081140001f291594b0a50423211c053951201600d3b911e17802c1e80014376b101400805a09d00400c08d0420001f20aa33894a0410af44415b4d555620028224a4370a708d02447c0140011e111e4a213804102a00805a0001f20aa33894a06f04203b0f001402a0001f28df94a59d0a70dc0da0245394373211c00f047c05e0011e111e0db69b02a00805a5560240001f20aa33894a06f0a504143409c15152835818420252f0be1324ed4775ec13612600d1240332ea0420275be28303204302d25205e09d0ce0a03d11d63532093d00ec4731c030d3cd47202f55602a0080ba0670001f20aa33894a06f0a50dd0240cd00506203430633d06c0c91130825e85280aa10a0f402a07702343d30400e67700300209b0580bc04c4a202408d52005d1c00b405a0185250db2b90670560001f20aa9140400be0410780550521b43f901d3552e728204206303a0e637c0185255be24a0400470360a931d01a2815bc00b08c09308d05d1c00b405a23a2004a269b4940db2b90560670001f20aa9141f004c0dd2132273981f91072b10da0100155ae24c04c00309b05811301408f0044cc00c01303c677002018525091000,
0x12ad2292a91f518113b4ca4a70e105f58801001560501747303547606a3d330a00524b00c04f6a905e11302e4943833d91ca1540ca3d009657500801302404005902343d3ce19a0046b100b01b4a205602f03c0000aa1f00dd0da22b1ba1bc22603e8de05a23d3f000a0da16e14408314160209e59901012653e00024c0060d80c219114006e00304209904b05a4a700505902343d3ce02f03c0003391f00dd0a722b1ba07406f22603e3001b28de3d13da40b05e01900a28b37112021629a2292a90101260c33962f814c1610c551c3d400319d05902343d3ce12e06c33d52469a1860b733c3520fa04200224c0061d31064b94750f90b84ed47702f03c0003390dd0a722b07406f2f603e3001b28de3da40b17c05a0d91950a624b00c04f4ca4a70e105f6a905a04c06a3d30444784943833d91ca1540ca3d058800509657500801302404005902343d3ce19a00400b01b4a205602f6b10354760000aa1f00dd0da22b1ba1bc22603e8de3db02e00900c0eb0864a76b103547604447808b07a60209e59914900612e06c33d52409605902343d3ce02e00519a1051fe20702f0003391f00dd0a722b1ba06f22603e8de3d13db40b05a01e0010d91950a623518113b30a00900c0710f45880861134a700500044644e4521ba1bc07406f3001b28de3d004c5554e100209a19241300e47341225702105147245300601204c02f0000aa0dd0da0a50561130610804730cb4762bc0000dd0da22a22801202b0484e20810c40730830640970e701501440c00c4005e15bc11507a5a60dd07e4e601747300400b6064cc06506906800501257500801302404002f01b0000aa0dd0da0a522b04c4e100209a1920ea00600040b3d141740f4060481826b113500600400b12a0054005a65e10003390dd0a522b0701ba0120120050003030010010050001bf00c00c00500007300b00b00600094b0050050060002cb00000000600018700200200600003d04248502f00033504148402f00033304048302f00033102448202f00032f01362902f00032d00804802f00091500611f3211c00060db24d60a,
0x123501e0014241120e90920f751c3d40090712f05880864a712606702d04303a06307f5be2830183430060370590230e80ce0a03d11d63532093d00ec47330d3cd47200402c1e800c05a0de10402f3840793d91ca00b5c810100d03404a00502643d3ce04608433d5240660a45283580003391f00dd0a722622a1ba00f1160cc1f518115f00f00715311a0712a16af0864a713112806221c3302a71076050e214833c3520920f751c3d40672de0fb0765d204102d04303a06307f5be28301867700402c1e800c05a38407900b5d804a0050260660a452835804608433d52401001503c08517a0572b10da24c0060c202e1910030370de1043d91ca04209904b06e0ce0a03d11d63532093d00ec47330d3cd47205902343d3ce02f0003391f00dd0a722622a1ba8de03424b36a0110700b106725b2ac29e0f10ac1170ae3d308247800304219d0020344760253d124c04f03604709023a24801a08800629a02f03700e47300402c1e800c05a0514723840793d91ca00b5c802e04a00502643d3ce04608433d5240660a45283580003390dd0a722a2291ba8de17c06e04302d04c0920f751c3d406703a06307f02f5be2830186770dc0060ae3d30030370420cf00000e47311303447608247800402c1e800c05a0514720980793d91ca00b5d800502802643d3ce0660a452835804608433d5240003390dd0a72291ba8de3d002e04703605f04e09023a24801a08800629a02f67704202e03705147200e4730003390dd0a722906f30106707f0fe02f0003390dd0a722906f30142002e19a00400b01b6064cc06506906800502e05a0224720210370de1043d91ca05902343d3ce4a205602f0000aa1f00dd0da22b05e02c2605bc00500043a4041bd05a0104461d80150615c203c0000da2270211296b400228d09a55102100040440603f03709e59914910112600d12e06c33d5246a905f1124943833d91ca1540ca3d06020370060e80e905a09657500801302404005902343d3ce19a0046b100b01b4a205602f0000aa1f00dd0da22b1ba1bc22603e02e01900a49344739c34a1bb3712c41f9,
0x11ba44144544d03e1bc0710a547c40b40f41742143c8de30102567600c0f324715434e26f3c91af3514a227f00255b5515bc00564b0140a50740256113cf02c0044cc2643d80504c15db4c561b1c347961960f6421455b75393a63c817128018935413d5d11743d21305de1c15df1c261515257500801302404002f1a53cd32102103b00b2a52b90060db0000aa0dc0da04b67600c0f324710f21e15434e26f3c91af3514a215b0c057500801302404002f5bc4eb0155b600a64000701419f2b52384bb0054cc0000aa47348e4714814754794581bb06f42302c14502c6113cf63f00c36036136230c1995bc00504b5b75391a53cd3a63c81712802a52b900618935413d5d11743d21305de1c15df1c261532115202103b00b0db57500801302404002f0000aa0dc0da1ba05000931f2982cf2ce0f600460c0050741e800c0251c34796113cf02c1455b75391a53cd3a63c81712802a52b900618935413d5d11743d21305de1c15df1c261532115202103b00b0db57500801302404002f0000aa0dc0da1ba1bc04b5cf64b1291cc27f0020ac0d44a221e10f57500801302404002f0000aa5eb47647147a48c03f43a0255660ac1882fc0f01ca3d935923c3bc3bf00500400b0f647c00c02510f21e5750080130240403cf2474a215b0c002f14e0000aa0e147348e4714581ba42302c5bc0053bc1e800c0740004581ba42343b06f02569800600e47305007202501a28101852501d3556a62093d01d63530a03d105d02e47647803402c0000aa1f00dd0372bf0610005f66020db22702e4625750080130240400484e202f0e740c00c01f2815bc11507a0dd07e0810c403e35607308304535560606506906800501001503c64b1025b600a0141ee24605c2840c60430325250044cc00b46702e0174730354760444780000aa0dd0db22b0345d800500f0000db22b43c4464521ba02e0bd0050e000600022b0db44643c0701ba00f20511301459004a02643d3ce09404608433d52400400b0672bc6064cc06506906800500f57500801302404002f4a205602105e0000aa1f00dd0da02c13b181,
0x11ba22a03e1bc0a522602c24320c3320050001ba57e4414450740711b22fd01e08907c16506200600304209b05801e0185254bf04605034d3411690a801c03d04a02c05b05902f43d30400e0256a000547c00c1222840ab23c35902923a2000335be24a0520602e728206d0a32e83571130003390db1ba03e1bc0a52262298de3d005134423230701d35503135660b00304256c00224c0060000db03e0a52294073d017c01e16b01e0010d920e0a24a700500900c0d60a60940001ba1bc0740713001b22fa3db44605016b01e0010d923420e0a24a71690a80090d60a60940460b118b6a000547c00c1222840ab23c35902923a2000335be24a0520602e728246e4bf02f07c08911300d10104801a2813070032bd00224c00601d3550313566770420185250003390db1ba03e1bc0a52262294060254ff00c1a41374a205c2845bc0050251e500223c35905057500801302404002f04b0000aa0dc1ba22b00f00f2fa0285820d50003390db1ba22b0a705005b0281f105904809002023a2001210492e835709e0392e728243d3040800bb0872811f32840ad3550b235602c4a20d55e40056b104b57500801302404002f0000aa0dc1ba22b03e1bc0250d90a20464bf12547428103e3564a76b10b118b0b500555707c08911300d10104812c09002023a20013f0f50032bd00224c00609e0392e72821210492e835767705905b02843d30401702504207f0275be24a02f0003390db1ba22b03e1bc0a522602c34d1253cf1f103e3564a76b10e901c03d0b50052470f304809002023a20010100d02c1210492e835709e0392e728202f0003390db1ba22b03e1bc0a522643c0250030cd0000621d409c0665285e80441031db0f409b0582fe0066310421610b909251c2ba06a15a1f50ff4c81a413723c35900a4bf0460a20d91130fb0531253cf1f102501f28104535503e35655709002023a20009e0392e72821210492e83574a76b101c03d0b500507f0275be24a02f0003390db1ba22b03e1bc0a522643c8de02c08911304807c00310900c01c03d31c2fe00667702b05304218b02f000339,
0x117c17e08360b00200018454b17c08209e02f00040e5bf08140c00c00044506f4571bc4413d407b09002f00040a5bb00900900c0001b41b81ba1bc1b61b20794ca0050002f60742fc1bc3002fa1b22fe07853b04200003e42240517d0765ac04200042203e40518107459204200042203e40517f07234d02f0004720a50713394073010715bc0050000741bd00400400b00007406e07006f22202f0000ab33606e30e0410000ab1f106d16d02f0000ab03f0670760410001f08de2261841ba36a2fe2c80605e40050000db22b1ba07007405e4a70050001ba0742f70513b602f00047b3390a706f3015be05024c00600003e18504f69900200003f42304a0840461950d94ca4a70e11670a633d3060cb13144a49400907b08a04f05002505902305f00435c0104461d801506103c00b5aa00c57500801302404002f04a00502643d3040800000aa0db1ba22a1bc0a72273d14410015f100154006401c0003d100543c06f3006c91b30500a40660713235285e85b915f4a74292a30c416b0090f80bf07e06d06f1210b159900601a2e835704805902300435c01044601654f28403c00b5aa00c04a00502643d3040802fd02c04d28120723102f0003390db1ba22a03e1bc0a73d140f40b03303605f04e04709004801a2e835709e3b62e728202f23a2000003390db0a73d140606f30102506d0c408106f12102f0003394830a706f30141601a43d30400e6984980266320064be02541443b02f01a28101d3550185250000db03e0a722902c4b92490721061d302f0000db0a722940d0254ca34d4a70fb05333258f4c90015c504258100264f00054f0363411690a801c03d04a05b05904809002012104909e03902f43d3040800bb0872811f32840ad3550b23566a000547c00c29c02c0ab23c35902923a2000335be24a0520602e728206d0a32e83570003390dc0db1ba22a03e1bc0a501e0510e90fb0534ca0544a701e1e80363411690a801c03d04a05b05902f43d30400e0252fd04d2816a000547c00c5200ab23c35902923a2000335be24a0520602e728206d0a32e83570003390dc0db,
0x11b30bd12b00600003e42040717c0000cd0000002c03db03b41041c0bc11b0060001bc2f606f3001b317d2c90ba0e500600003e4223d040702f18b02f0003390710a541147c3010b914100500007430006f4452f61b22fe0b824b00c0001ba1bc1b45851b20b720f0060001bc3001b32fe2f617d2c90b610800500022b1ba1b244d0e04453000740713d83e00021e500202f00048f03f0a60b52ca00500041907444243c44a44e1ba06f40740b30140d4153d40b422b02f0003ce0ab4700b063d0000002c86aa0622fe00600003e41740f18217c41004031c00600003e2c818302406200600003e17d2c101323102f00040f5be0085c10240400130080000ab1f44170db0af2630050000db0743390a50703ec0ae20702f00040b5ba0ac0c002f0004235d20ab1990050002ff1bd0aa58800500006f1bc0741b24462fb0a816b0050000741b92fd0a730c0050002fd1bd0a65aa00c0002271bc3393d10db0a707143c0a54ff00c0004234590750690690050001bb2fd0650650050001bb2fb0680680050001bb2f90a34bb0050000743001bb0a22bd00200017c18440f4170390a16450020001845660426b304200003e4228df09f45300602f00003e0dd0a52290300300000002c62c02c82c22c409e3ee02f0000db22a03f2280740a73d100500300304200003e03803a09d67704200003e40642117d09c1f002f0004215d009a5cd0050002fa1bb0702f80742fc3db4464110994bf02f0000a53390db22641170509840902f0004185c90960ac02f0004045b509557500801302404002f0000aa33807f07f02f0004205d109440b02f00041c5cd09351a02f00022b0a50db30106f45309240402f0004105c109139704200056703e6ab4220906340000003ed6aa0416a70410080130400240000ab1f440647203c12102f0004165c701001003c00000600400808f23002f00040c5bd08d1ef02f0004145c508c22f02f0004085b908a59e04200200000040541503a4074092c840d05905902f0004075b608830f00200018218455217e0856b4002000184549182011011002000182180184,
0x10db1bb03e0a522600600646e0981130140130003390db1bb0a522641100f00f0b523c3594a201e07f04b0010000aa0dc22b01a02b04804e05f01a2e83570810502e72820640970e701501407b03252500401f28111507a0453550dd07e03e35602858206f0d50a24cc0003390db1bb22b0a701e05b0281f108804800902023a2000100492e83570810392e728243d3040800e70150140872810ad3550b23560160003390dc0db1bb22b03e0a500f08809c0940275be24a00b0810392e72820100492e835700655711301402324758200f0130003390db1bb22b03e0a522601605b02843d3a406402b09706f0540a24cc08804800902023a2000100492e83570810392e72820003390db1bb0a52263d10131c818d0bc01309d09b0581ed0f409206f0540a24cc08809c0940275be24a00b0810392e72820100492e83570065571130140003390db1bb22b03e0a52260a63d000f07c08902404009d0a104f00003e40f4173db41017c00b0990680b90a20a34cc0650460980003390db1bb0a547c2263db4110060636470031220bb55a04a1f30ad3550b235608f01644654f28407f30d4742810941e061a06152505d00f5be24a0b523c35904b0060000aa0dc1ba00107d26108802302802643d3040800bb0871f32840ad3550b23562fd00f02c04d2814a200123a20004b07f00403a0000aa0dc1ba03e0060a931d0090200360290040003394771bd0a50010840460063a70075a706146633333d30602e32302d0b805112d07908b0eb07a05205508103300904703600123a2002e728200b5be24a02508802306f35c08f01644654f0a502802643d3040800bb0871f32840ad3550b23562fd02c04d2814a201e07f04b00f0000aa0dc1ba03e1bc03a0a40661c81db5285e80b30003390db0a722706f2ff5973e702d06303a04302d09409c0bd00033948d1ba03e1bc0a740606f3001b300b03b00b0000da0e122b0050860050001bc3db0742f61b244630006f4521b70060700060001bc1ba06f1b23002c918300c06b00c0003011bc1ba06f44641141d4521b20b10b10060001ba1bc30017c,
0x106000900b5ce3ce0933035283580030002260dd1ba3d12fe40e8de01308200b21703c00300f43d3ce28f45409d00150c41f0000dd40e14e0092c91463d90113052e72200080030451b43f90000dd22b0751bd40f00d09e32a38e38f3902f201100b0240010590950383d91ca08c1e44ed47703c00f43d3ce08a2b733c3520e801601006f08d27b4b94750030002260dd22b0701ba07400c00c06209000608307400b0760720ab03f23c3d705c19742b1025b600a64b0b007801406a3d30a801362c05100d03c00f43d3ce09127d33d5240933035283580174730354760444780040010950383d91ca0030002260dd22b1ba3d107406f8de01607913b1812350a70a612d1c823600044e4521ba07406f1b22fd01406000900b0fb06401c0ba0bd00022636a43c1ba3d11bc2f606f3008de1b301306402b01c0b100040741141d43c4464521ba1bc06f30100d0b604c0354760444780040b40963cc51c3d41a735301747310b3d106a3d327714a08d27b4b947508c1e44ed4771f91074ee16f1902740f405108234409d27623206000900b62c42b1025b600a64b00d1010b03d91ca19706f06905c3d723c03f0ab02f00103c00f43d3ce0030002260dd22b0701ba3d001004200b0005660064860060001f500f04f00100018500b06d0030001f100906e00300033600606700300003f00103005d6a62bf02a0374764780342093d01d63530a03d10560094a20010000aa00311302a07702343d3ce0c906c33d5240370090000aa0a70010031224cc0b523c3590e755a04a0ad3550b235608f01501400144654f28405d00604b01a0000aa0dc00906f0250880230a20a50044cc02802643d3040800e70150140870ad3550b23562fd01a02c04d2814a200b04b00107f0000aa0dc03e00606402b09702805b08806f07143d30408004800902023a2000e70150140872810ad3550b23560060100492e83570810392e72820a24cc0003390dc0db1bb03e0a500b5ae08f0151025b600a0ae0540a24cc08809c04f08907c09d09b05800b01d35503135611301400f0185252fd01604d281013000339,
0x106f0000010040000002ff00200300e00007100424600300e00006f0010fd01a0010006e10021ee01400200059d0030a20000020003000014cc0020000750000040000010001ba00226100207d0016b101b0001ba07500001700001b00043d0013040090010005ed00043d00000073000103c00300f0020004720005a901536359d00600702f01a00a1e71f829e2ac14a0102ee4d350f3f100000100801301100b01e00040700222721300200508e01901522525516f1900fb05312501800c00d05101c03d05e00901b01e0001ba07443c00408b0d307301d0050b700407504e01001205e00901b0001ba0741b230100d44601e0003ce0074eb00d00701601400000801e12700701400000500a64000a0006740165b601500053000700700600029300a00a00600014f01501500600000700d04100d0003ed01406200d0002c800b09d00100b00003801105c01101b00045800e03e00e01b00044c00c04500c01b00044400501f00501b00044001209f00101a0008df00609000600101a0006ab00d15700601a00003b00b6a600d00b01401601200900022a01b29c01a00100022700d0ab00d00042301a09a01b00042100800801a00040f01d0ac01d00040b01003f0100030005d300d46f00d0030005d101b22001b0030005bf01a10501a0030005bb01d03101300e00022901223c01200048e0105be01000048c00d2e700d00047a01b16300c00022100b23a00b00047601a4740050000e101804d0050002250161720050002230140af00300f00900041701335900900074c01228400900060801124a00900074a0103560090005fc00e28200900073800d3550090005f400c20000900073400b2810090005f000532102100511f0030db00b0000da0096010d20950380a225f0b03d91ca02247206f4cc00902101b01200e03c00300f43d3ce4730000da0dd00b23a1050ac00324801f58c6b505a0224720130100aa00d6b100100c0000dd22b2260701ba00908555d4553ef50a41e3b036d0192c508d27b4b947509d0015fc5ab2744ee2262a801100a05717a64b0b03d91ca]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_2 : ¬ FormulaSat F_2 :=
  checkW2_sound F_2 c_K_2 12 c_Sw_2 (by decide +kernel)

theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨3, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 4 → Bool => f_3 (insertBit ⟨3, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨5, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_3_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨5, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t :=
  LinkN.size_of_unsat2 4 5 f_2 (List.range (2 ^ 4)) (fun _ h => List.mem_range.1 h) unsat_2
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_2_eq]; exact lower_2)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 6 ≤ t := lower_2
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 5 f_3 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_3 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 4 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_4_eq]; exact lower_4)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨5, by omega⟩
    ⟨(fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (11 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (3 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)

end PEqualNP.Outside.V_meta_77205__k9.Helpers

theorem PEqualNP.Outside.V_meta_77205__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16908950244396410880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16908950244396410880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77205__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_77205__k9.Helpers.lower_0⟩
