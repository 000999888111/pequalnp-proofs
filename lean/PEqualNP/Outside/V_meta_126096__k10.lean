import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126096__k10

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive WVal where
  | const (b : Bool)
  | wire (idx : ℕ)

def evalWVal (w : List Bool) : WVal → Bool
  | .const b => b
  | .wire idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .wire idx :: rest => idx :: extractWires rest
  | .const _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .const c :: rest => (c == b) || hasConst b rest
  | .wire _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.const false))
  match g.op with
  | .not =>
    match vs.headD (.const false) with
    | .const b => (gs', m ++ [.const (!b)])
    | .wire idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.wire (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.const false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const true])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.wire (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.const true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.const false])
      | [idx] => (gs', m ++ [.wire idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.wire (n + gs'.length)])
  | _ => (gs', m ++ [.const false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .const c else if k < i then .wire k else .wire (k - 1)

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
    .wire a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | const _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | wire idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .const b ∈ vs) :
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
    | const b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | wire idx =>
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
    | const b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | wire idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | const b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | wire idx =>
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
    | const b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | wire idx =>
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
    (h : match v with | .const _ => True | .wire idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | const c => rfl
  | wire idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .const _ => True | .wire idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.const false)))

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
  | const _ => trivial
  | wire idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.const false) ∈ m ∨ m.getD k (.const false) = .const false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.const false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.const false)).map (evalWVal w') := by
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
  set vs := g.inputs.map (fun u => m.getD u (.const false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .const _ => True | .wire idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .const _ => True | .wire idx => idx < n + gs'.length) →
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
        (gs' ++ [gnew]) (m ++ [.wire (n + gs'.length)]) := by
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
        have hvk : match m.getD k (.const false) with | .const _ => True | .wire idx => idx < w'.length := by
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
    · simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.const true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.const false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .wire a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.wire a) ha
          simpa [hop] using hsame (.wire a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.const false) with
    | const b =>
      simpa [hop] using hsame (.const (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | wire idx =>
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
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.const false) = .const b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .const b ∈ g.inputs.map (fun v => m.getD v (.const false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.const false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.const false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.const false)) with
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
    (hu : u < m.length) (hm : m.getD u (.const false) = .const b)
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
      have hm' : (stepGate n (gs', m) g).2.getD u (.const false) = .const b := by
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
  cases hout : res.2.getD C.output (.const false) with
  | const b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | wire out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.const false) = .const c →
            (l.foldl (stepGate n) a).2.getD i.val (.const false) = .const c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.const false) = .const c :=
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
    have hmi : (initMap n i.val c).getD i.val (.const false) = .const c := by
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


theorem wires_eq_of_unused_set (B : ℕ → Prop) (gs : List Gate)
    (hunused : ∀ g ∈ gs, ∀ u ∈ usedInputs g, ¬ B u)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hB : ∀ k, B k → k < w1.length)
    (heq : ∀ k, ¬ B k → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, ¬ B k → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : ∀ u ∈ usedInputs g, ¬ B u := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ∀ u ∈ usedInputs g0, ¬ B u := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          have ha : ¬ B a := hgi a (by simp)
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a ha]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (hgi u hu)
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (hgi u hu)
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (hgi u hu)
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (hgi u hu)
    apply ih hrest
    · simp [hlen]
    · intro k hk
      have := hB k hk
      simp
      omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem foldl_map_length (n : ℕ) (l : List Gate) (a : List Gate × List WVal) :
    (l.foldl (stepGate n) a).2.length = a.2.length + l.length := by
  induction l generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, hv]
    simp
    omega

theorem foldl_getD_pres (n : ℕ) (u : ℕ) (v : WVal) (l : List Gate) (a : List Gate × List WVal)
    (hlt : u < a.2.length) (hm : a.2.getD u (.const false) = v) :
    (l.foldl (stepGate n) a).2.getD u (.const false) = v := by
  induction l generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v', hv⟩ := stepGate_map_append n a g
    simp only [List.foldl_cons]
    apply ih
    · rw [hv]
      simp
      omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem exists_first_reader (i : ℕ) (l : List Gate) (h : ∃ g ∈ l, i ∈ usedInputs g) :
    ∃ pre g0 post, l = pre ++ g0 :: post ∧ i ∈ usedInputs g0 ∧ ∀ g ∈ pre, i ∉ usedInputs g := by
  induction l with
  | nil =>
    rcases h with ⟨g, hg, _⟩
    simp at hg
  | cons a r ih =>
    by_cases ha : i ∈ usedInputs a
    · exact ⟨[], a, r, rfl, ha, by simp⟩
    · have h' : ∃ g ∈ r, i ∈ usedInputs g := by
        rcases h with ⟨g, hg, hu⟩
        rcases List.mem_cons.1 hg with rfl | hr
        · exact absurd hu ha
        · exact ⟨g, hr, hu⟩
      obtain ⟨pre, g0, post, hsp, h0, hpre⟩ := ih h'
      refine ⟨a :: pre, g0, post, by rw [hsp]; rfl, h0, ?_⟩
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hr
      · exact ha
      · exact hpre g hr

theorem hasConst_of_mem (b : Bool) (vs : List WVal) (h : WVal.const b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v with
      | const c => simp [hasConst, ih hr]
      | wire idx => simp [hasConst, ih hr]

def pickC (g : Gate) : Bool :=
  match g.op with
  | .or => true
  | _ => false

theorem stepGate_const_of (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate) (hg : ValidGateOp g)
    (i : ℕ) (hi : i ∈ usedInputs g) (hm : m.getD i (.const false) = .const (pickC g)) :
    ∃ b, (stepGate n (gs', m) g).2 = m ++ [.const b] := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hi
    simp only [pickC, hop] at hm
    have hmem : WVal.const false ∈ g.inputs.map (fun u => m.getD u (.const false)) :=
      List.mem_map.2 ⟨i, hi, hm⟩
    refine ⟨false, ?_⟩
    unfold stepGate
    dsimp only
    simp only [hop]
    rw [if_pos (hasConst_of_mem false _ hmem)]
  · simp only [usedInputs, hop] at hi
    simp only [pickC, hop] at hm
    have hmem : WVal.const true ∈ g.inputs.map (fun u => m.getD u (.const false)) :=
      List.mem_map.2 ⟨i, hi, hm⟩
    refine ⟨true, ?_⟩
    unfold stepGate
    dsimp only
    simp only [hop]
    rw [if_pos (hasConst_of_mem true _ hmem)]
  · simp only [usedInputs, hop] at hi
    simp only [pickC, hop] at hm
    cases hgin : g.inputs with
    | nil =>
      rw [hgin] at hi
      simp at hi
    | cons a tl =>
      rw [hgin] at hi
      have hia : i = a := by simpa using hi
      subst hia
      refine ⟨true, ?_⟩
      unfold stepGate
      dsimp only
      simp only [hop, hgin, List.map_cons, List.headD_cons, hm]
      first | rfl | simp

theorem reader_exists {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool) (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (C : Circuit) (hfan : FanInTwo C) (hev : ∀ x : Fin (n + 1) → Bool, C.eval (List.ofFn x) = f x) :
    ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val false) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i false x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i false x)) [] (initMap n i.val false) (initMap_simInv n i false x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.const false) with
  | const b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i false x1) = b := by
      rw [← hev (insertBit i false x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i false x2) = b := by
      rw [← hev (insertBit i false x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | wire out' =>
    by_contra hno
    push Not at hno
    have hmi : (initMap n i.val false).getD i.val (.const false) = .const false := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      have hfin : res.2.getD i.val (.const false) = .const false :=
        foldl_getD_pres n i.val _ C.gates ([], initMap n i.val false) (by simp [initMap]; omega) hmi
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

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∀ c : Bool, ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ c : Bool, ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  obtain ⟨pre, g0, post, hsplit, hi0, hpre⟩ :=
    exists_first_reader i.val C.gates (reader_exists f i hdep (hnc false) C hfan hev)
  have hgpre : ∀ g ∈ pre, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  have hg0 : ValidGateOp g0 := hgs g0 (by rw [hsplit]; simp)
  have hgpost : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  have hmi : (initMap n i.val (pickC g0)).getD i.val (.const false) = .const (pickC g0) := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
    simp [initMap]
  have hAlen : (pre.foldl (stepGate n) ([], initMap n i.val (pickC g0))).2.length = n + 1 + pre.length := by
    rw [foldl_map_length]
    simp [initMap]
  have hAi : (pre.foldl (stepGate n) ([], initMap n i.val (pickC g0))).2.getD i.val (.const false) = .const (pickC g0) :=
    foldl_getD_pres n i.val _ pre _ (by simp [initMap]; omega) hmi
  have hA1 : (pre.foldl (stepGate n) ([], initMap n i.val (pickC g0))).1.length ≤ pre.length := by
    have := foldl_stepGate_len_le n pre ([], initMap n i.val (pickC g0))
    simpa using this
  generalize hAdef : pre.foldl (stepGate n) ([], initMap n i.val (pickC g0)) = A at hAlen hAi hA1
  obtain ⟨A1, A2⟩ := A
  simp only at hAlen hAi hA1
  have hB1 : (stepGate n (A1, A2) g0).1.length = A1.length :=
    stepGate_drops_of_const_in n A1 A2 g0 hg0 i.val hi0 (pickC g0) hAi
  obtain ⟨b0, hb0⟩ := stepGate_const_of n A1 A2 g0 hg0 i.val hi0 hAi
  generalize hBdef : stepGate n (A1, A2) g0 = B0 at hB1 hb0
  obtain ⟨B1, B2⟩ := B0
  simp only at hB1 hb0
  have hBi : B2.getD i.val (.const false) = .const (pickC g0) := by
    rw [hb0, getD_of_lt_append _ _ _ i.val (by omega), hAi]
  have hBw : B2.getD (n + 1 + pre.length) (.const false) = .const b0 := by
    rw [hb0, list_getD_append_right]
    simp [hAlen]
  have hBlen : B2.length = n + 1 + pre.length + 1 := by
    rw [hb0]
    simp [hAlen]
  have hres : C.gates.foldl (stepGate n) ([], initMap n i.val (pickC g0)) = post.foldl (stepGate n) (B1, B2) := by
    rw [hsplit, List.foldl_append, List.foldl_cons, hAdef, hBdef]
  have hClen : C.gates.length = pre.length + 1 + post.length := by
    rw [hsplit]
    simp
    omega
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i (pickC g0) x)))
        (post.foldl (stepGate n) (B1, B2)).1 (post.foldl (stepGate n) (B1, B2)).2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i (pickC g0) x)) [] (initMap n i.val (pickC g0)) (initMap_simInv n i (pickC g0) x)
    rw [← hres]
    simpa [Circuit.wires] using h
  have hres1 : (post.foldl (stepGate n) (B1, B2)).1.length ≤ B1.length + post.length :=
    foldl_stepGate_len_le n post (B1, B2)
  have hresi : (post.foldl (stepGate n) (B1, B2)).2.getD i.val (.const false) = .const (pickC g0) :=
    foldl_getD_pres n i.val _ post (B1, B2) (by simp only; omega) hBi
  have hresw : (post.foldl (stepGate n) (B1, B2)).2.getD (n + 1 + pre.length) (.const false) = .const b0 :=
    foldl_getD_pres n _ _ post (B1, B2) (by simp only; omega) hBw
  cases hout : (post.foldl (stepGate n) (B1, B2)).2.getD C.output (.const false) with
  | const b =>
    rcases hnc (pickC g0) with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i (pickC g0) x1) = b := by
      rw [← hev (insertBit i (pickC g0) x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i (pickC g0) x2) = b := by
      rw [← hev (insertBit i (pickC g0) x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | wire out' =>
    have hdrop2 : (post.foldl (stepGate n) (B1, B2)).1.length + 2 ≤ C.gates.length := by
      by_cases h1 : ∃ g ∈ post, i.val ∈ usedInputs g
      · have h := foldl_stepGate_drops n post hgpost i.val (pickC g0) B1 B2 (by omega) hBi h1
        omega
      · by_cases h2 : ∃ g ∈ post, (n + 1 + pre.length) ∈ usedInputs g
        · have h := foldl_stepGate_drops n post hgpost (n + 1 + pre.length) b0 B1 B2 (by omega) hBw h2
          omega
        · exfalso
          push Not at h1 h2
          have houtB : C.output ≠ i.val := by
            intro e
            rw [e, hresi] at hout
            cases hout
          have houtW : C.output ≠ n + 1 + pre.length := by
            intro e
            rw [e, hresw] at hout
            cases hout
          rcases hdep with ⟨x0, hne⟩
          have hP := wires_eq_of_unused i.val pre hpre
            (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
            (by simp) (by simp; omega) (by
              intro k hk
              by_cases hkn : k < n + 1
              · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
                simp only [List.getElem_ofFn, insertBit, hk, dite_false]
              · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
          have hL0 := wires_length pre (List.ofFn (insertBit i false x0))
          have hL1 := wires_length pre (List.ofFn (insertBit i true x0))
          simp only [Circuit.wires, List.length_ofFn] at hL0 hL1
          have hQ := wires_eq_of_unused_set (fun k => k = i.val ∨ k = n + 1 + pre.length) post
            (by
              intro g hg u hu hb
              rcases hb with rfl | rfl
              · exact h1 g hg hu
              · exact h2 g hg hu)
            (pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) (List.ofFn (insertBit i false x0)) ++
              [g0.op.eval (g0.inputs.map fun u => (pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) (List.ofFn (insertBit i false x0))).getD u false)])
            (pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) (List.ofFn (insertBit i true x0)) ++
              [g0.op.eval (g0.inputs.map fun u => (pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) (List.ofFn (insertBit i true x0))).getD u false)])
            (by rw [List.length_append, List.length_append, hL0, hL1]; simp only [List.length_singleton])
            (by
              intro k hk
              simp only [List.length_append, List.length_singleton, hL0]
              rcases hk with rfl | rfl
              · omega
              · omega)
            (by
              intro k hk
              push Not at hk
              rw [list_getD_append_right, list_getD_append_right, hL0, hL1]
              split_ifs with ha hb
              · exact hP k hk.1
              · exact absurd hb hk.2
              · rfl)
          have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) := by
            unfold Circuit.eval Circuit.wires
            rw [hsplit, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons]
            exact hQ C.output (by
              intro hb
              rcases hb with hb | hb
              · exact houtB hb
              · exact houtW hb)
          rw [hev, hev] at hsame_ev
          exact hne hsame_ev
    have hC' : HasCircuitSize n (fun x => f (insertBit i (pickC g0) x)) (post.foldl (stepGate n) (B1, B2)).1.length := by
      refine ⟨⟨(post.foldl (stepGate n) (B1, B2)).1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i (pickC g0) x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub (pickC g0) _ hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega

namespace VH
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def Cand (m : ℕ) (S : Set ℕ) : Set ℕ :=
  {h | (∃ a ∈ S, h = a ^^^ m) ∨ (∃ a ∈ S, ∃ b ∈ S, h = a &&& b ∨ h = a ||| b)}

theorem Cand_mono {m : ℕ} {S S' : Set ℕ} (hs : S ⊆ S') : Cand m S ⊆ Cand m S' := by
  rintro h (⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hh⟩)
  · exact Or.inl ⟨a, hs ha, rfl⟩
  · exact Or.inr ⟨a, hs ha, b, hs hb, hh⟩

inductive Reach (m T : ℕ) : Set ℕ → ℕ → Set ℕ → Prop
  | here {X : Set ℕ} {s : ℕ} {S : Set ℕ} : T ∈ S → Reach m T X s S
  | add {X : Set ℕ} {s : ℕ} {S : Set ℕ} {g : ℕ} : g ∈ Cand m S → g ∉ X →
      Reach m T (insert g X) s (insert g S) → Reach m T X (s + 1) S

theorem Reach.mono {m T : ℕ} {X : Set ℕ} {s : ℕ} {S : Set ℕ} (h : Reach m T X s S) :
    ∀ {s' : ℕ}, s ≤ s' → Reach m T X s' S := by
  induction h with
  | here hT => intro s' _; exact .here hT
  | add hg hX _ ih =>
    intro s' hs
    obtain ⟨r, rfl⟩ : ∃ r, s' = r + 1 := ⟨s' - 1, by omega⟩
    exact .add hg hX (ih (by omega))

theorem Reach.exch {m T : ℕ} {X : Set ℕ} {s : ℕ} {S : Set ℕ} (h : Reach m T X s S) :
    ∀ g, g ∈ Cand m S → g ∉ X →
      (∃ s', s = s' + 1 ∧ Reach m T (insert g X) s' (insert g S)) ∨ Reach m T (insert g X) s S := by
  induction h with
  | here hT => intro g _ _; exact Or.inr (.here hT)
  | @add X s S h hh hX sub ih =>
    intro g hg hgX
    by_cases e : h = g
    · subst e; exact Or.inl ⟨s, rfl, sub⟩
    · have hg' : g ∈ Cand m (insert h S) := Cand_mono (Set.subset_insert _ _) hg
      have hgX' : g ∉ insert h X := by
        intro hc
        rcases Set.mem_insert_iff.1 hc with hc | hc
        · exact e hc.symm
        · exact hgX hc
      have hhX' : h ∉ insert g X := by
        intro hc
        rcases Set.mem_insert_iff.1 hc with hc | hc
        · exact e hc
        · exact hX hc
      rcases ih g hg' hgX' with ⟨s', rfl, r⟩ | r
      · left
        refine ⟨s' + 1, rfl, .add (Cand_mono (Set.subset_insert _ _) hh) hhX' ?_⟩
        rw [Set.insert_comm h g X, Set.insert_comm h g S]
        exact r
      · right
        refine .add hh hhX' ?_
        rw [Set.insert_comm h g X]
        exact r

def elemN (T : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun g _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq g T)) l

def hasT0 (m T g : ℕ) (L : List ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (List.rec (motive := fun _ => Bool) false
      (fun a _ ih => Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.lor g a) T)) true (Nat.beq (Nat.land g a) T)) L)
    true (Nat.beq (Nat.xor g m) T)

def hasT (m T g : ℕ) (L : List ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (hasT0 m T g L) (Nat.beq (Nat.xor g m) T))
      (hasT0 m T g L) (Nat.beq (Nat.land g T) g))
    (hasT0 m T g L) (Nat.beq (Nat.land T g) T)

def news (m g : ℕ) (L R : List ℕ) : List ℕ :=
  Nat.xor g m :: List.rec (motive := fun _ => List ℕ) R (fun a _ ih => Nat.land g a :: Nat.lor g a :: ih) L

def one (m T : ℕ) (last : Bool) (rec : List ℕ → List ℕ → Bool) (L : List ℕ) (g : ℕ) (R' : List ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (rec (g :: L) (news m g L R')) false (hasT m T g L))
          true (elemN g L))
        true (Nat.beq g m))
      true (Nat.beq g 0))
    (Bool.rec (motive := fun _ => Bool) true false (hasT m T g L))
    last

def step (m T : ℕ) (last : Bool) (rec : List ℕ → List ℕ → Bool) (L R : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun g R' ih => Bool.rec (motive := fun _ => Bool) false ih (one m T last rec L g R')) R

def noSol (m T : ℕ) (fuel : ℕ) : List ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → Bool) (fun _ _ => true)
    (fun s ih L R => Bool.rec (motive := fun _ => Bool) (step m T (Nat.beq s 1) ih L R) true (Nat.beq s 0)) fuel

def initR (m : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a L ih => news m a L ih) l

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem elemN_iff (T : ℕ) (l : List ℕ) : elemN T l = true ↔ T ∈ l := by
  induction l with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | cons g l ih =>
    have e : elemN T (g :: l) = Bool.rec (motive := fun _ => Bool) (elemN T l) true (Nat.beq g T) := rfl
    rw [e]
    by_cases h : g = T
    · subst h
      rw [Nat.beq_refl]
      exact ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
    · rw [beq_false_of_ne h]
      show elemN T l = true ↔ _
      rw [ih]
      exact ⟨fun h' => List.mem_cons_of_mem _ h', fun h' => by
        rcases List.mem_cons.1 h' with h' | h'
        · exact absurd h'.symm h
        · exact h'⟩

theorem elemN_false {T : ℕ} {l : List ℕ} (h : T ∉ l) : elemN T l = false := by
  cases hb : elemN T l
  · rfl
  · exact absurd ((elemN_iff T l).1 hb) h

theorem mem_news (m g : ℕ) (L R : List ℕ) (h : ℕ) :
    h ∈ news m g L R ↔ h = g ^^^ m ∨ (∃ a ∈ L, h = g &&& a ∨ h = g ||| a) ∨ h ∈ R := by
  have key : ∀ L : List ℕ, h ∈ (List.rec (motive := fun _ => List ℕ) R (fun a _ ih => Nat.land g a :: Nat.lor g a :: ih) L : List ℕ) ↔
      (∃ a ∈ L, h = g &&& a ∨ h = g ||| a) ∨ h ∈ R := by
    intro L
    induction L with
    | nil => exact ⟨fun h' => Or.inr h', fun h' => by
        rcases h' with ⟨a, ha, _⟩ | h'
        · cases ha
        · exact h'⟩
    | cons a L ih =>
      show h ∈ Nat.land g a :: Nat.lor g a :: _ ↔ _
      rw [List.mem_cons, List.mem_cons, ih]
      constructor
      · rintro (h' | h' | ⟨b, hb, h'⟩ | h')
        · exact Or.inl ⟨a, List.mem_cons_self, Or.inl h'⟩
        · exact Or.inl ⟨a, List.mem_cons_self, Or.inr h'⟩
        · exact Or.inl ⟨b, List.mem_cons_of_mem _ hb, h'⟩
        · exact Or.inr h'
      · rintro (⟨b, hb, h'⟩ | h')
        · rcases List.mem_cons.1 hb with rfl | hb
          · rcases h' with h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr (Or.inl ⟨b, hb, h'⟩))
        · exact Or.inr (Or.inr (Or.inr h'))
  show h ∈ Nat.xor g m :: _ ↔ _
  rw [List.mem_cons, key L]
  rfl

theorem hasT0_false (m T g : ℕ) (L : List ℕ) (h : hasT0 m T g L = false) :
    T ≠ g ^^^ m ∧ ∀ a ∈ L, T ≠ g &&& a ∧ T ≠ g ||| a := by
  have key : ∀ L : List ℕ, (List.rec (motive := fun _ => Bool) false
      (fun a _ ih => Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.lor g a) T)) true (Nat.beq (Nat.land g a) T)) L : Bool) = false →
      ∀ a ∈ L, T ≠ g &&& a ∧ T ≠ g ||| a := by
    intro L
    induction L with
    | nil => intro _ a ha; cases ha
    | cons b L ih =>
      intro hh a ha
      have hh' : Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false
          (fun a _ ih => Bool.rec (motive := fun _ => Bool)
            (Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.lor g a) T)) true (Nat.beq (Nat.land g a) T)) L)
          true (Nat.beq (Nat.lor g b) T)) true (Nat.beq (Nat.land g b) T) = false := hh
      cases h1 : Nat.beq (Nat.land g b) T
      · cases h2 : Nat.beq (Nat.lor g b) T
        · rw [h1, h2] at hh'
          rcases List.mem_cons.1 ha with rfl | ha
          · refine ⟨fun e => ?_, fun e => ?_⟩
            · rw [e] at h1; exact Bool.noConfusion ((Nat.beq_refl (g &&& a)).symm.trans h1)
            · rw [e] at h2; exact Bool.noConfusion ((Nat.beq_refl (g ||| a)).symm.trans h2)
          · exact ih hh' a ha
        · rw [h1, h2] at hh'; exact Bool.noConfusion hh'
      · rw [h1] at hh'; exact Bool.noConfusion hh'
  have h' : Bool.rec (motive := fun _ => Bool)
    (List.rec (motive := fun _ => Bool) false
      (fun a _ ih => Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.lor g a) T)) true (Nat.beq (Nat.land g a) T)) L)
    true (Nat.beq (Nat.xor g m) T) = false := h
  cases h0 : Nat.beq (Nat.xor g m) T
  · rw [h0] at h'
    refine ⟨fun e => ?_, key L h'⟩
    rw [e] at h0; exact Bool.noConfusion ((Nat.beq_refl (g ^^^ m)).symm.trans h0)
  · rw [h0] at h'; exact Bool.noConfusion h'

theorem and_and_left (g a : ℕ) : (g &&& a) &&& g = g &&& a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and]
  cases g.testBit i <;> cases a.testBit i <;> rfl

theorem and_or_left (g a : ℕ) : g &&& (g ||| a) = g := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases g.testBit i <;> cases a.testBit i <;> rfl

theorem hasT_false (m T g : ℕ) (L : List ℕ) (h : hasT m T g L = false) :
    T ≠ g ^^^ m ∧ ∀ a ∈ L, T ≠ g &&& a ∧ T ≠ g ||| a := by
  have h' : Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) false (hasT0 m T g L) (Nat.beq (Nat.xor g m) T))
      (hasT0 m T g L) (Nat.beq (Nat.land g T) g))
    (hasT0 m T g L) (Nat.beq (Nat.land T g) T) = false := h
  cases h1 : Nat.beq (Nat.land T g) T
  · cases h2 : Nat.beq (Nat.land g T) g
    · cases h3 : Nat.beq (Nat.xor g m) T
      · refine ⟨fun e => ?_, fun a _ => ⟨fun e => ?_, fun e => ?_⟩⟩
        · rw [e] at h3; exact Bool.noConfusion ((Nat.beq_refl (g ^^^ m)).symm.trans h3)
        · have e2 : Nat.land T g = T := by
            show T &&& g = T
            rw [e]; exact and_and_left g a
          rw [e2] at h1; exact Bool.noConfusion ((Nat.beq_refl T).symm.trans h1)
        · have e2 : Nat.land g T = g := by
            show g &&& T = g
            rw [e]; exact and_or_left g a
          rw [e2] at h2; exact Bool.noConfusion ((Nat.beq_refl g).symm.trans h2)
      · rw [h1, h2, h3] at h'; exact hasT0_false m T g L h'
    · rw [h1, h2] at h'; exact hasT0_false m T g L h'
  · rw [h1] at h'; exact hasT0_false m T g L h'

theorem one_eq (m T : ℕ) (rec : List ℕ → List ℕ → Bool) (L : List ℕ) (g : ℕ) (R' : List ℕ) :
    one m T false rec L g R' = (Nat.beq g 0 || (Nat.beq g m || (elemN g L || (!hasT m T g L && rec (g :: L) (news m g L R'))))) := by
  unfold one
  cases Nat.beq g 0 <;> cases Nat.beq g m <;> cases elemN g L <;> cases hasT m T g L <;> rfl

theorem one_last (m T : ℕ) (rec : List ℕ → List ℕ → Bool) (L : List ℕ) (g : ℕ) (R' : List ℕ) :
    one m T true rec L g R' = !hasT m T g L := by
  unfold one
  cases hasT m T g L <;> rfl

theorem step_cons (m T : ℕ) (last : Bool) (rec : List ℕ → List ℕ → Bool) (L : List ℕ) (g : ℕ) (R' : List ℕ) :
    step m T last rec L (g :: R') = (one m T last rec L g R' && step m T last rec L R') := by
  show Bool.rec (motive := fun _ => Bool) false (step m T last rec L R') (one m T last rec L g R') = _
  cases one m T last rec L g R' <;> rfl

theorem noSol_succ (m T s : ℕ) (L R : List ℕ) :
    noSol m T (s + 1) L R = (Nat.beq s 0 || step m T (Nat.beq s 1) (noSol m T s) L R) := by
  show Bool.rec (motive := fun _ => Bool) (step m T (Nat.beq s 1) (noSol m T s) L R) true (Nat.beq s 0) = _
  cases Nat.beq s 0 <;> rfl

theorem noSol_one (m T : ℕ) (L R : List ℕ) : noSol m T 1 L R = true := rfl

def SL (m : ℕ) (L : List ℕ) : Set ℕ := {x | x ∈ L ∨ x = 0 ∨ x = m}

theorem SL_cons (m g : ℕ) (L : List ℕ) : SL m (g :: L) = insert g (SL m L) := by
  ext x
  simp only [SL, Set.mem_ofPred_eq, Set.mem_insert_iff, List.mem_cons]
  tauto

theorem sub_and {a b m : ℕ} (ha : a &&& m = a) : (a &&& b) &&& m = a &&& b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => Nat.testBit x i) ha
  simp only [Nat.testBit_and] at h ⊢
  revert h; cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> simp

theorem sub_or {a b m : ℕ} (ha : a &&& m = a) (hb : b &&& m = b) : (a ||| b) &&& m = a ||| b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => Nat.testBit x i) ha
  have h' := congrArg (fun x => Nat.testBit x i) hb
  simp only [Nat.testBit_and, Nat.testBit_or] at h h' ⊢
  revert h h'; cases a.testBit i <;> cases b.testBit i <;> cases m.testBit i <;> simp

theorem sub_xor {a m : ℕ} (ha : a &&& m = a) : (a ^^^ m) &&& m = a ^^^ m := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => Nat.testBit x i) ha
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  revert h; cases a.testBit i <;> cases m.testBit i <;> simp

theorem or_full {a m : ℕ} (ha : a &&& m = a) : a ||| m = m := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => Nat.testBit x i) ha
  simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
  revert h; cases a.testBit i <;> cases m.testBit i <;> simp

theorem SL_sub {m : ℕ} {L : List ℕ} (hL : ∀ a ∈ L, a &&& m = a) : ∀ a ∈ SL m L, a &&& m = a := by
  intro a ha
  rcases ha with ha | ha | ha
  · exact hL a ha
  · rw [ha]; exact Nat.zero_and m
  · rw [ha]; exact Nat.and_self m

theorem cand_sub {m g : ℕ} {L : List ℕ} (hL : ∀ a ∈ L, a &&& m = a) (hg : g ∈ Cand m (SL m L)) : g &&& m = g := by
  rcases hg with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl | rfl⟩
  · exact sub_xor (SL_sub hL a ha)
  · exact sub_and (SL_sub hL a ha)
  · exact sub_or (SL_sub hL a ha) (SL_sub hL b hb)

theorem cand_step {m g : ℕ} {L R : List ℕ} {X : Set ℕ} (hg : g &&& m = g)
    (hX : SL m L ⊆ X) (h : ∀ c ∈ Cand m (SL m L), c ∈ X ∨ c ∈ R) :
    ∀ c ∈ Cand m (SL m (g :: L)), c ∈ insert g X ∨ c ∈ news m g L R := by
  have inX : ∀ {c : ℕ}, c ∈ SL m L → c ∈ insert g X ∨ c ∈ news m g L R :=
    fun hc => Or.inl (Set.mem_insert_of_mem g (hX hc))
  have isg : g ∈ insert g X ∨ g ∈ news m g L R := Or.inl (Set.mem_insert g X)
  have old : ∀ {c : ℕ}, c ∈ Cand m (SL m L) → c ∈ insert g X ∨ c ∈ news m g L R := by
    intro c hc
    rcases h c hc with h1 | h1
    · exact Or.inl (Set.mem_insert_of_mem g h1)
    · exact Or.inr ((mem_news m g L R c).2 (Or.inr (Or.inr h1)))
  have withg : ∀ {b : ℕ}, b ∈ SL m L →
      (g &&& b ∈ insert g X ∨ g &&& b ∈ news m g L R) ∧ (g ||| b ∈ insert g X ∨ g ||| b ∈ news m g L R) := by
    intro b hb
    rcases hb with hb | hb | hb
    · exact ⟨Or.inr ((mem_news m g L R _).2 (Or.inr (Or.inl ⟨b, hb, Or.inl rfl⟩))),
             Or.inr ((mem_news m g L R _).2 (Or.inr (Or.inl ⟨b, hb, Or.inr rfl⟩)))⟩
    · rw [hb, Nat.and_zero, Nat.or_zero]; exact ⟨inX (Or.inr (Or.inl rfl)), isg⟩
    · rw [hb, hg, or_full hg]; exact ⟨isg, inX (Or.inr (Or.inr rfl))⟩
  intro c hc
  rw [SL_cons] at hc
  rcases hc with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hc⟩
  · rcases Set.mem_insert_iff.1 ha with ha | ha
    · rw [ha]; exact Or.inr ((mem_news m g L R _).2 (Or.inl rfl))
    · exact old (Or.inl ⟨a, ha, rfl⟩)
  · rcases Set.mem_insert_iff.1 ha with ha | ha <;> rcases Set.mem_insert_iff.1 hb with hb | hb
    · rcases hc with hc | hc
      · rw [hc, ha, hb, Nat.and_self]; exact isg
      · rw [hc, ha, hb, Nat.or_self]; exact isg
    · rcases hc with hc | hc
      · rw [hc, ha]; exact (withg hb).1
      · rw [hc, ha]; exact (withg hb).2
    · rcases hc with hc | hc
      · rw [hc, hb, Nat.and_comm]; exact (withg ha).1
      · rw [hc, hb, Nat.or_comm]; exact (withg ha).2
    · exact old (Or.inr ⟨a, ha, b, hb, hc⟩)

theorem news_cand {m g : ℕ} {L R : List ℕ} (hR : ∀ c ∈ R, c ∈ Cand m (SL m L)) :
    ∀ c ∈ news m g L R, c ∈ Cand m (SL m (g :: L)) := by
  intro c hc
  rw [SL_cons]
  rcases (mem_news m g L R c).1 hc with hc | ⟨a, ha, hc | hc⟩ | hc
  · exact Or.inl ⟨g, Set.mem_insert g _, hc⟩
  · exact Or.inr ⟨g, Set.mem_insert g _, a, Set.mem_insert_of_mem g (Or.inl ha), Or.inl hc⟩
  · exact Or.inr ⟨g, Set.mem_insert g _, a, Set.mem_insert_of_mem g (Or.inl ha), Or.inr hc⟩
  · exact Cand_mono (Set.subset_insert _ _) (hR c hc)

theorem noSol_sound (m T : ℕ) : ∀ (s : ℕ) (L R : List ℕ) (X : Set ℕ),
    (∀ a ∈ L, a &&& m = a) → (∀ c ∈ R, c ∈ Cand m (SL m L)) → SL m L ⊆ X → T ∉ X → T ∉ R →
    (∀ c ∈ Cand m (SL m L), c ∈ X ∨ c ∈ R) → noSol m T s L R = true → ¬ Reach m T X s (SL m L) := by
  intro s
  induction s with
  | zero =>
    intro L R X _ _ hSX hTX _ _ _ hr
    cases hr with
    | here hT => exact hTX (hSX hT)
  | succ s ih =>
    intro L R X hL hR hSX hTX hTR hC hns hr
    rw [noSol_succ] at hns
    by_cases hs0 : s = 0
    · subst hs0
      cases hr with
      | here hT => exact hTX (hSX hT)
      | add hg hgX sub =>
        cases sub with
        | here hT =>
          rcases Set.mem_insert_iff.1 hT with hT | hT
          · rcases hC _ hg with h1 | h1
            · exact hgX h1
            · exact hTR (hT ▸ h1)
          · exact hTX (hSX hT)
    · rw [beq_false_of_ne hs0, Bool.false_or] at hns
      have key : ∀ (R : List ℕ) (X : Set ℕ), (∀ c ∈ R, c ∈ Cand m (SL m L)) → SL m L ⊆ X → T ∉ X → T ∉ R →
          (∀ c ∈ Cand m (SL m L), c ∈ X ∨ c ∈ R) → step m T (Nat.beq s 1) (noSol m T s) L R = true →
          ¬ Reach m T X (s + 1) (SL m L) := by
        intro R
        induction R with
        | nil =>
          intro X _ hSX hTX _ hC _ hr
          cases hr with
          | here hT => exact hTX (hSX hT)
          | add hg hgX _ =>
            rcases hC _ hg with h1 | h1
            · exact hgX h1
            · cases h1
        | cons g R' ihR =>
          intro X hR hSX hTX hTR hC hst hr
          rw [step_cons, Bool.and_eq_true] at hst
          obtain ⟨h1, h2⟩ := hst
          have hgc : g ∈ Cand m (SL m L) := hR g List.mem_cons_self
          have hTg : T ≠ g := fun e => hTR (e ▸ List.mem_cons_self)
          have hTR' : T ∉ R' := fun h => hTR (List.mem_cons_of_mem _ h)
          have hR' : ∀ c ∈ R', c ∈ Cand m (SL m L) := fun c hc => hR c (List.mem_cons_of_mem _ hc)
          by_cases hgX : g ∈ X
          · refine ihR X hR' hSX hTX hTR' (fun c hc => ?_) h2 hr
            rcases hC c hc with h | h
            · exact Or.inl h
            · rcases List.mem_cons.1 h with h | h
              · exact Or.inl (h ▸ hgX)
              · exact Or.inr h
          · have hg0 : g ≠ 0 := fun e => hgX (hSX (Or.inr (Or.inl e)))
            have hgm : g ≠ m := fun e => hgX (hSX (Or.inr (Or.inr e)))
            have hgL : g ∉ L := fun e => hgX (hSX (Or.inl e))
            obtain ⟨hT1, hchild⟩ : hasT m T g L = false ∧ noSol m T s (g :: L) (news m g L R') = true := by
              cases hb1 : Nat.beq s 1
              · rw [hb1, one_eq, beq_false_of_ne hg0, beq_false_of_ne hgm, elemN_false hgL] at h1
                simp only [Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h1
                exact h1
              · rw [hb1, one_last] at h1
                have hs1 : s = 1 := Nat.eq_of_beq_eq_true hb1
                refine ⟨by simpa using h1, ?_⟩
                rw [hs1]; exact noSol_one m T _ _
            have hgsub : g &&& m = g := cand_sub hL hgc
            have hTX' : T ∉ insert g X := by
              intro hc
              rcases Set.mem_insert_iff.1 hc with hc | hc
              · exact hTg hc
              · exact hTX hc
            rcases hr.exch g hgc hgX with ⟨s', hs', r⟩ | r
            · obtain rfl : s' = s := by omega
              refine ih (g :: L) (news m g L R') (insert g X) ?_ (news_cand hR') ?_ hTX' ?_ ?_ hchild
                (by rw [SL_cons]; exact r)
              · intro a ha
                rcases List.mem_cons.1 ha with ha | ha
                · rw [ha]; exact hgsub
                · exact hL a ha
              · rw [SL_cons]; exact Set.insert_subset_insert hSX
              · intro hc
                obtain ⟨hT2, hT3⟩ := hasT_false m T g L hT1
                rcases (mem_news m g L R' T).1 hc with hc | ⟨a, ha, hc | hc⟩ | hc
                · exact hT2 hc
                · exact (hT3 a ha).1 hc
                · exact (hT3 a ha).2 hc
                · exact hTR' hc
              · have hC' : ∀ c ∈ Cand m (SL m L), c ∈ insert g X ∨ c ∈ R' := by
                  intro c hc
                  rcases hC c hc with h | h
                  · exact Or.inl (Set.mem_insert_of_mem g h)
                  · rcases List.mem_cons.1 h with h | h
                    · exact Or.inl (h ▸ Set.mem_insert g X)
                    · exact Or.inr h
                have := cand_step (g := g) (R := R') hgsub (hSX.trans (Set.subset_insert g X)) hC'
                intro c hc
                have h3 := this c hc
                rwa [Set.insert_eq_of_mem (Set.mem_insert g X)] at h3
            · refine ihR (insert g X) hR' (hSX.trans (Set.subset_insert g X)) hTX' hTR' (fun c hc => ?_) h2 r
              rcases hC c hc with h | h
              · exact Or.inl (Set.mem_insert_of_mem g h)
              · rcases List.mem_cons.1 h with h | h
                · exact Or.inl (h ▸ Set.mem_insert g X)
                · exact Or.inr h
      exact key R X hR hSX hTX hTR hC hns hr

theorem initR_spec (m : ℕ) : ∀ L : List ℕ, (∀ a ∈ L, a &&& m = a) →
    (∀ c ∈ initR m L, c ∈ Cand m (SL m L)) ∧ (∀ c ∈ Cand m (SL m L), c ∈ SL m L ∨ c ∈ initR m L) := by
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨fun c hc => (by cases hc), ?_⟩
    intro c hc
    left
    have h0 : (0 : ℕ) ∈ SL m [] := Or.inr (Or.inl rfl)
    have hm : m ∈ SL m [] := Or.inr (Or.inr rfl)
    have cases2 : ∀ {a : ℕ}, a ∈ SL m [] → a = 0 ∨ a = m := by
      intro a ha
      rcases ha with ha | ha | ha
      · cases ha
      · exact Or.inl ha
      · exact Or.inr ha
    rcases hc with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hc⟩
    · rcases cases2 ha with ha | ha
      · rw [ha, Nat.zero_xor]; exact hm
      · rw [ha, Nat.xor_self]; exact h0
    · rcases cases2 ha with ha | ha <;> rcases cases2 hb with hb | hb <;> rcases hc with hc | hc <;> rw [hc, ha, hb]
      · rw [Nat.and_self]; exact h0
      · rw [Nat.or_self]; exact h0
      · rw [Nat.zero_and]; exact h0
      · rw [Nat.zero_or]; exact hm
      · rw [Nat.and_zero]; exact h0
      · rw [Nat.or_zero]; exact hm
      · rw [Nat.and_self]; exact hm
      · rw [Nat.or_self]; exact hm
  | cons a L ih =>
    intro hL
    have hL' : ∀ x ∈ L, x &&& m = x := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    obtain ⟨h1, h2⟩ := ih hL'
    have e : initR m (a :: L) = news m a L (initR m L) := rfl
    rw [e]
    refine ⟨news_cand h1, ?_⟩
    have := cand_step (g := a) (R := initR m L) (X := SL m L) (hL a List.mem_cons_self) (Set.Subset.refl _) h2
    intro c hc
    rw [SL_cons]
    exact this c hc

theorem noSol_top (m T s : ℕ) (L : List ℕ) (hL : ∀ a ∈ L, a &&& m = a) (hT : T ∉ SL m L) (hTR : T ∉ initR m L)
    (h : noSol m T s L (initR m L) = true) : ¬ Reach m T (SL m L) s (SL m L) :=
  noSol_sound m T s L (initR m L) (SL m L) hL (initR_spec m L hL).1 (Set.Subset.refl _) hT hTR
    (initR_spec m L hL).2 h

def enc (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | N + 1 => enc w N ||| (if w N then 2 ^ N else 0)

theorem enc_testBit (w : ℕ → Bool) : ∀ N i, (enc w N).testBit i = (decide (i < N) && w i) := by
  intro N
  induction N with
  | zero => intro i; simp [enc]
  | succ N ih =>
    intro i
    have h2 : (if w N then 2 ^ N else 0).testBit i = (decide (N = i) && w N) := by
      by_cases hw : w N = true <;> simp [hw, Nat.testBit_two_pow]
    simp only [enc, Nat.testBit_or, ih, h2]
    rcases Nat.lt_trichotomy i N with h | h | h
    · have h3 : ¬ N = i := by omega
      have h4 : i < N + 1 := by omega
      simp [h, h3, h4]
    · subst h; simp
    · have h3 : ¬ N = i := by omega
      have h4 : ¬ i < N + 1 := by omega
      have h5 : ¬ i < N := by omega
      simp [h3, h4, h5]

theorem enc_true (N : ℕ) : enc (fun _ => true) N = 2 ^ N - 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [enc_testBit, Nat.testBit_two_pow_sub_one, Bool.and_true]

theorem enc_false (N : ℕ) : enc (fun _ => false) N = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [enc_testBit, Bool.and_false, Nat.zero_testBit]

theorem enc_and (a b : ℕ → Bool) (N : ℕ) : enc (fun r => a r && b r) N = enc a N &&& enc b N := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, enc_testBit, enc_testBit, enc_testBit]
  cases decide (i < N) <;> cases a i <;> cases b i <;> rfl

theorem enc_or (a b : ℕ → Bool) (N : ℕ) : enc (fun r => a r || b r) N = enc a N ||| enc b N := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, enc_testBit, enc_testBit, enc_testBit]
  cases decide (i < N) <;> cases a i <;> cases b i <;> rfl

theorem enc_not (a : ℕ → Bool) (N : ℕ) : enc (fun r => !a r) N = enc a N ^^^ (2 ^ N - 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, enc_testBit, enc_testBit, Nat.testBit_two_pow_sub_one]
  cases decide (i < N) <;> cases a i <;> rfl

theorem enc_sub (a : ℕ → Bool) (N : ℕ) : enc a N &&& (2 ^ N - 1) = enc a N := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, enc_testBit, Nat.testBit_two_pow_sub_one]
  cases decide (i < N) <;> cases a i <;> rfl

theorem getD_mem_SL (m : ℕ) (L : List ℕ) (k : ℕ) : L.getD k 0 ∈ SL m L := by
  by_cases hk : k < L.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right; left
    exact List.getD_eq_default _ _ (by omega)

theorem getD_snoc {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

abbrev GateOk (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem gate_table (N m : ℕ) (hm : m = 2 ^ N - 1) (g : Gate) (hg : GateOk g)
    (W : ℕ → List Bool) (L : List ℕ) (hinv : ∀ k, L.getD k 0 = enc (fun r => (W r).getD k false) N) :
    enc (fun r => g.op.eval (g.inputs.map fun i => (W r).getD i false)) N ∈ SL m L ∨
    enc (fun r => g.op.eval (g.inputs.map fun i => (W r).getD i false)) N ∈ Cand m (SL m L) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  have tbS : ∀ k, enc (fun r => (W r).getD k false) N ∈ SL m L := fun k => hinv k ▸ getD_mem_SL m L k
  have h0 : (0 : ℕ) ∈ SL m L := Or.inr (Or.inl rfl)
  have hfull : 2 ^ N - 1 ∈ SL m L := Or.inr (Or.inr hm.symm)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hop hlen ⊢
  rcases hop with rfl | rfl | rfl
  ·
    match ins, hlen with
    | [], _ =>
      left
      simp only [GateOp.eval, List.map_nil, List.all_nil]
      rw [enc_true]; exact hfull
    | [a], _ =>
      left
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
      exact tbS a
    | [a, b], _ =>
      right
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
      rw [enc_and]
      exact Or.inr ⟨_, tbS a, _, tbS b, Or.inl rfl⟩
    | _ :: _ :: _ :: _, h => exact absurd h (by simp)
  ·
    match ins, hlen with
    | [], _ =>
      left
      simp only [GateOp.eval, List.map_nil, List.any_nil]
      rw [enc_false]; exact h0
    | [a], _ =>
      left
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
      exact tbS a
    | [a, b], _ =>
      right
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
      rw [enc_or]
      exact Or.inr ⟨_, tbS a, _, tbS b, Or.inr rfl⟩
    | _ :: _ :: _ :: _, h => exact absurd h (by simp)
  ·
    match ins, hlen with
    | [], _ =>
      left
      simp only [GateOp.eval, List.map_nil, List.headD_nil, Bool.not_false]
      rw [enc_true]; exact hfull
    | a :: rest, _ =>
      right
      simp only [GateOp.eval, List.map_cons, List.headD_cons]
      rw [enc_not, ← hm]
      exact Or.inl ⟨_, tbS a, rfl⟩

theorem reach_of_gates (N m T : ℕ) (hm : m = 2 ^ N - 1) :
    ∀ (gs : List Gate), (∀ g ∈ gs, GateOk g) →
    ∀ (W : ℕ → List Bool) (L : List ℕ) (len : ℕ),
      (∀ r, (W r).length = len) → L.length = len →
      (∀ k, L.getD k 0 = enc (fun r => (W r).getD k false) N) →
      (∃ k, enc (fun r => (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (W r)).getD k false) N = T) →
      Reach m T (SL m L) gs.length (SL m L) := by
  intro gs
  induction gs with
  | nil =>
    intro _ W L len _ _ hinv hT
    obtain ⟨k, hk⟩ := hT
    simp only [List.foldl_nil] at hk
    exact .here (hk ▸ hinv k ▸ getD_mem_SL m L k)
  | cons g gs ih =>
    intro hgs W L len hW hL hinv hT
    have hg : GateOk g := hgs g List.mem_cons_self
    have hgs' : ∀ g' ∈ gs, GateOk g' := fun g' h' => hgs g' (List.mem_cons_of_mem _ h')
    have htab := gate_table N m hm g hg W L hinv
    generalize htg : enc (fun r => g.op.eval (g.inputs.map fun i => (W r).getD i false)) N = tg at htab
    have hinv' : ∀ k, (L ++ [tg]).getD k 0 =
        enc (fun r => (W r ++ [g.op.eval (g.inputs.map fun i => (W r).getD i false)]).getD k false) N := by
      intro k
      rw [getD_snoc]
      have e : (fun r => (W r ++ [g.op.eval (g.inputs.map fun i => (W r).getD i false)]).getD k false) =
          fun r => if k < len then (W r).getD k false else if k = len then g.op.eval (g.inputs.map fun i => (W r).getD i false) else false := by
        funext r
        rw [getD_snoc, hW r]
      rw [e, hL]
      split_ifs with h1 h2
      · exact hinv k
      · exact htg.symm
      · exact (enc_false N).symm
    have hrec := ih hgs' (fun r => W r ++ [g.op.eval (g.inputs.map fun i => (W r).getD i false)]) (L ++ [tg]) (len + 1)
      (fun r => by simp [hW r]) (by simp [hL]) hinv' (by simpa [List.foldl_cons] using hT)
    have hSL : SL m (L ++ [tg]) = insert tg (SL m L) := by
      ext x
      simp only [SL, Set.mem_ofPred_eq, Set.mem_insert_iff, List.mem_append, List.mem_singleton]
      tauto
    rw [hSL] at hrec
    by_cases hin : tg ∈ SL m L
    · rw [Set.insert_eq_of_mem hin] at hrec
      exact hrec.mono (by simp)
    · rcases htab with h | h
      · exact absurd h hin
      · exact .add h hin hrec

def rowIn (n r : ℕ) : Fin n → Bool := fun i => r.testBit i.val

def inTabs (n N : ℕ) : List ℕ := (List.range n).map fun i => enc (fun r => r.testBit i) N

theorem base_lower (n N m s T : ℕ) (L0 : List ℕ) (fn : (Fin n → Bool) → Bool)
    (hm : m = 2 ^ N - 1) (hL0 : L0 = inTabs n N) (hT : enc (fun r => fn (rowIn n r)) N = T)
    (hT0 : T ≠ 0) (hTm : T ≠ m) (hTL : elemN T L0 = false) (hTR : s = 0 ∨ elemN T (initR m L0) = false)
    (hs : noSol m T s L0 (initR m L0) = true) :
    ∀ t : ℕ, HasCircuitSize n fn t → s + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  by_contra hlt
  have hlen : C.gates.length ≤ s := by
    have : C.size ≤ t := hsz
    unfold Circuit.size at this
    omega
  have hsub : ∀ a ∈ L0, a &&& m = a := by
    intro a ha
    rw [hL0] at ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
    rw [hm]; exact enc_sub _ N
  have hTS : T ∉ SL m L0 := by
    intro h
    rcases h with h | h | h
    · have := (elemN_iff T L0).2 h
      rw [hTL] at this; exact Bool.noConfusion this
    · exact hT0 h
    · exact hTm h
  have hinv0 : ∀ k, L0.getD k 0 = enc (fun r => (List.ofFn (rowIn n r)).getD k false) N := by
    intro k
    rw [hL0]
    by_cases hk : k < n
    · rw [List.getD_eq_getElem _ _ (by simp [inTabs]; exact hk)]
      simp only [inTabs, List.getElem_map, List.getElem_range]
      congr 1
      funext r
      rw [List.getD_eq_getElem _ _ (by simp; exact hk)]
      simp [rowIn]
    · rw [List.getD_eq_default _ _ (by simp [inTabs]; omega)]
      have e : (fun r => (List.ofFn (rowIn n r)).getD k false) = fun _ => false := by
        funext r
        exact List.getD_eq_default _ _ (by simp; omega)
      rw [e, enc_false]
  have hout : enc (fun r => (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (List.ofFn (rowIn n r))).getD C.output false) N = T := by
    have e : (fun r => (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (rowIn n r))).getD C.output false) = fun r => fn (rowIn n r) := by
      funext r
      exact hev (rowIn n r)
    rw [e]; exact hT
  have hreach := reach_of_gates N m T hm C.gates hfan (fun r => List.ofFn (rowIn n r)) L0 n
    (fun r => by simp) (by rw [hL0]; simp [inTabs]) hinv0 ⟨C.output, hout⟩
  rcases hTR with hs0 | hTR
  · subst hs0
    cases hreach.mono hlen with
    | here hT' => exact hTS hT'
  · have hTR' : T ∉ initR m L0 := by
      intro h
      have := (elemN_iff T (initR m L0)).2 h
      rw [hTR] at this; exact Bool.noConfusion this
    exact noSol_top m T s L0 hsub hTS hTR' hs (hreach.mono hlen)

def nxt (m T p s : ℕ) (L R : List ℕ) : Bool ⊕ (ℕ × List ℕ × List ℕ) :=
  match s with
  | 0 => .inl true
  | s' + 1 =>
    bif Nat.beq s' 0 then .inl true else
    match R.drop p with
    | [] => .inl true
    | g :: R' =>
      bif Nat.beq s' 1 then .inl (!hasT m T g L)
      else bif (Nat.beq g 0 || (Nat.beq g m || elemN g L)) then .inl true
      else bif hasT m T g L then .inl false
      else .inr (s', g :: L, news m g L R')

def chk (m T : ℕ) : List ℕ → ℕ → List ℕ → List ℕ → Bool
  | [], s, L, R => noSol m T s L R
  | p :: rest, s, L, R =>
    match nxt m T p s L R with
    | .inl b => b
    | .inr st => chk m T rest st.1 st.2.1 st.2.2

def cnt (m T : ℕ) : List ℕ → ℕ → List ℕ → List ℕ → ℕ
  | [], _, _, R => R.length
  | p :: rest, s, L, R =>
    match nxt m T p s L R with
    | .inl true => 0
    | .inl false => 1
    | .inr st => cnt m T rest st.1 st.2.1 st.2.2

theorem step_of_drop (m T : ℕ) (last : Bool) (rec : List ℕ → List ℕ → Bool) (L : List ℕ) : ∀ R : List ℕ,
    (∀ p g R', R.drop p = g :: R' → one m T last rec L g R' = true) → step m T last rec L R = true := by
  intro R
  induction R with
  | nil => intro _; rfl
  | cons g R' ih =>
    intro h
    rw [step_cons, Bool.and_eq_true]
    exact ⟨h 0 g R' rfl, ih (fun p g' R'' hd => h (p + 1) g' R'' (by simpa using hd))⟩

theorem chk_single (m T p s : ℕ) (L R : List ℕ) (hs : Nat.beq s 0 = false) (g : ℕ) (R' : List ℕ)
    (hd : R.drop p = g :: R') (h : chk m T [p] (s + 1) L R = true) :
    one m T (Nat.beq s 1) (noSol m T s) L g R' = true := by
  have e : chk m T [p] (s + 1) L R =
      (match nxt m T p (s + 1) L R with
       | .inl b => b
       | .inr st => noSol m T st.1 st.2.1 st.2.2) := rfl
  rw [e] at h
  have e2 : nxt m T p (s + 1) L R =
      (bif Nat.beq s 1 then .inl (!hasT m T g L)
       else bif (Nat.beq g 0 || (Nat.beq g m || elemN g L)) then .inl true
       else bif hasT m T g L then .inl false
       else .inr (s, g :: L, news m g L R')) := by
    simp only [nxt, hs, hd, Bool.cond_false]
  rw [e2] at h
  cases hb1 : Nat.beq s 1
  · rw [hb1] at h
    rw [one_eq]
    revert h
    cases Nat.beq g 0 <;> cases Nat.beq g m <;> cases elemN g L <;> cases hasT m T g L <;> simp
  · rw [hb1] at h
    rw [one_last]
    simpa using h

theorem chk_split (m T : ℕ) : ∀ (path : List ℕ) (s : ℕ) (L R : List ℕ) (n : ℕ),
    cnt m T path s L R ≤ n → (∀ p < n, chk m T (path ++ [p]) s L R = true) → chk m T path s L R = true := by
  intro path
  induction path with
  | nil =>
    intro s L R n hn h
    show noSol m T s L R = true
    cases s with
    | zero => rfl
    | succ s =>
      rw [noSol_succ]
      cases hs : Nat.beq s 0
      · rw [Bool.false_or]
        apply step_of_drop
        intro p g R' hd
        have hp : p < R.length := by
          by_contra hc
          rw [List.drop_eq_nil_of_le (by omega)] at hd
          cases hd
        exact chk_single m T p s L R hs g R' hd (h p (lt_of_lt_of_le hp hn))
      · rfl
  | cons p rest ih =>
    intro s L R n hn h
    have e : chk m T (p :: rest) s L R =
        (match nxt m T p s L R with
         | .inl b => b
         | .inr st => chk m T rest st.1 st.2.1 st.2.2) := rfl
    have ec : cnt m T (p :: rest) s L R =
        (match nxt m T p s L R with
         | .inl true => 0
         | .inl false => 1
         | .inr st => cnt m T rest st.1 st.2.1 st.2.2) := rfl
    have e' : ∀ q, chk m T ((p :: rest) ++ [q]) s L R =
        (match nxt m T p s L R with
         | .inl b => b
         | .inr st => chk m T (rest ++ [q]) st.1 st.2.1 st.2.2) := fun _ => rfl
    rw [e]
    rw [ec] at hn
    cases hx : nxt m T p s L R with
    | inl b =>
      cases b with
      | true => rfl
      | false =>
        rw [hx] at hn
        have hn' : 1 ≤ n := hn
        have h0 := h 0 (by omega)
        rw [e', hx] at h0
        exact h0
    | inr st =>
      rw [hx] at hn
      refine ih st.1 st.2.1 st.2.2 n hn (fun q hq => ?_)
      have hq' := h q hq
      rw [e', hx] at hq'
      exact hq'

theorem fl0 {P : ℕ → Prop} : ∀ q < 0, P q := fun q h => absurd h (Nat.not_lt_zero q)

theorem fls {P : ℕ → Prop} {n : ℕ} (h : ∀ q < n, P q) (hn : P n) : ∀ q < n + 1, P q := by
  intro q hq
  rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h1 | h1
  · exact h q h1
  · exact h1 ▸ hn

end VH

def vL4 : List ℕ := [43690, 52428, 61680, 65280]
def vR4 : List ℕ := VH.initR 65535 vL4
def b0_fn (x : Fin 4 → Bool) : Bool := (32775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_15 : VH.chk 65535 32775 [15] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_14 : VH.chk 65535 32775 [14] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_13 : VH.chk 65535 32775 [13] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_12 : VH.chk 65535 32775 [12] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_11 : VH.chk 65535 32775 [11] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_10 : VH.chk 65535 32775 [10] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_9 : VH.chk 65535 32775 [9] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_8 : VH.chk 65535 32775 [8] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_7 : VH.chk 65535 32775 [7] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_6 : VH.chk 65535 32775 [6] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_5 : VH.chk 65535 32775 [5] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_4 : VH.chk 65535 32775 [4] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_3 : VH.chk 65535 32775 [3] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_2 : VH.chk 65535 32775 [2] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_1 : VH.chk 65535 32775 [1] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_23 : VH.chk 65535 32775 [0, 23] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_22 : VH.chk 65535 32775 [0, 22] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_21 : VH.chk 65535 32775 [0, 21] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_20 : VH.chk 65535 32775 [0, 20] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_19 : VH.chk 65535 32775 [0, 19] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_18 : VH.chk 65535 32775 [0, 18] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_17 : VH.chk 65535 32775 [0, 17] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_16 : VH.chk 65535 32775 [0, 16] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_15 : VH.chk 65535 32775 [0, 15] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_14 : VH.chk 65535 32775 [0, 14] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_13 : VH.chk 65535 32775 [0, 13] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_12 : VH.chk 65535 32775 [0, 12] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_11 : VH.chk 65535 32775 [0, 11] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_10 : VH.chk 65535 32775 [0, 10] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_9 : VH.chk 65535 32775 [0, 9] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_8 : VH.chk 65535 32775 [0, 8] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_7 : VH.chk 65535 32775 [0, 7] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_6 : VH.chk 65535 32775 [0, 6] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_5 : VH.chk 65535 32775 [0, 5] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_4 : VH.chk 65535 32775 [0, 4] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_3 : VH.chk 65535 32775 [0, 3] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_2 : VH.chk 65535 32775 [0, 2] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_1 : VH.chk 65535 32775 [0, 1] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0_0 : VH.chk 65535 32775 [0, 0] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c_0 : VH.chk 65535 32775 [0] 6 vL4 vR4 = true :=
  VH.chk_split 65535 32775 [0] 6 vL4 vR4 24 (by decide +kernel)
    ((VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fl0) b0_c_0_0) b0_c_0_1) b0_c_0_2) b0_c_0_3) b0_c_0_4) b0_c_0_5) b0_c_0_6) b0_c_0_7) b0_c_0_8) b0_c_0_9) b0_c_0_10) b0_c_0_11) b0_c_0_12) b0_c_0_13) b0_c_0_14) b0_c_0_15) b0_c_0_16) b0_c_0_17) b0_c_0_18) b0_c_0_19) b0_c_0_20) b0_c_0_21) b0_c_0_22) b0_c_0_23) : ∀ q < 24, VH.chk 65535 32775 ([0] ++ [q]) 6 vL4 vR4 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_c : VH.chk 65535 32775 [] 6 vL4 vR4 = true :=
  VH.chk_split 65535 32775 [] 6 vL4 vR4 16 (by decide +kernel)
    ((VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fl0) b0_c_0) b0_c_1) b0_c_2) b0_c_3) b0_c_4) b0_c_5) b0_c_6) b0_c_7) b0_c_8) b0_c_9) b0_c_10) b0_c_11) b0_c_12) b0_c_13) b0_c_14) b0_c_15) : ∀ q < 16, VH.chk 65535 32775 ([] ++ [q]) 6 vL4 vR4 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b0_lower : ∀ t : ℕ, HasCircuitSize 4 b0_fn t → 7 ≤ t :=
  VH.base_lower 4 16 65535 6 32775 vL4 b0_fn (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (Or.inr (by decide +kernel)) b0_c

def b1_fn (x : Fin 4 → Bool) : Bool := (49159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_15 : VH.chk 65535 49159 [15] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_14 : VH.chk 65535 49159 [14] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_13 : VH.chk 65535 49159 [13] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_12 : VH.chk 65535 49159 [12] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_11 : VH.chk 65535 49159 [11] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_10 : VH.chk 65535 49159 [10] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_9 : VH.chk 65535 49159 [9] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_8 : VH.chk 65535 49159 [8] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_7 : VH.chk 65535 49159 [7] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_6 : VH.chk 65535 49159 [6] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_5 : VH.chk 65535 49159 [5] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_4 : VH.chk 65535 49159 [4] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_3 : VH.chk 65535 49159 [3] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_2 : VH.chk 65535 49159 [2] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_1 : VH.chk 65535 49159 [1] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_23 : VH.chk 65535 49159 [0, 23] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_22 : VH.chk 65535 49159 [0, 22] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_21 : VH.chk 65535 49159 [0, 21] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_20 : VH.chk 65535 49159 [0, 20] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_19 : VH.chk 65535 49159 [0, 19] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_18 : VH.chk 65535 49159 [0, 18] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_17 : VH.chk 65535 49159 [0, 17] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_16 : VH.chk 65535 49159 [0, 16] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_15 : VH.chk 65535 49159 [0, 15] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_14 : VH.chk 65535 49159 [0, 14] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_13 : VH.chk 65535 49159 [0, 13] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_12 : VH.chk 65535 49159 [0, 12] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_11 : VH.chk 65535 49159 [0, 11] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_10 : VH.chk 65535 49159 [0, 10] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_9 : VH.chk 65535 49159 [0, 9] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_8 : VH.chk 65535 49159 [0, 8] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_7 : VH.chk 65535 49159 [0, 7] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_6 : VH.chk 65535 49159 [0, 6] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_5 : VH.chk 65535 49159 [0, 5] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_4 : VH.chk 65535 49159 [0, 4] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_3 : VH.chk 65535 49159 [0, 3] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_2 : VH.chk 65535 49159 [0, 2] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_1 : VH.chk 65535 49159 [0, 1] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0_0 : VH.chk 65535 49159 [0, 0] 6 vL4 vR4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c_0 : VH.chk 65535 49159 [0] 6 vL4 vR4 = true :=
  VH.chk_split 65535 49159 [0] 6 vL4 vR4 24 (by decide +kernel)
    ((VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fl0) b1_c_0_0) b1_c_0_1) b1_c_0_2) b1_c_0_3) b1_c_0_4) b1_c_0_5) b1_c_0_6) b1_c_0_7) b1_c_0_8) b1_c_0_9) b1_c_0_10) b1_c_0_11) b1_c_0_12) b1_c_0_13) b1_c_0_14) b1_c_0_15) b1_c_0_16) b1_c_0_17) b1_c_0_18) b1_c_0_19) b1_c_0_20) b1_c_0_21) b1_c_0_22) b1_c_0_23) : ∀ q < 24, VH.chk 65535 49159 ([0] ++ [q]) 6 vL4 vR4 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_c : VH.chk 65535 49159 [] 6 vL4 vR4 = true :=
  VH.chk_split 65535 49159 [] 6 vL4 vR4 16 (by decide +kernel)
    ((VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fls (VH.fl0) b1_c_0) b1_c_1) b1_c_2) b1_c_3) b1_c_4) b1_c_5) b1_c_6) b1_c_7) b1_c_8) b1_c_9) b1_c_10) b1_c_11) b1_c_12) b1_c_13) b1_c_14) b1_c_15) : ∀ q < 16, VH.chk 65535 49159 ([] ++ [q]) 6 vL4 vR4 = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1_lower : ∀ t : ℕ, HasCircuitSize 4 b1_fn t → 7 ≤ t :=
  VH.base_lower 4 16 65535 6 49159 vL4 b1_fn (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) (Or.inr (by decide +kernel)) b1_c

def f0 (x : Fin 5 → Bool) : Bool := (3222601791 : ℕ).testBit (tableIndex x)
theorem e1 : (fun x : Fin 4 → Bool => f0 (insertBit ⟨0, by omega⟩ true x)) = b0_fn := by
  funext x
  revert x
  decide +kernel
theorem l0 : ∀ t : ℕ, HasCircuitSize 5 f0 t → 8 ≤ t := by
  have h := size_ge_add_one_of_restrict f0 ⟨0, by omega⟩ true
    ⟨(fun q : Fin 4 => (8 : ℕ).testBit q.val), by decide +kernel⟩
    ⟨(fun q : Fin 4 => (0 : ℕ).testBit q.val), (fun q : Fin 4 => (3 : ℕ).testBit q.val), by decide +kernel⟩
    7 (by rw [e1]; exact fun t' h' => Nat.le_trans (show 7 ≤ 7 by decide) (b0_lower t' h'))
  exact h
def f1 (x : Fin 5 → Bool) : Bool := (4027908159 : ℕ).testBit (tableIndex x)
theorem e2 : (fun x : Fin 4 → Bool => f1 (insertBit ⟨0, by omega⟩ true x)) = b1_fn := by
  funext x
  revert x
  decide +kernel
theorem l1 : ∀ t : ℕ, HasCircuitSize 5 f1 t → 8 ≤ t := by
  have h := size_ge_add_one_of_restrict f1 ⟨0, by omega⟩ true
    ⟨(fun q : Fin 4 => (8 : ℕ).testBit q.val), by decide +kernel⟩
    ⟨(fun q : Fin 4 => (0 : ℕ).testBit q.val), (fun q : Fin 4 => (3 : ℕ).testBit q.val), by decide +kernel⟩
    7 (by rw [e2]; exact fun t' h' => Nat.le_trans (show 7 ≤ 7 by decide) (b1_lower t' h'))
  exact h
def f2 (x : Fin 6 → Bool) : Bool := (18014402027060203519 : ℕ).testBit (tableIndex x)
theorem e3 : (fun x : Fin 5 → Bool => f2 (insertBit ⟨0, by omega⟩ false x)) = f0 := by
  funext x
  revert x
  decide +kernel
theorem e4 : (fun x : Fin 5 → Bool => f2 (insertBit ⟨0, by omega⟩ true x)) = f1 := by
  funext x
  revert x
  decide +kernel
theorem l2 : ∀ t : ℕ, HasCircuitSize 6 f2 t → 10 ≤ t := by
  have h := size_ge_add_two_of_restrict f2 ⟨0, by omega⟩
    ⟨(fun q : Fin 5 => (28 : ℕ).testBit q.val), by decide +kernel⟩
    (fun c => by
      cases c
      · exact ⟨(fun q : Fin 5 => (0 : ℕ).testBit q.val), (fun q : Fin 5 => (6 : ℕ).testBit q.val), by decide +kernel⟩
      · exact ⟨(fun q : Fin 5 => (0 : ℕ).testBit q.val), (fun q : Fin 5 => (6 : ℕ).testBit q.val), by decide +kernel⟩)
    8
    (fun c => by
      cases c
      · rw [e3]; exact fun t' h' => Nat.le_trans (show 8 ≤ 8 by decide) (l0 t' h')
      · rw [e4]; exact fun t' h' => Nat.le_trans (show 8 ≤ 8 by decide) (l1 t' h'))
  exact h
def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [0, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [1, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [2, 3], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [4, 5], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [4, 7], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [6, 8], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.and [9, 11], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [8, 10], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.not [13], PEqualNP.CircuitLowerBounds.Gate.mk PEqualNP.CircuitLowerBounds.GateOp.or [12, 14]] 15
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 f2 10 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
end PEqualNP.Outside.V_meta_126096__k10

theorem PEqualNP.Outside.V_meta_126096__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014402027060203519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014402027060203519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_126096__k10.upper, PEqualNP.Outside.V_meta_126096__k10.l2⟩
