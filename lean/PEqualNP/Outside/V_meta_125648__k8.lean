import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125648__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (18432383184835422890 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (0xfaccff00 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (0xcaf0 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (0xbc : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [7, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [10, 12]⟩], 13⟩
def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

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
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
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

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upper : HasCircuitSize 6 f_0 8 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

theorem eq_0_0_0 : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_0_0 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_0_1 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel

def rows_3 : List ℕ := [0,1,2,3,4,5,6,7]
def F_3 : List (List ℕ) := enc2 3 4 (rowFun 3 f_3) rows_3
def c_Kw_3 : List Nat := [
0x10001e30001e20000001e11541e007f1020a30000000000001df1de0001dd1dc0a20c907e0000000001db0001530000001011000660ff0001da1520fe0000c80a10fd0000001d90000000fc1d81510000000001d70001d60c70c60000001d51500001d414f0a014e01401f03103600700f02800400501001e,
0x10000d10d00cf00016000010815f1ef15e1ee0000000000a706b05d03b1ed0000000001ec0000001eb0001ea1e91e810706a05605505c0000000001e70000001e60a615d1060000690ce0680cd0541050000001e50cc00000004b1041e415c0000a50cb0ca0a400015b00015a15915815710315606704a155,
0x10000ab1681f61671130000001f51121110000000001f40000d50170000aa0001661651f30001f20000000000001f10000000001f011000008101b16410f0000d400000010e00010d10c0000000000000000800d300006d0111630a90d200010b00000010a02b00000000000000010906c16216105704c0a8,
0x10002012001ff0001700001fe1fd1fc00006e0000da0d900000000000000000000000011a1190000000000000000000000000000000001181170001160000000000000001fb00000016f0d816e00000016d1fa1f90000d711500000000000000000016c16b0000000001f80000001140d61f700016a000169,
0x120e04100000000000000020d00020c00002c17b12000017a00000000000000000000000000011f11e11d00008217920b0000700ae20a00000020900000000000000017817705e00017620806f17500000017400000000000000020717304d0002060ad20511c20411b0000000002031720ac2020db000171,
0x121e12318000021d21c21b00000000000000012221a12100000000008500000000008400000000000000000000000001200000000000000021921800000000017f00000000000000000000000017e00b00017d00000021717c00000021608300021500000000000000021421300a00021200000021121020f,
0x10000de12508818e00000000018d0dd00018c22e00022d18b0000000000000b122c0b000000000022b04208700000000022a18a0860000000af1890dc00012418822900022800022700000000000000000000018700022622518622400022318500000000000022200022100000018418322021f182181000,
0x112800023600000012700019800005f0001260750000e400007403c0002352340000e307323323219700003707200008b0000002310712300000000001960001950000000000e208a0000890430e100000022f0000000000000000000000000e01940b31930001921911900b20df00000000000018f000000,
0x100024403e00000000002101906100024300000000000008d0b504500024203200000000001801500012c00000004f02919b00000000002d24100003d03812b0000000e700024000023f23e23d00019a0000e60b400004e02019923c0e500000000000000023b00023a23906023823708c00012a000129044,
0x103300019f0e905825725600000000019e00000025525425300025200000000000000025100000000000025000024f00000000000000024e00000000000000024d00024c00000019d24b00000024a08f00024900000000000008e0e80000b624800002201307600000024700024600000000000019c245062,
0x12630000000000000ef0bf0be1351a60590790930bd0bc0bb0ee2621a513400026100000000013326025f25e0ba0b90b80ed1a40ec0000000000001321a31a21a113109225d13025c02e25b04825a2590eb04707812f0ea04602425812e02a1a00260910900500630b707703f01d00901a00012d01c023016,
0x10000000000000001ad0000000000000000000000000000000000000000000f10951ac0c01382740000000942732721ab1aa0000000001a91370f00002710002700000000001a81361a726f00000000000000000000000005126e26d26c26b26a269000000000000000000268267000266265000264000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000277276275,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002780000000000000000000000000000000000000000001af1ae0000000000000000000000000000000000000000000000000000000000000f2000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000
]
noncomputable def c_K_3 : List Nat := unpack 12 c_Kw_3
def c_P_3 : List Nat := [
0x104850e05740b24c00026900b04850e05740b19c00026700704850e2570001c91af04850e12d00011f05104850e05740b19c26624000006d00c25440424920c0db40724b0060e822422d40924a4a802302801b24407140b19d4ca04504a03e2722474ec0e906c09040d2564032534012523ff24f00050f048,
0x111d12f11b02d4ca04511f12d06d02950f19f3bf20e1c920d3bc20b0004ed1bd1b009050e05740b25506d24800027403304850e05740b19d00027300509050e05740b25106d24500027013809050e05740b25006d24300026e00209050e05740b24e06d24200026c02609050e05740b24d06d24100026a001,
0x125b11b02d4ca0450004ed02e0351150cf1131a931002c06e00306b0210690201bd1b027300526e00226700711926711726511d12f11b02d4ca04511f12d06d02950f19f3c62173c317b1c92133be20f0004ed1bf2780ce31002c11203506e00306901706b04e26a00126900b267007119266117264115263,
0x126a1bd26911c1a64ed02e1c91af50f0480001c600002e4ec08f0001a502f02e4ec04f0000fb00d02e4ec06200004b0240d011603531002c1151aa1131a906e00306b0210690173c62183bf2101c014d1c325a1190474a80231bf2781bd1b027300526a0012670071c91af11f05106d00c1c725c11d12f1c5,
0x11300b30150070320030843551f50004a82012030041571b203015b16c1591f91571f800015c3620950131a30ee1a10be4ed0b61a520119f20019d1ff19b1fe00004c3990f92790ee1a20130f80061a502f0fb00d4ed02e1a10ea0f704600004c0f00f20f419a19c19e4a91b114d1c526d1c326c1c126b1bf,
0x120219d17119b2090f51ee0f315d0f11ed3982302ee07039a2312f01963a423b2fa0e42fd23c0460040fb04f4ed03e04b23f04923e00024504c2472512523a713a0a00ae0272b70ae0ad13500801d0b11a20b30150070320030843551670004a820120d00415615913914f2ad17f0ac02700801d0b11a10af,
0x10501590d51571681c600004b02427300526a00104d13750f0e94ed0454cb0234a919e35911335716900011d0b215b0f70091b30270b10c70af1a70ad1352b70ae00801d0030843550aa15a0301591391571b20052293620952020cb2000a420f10720c06a15d0220b30150070320f60064a91b10f927919f,
0x10f113b0131a30ee1a10be1a502f4ed02e00004c19a19c19e0f91b40270af14e0ad09f2aa1200b113100401d0091b30b30150070320030843550aa2000a400011d4a815b2ef0f727a0040470e40490e32fb06a2f206820d0ae2041822b60c72af1d52500d42490d20b00270af1a70ad13531c0b531504406e,
0x103327300526e00226c02626a00126900b50f0250b301500703236216c35c16b11f06b31016100011d2454a815b27b00404b2360491290470702f60552ef0ca00024504c24c0f513d00404b1250490e30470702f20cc2ef0c900024504c2480f313c00404b2350491260470702f40a52ef0a300024504c24a,
0x11510ad0fd2b908500201d00518520f1072091062fd23d2f71290480040470700b11312ef27a0091b30f60060f91b419f11e19d11d19b11c0f513d0f313c0f113b3a713a2531122500d424d10f24b10d2490d224610904d0f031f08e31c0b531906131706031504431212b06e0501c60000fb00d04b024274,
0x12202071e62f512600024824a0f70062b100835935b04927e0040471960490e32f20682f10cb04b12520418220317f2af0c52ac14f00004c2472480f70ad00927d0301591a21571a115d0220004a815a0b11b501d00308536209515d0220051890091210072192b80fd2ab09f0004a820020e0ad27c0270af,
0x127300527013826e00226c02626a00126900b50f02515d0220b301511f06b31016100011d2454a82801200041392000a420c06a2ee0702fa0e404600404927e35a1f73580d535516715803015709100927d15d02200703204b1252b01d62ab09f00024504c24724824a2510f74a815a0ad27f01d005221003,
0x120d0ae20a2260081a01580301571302b60a02b51d80ae0270ad27f0f60060f91b419f11e19d11d19b11c0f513d0f313c0f113b3a713a2531122500d424f1f124d10f24b10d2490d224610904d0f031f08e31c0b531b24631906131706031504431212b06e0500b11b515b27b1c60000fb00d04b024274033,
0x10f90381b119f11e19d11d19b11c0f513d0f313c0f113b3a713a2531122500d424d10f24b10d2490d224610904d0f031f08e31c0b531906131706031504431212b06e0504a82801c600027403327300526e00226c02626a00126900b50f02511f06b24416000031111d13e0040470e404923a2fb06a2f81eb,
0x100419f0bb19d0ba19b0ed1a508f4ed03e04703b04b0712f30670001a022324424904c0f51b701319f0ac19d06e1a30da39908a39c0743a008b04800419b1331a508f4ed03e04703b04b0712f705b2f30530001a022324424924d04c0f11b60131a30ee1a10be19f0bd19d13419b1a51a502f4ed02e00004c,
0x127300527013826e00226c02626a0011c61a64cb02d0fb04f4ed03e04b07111d1603100560000d417e0f61a011b22306924404c28200f0270420250412d80492cd06500022302822e02a0d128100e0d11de0cf1dd0000d40d60d22d209601e17d1fd17b1fc1791fb00017e1803841b80da39908a1a2013048,
0x10001c43114a928301e17d0d717b16d3760af02600f0250411790eb2cd0fe0ce00e0d128102b0de2d209622f0160d30f131d0751a30da3c601139908a25001f0480040472382fa03a2f91ea0f20060f11b60f51b724e17e24c00a24800922810b3c419b3c20203160b43be01718101c0d70080290190f9038,
0x10270b11d90af1510ad0fd0000b22b80520060f91050f50ca0f30c90f10a32f305e2ee03604c28224800922601024502b3be0173140143bb12a06800306f09322204b06b03711a03511d13e1c60000fb00d26a0012670071190471a10ea0f704617f0770d512e06d02950f02511f06b1170d01150cf1130ce,
0x109700f02b26f0270af0250412cd06500002822337617a0d128601e17d27617b2751792740d000e18101c0d70080d313f0cf1ac4cb0230004a822922b00515b0af0d417e28501e17d0b917b0b81790b718101c02b0df2d407e0004ca22b17e0d313f0060fb1030f70a40f50ca0f10a30000f20f82002ef284,
0x150f0e94ed03e24d04324903b04b0712450701c511f1c31792f705b2f30532ef0a30002232013ba1be0f10472870351130ce11d13e31002c26700711f05111b0931192721172711151aa0001c41c21be1c006f1b90060fb1030f50ca0f30c90f10a30000f60f82ef05900e0d30ff0cf0fe0000d60d00d42cd,
0x108a1c511f1c31790480040472873bb17a1c600026e00226a00126900b06d00c04b0712f004a00022320104c2441be0f12880351150d31170d111310811b0561190a731803d31403131302831103711d05006a00306f1b91c12160690173c300a3bf0091c600026e00226a00126900b26700711f05106d00c,
0x12230280d602a23020f38528a00404908a04703b3981702f30671a01b70f40060f12881bf17b04d0362480093c20203be0172ef0591c600026e00226a0010fb04f4ed03e04b0710002232012440690f60f20f82891b624c00a2480093c20203be01706800306f1b906b04e1c120c3bc0401a1170246072399,
0x115f2271052f305e02b0bf2fd0e625208324800911d0503c808d31e0e731801806f0603160b43140143be01718101c0d700802901904c0381c600027403326e00226c02626a00111f0514cb25850f0e94ed0760fb1032ee1e30002230690f928b00e0d31590d11580cf1570d515a2db19402400f027195000,
0x118101c02901900022317e4ca02a0d128e01e17d0d717b16d3760af1790eb02600f0250410ce00e2cd09718101c0d700802901900022317e4ca02a0d20d40d028d11f1c426e3bb17a1a30da1c600039908a0002230f84ca11a04924428c16f17e1b838528a20e1101180351150d311b0101170d111310a231,
0x10224a919e35c22235821d0002052090b200309803015b0d615911415716815d0224a90e836112300721c35721a0002020b220c00528f01e17b0b81790b717d0b90d228d0d50f20d128e18101c00022317e4ca02a14001e17d25f17b25e17925d18101c00017e4ca0d50f20d717c01e37628617b0ec1791a3,
0x107e2d10a12cd0ff00022a0f804c11b0d32910060f30540f70690f50670f10530f90380fb00d2f604304d05e2f203b00022620824d2490472900562220b031103706a00302a00f06f04426a00126700706d02950f0250250dc11f07f31406c00002811b0682cc2d00262270c003015916a15b1131571f615d,
0x129025101124c00a2480092470403c70213c203d3be0313bd04e06a00306f02c20911931104b17e01e37f19022304117d0b902400f02b1243150102270c00690181c60001a502f0fb00d04b02427300526e00226a00126900b26700706d00c17b0b81790b74ed04518101c4cb01b0290b202719131901a2d4,
0x12cf18a02600f02b0b022f01622502a22305631d01231302831103702901927300526900b2670070d72604cb0234a90e802518f0072252091190002cc17f22b37e11b06b29205d1a20133a008b1a10582f70690f600619b0ab0f104a19f06f19d0ad0f505c0f303a39b0e22f10723a504d2fb01f048004047,
0x10d80d30660d10491791fa0cf15218101c0d70083830882d904202b18b37922c2cf18a0004ca02722e2240340403bd19a1c600026900b2460e239a11a31202a0001a311b0690492251ba0113c70751c600027300525004d3a408131c0160000491a311b06922f0f300e0d30660d10490cf1520d51322d9042,
0x10341c600004b02427403326e00226a00126900b0fb2624ed04518101c0d70084cb01b02b0e10290893830882d90423a51780001a311b06902722e1bb0060f91050f70680fb00d0f51a80f31360f10ef2f305e00022724919a19e19c20504d2930f217f1320004ca02a0d503913217e01e0d400e17d0d917b,
0x10150070db0f90380460044a907720d06d04d29320811820411717e01e19b11b37e19237a18d2470401790eb2d50a22d107d39c17222a01a2260103bd19a31202a39a11a0491ba25208324c00a2480093c808d3c20203180183140143be0170ce00e17d0d917b0d80d30660d104919f06f19d0ad0d5039224,
0x125101124c00a3c808d3c70753c202006800306b0122b80521c600027403327300526e00206d02950f02515d0220b30150070323a408111f1f331c0160004a811b04706e0f72051a322f29401d00908600528f20e15e2031e40f60060f50670f30540f105b0030982b80522f203b2f12322fc1992f60430b3,
0x10220070320031222b31502af0c50004a82052090080ad1bc0911560300ac02715b0d61591140b10c70af0a015d0220b30153611232b71870004a800800520c2950911560300ac02715b0d61591140b10c70af0a03611232b718700401d00908600309820e15e20d0a62080692fc1992fb1982f6043252083,
0x10af0c615d0220b301535d1852b32233591812af1800004a80082042080050f400e0d30a10d11010cf0a22d00dc2d40b102400f0d50390d70080290190004ca02622722b02a03f0301571301591a00ae0270b11b515d0220b30150004a80080ac15a0c103015b11315916a35821e35c22400401d15709115d,
0x12971310b002715a0c10b30150004a80080ae0ac0c21002cc0c02010840690e73550aa31f1f423122f2da15a20e08515a0c10ad0fc2b80523620952740330290194cb12c15d0220b30152d10dd0090ae2b62270d71562d81020004a811b22702b0260d520d0032960911560300ac02715b16b0b10fb1590d5,
0x14cb01b2d80e10290892d10dd0004a811b22e22702b0990aa15a0303541201570912ab09f2001000ac0c22cc0c01590d50af0c60690183591812af18031901a22b0df2d41532080f400401d2051dc00329626e0020092730290194cb12c15d0220070322d10dd0d715620c1550004a811b22702b2d90260d5,
0x122403402600f06f0440d503926e00226a00126900b06d02950f02518101c0d70084cb01b0b30150290890250dc11f07f31406c0d10c80004a802a2d011b22e22714101d0052950070db0004a820c00200807901a22b0df3180182d407e0680c02cd0970d200e0d52970cf1540270420d10c826e0020d7008,
0x10d70084cb01b15d0220070320290872270dc0d10c800011b0d231802504d0f84a80d42d01bd0270b10fb0af0c60ad0fc2b31862af1832b618800807900309820811837e19222a01a3180182d50a220d06d2041170680030ce00e17e01e06b02817b0d80d306617d11617911531202a3830882d904237a18d,
0x100201d1591391571b20050f40091372000a420c06a2091062050682020cb0f60592fa0e52f705f2f305e2f02342ee03625101124c00a24800924704024502b3c70213c203d3be0313bd04e3bb03c06a00306f02c31104b2230410690143150102cd0971c600027300526e00226a00126900b26700706d00c,
0x13830e02ee03625101122f01624502b3c702131d0123bb03c06a00306f02c31104b17e01e2230412d804917b0ec1791a32cd0650d000e0cf07d0690182d01bd0d50391c600027300526e00226700706d00c18101c0d70084cb01b0290b222b08000011b0d231802517c04d0f84a802a2980aa35408415a030,
0x100322e0e006f02c2d804931104b0d000e22322a3820d93770d70cf07d06901817c2982d01bd0d503927300526e00226700706d00c0d70084cb01b0290b222b08000011b0d231802504d0f84a802a29a1192081df17e2700d400e0d11010cf0a22d41930000d60d222a37e02b29906a20d06d0f60592fa0e5,
0x100706d00c0d70084cb01b0290b231901a00011b0d222a02504d1be00306b03c06f02c3ba02b31104b2231402440362ef0590f704617f0770690184a829a1c600026e00226700706d00c4cb01b0290b222b08000011b0d231802502a04d0f829c19037e2992d41930000d60d222a02502b29b01231c01606a,
0x11a00130f104a19f06f0f303a19d06e19b1741a305d2f10723a504d2fb01f3a008b0480040f90381a508f0fb04f4ed03e04704304b2330f505500022a04c24625024d2f61420362ef15b24502b2230563bb03c31103706a00306f0931c517c3c217d24c2372f71e70690180f829c02b29b1c600026e002267,
0x109922a01a2260100271bb22f0f331801831401406800306f29e06b0213c60113be2121c600027300526e00226a00106d00c4cb02325001f2480e30004a82fb2f311b1a304929f06c31504422621126a0011c409300011b3bf06f29e0790031840091212b31502ab09f0004a820920020c0ad29d0580f6006,
0x126c02626a0014a904600011b0690f70630853620952b805200201d0050f415d0220b301500703220f1072091062050680091374a90462fd0e62f705f2f305e00022724924d2530f704d2a003f02b09922a01a2260103180183140140271bb26e00226a0014cb01b02908900011b0694a81a322e1bf03f02b,
0x14a81a30490692a10060f30540f50670f10530fb00d2f60432f203b0000f62490f824d04707a0cd2052942f203b0460040490f322e1bf1a20131a105804d2a022601025208324c00a24800919f07819d09219b0bc3c808d3c202006f0603160b43140143be0171c60001a502f04b0244ed02e27403326e002,
0x124d2271c10270b10fb0af0c60ad0fc2b31862af1832b61880080790030980b30150004a820c20520909a09902a03f02703422f01622a01a22502a31d01231803d31302806a00306902006f04427300526e00226a00126900b4cb02306d02950f02511f07f31406c00011b2274a83c21c01bf22f0f300011b,
0x10f30540f105b2d804917b0ec17d1161791150f90382f61420d000e37a18c04d1be0d30a10cf07d22b03f0d503902400f0270342d014102b09922f01622502a2510112470403c702131d0123bd04e31302818101c0d70080290191c60001a502f0fb00d04b02427300526900b4ed0454cb02300011b4a806b,
0x120c17f37e11b06b22b2a204d04800404d03625101124502b3c70213bb03c2ef0591c60002730052670070f90bd0f707804b0624ed0b63a406f1a51773a020700006b04619f1430131a305d1a11753a012804600404901f19f0bb19d0ba19b0ed2fa05c0f40060f706920909a20d06d2041173830e017e01e,
0x107804614324c00a19e0133c203d1a305d31901a22b2a21c600026e0024cb0230fb04f4ed0b61a517719d06e19b17437f1180004a81a020820c17f3a111b06b2a30e12d915502a00f0d400e02703422f01622502a0d30ff0d10650cf0fe31d0123130282cc29227300526900b0d700802901902518f0004ca,
0x10080f70631c600026e00226c02626a0014cb25900006911b1a30f503804d05f2f61e800024d22b0f91c30060f10ef0f51a80f313604c00404707a24c00a2480093c20203be0171c60000fb00d04b02426e00226a0010000690f619a19e19c0480f81c20060f50bb0f30540f105b04d05f2f60430f90bd0f7,
0x11a104920525014407d0ce00e0d10492d01410d70084cb01b0290892d904200011b2274a80d40d202a02722e1c40de2d209602a03f0d313f02703417f0770d512e2251ba22f0f34a82a10481c219d06e19f0ac19b11b3a017639c1720f91c322a01a22810b22601024c00a3c20203180183160b43140140d7,
0x13be0171a30f50f70631c60001a502f0fb00d4ed02e27300526e00226a00100006911b19e19c19a1450a10d21c402603f0d50392d014102b0994cb01b02908900011b22722b4a822e1c505b2f608b3a117520909a0f000620d20a0f505c0f303a4a90ea0fb04f4ed03e04b0b33a504d2fb01f00024d0f60f8,
0x11042f004a00024d04619a3a00f11470a52f512704c1330f00060f50ed0f31a40fb04f4ed0b61a520339a0ab00024b0f60f819b1460530f00062f20740f505c0f303a39d2052fb01f2051442510113c707531c0160481c222e1c50f90be4a90ea22a01a22601024c00a2480091a00133c2020318018314014,
0x10624ed0760fb15c2f20cc00006911b0f309b0e604c2612fc15d0f20060f114704707a25208324c00a2480093c808d3c20203be01719b0ab1c600027403326e00226a0010f91340f70920f50ba0fb04f4ed0b63a106e1a520639c20439b17100006911b19d14800404d0ef04b0624ed07604908b2f705b0fb,
0x104917f0773830882d90424a81c422f01602603f31d07502b0de3c60112d209625004d0d51ae0d30f10480040470733a406f0f90bd39d0ac22a01a22810b22601004d1362480093180183160b43140143be01719e14518101c0d700819d1481a30f51c600027300526e00226c02626a00119b1a44cb02d04b,
0x106b04e3c02153bc0401c600026c02626900b06d00c24a1262460722f40a52f004a00004911b0680f11c60742f305339d0ac0f00060f50bb19e14519b14624a0822480093c008c3be0170f70631c60000fb00d4ed02e26c02626a00100019c0f80f204c04911b0692a40eb0ce00e17801e17d0d917b0d80d1,
0x122b08022910c22204b31906131706031002c0d70080290190d503926e00226c02626700702b0944cb02d0000f804c11b06f06408031906122a17c1c409306e00306b0213c60113c217d1c600027300526e00206d00c25001f24c1292fa05c2f605500004911b0680f51c710c3170602282141c409306e003,
0x104911b0f700e0d11010cf0a20000d60d40d22d50f60cd2f207420509a24800920d0a62080693be0312fb01f2f608b31501039d04c2271c125101124c00a3c70213c203d1c600027300526e00226a0014a90463a105d31901a00004911b0f71a306b22a2a50650d00972cc04102400f02718e2d20960d3291,
0x104c2271c53a017622a2a51a201302703419f07819b0bc4a904620d0a61a10582fb01f22f01622502a2230562510110f60063c702131d01231302831103706a0030d700802901906f0640f51c70f11c60692a41c60001a502f0fb00d4ed02e27300526a00126900b26700706d00c4cb02d00019c0f80f204c,
0x10170f309b19d1480f706306800306b1c124c00a06f0643c21c01c600004b02426a00106d02950f02511f07f31406c00011b4a80f804c2270c30690f607a2f60430000f820824d2490471c80650d00972cc0b002a00f0250b12d50f60d50f20d313f17f2a320909a2040cd2f20742480093be03131501039d,
0x104c19f0ac19b11b0f50670f105339c0732f203b2480090460043be03106a0030690140490f706f06417e0f21c60001a502f0fb00d04b02426a00106d00c4cb01b02908731501000011b0d52260f804c19c0f22a700f02704202b18b2d80662cf1da00002802422422e0d32a607a0460042480090490f73be,
0x10f70920f50ba22f01619c2a70f32a82510112480093c702131d0123be03106a00306901406f0641c60000fb00d27300526a00106d00c4ed0454cb01b02908731501000011b0d52260f804c2a907339d04c0460041a21ae04b0b304901f2fa03a0004ca0d52262502490f804c0f32a82771a00130f60061a3,
0x102a0391c60000fb00d27300506d00c4cb02300011b4a80d52ab03804d0bf00002b0f91c90680f60592f305e2ee03624800924502b3be0313bb03c06a0032041db2d012406f09406901404c2a902a0391c600026a00126700706d00c4cb01b02908731501000011b0d52260f82aa1ad0f00061a31783a40ad,
0x106b00011b02b3112ad0970d10650000d60d42cd09c03624502b2ef0593bb12a0f706306800306b0371c600026700706f0940f90bf06d02950f02511f06b00011b02b04d3112ac1ad0f00060f309b1a30f50f70630680030f505506b0122f705f24c00a31c01604c0c33c21c022e0992262aa06f0940f91c9,
0x10d70080290193bb12a02b05a0d507b0f309b0f70631c60002670074cb02d31005600011b2230f80692ae0b02cd09c2230560d70080d507b3112ad4cb02d00011b02b05a2ab4a912e00011b0d507b0143150100680032270c34a928306b0371c526804d2ac0f91c926a00126700706f09406d02950f02511f,
0x12af02600f0250412cd09c0d700802901906b03702b05a0d507b2670074cb02d06d02950f02511f06b31005600011b22309d07e0d20962d51912d318e22b08022910c3190613170600d70080d503926e00226c02602b0944cb02d00011b02706f2af0af37716e02600f0250412cd09c20128924502b17e140,
0x103b2f30530fb1042f004a00011b06824904c0f11490550f40062f705f0f10ef04c0c319b1460f91c324c00a22a01a24a0822260103c20203180183c008c3140140f309b0f706306800306f02c31104b22309d1c60000fb00d26e00226c02626a00126700706d00c00011b4a806a1ca28b0f82ae06800306f,
0x124800924502b3bb03c17e01e3be0310690142ef0591c60000fb00d04b02426a00126700717d0b917b0b81790b718101c4cb01b02b1240290873150102d10a100011b06b2260d30f80f62b00040491c704b0624ed07604703b0fb1e92f60552f306700011b06824904c0f514a0040491c604b0624ed076047,
0x104d0f92a60250e022f01622502a38206d31d01231302817e01e17d0b902b05a27300526900b17b0b81790b718101c0290194cb12c2d80660d71e02d407e00011b06b20d0d31cb03804d0362ef15b0002222440f90f807304600439d04c04929f2f20cc1a20f12fa03a0f20064a90770f514a0f114904d036,
0x10001a502f0fb00d04b02426a0012670074ed0454cb02300011b4a80f22b10b12d50f622a1be02400f0d31cb02703420c06a0f605922f01622502a2ee0362fa0e50f90f825101124502b3c702131d0123130283bb03c0d700802901922309d02b05a0d507b1c600027300526900b2670074cb02d00011b06b,
0x10290190f22b104d0f906a1ca22309d02b05a0d507b1c600004b02427300526e00226a00126900b2670074cb02300011b4a80c407304600439d04c0490f71a20131a105819f07819d09219b0bc0f60060f514a0f11492480093be0310690143150102270c30f90f824502b3bb03c04d0f906a1ca22309d1c6,
0x100526e00226a00126900b06d00c0d70084cb01b02908722706c00011b0f804c3141cc0b12d50f622a01a0d30f131803d1a304c3c300a39c07324d04324800902400f0460043be03102703404901f22f01631501022502a2f70542fa03a2270c30f90f825101124502b3c702131d0123130283bb03c0d7008,
0x131406c2fa03a2f70540fb15c2f20cc00011b04c2270f32b203d3c300a31901a24d14222b0b12f705402400f0f20060270340f514a0f114925101122f01624704022502a2d50f62480093c702131d0123bd04e3130280d32b03be0310f704606a0030690144a80c402b05a0d507b06f0641c60000fb00d273,
0x100027300526e00226900b4cb02d04b0624ed0760fb10400011b04c2272f62f106b2b303d3c300a31901a24d04322b03f04600402703404901f22f01622502a2510113c702131d01231302806a00302b05a06f06406909b0f90381c600027300526e00226900b4cb02d06d02950f02504b0624ed07611f07f,
0x12480090490f73c20203be01719d14806800306b2b32f004a0f00060f32b22260100f70463141cc4a80c406f0641c60000fb00d04b02426e00226a00106d00c0f505500011b0f804c2f62b401a31803d22b03f3c300a02703424d04322f01622502a04600404907224704031d0123bd04e31302802b05a1c6,
0x102703422f01622502a31d0120d31cb31302806a00306914519f0bb19d0ba19b0ed20c0db0f40060f30540f105b2260100060e80f704617f0772cd09c18101c0d70080290192f62b43141cc4a80c402b05a0d507b06f0640fb00d4ed02e27300526900b06d00c4cb02d00011b0f804c2b507a04600424c00a,
0x14ed0454cb01b02922b31104b00011b2222b70060f50550f10a52f705f2f512724c00a24a0823c20203c008c0f309b06800306f02c06b0f90f704631104b04c2b54a80c422309d1c60000fb00d26e00226c02626700706d00c00011b0f82b60ec17a01e0d000e17d1161791150cf07d37a18c2d00c002400f,
0x121f0050f420f1112091634a90472051620091ab1180351170d01150cf1130ce31f08e31906131504431002c11b09e27403326e00226a00126700711f05111d0f000004d06f1cd2b722309d00011b09e00306b0f90690f504c0381a20131a10be19f0bd19d13419b1a506f02c0f82b61a502f26700706d00c,
0x11170d111310a2f305e2fd0e62f705f2f512725208324c00a24a0822480093c808d31e0e73c20203180183c008c3140143be01711d05006f1cd11b09e1c60000fb00d27403326e00226c02626a00111f05150f04800004d0692b91b817f16f00020f1803842b80853620952b805200201d15d0220b3015007,
0x13bb03c31103706a00311d0500692b906f1cd11b09e1c600027300526900b26700711f05106d00c50f04800004d07c00e0d31590d11580cf1572db1940d503902400f0271953842b802b0bf23115f18101c0d70080290190f80064cb0230f706820e1104a90472040a81180350f50550f31e50f10a51150d3,
0x10790ae0c215a0c10004a800820c0ac1cf1d70ae0c22b21840ad29d0020790004a800820020c2091ce07c04c0380000f90fa00f0270af02504137716e2cd09c0d503917e1400d700802901902b0bf2220f84cb0230f82844a90472010a71180350f30c91171651151641131082ee03624502b31d012313028,
0x13150a83c203d2051222af0c531910e0020790ac1cf2091ce0d700820d0a92010a725101124704024502b3c702131d0123bd04e3bb03c3110374cb0230f90fa04d07c11b0c41c60001a502f0fb00d04b0244ed02e27300526e00226a00126900b2670074a904700011900802606b2ba2282b60a03600d6002,
0x104d0e504b0b304703b2fb1ec2f30530f70cb2f004a0004ca02620524920924d2022500f12bb1000d409c2cc0b002a03f22604c1a201322a14239c0741a10582f70692f30cd0f600619b0ab0f104a19d0ad0f505c0f303a39b0e22f107222328c3a504d2fb01f19f1430480040471c82480093be03124c00a,
0x120f0261d10060f505c0f303a2fb01f04800404707a0f90fa04d07c0fb04f4ed03e04b0b300024924d2500f00f61d000e0d10c80cf1540d51530d307e2d10dd2d80e12d50df02a03f22f08122a05d22604c1a201319f06f39c0743a504d19d06e1a11440480043a01470f903819b1331a508f4ed03e0d7008,
0x124e17e20a1f024c00a20810e24a0822480092040a83c419b31a2443c20203180183c008c3be01731401406800306b2ba0090860d70082b80524cb0230b301500703206f08e04d07c1c60001a502f04b0244ed02e27403327300527013826e00226c02626a0014a904706d02950f02511f16631e111000119,
0x120d0af15b00524b24d2500f72bc0960d51e20d31e12d30de2d722e02a03f22817322604c22c20822a05d39e19739c0733a22393a01280460041a201304901f1a105819f07819d09219b0bc2fa0a60f61d00f12bb20321b2510112ad1d43571693c70750ae0c215a0c100401d31c0a90ad1bc00309820c09a,
0x120c09a1c60001a502f04b02427300526e00226c02626a0014a904706d02950f02511f07f31416200011920f2092052bd28517f06d0d51023830882d904222f08122a05d22817339e1973a01283a51981a20131a105804600404d07c19f07819d09219b0bc1a508f4ed03e04b0b304901f2fa0a60004a8027,
0x13830882d904222f0811a201319f06f1a11443a504d19d06e0480043a014719b1460f01d004707a0f72bc25101124c00a24a0822480093c70753c20203c008c3be0170ae0c215a0c10ad1bc00401d06800300908606b0120d70082b805200309831c0a94cb0230b301500703206f0440261d10f90fa04d07c,
0x100526e00226a00126900b4a904706d02950f02511f16631e11100011920f2bf1ce20d0a92010a731d01231103706a0030090860690142b80523150a80b301506f0612052bd27300526e00226a0012670074a904706d02950f02511f1ef31816300011920f2092be1ac0ce00e17f06d0d51020d30660d1049,
0x10e22f10723a504d2fb01f19f1430480040471c82480093be0313150a82051222af0c50020790ac1cf25101120d0a924c00a2470403c702131d0123c203d3bd04e06a0030090860690182b805231910e4cb0230b301506f08e2092be0261d10f90fa04d07c1c60001a502f0fb00d04b0244ed02e274033273,
0x111716511516400006831c2c00270b11d30af14e2aa1210ad27c2010a731103706a00306f1ab00801d0051890030850690e73620952b805231f11015d0220b301500703220f2bf27403326700706d00c4a904700011914b03422f08122511a1a20131a10580f600619b0ab0f104a19d0ad0f505c0f303a39b,
0x131510a0001132c20180681d226e0020003182c10140681d226a00100031414c0351170d01150cf11d13e31002c06e0031131f206b01231c2c011914b11b09e27300526700711f05106d00c0000681d202831210806a00311203511d05006f0b511914b11b09e1c600027300526900b11f05106d00c50f048,
0x103511d2c61152c51172c31132c211914b11b09e11f0510002c705006f2c41c600050f04800011d2c62c13190d30001152c504431414c26a00100006f2c414c3150d10001172c314c
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 12 c_P_3 (by decide +kernel)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  size_of_unsat2 3 4 f_3 rows_3 (by decide) unsat_3

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 3 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_0_1]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 4 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_1_0_0]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_0_0_0]; exact lower_1)

end PEqualNP.Outside.V_meta_125648__k8

theorem PEqualNP.Outside.V_meta_125648__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432383184835422890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432383184835422890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125648__k8.upper, PEqualNP.Outside.V_meta_125648__k8.lower_0⟩
