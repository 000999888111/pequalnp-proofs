import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126271__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (10619206447962980352 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (0x93003300 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (0x9050 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (0x84 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [4, 12]⟩], 13⟩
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

theorem eq_0_0_1 : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem eq_1_0_1 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_1_1 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨1, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel

def rows_3 : List ℕ := [0,1,2,3,4,5,6,7]
def F_3 : List (List ℕ) := enc2 3 4 (rowFun 3 f_3) rows_3
def c_Kw_3 : List Nat := [
0x10000000001dd0001630000000001dc0000000000001130dd03d16200000000008609a0dc0000000000001611db0000001da1d91d80db0001d71120da0000001d61d50001d40001d30001601d21d10000990d915f0000851d00d800000000015e0001cf0b00d715d01b03405102900c01603200600300f013,
0x11e40b80b70b60001e30000720b506a16c09d0000001e21e100011b0b40000000000000000000b300016b00000000000011a0e100000000000016a09c0e000003e1190001691680870df03b0710690000000000001670001e01180000001df1660de09b0b20b10001de165117116115000000000114070164,
0x10000e81241eb0001230000bc0221ea0bb00000000000000000003f0000e700000009f0000000000000e60001700000000000000000000e516f0001221e912100000000000012001c16e06b1e800005f0000000e400009e0111e70e311f0000e200000011e1e616d00000000000011d0000001e511c0ba0b9,
0x100012817b17a0001790be1271781770001f70001f60000000000000000000000000000000000000000000000731f50000530520001f41260bd0000000000000000000000000000000001761f30000001f21f11f00001251750000001ef0001740000000000000000001731ee0001721710000001ed0001ec,
0x10001830000000000000000000001ff0000791821810000001fe12b1fd1fc00007804500012a0ed0ec0eb0001800ea17f0000e90000000000000001fb0001fa00000000000000000000000000000000007707606c00000017e1f900006007517d12905417c0740000000000000000000000000000000001f8,
0x12061891880000000000000000000000000000f20f10f00000000000ef2050001870230000ee00020400000000000003500000000000000000000000000008a0000000000000000000000000000bf00000000000000020300000000001200012d00018600000012c18500008900e184088000000202201200,
0x11310f42140002130000002120a106100000000000000021100000018f00018e21018d00000000000013002a00000000005508b04600000000020f0000000f300020e00000000000000000020d00020c00000018c12f00000000000000000018b0c10c018a00020b06d20a0002092080a012e000207000000,
0x10001980001970a402e05721f13507a0f80000a31960c30f70470560000000000000001950000001940000a221e00000019300021d08c0141920000001910c21340f600000021c00000021b0f521a000219000000000000000133000000000000000000000000218000000000217132000000190040216215,
0x10c80000000c70c62240000000000a700000004102602500000006200000004800000000001d0190000c50000001390fb00000000000005822300007c07b00000000006e0000002221380a61370380fa00022100000019b1360a50000000000000000000000c419a0000000002200000000000f9000000199,
0x102f0200330000000a823500023400000000023300000000000000023200000000000000023100000000000023000000000022f00022e22d00000000022c00022b00000000022a19d22922822722607d0000000fc00000000002b02700000000000008d04905900000000000000000019c2250c9000000000,
0x100000000000000000000014013f09209109005a0cc13e1021010aa0cb10008f24a0000000000000001a224924824724624524413d13c24300000000000013b1a11a013a0ff19f2420fe2410a924004319e0fd06f07f08e07e23f0ca02823e23d23c00000023b23a239238000000237042030037000000236,
0x100000000000000000000025c0000000000000000000000000000000000000000000931a525b25a1450cf00000004a2591440ce0cd0000002582570000000000002562552540000001a414325314210300000000000000000000004414125225125024f00024e0000000000000000000000001a324d24c24b,
0x100000000000000000000025f00000000000000000000000000000000025e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025d000000000000000000000000,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001051461a70000000000000000000002600000000000000000000000000000000000001041a6000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000
]
noncomputable def c_K_3 : List Nat := unpack 12 c_Kw_3
def c_P_3 : List Nat := [
0x126a00122a40a07f00026904a19c40a07f00026702023d50f0230001c91a723c50f02300011f02b23b50f02300006d00623450f02300040a07f2264042252000f04072270060a722220f4092284a802702823524421d40b19c4ca0c904a2362662224ec23e06c23a3ff22940322b40122e40d22d00050f023,
0x12600573110b506e00511202806901c06b13811724c11524a3bf1ff3bc1fe11d0fd11b0a81190424a80274ca0c926702006d00611f02b26a00126904a50f0230004ed1bd1a823340a07f00027400823240a07f00027301923140a07f00027108023040a07f00026f03822f40a07f00026d00422c40a07f000,
0x103826a0011c91a70004ed0090281150b61130cc31005706e2601171a211d0fd11b0a81190424a80274ca0c91bd1a811f02b26702050f0230004ed1bf2610e111202831401811524b06800511d0fd11b0a81190424a80274ca0c91171a206b0403c012b11f02b26a00150f02306d00626d0040004ed1bf06e,
0x124f1bd24e11c2521c91a750f0234ed0090001c60002394ed0090001a501d2384ed0090000fb00c2374ed00900004b0030281170b71150cd1130cc31005706e00506b0c606901c3c22023bf2011c015c1bf2611bd1a81c323f1190421c524011b0a84a80271c724111d0fd4ca0c911f02b26702006d00626f,
0x10f800b1a106e0f707e4ed0091a501d0fb00c00004c0f00f20f419a19c19e4a91aa00b0f509a0f30b10f10b02ee08b0460020491373a62620f707e0f90fc4a80270fb00c04b00300024504c2524cb1a901a19f0ec19d0eb19b0ea1a319d1a106e4a80271a501d0004cb3a626215c1c51401c32511c12501bf,
0x10080120030ee0b11a03551230070320b301f0004a82012070041561591ab1872ac15d0080120ac0310030ee0b119f0af0fe3551ea0070320b301f0004a820120300415726405015b1f11591f01571ef00015c36206201a1a313f1a113e19b17919d17a19f1271a501d4ed00900004c3990f926313f1a201a,
0x115a0501591ab15726400505436206220f0712081192060df2021662000dd0f600b0f926315d02e0b301f0070324a91aa19f12719d17a19b1790f509a0f30b10f10b02fd1362f61982f41342f019339821c2ee08b0460020491370fb00c04b00300024504c24724b24d2523a71460310af0d80ad1422b10c0,
0x14a815b2ef0f72650020471980490c22f71192f208620918b20409f2b215f2af0840b00310ad1420af1a304d0922490e331506124c0e43180c706e0431571eb3571ec15917035917104b00326f0381c600050f02326a00100011d0b215b0f70091ac0310b115f0ad1420af1a32b318b0080120030ee3550e7,
0x124504c2520f51070020490c204708b2f20702ef0b104b00300024504c2480f31060020490a504708b2fc09c2ef0b004b00300024504c2520f110501a1a313f1a113e1a501d4ed00900004c19a19c19e0f90630310af0af0ad0d62aa0ef0b113a0040120091ac0030ee2000dd0070320b301f3550e700011d,
0x12490e33150610f11050f906319f0ec19d0eb19b0ea3a714625312231f07c24c0e43180c724a11f3160a624611d3120c404d09206e0430070320b301f36206215d02e04b0030fb00c1c600050f02326904a26d00426f03827400826a00100011d2454a815b2660020490a504708b2fc0692ef09a04b003000,
0x115719f15d02e0004a815a0b11471391580500090f11570fe2ab0af15d02e0004a815a2000af1ad0120030450090f12b80d92ab0d600703200505436206215d02e0004a820020e0ad2670310af1110ad0d92b904500201200505420f0712fd0a504800204708b0b113a2ef2650091ac0f600b0f51070f3106,
0x12682b80d92ab0d615d02e04b00300024504c24724824b2520f74a815a0ad26a01200304500520620f0712050862fd0a52f30c200703236206215d02e0002482520f74a82b90083590492690020471930490c22f11662f208620318720409f2ac15d2af0d704b00300004c2472480f70ad0092680501591a0,
0x12540cf25302a00e0270c10d51642da26b02521437d1f417e03317d12617b1771791760290360d702f1810410004ca23020620e2293841ae1a10d401502b1910d31160d11150cf1140d702f0004ca23017f2da26b1ab0050ef2060df2000dd2f41342ee08b04600204926935817035512315805015719e009,
0x112231f07c24c0e43180c724a11f3160a624611d3120c404d09206e04304b0030fb00c1c600050f02326904a26d00426f03827400826a00100011d2451a34a826d0150d103c0d30852d32162d021302a00e0cf25b0251330d516417f0bd0271900000280d62304a80af20e2262293852db26c0150d32550d1,
0x11150cf1142db26c0271903841ae22807522705f39e19639d1950480020471342f50df20f0292070c00081391580501570fe2b81112b00d80ae0310ad26a0b114715b26615d02e0b301f0290360d702f4cb1a92310770f600b0f51070f31062490e33150610f11050f906319f0ec19d0eb19b0ea3a7146253,
0x126d0f51070f31060f11051a21410f906319f0ec19d0eb19b0ea3a71464cb1a925312224c0e424a11f2490e324611d11b04904d09231f07c3180c73160a63150613120c42441e406e04327400826f03826d00426a00126904a50f0231c60000001c431111d1481302d311202400e0d401502b1910d31160d1,
0x11c43114ca4a91b103317d17517b1f237618c02600e02512f1792422cd0da0290361810410004ca17e22302a0cf1b003317d24517b2441792431810410004ca17e02a0d304b0150d31160d11150cf1140000d60d42da01401b22807531702439e21e3c001126d0041c60000001a311b06904724b1af1aa4a8,
0x100627301926a0010002d917d11b06e02509318c37717502600e17c03302512f17b13c17913b2cd1d70d00150cf1b00d304b02b0132da01423002131e02606800506f0492220b911a02811904217f08d0d507d1130b51150b61170b706b07a11d1480290360d702f18104127400806d00611f02b267020000,
0x10082670201c60000001a104d0f526f00b0f303d0f503a0f10682f502d2f20a20fb00c00024a2490f639c0f804910805904d06d1a001a2fc07119f0cb4ed0091a501d00020f2531a219a19c0f726e0310af1d10ad1d00000b20b02b30cf00506b04806901831c03e31501022e2192270a037b0bc3821f506d,
0x100c1c60002740082670200000f804c0f60f424811b06f1490871c404922709d11a0281192581171431150cd1130cc11d09231506106e00506902a06b07b1c31fd1c112a1bf1fc1bd1fb2011f73c90223be0883ba07839912725306d2480f72440a119e2562fc0692f303a2ef09a11f02b26a00106d006274,
0x13c106927205015717315b12435f20c3610f200015c20a20c1580051b21ad0ae03115b1710b10840ad0d73582052ae1880b301f0004a820520000327100e0250600272102d10db2ce1da00002822422702a0cf27000b0f31060f11052441812531863ba1803c90ed2310bb2220b91c404931f07c3100570fb,
0x10d702f4cb0a80f913e24800d3be01c2710801c600004b00326a0014ed00900011b1a117f1a20270690d00f527426e19d13d4ed0090001a220f25319a0f727300b0f71010f50ca0fb00c4ed0090000f80f00f219b1b302811906a11505e11711e1130e131702431401811f02b26d00426a00100020711a11c,
0x11dd0000d620f2da05a0af0ae0312aa2040b10840ad0d72002712ae1880b301f0004a820500303b0310b11d30ad1d20000b20ae2b427505015b1241591721571ed3610f235b20a00015c20620c0051090c831a0e53c408922c13224e0c32d61620480020ce0150470550d51040d325f04d26f2f80b22f303a,
0x139c11b06e27627002b18d2251e522311b3130fa31107a2cd0da26904a2670200000280cf11b22706b0aa00b0f31450f11a60fb00c0004ca0f81a20f40f60d50d000204704604910824800d24b0113be0473c104006a00506901804b0031c600026a00126d00406d0060000f839c0f604c06e31414a0140d5,
0x11491c404931506106e2761c600026a0010000280f80f604c2db0f40cf39c11b1b402431601b3c001122803f24a10802600e04800202b01304704623002124800d31e0263be01c06800506b0aa02506022601031414a2d10db2d216126d0041c600004b00327400826a00106d0060000280f80f604c2db0cf,
0x12042080b20092781481c514011c0281192771170b71130b531005750f02311f02b26702000011a1144a806f14b0cf0b10982b218a2b020800201200505400925a20f1e92081e82061e70070320b301f36206215d02e3160a63180c731f07c27400826f03826d0040004a806f1192770873be08822709d248,
0x117335f20b2b42750af27900201200927800510915d02e0b301f0070f04a904220d0e620b16f20912120706a2051e62010b831107a3170253190c531b22431d04827301927108026f03826d00426702000031406b1191b512436120d15a1ad2b61d500020020c4a80030af2790cf0b10842b212e2ae09f000,
0x10a002400e02703f17b13c17913b2d806f2d203c0290361810414cb0274a90a700712d00006e20411b22722802a0d11b700e0272170250602d41db2d108500002822702a22a0d31b60a104c06319f09119d09019b08f2ef1de4ed0090002442220f927a2092b015e35a1720ac0311580500b114715b1ee157,
0x10150cf0640d504c0d11b70290360d702f4cb0274a90a700712d00006e20411b22722822e02a0d100e02703f0250602d21612d10db00002822722802a0cf06400e0271320250602d61dc2d108500002822702a22c0d31b803317f1a117d24817b2471792461810410004ca02a0d504c03317f12517d09337a,
0x11a501d4ed0090001a022924a04c04719a19e0f314c27319b1014ed0090002531a220f0f71b921202600e37b12502506017e04b2d10850290364cb0274a90a700712d00020422702a0d327c0150d51d90d31d80cf0da0d10992cc18d2d10f30000d622222720002b27b00e0270f40250602d81132d10850d2,
0x12740082670201c600000011804d3c00f110b12c22816d1c404911a0281130cc1171431150cd11d0923160a606e00506901c06b07b1c112a3bf00d3ba0782490792440a12f20702ef0b11bd1841bf12b11f02b26d00406d00626a0012670201c600000011804d3c00f310a0761a201a39f05619d0ff2f403d,
0x10ad0d90000b22b804d00506b02506901831601b31501006d00626d00426a00100022906e22611b27d0871c404922709d11a0281130cc1171431150cd11d09231506106e00506902a06b07b1c112a3c90223be0883ba07825306d2480f72440a12fc09c2f30682ef0b01bd1841bf12b11f02b26a00106d006,
0x14a908d17e03317d12617b17717917638513302400e0270c12311e22fd06d25202211711e1130e13c802a31e0263140180290361810412da0140d504c02b25904c06319d09019f09119b08f0d702f4cb0fc1c600027301926d00411f02b27400826a0014ed0090000f922611a11c06927e0310b11d60af111,
0x10231c60000000f922611a06e27f0310af0d80b10840ad0d72b10c02ae09f0080120030452b804d2051f337b2112d00990d00150cf1630d30dc2d82182061ae2d213022e1e12281692fa2202f419725103424b0113c70583c102431c09e31605e0050541140283620621190ba15d02e0b301f00703220f178,
0x10004ed0090000f92f211a2800cf0b10982b212e2b00bf00801200303b0051092040e215d02e0b301f0070f03141b54a904220d0e620912120706a2010b811802811712011505e11311c31d0483190c53170253130fa31107a06a00506927e11d04311f02b27301926f03826d00426904a26702006d00650f,
0x11ba01124a1973c10402f516906a00522927d06901806f04931501011a2801c50873be0882480f722716804c06319d09019f09119b08f1c600026d00406d00626a0014ed0090000f92f214d14b4a91b11150b631005706e27f4cb0fc1c50873be0882480f704c06319d09019f09119b08f2271682670201c6,
0x119d09019f09119b08f11b1ba11f02b26a00127301926f03826d00426904a26702006d00650f0231c60004ed0090000f906e28127a24507822311b3bb07b31107a06a00506f04906901c1c51833bf00d24907904c06319d09019f09119b08f2261672f214d1c600026702006d0064ed00926a0010000f911b,
0x119d09019b08f4cb0fc2670201c60004ed0090000f900a0cf0b10982b212e2b00bf00801200510900303b15d02e0b301f0070f02040e24a904220d0e620912120706a2010b811802811712011505e11311c31404731d0483190c53170253130fa31107a06a00511d04306901c3bf00d2490792f214d04c063,
0x10ef1591391570fe2ab0af15d02e0002014a80080050af1bb0310af0d80ad15e0000b20b02b005b1481c514011c0281190424a814b1170b71150b61130b531005750f02311f02b26702000011a06f08114b4a91b11150cd31005706e28111b1ba1c51831bf2003bf00d2490792261672f214d04c06319f091,
0x12040e20b301f00703231e0263140184a90422001e306800511802806b07a1170b71150b61130b511d04306f08127400826a00106d00611f02b2670201c600050f02300011a3111bd14715b13a0004a80080b106505015b0e71591233540ef15719e2ab0d615d02e0002014a80080050ad1bc0e715a050354,
0x10f537c0723850bd17e1020d504c0290364cb0270004a820e2071181c20f61a023122802a1be00506b0c506901831812031511e06d00626f03826a00100006e1170ac00506901806b0fa3150e131211c06d00626a00126904a00006e1130ab0650b00310ad1bc0af1bb00401200902900303b2b804d20e0ba,
0x110a2fd06d0f72570f900a0fb00c0001183c02531a004d1bf0142db0130d50ce02a1be22914c0f200b2300441a11290f70b43a60372fc0f904600204d0790f503a0f10680d702f4cb02720f0292b804d0b301f0f900a0fb00c04b0030004a80092071182492531c224a1a319a19e0482f314e00e02718f025,
0x12492531c224a2501a304c28304639d05304600219e14e04902d19b08e2f403d2f207004b0034ed0090004a80092071182492531c224a1a304c0f32820020491350470552fa11a2f303a04b00300024925004c0f504f00204902d0470552f41182f306804b00300024924a04c0f104e00b0f50690f110b0f3,
0x10f200b0d702f4cb02704b0030f900a0fb00c0004a820e2071181c224a04c0f00f41a22282310f628400b0f50690f71440f110b0f310a2fd06d0f900a0fb00c0000091183c025304d1c002d04814e2f409b2f208619f0cb19b1b30f600b0f32820f504f0f104e4ed0090f900a0fb00c0004a8009205207118,
0x10ab1170ac06f0814cb0272b804d0b301f0f900a1c600027301927400826a00106d00626d00411f02b50f02300011a4a80b114f01a1a105919f0cb19d13d19b1010f62844ed0091a501d00020e2071181c224a04c0f00f41a24a82282311c106b39f0561a01be04600202b01304902d2da0142f403d0d50d0,
0x126a00127301927400800011a4a811804c2071a22851c12300ed22912c1c41411a32830f504f0f104e04d1c025103424b0111c320325202224800d3c70583c12723c802a3be01c06800506b02531c09e31605e1140281190b82000f12060bf20f02920409f0080652b10982af0842ab1ce11d0433111bd113,
0x119d0ff19b08e2f403d0f200b0f71b920e1c12300ed22912c1c41414cb0272520223c802a0f104e24b0110f504f2510343c705831c09e24800d3be01c1c31853c102406800506b02531605e1140281170ac1130ab11d04306f0811a501d04b0034ed0090f900a0fb00c11f02b1c600050f02326d00406d006,
0x103922607439c04604600204902d2f409b0f61021810411a106b39f0750d504c4cb02704b0030004a811824924a04c2071c21a322802a02517e2860150d103c0d30852d32152d006002400e02718f0d702f0d504c0cf0640290360004ca22802a22737d03901a1a106b19f05339f05639c04604600204902d,
0x100a0fb00c0000f00f42072f410c03f2d203c02600e0d00150252860d304b17f07237d0390cf0640d504c0290360d702f4cb02722607439c0d20004a811824924a04c2071c21a322802a15009b0f61082f502d0480020470460f900a04b00300024924a04c20739c0d203317d0bc17b05217905137a0a037d,
0x102e0d702f4cb0272b005b0b114f0b301f2520223c802a0f104e24b0113c10240f504f2510343c705831c09e24800d3be01c06800506b02531605e1140281170ac1130ab11d04306f08104b0031c600026a00106d00626d00411f02b50f02327301927400800011a4a811804c20728700b0f709b0f303d0f9,
0x10bd17e03317d0bc37a0a03840f50070322b804d0b301f1810414cb0270004a800422723117817a0251511120d40142d21312db0130000d620623122802b28801200304500508a20f05a2db01302a15022907623004439f0563a603704600204902d2f410c1a22851c31850090c00070322b804d36206215d,
0x108201200902900303b20e1292041280070322b804d0b301f0004a800439d3a71a10d30150d31130d103c2d90f42d303f02600e02515117b05217905137d0390cf0640d504c02b28822f17f2290762300442260740290360d702f4cb0270004a820600439d3a739e3a41a309401200303b00902920412520e,
0x10f31c21a201a1a10d319f05319b0733a60372fc0f939c0462f20550070322b804d0b301f0f900a0fb00c1a501d0004a824925324a2500f00f420600419c0472890943a50a439f0562fa0b32f403d0004a824a25020600404739d3a71a30f31c200b0f713d0f30ff0f900a0fb00c4ed00900004c0f00f419d,
0x126d00427400826a00100011a4a811804c28b03317f17817d12638513317b05217905102400e37d0390290361810410270c12da05a0d702f0004ca22822723020f02a28a0310af1cf0ad1d42af2072b620e00801200303b0070320b301f0004a80b000420c20515201200303b0090292040de20e0b40f600b,
0x12f502d04800204728919d08200506c2072870f504f0f104e0d702f4cb0272b005b0b114f0b301f24800d3be01c2520223c802a24b0113c10242510343c705806800506b02531605e31c09e1140281170ac1130ab11d04306f0811a501d4ed0090f900a0fb00c04b0031c600011f02b50f02327301906d006,
0x115d02e0f900a0fb00c1c600026d00427400806d00611f02b50f02300011a4a811828c0150cf1630d51120d30dc0d10992d821b2d21312d10f302a28a20e0b42fc2212310773a709422607439c0a22f30de20515222f17f2290761a201a20d1e01a10590f600b19f0e819b1f80f303d3a519a2fb13539f0a3,
0x10af2aa0f10ae0310080120ad26700304500508a0070322b804d0b301f36206215d02e0004a80b020020e1c301200304500508a20f0710f600b0f50690091c00f110b0f310a2fd06d04c28b2520223c10243c802a06800506b02531605e11402811d0431130ab1170ac06f0810070322b804d0b301f362062,
0x117c0330d304b17f07217b05217905137d0390cf0640d504c02b01322907623004439f0563a603722607404600239c0d204902d1a21b904d0792f410c0f503a0f10682f20860290361810412da05a0d702f04b0030004ca20f20520724925324a0f71c400506b1b506901806d00626a00100006e11931428d,
0x104b17f07217b05217905137d0390cf0640d504c02b01323004422607422914c1a201a1a106b39f0563a603704600204902d0f200b2f410c19d0820290360d702f18104119b07319f0531a501d04b0030f900a0fb00c0004ca2db20725324a0f604c0f039d0f40ad00e02703f0250a02d203c37b0bc0d0015,
0x10f23c408920d0e624e0c331d0580480023c603404705525004f2f80b22f303a0f40ad39c0d20f104e24800d3be01c2520223c802a24b0113c102431606a2710801c600027301904b00326d00427400826a00100015c4ca1192db0052070690f604c1c500e02703f0250a02d203c37b0bc0d001517c0330d3,
0x124800d3c10243c802a3be01c06800506b02531606a20606c00401200303b2040e231428d2da05a00902920e1c32010b811828c2b005b0b114f0d702f2b804d4cb02715d02e0b301f00703206f0813111bd0f900a0fb00c1c600026d00427400826a00106d00600011a4a828e1b220b16f15917431b0c8361,
0x13c70583c10243c802a3be01c06800506b02531c09e31605e1140282061891190421a106e0f707e0d507d0060a74a828e1170ac1130ab11d04306f0811a501d1c600027301926d00427400826a00106d00611f02b50f02300011a00700b0f50690f109c0f30702fd06d2f307904c1c50f71c424b011252022,
0x12da0140d507d4cb0160d700f0004a904c0f40f025324924a28f0414cb0160001810ae02f4cb0160000d700f0364cb01600002902c24d50f02311a0070001c30d40a811a0070004cb0160142db0ad0d702f4cb19d1a201a19f05319b07319d08239c0d20f104e0f504f04d1bf25103424b01125202224800d,
0x129000e02703f0250932d806f2d203c17c0330d001517b0521790510d304b37d0390cf06402b01322901b23002131702431e02606800506f06131409d17f08d2da0140d507d06b04002902c11a0071810ae0d700f4cb01626d00427400806d00626a0010004a93c122710d0ad39c0d20f707e2061890060a7,
0x10c23bf00d1a106e19d0822f20702fa0b319b08e0f200b0f707e1a501d11a0071c600026a00127301906d00604b0030f900a4ed0090fb00c0004a904c0f40f024829100506901806f0493150101c508722710d06b0403c001124a28f3be08806d00626a00111a00726d0041c60000004a904c0f40f0253249,
0x13a713639c04604600206902a0490a53c902225329024829119b08e2fc16b0f200b19d0820f707e1a106e06d00627400826a00111a0071a501d04b0031c60004ed0090f900a0fb00c0004a904c0f40f029201a19f0e81a305f3a50a42260102510343140473c708c39d0f606a00504600206901c06f149049,
0x12f816a2fc09c19b24902902c11a0071810ae0d700f4cb0161a501d26a0011c600004b00327108026d00426904a06d0064ed0090004a904c0f106806e29302123107731e0fb3a71363c902211a0072740081c60000002fd06b0471a325209500506b0fb06f06131f02131409d2310772260741a201a19f053,
0x10250932d806f2d203c17c0330d001517b0521790510d304b37d03902b0132300443a60372520950cf0aa1a201a22601019d17d19f1f931404739f0563a31993bf00d04600224904e04919424f08924b01122901b2471823c519b3c10403170253bd13806a00517f08d1a106e2da0140d507d2f01172f4118,
0x100826a0011a501d4ed0090004a904c06e06929629506f2940f02920f707e0004a904c0f415301124a04e3c110d24800d2260103be01c31401806829326a00111a0071c600000004c4a90f106e2950873be08822709d1c40492481493150611c600011a0070f900a26a0010000f604c0f406f29400e02703f,
0x103f17c0332d806f2d203c17b0521790510d001537d0390cf06422907639f0a30d304b04800224b01102b0130470553c110d23002124800d22601031e0263be01c31401817f08d2da0140d507d2f303a1a201a19f10019b0ca1a106e19d0a90f415302902c11a0071810ae0d700f4cb01604b0031c6000274,
0x100224904f0490f825103424d0be22901b3c708c3c30c631702506a00506929617f08d2da0140d507d2f60e02fc0691a201a19f10019b0ca1a106e19d0a90f415302902c11a0071810ae0d700f4cb01626a0011c600004b00327301926f03826d00406d0061a501d4ed0090004a904c06e29700e025093027,
0x104a2670200004a906f2981072531862441813c90ed3ba1802310bb2220b91c404931f07c31005706e2970f415326702027400811a0071c60000004a904c1c600e02509302703f17c0332d806f2d203c17b0521790510d001537d0390d304b02b0130cf0aa2300442260103a60373140472520953bf00d046,
0x101e09a0f400b2ee0a10f110b0f310a2450783c10403bb07b0f707e11904204c1c60f900a0fb00c1c600026d0042670200004a906b29918e2cf16002400e0d00150270c10cf1b00d304b2310bb22416c2220b902b1a431f07c3120c431005717f08d2da0140d507d02902c0d700f4cb01611a007274008269,
0x105d0f900a0fb00c1c600027400826a00100004d06929a06215d10e00036205d04d0b30660002b803002e4a901e00015d10e01f4a901e0000b30660324a901e00000705c1bf3c110d2520222260103c802a31401806800506b29906f29804c1c61190421a106e1c600011a00727400826a00106d0060004a9,
0x10f600b0f509a0f30b10f10b02f621f2ee0a124d0be2450783c30c63bb07b06a00506929a0b30664a901e00705c0f900a0fb00c1c600026f03826702006d00600006e04d01701200304500508a20f0710091440f600b0f50690f109c0f30702fd06d2f307925202224800d3c802a3be01c00705c2b8030362,
0x111906a20606c2b005b0b10652da05a2fc07100902920e05404d01722901b31702524b0113c104022f03e31d04811a00726a0011c60001c30d44a901e04b0030b30660d700f2b803036205d27301926d00400006e06b0f71a300529b0310ad1bc0af1bb00401200318a2b30cf0b10652081192000dd009144,
0x105f2260103140473bf00d04d01722901b31702522f03e31d04820503b2da05a20e04504b00311a00726a0011c60000d700f36205d2b80304a901e27301926d00400006e06b1a30032532481540862f30f62040d139c05f2260103140473bf00d24915002b0132300443a603725209504600204902d2f409b,
0x136205d4a901e00006e06b0f71a300329d27b02a0d12011652260742ef19239c0a204800204705504d01722311b31107a2450783bb07b22901b31702522f03e31d0482f30de0d700f11a00704b00327301926d0041c600026702000006e06b0f71a320424929c0373a704404600223101304919502a0d139c,
0x125229f0840b005b2ae09f2b10c02050862060942f30f639c05f2260103140473bf00d39f07522901b3170253a50e922f03e31d0480b30664a901e11a00726a0011c600027301926d00400006b0f71a30040093a704724829e0020470950490a525315424929c2fc07120e04520503b04d01704b0032b8030,
0x126702000006e06b19c0f710f0140d50ce2db01302a15020609439c04624829e0460020491373a60771190ba23002131e0fb3c902224b0113c104039f07522901b3170253a50e922f03e31d04820f0290d700f1c30d44a901e04b00311a0072740081c60002b803027301926d00400004c06b0f71a3004009,
0x101022705f31414a04d01711a0070f900a00006e0f61a339c1c70980b01c32b00bf20116520709b2ef1922f502d0480020470f925229f2fd0b420f02900801200329d00529b1a201a1a105919f0cb19b10104d0172450783bb07b24b0113c10404a901e04b0032b803000705c1a501d4ed0091c600026d004,
0x106b0f40f01a32a106c2b005b2070ad0b10652da05a00902920e0540b30664cb0164a901e0d700f2b803036205d00004c24a0f40f00f625339d00511014e2060941190ba20f02900801219f0e831e0bb2300441c30d44a901e2b803000705c11a00700024a2f319a04839e3a41a32533a739d2490020042a0,
0x115505a20e0452db0ad0022a02060940051102480f639c1c73a60372520952f20702fc16b19b08e39f0563a50a404600204902d2f403d24b0113c10402fa0b30f200b0f710f19d08204d0172510343c708c0d700f2b803036205d4cb0164a901e1c60002730190fb00c0f900a04b00326d0044ed00900006e,
0x108e2fa0b32f403d0f200b0f710f19d08204d01722901b31702524b0113c104022f03e31d0482510343c708c11a0070d700f0f900a02902c4cb0161a501d04b0034ed0090fb00c1c600027301926d00400006e06b0f40f02a20bf2b10980080120b015200303b00510900705c4a901e15d10e00020620c205,
0x100409436205d2b80300b30664a901e00039d1a33a439e2063a71560150d50d00d31a50d125d0d700f0f900a4cb0160000f40f10ce0f61a22a30f32d009902a0d10d00152260100cf1b431414a39d1282051552da01420d17e20706b0d31030d50d01a001a1a32a119f0e83a50a439f05604600204902d19b,
0x12f01170f02a204d0172471823bd13822901b31702524b0113c104022f03e31d04800705c2b80300d700f11a00702902c26a00104b0031c600027301926d00426904a00006e06b0f415807217e10237d0390d504c4a901e1c30d44cb0160002282270f62071181a002a1570650b005b0090292b106c20e054,
0x100f11a00726a0011c600027301904b00326f0384ed00926d00400006e06b39d1a32a401200508a0090ce20f05a0d40142db01302a1571a106b11906a2061562300440031543a603739c1c72520953a50e91a22a30f710f0cf0aa19d17d22601039f0563140470460023bf00d04919424904e2fc09c2f4118,
0x110e00020c20a0052a501200508a0090ce20f05a0d40142db01302a1571a106b11906a2061562300440031543a603725209539f07522901b3170252fc0690f710f19d0a93a50a40460020490f82f60e024d0be3c30c62fa11a2260103140473bf00d24904f0f415804d0172510343c708c00705c2b80300d7,
0x10893c519b2f80b23a50a40460020490f82f60e024d0be3c30c62fa11a0cf0aa2260103140473bf00d24904f0f415804d0172510343c708c4a901e0d700f02902c4cb01611a0072740081c60000f900a1a501d26a00127301904b00326f0382710804ed00926d00400006e06b39d2a61741581b23610f215d,
0x14cb0160f900a1a501d02902c26a0011c60004ed00927301926d00400006e06b03525c0d001517f0720d31b637d03902b01323002131e0fb3c90222530370b01523a70d30052a52061552da01420412820b1fa20d17e0d51041a001a1a32a422901b31702522b16e3190c519b0ca19d0a919f1003a319924f,
0x126d0041c60004cb0160fb00c4ed00926a00106d00604b00327400800006e39c1a11c80150d30dc0d10992d21312d10f302a0d120517c0d51041a001a1a305f39d2a60cf0aa2260103140473bf00d24904f19f10019d0a919b0ca0f415825103422f03e22901b3c708c31d04831702504d0170d700f11a007,
0x10091a501d0f900a0fb00c00019c1a20f00f41a00f21c90150d11b722901b0cf1b402b0133170242da0143c00110d31030d50d024a1080f200b20517c0f705923002131e0261a305f2260103140180f10680f503a2f20a204800204704604d01724800d3be01c06800506b0350d700f11a0070f900a02902c,
0x10f21c90f503a0f10682f20a204800204704604d01724800d3be01c1a11c81a305f22601031401819d17b02b0132da01423002131e02606800506b03511a00702902c1810ae4cb0160f900a0d700f27400806d0061a501d26a0014ed0091c600004b00300006e39c0d42282a70cb19e01a0f600b19b1b34ed,
0x11c91a11c80f503a0f10682f20a20480021a305f04704619d17b04d01722601031401824800d3be01c06800506b0354cb0160f900a11a00726d0041c600004b00326a00106d00600006e39c06709302400e17c03302703f17f25e2d806f2d203c0d001517b05217905137d0390cf0640d310319e01a19b08e,
0x117d09302400e02703f2d806f2d203c17b0521790510d001537d0390cf06422601031401802b0132da01423002131e02606800506b0350b30664a901e2b803036205d1810ae11a00702902c0d700f4cb01627400806d00626a00100006e0d40d22280962a70d514522901b3170243c001124a02d2f403d0f2,
0x12280960f70591a001a0f503a0f11170d31030d514519d0ff2f403d2f20702f11df04d0172520223c802a06800506b03519b07319f05339c0674a901e04b0031c600026d00411a0074ed0091a501d4cb0160f900a27400806d00600006e1a20f31ca05b0b10652b106c00902920707220e05417e033004151,
0x11c600004b0030f900a0fb00c4a901e4ed00927400806d00626a00100006e0f20d40f00d20041a12a900e0251510270f417b13c17913b2d806f22601031401823002131e02602902c4a901e4cb01611a00727400826a00100006902a00422e0d12a80373a70d304600200511004902d24b0113c102431601b,
0x115900e0271320250602d61622d10db0ce0150d12a822d0e522f03e31b0c831d0583c40893c603424e0c304800225004f2f80b20470370f400b3a70d30f705904d01722601031401824800d3be01c2520223c802a39c06702b0132da01423002131e02606800506b03502902c0d700f11a007271080273019,
0x104e04d01722601031401824800d3be01c19b07319f05339c0670f31ca02b0132da01423002131e02606800506b0354a901e0b30662b803036205d02902c11a00726f0381c600004b0030f900a0fb00c4ed0091a501d27400806d0060d700f26a00100006e1a20d424a2aa0820f50a94ed00900004c0f019d,
0x107319f05339c0670f31ca0f900a0fb00c4ed00911a0071a501d02902c4cb01626d0041c60000d700f27400806d00626a00100006e1a20d42ab0650b005b0090292b106c20e0540042a90d31b622b16e3192233c20be20706b24c0f839f0a30480020470552f60e02f303a0f400b0f70591a001a19d1590f1,
0x119d1590f60d00f51040f11a60d42ab04d01719b07319f05339c0671a501d4ed0090f900a4cb01600006e1a208300b0f70590f52741a001a02600e19d1590250600d109917e04b0f11a52d10850d209622901b3170243c001124a2aa02b0132da01404d01722601031401823002131e02606800506b03519b,
0x101c19b07319f05339c0671a208302b0132da0140d509723002131e02606800506b0350f900a0fb00c04b0031c600026d00411a00727400806d0060d700f26a00100006e1a00f40f020415a01200304500508a20f05a0090ce2db01302a04c00705c2b803036205d0d700f4cb0160002310d509701a1a1059,
0x10d509723002131e02606800506b03527301911a0071c60004a901e04b0034cb01627400806d0060d700f02902c2b803000705c0fb00c0f900a00006e0f40f02050040f617f24a2ac00b0f70de0f314c2f20550460020490a324b0113c102439e07631601b2280960d327c04d01722601031401824800d3be,
0x100402902c4a901e1c30d40f900a0fb00c27400806d0062b803000705c0d700f00006e1a00f40f00040f62ad05831c03e3c603422e21a2501c23821f604600220c15504902d2070ad04d0172520223c802a39c0673a60771a20832f403d0f200b02600e0250f53850bd20f02900801200303b02b0132da014,
0x100006e0f704924b1cb03e22e0f431d0582d81133c60340d209625013522901b0480023170240471af3c001124a2ac02600e0250f53850bd2fa0b317e1020f200b04d0171a208302b0132da0140d50972300211190ba20f02900801200303b20415a31e02606800506b03511a0072730191c600004b00326d,
0x127301911a0071c600004b0032b803000705c4a901e27400806d00600006e1a00f40f00042ae0df2070722f419617e04b39f0750d209637d03922901b3170243c00112260103140181a208302b0132da0140d509723002131e02606800506b0354cb01611a00726d0041c600027400806d0060d700f26a001,
0x106b0351a208304b00311a0074cb0161c600027400806d00626a00100006e20520f2070f72af05831c03e3c603422e0e925019a3a415620710c39f0a32f502d24b1cb0480020470f92fd0b40f62ad20f02900801204d0172520223c802a39c0673a60771a208323002131e02606800506b03500303b20415a,
0x12ae20415a04d0172260103140182520223c802a39c06702b0132da0140d509723002131e02606800506b03511a00726d0041c60004cb01615d10e0b30664a901e2b803036205d27400806d0060d700f26a00100006e1a00f40f02b00020491cb0471af24a1c404d01724800d3be01c2520223c802a068005,
0x104705524a04e2f816a2f306804d01722601031401824800d3be01c02b0132da0140d509723002131e02606800506b03511a00702902c2710801c600026d00404b00327400806d0060d700f26a00100006e0f12b101b3170242281573c00111191c524a1100f72af20606c2b005b0b106500902920e054004,
0x108924e0c30480020470552f80b22f303a04d01722601031401824800d3be01c1a208302b0132da0140d509723002131e02606800506b0351c600026d00411a00702902c27108004b00327400806d0060d700f26a00100006e0f52b20e522c1b831b0c80d20963c408922901b24e0c33170240480023c0011,
0x10240b10653c001100902924a11020e1290040d30f70591a02b00f52b20f12b13a60771a208339c0672520222300213c802a31e02606800506b03504d01711a0070b306626d0044a901e1c60002b80304ed00927400806d00600006e0d501124a0a33c102439e07631601b2280960d31b822d0e531b0c83c4,
0x100731f2b60002312ba16d11a0073162b50002282b916c11a0073122b40002242b80b911a0073102b30002222b71a411a00706e0d500002b1cc07c27400806e0d500031f2b60a626d00406e0d50003162b50c426904a06e0d50003122b405726702006e0d50003102b306b39f07520606c22901b2b005b317,
0x10002c30da2cc2bf0000cf2c21602ce2be0000d12c10dc2d22bd0000d32c012f2222b702415b0002cc2bf18e2242b802415b0002ce2be1302282b902415b0002d22bd00e02b1cc02902c0272bc00002415b0c12312ba2da2bb0000272bc0140d700f0d51cd0002da2bb04c4cb01602b1cc0000d51cd0bb11a,
0x10150d700f0d51cd0d32c00cf2c20d12c1
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 12 c_P_3 (by decide +kernel)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  size_of_unsat2 3 4 f_3 rows_3 (by decide) unsat_3

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_2 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 3 => (6 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_1_1]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (14 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_1_0_1]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (10 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_0_0_1]; exact lower_1)

end PEqualNP.Outside.V_meta_126271__k8

theorem PEqualNP.Outside.V_meta_126271__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10619206447962980352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10619206447962980352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126271__k8.upper, PEqualNP.Outside.V_meta_126271__k8.lower_0⟩
