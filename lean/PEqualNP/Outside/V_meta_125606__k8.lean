import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125606__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (9187201868831358752 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (0x77767774 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (0x7674 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (0x64 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [10, 12]⟩], 13⟩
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
theorem eq_1_2_0 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_2_0 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨2, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

def rows_3 : List ℕ := [0,1,2,3,4,5,6,7]
def F_3 : List (List ℕ) := enc2 3 4 (rowFun 3 f_3) rows_3
def c_Kw_3 : List Nat := [
0x11d71d600008b06a0581d50000000a31590fa0000000000000a20f908a1581d404208904d1d30000001570c90691d20f81560c81d11d00000001551540000001531520000880f702f0001510f60a10001500000000001cf0771ce1cd14f0f50f40000c70c603b0f301002b04c00b01800601200300a00c017,
0x11630300340210000000000a80cf0ce0a707c0000000001e71e60000001620000cd16107b0cc0ff07a0cb1601e51e40fe07915f15e1e30000000001e20000001e10001e00ca15d0430000a60fd0fc00000015c1df0fb0001de1dd00000015b1dc07815a1db1da0000000000a506b0a40000000000001d91d8,
0x10001671f60000000001040350000441f50000000000001f40000000000001f30000000000000ac00016605c1f207d0001f10001f00000d108d0001030001ef00000000000000008c0000000000001ee00010205b00004e06c1ed0371ec1eb0ab16500016405a0001010001ea1e90aa1e80000590d00a9100,
0x12082072060000001710000d408e20500000000000000000020410a06d0d320310920217000016f0d216e00020100000016d00020010810716c0ad1ff1fe16b00010616a1fd0000000001fc1051fb0001fa1f91f80000000000000000001690000001680000000000000000000000000000000000001f7000,
0x117b08f00000000000000000000021600005f00000000000000021521421300005e00021200017a10d0000000001792110000000000000000af17800017717621020f00020e10c00000020d00000000017500000000000000000017405d17300000000017200020c0000ae00000000000020b00010b20a209,
0x100022722618017f00000017e00022522400009000017d00000000000004f0000190000000000000002232222210000000d500000000000000000000000011101600022000021f00011000000006e21e00000000000021d00000000010f00000000000000000021c00021b21a01321910e00000021821717c,
0x100009518f09411709318e23323207f23100023018d00009218c18b22f11618a07e11500022e0001890b022d00009100006f00022c00000018818700000000000000000000005022b1860000000600001851841831140d700018200000000011300018122a0000000000000000000d6229228000000112000,
0x10000002460002452442430000000221980b40000820dd0001970812420b324124000023f00019623e0000dc00023d11c23c00011b07000000023b00011a03c19500000023a0000000000000000000002390db1940801190da0b21931180d92380002371920d81912362352340000000000000000b1190000,
0x10e30000001270b90b80000000000002510002500e212600000002300024f1250000000000150140000e10000001240610b700000000000924e0000b607112300000000024d0830000b504619b00012200000000000000024c00024b12104524a0e024912011f11e0df05100009611d00019a1992482470de,
0x103d00000005206226126000000025f25e25d25c25b00000000000000025a00000000000025900000000000019d00000025800000000025700000000000000025600025500000019c0000000002540000e50000000bb0380240000001290002530000000000000e41280720002520ba00000000001a047000,
0x100000000000000003605306407407304903203104026a0002690002682670001380000000001370e91360e82661351340841331a40000000000002652642631321310be1a31301a203f1a109a1a019f0e703e09912f0bd01d03a26212e06312d0980e60480bc12c12b12a03902c00e02619e09702501c011,
0x10000000000000000ed0000000000000000000000ec00027a1ad0000000000551ac27909b13b1ab0000001aa00013a0c00eb0002780bf2770002760001a91392750ea0000000000002741a81a70000000000000000000000541a62732722712700001a500000000000000026f26e00026d26c00026b000000,
0x100000000000000000000000000000000000000000000000000027c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027b0ee000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027f27e27d000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000
]
noncomputable def c_K_3 : List Nat := unpack 12 c_Kw_3
def c_P_3 : List Nat := [
0x102650e06140b25500026901a02650e06140b19b00026700302650e2610001c913b02650e12d00011f00e02650e06140b19b26624d00006d00725740425320622940725400605122422f40925f4a803902802425208240b19c4ca01c04a03826c2504ec0bc06c0e540325e40125d3ff25c40d25b00050f026,
0x14ed1bd1ad1a04a80391c20f21c913b1c71a21c51a14ca01c1c12221bf2211bd2200004ed3c827f02650e06140b2600002750060e550e06140b25a06d2520002720750e550e06140b25906d25100027000402650e06140b25800026f02702650e06140b19c00026d0740e550e06140b25606d24e00026a000,
0x106b24f1bd1ad27000426d07426700311926e11726c11d12f11b03e4ca01c11f12d06d06250f12c3c510f3c021b1c921a3be2160004ed1bf28002031000811200a06e00206901406b12326a00026901a26700311926d11726b11526a11d12f11b03e4ca01c11f12d06d06250f12c3bf17b1c917a3bc215000,
0x102901d4ec0bb0000fb02801d4ec12b00004b02c02f11600a3100081150bf1130ea06e0020690143bf2171c00f21c31a011909906b0ba4a80391bf2801bd1ad3c827f27500626a0002670031c913b11f00e06d0071c71a211d12f1c51a111b03e4ca01c0004ed01d00a1150331130ea31000806e002069019,
0x103f0f52680f32670f12660fb0bb4ed12a1a520b39a20a00004c19b04900904b0df04911f04711a3a217539920600024504c24e19f28200904b0b304908104711a39c17139920500024504c24819d2810f21c51a51c32721c12711bf2701bd26f11c2734ed01d1c913b50f0260001c600101d4ec0470001a5,
0x118020f38409b00904b0df04911e04706f2f80fe2ef15900024504c24e0f51b000904b0b30490dc04706f2f20fc2ef1da00024504c2480f31af00904b0df04911e04706f2f80ca2ef1d900024504c24e0f11ae1a74cb0390f90524a90e61a000f1a50294ed01d0001c411a19c19e19a1a213c0170f90720f7,
0x122322c0d32850410d20050cf0e92d018e0d127402a00b0d50e80d700d0270d90290930251883800d23771fb0004ca22322c17822617a17d2840682cf2300ce00502a00b0d50e70d31330d11320d700d02907f0270d90251883801083771fa0004ca22322522c17928302a17f17017d0d317b08d179204000,
0x111302031502231000826a00026700304b12b4ed12a1a517311f1641171e91151e800039d39a04c31311811a06f13d00904b02c04923f04723d00039a04c2f024728604b15b1f91591f81571f700015c3620640050d11d00cf1cf0000d60d20d42cd09c00b02b1380270b10250af2d608a2cd0c700002817c,
0x102e2af1cd0ac01100717e00517d0b31cc0b114e0af0f400020220520b2ad28700206b0b806901326f02726a00006d06250f09711f1ef3181ee3151eb00006e11705600206904606b0e127000426d07406d06250f09731b1f03161ed11f1013141ea00006e11505500904908104719524905a24616311c00a,
0x106415d01b0b30104a905100201600000400620e0080850170fb0280f70a70f50cd0f30a60f107b0000f820f2fc1b10170f50cd0f30a60f107b0f70a72fd19a0460090fb0bb4ed03804b0820490b400004c0f806920f2523a70c004b15b26415926315726215d01b0004a80080b108401600904f0032262b4,
0x10000f806b2090491b30050d30a40d106a0cf0680d50f70d700d4cb0242db03b2cf09102907d2cd22d0001802242222302010272880110b10c60af0c50ad03a2aa08f00808520f0432010ff31f0373110702750062670030b30104a905100717e00000406b2021191b20110af1540ad1532b922b0b1084362,
0x101a26700311f00e50f02600022306b09d0153c40b91c600127000424f0de3a317731b05b0001a306b11b04722c13e0123be1241c600126a00024919639d17231506b0001a306b11b0472262890170f30a60f107b0f515e0f70fd2fd0452f719825301824d06d3c90ba3c31261c60010fb02827500626f027,
0x10d500808520a07c20403600506e31a04631401306800206f0e436206427500627000426a00006d00715d01b0b30104a905100709031f1f400006a20e1190c106436306e15d01b0041b220f0434a909920310011800a1130a911705611505511b0cf11d05331f03731306006f0083110701c6001275006269,
0x124905a04d05411c00a11702f1150331130203180e231502231000806e02d26f02726a00026700311f00e04b12b4ed12a1a517300039d3a006a11a11813f0aa31401311200a06800211d0531170561150551c600126a00011f00e06d00750f02600006a11a11806e02d0110b10870ad02e0af0762b504f2af,
0x100304e2b402e2ab03a0004a820120b0ad09e01600505f00304e2b402e2ab03a0ac0110af28a20b1f12051ec20016231b0713150223100080b301000703c0b108427000426a0002670030092784a909900011906f01e01600511100304e2ae0762ab0c50000060082012040af28a00904724604908124c0d0,
0x131c12731a04606800206b0700b301006f01e2720752700042670034a909906d06250f09711f1e72001620001193111b417c00401635516600304e15a04b2ab0c51571301591310ae0110b108415d01b0b301000703c0004a82010ac00808604b15b1661591f535417c0040161570bd15d01b00703c00904f,
0x110817f10717b0ac18102b4cb0243810d902909337b0920000d620522622c0271400450480092fc1b10f90354ed03804b08200020f2521a304604c1b50c60b00112aa08f2010ff0b30100af0763111b44a90992af0d50001192050ac00928b0110af1520b10872b71872b504f0080860ad09e20c1f220a07c,
0x114106f01e1c600126f02726a00006d0070fb0bb4ed0382f609504b11c00011924c0f804d28d00206901906b0b53c50153ba05e1c600127000426700306d00724f0442440db2f80fe2ef15900006e04d0f514102a17f13617d0e817b1351790e718102b02b0942d01570004ca2052270d528c02a17d0d2179,
0x111920e0650da02a00b22c1770271193a20de23105d0461b53a70c025301824e0153c40193c902338409b1c600127500627000418102b0290254cb09631e0430d71d60001191a30240f804c2d706920f1420212f20422480122040363be01431401306800206b0b83181022080780f60170f315d0f11e20f5,
0x105d3a424a2da06a2d81d83a70c00461b50d00052530180cf0572500d43c90232d71423c60e306800206b03731e0430d700d02902520e06504d28d06f01e1c600127500627207506d0074cb19f0001190d41a324c0d20240f828e1002021b200506e31306006a0c136206426901a15d01b4a9051007090000,
0x11190f937f0d328f14022d0cc2270c92f90442f302124e0152480122040363c40193be01431401306800206b03702600b02b09a31e0430d700d02902504c0350f828e20e06506f01e1c600127500627000426a00006d0074cb19f4ed03804b11c0001190d41a324c0d20241b623902a00b22e17802703b231,
0x102138010937a10724e01520a07c24801220403617e02a3c401931a0463be01431401317d26506800202b09a06b03704c03531e0431a200f20e06506f01e1c60011a502927500627000426a00006d0071a105219f06319d07319b0724ed01c0290254cb09618120117b0d117916d2d608a0d71d42d40a2000,
0x102124e0152480122040363c40193be01431401306800202b09a06b03704c03531e04318102b0d700d0290251a200f20e06506f01e1c600127500627000426a00006d0071a105219f06319d07319b0724cb19e1a50474ed1290fb15f2f61e40001190f922b29000b02519202709222d0cc2270c92f90442f3,
0x10ce0051a50291a105219f06319d07319b0720d50e70d31330d11324ed01c0d700d4cb19d1811fd3781fc0000f917929102a17f13617d0e817b1351790e718102b0004ca02a0d501f02a17f13617d0e80d40050d328f17b0d117916d0d11580cf0f937e2342d423302400b02714022d0cc2270c92f90442f3,
0x10b301000703c0000d417e17b0cf4a820b1b701600318420a07c0051ac35f16831a04615804b0680021570bd06b03700908f2ab03a15b0eb31e0432010ff0ac01120e0653111b406f01e27500627000406d0070b10ed0af0ec15d01b0b301000703c0000d417e17b0cf4a811914309a04c03502a1a31a200f,
0x10be02b09a04c0351a200f2cd09c1c60011a50292670031a105219f06319d07319b0720d51350d313450f0bc4ed01c0d700d0290254cb19d38120237f0d11811ff37a0ac3771040000f917e17b4a81b80160031840051ac35f16815804b1570bd00908f2ab03a15b0eb20109e0ac0110b10ed0af0ec15d01b,
0x10533170e131306006f0083110701c600126d07426901a26700311f00e50f0bc4ed01c4cb02400002a02837d2cf2d311806b1440b53ba05e06a13f2440db3a110b39c05c2ef15a22b19122609222311402600b02511722c1602f824924f11011b1a43c521e1c21a61191432d50f920b1b70ce0050d10830f7,
0x123122522722211b29300f19f17919d10c1a305d3a70c020e09019b0491a10e61a50474ed03800605104b0820004a92310692520f804c29200f1a303519f06319d07319b0721a50474ed12904d0210fb1df2f20c90001a02272490f914500b02518f02709122908b22505911a00a1130a911705611505511d,
0x100026700311f00e0000f61a011806a11a0ee0170f10ca0f31dd2f90442f00b20f514104c2920f914525301824e01524801224708e3c90233c40193be0143bd0b606800206f0081c60010fb02827500627000426a00026901a2670031a10e60f703d06d06250f09731e03411f1643120593110a80004a906a,
0x10f92950123be01406800206f0222491451c600126a00006d06250f09711f10131404d0001a006a11b0f92272940350f80171a200f19b0490f51b00f31af0f11ae19f28219d28124f0ab24905a04d05424405811c00a11702f11503311302031b07131502231000806e02d1a50290fb0284ed01d27000426a,
0x137b37d3852cc2cf2d02d34a91ba0af2220a831000806e00202400b06901326a00026700306d00702709231506b00002a02837b2cc06a11b2261b91a91c510d06e0023be21906901324819704c03531506b2f315c1a200f19f06319d07319b0722272941c60011a50294ed01d26a00006d0070001a006a11b,
0x102904b02c27500627000426a00004d0be0f61a61c31a44ed01c4cb03906d06250f09731e03411f10131404d0000d417e4a811820a06a2272311a011b14629323003b2240912231142da0a302600b02507e0ce0052261b911a0ee06b1441190991a10e60f703d0d512e0d71d20d31560d10c800002a028376,
0x10bc4ed01c0004ca1180f806a1a211a06613f3a110b39c05c1a200f19f03119d03019b03f0f60ee11b1461a50294ed01c4cb0240292360000d417e4a811820a06a22723122a1a02960090490b40470503a605d25301824e0151a200f3c90233c40192f90cb19f03119d03006800206f02219b0491c60011a5,
0x102a0d44ca17e17b2272990170f30fc0fb0280f52760f12752f30210000f819a19e2490f604d2981f635622415804b2020fa1570bd2f00b200201600913a04c0484ed03815d01b00703c04b2400004a80ad15a0041a12460f729700a11702f11503311302031000811d1a506e02d26700311f00e1c41a750f,
0x119122409122311406b1440ac01102600b0b10ed0af0ec0f91b820b1b71191430b301002507e4a91ba2da0a32d60572d50f92d20f82d104c2ce0680ce0052cd09c1c60010fb02804b02c27500627000426a00026901a26700306d0070d31340d10830d700d02902538408d37f0d137c16c37a0ac377104000,
0x10ac37916937710400002a0d44ca17e17b29a0170f50cd0f107b0f30792fd0452f82480480090470de04d2980f729725301824e01524801224708e3c90233c40193be0143bd0b606800206f00831e0343120593110a811a0661a30ae19f17519b20e3a317600505f1a029615b0eb2b402e23003b22c0b122b,
0x10bd3a517839b0ad06e02d15604b1a206611b1b915b0eb1592792b71512ac0f306b1440ac0110b10ed0af0ec0f91b811914315d01b0b301022f2384a91ba2d91d72d20f82ce06822518a2d12320ce00502400b0270922272992cd09c26901a26700311f00e0d31340d10830d700d02902538408d37c16c37a,
0x129c28720a07c20403620310031a0463140133130b606800206b12306f01e27000426a00026901a06d06250f12c1c917a0003bd2ad11929b0050d31330d11320cf1a30d700d00002a0d44ca1790672862f10fa24616304d0be0f60ee11c00a1a121011702f11503311302020322520c1863120e0310008008,
0x11c600127500627000426f02726a00026901a0b301000703c18120331e03400024711b06917817a0272313814a80f729e01600311200517d2b30a02ac0f30000060082022090ad29d0090490b404719539b0ad3a605d1a200f1a104819f03119d03019b03f1a50474ed03804b0820002472242312520f704c,
0x12080ac29f0521a02954ed01d00006a11b0f90ef0160031120051112b30f52ae0760ae0110ad29d2080782f609524d06d3c30b731808c22a0d737e16e17c02a17f06c0b108420b07a2050422031de00913a2f90442f30212f124104c29c2250593130b625301824e0152480123bc08e3c40193be0143c9023,
0x101f1180ee02b09a04c0351a200f1a105219f06319d07319b07218102b0d700d0290251792911c60011a50294ed01d27000426f02726a00006d0074cb19e0000f611a06a0f92a018100401635c16700318315a04b1571302b50f61591310ae0110b108400928b15d01b0b30104a90510070d600011920520b,
0x124924f04d0f01923801092d605717e02a0ce00517d10517b1690d31560d10c837818a2ce22e22415b2f00b224708e3bd29b2ac0f302400b0ac29f02714020910222d0cc3190b72f90442271453c206d24e01520a07c24801220403624c0953c401931a0463be0143140132f71e306800222b29006f01e0d5,
0x11610f30792f20802fa1202f80500460090490452530183c902304d0f031e0432fc1b12500d424e0152480123c60e33c40193be01406800206f01e20e0c11c60010fb02804b02c27500627207527000426a00006d0070000f606a0f81192a10170f10ca0f30fc0f51410fb0282f90442f30210000f60f806e,
0x131f03731306006f00831107006a2a21c600127500626901a26700311f00e50f0260000f611a0320170f51b00f31af0f11ae24f0ab24905a04d05424405811c00a11702f11503311302031b07131502231000806e02d1192a10f92a00fb02827000426a00026700311f00e0000f611a06a2a20170f50a50f1,
0x12db1942d007e0d501f02400b02b2a30d700d02711902907d0004ca2222303852272a401600304e00505f2b402e2ab03a20b09e0ac0860072274a912e2001550091aa2051570d409c0d30c72d10942cc1890000d622222702b2a306520f04300031e11909f04320e06511800a1130a911705611505511d053,
0x10700491b304b02c26700300006b20924f2490f60460f81bb04e00201600505f2b402e2ab03a00703c20b09e0ac0864a912e2001550091aa0d409c0d30c72cc1890000d622202b04a0050d30a40d106a0cf0a32db19402400b0d501f0d700d02923a0271190004ca23038502a0c20050d106a0d30410cf04c,
0x12f80500461bb0fb02800020924f24906b0f60f82a700f19f06319d07319b0491a50294ed01d04d2770001a21a00f92a60db04c0352ef15a0f81bb24e01524505e3bb0b53c40b922309d04713e1c60012700042670034ed01c4cb02402907f31b05b00006b11b20922c2490f61a32a50f004c00906f008311,
0x101a2f904400006b0f624f04d1bc00f1a105219f0631a303519d1710f81b319b0491a50474ed03804d19704b0b339d0812f30dc00006b2092480492a92a61a10520f82a724e0153c40b91a32a51c60012700044ed01c4cb02402907f31b05b00006b11b20922c2490f62a80170f50a50f10fb0f30792f2080,
0x131412423103422b08c4cb03e02907d3bf01231f0373190b80492a911a03222309d1c600127500627000426f02726a0001a50470fb0bb4ed03804b0b300006b0f62092482aa0170f315d0f915b2f00b22f609522505924d06d24708e3c31263bd1233130600f50fe0f10ca11a0321c60010fb02826f027269,
0x104d1bc24e01520b04f3c40b92b402e31b05b0ac01122d0d80b11500af0762d70692b31822af0d50d00050080852041060d30410cf04c00506e37a2312d007e36206402400b15d01b0b30100270d74a909837e16f00709017e02a17d0d317b08d20f09b1790670d501f3852a402b04a22606b18102b0d700d,
0x117e02a17d0d317b08d20f09b1790673850c20d501f02b04a18102b0d700d23103422b08c4cb03e22505922c2a802907d31f0373190b83130602482aa11a03222309d27500626f02726901a00006b0f62092ab2690f40170f127b19e00f1a117619d20f0f91600f30791a313e3a20de2f805019b049046009,
0x101a26700300006b0f60c30170f30790f915c0f50a50f10fb0fb0282f80502f20800000f624f2262490472ac17f2ad0f420316a0ae01137918b0b10870ad02e2ce0682b504f0ce00500808520a06c0d10690d30a200506e3801172d60d82d523536206402400b15d01b0b30100270d74a909837e16f007090,
0x108d20f09b3620641790673850c20d501f15d01b0b301002b04a4a905118102b0d700d0070d62310344cb03e22908b22505902907d25301824d06d24505e3c90ba31f0373c31263170e13130603bb0b52092ab11a03222309d1c60011a50290fb02804b02c4ed01d27500627000426f02726d07426a000269,
0x11980480090472ac2480123be12419b04931506b04d1bc22707e24e0152d10413c40b90d200531b05b0d10a10cf06822d1172d318f2cf18b02400b38106c37c20037816a02728820b04f20618020217f20008f2b40872b114f2ad14e2ab0c60b00110af0f50ad0a02b211300808500506e17e02a17d0d317b,
0x106b0252ae0110b10c60af0c50ad03a2aa08f00808500506e3620642011db20f0a715d01b0b301000703c2ef23b2fd0454a903d25301824505e3c90ba3bb0b50f60c31c600127500626700300006b0492ad0351a200f0f80171a120819d10c0f30a60f107b19f20c0f515e39911b3a70b42fd0453a11992f7,
0x104804600904d24c2fd0ce20f09b3850c20d501f02b04a18102b0d700d2310344cb02411a00a11909f1130a911705611505502907d25301811d05319f03119d03019b03f3c90ba31f03731306006f0083110700492ad0f60c322309d1c60011a502904b02c4ed01d27500626901a26700311f00e50f026000,
0x100b02b04a0d700d22b08c22908b2250594cb02411a00a11909f1130a911705611505502907d11d05331f0373190b83170e131306006f0083110700252ae22309d1c600127500626f02726d07426901a26700311f00e50f02600006b00c0050d10690d30410cf04c2d60d82d007e22c13e2262891a200f1a1,
0x135c16715a04b06b00c26901a15913115713015d01b0070d639c05c2b50f60002270d41801780272ce17a2313814a820804c1a01a31180080af2b004f2b408720a06c17e27a0b00110af0f50ad0a00b30102b21130000d40d13814a82080092af0050d30a20d10a10cf0682d51902d30b02cf0910d501f026,
0x14a800820e1470e031313d26901a00039a39d11804c06f11a2b10ad39a13d22518c3120e037910506e02d11b14617c02a06b00c26901a39c05c17f06c0002270d41801780272ce17a2313814a804c1a01a311820a1bd0ad39a13d22518c3120e037910506e02d17c02a11b14617f06c20b183002016005181,
0x104d11a00a11d0581130ea1bd17b3150223100083be2b226a00026700311f00e1171391150bf0002271c01182441be06f2b300a11302011d05831000811b1a91171391150bf06e00206901406b00c26a00026700311f00e06d0071c52180002271c01182441be3be2b206e00408536206415d01b007090000,
0x106a2d70692cf0c83a20ae1191b61a200f3c321d17b08302600b0d000506b00c1790670d501f1c600127500606d0071a104819f03119d03019b03f1a50474ed03818102b0290254cb0960b30104a905104d09504b11c24d0dd02b0940070d62f70780d70890d30410cf04c0000242272d122d0f70472082b4,
0x10011a50294ed01d27500627207527000426d07426a0004a903d31e03431608b0002292310f70470f806911b1be03431f02311a02d06800206f2b324506f3c80181bf10f2ef07725219a3c411020109e2fc0a724e11d0ac0110b108420e1472f807a0af2b00092af3a605d1c121c20a1bd23003b3801182da,
0x10d20d42292310f70472090f80692b50110af1520ad02e0b114f2b71872b504f2b01800081472071e120f0c02f52423a605d39e1741a200f1a104804d02120c1e520a0cb2f20802fa1202f80502530182500d424e01524b10e24801219f03119d03019b03f3c60e33c40193be0140b30103c90233c11251c6,
0x14a903d4ed01c18102b0290254cb09602b0940d70890d30410cf04c0000242272d122d0f70470f82b61b61a200f24d06d1a10483c30b704d0212f208031810211802d24801206f12831c1273be01411b1be06b00c1c600127207526f02726a00019f03119d03019b03f1a50474ed1290fb15f2f60fd000024,
0x101d0000f70f90401bd20b07a1a10482f911d3a20ae04d05424f0ab1a206611c00a11b04d11702f11503311302031b07111901e31502231000806e0020692b523003b3801182280b02da06a2d70692d20a12cf0c817b08302600b0d00052082b406b00c1790670d501f27000426a00026700311f00e06d007,
0x119d03006b00c19b0491c60011a502904b02c4ed01d27500626d07426a00011f00e06d00750f02600022722923122d0f704604c1bf00a11702f11302011b04d11d05a31502231000811901e26a00026700311f00e1150bf0002272491be06f2b70be04c0351a200f1a105219f03119d03019b03f1a50294ed,
0x117802717a2313810f704d0692b90160051110032232ae0762ad0f40000060082042030af2b800a11909f11b08b1130aa31f02331712531401311705611505511d05306800206f2b71bf10f3c010e3c80183c411024a2442480812520b424e11f39c05c39e1743a605d3a20ae1a200f0480091a104819f031,
0x12b402e2b30a02f60950ac01124d06d0af2b83c30b72020fa31808c2f00b222a0d724729e37e16e11a02d11903617c02a17f06c20b07a2050422f30212f904424e01524801206f12831c1273c40193140133be0140b301000703c06b00c0b10841c600127207527000426f02726a00000913a4a903d000180,
0x111302011901e31502211d05431000806e0020692b904c1bf23003b3801182280b02da06a2d70692d20a10472b617b08302600b0d00050f904006b00c1790670d501f26a00026700311f00e06d00718102b0290254cb09602b0940d70890d30410cf04c0000242272d122d0f72ba01600505f003112208078,
0x126d07426a00006d0070002272292310f62bc00904705004b2450492432f90792f41e000024f24a04c0f32bb00904b0820490450470802fc0cd2f30a500024925204c0f51c000f1a305d1a121119f17919d10c3a70c019b0491a50474ed03804b0820002310f806925204c20f14804d11a00a11702f115033,
0x106d00750f0bc4ed01c4cb02402907f00022c20a06e2bd0090490450471202fc07b2fb1610f00170f32bb0f51c004d0f02530182500d424e01524b10e2480123c90233c60e33c40193c11253be01406800206f02231e03431608b31404d0f90ef06b0c311a0321c60010fb02804b02c275006272075270004,
0x11a104819f03119d03019b03f1a50474ed0380b30104a905104b0b30071850002270272d40f717f20a11811a24524825304c2be0110af1540ad1530b11502b922c2b31820000b220920f0091490aa11200a11b05b11907c31a04631401306800211d05306b00c1170561150551c600127000426a00011f00e,
0x10290254cb09602b0940d70890d30410cf04c0000242272d10c401600505f00304e2b402e2ab03a0ac08600914920007720e0ce2080782ee06f2fc1212f60dd04600924c0d011c00a0490813180e21171391150bf1130ea1c12141bf2131bd21239c05c06e02d3ba05e1a200f06b00c1c600126f02711f00e,
0x14a90980000242270f717f06f1c12be24905a04d05424405825210311c00a11b04d11702f11503311302031e0e411901e31502231000806e2bd20b10917e02a17d0d23810d922d2ba0f62bc23003b2280b02da06a2d51582d20a117b08302600b0d00051790670d501f27500626a00026700311f00e18102b,
0x12b402e2ab03a0ac08600914920007720e0ce2080782ee06f2fc1212f60dd04600904908125210324c0d024905a04d05424405839c05c11c00a11702f1150331130201a206611b04d31e0e43180e23150223100084cb0390b301000703c0f904006b00c11901e04b02c27500626f02726a00026700311f00e,
0x10034cb03e0002270d00f706911b04c02b2bf0050d31380cf0e917d16b1791fe02a0c223114804d0210d528c2f20420d713737a1072040363841702530182480123c90233140133be0144cb0390f904031e09f20e0651c600127500626a0004a90980002270d00f717f0691191c201600505f00304e20b09e,
0x104023003b22c0b12280b02da0a32d60572d20f80002270f706911b04c0270cf2c00cb20b1d52f80500d40050460090d308a0cf05704911b24505e2d70da39810a3bb12222c05b3100cf22204a24e0151a200f1a104819f03119d0303c401931a0460d700d19b0491c60011a502904b02c4ed01d270004267,
0x10aa0290250d71371191c21170561150550d108824e0151a200f1a104819f03119d0303c401931401306800211d0534cb0390b301006f1c12d10c40f904006b00c19b0491c60011a502904b02c4ed01d27500627000426f02726a00011f00e06d00750f0264a90980000242270f717f04c2c11be0461bf0f9,
0x106d00750f0264a90980000242270f717f1c30110b10870ad0a02b504f2b21130af07620a0cb2090fd2af0d52f80502f724700814704600920f14804919925301824d06d3c90233c30b731e03431808c3a020d23003b22a1902da0a42d40a22041060d20050cf2c037a1160d501f02600b02b2bf11a00a113,
0x10d40052cd11522204a0d31380cf0e902a00b17d0d217910802711638106c37b10611a00a1130aa02902520b07a2050420d71371191c22f30212f90441170561150550d108824e0152480123c40193140133be01406800211d0534cb03904c2c106f1c12d10c406b00c1c600127000426a00026700311f00e,
0x111a22a1182c400206904606b00c27000406d00706f1ab31b05b00002b22c11b14a11637b16b02600b17c02a18102b02902517906717b29a0d501f4cb03917f1c32d10c44a903d0000242270f702a2c30050d308a0cf0570d51a82d70da0000d00d617e22d02b2c20db24505e2ef0773bb1222010f73100cf,
0x100311f00e4a903d0000242270f72c51421a213c04d0212f20421c521f2040362480123c40193140133be0140680020f904006b00c20e06506f01e1c600127000426a00006d00719f03119d03019b03f4ed01c4cb02402907f0000240f722c2d711a1191c405c39d13f3a110b1a206606b00c0002270f84ca,
0x10f10fb06b0c311a0320fb0282f80502f20800000f624924f0472c60ad39a2b122528304d0541780e911c00a0ce00511702f1150331130200d30a239c05c3100082d52371a206606e02d22a2c41191c411b14a2d619322204a22d2c20d700d0d51a80d10884cb03902a2c317f1c32d10c40f904006b00c267,
0x126901a4cb03e25204524623e2fc07b2f01dc0000d011b0690490d40270f12c80170f527e0f327d0f127c1a310a39911b24505e3bb1223100cf22204a0d40050d308a0cf0570d700d2d70da4cb03e0f90ef22c14a06b0c311a0321c60010fb0282670030000d00f606904902b2c70ef0f80170f30790f50a5,
0x10680020d700d02902506f0224cb03e0f90ef31404d11a0320d10880f72c52d10c406b00c1c60010fb02804b02c27500627000426a00006d0070000242270f10050d30a40cf0a30000d00d60d42da2c90050d30a40cf0682db03b2cf09123103422505931f0233130b60d700d3c80183bc08e1c6001275006,
0x131b07131000806e00217b0ac0d108806901306b00c27000426a00026700306d0070d700d4cb02402909337b0922d118d31506b0002260d402717811b2ca0a60f20172fd0450f51c02530183c902331e03423003b2da2c90f12c80d501f02600b02b2c70480090472c604d0f024e0152480123c40193be014,
0x10004ca11a22d06f1c50050d308a0cf0570000d60d40d02d62cc01600505f00304e2b402e2ab03a0ac08600914920e0ce20b07a2080782000772ee06f2f60dd2fc1212f911d0b301000703c0460094a903d04b0df04911f0000f724524d24e25304c3a32cb0050cf0570d32852d70b117d28422d1652220a8,
0x10881790670d501f0d700d2d118d4cb02402600b0290932270f106b00c1c60014ed01d26a00006d00700002402a14b2cb25210324f0ab24c0d004d05424405811c00a11702f1150331130203a20ae1a206631e0e431b0713180e23100080f904006b00c0f603211901e27500627000426f02726700311f00e,
0x13140133be01406800206f1c506b00c1c600104b02c27500626a00006d00719f03119d03019b03f4ed01c4cb02402909300022622d0f711a1c614204d0211a213c2f20422480121c510d20e0c12040363be01431401311802d0680020f904019f03119d03019b03f06f1c50f603222c0b111b2ca2d62cc0d1,
0x102422d1c60f60322d018e02909311b2cd02a14b2270f106b00c04b02c26a00026700311f00e00002414c00206901306f1ab31506b02a14b2270f106b00c26a00006d00700002411b2cd00904719604904525301804d02139d1722fc0a73c90232f20421a213c20e0c131e09f2040361c510d11802d248012,
0x109c0d71d10d30c70004ca2cd1c71152cc0af02414c22204a0000d602b14d0090490dc04706f24905a24405804d0be11c00a2f20422ef0771a120711702f1150331130202041d32010f73150223100080d40052cd11539810a06e02d0d106922204a1a20661191c42d61930f90400d70890d30410cf04c4cb,
0x105424405811c00a39920911702f1150331130202230af1a206631d12831b0713150223100080b30102cd1c702414c0f904006b00c11901e04b02c27207527000426a00026700311f00e4a903d0004ca0f711a06f2cf01600505f00304e2b402e2ab03a0ac0860071850004a820a2010082ce14d02a01f0d4,
0x109f20403611802d2480123140133be01406800206f2cf02b14d0f904006b00c1c600127500626a00006d00718102b0d700d0004ca0f711a2d00110b11ce0af0f60ad1512ae2282b422a2b61860082ce20007720d1e620b07a2050422ee23c2fb24b2f911e2f30dc04800904711a2511f324f0ab24905a04d,
0x14ca00d0000d72d32d12d70690000d12d20d822c1c902414c0002d62d10320f72d011b1c84cb02402907f00022c1c90a82230af31000806e0020690462cd1c702414b02b14a06b00c27000426700306d0074cb02402907f31b05b00022c11b1c81482300c225301804d02138409b3c90232f204220e0c131e,
0x10000f62d800206901306f07131506b31a1652271ca22c1c806b00c27000426a00006d00700011b1cb07e2d12d70240f10002271ca0050d52d60d12d20d70890d30410cf04c0002d12d701f4cb2d502b2d40000d52d603211b03e0f703d4a80390004cb2d52d30d614d00002b2d403211b03e0f703d4a8039,
0x11c60f62d811b1cb2271ca22c1c90002d91cb11a032
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 12 c_P_3 (by decide +kernel)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  size_of_unsat2 3 4 f_3 rows_3 (by decide) unsat_3

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_2 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_2_0]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_1_2_0]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_0_0_1]; exact lower_1)

end PEqualNP.Outside.V_meta_125606__k8

theorem PEqualNP.Outside.V_meta_125606__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187201868831358752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9187201868831358752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125606__k8.upper, PEqualNP.Outside.V_meta_125606__k8.lower_0⟩
