import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125939__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (14757438307420402679 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (0xaadda0df : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (0xfacb : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (0xc9 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [4, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [10, 12]⟩], 13⟩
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
theorem eq_1_0_1 : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem eq_2_0_0 : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

def rows_3 : List ℕ := [0,1,2,3,4,5,6,7]
def F_3 : List (List ℕ) := enc2 3 4 (rowFun 3 f_3) rows_3
def c_Kw_3 : List Nat := [
0x100000000000000012a0000000000840dd1290001ad0001281271260000000000ae0ad06e0001ac0dc06d0831250001ab1aa0ac1241230001a91221210000001a81a70000000000000001201a60000000000001a500011f11e0820000001a411d1a30db0da0d911c03801a08100400901502300b01002f021,
0x10e408b08a0890001bc00005e0e30000000000001bb0000e200012f0000000000000000000000000000000000001ba1b90e112e0001b80001b71b61b50000000b612d0000000e01b40b50b412c04f0001b307012b0b308806f1b20001b11b00b20b10870860850000df0000b00de0af0000000001af0001ae,
0x10001c21c11c00000ea0001340450e90bc0000000000000e80001bf1330001be00000000000000000005f00000000000000000000000008f02b0000710000330000000000bb0001bd1321310e700000000000000008e0321300e60000000310440000000ba0b90b808d00004304203000008c0000e50b7000,
0x10bd0600510500001d50000ef0ee13f0001d41d31d20000000000000001d100000000013e0000001d00000001cf0001ce13d13c00013b13a1391cd0000001cc1381cb1ca0000000001370ed1360000001c91c81c70001350000000000000000000000000000000000000000000000ec1c61c50000eb1c41c3,
0x100002214a1dc0000000000000000f40000750251491480000000740730720000531470001db0c10c00bf0000000000000000000000000001da0000000000000000000000f30920f20000f10000000000000000000000000000000000be0911461d91450f01440001d81431d70001421d6141000090052140,
0x114f1ea1e90001e81e70001e60000f60000000931e51e400000000000014e0000000391e300000000014d14c14b0000001e20000000000000000000000001e10000000000000000000000000000260000000000000001e00000000001df0f50000000001de0000000000000240000000000000000001dd000,
0x11581fa0960001f91571561f81f70f91f61551f51540000001f41f30c41531f20000f80000000000000c30950001f10000f70940540000001f01ef0000001520000000000000000000000000000000000000001511ee0000000000000000000000000001ed0000001ec0000000001500c20001eb000000000,
0x10fd20b0000000000c600000000000006200020a09a1640000fc0fb20903a20800016316200016109916015f00009807615e20706109715d00000000020615c0c500000000000000020520400020300000000000000000000020220100000020015b0001ff1fe0fa1fd0001fc00000000000015a1590001fb,
0x109e00000002d01716b00000006400000021000000000016a0c700002700000002c01b10200000000001420f00001d01600000000006300000009d00000000003e04609c00000000016920e16816710120d00000000000010000000000000000000000020c00000000000000016600000009b0ff0001650fe,
0x100c00000009f22200022100000000000022000000000000021f00000000000000021e00000000000000021d00000000000021c00000000000016c21b21a2190002182170000000002162152142130660000000650000000001040c90c8000000000000000000212103000000000000211055000000000000,
0x10000000000000001762370370360350580a70a60a52362351750002340000000000000000000cb1741731720a40a30a210617117000000000000016f23323223116e23022f10522e07722d0570280470a10560a016d22c0ca03f22b22a22900000022822722622500000022401c01103400000022301e00d,
0x100000000000000024500000000000000000000024400024300000000000004110a10907b10817a00000007a17904904003b0000000cc04807906800000000000000000017817710724207800000000000000000000000001806724124023f23e00023d23c23b00000000000000000023a239000238000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248247000000000000000246000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024d24c24b00000000000000000017b24a2490000000000000000000000000000000000ce0cd000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x1000000000000000000000000000
]
noncomputable def c_K_3 : List Nat := unpack 12 c_Kw_3
def c_P_3 : List Nat := [
0x126b00216b40a05800026900121640a05800026600e22a50f0050001c917b22950f00500011f00422850f00500006d00d22150f00500040a0582184042122021e740721900609e2241f440921a4a803e02822224620740b16b4ca0c904a22326820e4ec22b06c2273ff21340121440321540d21700050f005,
0x124d02631504306e00a11200306b01c06903d1172381152373bc0f33bb07111d10411b0761190564a803e4ca0c926b00206d00d11f00426900126600e50f0050004ed1bd17c22040a05800027401821f40a05800027206821e40a05800027104921d40a05800026f00721c40a05800026c02d21b40a058000,
0x124d1bd17c1c322c1190561c522d11b0764a803e1c722e11d1044ca0c911f00426900106d00d26f00726600e1c917b0004ed00600311504111303a31201306e00a06b02b06903d1172393be1dc3bb07211d10411b0761190564a803e4ca0c91bd17c11f00426900106d00d26b00226600e50f0050004ed1bf,
0x119f0c019d0bf19b0be1a30271a10a04a803e1a503b0004cb3a624e11b1c50661c32401c123f1bf23e1bd23d11c2411c917b50f0054ed0060001c60002264ed0060001a503b2254ed0060000fb0092244ed00600004b01100311704211503f11303a31201306e00a06b02c06903d3c21df3bb0731c011b1bf,
0x10f80081a10a00f70554ed0061a503b0fb00900004c0f20f419c19e0f019a4a90ce0080f104e0f50870f306e2f20fa2f009804600f0491683a624e0f70550f90464a803e04d0402460b931201324808d3140262530e931f06506e0170fb00904b0112740181c600050f00526b00226900100011d4cb24f037,
0x11062af14f0080200030f50b12323571c300700b0b300c15717d0004a82032050041592501e82ac11c0080200ac02200314e0b12310af16d3591c400700b0b300c0004a820320500415717d08015b1c81591c71571c600015c3620280371a31751a12361a503b4ed00600004c19c19e19a0f901e1751a2037,
0x115d01d0b300c00700b4a90ce19b1430f104e19f14119d1d50f50870f306e2fd1672f60fd39c0fb2f20fa39a1602f009804600f04916804d0402460b931201324808d31402624c08e31809d2530e931f06506e0170fb00904b0112740181c600050f00526f00726b00226900100011d3a704a0220af11d0ad,
0x10922b211f2ab0da0b00220ad1060af17604d04024c08e31809d06e0171571c23570ea1591c53590eb04b01126f0071c600050f00500024411d0b215b0f700910a0220b111f0ad1060af1762b31500080200030f53570ea15a08015925015717d0050f636202820f05d2080e02040b42020b20f60080f901e,
0x115b2f32520220ad0810af1a32ae1ea2ac1e60b116e00402000910a0030f52040b42020b20f60080f306e0f901e19b0be19f0c019d0bf3a704a04d04006e01700700b0b300c3570ea3590eb0f104e0f50b30fb0091c600050f00500024411d4a815b2f32f125100f0470fd04915d2f70e02ee0b1209150200,
0x100402000314e20d0e100910a2040b40f60080f30b52fb0ff2f50c504800f0470982f12510f50b30f104e2460b931201324b0ba3170632510e731d0c70f901e19b0be19f0c019d0bf3a704a04d04006e01700700b0b300c3590eb3601340fb00904b0111c600050f00527206826c02d26900100024411d4a8,
0x112e0f112c2fd20d2fb0ff2f50c504800f0470fa0f312b2f325236013424808d31402624b0ba3170632510e731d0c72530e931f0650f901e19b0be19f0c019d0bf3a704a04d04006e01700700b0b300c36202815d01d0fb00904b0111c600050f00527401827206826c02d26b00200024411d4a815b17e151,
0x13a71673c90382740181c60000002fd1a304706b11b2522541db1c40792240b711a00311917811704811503f11303a3120131bd0f311f00426900100011c3bc1be1c01c206f2530220b11a80af1210ad1200000b22b801f0220af1210ad1202b90530020200051510b116e20f05d20d0e100910a0f60080f5,
0x104c18100f04909704d0cb2ef0b004706004b0110002001a03982450f718000a06b01606f06531802a31e13322a0f923015b2d40832da0af06d00d26f0072740180000d311b0680272550200051e300314d0000062aa35400820117f01917f1d417d0ee17b0ed17913e00018020f38410b04423105231e064,
0x10082f20610f50470f30780f106704c1810f71802440243ba09c3990512230e42490233bf02b19f0f03a109122b02a3190160fb0091c600026600e26f00726b00200020011b22606b1a319a19c1a03102560080f50860f30850f10842ee09704800f0f901e0470600fb00904b01100019a19c19e3982450f6,
0x101e19f03619d03519b0341c600027206806d00d26c02d2690014ed0060000f90250d32071192590a317c0190d201417f1ce17b13c17913b0d51ac0d11260cf12537d1592d31580d701018101b0004ca22802a2070272580140cf06d0d50db0d306c0d10822d00f82ce0c30000d62252022270252570df0f8,
0x111b0b611708a11508911308831004506800a11d01711f00426600e06d00d50f0051c600000022206a11806e10c1ba22e2022fb20c3821d32501e120c1bd3c621131c10206800a06f0633161302d81ae17e01917d0a302b07a17b0a21790a118101b4cb04606b01c3bc0212460392f106f2250c32cf06c04c,
0x10713c01de3bc0213ba07424a20a24603924415e2f51b52f106f2ef1af2291572250c32230c22d31272cf06c2cd0ab04c01e19f03619d03519b03406d00d26c02d2690011c60004ed0060000f90250d325b00311b07911704811503f11303a11d04006e10c11f00400004d2221bc1be1c01c406a11825a003,
0x101806d00d26c02d0000f902520611925c2572260df22406f2f20612f003924902324702120308c3bf02b3bd01c31301504c01e19f03619d03519b0340d70104cb0461c600026b0022690014ed0060000f902511906b18200a06f1780690c61c31dd3170e620725911825a06b01c1c51471c10731bf0721bd,
0x12532240b71c323c1c123b1bf23a11a00311304311704211504111d04031402631201304c01e19f03619d03519b0341c600050f00511f00426b0022690014ed0060000f911806f1830200030530050f620f0e800910831f06506e00a06b1820690c63170e62b801f0b300c36202815d01d4a909e0071ec274,
0x131901631501a3bd01c31301506a25d11d01706f18304c01e19f03619d03519b03411f0041c600026f00726b00226900150f0054ed0060000f911807b15f2440242ee1b03ba03d22210c06800a04c01e19f03619d03519b03406f1831c600026600e06d00d4ed0060000f911806a25d2082461492f01b23bc,
0x10140d50de0d10dd0cf0ae2db0c42311bb2fd09b38410b25203820e0bb3c810331e0c806800a06f06331613020625c06b1820d325b04c01e19f03619d03519b0340d701018101b4cb04611807b1c600027401806d00d26c02d4ed0060000f90250cf06f2250b82f003911a00311703211503024702111302f,
0x10002690010000f906b0d125f01917b1cf17f13917d13837e1fe37a1f817916f2d51282d106d18101b02602e0250cf0290334cb04602b07a2050e531501a11807b2260df2f20612490233bf02b22a1b92f616524d0253c302c04c01e19f03619d03519b0344ed0061c600026f00726b0020000f906b0cf25e,
0x126101917f0ca17d17317b17217917118101b4cb04602b07a04c01e19f03619d03519b0344ed0060000f90d526001917f13717d1ca37815317b1051791702cf08218101b02602e0250cf0290334cb04602b07a20308c31301511807b22406f2f00392470213bd01c04c01e19f03619d03519b0344ed0061c6,
0x119d03519b0341c600026c02d4ed0060000f906926213717e01937815317d0a317b0a21790a12cf06c0d20140d125f0cf25e22406f2f003924702120308c3bd01c3130150d701018101b11807b02602e0250cf0290334cb04602b07a04c01e19f03619d03519b0340d52601c60002690014ed0060000f906b,
0x10e80091084a905631f06527401800006f1190290200030530050f620f0e800910831f06506e00a06926206b2613620282b801f15d01d0b300c00700b4a905611807b27401806d00d0000f90121b62f50fc22825824a0f42060e63c01693160c611807b02602e0250cf0290334cb04602b07a04c01e19f036,
0x111f00426b0022690010004ca02a06f02710d0ca17e0190d401417d1d117b13c17913b0d11260cf12538320337d1592d315822f1be2291bc0d32550d701018101b31706331d0c706904531106226600e27206826c02d0004ca02a06f02711b2630200030530050933620282b801f15d01d0b300c00700b20f,
0x11700d70100d504b0004ca02a0d21790a701917f0ca17d17317b17217917118101b0004ca02a0d504b0ca0d401417e0190d30af0d10dd0cf0ae17d0ee17b0ed17913e2db15b3852052310521a20773a704a1c506611c00311b2630d701018101b1150411170423120131130433140261190290f901250f005,
0x11840140d10dd0cf0ae0000d60d40d22da10e0521a20773a704a1c50662300c411c0032da0ae11b0b70ce0142251f20d11053840ed3791c90d70100d504b11504111704231201311304331402611902902402e02710d0290330f901250f00511f00426b0022690010004ca02a06f0d217b2640140cf16f0d1,
0x12ef15d2f220920f10b17d0ee04800f3850c40470fb23105239d0901a207724808d04d04024508b24b0ba3a704a1c506611c00311b12f18101b3110623170631150411170423120131130433140261190290f90120fb00904b01150f00511f00426b00226900126c02d26600e0004ca06f02517817a2db226,
0x102611902902402e02710d0290330f90120fb00904b01150f00511f00426b00226900127206826f00726c02d26600e0004ca02a06f0d22650220af0d90ad0d82aa0920b11770080200030530050933620282b801f2010b115b17e15d01d0b300c0f60084a909f0f30b50f50b30f104e0071f017e0192f50c5,
0x108e04d04024508b24b0ba3a704a1c506611c0033620282b801f11b0b715d01d0b300c00700b22b1fb2250c32041394a909f2d50dc2cf08217e0190d001417d1380cf06d37a1f62d00f82261842da10e17b2641790a70d701018101b0d504b31106231706331809d31d0c7115041117042312013113043314,
0x10092460f00f204d2661842270f817b0a21790a12da0af2d10ad0d226502402e02710d0290330004ca02a06f0691a62b61ee0ac02220d0e10af11d0f60082af14f0b11770f512e0f30b50f112c0080202fb0ff2f50c500305300509304800f20f10b0471643850c43a109123105215b17e1a20772510e724c,
0x10a40f60080f51851a503b4ed0060f90120fb0090001a20f00f219e1a018626704d0470001a219e1a00f51850080f52480f70a60f10cc0f30cd0f90120fb0094ed0060004ca0d317f1a219f10f03719f23519d23419b1741a503b4ed0060001a21a004c0f52670870f40082f00390f71070f90120fb009000,
0x104d0472f612d0f40080f706a20913d37f1fc24d02522b02a3c302c31901606a00a0690c63171312d40832291572d31271a018619f10f0f30cd0f10cc04b0110f90120fb0091c600026f00706d00d26c02d0004ca06e0d317f0251a211b26816504c0572f70e04ed0060001a124c2080f706a03719d0a519b,
0x100324d02511703211503011302f31009c3c302c31901631501a31301506a00a24507406903d3bb1471c407711b2681a018619f10f0f30cd0f10cc11d0172230c22cd0ab04b0110f90120fb00911f0041c600026600e26f00726b00226900106d00d50f0050004ca06e0d317f0251a218700f0490fe04717a,
0x10e311703211503011302f31009c31901631501a31301506a00a11d01706903d11f00426600e26f00726b00226900106d00d50f0051c60000003ba11a20006e26a04b0d401402b1520d11230cf1222cc0c20d70100004ca0d202522326900f04717a04d0470f40080490750f706a39813f2090702000e3118,
0x10002012042020060ad1100140d11230cf1220000d60d40d22cd0d00140d10dc0d30ad0cf06d0d51aa2d415a2d00952cd15222b0f22270bd2220510002010d639939c3a002b1a326b00311d0b911503f11303a1170481190293120131bd0f33bd14911f0042690011c60000001c02461be11a06f188003119,
0x126a11d01711302f31301511503031501a11703231901606a00a06903d11f00426f00706d00d26600e26b0022690011c600050f00500006e3ba11a04c0220b111e0af1a52ae0c12b21ed0002042080b20ac0090d108015b1c11591c01571bf00015c3551890200090c10051e500314d2af0812ac11c2ab0d8,
0x13bd01c24d0253c302c0f90120fb00904b0111c600026f00726900100006b0f604619f18a18915d01d35417f4a909e2ab0d200020100800603c0220b31a20b10da0af0d90ad0d80002ab0d20220b10da0af0d92aa17f0090d13551890ad11015d01d0b300c00700b20308c2090702050e54a9056118003200,
0x12051b320312a2091b82f31632f11612f70fe04800f04d0cb0b300c4a909e00803c04b01100024624824c0062011a00460f718c0080f50470f30780f106704c1810fb0090f90120000f624519e19c39819a18b0080f50870f30780f10672f003904c00f04909a19d0ef19b1403a00f039d14439b141247021,
0x10860f30850f10840f90120fb0090000f62ef0591100ac0d12031d62051452090f139b16239d0993a109a0b300c00803c00700b4a90a02470213bd01c2490233bf02b24d0253c302c1c600026f00726b0022690010001a120106b04918d2660f30780f106719b04f19d05000039900924604d26c1100ac0d1,
0x10d30ad0090920071e42db15c2d009520126b02a06b3a109123004422d05e22b02a0d70104cb0272270bd2ab0d200031f3991a331831a02439c11b18e1290ce26d2d720102602e0d504b0290330d70100004ca02422622a22c02a06b0140d10ac0d30832d11552d50f90000d622622a0d40ce02726d0080f5,
0x127401826600e00006939904804c0d40080f50470f70cb0f30780f106719b04f19d05019f05f0f90120fb0090003991a004d0d30942b801f00803c0b300c00700b20e0bb2000e34a905631004531e0c827401826600e0000691190a80200030530050933620282b801f20f0de15d01d0b300c0d410e4a909e,
0x11c406f1900b12000bc0f60081a00d30f50470f30780f10672ef15f19b04f19d05019f05f0f90120fb00900024539904d18f0942b801f00803c0b300c00700b20e0e22000b04a90ce0f60590f50860f30850f10842fc1002ee09604600f2440243ba03d2520383c810319b04f19d05019f05f04b0111c6000,
0x111f00426600e1c60000003992231a123004926e00311b04411708a1150891130881190a831e0c831004506800a11d01711f00427401826600e06d00d50f0051c600000023006a06e19100311d08b11b07911503f11303a1170481190293110621bd0711bf0721c10733ba07411f00426600e1c6000000245,
0x103f11303a11704811902931809d24618806e04c0f90120fb00911f00426f0070003ba0f60471bc1be1c011a26f0962ef05904600f0f705704d18f04b0114ed0060003991a104824519200311d08b11b0e411503f11303a11704811902931106206e1911c10731bf0721bd0713ba07406b18d2440752000bc,
0x100700b2000bc4a90a02220514ed0061c60000001a33991a111100a06b06406f07931f04411a26f1c114c1bf14b1bd14a3c903825316604600f04d15e2ef05906903d3bb02406d00d2740181c600004b01126600e0003a62300482441c40f61931b72f60fd0f000824c08e0f50870f306e11c0032f0098115,
0x114b1bd14a3c90380d70104cb02711f00426f00726b0021c60000001a30680473ba1c40f72fd25227100a06b25406f07906d00d0001a30680471c42fd25211b2700200030530050930000060082b936320e07c05704d1070f61931c51483bb02424519204926e2310523a71da20f0942b801f00803c0b300c,
0x104111902931402631201306e04c11f00426b0022690010003ba11c11a2720140d30830d10ac2d51ff2d11f922a0912260900d51ab0cf1243a016439c0fb2cf1f524c08e24808d2020b222414211c0032f009839a16011503f11303a11704802a06911902931809d31402624618806e04c11b2701c114c1bf,
0x10d31a111127104926f00726b00206d00d1c600004b0110001a339904824419407c3620282b801f00909215d01d0b300c00700b20f05d2010b14a90552fd2710f61932531662310523bb0242ab0d21c60000001a30480680472442ee1c43a62730ab2cc0c20d22690004ca22302505a003113043117042115,
0x12000b00f60592ee09624419404600f04d0d31a111111f00427401827104926f00726b00226900106d00d1c600004b0110001a33990483a727409039c18e22703131b05431901631501a06a00a31e13306f07911a27223014611d04a3a62731c51482ef2063bb02402505a2220514cb0270690d404600f04d,
0x100006820e3c823006e27509039c18e22703111a0031190bb11703211503011302f31e06431b05431901631501a31301506a00a06f1901c51e223014611d04a02505a2220514cb0270690d43c90382531002fd0e220f0942b801f0b300c00803c00700b4a90ce0f508619b04f19f05f19d0500f30850f1084,
0x11c10731bf0721bd0712ee0963ba07424419404600f0690d44cb02719b04f19d05019f05f04d0d31a111111f00426600e1c600004b0110001a33990480d50031190bb11b04411703211503011302f31e06431901631501a31301506a00a11d01711f00427401826f00726b00226900106d00d50f0051c6000,
0x11a339906811a11c27700311704811503f11303a1190291bd0711bf0721c107311f0040003bb11a11c06f27600311d08b11704811503f11303a11b10902a06911902931106206e2752310523a72743c90382531002fd0e220f0942b801f00803c0b300c00700b2000b04a90ce0f60590f50860f30850f1084,
0x11d922b0f22270bd20308c2251d73a320b3a109a39d09911800339b16224f1e024d02511703224902311503024702111302f3c52103c302c3190163bf02b31501a3bd01c31301506a00a06f2760d701002505a2220514cb0273ba0742440750480d511f0041c600027104926f00726b00226900106d00d000,
0x131501a3bd01c31301506a00a06f0623100e411a2770d701002505a2220514cb02711d1122440750480d50f90120fb0091c600027104926f00726b00226900106d00d26600e0001a339906819519006e0171c506650f0051c600000024511d1120140cf06d0d50db0d306c0d10822d00952ce15402a06b22d,
0x13620282b801f15d01d0b300c00700b20f0de0091794a916c0d410e0d30af2db15c0000d623102b0a90db0d401420312a0cf06d0d306c0d10820f60080f512d2d00952ce1540f312b0f11b12f70fe02a06b2f31632f116122d05e24d02522b02a2490232270312470212250b831b0543c302c3190163bf02b,
0x109931403139c0bd11a0031150891190a811308811708a31004506819511d1122440750480d51c600026b00211f00426600e0001a33992272791ef20c1d22b61a73822040ae0222d91ad0b111e0ad0810ce0142ae0c10d10ac20513a2d115537b1560b300c4a909f0000d622f0d40270d217f00922627807c,
0x119511d1122440750480d502505a2220510290330d70104cb0271c600026f00711f00427401827206826600e0001a339907d03c00700b0092782001364a909f17e01917d0ec3760f72cd0d01790a70d701018101b0d504b17b1cc37b15602602e02903302505a0004ca22322f02a2260d21130233bf101248,
0x107d1c600026600e26f00726b00226900106d00d0001a311b22627c06a2090f100024c3a00f71a127b0140d10dc0cf1280000d60d20d42d527a02524c09a3c316a3a00f231802a22a0f92d40830d211322727902602e02b0a922e13223004411a00311708a1150891130881190a831e0c831c102310045068,
0x13110b64cb02722308f39907d06d00d26b00226600e0001a311b11418c2002561a127b00700b4a90550f618b19f0f019b1400470603a109139b14224402424d02522b02a2490232470212250b83ba09c3c302c3190163bf02b3bd01c31301506a00a06f02619d0ef31512f39d0900690453110b622308f399,
0x10243ba04c06f06902b1154cb02711b11439907d19b14319f1440f90120fb00904b01111f0041c600026f00726b00226900150f0050001a339d06b27d03c00700b2001a90091794a916c0d40d00d30ab2cc1f10d70104cb02722308f39907d0001a302b11510902a06906e00a06b01a31403122627c069045,
0x14cb02722308f39907d0f90120fb0094ed00604b0111c600026b0020001a30f627e0a806800a11810c06d00d00022206a06e1160080f306e0f70cb2f00390f50470f10671a11d804c00f2050e504909911800311703224902311503024702111302f3190163bf02b31501a3bd01c31301511d017047060244,
0x131301506a1160470602440243ba04c11d01706f06902b11511b11422308f39907d4cb02711f0041c600026f00726b00226900150f0050001a304d04e0f00082f20610f51740f323304c00f19a18b04909719f18a2ef0590470602440243ba04c11b1142490233bf02b19d0ef39d27d06a11606f06902b115,
0x100450f00526900126b0021a503b4ed0061a304d27104927401800006b0f70081780d128008015b24515923015716d15d01d0004a80080d40250d117e17d0af27f18c2001801a106a0f627e00700b2090704a905611800324d02511703224902311503024702111302f3c302c3190163bf02b31501a3bd01c,
0x10a923004431e0643c903825309b2fc05d20e07c2b801f0b300c36202815d01d00700b04c0570d701022d05e31b05422703122b02a11a00311907020806a1a003719f0a619b0a419d0a524d0253c302c11503031501a11302f11703211d01706f0133130153190164cb03e4a90551c600026c02d26f00711f,
0x111f0041c600050f00526900126b0021a503b4ed0061a304d27104927401800006b0f70080d22810200051eb0031e92b01a42af0810ac0220af27f2071b42f50fc24a0f43c020f3171312291fa37d1cd0b124717c01917f13a37b1f717b1052d00ac18101b2040b42f20612490233bf02b0d504b02406b02b,
0x10d504b02406b02b0a923004431e0643c903825309b2fc05d20e07c2b801f0b300c36202815d01d00700b04c0570d701022d05e31b05422703122b02a11a00311907020806a1a003719f0a619b0a419d0a524d0253c302c11503031501a11302f11703211d01706f0133130153190164cb03e4a905526f007,
0x111d01706f0133130151a304d2740181c600011f0042ab0d24ed0061a503b50f00526900126f00726b00227104900006b3980f719608015722f15924215b2430ac02217a0190b12460af24417d1d017f1cb3812003791f32d61292ce1240ce0140d12801790a718101b2020b22f00392470213bd01c2250b8,
0x11790a10d228102406b02b0a923004431e0643c903825309b22d05e22b02a2270312fc05d11a00320e07c11907000909204c05720806a20113f18101b0d70103620282b801f1a00374cb03e15d01d0b300c00700b19f0a619d0a519b0a44a905531b05411302f11503031501a11703231901624d0253c302c,
0x10fb00904b0111c600026b00226900100006b3982452820b611a04c31009c06f01331301526600e26900100006b2223ba19824902602e1a018519f10f0251870f400817e0190f10cc17d0a30f30cd17b0a21790a102903318101b1a304d0f90120fb00900006e0f64ca02a0d319701917f18717d0a317b0a2,
0x126900127104926f00726b00200006b3982830080f124a0f524c0f324b0d427a0d30ad2d415a2d009502a06b02505a0d70100f90120fb0091a304d0000f622322622a22c4ca1990080f306e0f104e2f00390f50472f206104c00f19f18a0490970470602470213bd01c2490233bf02b2ef0590f71960f9012,
0x100700b2000bc4a90a01a003719f05f19d05019b04f39828324702106f01331b05431901631501a3bd01c3130154ed0061c60001a304d1a503b26900127104926f00726b00200006b1170764ca19922d05e22b02a22703122219811a04c3bb0242452820f719631501a31901631b05406f0133130151c6000,
0x104211504111902931402631201311f00426b00226900100006f07e06611c0031c407711b10902a06911902911504111704231201311304331402650f00511f0041a304d0f901226b00226900100006f4ca28419922d05e22b02a22703122219811a04c0f70573bb02404d26c24519200803c04918d4cb03e,
0x13c828a10227206806805b00031c28916926c02d06805b0003c028803d26600e06805b0003ba28704526600e06805b00031011800a06b11706d00d06f07e00006805b19106b11706f07e00023028611606b11706f07e0002220d60171c600050f00506f07e00011d28500311d24f11b0764ca284113043117,
0x10d700022e19b07611a0d70004cb05c00311f00411d28511728e11328c11528d11928b00011a0d70381c60003c828a0002522900f41c60003c028800024a28f0241c60003ba28700024419a08a31011800011728e08931011800011528d08831011800011328c0a806805b00011928b10327401806805b000,
0x11970f705517f09f18119c2220d602619d0d519e0d711902b0aa4cb05c06f07e0004a911a04b4cb05c02b0aa0000d519e02e02b0aa02929102529200002619d0a92302860d711900002b0aa05a2220d64cb05c00002529201b4cb05c00018119c0104cb05c0000d71190334cb05c00002929113231c28911a,
0x106805b11a0d71c600002619d0b31a01a304d1a503b24419a00719f2220d60d71190d519e18119c4cb05c02b0aa26b00222e19b0000d239929602815d29300036229501f0b31a00002b829401d4a911a00015d29300c4a911a0000b31a000b4a911a00000719f01917d0ec17b1353760f72cd0d01790a70d3,
0x126b00206805b11a0d722e19b02b0aa2220d64cb05c06f07e0000f607f16a31802a3c202522a1fd24c09a37e13d3a00f12080d10ad0812ae0c120514539d0990480d41a003704d18f19f05f19d05019b04f2490233bf10131403122611300803c20013617e01917d0ec17b1351790a73760f72cd0d026f007,
0x11a503b19d2981a304d19b29719f2990001a029a0a64ed0060f607f00019f2990a54ed0060f607f00019d2980a44ed0060f607f00019b2970080f30b50f50b30f104e2f50fc2f206104c00f0490973992962490233bf1013140312261130470960d31972ef0590f90120fb00924a28f04b01124419a1c6000,
0x105d0f607f20e29d2fd29c00029e07c00719f3622952b829400929b00020e29d09b25229004c1a10002fd29c1070f607f04c1a100000929b0570f607f4ed0061a029a00004c1a1037
]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 12 c_P_3 (by decide +kernel)
theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  size_of_unsat2 3 4 f_3 rows_3 (by decide) unsat_3

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t :=
  size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [eq_2_0_0]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t :=
  size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    6 (by rw [eq_1_0_1]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 8 ≤ t :=
  size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (5 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_0_0_0]; exact lower_1)

end PEqualNP.Outside.V_meta_125939__k8

theorem PEqualNP.Outside.V_meta_125939__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757438307420402679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757438307420402679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125939__k8.upper, PEqualNP.Outside.V_meta_125939__k8.lower_0⟩
