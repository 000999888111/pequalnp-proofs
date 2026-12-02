import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125895__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (18350759642044978186 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (3941263938 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (59970 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (66 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [11, 13]⟩], 14⟩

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

def F_3 : List (List Nat) := LinkN.enc2 3 5 (LinkN.rowFun 3 f_3) (List.range (2 ^ 3))

def c_Kw_3 : List Nat := [
0x1003000000066a888a8000000000000bfc00228445bd10a1d9953d4e3c0000710f3114dbf9988a628378001212a89efd374af30c001d0355b90e4350c65c0053286a16840000000000bf2fbbea26a0c000000030996a09d7be40089400be2f7bdaf500281001951e82c650dc52d0b64ef40e8db75992428ef4a400a022488e22304004a109645d5bcc009fdd4bc9089f800002f141c0000000885d3419d2744000027d0014a000002b927bc2ef642ee3018f2b4ac36800bb6ecbac00742ea000000018e00000ba40000000636e800000002e7000008827c00000b9ae5b90009ec9c04a7a0440010e1f73dce00000250003640e498149e439415043b8000027824ee35b6e26300000000000000021e1b2e11cee0b7c008740000000002de0d2dd1e40040c00002dc87000002db1aeda496d9b60000021b868009dc007341873010000420a027b5c00000ab0256c0bdcb1ca765ad6a728000018b11ced17ad6b567586400226d4138713b0335a549104000016800148b4e74b4800860000010259ed1b42176280000000001477252485a73b3dc848c00001469ca719c215001c70000024a1413438244403604c3ac00b3acd13c6a12caa84dc66266fb316626d4584a111a50126922150701a0670decb0026e7166d001442fc00b2a10001435966c710000018861e6b4860f22000b266a00142001c3709642f9c121c662f4d719669838860b8a9481002f2c88340047d8658c002ee0c358d547800002c79a11d47000002676140070000002c62a266994000020b0026482800b16c429cff18800002633f98458800b0ec2b06c0584fd50400002093500098800298008226160c00002bf265bf60960262be9825f97a071e016054610fc850300b04c220d80201432,
0x10034fd3b4d0000000000d30007d80000097399ae00000258000015c000000005d200007d74b00249aa97d00000001ad00000aa5f43e80000000920000015b5695900000001ac0000091df34ec000013a00000aa0000000023c570008e00000234f94e400002a7330007c8760ec495f2460a74a0007532cf89142607c0028800d26a6d21f1d1c00000ca003469117b5eaa50000023000d15f05e4f7a9000000e5d1343a8def7bb420001e90c00170c92e3410ac0a0005b001781483d285ed2dd387b1ab908b6080f6561eb0f0b54dca055c9f4d85f0b6a25dc00a87407a918a8241a7d350033f901e9cfa3f559e845e9ea75e7555e6795e4cf5540033c8fa3dcef3a6a85a4d1a9390c838cf51b8468f01954cf41447fce5331f9e3ce176001161b4c7cdc001f5a822e3b5d5a78e9328e73669b35cd33378a9c38a9bcca9a69731455e1000008e3305d1a4cbe3768e993cd73cba36cb72c5cb2b00000a60e18d72aa5d31781525c4f2000254505625729001a2155130011200000ca3270000077d3077800382348cc00c9a328c725000004bc0068400a580000000c9000000002d1dd8c32300322a540068000c8720c7c00c7800000002cd2e4b5dcc74005c00067e940000831b1c0000000000c6c0027a9367b1a0000000000c6692a440076c45c60b2c5dda0031600000a40004b000000000000000000000000000037c00c54000000000000000000000027400c5313000000000000000000003c68fc48000000000000c4710c3c00c387c000b10030dc3000c2f0ac24001428e1ef088bc00c1c00c1b05a3400090c544704a30007662e8b4001641d67463a2e8a671514ac0066e2c00000c0c00c0800000005422ba24000000000000000002c1d800000c0400,
0x196c00000000000000000000000000000000000000000000000000000000000000000000025a0000000000000000000000000000000000000000000000000000000000000000000259000000000000000000000038f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bc960a5000000000000000e3b8d0000000000000000000000000000006f86f0000000000000000038caef8b000000000000000e28000000024000000000000000389001bd6f20400000002570000095800e20000000000000000000000000000000000000000000000000000000000000000000000000000000020300000000000000000000000000000000000808000000000000000000020100000800000011be1f86ae8642911a210832e80000385ae784ae2556ec00500d31ddff60580000005ff83add5f00000951ba3480000000003827f8ea6e400000000000000000000d16e381e037fdfb7d002b6df000def7a0037900378ddc0000376dd400dd3730037200000000000000000000340cf2e4e93a13f6ddb66d5b47f7717f1fb6cf70dbeb5dbb6ddb0000000000000000e757a539497e6ca5194017ad36bacf6aac93e0000000000001b17e9f96c15d4f53cac64f6bc00000000024eac3697e368d9eaf9364c0c6ae086ad1283033a4b03eac0f8cd3f0fb06ca320b66928040ab65d936300000d8b61d835f00000d782300c0dd75f7464070041a000002045301860000001635cd6c000000000000000000035a0000000000002ab000000035900000d60000035700000d5800d540000000d5353d48000000000351d400000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000206e4b91e4000000000000000000af4008140000000000000000000000000000000000000000009765c]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x15204a56a81237c604af940000dbdb2ac2024604af92c1202dca012f1d6b089cb4c042d0c4b09d6a4170222ac55412803ac006a46524a455aa4497500507a0017c30260a024a6ad6162361c203e69424c4aaaa5827687bab956ec152a3045ac085a188c09e0f15634d0acd30000097e8f3ded871584494ecab812aaa8004d71325cd608124be9792e8001c0d8d60012584b05600001c0dc1750605d8bad75000371121ac04308a1942d83f000be51494d0e24a425a8c6ae085a188c09e281a685c088095562aa0012ca53bcf1301bdab1394ecd30683925580017c9776800d5248b768000254bd10e8be1aa8590c84f4058022fa059592b10018c96a9fb6a805423a261b82b861000408a655ec906a60d5248f72d02d9090005ee1d18114b6960d5248f72902d8e28005ee1d1811496480d5248b71d42d8c40005ee1d17c14763000d251fd19ca443ba90612001261744408890f22861400c14aab3fa2e1488004985d1142256122112613e3f86c95a36c6d6a440007443eab81aa4919466cf6228000bdc3a302446ab41aa49194540f6227000bdc3a3024428190334b36ee01bfb7e6fadf1c9381522001272ac6c0a440022b520d7d488002a6931af2910001cd2483e694930180200925a846b4d4a86e810b4312cc91a908e614819a5aae496ab556029006925483186980032ba9107cd292637a6eedd5b9b922d2235a69ba630085a1896522d48473096980032ba455206ad0c83e694931bcb766e8dc9b8b9269c085a1896520d482e28f5540032ba43630ab10334b55c92d56b18522a40148034920032bcd8648d6992000652d49acb24000c99552aa64800192b516aec90003236a0d5592000642d3da9324000c7da734f6480018e34c698c900031b69ad91c90004a2d2db1b920005e5a53627240004bb436b6e4800520648d2da82aa694d85a8b436bad514e9186ac6904035864815c14803492d95a734d6a60033db92,
0x160aafc0d0005aeb656dadd0104a50184d52cae9462af05000d7601400cbb014af10017a95782836e36d5a9da3b8bd805000276939001af052002f51b71b6770ebaf1014000fc9846626e4e88d13a0414020193422b00060e55e0a15b9db4d8028fca6766a6e4688043422b00a0065e2bd99d9415cac10450001982c84c01200aabcfb81a50aa81361a031a0016badd0104a50184d52cae9462af05000cdab054c6cb4050003f04f06880403268455800c1cabc142b33ac7657880a41669d29af13725253e0d14fa010709d30000a883296574a301429451cae4eeb043608d00a006320750ba18f260028000d51a8698309df0018395d2b0052be132b2f014000fc13c1a20100c9a1156003072af56a0a0eb1d95d80280013b49c7fcd78290017a8da8db3b875d728144fe889108c00007794cc6c5c804802b686ced9800008bd46cd5f8310bec6d5f852634b00028000117a945ae30c0b95722e30006e21dabf0020304f0534809b1188d35d84bcee1820246f8962bf2c03f1828005a6b516cadb5bab7b19050012b54730150445b48610b2ac6486380b00419c3309e0c83880080c5aa00169ad45b2b7b1905052ea40942ec1cc054111d65f07907712826402c011203c63fc5d87d000b4d6ce320a0a409404b5aa3980a8221f44247712826402c0111f1fe2ec3e801018bb00d00502425c968005a6b516f6320a00246e0de51aafc0080c1c4218aa9425aaa553081257e980ee304258b08a00005a6b516cadb5bab7b19050012dbd828e602a08912a3e2123b8941320160088f8ff1761f40080c5d800169ad45b6b7b1905051aa48942d51cc054111d63c84247712826402c0111f1fe2ec3e801018bb16a8005a6b516cadec6414146a906083980a8223264308595632431c058020ce1984f0641c40016a2dec641414692809abb0059653d447c7f8bb0fa00169ae12584a15e04b5d6004d40e210c78d350005a8b642828d,
0x15aabbc1a9194927b937b1f1300241f92d12e0017c8091b6be8a6aee028889108003bc758ee46c58e04802a0745e8814c0782b2d3d042304fca6cb62a96a225c969264d82880a2ef5dc5c17200618c04072b52042d0c3f8134ecb1d550002098388138d722e54eb0982e6ac413b0501460cb080020c410813875c40287f0f123a8e000106562410812bb04e9d81a91a4923213b1396980f9a52d92d45a5a0a8e5c272446b4d4a8ab0004a99545d04cada0162f06b0002584a09512275aae53aae357212446b4d000264b8a5407cd296d0f05586ada73045b25a846b4d4a8c3c000992d45c2672e107cd2868392558020170f869a10872b524387cda821a3e4d390d95969e085a1800532b4d57892130adc4224c1d87c4480b706a924bd89b3ead49a5b24126255553181540f9a53045b2e0d85ab76205a446b4d374c3810b4348cd384707b558d30002bc51b2d17c0742a133d70039212e095d800c1cabc8285125449d6f8391dcad92b800c1cabc828512544956e00b23e3fc5d8002584a0953ab582b0992a93000a5d468035700c488b2764cd60292ea00a002f50085309b00a8221cc575292512fa00319050256684d801400c9b16f9ac6a041c708d9342028000fd238a69709f46a25842a1ca11ad3402385032be010316582ae0e59396980004c9735b2054110e62ba9492897d5ec0300126a5b26ada72dc48ed3d701ac6a0b88fa3511b0255550305f45ac46b4d3984e5a6386000264bab040026a0710640fa2ec002d35a814091afa01647c7f87d002279760005a6b782804e2584a0951225ec02c338660004b09412a244ed97601200a5807e23312e5bc1885f5d814c4f0861c436879af80521ccab07918e0040607d150b8d6a81a02a088d8a5049e058002d35a8b5d6cadb5bab7b190502529a80500041669d299b93a2344e80041143c8e92f64d83317d33e2842cc5281200a9347e23239e6554e26a33e63030052,
0x16943409cb9201e408ac09c69e09c130566983b43faaa69aab0002910a2ac0a7ab40dcbf449ae70361441aa490eea40db1b53686cd48aae00053c372d35ec1d16a1d76880d52130b492c298909c558c10002d87a8879102227a01b97e899526208d8a9337a574018470d84797e1125d4015620fa4408d8020f114c0500315c2e629c9e13b4caabc401a300080546abb568ac54a0600a487d3d99e062c894a1820240153024d57e002f528d520021621b01c0b100a0063f27e0d7800c1ca355890555e02c0138c0dc574018291440010092425040c149dd404a4c050d40f81847000434668959276000003072bb568ac4821024cac710f8600a47dd5f8310bea4caf800bd4a34040dd49a1802924d55eafc005ea01037d3024d0c014973b2157e049301825280c53280542a17d5c0320017a946bdb7a8535670122c03f0ef09725a001468e0520a5c04a650149953200020c4108138c5640d52483a5a80246b8000e8be58214b4fa0500338b20c450390f91bc324809554d6d41580245c40b89c04f6344fd7b08869a0280011b3c29f59916c2f84ac5096748050c058026a2c41879203c65180080c18e2444224c0982406d8153285288531f006b38459480501102e2aa1d40743d88e698ab0002b1c1c4a901104204aec284852445cc49afc0eaac40580202cac958800c644a8911fb63e0500338d2b84f09d800c1c4a90104b40249c161034c6ca93180a008cb13b00000183958abb208ac8160fe204c6d7191907a2a44224c424714001500ea518a73cf598169660cf5220017b2295a45458d13e522c28a694e3fa10c006325a8930ba4a962c0286a07c0c2380020194ec0012b9bd01600801b0e000ac7072bb4044a894126050c400a82236294127800c647e901050252c3c7006101423c020194ec0005206e000ac7072bb4044a81412361c0f9a5340608b652a16a2d272446b4d000be44cb0b00238c2280009d211d6050,
0x1252b8c0d0a81e636987800c6414169ae155caf0269fa2529a8058023429a8338665f4003190505a6b5d6cadb5bab79db2d465a864d5b4e07cd288d2d94a8410818000eaff8ba0993fac28738e827ca44fe8002e98c926228658211260cf5220c80f27d38e4887b0af06ac8c6ea490a206c002f65f8c1181ad952cbe56994e5aa8a59509103ac94002f65f25396aa1e0eac8c0aa261b8001022994047e8fe49063c02d08a100004b09412a244ee15d80a14c3f91a11d34e000832b0208ae816a5701600801abb4ae003071284044a89110563a1a00f8010daae4011a15de6a8006325c0b54944840a0ba01586d0026a80f89a61e0582c8860018c946a995c0ac16a9295ccabd3287003c0dc04800c1ca357cb0329ead08106f51e048b00fc3bc25c968001c0a354b809438180292e8646b998e83163cafc005ea004a4947008436085a1959436d3c3f8ed5540004c16b434085a19f3438d402b0276980004c16f374085a19f2434d382b0266980004c16d2d40f9a5104206000b91762e85c0b53fe2d20f9a5093088ab04aaaa608950b516911ad34dd28f0005ca6b89964e3e01734d042b65a180055e248b9ac3014b0c530fe1e24751c00020ca3158abb04ec996617f0b40017b14e2a08783ab255a80241b88b24600169ab45f8be57b2b029ec89718820342a1608000a24b0953ab642a9c07b4c042b65a180056024a66173638084dd3432b286da7800484248b5b1207cd2949a1c3e6d410d1f269c0856eb43000bf0491742e45c0b52e707cd294996a2d2235a68005f85d0b91702d42656ea475bad3c683925580017e17752602c0100301c700c30bc266224640354921dd481b6484c2cdaa0e10e79d499fc3666d148837042d0cad09c558d3d739c8000a4428ab07a853c372fd5f8028002621fa60cb08540d2168020a3346be0268280881716a04f2700200c0a85c62080d2ec00461c8b0332bcd500180e02e0ec0683e,
0x10005443a8932e6aec25929058d95611084744740a00635c003072bb52c0b0149da3b03fd3100a4c43f4c196100041945387540b089792c000a314b009538b089785326a1cc960861e8b8c0d0a80fa0046387961ec7d7b1360046857d000c641416a2de576ac569a6a0164814e1d63b8608a308b138569a7943540a0d188d3024014c095f25864c63ae31f46440a8221b4424770f358200998b1f34259c5092b490d440080c65e334c50cb13a259618101cad481f34a1a0e4927b2d3745a876afa63413c4634d042255282aa686ab13506319e1dd480ce1703a073a91000878a88926649945206e040ae4718db52804c3c15969ec703d81d122054110da2123b879ac1004cc4d0b54002031978cd0c6c682788c69a6286589d12c33d618101cad481f34a1a0e495624f0eea40670b81d039d48b2d042d0cdd16a12aaa876a50000878a88925aa9a935001018cbc0b000c6414169ae155caf094b3161e4a0991292aebac01000c6414169ae155caf025b2f00eb00028711f0d3536049084395a900012a5c596b1a09e230040f869a085823430b81101408801a33d48aac554000a8a297fe5d527b1a09e231560775203385c0e81cea44040f869a085823430feaa92780043c545ff25000eb00028711f0d3536049084395a92e7138569a7b2d1100a02215b042d0c3faaa558868fe8cf0eea40670b81d039d4880043c545ff17449e054110da5864c8d8a5049e05975b1a09e231a698a1962744b2ac004334080e56a4085a18010c633c3ba9019c2e0740e75224d99780043c544490985bc5cd96b05236588d700a11ec703db231a4010122e2032689590001481b86d0f3582080058023429a8c50cb13a259618101cad49aa32d19a2d18d04f118d34a28e41e0919a7146116270ad101192379543502ce28495a486a2ab0678775203385c0e81cea443386613c1e0acb4f042d0c0021e2a22484c2de2e6135979125d4014a2241,
0x1554ab0098380005443abff1265cc25928058a58eb00b4c66f558aaf326270ac0785280541107321842c9ab1f69eab01b1d60041d8d08206f0e4807856698003192240ea14049ad45bc5cd5d84b2500b14b17051a8948ea3a2106e02b9dd326c380500055e1b8478791e8191760004484b0a612a5a9839242bb56212c942962e0a35db1d60280188423a23a4188a0721f2378649012aa70da81492e24909d0f01c8514d49c169c6b8050a40dc23c3c8f40c82440e87b11cab176002342334319d616629459098340634300524640100cb2600008007856698afc1896f12e04802a600ae76d610002a21d44997357612c9402c52c021461f763603c2b34c63a0809213a1e0390a2b395e8d381232805c4e027b1a27e1f56090069a46cf096c2f84ac5096753ea0da89843c01c87c8de1924051f22502a0883990c2164d4440280881715531f34233431836558d40001510ea24cb9abb0964a014a9251ca51db9d6308780390f91bc32480a3e44a2cc52b504ca1e0ac09c116518f21d633e6300a82221842d8fb4f01e159a631d0401cc9aaec004220140440b8aa9561a119a18cfb8002a21d44997357612c9402c52c36c1480336e8c9311062281c87c8de192404aa9c36a0524b89242743c072145352705a700a0002903708f0f203c2b0f40c82440e87b11cd315609906c080001510ea24cb9abb0960b14b0db0526dc919f739e8c818a331f8180291f757e15cee80052c0206eac246473c300523eeafc1885f4663f0090054c025d61024540000102e35382187a07901e1584881d0f6239a601a0a64d439b0f02c334318880501102e2aa558000a88751265cd5daae0964a59781400c6c0d7b1b4c44188a1492e24909d0f01c8514d4941164261a71843c01c87c8de192404aa942166294091be30257c18a9c0a64d4398880501102e2aa0be068b7b50008065930000402187a07961e058668631220743d88e55803c2b34c,
0x1338a250288902e6603b00307cd29a01f8270a8000029094b307c8de192858598a56a04e8780e44282c84c34e082159a61ba2d4869a88310be5bc4b81200a981610eb1200755f91907a211261682900a02205c55408585b4311813d92b4d5585fc0014e2a0be50f2bb0ea52531106228524b880464c0018d98437c690002bb52ca33072b256c0b158a3306c0b15c8450004b16fad52544a0259f94c44188a1492e201193000636610921be0320901707201e0015dbf57e4a594660e70cfe9fb1733f02112627d4e88601d0354920017cb0429c530371500e878005000308478c296218c010ba9150018381646d562af0d82c7180000ef1dc8d86b805000308938d7000c1c0b0811d735e050031b03f27e0d7800c1c0b082984008780c20f114c0001502c56cac4819be0280185f8075806f89609420c450e89d046c010d23260000030702c576ab95a2b6562025460cd59862034ac30b413c4634d042b65a18cd558000b9ad55b2b75709500ea8c83005231867d3908b13856019b4f31a681398a12565f04930933aa495305d4d8224cc0766a20c42f96f12e04802a605843ac482bf2320f44224c09803c2b1682900a02205c5543a80e87b11cd31560002e6b556cadd5c25403a89319abb0011a10c83884881d0f6239a609e1100a02205c554cc9560010c633c3ba9019c2e0740e727ca44060cd464000161282e6aeca89d60280191293d20c450390f91bc32480955386d40a49712484e8780e428a6a4e0b4e61c6b8050001481b84787901e1587a0641220743d88e698ab0102ec004684319f719a758678775203385c0e81ce4959913e522000161282e6aeca884b464054110037106f0dd80a0002903708f0018389504b2467e9011dd44a054110732da430859351100a02205c554cc95631f34218c678775203385c0e81ce4f9488360018c95d951096a5ddb9f73eea71128cd170a443189103a1ec4734c1100a02205c,
0x1c64a2969bab610c10fe8216862302785a4a0bd15634d0feaa80014e7fc1d5662cc310000a71500eaf3d2813e522940003fe2a2bd193ad900135c4cac75c6b584d9f56a40f4548b6108931282ae1ae12d8c0aa11ad341f34a608b652a02168656c2201e06a9245b904206c498407b5581fd55135000539ff3da7a21d1588075800142503c09e231a6ac407a0fd0a978138569a78354927804e8966a40782215b042c2da187f554ab1282ae03a000a73fe7b4f457c935042c2da195b01ac58fb0b061a0a82e04403c1004224c1ae12cf0135426075562aa0004a02594c7a2be58212a258b796a22602a0883c8f40c88993621c00a124208dc15c3d4340230ea4f40c07d582bb1399f60701fc1f34a68005c2b34c05c4e0dd16a4341c03a0440b8aa810b0b6862302783c09ca0c1b81c08c0e9a6aac06a924150430eea40db01d36a6d0d99fc5220009404b7a2be58212a258b796a14f26a054110732da4308593563e0d80004b2558c96f297576edd39ae31726104080a0003f4c19614e69c8070005f2b78a7ab19641c55e2ae506034ad83e694d0182ab2236588050fe180cb410b430b81103a0704ec000c20a61e20108989417e9c8d7006360038122ac5546e8b521a6160017cade29eac659071578ab9c32734d801d600050ae315720063600915000000183958abc55ca293902409c0f0d803708c0e81aa4905410c3ba9036c6d4da1b3522ab80ea4e3f2008018360580009404bc1c531e8af970d1b57b304254b7d3180b0049652c0430547800e88449884c6b84b0004a31914c7a2be58212a5a8488a724e06a16854ae34920e82ea6c07a0241f8005ecc117ca8c0105351f099076c840c000258aec942df5a41451d2bb0046844395403e004d5000c644a16c2e0094140b88600a4630cfa72116270ac0332a821da798d3409cc5092b2f8248f48be016590f406b3848f035001030b040400c3f20080687f4083a55ab92,
0x144aa38d80835c80187d80f0acd30081ad0422555534312c2741d035492a382ea6c00eb000283d3420bd56352560000a6a8a2568a5ff87453413c2881b2700200c0850a8a80000041060657c0fb1320ec068bd0b205c2b34c3420bc1f34a1a0e48211ad3745a876b4d0422555534312c2741d05d4d801d6000507a0d524a9a6a4ab00014d5144ad14bff0e85c95801400c638c81d42e83642a8041060642a2a00003ec428180103e1a6821686ac04c83b01a0f9a50d0724ab1640075800141e9ba2d4255550ed3420bc0014d5144ad14bff2e41bd4d1274723540a0062b84f09da6f0640782205c554ab14d0041062297c0fb17a1640b8566986841800029a02095a290de5d55d093560050031273208e46a2b0014000c21af001838162ba52e09c7f1024de86c1eab80640782205c5540fc0487b11cd316797929e3787c86b26883d1b9bf6a09bcf69991e04e8351534d2a5d049a1060d395600029a02095a290de5d4498271fea68a88ad028018828f220e384d7861014000c20a72e461c8b0af1ecb387589c2b04096234f238a69369763347c16912b2f862c970d30240153024d06217c24ab80701042b35100820c0caf81f62641d81c04a1102e2aa17a1642182a0f6239a60214a8d0d96aac3420bc0014d0104ad14bff0de5c5640233d6594080e50902744b352042b65a185c0880940e03b13204d552ac000f7495851452ffc3797351c08cf59650203941f34a1a0e48040f865a41081a1a3420bc2405d4d801d6000507a2744b35206a9242884f118d3410b090ec65c2501b6861fd552ac000f38a692b452b4dff16f4664845a0581943ed6433c50ed090a0b2130a3970ac953c8a9a2a161662941885f2de25c092605843ac7b9da58eab003ac000a0f42509016e874d635010670099889190c2c1aa4916c2a81f34a608b652a10420672446b4d3420bc003ce29a4ad148747fc2658480b4d06851d8a823e3fc5d800,
0x12e6aed58aaf51614494070596c94268280c63741aa494ea13d5601b6581e800174994be581abb562abf1928b0a21c169a9e1089316684e0942806b84b0121000f0005f2c0d7b2af516b4e5386f4ea870028410acd301c07f554b8c24a7500024df99713925a56cb044a872446b4d12aaa8001761329e93601a1042689b8c42f602c0102f41ab3cd689d4f4d491d90e3d85914f22a548874d635041c21cf39d7546a4c1aa496146dd8220655a2a846b4d126255552ae234341c92ac000144383052eea3171ad607a2a44224c0d22d81aa49596bd16ea773e8d444d9f56a4cb0018802266ddc903e694b652a104206c494634b64876963b183fac2c10b4311813d5634d000145d52ae124ff8ba2f759e41c709476908ad509c425c34c090054c09341885f570050030ad2a21853786f20a3c8d78a72e448d7e2c4034194410b60d2010122a00000b4059c01783597c0802261347b84c1089315800205e2dc998891900d85a05819400028baa55c5417baf85fa5198130160a520a52290e2b2cb78a95c6b581e80b0ca2405e0d60004b17c30260af41d692229aac0dbb926145a561b044a8c494604f12aaa95bac9030c8401003052144618775207ecfd1b25222741d05d4d801d6000507a1281a876492ac15600029a4a9143ce44814557a9207cd293d2920100b89c04f558d34211ad6a409c130566983b43faaa000a6569aaf5ef36449ac910c0fc0487b11c1657615e6a805c2b34c0760343faaa56e9b003ac000a1298230a0f4061908020060a41ea8d16cab0fd1fb364a440014d2548a1e705155e1bd580775203385c20556000c7d9fb3f46c94880079c5349596f0383617389c2b4d3d618850305bd96a1a04a110ad8354920e82e89d12cd4810b096861fd4d07651c065500005c80187da6c00eb000283d09468417aaa558001e714d2568a55800410645565937188a2c2a08503006ccb8005140a9c32998da4ac28a29,
0x135ad48000939b30044a895554001ff8992b656d550007fd3584a85c0b8aa8004d61261fc3faaa000ff8499f43e8d44003fc132921243510002566aa90552d44000957fa5f0be35100024e6abfd3586b1a80007f426546aa86a00004acd33e67cda800012afec7c8f96a000049cd37f691d23b4f000fe04c95a2b4d3c000959a2564acb4f000255fc9582b0d3c000937f3344d59ab69c001fb09948c919a700012b33cf91f269c0004abf72744e9a700012733dfb939272d30003f513293153b4c000256663f411c239a600099824c2b056698001fa09311a235a68007e42644608c69a0004accb1f03e1a680012afcc9c13869a001f98939962744eaac001361829da3b4ab0004d6606110222ac000c0a6b92b256ab0004d46023786f2ac0013497f89c138ab0004d05fa3c0782ac0013397d87b0f6ab0002f899a13c27aac0013297ba4951aab0002f69961dc3ba900008991022243c8911403e07cd28001762d85d0b716a2e05c842084498000a314e294540a6148042085a18001302504903506a9240006e0e81c0e7a684345a8dd0130e6658e78380feaa82b34c0004a84c093c1c48cfdad452cb3567895554c105527a042d0c7c34d000145d52ae7e62494e8d0272d31c92ac07cd280b8005a85a8b616e2e45c1faa6857e4bca00600a4800ff81400c9592a81200a80900a030ae774050001481b847800c1c4a8919fb52c808e786039eba4001b83651193380b2c87a0e123c10e55000a9d3f200800632254b696b2d85beb542812823e0119a1e14ce1507ea65308003072af562aed5a2b80583fc1cb380025483f30f63e02d341a123e3fc5d80055f8c9690507568e84224c6345bc1e04f1ae12c2db160b22f5908181621003a01c47400817844558b2c410002e6abe6bcca562be55d809516b48ba22929c1454f3251a46718d04f1dec582c8bd6420601aa4904a071960b14740094f003040111560002e935e652f9,
0x12fa7d8b195e0b21905d8ed00014491a030c0149001ff4063455600a0002903708f5425f40195e0520493024d0822355f807580014389c91da124000512465c45d8bb432000289231243b41aa5465a3b46800024614449172176b88000a40dc0915617d006080caa15176b0d1215e000144918922e686523219434000b58d00100605d93806a210db96a37456c680000a248c491722e05a876a8c194161961f65942f95a893136258db8842063605a036208000289232e45c0b53fe1a09a0769f404c09c6808d0004a8919fb5a9838b80934269a02c8641da7d0130271a01250988d42a2ec1c92832a890af0000a24a891e0e406a843c1581086dcb50080306e90d32d06a2314e8000a2ea9572b51248541097f1de7f980a2b5422f83187650c6017f9d73ce21d961cf5a47684a8424d8958caa2405413cb702b324c58018b00ac05c781ab204b110e005082b35262680b2190769f404c09c6815e11a0002892a24783901dea12684cf02152f00a90985b1960e8002d45f32a148afc60853838ad22f0720e78d2000ad4372265f853d2b2501a418c2d1cf0a200028ca743c1b9132f64aa050032034ac9540500030823cd786e0004ab071233f60b1012ac02801901a564aae1d8700f11a028000a40dc23c398133e86580012a127838919fb2e6340683925580004c17736e6ddc900049a5dd5aab572400125975522dedc90004925d4678cf522001148742a23386729100089ca88b8170a44002252a23a07429100088ca88e71cea44002212a24f89f29100087ca89b636ca440007429e89cda9b55220011294f3686d14880044653cd99b35220011094f3f87f14880043e53d5a3705220003a14d44a7ecfda9100088ca69fa3f4a440022129a6c8d929100087ca6aaa6dea440007444652d54b6e5220011094b550ad14880043e52d53b6d5220003a2212927d4fab520010004c89612cd48000959b239472b52000256009ad,
0x123c000b9ad35637a8499285bd29c372ae05240d0d0a61e29d800106562aec82027432b8c5caa0000090c2000c1d7a9571052fa3b4081ad06ab64f38b9308080beac3000144b992a576249098351f01e83f8b100026169ade49a7d80d851492b2c4e82e09e158098c5658034fa0b10feb0cc181864203caf03d5c801888857076bb00100303480ce5800040204000512e64aaf59e739e348ce03a08c584278563ac04cfa0dd0360940e32c0107288c1361624ac3f9da12a0d56c9ad0206c0100240005cd69ab125053236ade70cab8c19e0292000a62f9576c10a821e0dc538b080a1fa60cb080020c411c39cb0483f4df1130e43e5328200f05601aad901e578000512e64a8822ae576248be80b240458578f624450cbb19a3e085c10a7d646c883c1581e0564ed0e56640f42580909ec70e58de520955160c426eaec0d17d298b0c0da496587305d87a030c84010030403e01aad911a80c000512e64a9fa15e0146108f1852c43180202454000171ac3032455720060529b04115e0206b41aad911a00028973254fd2f517d0164808b0af1ec488a19763347c10b8214fac8d910782b03c0ac9da1cacc8250075800147681035a04c2e12b04ad580e03b5d812c0484f63872c6f2904aa8b0621375765316181b492cb0e60bb0f4061908020060a47c0355b2235018000a25cc953f4bd44a0af00a308478c28c623a8e0020245400017197522ab900326c001839572bcbd4aec040ed4aa3bc1531609e5300db2c010a75619183502c18e1cb4923e01aad911a3b40c17e05ac856201a0ca2080596317835899a03000144b992a5a82ec0827204003d619ad06a9305d8000a25cd69ad4402a2946a917ea3b4a31e730c02cb195d17835899a03116524e7ad23b4254082720400b84ea494aa06d960ef4ac0a82796e62c460d40b00ac05c781ab0f0a50099f401e000289735a6b5100a8a51aa45fa893176081340d004c09c46a13,
0x1c644a51414c29c540e82921527ec00051254a2957a280e85347ea5014618c2d0000a2bd8168751761341412b0fec8c278561763747eaaf01e578621371349b02881b030c852489d05c84d1aa0a33254ca08b213004802a605840c42f8df4ce1495f8b91741f0c200b0040bd6fadc2fa08040a03000144b9abb4524a8829ca0421000f12b0fe79d3e8ce47c5ec2580909e158e78002e68a449808518bda5a0705672ac3a0fd31c1547e8043460500315c2e629c9e13b001839452af04cad08191424c2182c8bb52c2980a0062b8994e89d046c8b1960080302a171882006450e500404872c89a1900003caf17d040068000512e64a95daf9252ab8fc1f82bc2182c8bb396000be82005c91d8a1342842cc5293962254ca08b213004802a605840c42f8df4ce1495f88203414c1d8b10fe84c000512e64a95d9297e49348a05d07473cb0a564345784305917672c0017d33254ca08b213053c9a142166294090054c0b081885f1be99c292bf0a60ec8a12b0fe9b06727d3c2374ed0950203b41001a1045300d818642008178f035684c3c0000a25cc952bb5f24a5572b54528b04e2473f07296c1792cc8cc101e704803c1084003c4ac3f83f096024001737eaaec49af9518e19572969572bca814a0de8683d9392487b5388002e624e5586f29eaccf39491a418c00051576be50f2260ea7843194939e4192b02503800028abb606be54cb0456abf114a1e44cb788a1e00ba095698741960e8003035f2a65822de96453838906028019c51062281c92389c48653c9a26b7121e4852b601446cf096c3583795299a2ec50c0592022c2bcf79cf292958781ab0f0994eb1af434010121cb0328640000f2bc5f4f382e13a9252a81b4583109babb04a4ac3fa1333804c0e32c01a7d9858186420ed76002006081018000a25cc953ff5f24a1121cf0ec65c1d05d3069fd360075800145f894028018ae0242784ec148fd3b42540806c,
0x10a60e033866076578278562561fccb81b030c840102f3b42542126c00eb00028490e27241aa5465a80c000515744a9ffa2944c5c4c18212fe374ff2280c61d8c022739e0948315d03800028aba45329d132f96068914cb045bc5783a07039e0946900057489981cb229e5741097f1ba7f91418044e780004a75f2c103714c2a053892b2d06a5a47e9b71180200c29d3e834000051754ab9ff0bb0380ed7602d4e403caf01035a80c1292b0b89546e94c0369259600853ab0c3d018642008018201763e01aad93e804cce0000a25cc7e8212441c00f12b0b8624bc94f26883c390f91387cd7a16f14071c7b0af22c61d0a8f02b29540d92a0c4161960031f61e80c0f806ab65678855867d06c0b424204cce0000a25cc958bb53460cbf15d5c8019360075800142b8c5540001961e109e1581a9ad0209c8e50ef2dcc58018200b22f4f39f65b2060428fd01a0ec4c8bb24a00028973576670109226449f5191333805d93696c2f87acb281035a13d8e1da1ca7584197e2ba5bdab1c71ec2bc8b18742a3c0aca551ba06cce01c658034928030407d80c0851fa0ec4c8bb4923e01aad911a03c000512e6aed581e74380141f85b62c1645e84f0ac0c83a12b0fe0d4d681036073dab01c036cb0069250067d8b7ad9232b8c1e9830300b4429ae00c2fc4a0040328641d899396000c20201062ec7e8000a25cd5da8b5627294f2e31446380a0061582ac6c8553960100ca1900061041a3b41acb02703c492274171cf054784278561de5b98b0030401645e80f11a2c43fac301a0ec4c8bb24a00028973576abc7e81400c63816b2100400c560ab1b2154e59f8448494278564260100ca1900003caf18404079c000512e6aec950bb07c6d4fe1b33687407e82d642008019d155c2ed2489d05c7e11212509e159099ca014000100d51a81f0308e001e578000512e6aec9502d3ce0f85c13e1ce3a00022843c544e88214b49712d800,
0x11062140c008270210db96a3743419683520c1fc958fd30600028aba452c08c7058168484c18ca51826c4b30a56ac11032ad1542304995b55c4693d0000a2ae84c9063c48312bae00ca3109b89a4d8068412e11a0950022f80980858c34b5e856d580b76482a84611a088c9c7e8545400004008a05ac855c80205e80c99889190c2d4609b12c9e88319c3ce00028aba25460c040186420081799c270210db96a374341968353c23f4000515744a84c1060eca289281b030c84800b839e0948312b0fe13c2b1da12a1093621c00a1242088d070070af1833380102a8bb00c15150000100228389c91086dcb500d076638fa1ba1a03f4f38000a2ae8950981267840f0701d2200451d907279cc882d2fc02c338664064ac3fa550364a92489d0100619080205e210db96a374340c19f40c41605a19c1fa00028aba25426049bb631c0f8fe1b35686d0749d90feadd3601a10465cc70393ce6441697e5d880c1d9ca030c84010031002287e8000a2ae8952283380209c0353e8671961f632e003192d3450b78e532c608ad53d000c648a04c997152a48cb8c3042968af0040aa2ec03054540001718820349712d8b8006928000510544a957a2844e4a4c71b51460011382d29e5780a18e1582ac6c8003bca2a2f8bb0b41a4da9ca2561fc311e102e234278563809244ea9d010210db96a37456c680380a6bb10183b338060af0bb642008018802263f4000515744a9571e70641d0e7825646740e89c00018c91412952cbd96aaf96072c8a71ca4a0ad0db05a55c0017b21f3807ed928214b46d12e25b07c700e51d10018c9141295ecb557ca2643c784e81fa36600319228252541119ca3a06c8fe000c648a0949504427019600d3ec56c006325a6ffd142de338084200701ae93c190535d880c1d80d03c4ac3f84b01213c2b2551ba9244ea9d010210db96a37456c681831765300d818642008178fd0001455d12a55c8a4af00b,
0x10980742785606acb4002ba058261ff94f0ea5c49091630e9580f07031c1882c1903384947e8b424260c579ef1e06ac812c408223403ac000a124389c906a419969e13ec00028aba4527504e808492b500f07031c06042854396000c2004106be04008a17a1640b88d06a750421b72d46e8680d20c4160c819c3ec4947e8b424260c830000a2ae9149703c2138428180104e01e2491f00002892b0e253cba8953a89a0448c81a05a8dd32d11c0d42b04f0005c84c2290e2be0ce32d06a7d0421b7206360820d00005c96f8987fc4942e83a24a7684a8424d86710e00509210446838108d00b500813a0d47c24937456c680130a206c0c0853c260cfb0dd0001455d22929cbe5ff9902de0f1248f83c07687283511a9a06816a37456c0983824e050031903a85d06c8550543740e85b0861645eaf8008150e5800308200450833ec60c000515748a4a72f97feabcf08040aa2ec2a08503006cf392a3e813c2b28e396000c20835c80184008a3b42542126c00eb00028490e27241ab2d1086dcb51e1374418680fd0c61882c0b42426386e9830001455d2290e07d80f07039e348002ba44cc0c3814f0c618c670000a28a4a88dd0ec494e799c1ba0002892b452879133030e05c5ffaf9010891824a729c540f3821310849641c516c00095a292e2ffc0414e2a0bdc3799c0421000f27d64ab20258094aa0002892b452879133032e2ffd7c80860929ca71505ec374108400e0078c70d749e360b78a0096024278564aa3740d96b0c41605a1213069244e8356084e0ce0000a2ae9148702ea78592a491f0958d12b21aa6986190e1e0565278d82541605a12139e0a82184f11c0d44608d02e1645eaf8008150e58003082004508310a060041830001455d2290e05d5f919c02401530a955e0cc0dfa0f2681ac7cabe6409f195a090143546a1a64d254c3513a2804bc93ae3144050c81d42e83645d8060aa0102a1cb0006104008a,
0x1254531db1224518c87d99018a15c148035b43bd7f30a4960c000172440889146331ba02c011d00ce1980012229c4a8a63b6450543190b42de0707e8dd3944609b0186424005a17f000144a714c5bc2f4b781c3a83f41d8991063745e8031f60002894e2565fc1a95b5983e1249c00ac13c0e8ea55c600bf80029cb7a591722a0530b7ad66161119389b12c9e8c81870388148c1364a0b8c1e8a92de000b914e256b78a814d3a87241ab2d0e2210db96a374340001725165d04c19039e0949585c0789247c0356087d0068005bd2c9e78742ea61c1099030e000b914e5bd2c8a81462985fce7825256170bd1891387cc1a9f401a5fcc71fe336000b92de96452cc834b1542304995b4f4000a58741326384a9da4fa13c2b0424d801d600050921c4e483565a210db96a374340001722961d0ba0982fe73c0f0742561fc1ab2d1086dcb500d37456d588401d45fc680002e45396f4b243c51cc00953b47800484b09e158c01500849b003ac000a124389c906acb4421b72d4034dd15b31c3400017229cb7a59150298524c39833005413d03530e7d0004b2292ff8c71cf04a4ac2e1802a07b8e307b3e4002591497fc254c3b241542304995b36e000a48742ee60cf004f11c7687282525617006835608000a72de964540a6074124fd0ba88a006200450bd306750c70000a2ae8419d136c20c0012b4518c8a70bd042e3dc8a057200031912b450538a808311c13c0e84c02e1645eaf80082282a1cb000610070830d2169248f836a0f8fe1b35686d0ea1831086dcb51ba1a0cb41a90630e3f40005157453cc709d0100604288436e0981388d1a0484831f41fa9242d0690a872c0018400820cc188a5f00382601d09e158da83e3f86cd5a1b43a800028aba29e24cc38ad2a21853781400c414791071c251c508de35862c970d3024981268310beae01c1af14e5c89188b1e06ac812c408223403ac000a124389c90082297c00e,
0x106a2f43f92b1043f4000510b210d7300b00400cb29eb0461d49011615e7bca1976334a946f1ac3164b8698124c0934188c557080c2d8374ca2e81c0dd0f80100c9155c80188a0545400007680e08c0e8ed0950849b12b0f03564096204111a01d600050926402785606acb4e78250380ec2c88436e5a8429ba17a3407e83e36a0a0268833f86cd5a1b416800028b0310460101899106374000512e2ed82ca3310c1640b88d4e27b4cc87b2721a8a9941164260b317929e2712386b268508598a5024015302c206217c6fa670a4afc4101a0a60915000001c0b4058670cc80c270a00360f8da9fc366ab8da03701213c2b2d44922741ab042700200c3210040c04c8830760346e8b40001443a17510a61c0e12507c6d4fe1b35686d0270856420080180e0300209c02809a20c5a12b0b8210db9032083419683517a7d07e8000a2ff86e8f709a4185a0932b6a304d8964f40002889917a4cd580020060a41e84464e3f45ba0311232185a8c136259852b54f4c105e9b23f4aa8ea0000a25385a1cf04a070e5018642008018290766010197f3e84ac3f81d1201044684f0ac0e82e9da12a0d5968424d801d6000507a750c808436e5a85a1ba1a03f40005129c2605ea33452a883d9390d454ca08b2130a212189c48e1ac9a142166294090054c0b081885f1be99c292bf1040915000005a30c2890f0b673c0483f10c16591a4913a13c2b01711aaa87482907a751488731064342997e5d880c1d80d3e80d49c008030c84010301fa5fc0005129c260ba8b40421000f12b0fe9f4bd8c426e2693601a10402c338660960242785639ec952792a0a206c7da4913a0d49c008030c84010301086dcb51ba1a06010197f0764945e8dd1683f40005129c530ea00201614c1c0670cc00c14849000488953b67fe5c4c028c19424cad89b12c9e8000519662646e8fb2fe0ed018dd1fa540cd85817a0002894e2992c85a1d136c2d00014e,
0x11067684a81109008c5a84708c6c0d700617e250020243969d40d83e36a7f0d99c03680650c80055e0a54e2e30340dc0484f0acb505e84006414c140834922740407e05a2640b88d2561fc1ab040300d04f8010180b006b0f63e02c011a106016433866000ffcb91752e0489db0dd04235d2784b01213c2b1cf0a206c7d9a10b20c12489d06ac109c008000ffcba92276cb4ca314c0e85385e9d00361f8168510940f0e781e64a7002683413e0040602c61ec7c0580234216433866110003192df244ed981a8b5ecf68418211d4074b42aa292214278564d801d600050ae314ed0950222d4238831101340f12b0fe0d58201806827c0080c05803587b54016008d08300b219c3314817a001ff975244ed96aa8a1321201183e36a7f0d9ab436873c1412b0fe0e8231da12a0d5820180e0264088b508e20d87b54016008d08670cc0042c80c0600b0068007fe5d4913b65aaa29ed8bd24ca585301400c5709e13b0018381628c5620a4818b4096024b08210809f4a492a0b013c2b1da12a0d58201806827c088b508e20d87b540020301600d49e3ec19053016008d08300b219c330007fe5d4913b65aaa29ed94e1321741d1cf3c00017ca99608540a706e0e82143021f4f6000dc1b287a2081d05d2c2220e781e2561fd9184f0ac134411da12a0440f89a4d80102a8bb00c1515000002e234e024913a020280391da200ba8075800142b8c506ac100c03413e0040602c01ac3d8f80b004684180590ce198003ff2ea489db28a57820c258093c00842027d09e159278fb0769244e8080a00e41412b0fe0d58201806827c0080c05803587b1f06414c058023420c02c8670cc001ff975244ed9822af05af6c4101b1401396a03e36a7f0d9ab43680015782d5a6bd83a14f0763b4660390a011c5a81135a01d600050340b43f008270000ba9294061355d895030c840100301c2d04c8830760346e8180104e0421b72d46e86832d,
0x15be5c114871250ee4498834e4118240233b42540881f5761545d8063960105e8194320001b80909e1598e80e3aa0541114a21438d5c90061e2d03f0501060d47e9a1002164060fb6a80bc4c8001305c8baadf2e0489dbb0329eaed1486f2060105e8190d847947a19000abc669c81ec2bc781ab06641816a7219840c1c83701213c2b0002ea4898194f5768a43784d75520849a031682d0020bd346c98002652fa15ced800c1caed58aae568a30668bd0005f4668370123b4661030ae76c8204f0ac304f31662f253c4e2470d67a0b200b0043982c82f41c55000175244c0ca7abb4521bc26893406ab8942d820c2f4002af37c6901b80951e0380030329eaec37af9568ad9469043b4254088480462d4238460005d4a7a290de13449a0357a40c0a8220306c48f9a10600ccac0595048fc358f95008f43513a0005d56f9fa576b54268951fa0d44704f05410c46a681a05a8dd0001305c8b82290deb504c8111ead4cca1ad06a2644d1b017a00157ae400c0393621c00a0683286f0561b58780b2006841785917835822836000260baadf3f4edca7abb4521bc25ad51f60286a8d40f8184700005764195890405a2f4ed095022120118f508e1180017529e8a43784b406ee449abd132c3d8f8da09c2800da4913a4c8fc9003420042c80c05e2f40b88d06a4e0040001305c8baadf2e0489db94f5768a437ad31063c0d58331ec2bcf30c161ed50e426516887002ae3610010121cb0328640003701213c2b17d01c069609003421647989905e20c270a00369244e8080005d4913b729eaed1486f5a624d6a84d17a36d0e0055c63e8c8aef018ae40130f3421640aaf31b4424771280018c8912d555ca5e4189917e6440a8221b4424770f3582d504a004032864d7006360090e58002fa0382b9dd09c2800da4913a0201b80909e158230480467684a81103eaec8006f3420bc2c8002ea489db94f5768a437ad3126b5426a96,
0x103e044d6835278671638441940040605e068c3c0b00301c1640e13b07c5048b1fc366ad0da00029e248b90715784a4a984e50661c6913c16e130a985807c5048b150336ad0da00029e248b90715784a65913b0146108f1852c4319720062889040214200014c4f0012ae4a5878160b2310f88ec1362593d19c2784ec8c13606e0f8a09fc366ad0da3295f00388b00029e248b90715784a56f2b02a682cd3a570004195d2b052c0b4a13490e8188381b500053c38aba44e50596835108d00b51ba616340000922e45d17c93c00eb000282d0fc0209c0010da9b00d2e60cabbc0602b61e0582c81135a0d42185b338c10006321245c838929560f411497527610c3682b0020300c08436e5a8dd0d065ac3c0b00301c1642d8372660682703c4923e01a99c58e1101f1b50503dc269fc366ad0da00029e248b90715784a55d9160b6c597304160e1f4540010b20300181f13408c3a83e36a7f0d9ab43689241e04e06e2f45d0383e81f00201922c151500001da0382303a3b42542126c1086dc130271a001d600053204d00d24c11a13c2b1cf0501349587f0001b89494f5765d0499374922741703c09c4cc0788d24a002f514f57624c389732682fd3909400844d0c9ae00c6c05e8002fa0a4005ea576ac55e2ae2667684a8100741180014f1261c4b9abd24a7684a8424d8211a002604e2346803a08c3b42a8bb00c03803ac000a64185800bd453c38af9576e18149741265c88b2af19a1381e2491f02d0072561e0564b317a1387cc1b85b08647c358f90d44e81995806a20d5d8023420bc2c99c000260b91755be5c09114f5768991486e0e24a083037168c74072561e0564b317a1387cc2d84323e1ac7c86a2740ccac035106aec0130f63e684178593380004c1722eab7cb812229eaed132290dc1c50110437c6905e8004ca003072bb208ad15b2b11687684a8110ea08c0f8010187e53701711a68417859000260b9175,
0x10018c96928b5c01348f00a23c614b100020c411ca0aa04872c000813606b80300e1445fc2881b6141e83b9fc366701619760206b4421b72d40209c1ba1a0cb41a94c00053c492f65a62305508c4f40017b0992982d8348aa1189e8bf1cf1a4530005ea578b4e5394f1241c15717f25618c2e0132665d9248f81086dcb50082706e86832d06a002f52bc5a653c4907055c8984c17e6441e0ac0f02b213d8e08436e5a80413837434196835000b4ca78925ec26158176002164d501f1ead4c111320018c95eae0532594058023421644d2114201a000632532ee0990356169087c2490b4000493d079c1d48b29c10c3882989e5c6068540f30024c86d30f63ebd82c0ca018008d08035f4438bb869282be0a980001c1305b84d1ee111938aa1189e8448c86160d4729da07c6d55303a08c458fe1b35686d02c80029e248b90712b89b0408b94187892b80020caf5582ba05a54d5d8023421643401f0018c96f2e02501349d8cb3e2c0c761b507c7f0d9ab43685940014f1245c838abc22cbb0011a10c8388448c813c1608b0010b20301795c2a61305b8aa118310f88ec1362593d04d1ee1119399c2784ec0014f1245c838abc4525945231d25255cb2a570005057c00e0d25dc872eb4dc7a80014f0e2af094229560bdd70aba0965702a1cb00061002019001838142af0585044b92d1b63b4ae9b51963b0ed0e52561700681200a80900a251f40541114a214d50050001481b84782b5d00395c8023421142185b06ea0c2c11609c0f1248f83385c418153066560089ad06ac102c80029e248b90715788a4ba93b008090ba97424e5c09321c00a435718fa02a0886e0ae1eaaec0119635c0193184a4e41381e1cb000c740703420c6d4658ec132cb42f0360585c4089ad4923e0ed0e506e16c2191f3420bc358f90d44e81995806a4f00e0592a667163844194000a78922e41c55e22996645803ac000a0b43f0082709b00d09a,
0x1001839572bc8da410b305b0864b05b9710062bcf78f02b208c3a85906e13d8e15f2cc5e84e1f318031802024396064360aa0005f4070a209c0f02303a3b4394ae0d21189247c03e3006dcb51ba06a7f0d9ab4368000a7892250260ee98160aac88d80a14c3f8788aa000003070982e6ad88202c04e7595895f44a02cb19a10b22f06b0456a800c0060e25012ceea025aa4b0050a765c748ee18224622c78159238ccce9a311a6048029812be4b0569305c62885d947142379480613be1300e84f11c05cbf8ec196768729710060ccac01135a1640a0061582ac6c855396000c20841a0cb4171382829283485a4923e0da95e00053c941762d85b84aa273003d423a256a81a00596334200c2c8bc1ac1140060e250af57004b3bab54bf80404872c0c91518c6b8030a2154000070812ecb0c081ad2fe0d40014f124b48940980e08a4692294e03903d9f250e1a89d08436e5a8dd0d065a348e797e05e000a7928130254382292e45fc958250381700691f3421ac7c86a2740ccac0990b2210db96a37434196800c644a04c0954525c83797e04a0701612b0b837434144224ba837a1c0ca1144cb2d39e570080b761e0581f1b50b41a51d030118164168075800140d1fc366ad0da1ad06ac10002f629e248ba84b0124a4b10430da0ac2d83709ec70b117d1981e0ac0721f20d4ae176000260a78925a412ef520355c8a55e0b75062dc2601c0bc0d05a0cc00053c25a0355c41114abc0e2ad15b2b12c40b037a1c24c5c08f9a10d63e43513a0665604c80d002164a911e05e044d6ae71e05640985c25618d0c96239e6b803ac000a9b17200618c010121cb2261b0550002fa0a4da85a0d29247c32d06a3400009829e249695ea5788a4382ae2ec02c0130f17835822a2501c685aa02b0da264008592a44781781135ab9c7815963813c0483765a0d46800013053c492d24521bceea8b560588058023421641687e4228403401f,
0x134200c1005903e08c240463b42540813301e234e793416e04cfa12807c6d4fe1b355c6d00014f0e85cd5704d2127684a81009008c0f9320060f8da9fc366ab95584639e494941665c8018101110ae2040014f0e85cd5704dbd62dc2402316a11c1f1b53f86cd571b408c7684a81026603c469cf26804cfa12800053c3a17355c13501dea1181f816807580015362e400c598be8010182dc4601a61e0580180e0b26081f1b50b41a561a491f07f0d9ab4368040d68355b24240014f1244a00080c16a11d878160b258936165006038bb0082700681f1b50b49247c1fc366ad0da01135a210db96a374341968353043b8ae069334000a78922e4424e78b62984693d0000e0f384c8ee2e849d4e19318e0541115e09a9102c2d5112d54261912503b8848f30020303eac10046146217b224ba8029a121c7b0a630b3aea8d49a2a54887546a2b68c9dd240595c62880a0ac1563645d8060aa65c0184464e010f10aa1d8914691cf2349e81a9ad3025700c8543960000718000053c4917255e6680a82205e1ccb6a9c15a4c0ab0584881357c00e00053d14b020de0a4ee80909a7e8fe1fe5606442c1560e691026af82bcc3c0b0010b20300180e3d45104995b614ad53d3043f86cd5a00029e26437ae1052a609498511231c3cb550984693d30b32e00c6600029e2650184d562578c381c0bc0d05e82b0da264e795c0020302803961e0581f15e3f86cd5a1b409c28c020190aa2ec0302d47400c041380b26082a1cb000038c008436e734e70d065a0d44b00029e248b92af8006055786508a0ac3680101807c990111086dce69ce1a0c3daa0031321081f15e3f86cd5a1b40b26084b0d248a3b0f120c4d82045c9cf1466100715c00053c4917220a6013d09b06a6b400092609004690812fa5982703c08c0e8ed0e51a4231248f807c600db96a3740d4fe1b35686d0d700601c6040014f1244a04c182008090e597522a31855000,
0x10e8abc942bb0761a04190401a7d0421b74980981388d1a04d0af03e36a7f0d9aae3680e42803b582008d080301c164e780906e46027856250000a787455e4a15d84d05e1d41181f2640bced0950849b003ac000a124389c9250000a7a290e2134b895e04607c990010b20300180e0fa1d4ed2c94d8870028490820e0fa08436e9301300813a9241388d1a04d01e04e2500f8da9fc366ab8da00029e1d157baa0e2b4c1d89d0109241d8500724000080c3f20080688436e931340d004c09c9a0381741f05e8002822dcfa08d2506840180e0b2000a787455e4a15dab12309d4278562561fc0d83e36a7f0d9aae368b512489d01057823125002030fc80201a7d00b9a1006164c81342b80392608d250000a787455e4a0148b712a7681d1cf16e0448f1182a46409a24c11a4a00014f0e8f754584d5a45782a8bb00ca8000000c1cabc14a8a2b8254ed0480460f8da9fc366ab8da01123c460a91902689304692800053c3a3dd5a41bc26a8b16e050030a21582ac6c85539600040800c1cabc14deb11808cb29110ae230240463b425408125200c3daa0390a00040610901e234099f40860a8278560380949587f47400c1001b140164e783c09c9244e82e16e4a01f1b53f86cd571b400053c3a1732686119b8aa0001b00060e052af092b1d61c6840185917a000a0800c1cac55daaf4044a0141000082f5578650321545d8060a8a800002d572401068360581140060e562aed57ad55beea8259093f20080e0252561fc2182a09e158d082d002164a911e00eb0002a6c2ca0bc1184808c7684a928020000a7a292e61bd693aabd4af4460480465953621c00a1942286f058118ed0950204cc0d1f90040701292b0fe10c1504f0ac0f8da9fc366ab8da1a100216406003040424099f401e234941cf118000a78742e6ab85b96635c018100a21024cc099f401e2349292800053cb9aae0e2230342bb004c3daa04305413c2b08c,
0x107c6d4fe1b355c6d03497d01c068178fb39e000a78740dc5d4b80a408a1950e06f1ba7d03401711a4a0008592a41f8168075800153601a134000a79722eab48b81297701383408320cc109a00d3e84a03183e36a7f0d9aae36873c0014f0e81b8ba9702500bc342bb0046844188436e9301302711a3409a01c0e81c09587f2bc0042c80c0060381783e36a7f0d9aae36873c2712800053c3a06e57418ced0950221d41181f1349b003ac000a0681687e5a89241d8691f6210dba4c04c09c468d02bc4d00080c0bc0d1878160060382c81c0e81c09587f2500f8da9fc366ab8da1cf00053c3a06e5744a42710e010274bb87700024d14bce0e25d66583b0bc0d187816038574318a413a9241e04e39e0ec9587f2500f8da9fc366ab8da0010b20300180e16e000a787455e3ec8482b0dac3c0b01711a034fa23a006038041372501640014f55e4a42586e7e4aec319902682a0848370123ec0b0a40580701287003c4ac3f8010b20300180e16e10c1504f0ac0f8da9fc366ab8da24c11a4a00014f0e8abc3783b17a0001b80909e158e78ba0707d03e0632561fcaf03e36a7f0d9aae368210db82604e340a095c3204d00409d4920ec27050072c3c0b00301c1645224c11a4a00014f0e8abc268b70362816a03e36a7f0d99c0368000a787479eb4d7b03b0d0aec011a1106210dba4c04c09c468d0268070ae95e0021640600301c0bc1f1fc366ab8da0630766d49587f250000a787455e4a0520ae63c0881a1960bc3d55d83605808c3a9da12a1093621c00a124208383e89a0fc802038574d080301c1646802604e4d0468632561fc9403e36a7f0d9aae368000a7874250ae82582f0c0149001ff1a20490120144a028000a45721146a8d40f85045babf4380146d8381086dd2602601a7e4011a13e809c468d02683e80a8220565288506d0021640602f6a800c070430b673c0483723013c2b12807c6d4fe1b355c6d00014f,
0x100053d461290761196212e1a604802a6049a0c42fab80021640600305218c1d80029f7a80429751a1c187b540561b4fc80201a210dba681a00981380f098074278562421341412b0fe28d261f405e234941a10060382c80029e12c31a6f0c25446aa3924e1341412b0fe0105181901c4c05684c03a13c2b12805e000a7a9751a7741d81400c414791071c251c508de358248f49c435e29cb91231163c0d58332a8618dc0cf0761d8da1841086dc130271a0485261f401e234020a3032be01484d0504ac3f84c03a13c2b12805e000a7dea522a54269dc08c050031051e441c70947142378d609267ea10d78a72e448c458f03560ccf32811086dc130271a0485261f401e234020a3032be00704d0504ac3f84c03a13c2b12805e000a7a9152a134ee201076050030ad2a21840500030823c828f224622c781ab066550439071c251c508de358248f48be0080657c1af0dc0d04f8010180b01b00d1086dc130271a0484268282561fc51a4c3e803c2601d09e1581788d2506840185901c000a7a8d2460dc240232ca00c1f1b53f86cd571b408c9c80703701213c2b0fb3207684a8424d8870028490820e0fa08436e9301306304e234940d02680ec0014f0e80bc240232ca0c13621c00a1242088d0707d02327201c0dc0484f0ac3ec389c91480bc9403e36a7f0d9aae3680ec0014f0e85d43184804607c340dd2680042c80c0600b03180d3e81182700e1f60dc0484f0ac1c00f12b0fe0bc9403e36a7f0d9aae3680ec0014f0e85d4b80a40e040d8213401a7d01b03e36a7f0d9aae3680789587f2500ec0014f0e85d4b83b70c6598d700614420499800c1cab958abb578138088c42f6254ed0001268a43797560a0bc421b74980985202711a4a06802f1f673c3193400053c3a06e0767684a8424d80e8230ed01c01d600050921c4e492800053d570715765c4179da12a044b2830074118b32e400c510271345a89241d928,
0x10880858c14c06e6396b13c088c9c690963069e8c8000012a2cba0922a01d0b90a432004cad8005165d15d3ff1460e0fa04c000a596a2ba1261c01c1f409898831894001838ec1da012a2e2fa8d52cb507f82c2e80a434ab106e56cc82c30642408c84600002545a8d52c5d1578920c60042c8b51ea000273b9922b8026a681a0098138133e8234002d45745c04984c042c60a613c06e6397a15b3064693d19058600145aaf2985d04904606ac10d681111a05c002d45c25d41d8043be5440002a8c2e24162b005e054a510a000811001fa4052140711e0102752485a0d2504088953b432c76336076010518195f01341412b0fe6400784c03a13c2b02f00eb000287008c930469280021640600301c18c0014f06e0541102b1f4528850e35720080d2681a00981380f0980742785605e1244692800203031b1f34200c0705906e76c2b80029f7ac231b819e75428223224ba8909f40ec6d01687e0102752485a0d25057c04d0504ac3f99001e1300e84f0ac01d600050e093046928002164060030c6610148a305e000a7c6dbd40ec0a8223786ecdc31521a1d8da00a0006105186e11e0d0268282561fc4f83601a210dba4c5720081d9a11c69a06802604e03c2601d09e158178383e8234940010b2030018290c66482319e1040c42f8df4ce1495f8a400053ef50080e01802918c33e748c69a03a686d7ca3f0d691c4e0c95a08dcdfaf547a1a89c87b1c89c14ba0902a088de1bb028018828f224622c781ab066550439071c251c508de358248f48be0080657c1af014000c20a30dc23c1a04d0504ac3f89f06c034fa08436e9315c80207668471a681a00981380f0980742785605e104469280021640600305218cc90460e0afc0014fbd40214b8a402a0ac2601d09e1589402f1b65288535418e0042c80c6b86503180029ea32428461c60ad878160ca9a06802604e03c2601d09e1581784111a4a00085901800c07063,
0x13b4395248f809ec70af8721f26101281c65800c5892b0b80d56c8a45e8b301b8a3001838eb0095160b15d0275bc248ba0690d20286a03b08a0042c8c40721e57c0c1344ac8001841aa6982680c00611c92941001838ec1da012a2e2f82c51aa59d63b9406ae9578cf07c30ca694e054bf53a8dd646744e032a492274040f03567684a8112561fc2785606ac10ac03319e7982803718e00319009516a354b2af906af642ae156b224268c41d86583989e5d81401c80108a3104a04d018aec010e60b200c3204724a0100c9310018389400951717c1628d52d1a9d620357618c1ab041fa18c2b04f20c00004a8b51aa58fd2bb55eaf570ad509b8c96fad31d83ec1181b1d87684a8356163f4089040f4701249030018c804a8b51aa58fd2bb55eaf570ad509ab7d69af920c3eced0950c6040c830b04606d9607a38092481800c6402545a8d52cabd5eae15aab4d7c974208211a016a0106e8680383e80b84e8356163e00029655eb4d7cccb2060850c0484fa338250a0096024e7b2306e1440028b5aabe58222996b29d0f2f61f60842027d0640789587f0960246eb2306e744e024913a0201ab0b1facb000632516a58fd2bb5aa1356fad35f2c11262281d81281e1cf3c00dc0028b608bd97c8742a01b86eb2a4923c0d58783b42540812b0fe13c2b0376581e84e82e320930468630018c804a8b51aa5957abd5aab4d5aad92e833c3a8236587684a81039e0a8a48373ac6412608d09e3bd8b0b00ac18c1d800c644a004a8b058a354b2bb55eaf570ad41880285ca53372344001063ac760ed00905a1117780c01c1100a82205ec7cd08030b21900060e4004a0eb1d83b477404a8b51aa59d620216e02c012516d4da42c800c644a0911fd05ec155911b154b64520705e8b301b8a36200bc56861008064348bf1a20280031d37aae805ab30b20ec269a8576009290031b8003071283ac760ed1dd012a2d46a962448096a1ff,
0x130898802019262003071283b076804a8b8be0b146a968d448c4c1755761b8050000dc23cd08030b2003071042463f9010e72d63b09e86c154000c201f0d03880080c0580d8059633421645e0d606003417094008064988131702dc0060e25075804a8b8be0b146a968d4eb44c14c2ea5cc7300944c5c4199580226b4d08590040c06c1cc01e3745daed3b4395248f806a13d8e1040080644a2c33e8bd00060e25075a2f82c0e8260a61752e6ff85c171626564ce8e50582c42e03532e7d0518b8582008d0b2c0061640060e250a2e2f82c43d186353b6450530ba0ce0020308f07a13a0b8ce895020494c81973f20085887f1601582309400806498b2c34200c2c82d001839d528b8be0b10f4618d48a0a61745762e01f0b827c39cdb0e819c0003a15119e758c815b14693c9facc06e18c8c8002500254582c0ea2dc108ea03a13c2b1682900a09587f06a56d660f8492169280370001d4a61500c60847501d09e1581b968110464a40282561fc8c0381b0279761da12a0d5821ad0224188202b1c63f40f8010183ec1a00403225067abb0043982c8030c818c5f8440004205b800c1c800941d63b07694c1dd012a2d46a96758484e8a4f3e8ab890800250a59dcaba5be5c8ba970126c103a1180421001ba7d0640789587f0960242785623000094296772ae96f9722ea5c049b040e8540908213100dce2800294540a63cf2341883a0322561fc1f22d3b01d5571fb3c013c2b037106c10e7800250a59dcaba5be5c8ba970126c103a1500dc460521f45e87f45199000002545aba2e45d0831bf46e57d6c80a000610530fe1e2003071d605809d58973208374ed0e54923e01aad9054c585804f6381e4638a40e0bd1660371460ec00632012a2d4b20357413570ad41fa0c80f12b0b8938048dd4923e1662f401a13c470173b43941ab040d2178381a10061642286406e003071283ac0254582c52ceb15d48e04e12c7d8dd,
0x12ea12dff203208380139dd012ad15c2960ce0842027d0640789585c0960246e9da1ca9247c04f11c0d5821f402e1b415acc06ebd000175096ff901a8b52cac0330cc02a0888610b0dc4f4269360d0044d684412821c8b8be016008d08300b219c330922f80d5821f401a1780002c0125d5db04b91c4a04501257a97d2f25d00e23c0002c0125d425ade91c4a0fd490401838370c811205c4504a30e374ed0e54923e17a1cf04a0703712b0b80d5821f45980dc068000585d425ade91c4a0fd4904018394588f0240147d20745ea05042305085009796d000026474889188042202b2e04987e8a25d055c7d8b81802fcd700618c0100c86c154000c20475980dc220712d67281ab043e80342c81504400c6e0ae0000b0ba84b5bd238941fa92183945a284001b81916d02a088180730c461c1f1b23f4aa8fd90c2160789585c39eb301b83c0949247c0356087d0068002eab7a471fa5168a0a68440142987f0f1056ba07d8e60e25ace50ec12e4b4020191883044a08729645c5f0922f85c4199580226b41a9f401a3a0060340dc65c670bf55c2dc5690806c23cc2044000ae4011a1006164908144448846000758087002a6c5c801814800bd48009446c51a8a0a60fd012898d0859004374ed0e54923e02788e4d0340b51ba19e003191285161d04c14c2e4b78b8095096b507d81240e8bd102984c88211827e53646c000e03ba0246d027568ae07f8ec0021644f85e000139db48e5be3a0b881135a794199580b2003191287625d644895128054111bc3766847393d0b200c0060e4007748212340423c0a8223786ec478360d02505f9255f0689591a10140006a8d434c4f42c830001839001dd012a2c8228d52c48c4c1755740a4621f401a0b0008591880e43c8c106a6b40884d01811c00632012a2d46a9676cee44c17555eaf558ab540623c280391d84f44a03b0021641603601a7d01a9ad022134060300d011c928e7,
0x119c18c3d9f21e05644e1f31bca40ed0e56a82504391717cae4011a108a248be1710665602680c2649b17401135a210dba681a05a8dd32d11c0d4cb85609e0245f9d00060a41b859000530a81460108a037dea9665c86600a00020453973182470d294b0c2380d82e400c3301580e3283e8b29110ae003192e03f522246485bd631059098024b09052354527b4e30311be2e83e06207c7d4ec0484e84a9802c51ec71c1083718817c02a604ce1495fac601400053973182470d294b0c2380d82e400c0a415b1e214d4cca26c0018c8041500e8be97e2fe600b81822282987ea4448c92121437cb328d7a8670b314a04961266532a20bc98906237c5d07c0c40f9542a954ec08f82d10000203a2fe6008a037cb300c3806f44705a4154a94b1880841b8d7096000a814c28cf445f82106e9f4258090005403a3042981bca32f90ce2382782a21e05d742bc5e80ac5e8001740c80f07c282455720061da0a4b286204a4ac2e1cf074174ed0e507c6c8fd2aa3f6b301bb1e0443085704d26c0b0990304d8044d68356087d02c8002ea12c043febd4ed91414d0ccac4190903a007037010170090e580055e0a54e0664740209c0356087d016807580c3c0b0300b29e4f5144224ba80281a5e8b301b80d0581bc338002ea12c9480911e128c3acc2de0dd7a00d0005d545ade2e52c837043054584ed0e53809247c1d05dc13c470122c03f0ef07b3e40d58208d02e11432a1c00a0681b9f70681780686e61e058180590a6000ba84b2520254b86730c748791e518219c0288f1245f0d706e4d80697200618c2a8001840085d4928cc0665601ab043e800016175096ff9019295782e0e21d31c245ca5800096b710192904e7755c88f0383601292b0b837403ac03b4395248f8598740182ee09e2380b8450ca870090050345807e1de0f67c81ab043e80dd7a0002ea12dff129012a5c3700a000330530fe1e219803ac01d850097800,
0x10be27524b1a27e33c3eac101808846b3236c15c0015125012c40824396064be83d0600b8eb0135e8000a89287e45cc2f80f17a28c0c8b916e235991b632001c24a4f27e33cadaf4000544940090ae684030590004ac1102200c001028020040180012d0180300300009e00c0183d0018cc0300607a000ef8000000f4001070320641e80005614960020000d8c24aea040001b80290520c00060f07a14818000372014028300003841005f0600000381a17a0001000f11acc8db0813ac068c815b1463142ba4f27e33d7a0a20017ac180c46a82504391717cae4011a108a248be171066561740300226b40b88e06a398278d808c3142b8e81180f42481a0b2002f59501440d81600d26a0dc2017106656051063016008d08594b2960bf01a06ac2d6183008c3142b8e81182fc1e809092002f59505f23602001e2561fc5f80909e1580014c2a01bc4988c0082f40c88c1b08640002001e04c7608d3e8254ed08509e1581a8e610073c8885706e18c1e8810017aca806e092004d501f2644442b8113f200806a683420c0421b739a738680490b2068005eb130fd5ffc002e43b010b18298c2c1b98e30618d3d0002985404c8e6042488bc0f02b20dcc497a1387cce31ee0f67c80014c2a01c44a88009e0245f8a20c61581a9ad022594019665c801840113102444c80d818a15c7303d0017ad571500de3a08d18e0c62d8a6000298540378991cc214278562227684a81e2561fc1a9ad0226406295b5620dc200ea00001d709722a01d0a38a20800789587f0ce780ed09506e18c1e9d604872c0001a0267d02785606ab64d68102cc6b803020144204005eb55c5cc6c0104e40a58e2c35c66b41aad90ac13c048bf1b0000a615028c0211406fbd43308f9a10d63e43513a0665600b88e06a65c2b04f0122fd853172de4ac12950336331570630b27400182906e000a615028c0211406fbd45c86c1662fa0a4005ea8daaf1570ce,
0x100c26421279076215362cc47c9247c1da1ca13c4703560805ccf0820620686fa6700aafc1805311023c3484c06e20400129096b516f0922e41908707d1505dca60ee152b8d6b13c1269e8690960603984099700c19000129096248b93fe2e81a5968352d26dc680001245c9ff174130190348c000e125362e4000598020520d82a85c024396064be83d060b0c09b0f02c0182c81035a0d56c80025212d6f0925745cc2b86918001c24a6c5c8000b30040a41b0550b804872c0c97d07a0c16181361e0582c81035a0d56c8574e60880306f0c80009484b5a8b79db8884080f831025256170a694e054ab9878160b27404ca7810a13c470174d80c0479da1ca0d58205f5981302ba73044018378371020009484b5a8b79db9720c82a571ad62783484b0301dc3dc758931cc204db9694f0340002971245c9ff1740becb41a88436e5a8069ba2b6340002de1245c9ff84c3b4254210854d80c10e02005413c3b2860821318b16f06e0719601711a018580560267d0408005a8b794baba12615c569510c29bc0a00020a3c8838e150aa7cb38a11bc6b0c592e1a60481026049a0c40d2b835e29cb91953c8518458f0356409620042a60649495731432ced0950849b01800709228c292f807a1e47a086082234421b72d493c9f9ba2b6340099f70a61917a09103a13c2b33236c33c008030bec3c0b0060b215c001511029244e82e65ec6935006122074278560581bc2b8010b200c2f81301e235991b61086dcb524f27e33cdd15b1a00e17a0002a2a58320700a62784881d09e158399561100a09587f19ec3c0b0060b215d991b60005442685f5d8030110641c42440e84f0ac278440282561fd991b619e0042c803102000a89280ae86d6f24713832480955386b5c9c87b1c8514d49c1016480f19461163c0d590258850d20167142378d618b25c34c090204c09341881a33c20802abf0601053409103a13c2b0d02d46e8adaf4,
0x10ea2081f1103647e95528b046594030480ba23040800126a655eb040de1a42e848046230429da2920dc4084f0ac4a82c32c33a5940306c1540105e8524320644a8424d80c003849320210dba4c04c09c468d00681782b80040612d589041265c8ba0643b42542108509e1593603000e124c80252561d9450383e8210dba4c04c09c468d02de0dc0e32c00c2c43f88100024cb91745bc15c348642b6c102b80025212c4907834a470051145c6598630aa032abc609e530cb10199580c2380a59173884b869812040981268310346784100557e194228922f86c01eae40000ac3685361e0582c96500c044d6a6c06023c421b72d46e86832d06a190001290962484c0570bc0d02b8b42fa0f4182c30f0560390f906ab641586d0a6c3c0b0060b20009484b1245cc3202a62c2c0478dd00e1247683d586040d68303b43942788e10c0d02f30f02c0182c86f058191928373809247c0355b2220458810004a425ad40a617c3782c0c856d820352b014c4580025212d6a1721100f95e14d29c0a90230f02c164e80061322142788e4d09b01808f1086dd6d9ba1a0cb4ed0e564a0dc409c04923e01a95a1160009484b5a85c9fc0530a66b4ac17c4d03401302765a0d5260005a8aed4b8927ea218812c4438080d58f02f0b38180eb4d03401302701e1e47a0866aecb04406f05873c1514906e204278ef62c2c02b0170681783230f02c0182c88d0004a425ad412622d3603000e124c80e60849a06802604e14c4a9da3c00dcd58f02f0488d60de68e85c5f85b62c0185801709e158e788c0c6204468005a8aed4b8932982205d07c17a0647f84e07a040078782d80015da977eb001fc3fc2e614c108401ae0c83a01c6584ac3f84b0b673c1514906e204278ef62c0185805602e2343805311022c0004b252b516f06421014c441310ae010121cb0a41b05501935c000b301035a0d56c97d07a0c1618640004a425ad45bc248459d0,
0x161e058030010b200c34b0b0004a57c87455ea6421084680734089ce1a0108002f9532b84b94000a6cb0088950f41dc0d8515921401cb0f02c0187683d3b42144083739e09c45ae400023c0f89a4d80c0008590061a4298710004a57c8745760600c2bf0240813024d0600fc048600640789587f118204002f95760204982d0de09c090204c09342081857e0c030038000aec043f57fe0b4b8826108d001301104e23468042020254ed088000be43a2995c224d5e88f2820f48a8ce0600023682c57822c050191743546a07c1a20015da973ac0b43006000abc57283024ebc8001b252e36ceb8181da0f56181035a211a016a030c3c0b00600216401869374341968356160c0001295f2aec040920a64210e0200ca38c1584e0860a86e9da1ca92440b2c0f41f8168f8262010121cb0325f42912507a6b8000ce0601e00384935ab0c423402d40618781600c0042c8030d26e86832d06ac2c29800252be43a2bb0121c50e02007e0241901e2561fc4608111601c24800252be43a2bb01224c2984e07a0b8078846800980407e05a0042c8030d209c468d00e22752488639e1e1858953b414c001295f21d15da8b1261b84581b0fc0b4008590061a4289d000c1281e03710200094a8b0e2bd8430b508ec3c0b006022640080010b200c3480025226145c0057a1e0118b508ec3c0b00607c4402703d05c03c4234004c0203f02d0021640186904e2346807113a9246e87539e6c8fd2ae3f67801b8810004a57c874576a2c4986e60814c1907439e58440aae04a071960b10581bd0e0204d80c04408209e158ed0950201b05500417a1490c8190267d0322af07a1942282b0da14d8781600c1644312b0fe1e01b80025212c3488509e158408370d20004987457ac114c8880d2214ed0950225942710907a2a17182b0da14d3603011e2041b88209e1581a05e01a7d03c30f02c0182c80025212cba8865545241b8631020017cabb,
0x10a81600409d0be3402080f11a0d4210f8000ac1462d3996180dd0420005bc2f96a084000b685836e108001770a8bd82c0ca0060300b0225f4438bb94c112320770a95c6b59858932b626c4b27a0603984099700c16400099084b0406016044001d5818148b8c180a9084399821f4102b301b8605b21940012902c010a10732ac160650934f41e4638891900602f9f45b2181820520aa2ec000545400646d0f31501287308121c5dca60ee32e194008030d2c3c0b0060b200094bce084410600ce008090e58192fa0c16185224a0f4081ad63813c0c16936e109968353e8340300002522603284e07ab0d8e0130206b4421b72d4108dd0d065a0d4ad85609e060001297fe1813603000e1248f0082704c80301f0226b4008590061a40012912a5d4210f806a56d662490b49401b8810002483a82d4d0224cc2040ecc3c0b0060b2340b51ba61604c412cc0822403188d22c075280371020b4001295f20601597024c6b802024396064be85224a0f4718654380803789f0680340b88d32004c0c1f40c001c24a6c5c8000670300841c5858010061a58781600c164001295f21d01683f4380803789f0680340488c1ba7684a8784922740407e05a640098183e801c24a6c06023c5a84761e058030010b200c34b0b102180001295f21d15e8420222d423b0f02c018008590061a5738f02b2040211ad65a0d5858d00004a57c8741241801084026a28c0c0374fa1285001b6580209c07a23c90494b0f02c018a20010b200c3484b012374038494d8b90000ce0601c4ed0e54923e040800252be43a0955781091d0060104e01ab0b278b0c3005905a01c24a6c060108001295f21d15787107e8701006f13e0d006809118204e788649227404050072c3c0b0060021640186932004c0c1f400e12536030084c2c001295f21d1578930c008c2405d07c1881292b0fe6c8fd2ae3f6230429da12a14c0f89a026060fa08106eadc28039,
0x112a14c2402307c6c8fd1fb64a7002ea6c0608701003f01213c2b03203c4ac3f88c1021103d0500723a41ea2e01a9240788d0d007c178370440042c80309600157ab09941a4088953b4098278566580180d85139ec941b881380001708935ec89969a4c0dc1102782a21e73d92837102700288c30ac1a00f82f0021640184b000abd582f644e03486a1c04036c2226c060c784a08722e2f95c80c0441144917c1081502c05f1a0cb40a802056ba00305705ab0d170f806a1080b0591b82b86104d0060bc3400d000abd5804b096e387483d0429f44084b49c058031fb07c43ca694e054ab84c842012099248f809e239340d00b017d969da1ca0881b8005601d04a972494b502ba6c06001c248dd10a2041b800608bd83a2f90dc0998e83d0681781b02c4ae064130070926400b8423e89a0fc80c0ca0880b0d00b017c0788d0c000157ab009624c0680d3e815c000932e4b783280f11a1a0c815c0761b4158f508e494a083d0d20bc008590061bc2100055eac0160600280003015c0c277c280651582ac2a9cb032610c79302820f4002af5600b02686f0226b4420540b017c6832d06a1096180055eb84490685760300b0220d0001dc02f05443c74a91148b0c1b8221ba76872a491f013c47035084234178ad258050000ac156154e581930863c980b702cb8c1815c2820f44080055eac01604b4041a5340d00b017c07841000ac1462d47ea0bc0501937aae80580c5661640a8023aa0bc0b31f00c0887383d072001579045163f8eec820c00f8619b23f4aa8fd81b14073d280371020f02515c0d2924300ad028000560ab0aa72c0c98431e4c0a083d000abd5802c09ab4c328082700d4210462b8194300ad028000560ab0aa72c0c98431e4c0a083d000abd5802c09ab4ca60695d0018088953b47802785602e640ae141084058158e907a8b86185149273c4606310203c46837044164002af5600b026cca29824c32884,
0x10b40992489d04e020ed19d12a180098533e812c002af5f224d7094d09a0ec240236580182e88543c180420540b017c6808106e0017c8745c2534b93044985d0040e7172ae4060161c6038011d500e1253603010a205aa006076474d394124a4403a9da12a044e78250c44ac3f84b1d20f54882e06e0881c85001000157af9126b8426aba7e45d41390001a0e4280081081502c05f1a08784288106e0589283d2200f8d91fa0461d4ed0950c00b84ea4904eaa8fd9cf0361684100055ebe449ae129a1355d85300e124c80110849b018053000be5709728001801f0c30a26c8fd060000abd0f14d4481355d8715ec09c020270a457171a1c0400c10c81955e0f41f80901a00157af91265354babb0de06c1c8500361448000d02c5701e84a0780015794d09aaed7b2290e218028039200034099f402c5701e84a07806c1f0c30a29244e82e0c073c0f0322561fcd91fa5547ec2580055ebe449ae129a1354b05a17a1683a01955ea713603010a2041b80d2824941e9100ea7684a81107c6c8fd2aa3f620c210840a81602f8d00ca0e0fa1cf03c0c89587f0960581780055ebe449ae129a1354b1720c020c210840a81602f8d00267d00e03e0c405817800126879102224485c038cb3574168280391d20f4ec96e01a6603b1031d60a09587f49216928037002164019f9018195340d00b017c098823e81044801d0c62044682202c00157af91261d4258eb2840644104f0ac1801412b0fe0b43187110200157ab001a7684a85303e0bc0085900612c1709d10a13c2b26c0601bc4083701a0d4210f80ee1a4002af5601d03885b21e3a41eb0c0721400402207e4b44b81204080900a232240a4600d1060028530fe4685852b819172180ed09502207c178010b200c2599005c27403849102ab81b84f0ac73c068350843e03b869000abd580740121bd0e02007e024278560640789587f5c60c0548b6118204000935ee1bc069da,
0x103c0c89585c0987e4062681a01602fb2d11c0880b0010b200c0f82f0d0b0c1a84205a15827821000abd4b14d0105049284717a0d00a80221a1786e0ae1841340caaf07a0fd2711f00c088358f90d44e8199582780581b02c098b0c9a818036024131da1ca9247c0350840b40085900607c178680100dc0680055ebe4108bf1020c8200007a2a59ed8184e60883102507c534a702a55c7ec3313c0021640193b0d08701003f0120c0bf00602c19c4084003c4ac2e04c030b0c131da1ca9247c0350840b40400055ebe54b81b17a0d02f31e0049b0610ae09a0655780d2825701eae34380801fa4e012099248f805a7687291f00c088358f90d44e81995806a1089e2c302c0d8160010b200c0f82f0d00201b830000abd7ca975be0618f0024d80c003849320108322af07a105340d00b017c068173f2030328180440580085903e234610ae09a00c17827000abd7c8930107e40601c0e80c85d07c2561fc2185b07eabc5e81901a504ae03d0940f01f0c30a29244e82e39e020099f43647e9571fb09606c110160021640181f05e09c002af5f224cb98180580d80580c0445919eafb29e90ce133a5ee4000b1995440703a040042624bd09c48e1c94ca66166294e31ee0f64e4922354142c84c0120409816103103437d3380557e2e4180ba0f82f4099f4032034a092507a0404a92b0fe73d9616b0fa06017006632768f0037118204258010b200c0f82f04e00157af91265cca601b08830c28a4939e1e82803900216401957252400068133e80589283d0202741706012a768f00370962300d881000abd7c8935c209c9481012a768131572000340b15c07a1281e24913a0b8e78080267d0138010b200c1d84b000abd7c8935c25340d81e06406c9587f000abd7c89329aaec378080107684a8601601580b9f90181941101611a0017c8930e8b84a684b2e409c2402307c1881292b0fe6c8fd2aa3f6175360304380801f809,
0x143c0283004f0ac07c008590067e40606502e234c80120840880b02f00024cb9071042254ed118262420d70001160100c8520d80501c1f400e1802785603e0bc008590067e40606502e234c80120840880b0001265c95e29603a7802785606e2304080700024d8214c036ab80380043e0685b81600a0480c8000ea01c0384900a001450122240a4028005320281a842036029360300c6084408000100140a8020684344f836016590f41c2478a091f86b48e27064a161662954023d0d44e43d8e44282c84c0120409816103103437d3380557e2102a0580be3402089003a234008590067e4060650267d0110166a8018380eb0504ac3f88209e1580503508406d36030000020a6821022594030840a81602f8d065a040b303d01ab900000835a0014c8950361340182f6a60084784f0ac5981e80d5c8000040005321d04980a0480280680005a06455019010001ca0143960640400070e028be83d06003400105010198420540987e41b2b901808822a681a01602fb2d11c0042c80303e0bc3417e00c059619cf05a0e82ea6c060020ed0e506a1082b04f042028002af01aac41b84c3f2031340d00b017d9688e0440042c80303e0bc340401d43300417e00c059619cf1000d42105609e084180631020015794c0140280c8b914e5cc6089410e470d294b22e2f95c80c0441144917c00207c308e001a5049283d08e038010db4380800a0c209a00c17ae800c1a00b88e06a6416185609e084038490840582c80055e0240400a03229cb98c112821c8e1a529645c5f0922f82102a0e707a2e46604003c4ac2e04c3f25f8031cf0c620004081060ae406016044115340d00b017d61b2d11c0d4210010b200c0f82f0d0158278210c23800681b000abd4b0142fe058928010b200c0f82f0d0050000ac1563642a9cb0326100b88e06a1082315c2820f40405609e084002af52c0b00d99c0cc2102a29c120ac41b83006cae4229cf,
0x110201c0e0030120141504f0260940017302a8701001802a0140014d00604c2780907e5f80301608400401825000535460182086bc1e9be0e4074020190a41b00a01003ec700f0009985cc09b1c2be0f42107203a020020520d80506008b0320400f81e09e0241fa1c04005402825026000a6a280061381e80d0561883701223e0883581d0d40601981b07c6c8fd01a3f601c2380e00436c6104d0060bd7400602207c0b88e00213c0483f4380800a80504ab9c0781e0483400b059000535141720265b82ba9123e0883581d0d40601981b5ce03c120d00b2d540984c03c0f8d91fa0347ecbf00602c108008215620dc19090538014038250005354b01509c0f40690f0540941a04702a0088685e2e20180b0330364f00f0591b82b86104d0060bc3001f000a58b92df44ebe40990826204c020520d8050d70001160640801f000a59ff97304273c038210001b81284a0240f012880102004000710427681080060a0707801c000bf407b0602403c0024904c924078005ee095968010005c4120e50020026c82135a0040040103e3e4008007f6074ac8010013440e158002001fc81b274004003f70303e00080099603c1a84203c0004a00121a1780e0740648701001800a4ac3f83e2206c8fd1fb2c213c2b0810340dc0085903e054010471b82b86104d0060bc108753b42540804e07a0340788d0267d00e9cf03601c0009303c36d7400608616c1f83e2206c8fd1fb2c213c2b0810340dc0b05902a008238dc15c3082680305e0843a9da12a0402703d01a03c468133e8074e781b00e00049a8c0308701003f1182040c00909e1580f12b0fe014000930de06c0d9da12a040fd80707c4402703d01a03c468133e8075169d803408c000935c32d010a1c0400fc460810300242785603c4ac3f9cf00e084028001265c80e90f2e0498d70001160100c8520d80502d83f4380800e91000a0f9169d80ea068fd8070367684a883,
0x288c05005004000000fd0600040b00000800c0046c00a6e01802600a0041200302c020001dc0044340100700080400a890040040022500a8701000000a0014b80219a0f41a0070560346080901c0086d81000c00146000114064028000160440b00091c01cf280701e044004890120d80480076e02c43809000ec00380b0180880b01200e00091009178024001270243580480024a01c3700002401c0a80096400422801022001d60093f20300082202c044002df00e1b4008110012100301700e000002d400223800806000fd00384f026002668060580d80580c0440592ca580080182601e02a4d41b8400ce2040381c00602412811000be4098c2026000fd8101ea0bc080110012440997100c058078100b20002501102207c000005c20401981b0000016c80f2fc0180b042002054128004520117380f03c054120d00005d00002b5d04b0b880602c2bc7b12201e08c242180b26b80004307c43caf83d0841c80e8080081483601418022c0c81003e534a701a3308701002126a0dc20067]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨3, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨1, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_125895__k9.Helpers

theorem PEqualNP.Outside.V_meta_125895__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350759642044978186 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350759642044978186 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125895__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_125895__k9.Helpers.lower_0⟩
