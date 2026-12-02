import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126158__k9

namespace GE

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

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

noncomputable def hb (r : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun acc => acc)
    (fun j ih acc => ih (Bool.rec acc (Nat.add acc (Nat.shiftLeft 1 j))
      (Nat.ble (Nat.shiftLeft 1 (Nat.add acc (Nat.shiftLeft 1 j))) r))) 16 0

noncomputable def xh (x R : ℕ) (k : ℕ → List ℕ) (done : List ℕ) (F : ℕ) : List ℕ :=
  Bool.rec (x :: hb R :: k (PEqualNP.Library.LRAT.setBit F (PEqualNP.Library.LRAT.neg (hb R)))) (x :: done)
    (Nat.beq R 0)

noncomputable def xp (toks : List ℕ) : PEqualNP.Library.LRAT.Trie → ℕ → Bool → ℕ → ℕ → List ℕ :=
  List.rec (motive := fun _ => PEqualNP.Library.LRAT.Trie → ℕ → Bool → ℕ → ℕ → List ℕ) (fun _ _ _ _ _ => [])
    (fun x _ ih db id mode C F =>
      Bool.rec
        (Bool.rec
          (Bool.rec (x :: ih db id false (PEqualNP.Library.LRAT.setBit C x) F) (x :: ih db id true C C)
            (Nat.beq x 0))
          (x :: ih db (Nat.succ x) false C F) (Nat.beq id 0))
        (Option.rec (motive := fun _ => List ℕ) (x :: ih db id true C F)
          (fun D => xh x (Nat.xor D (Nat.land D F)) (ih db id true C)
            (ih (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) F)
          (db.get x))
        mode) toks

def T1 : ℕ := 0xff0fff08ff0fff07

def g0 (x : Fin 6 → Bool) : Bool := T1.testBit (tableIndex x)

def g1 (x : Fin 5 → Bool) : Bool := (4092785649 : ℕ).testBit (tableIndex x)

def g2 (x : Fin 4 → Bool) : Bool := (12849 : ℕ).testBit (tableIndex x)

def g3 (x : Fin 3 → Bool) : Bool := (33 : ℕ).testBit (tableIndex x)

theorem e0 : (fun x : Fin 5 → Bool => g0 (insertBit ⟨0, by omega⟩ true x)) = g1 := by
  funext x
  revert x
  decide +kernel

theorem e1 : (fun x : Fin 4 → Bool => g1 (insertBit ⟨2, by omega⟩ false x)) = g2 := by
  funext x
  revert x
  decide +kernel

theorem e2 : (fun x : Fin 3 → Bool => g2 (insertBit ⟨2, by omega⟩ false x)) = g3 := by
  funext x
  revert x
  decide +kernel

def F0 : List (List ℕ) := PEqualNP.Library.LRAT.LinkN.enc2 3 5 (PEqualNP.Library.LRAT.LinkN.rowFun 3 g3) (List.range 8)

def kw0 : List ℕ := [
0x116f0002730000b91bb0f80000000003170000000001d900006011b0d300017918709f12915a0000000000000002fe27a00026e14c13c1730000001da1391380363240862da1270910e20002be2bd2390003262b830800005412308527c0e50e40a20000000000000001ce07b0f200006a04405d0001f719f19b1eb0cf01005a04703303f01501600b03505800100c014,
0x12ee3300000002c91ba16509710914311a1480990002c824b11507a0d81d409d02925a0001452270eb0e705507814403d11400027600019418d1e918c1e400031c0000000002f531d30700011f0000c71040f31e20a825d2240ee0b50b705008d11600000000000000000000033400031e17d1762061cf1062c60001a90c113e12b0b60a11050000c415202e1570a0124,
0x10000000002ec33200030200000000000000000000000010102a16d0d516c2cb00000015b0bc00000002600d14911106e2f907100600717f0001a52e302d00e17517202c1d02c515f15d00000021b2651e62561c62713141920000000003030000000000003130000000cd00004f15907f09e0241510460002ca0fa0690cb0760940f40271c9000000000000000000000,
0x118832020c2702ea0000be1500c31b62fc00004a2e013d0d42050002b62b52b40002bb0000000001020000000001fd0fc30b00000000000000015e2c40000002dd2dc00000025f23d2f80000000cc0431b40f924f24e00031931f0000000002f000000026800000000000000000000003a00011801c1df0682201a000025000000000008401a06203c13b1ab06b1a121f,
0x110b0002851e72881fb19e2c12c00000000000000000000000000000b81131c321d1312280000000560a91cd18a10d1c23180000000000000000000000000000da0001aa3352d02440000000b30ab1322260f10f02430000570ae0e10ea0481250e300026d2612192fd32300030a00031b0000000001e319114f0002f40000ad1661af17e000000000000000300000000,
0x10002532520000000001d60d21740700001a225b1a71981ee1ed00018f14b00000032e0000000000000003052f10000000000000000000000000520922541682f61db2af1ae00000002806105e1850c800008c1f22770000000000000000000000000000000001b91342750001c000000018900000003903414a3212170002331f127f00001b02f0c00881d30c505f051,
0x10301971b100016000008b0000001ca0111fe00000000025e17100026c2e52e70000000002e600022f22e22d00026a0000000000000000000000000000000001b212a0001dd0002120002df0002de0000001172001de31a24100027400022100000000030c0000000000000000000000000000000001401ff32b0002400000000000000000000000a42421c10001a8000,
0x10d61782bf3281860000000000000000002ff0000003221280002d71901ad0002601a415410f2951420f70d023b2131a30a50490d10c20742f70002d40b40230000000002372db2380000003273090000000000002ba00000002512213500012e15c2b700000014e0200f50fb1fc2c200000006700000000000000000000000000009515313f1be2c323c000251255096,
0x118b18e2183060000000000000000000000452bc00028708e0a71d80ec11d0db04d0ff0ba04208720a0f605c0000000000000003330000000001bf07d0002d10b21701c40001841c503b29321c0bf12617c1460c604107900004b0650dd1631fa0220aa00000000026413021a2fa00000000000000026731600000000008a27927e1e011910727826f3120c9066098141,
0x106c28f0001120890e60000000e90000001d50000000000ac0a32e41bc0000001e111c2661621670000000000000003153042f200001e12d0000fd09007319509304c20201f0000bd03e02b06311e1a60000000000000003310000002ed20105b0002251470801bd1e516b2c703829107207c0ca07e0ce08204e18000005307507717b06f0122220000000002480dc1e8,
0x12a10000000000000002a000000000000000029f00000000000000000029e00000000000000022929229429629800028929d00000000000028a28b28c2970001b30000001c70ed26b0000000002ef00000000000026900000013600000020b00000000016109b00012000000030e0b012c0000000002eb00000000030130d00000000008f000000209110182000000000,
0x100000000000000009c2071d21d116e24c1f92d62d50d70000000000001cc19c1f51212361f622c1ec1ea16922b01322a02123f2ae19a0de1000182801330fe01d08119328e19600500829c29b29a00000028d2a92a82a70000002900170040030001b80bb05900a00f00027b03201900204000027d0092992a30000000000000000000002a2000000000000000000000,
0x12141b52160000002b91cb2aa06d03712f0000000000000000000000000831c82301f02ad2ac2ab31118326331000000016426200000000000000030f0000002a62a50002a42fb0000000000000000000002d31f41992d22352b32101b020f20e2342582082571f32592322b22312b12b00000000000000000002030e02452cd2cc09a1771581ac1b720424610e2cf2ce,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015521500000000000000000000027200000000000000000019d0000000000000000000002e20002e10000000000000df03118113710c0a60d92470af2e90000000641561081d716a1ef00023e0e80ef10a0b113a0000002231f810323a0002e8,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f332d00000000000000000000000000000000000000000000000000000000000000014d25c00000000000000000000000000028400000000000000000000000000000021e000000000000000000325000000000000000000000000000000000000,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000028128200000000000000000000000000032c00021100000000000033600000000000000000000000000000028300000000000000000000000000000000000000000000000000000000000000032900000032a000000000000000000000000000000000000000000000,
0x120d2d924d2d800000000000000000000028632f1dc00000000000000000000000000000000000000000000000000024a17a249000]

noncomputable def kk0 : List ℕ := PEqualNP.Library.LRAT.unpack 12 kw0

def pw0 : List ℕ := [
0x122900700419528c0006574d82932a22890003292892a12890003272922a028900032429129f28900032329029e28900032128f29d28900031f28e22828900031d22829c28900031a28d29b28800025128c29a28800017928b29928800009728a2982880005202892972961962950082942930070312922910040ba29022819528f28e28d28c28b28a28928800067b288,
0x11eb0320051691ee06b0340ab1971ea2952941c629322902022a0120071e916800422b1eb19528b22828a28d28c2890006571950320061ee06b0340ab2a51ed1eb1680120200070041951c629329428b22828a28d28828900065724529508e0bb0340320ab2a42a31ec1eb1680120200070041951c629328e28a28b28d2882890006572432941ea22e22d22c22b1e922a,
0x122117722b03e2b22331f22b12b02af19522900021f07429305708f0cd2ae2320de02506b0391350821eb2911ea28822800022317728c0bc1c805703e0cd2312301f11f00de02506b08311f0822ad0dd0170070041eb2291952901ea28822800063322117722b1ea1c722f1ef2ac2ab2aa2a928c28819500024e1ea2a819500022b22a2a71950001532292a6195000073,
0x103f00123629401819b0005ea2981b50082961c91f519a00a1f42350010005ea28a1b32950462b52b42b30004481b829405707216a0450980de10008e0391350821eb2911ea28828e00017714728c06c0041f31990ce29422b06328c2930de08219522a1ea28800024c22817722b00406c0071980ff19500024c22822517429406c22b2340630821951ea28800024c228,
0x13700e02381030142bb1f71022390000640e02360020030df0006325ea2dc2d22982962942011fe1fc1fa04a2361c91cb1f600a2982972ba10104629629503f0012362940180005ea29829629428a2360132b92b82b70004472961b40dd0060042980132b61ca0840004452941b20db00600429700a1221ca12129619b0010005ea2982941b51b229623800a237120013,
0x104a00929a09900f0140ad0471240e204015109f12316e1f90210030160006322d32ae04b2990ac0592be16d1f809e05800060e2b62931d810302c02729823a0bd00b19c0cf0850350e10005ea2b028d28b0ff0dd02c02a29703216c16b0bb00516913608e06b28b28e2280002d62b22441760990092960141f72390001fe1fa12c12a12812405123900a2bd2bc238000,
0x11fc2c21fb0131701f519a03f01829d0010005ea29228e28b0db29f1701f601300a2c10e30a100036b29228b0e000800629e00a1cd0e30a115201f00029228e0e000929d00016f03a1050a00002d62d412504e04a29c01404f1040861250002390020030006322da2d41fe1fa12a12812404a29b2390ae10200004119d2c02bf1cc0df1fa0020030006322da298293201,
0x11eb1ea22828d0004a93f52ae22620212a0932350340af0a21a02c428a29028d00016f0981fc03409a13619f28a2910002941710940091fb04623c1fc1fd1fb0131701f519a00a2350e429e03f0010180005ea29228b0081f51fb1fc01304617012023519e03f0180005ea29228b0dd00823501323b17007a19e00a29f0e429e29d03f0010005ea29228e28b29f0462c3,
0x128a2281761500992a40571a50740831a411f0e80821eb29028d2881ea0004a73d61770742a30141ce2c50003af12c12a1281242a207300b0490481540900d00005ea2ae28b1041010df0262a11060d200b0151531381370090310003892b82b110402a0262a00151721381371a31a20002b32b110610402729e0110570e70e607b0360a31a10d11710e50ab0a20310d0,
0x102c0e800600506b0bb08e00200301623e13910a0b005010905e01a2a42291ea28b28e22828d2900002d328b0990752a429f0170751080003d63d228b14d2a517306c1a100415501217403202b2a423d0de02c0e800600506b0bb08e28b28e22828d0002d32280990752a41a11551740321071a617306c00400700801002c0e800600506b0bb08e28b28e22828d0002d3,
0x120200f0140e90471240e215609f12316e1f90210030160006322d328a05004b24320200f01424210404f10c1751a92430be12508604116f0b129c0000020030160006322da2d62d428f05004a24209900f01404f10c2430b22421a81040860410b10be12500029c10b2c92c82c703e2a52012002c61ff1fe2410e724023f1a708729915513a16b06d17403202b11f0de,
0x12b02af1041020282ac01513b0351ac0cf0002b22b01061041020292ab2a21232d004a1762cf0470030006322d72d31ff12a04d2aa0141ab2452ce2cd0030006321fb12a0502a916e01404a15720310d1240030006322d31fd12a05004d2a800f2022442cc2cb01600063220012b05020229f2ca1aa0201cf0003fa3f63f31712a71a715506d06b2280004cc1730992a6,
0x100b1270b31720e10002b22af0ff02a0282b000b10e0b31381260002b02af10302a0282af1370152ac00900060e2b02af1041020fe0282ac01517809e13b0351771ac0cf0002b62b22b02931060292ae09b05901513c0d32041260900e12d30b300905800060e2af02c0272ad0ce2d21f31982d123429322a1950001510742340b309000b01510e03500e00900060e388,
0x108612500007c2b32b129c2990a409b0592061d11d008505800200300400729f00813e0002da2d62d42d328e28b1052b42a220500300400700813e0003af28e12a1242b301404f13d1040861250002da2d428d12c12a12404d2b22022460df00063212b02d2b100b2ad0a40852ac2b02af2ae03b0d411017108810f0af00e00929028e22800060e3f329328b1730952ae,
0x11580bf1d209204b17a0570762b82491792482b729319522922a1eb0006323012f62dc2d32b82af28b1501290742b903e0540ea2290003ce2af28b15014a1481462b805709207409101a1eb0003012f62dc2d32290742b701409f16e0212b50030006322e02da2d42d312a1281240502b619d24729b0000022a90006322e02da2d412a12812405004a2b50140b404f104,
0x117b1120b20892af05f01512815906505520929900000f0860991761570b400e0090020160190af2bb00c0880a31112a92b10041ea29122829000060e2f62d329328b17512910409505002d0282ba03723424a0002f82d41512bb03e0981d309c0280a505a0372b90a311113f2082291ea28e2280006323012f62dc2d32b82af28c28b15012909502d2ba20703e0ce1ad,
0x10002f62d328e28b1750950282ba29e17c0c02a203a07c2b60090032bc00200400060e2e02da2d62d42d31281040272bd2020df2b60006322e02da2d42d31281240502b62b62ba07c2b32b129f0420ec2b40190af2bc02910f00c08800200400700813e22828e2902890002f62d328e28b17509502d0282ba02129c1230002d62d42d312504e2bc12920a2ba01b13d0eb,
0x12d60d615917205800060e2b72b31dc0ff02c0292c00d30590c10d60e10152be0ac1ae06509e0d517705520929900f0000990860401761571ab0b402d00905800201600400060e2da2d329328b1291040292bf0592d52d405800060e1dc1da10102c2be0000860400b402d2bd2992ad00b2ba00e00200400729f00813e0420ec2b40190af02910f00c08822828e290289,
0x11da0fe02c24b05924b1f805800060e1dc1da1031f805916d24b1f80152c12c00490730ed17c2460c30c02a204004c03a07c2b62bf2ba2bc2b404201902900c00d0322ae29f0ec17e15a10f1a00af08206b0881d51d400905800200300400700813e28b28d1ea28822829028e2890004ca28e28b1700952460c21412be13700060e2b11dc10102c0292c105917d20b140,
0x10a311113f2082291ea28e2280002f62ae28e1500950752c30ad04a00f1761571ab1560000992b60020162990006322e02da2d42d32ae28a1240502c20000862b40b42991a22bd2ad2bc00200400700813e0003882e02da2d62d42d329328e10402c0272ba0c02a220503a07c00300400700813e0002d62d42b028e1240512b40591d11d00151f82be00905800060e1dc,
0x11710982940132da2372380012940180080002980080062370152d91260900e100038728a1062c61cb0461c919b1f60182950005ea28a0df1f601315b0661ca0840a10002942931b20db0062c512920a2b701b1ea2910002f62dc2d32291750950742b70ce20f1af20e20d03e2d820c24c2d729322a19522900063222815012b0742c403e0e614209809c02817f05a037,
0x129928a2481712c70321a41d61690e82c71ed1971d524e28b28d1ea0004012f72bc17417016a24e0340a21ee15c28a28d00024216b0941ee03e11407714303c11307d0112290004a92f82f72b128a15006f2c90462dc2db00043d1b81b22c824f09a03203424e0ec0821fc29128b28a2891ea2880004012bc17417016a0982c70340ec0a224d1cf28a28928d00029928a,
0x10232290003d83d128a15014e0082cd2c500a0c60431d71b00b701300f08a0990b612a0141150b50a00f00ef05b0c51450030160011f62c82950180080102a90006322dc2db2d52b928a12a05004b0082cc03e0ee1090b01390a50572c907b0c405e05010a03801a06c2ca2291eb0006322f82f72d52d32b128a24c17402d2cb04d2341440002f72d31512ca294107000,
0x11801110a30372cd0a51c929128a2281ea0003d828a17315007502d1ca19e00a1c91ca0012951f600801000028a0091c900a08404315b1b001308a1d91d801513710e1100e50341110a30372cd0011f60090072c82950180080101800a50d205f22828a1ea0003d839028a17315007502d0082ce00a08404315b1b001308a07e1d303e0280011f62c8295018008010045,
0x10a51ca0e315d1010461201c92950180080102111b112c29028e1ea22928b22829128d28a2880003d82b828a1500dd09807502d2cf0eb29b0470e211221005601917903612b01a0bf11605001e0b002600400d0a201b09a2901ea29128d00060e2d42b82af24a17517215014e14912a0930752cf0131b008a2c82950180080101c900036428d28a2ce06709a0890342ce,
0x125012d14207e0101c915d1010003d83d328a1b714d2501dc1170630320bb0de1071d616913508e2dd28b29128e0004d52482461720990752d029b2bc01902912b18111613f0eb0470e201e05a1121db0560931420360662500bf0510130c41da12d0ee07e03e2cf01b00c00d03215e15c0e509a0a20342941fc0820022372b10040482c60090070450231110a30372cd,
0x12d62d428a17517215014909307502d2d21832a229b0470e221005601917903612b01a0bf11605001e0b002603e25005a13f16c1810032b10040482c600900704502304612029501800800d00c0e518203215e2c72370101fc15c0a20341110822d02522ce0432510a30372cd0a51c91b112c1ca2901ea22928e28828b28d22828a0003f73d828a1500dd07502d2d1013,
0x115c0e509a0a22cf0341fc0822c72d02522ce1010461200e30430182950022372b10040482c60090070080100450231b112c2511110a30372cd0a51c91ca2901ea22928828b22829128d28a0003d828a1500dd07502d25124329b07c0470e22a205601917903612b01a0bf11605001e0b00260032b10482c60090a51822bc00d0a20020040070080102901ea28d288000,
0x10f105c0341fc08200a2d00bf2511ca0482b10012951f62c60090020030040070080c42c72de07e1b112c2370101970d71ee1110a30372cd1af1c91980ee1ec1d517f07728e1ea29028828b22828d28a1950003d828a14d07502d25112b01911629b04701e2a92431db05609307c0360662b30512530131081da12d2500ee07e03e2d22bc0292d101b18200c00d03215e,
0x10a215517128a28d0002ae24a1730942d20462e12e000a19c0591d90d603524b0010182951f605800700801000028c28a1dc1da02c0272d100b0c10b300e2c60090070080102520002af28a02c2cf0592df13c0d320405800700801000045f28a25224329b2392bc0291810470e213f1db05601905a03601a12b14218200c00d11625403201e01315e09315f0e50a22c5,
0x10170ee0ab0d104d05428b28928a28d1ea00060e2b628b14d0751db07c2a22b61db03620c2bc06000d04201902900c1820322e21aa1a015a17e1d40ec0af10f0880020030041af1980c70d128828b28d28929028e2281ea19500060e2f629322622517214d0951db2ae1d403411f13a0ab28d28a29000060e4ca2b629328b1732ae01512815900038f1061041022d3034,
0x11951eb0002fe2f72db2b729328b14d2ae24b09b0c20c815929e21218500900060e2b72b32b102722e0140f20a70a60001832a20020030006322dc2d712a12812405022d1dd0610631ff0322010de11f00600506b0bb08e1ea28b28e2282900003d717217009907522c2e61b30630320de1071d61691b20341ee1db2ae18422c22d22e2e52e42e325523703f0c71f50d8,
0x160e2b72ae29328b1dd1da0fe0262d603e03c11301105703d0272480750680f32d40d10ab0340631dd1161680af0612342291eb1ea28d28a2900004d23fb2b72931751290742d503e17924822900063222815014e14c14a1292480ce02705d0c705e05006206e05702a29322a1eb0003d72fe2f72db2b72930742d40ce02705d06225705702a04d0750542072561f222a,
0x120904100048b3b32da05004e2092020df00063212b0502d803e02604e02304501e01d2ae2ca2d51161290d100d12b1600ab0a20340af0192291ea29029128d28a0002db2b92b729328b1751290982d501509e1b40c80002b71d81061040fe02d2d70150902e70481f824b2d600900060e2b72ae29328b1da0fe0262d60151782130c81b400b07317d0490ac00e009000,
0x10b32140e100e0070005ea2af28f1040ff0df0282de05909b2e82061d11d005800060e1050092dd1862d32af0650c12cf2c62520002b62b02af29228a10602a2dc0340af06301928a2900002db24c1750922db0ce05002705d0c708b05203d05701129322a1eb0003ce2fe2f72db2b72930742da03e0260230450ea01e01d04d2290003012fe2f72af15014c0752d9000,
0x12b81090b013904d05710a07b1f008b01a0380602ca1eb0002f82f72da2d52d32af28b22906e2e103e09d15814303c11304b0112290003012f72b829415006f2e003409a08806718011028a2912280002b82b117302d2df2d70651b500b0bd0b31540900152d300e0090070005ea2af28d1041020fe0df0282af2ac2af00e00060e2b02af1040fe0282ac2152e900b187,
0x10a32111290d115c0e516009a0ab0a20340820020032b10042df0060051fb08828e1ea1eb28b22829128d28a28800060e3f52b82b62b32b12af29428d09802d0092e32390ae1020001fe1fc1fa12c12a0510092e42580ce03e18814714607f29319522a2290002fa22822622415014e14c1460740712e303e0280230450370a501d0d82290003012f815007502d0092e2,
0x128b0004013fb2d229228b2482291dc17217016e16c16a14c12806f04b2e62ed2ec03e0570930ca0260742a301a2eb28c22b1c703224e23402c2a40e82ea1b20bb08e2291eb28828b28e28928f28d0002d32bc2b629228b17217016e16c0992e518102913f0b12e30000382e40eb1240e210c1120d90560a80361492160d711425907b0c90572e22e02ca01b00d148032,
0x10b312600e09e2af2de02f06900a0a101f07a09429f0012dd1f50070080f425a0d11eb1ea22828e29129028b2890004833f52f62af29228b15014c1460740282e60a022d0c516c1171480006323fc3f73f517512a12805004b2e81c706c03228828b00063222817417217016e16c16a1502e70cb16103214a06118a0f51fa18912e1d202e0222380012dd1f50070080f4,
0x11262af00e2ac2de2dd02405302f06900a0a101f07a09429f0011f50070080f41eb29028b28e2282910004833f52f62af29228b1501460740282e60bc0600260f52b802318907607212e0572e604913c2131b203908303211f1d202e2e72e802d1620000640022e41240e20470031352b10bb08e0042e52e312714b1fb0880240530050062df08905f2ac0a90b80c800b,
0x11b20bb08e2e52e312714b1fb0880240530050062df08905f2ac0a90b80c800b0b312600e09e2af2de02f06900a0a101f07a09429f0012dd1f50070080f428b22828e2892910004833f52af29228b0280e20571a50760930542e60830322e802d1620000642e50a90b80022e41240e20470031352b10040060051fb0880bb08e2df11f2e308905f12714b0c809e00b0b3,
0x12af10610402d0292041b600f07820324509f0142e525b14c0a90c82b100b0b30b809e1262af2de00600500e2dd00301602f0691fb02405300a0a101f07a09429f0010881f51740e82df0040070080f428d2280003f52af29228b20220009902824500f1761571ab0160006322022001292df2e62340de28c24e0322e802d1620000642e40471240e20020032b1004135,
0x116009a0ab1630340881ea22829128d28828a0006323f52dc2da2d52d328b1730982de03201b15c09a0a203408221300600508828b29128d28a2881ea2280006323f52de2dc2d328b1721700512af0572f10742f001a2e72ef1a42340320bb2a40302ee08e0e80060051eb28b29228e28d0006323f52de2d328b1721700990512130152131b421513c0d32040c10a4000,
0x10ab0340e802b2af24408807809f03a0b50440f20da2171b61b725c04f2f42291eb1ea22829128d28a0003f528b1ff1272440592f30490c21b511807314100b2a022e1de13a16b17418013511f08e0e82de2f20b205800e06d0120f024407809f03a0b50440f20da1b61b725c04f29129028e28d0003f528b1ff1731272440920912e106c2ca0a31dc12901b0d12d20e5,
0x100028e28c28b0e00de00817000a07a05c23b15f00028e28c0e00de00523b00a0430f10e402f15214d00029328e28c0e00092e324b1ae0350490480d50cf0732f600060e2b62b02ae28b0292de03e0ee0e71090b013922900022622422222021e15007525c0e703e0871090b01390ee2e10572f509207b05e05010a09103801a06c2ca0a31dc12901b19f0d10e516009a,
0x103224f17e0821fc06b28b2281ea2880003fd3f428b1741721cb04625e2f719e1cb19b0010180005ea28c28b00819e00a19e05c1fd15f01325d19600043a28c28b0e00de00819e15f05c01300a25d12023c19600119b0005ea28c28b1b50081cb0461cb19b1f40180005ea0df00819b0461cb19b1f41702e329f0010180005ea28e28c28b17000a19e19a17001323b196,
0x129328b04a00923c2b618b0b40db0860000020006322e02da2d42d329305004a23b2b610503a02d1ce0b509f0006322e02da2d42d328b1272331b80ce14620f05723320d20e1af22a1951eb0002fa2d714f07406e1f42a702b03215a0af10f03409a1cb17e0821fc06b28b29028e28a2912281ea2880003f428b1741721cb00a05308407a02409419e17000119f0202f8,
0x10006324833f53d328b17417012a1280750501ee23f16b15508e28e0004ce1730991ee0de0822881ea0001770750de2fa08e1ee0bb28828e00016b0940bb1ee0320880050061cb1ec1ef26226125a28b22828800028b2491701ec2602be20b2f901514b25f1721a300900060e2bd2b329810402c02724f0141150c00a00ae04c03a23b2330030006322e02da2d42d32b0,
0x10d424a2b02ac00e01206b11028a29128e2280003f42af1731040281d10592061d11d005800060e1dc1051d000b0890b30d20e10002b92af0ff02a02824a0592182fc2fb2630f60002bc2b01de1dc02923f0c50a000022d0641b90cc24a1442b802803701d04d0a31290d12d20e51600ab1630341ee0320bb0880050060de0981191fe2000021ea22829128d28828a28b,
0x101211016306b2892882280003f41dc1732061ba01521916d00b25d21825a2060f803b3010ec0af3002d21d100e00916306b1d001228929028f2882280003f41dc1730282062d31260650480002b62ae10610402d25d2d30651f824b0091d000060e2b61dc1da0fe25a0592182ff2192fe0d600b0480f72fd0e100e05800060e2bc2b42ae1dc0ff02820603409a10f067,
0x13cf2b72931502da03e03c1130680f32ae2da2d42342290002fe2f72db2b729328b0742b000018d0dc18c02d22d2182d81b910b0cc14421a0f92d901d0d81bb01e05a04d00200400060e3043012fe2fa2f72af29828b10307500923f06400005605b14c08c0022d800400060e2db2d22af1251030502180900c12d201513c0ec16d24b0f810e03523f0cf2061d0009058,
0x12b022a2291eb00060e3cf3043023012fe2fa2f72bd2bb2b72b32af29829429328b1040740290092e500f10c0d90410b12a800029a0212e404f2e32a92d80020030160006322e02da2d62d32b32982931280500092e501412316e0003ab12c12a1281262e40c50b50002b601408608c1150020032d80006323b32e02da2d31280502e303e06807511303c1432290003d6,
0x118116009a0ab30802401f0343070840a110f00a0d406918f07a02f02218709419e1702cf00906b2380010800bd0f603509b10e0cf1100122061eb1ea28929229028e29128d28a2280003f42af17302923f01408c0c31ce30604c04007c3052e530418e1b82bf3032651bc02e3022641640ce03e05d1da09d05e05006209204b06e05702a2da14303c113003004293234,
0x10003f428a1732190150b81ba0f72190f809b00b0ec0482d200e16306b23f2c600901226c2371c903f0802062892882280003f42ae28a17321926c2632370f81c90ec0492d207323f16306b03f0802062892882280003f417302923f2b81910f314711b02a07f0570112e523423f26b26a0f812f2690b811626801512b26711a03b2661df0d513f1290670d13091900ac,
0x128d28b1b80e00de00800619a19a00a1fd04325e1b00462c80fb30a0fa01306600036a29328d28b1b80e00de00800619a0a408509b1d101220623f2190003f42af1731d104615d0fb1bd0fa26d2dc12703b0d40af10f03409a0670891d815b0840a10f100a01304308a2ce1d910e2cf1d12192c81f62951c900e00901206b11003f00101808020623f29028e28a291228,
0x117217016e16c16a03203e22900015014e14c14a14814603e03428a0000980940920340571eb00007407006e0572ba03818e02702e1f40ce03e0c708705e1910f314718807b1e003d05211b02a07f14605705401129323422a2291eb0003ce3883042fe2fa2f82f72ae29328e28b10407402c02719e19a19e19b1f503f0010180005ea28b00819a00a0e30a119a000293,
0x13f20930a226b1ea0004d83052292691ea0004d63031ff1b11ea0004d43011b11291ea0004d53001291161ea0004d22ff1161ff1ea0004d32fe1fe30b1ea0004d02fd1fd13f1ea0004ce2fb13f1fe1ea0004cf2fa1eb0a31ea0004cc2f90a32411ea0004cd2f81d51d51ea0004ca2f71b00d11ea0004cb2f60d10ce22a00022822622422222021e0ce03228b000176174,
0x10004d309522a0af2900003fb0950af12b2900004d33fb09312b30c28f0004d13f909322808e28e0003f609908e20828e0004cf09520810f28e0003f709510f18128e0004cf3f709318106b2280003f409906b1112280004cd0951110882280003f50950880e52280004cd3f50930e50e828d0003f30990e81d428d0004ca3f20951d40ab28d0004ca0930ab0a228d000,
0x119500022114d2561f219500021f14d1f225819500022314b07425823119500022114b2312301950002211490742301b22890004000991b21c62890004d90951c60ec2890004010950ec26a2890004d940109325e2682920004d73ff0932411352910003fd09913520a2910004d43fc09520a1602910004d409316009a2910003fc09309a11f2900003fa09911f30d290,
0x11ef31028800024d17509826818228800024b17518226228800024917526230f28800024717526316328800024b17309816326128800024917326130e2880002451711f31f319500022715119519819500022515119820f19500022714f07420f1af19500022514f1af20e19500022314f20e20d19500022114f20d25719500022514d07425720719500022314d207256,
0x103c11319e2342930030006323883043012fe2fa2f82f72b62b02ae29829328e28d28b10407402c02700919e04a0ad12300f2b22aa2a80002a92d80020030162990006322da2d72d42d32ae28d2000502692b20002d82b42bc0020030006322da2d62d42d32b028e28d04a1ea0821ea2880001770980821c728800024d1771c722f28800024b17722f1ef288000249177,
0x11100d11d41710a31110d410f13f20811622a2291c602223800129800b00e23f25d2dd0090d304903b0af2d21d116306b0120e414d19a2190802060003f429328d17319e0000dc18302d2b322d0022d80006322dc2d72d228e28b12405026a0140f20ed1151050440ae04c1be2691ea29a29909103802702e0ce08707d06209206e05702a2570d707520725603e0e6143,
0x10006323012fa2f72d72b829424c17407426b00f0aa13021b08d2bb0cc03e02609611909801d01e1db05a01600400060e3ac3012fe2fa2f82b62b22b028b2001fc1fa07504d23a00f0a81300e00b908d0640000c510d08c0a026a2a92d80f92bb1b910b0cc14403e02609611909801d01e1db05a04d19e12920a06731111a09401507a03500a23a05c0bd095002016004,
0x13f63043012fe2fa2f82f72d72d22b82b62b22b029829428b24c23a00018d0dc18c02d22d23a2d80020040cc03e0960981db02601e11905a01d00060e3012fe2fa2f82e12d72d22b62b22b029828b07505023a0e023a0640000c510d0a00022bb03e0960981db02601e11905a2a92d800400060e3012fe2fa2f82d22b62b22b028b12507505023a1461b805706c2e0234,
0x12fe2fa2f82d32b029328f28b15007406e04a00926b02e0ce05220f0e603e08b1910f31081471bf18803d11b02a07f1460572e023429326b23a06f0d100060e4cb3f63043012fe2fa2f82d22b82b62b22b02ae29829428f28b23a03e0261b909611909801e1db05a00060e2fe2fa2d62b62b228b07526b10b23a21a03e0260961190981bb01e1db05a26b02900400060e,
0x115007526b03e02609611909801e1db05a26b2e02992ca23a12920a06726e19002408400a04302f17019e0e414d0041100d11d41710a31110d410f13f20811622a2291c602223800100b25d2dd19a21908020603b0af2d21d116306b00900e01223f0003f429317319e23c03802718e0ce20f03e08b1910f31081471bf18807b1e003d11b02a07f146057293000632304,
0x12bd03802718e0ce1f420f03e08b1910f31081471bf18807b1e003d11b02a07f14605729326b2e02992ca23a12920a06726e19002405300a0e30a101f29f19e00b25d0222dd19a22911603b13f0d40a30d11c622a0af20810f1111d42d21711d121923f23800108020616311006b00e0090040120003f417311003e02609611909801e1db05a00060e2fe2fa2b62b228b,
0x12f71470742060d30590c10d60e125a0581ae0d500060e2b62af1dc02c0291ae0d605925a26f1ae18f0d500b19e0801921d100e00905800060e2b62b228b0261d129f0ac1870590d601513b26f09e1ae1ac18f1770d500b19e2dd19a00e00905800060e5ea2b62b228b0261d12d314b0651270002b62b210610402d19e1532ad1a201206d1100002af1730271710ae242,
0x12d823a2bc18e1b80380912651bc07d0920570ce07f26411420f1641af20e20d00200300401206d1102930003043012fa2f82d32bd2b32af29428f17314f07400916e00f19d0d91a92470b12a80162a92d80006322e02d62d32b328f05004d23f2a20c30ae04007c0002d62d32af12c12405100923a05702a0110f31430002fe2f714b0742190570c90112591130002f8,
0x109e1770d500b00e00923406709a1291601d11712d21630122060a30e52470d10ab03411f13a0881100002fa2b628b17314a07402c25905707f01114703c0002fa2f714907424706e02e0570ce07f16e20f1641af20e20d2930003043012fa2f82f72bd2b32af29428f17314f07400916e05704b0c909d0d70003012f829428d14d07423f01410309f16e11c02100023f,
0x111a12f1df0f819025e02422905311b00a0570e30a101101f19a00127014309b0ac08009e2591ae1770d513f00b18125d0d41d11710670d109a0ab2d203416311f13a00e0090120881100002b628b17307425905f2d30850890650a40002b92b62af28b10602d25d22925e16e0f812f0f703e01509b23f11a1df19002402f05306900a0e30a101f29f19a0010ac0801ae,
0x12d42d32af28d12800926503e0d71140003d02b128d15014a1481462110152c11d000901206d1100d205f0003901dc17302c0291d524b14e0d204911810607300b22e1de16b17418013508e0e800e01206d1100002b728b1730991740720571b10812111d51de2a615513503426402309c0881100003fb17314b0741552191160d112b0ab0003fb14b0930742640150f7,
0x100300401206d2932341552d21631291602060a30e52b011612b03b0d10ab03417425908811000029829328d28b17314810407402900926f05500f0412aa29a00002110d12326c2a92d80020160006322da2d72d42d32b729829328d12805000926e1830002a22b20020032d80006322da2d72d428d12812405026c2e409f0210002b22d823a2bc0020030006322da2d6,
0x12291ff11b31405701131331203c0090120d10ab0001731491041000930740291ff18113f0d42471ac26f14f16514114013b1370222382d301519a00109b0801d505f0d200906d0d10ab03400b00e0121712d216317425908811000039028b17307402c2880140f21151050c304404c1be04026e26503807d2112bf09102e0ce05d0c705e05006209206e05702a2da2b8,
0x116317425908811011a28800028b1dd17307402c16e22916e25e03e0f809d13f12f0241810f70840d401504b00a18f13805704318714102a02f17014f2da26f0e414d00906d12916011612b02219a2380010802b81ff09b11a28800b00e01217115503b2060a30e50d10ab0342342d216317425908811000029328b1dd17307402c2410150f731612f3150f826725e241,
0x124100a0e30a100036b0e00de0a105913c0d30c10d60e11ff16e11a28800b00e0580121712d216317425908811000028b17307402c16e16d24b0150091d000060e1dc1000fe02c1ff22916e25e03e0f823f13f12f02402f1810b80530690d42d300a18f1400e30a118716501f29f2411ff19a00109b08000923415503b1291602060a30e50d10ab03400b00e0121712d2,
0x11100005ea28b1730db0741da0552092df0b412e26724109102e0ce05d1da09d05e05006209204b06e05702a26100200401229302223800102408407009505c1100005ea3d73012fe2f72da2b72931dc1731040db0740091da0eb29a21c0006322dd2da29829429320100926729a12e0210ae0402610040120222380010005ea2da2d32932241dc17317014c104051009,
0x12b720012a1280502030552092df0990ae0b40020006322da2b72931290092410552092df0b412e26724109102e0ce05d0c708b0fc05203d0572301500112b80752da1da07002409508405c2610020042932341551291602060a30e50222382b001f0a11540490d32d701505f08906709a03515306d0090120850a416e2d216300119a11612b03b0d10ab034174259088,
0x10b511510503a04c1be26e2650032410006322da2d42d32b72af29829328d12a0092892da05202a05706e2340004a62fe2f72b72930742882da05202a05709202e09102111c00004110c00f10d1e101421d0020162342a92e404f20300300400060e3012fe2f72da2b729322920220012a12810107405026f00f20305510c01420908c1150020030162a90006323b32da,
0x103b2b100401505f08906709a0340490d32d70850a42d216317408825903515306d11000901216e0005ea28b1730741da03c21101107d2e103828902e2341552060a30e52b10040222382b002f04300a1da28801f0a11540490d32d701505f08906709a03515306d0090120850a416e2d216300119a11612b03b0d10ab0341740881102590005ea28b22917307428a014,
0x128b17307416e0000210412e405504f26f20300200300402e28800060e3012fe2f72da2b729322920012a12810107405026f03c21101107d2e10380002f82f72da2d52d32b12af28d28b22915014a14628b01105703c07b03e14920f2342060002f82f72b122714c14a07428a2891c006f06c28a02f04300a1da0612b001f0a102223815419a0012340e50d10ab11612b,
0x105004e25900f1c11300560b908d06400005b0020162a92d80006323b22dc2db2d22af2000501da01408c1150003b312c12a1281261960140b508c11503a04c26f28b02e0ce28a05e0502882b00f41960ff0170fd01c0081da01505f0350850891530a42b116e2061160a31290670d112b0e516009a0ab2d203416317415503b25923429300900300401208806d110000,
0x100201600401208811016e0002f728b1730d400018d0dc18c02d0002e12d229828b12905004e28e1620000560dc2df09902d19626f2592d80f92bb10b0cc1442d901e01d1160a312912b0e51602d203416317403b00200300401208811005404d16e0002f72b728b17328d0640e00001da05b0020006323b22dc2db2d22af28b05026f0a60000c50f20b50002dc2d5127,
0x10100d40001730990f813a17411f0340ab0d10d408811000028b1730d408d13000000f0c50560e010d0a01ee22d28e21a1bb22925e0f812f0f701511a1df1901fb0240220532380a11b92a92d800d00101f1f505a2bb10b0cc14409b08009e0ac13f2b81ae1770d518102802304500b0d403701d25d1d10a31290671710e516009a0a22d203416311f13a28d04d00e009,
0x10d40d10ab0340f80881100002fe29317314d07416b08d0001c22cc12e2bb0cc1980f91ca25101e01d0020082c72371c901026106709a1291600a30e50342b12cf2d21630f80881100d40040120002fe2951dc17312810407505013a04300a2ce2c514f1651411402a02d309b1e205f1d511810600b22e1de13a16b18013511f08e00e00901206d11019b1c9001295008,
0x104a1f902e0e90ce12e28a16b0c405e05028815529313a00200406d2c72372610d10ab0a30e511612b03b0ac17d2d71780c824a0c12522c606709a03400e0090122cf2d21630f808811012d1010460fb0fa2950180130660a119b0010081c90100d416e0002b729317312805013a2e409f0032b12cf2d21630f80881100d40040120003ab17312816e05701102a077075,
0x116b0c428812e2d92c723726112916011612b03b2ca07816e0d10ab17113a15f05c00a2710460fb0fa29501801505f0890ac17d2d71780c824a0c12522c606709a03400e0090122cf2d21630f80881100130660a119b0010081c90100d40002b729317314c12813a2391020f01c13171311cc0032b12cf2d21630f80881100d400401200029328d201173128051171000,
0x10000440860910270fc03d05704b0020040121291600340f80881100003d83b53b32fe22917307404a1740002cc0a62bb10b0cc0f92d901e01d0021c90d10ab06709a1291600a30e50342b12cf2d21630f80881100d40040120003b52fe17314c07517101d16b07e1291600340f808811012d1010460fb0fa2950180130660a119b0010081c90100d40002fe29317314d,
0x114c12907416b0440000910860922d40570680c903e21115017402102e0ce0c405e05028a2882061552342931710c61560b413a16b15f05c00a12d2711010460ac0fb17d0fa0152d701317806600200406d0182950a119b1c90010080100d10ab1291600a30e524a0c12522c600900e01205f08906709a0c82cf2d21630d411612b03b0340f80881100002b729317313a,
0x113a0002b717314c12916b0550412df00009904c02102702e06206e05702a0ce0681af20e20d16b28a15529300200401206d0d10ab0a30e511612b03b0340f80881101560d40b613a0002b717314c12907416b0550412df00009902104c02e02705203d05701103c03e24800200401211612b1560d40b613a23415503b2060d10ab0a30e50340f80881100002b717314e,
0x111612b03b0770d40d10ab0340f808811016e16b0002b717314d0501740550412df00009902103a02e03802712a0ce0d705d05207b0c903d25705701e0110930772072561f216b1560020040120d40d10ab0a30e511612b03b0340f808811013a0002b717312916b0991da10b0cc1440f92d901e01d04d16b0040122d21630d10ab12916011612b03b0340f80881100b6,
0x11630f80881100d400401203b07816e16b0002da2b71730511770b519603a04c1740380270ce05d07b03d25705701e0110930772072561f20030d10ab0a30e52b12cf2d21630d400401211612b03b0340f808811013a16b0002b717314d17400f0e905510c2a804a0410002a90020162b12cf2d216300401202702102e0ce05d03d2071f225625705205701101e09313a,
0x10f80881101740002db2b717307406d06205702702a0ce0681af20e20d03e18017728a2061552932d92ca07806d2d21630d10ab1291600a30e511612b03b0340f808811016e16b1740002b71730511770ce0c402708b05203d05701123003c0d40d10ab0340f80881102930002fe2db2261731490741802cb1c003a0b519604c06100306d0d10ab0a30e50342b12cf2d2,
0x12d901e2d21630d10ab12916011612b03b0340f808811017406d0002b717307513a1890b91da0001962cc0f22bb0cc1441712d901d04d06d0020031c90d10ab06709a1291600a30e52b12cf2d21630d400401211612b03b0340f808811013a16b1741770002db2b717306d06205702702a0ce0681af20e20d03e18028a20615523429306d0d10ab0a30e511612b03b034,
0x11862d306503b05f0890672cf09a2d20341630f80a129501800119b0081c90100d408811000901200017301203e03c06805202a05706e02e06c06f14420615523413a06106d17411612b03b0040120d10ab0a30e50340f80881100002b717303b00f0e905510c2a804a04100002100201616e16b2a91772b12cf2d21630f80881100d400401206d0002d32b71731440f9,
0x12af0270d415d1bd0460f10fb00a0fa0430132ce06626d1d90a129501800119e12710e19b0082dc2cf1c90100090310970002b62b22b02af28a06d1aa0322dc15a1cb17e10f08803403b0090310971a008211f0120003fa2b62b02af1740670a105301f02419a0011aa19f1cf02003215e15c09a0a21a008211f0120003fa17409303b04610112012d00a0132c50661d8,
0x12da28b17016a0f80690a102f01f19a0010bd0ac0801ae0d50f600b2cf0670d40310970002fe2f72da2d22b62b02af14f07106731824e03208306121e0670bb20813f07f0a91642722c706d1a623703f0852dd1922d313806510e0a40090310971b00120002fe2f72da2d22b62b02af14f07102d0670a200d03406711f0003fa2d22b62b02af0940670a40b32ad00060e,
0x108803f0200120001741710951690880bb17e00016b0bb0820321551441971b00120002f717417016c16a16311010f21e15a0002d216d15c0321a41690e81ed1441971b00120002f717417016a0991551d61fc00024616f1440340e80e502b1cb0f80bb1110610120004cd3fb2fe2da28b13a00d03b0a203411f0003fa2d20941100051cb03208306121e0120003fb2fe,
0x10003d72fe2b622215014c06e13a1a602b1070e803406716916315c1b00bb0002f72da2d22b622917414c06710905703e0f902a0ca0261c80670a307013a1cb1cf1160a212b08b06006e02e11016916315c0120bb0002f72da2d22b622917414c0930670e606703e21103c0c905220605723401e0f306e0004a63d62fe2f82f72da2d22b628d14c0672371c924d1cb0ec,
0x10002f72da2d22b62290670ee0570c702a09313a06006e02e0002fe2f72da2d222914d13a0f806a11020813f07f2a507705205707501e06e0bb0004a63d62fe2f72da2d214d13a0d41d106d1140e616403e07f0c905224720605701e0f313a2bb11613f0a300c22a20811108811006106703109708b06006e02e0002f72da2d22b622914c06710905703e02a0ca0261c8,
0x10340f80af0bb0003fb2fe2da28b0920090f80570761db05416b06111022a11d11603109715c0600670002ff2da2d22b622914d16e03907203207e21f12d1010460fb0fa0130660930bc0570a117f1f62950771c903f00101801711d13500506b03422a1160ab0d10120bb0004ae2ff2f628a17416c14d16b1a602b1070e816303406112b11022a11613a0671b015c0bb,
0x10ab0120bb0004ca2fe2da2d214427310706a0320340830610af1442201fe0120bb0003fb2fe2da16c09216e27310706a0320340830610af1712371c90f81442201fe16e03f01715c0ab0d10670120bb0002da2d22b622914d0f800d0321d429408211011f15c0120bb0004ca3fa2d229928a16e17100d1cb1d40881100f819a0ab0120005ea4ca2fe2da2d228b0f8136,
0x10970002fe2fa2f82b615007517114411606f3190002da2d224d15c23d2340002281510f800a0432c52ce1f629500103f21f07002b06a02003216e00513506b0e806103411022a1161440f80ab0d106706015c0120bb0002da2d22b622906703e0ca0260230bc0720572340390de28c11d0004ae3fc2ff2b617714c16e0322a700d1d410f08211011f16e1442201fe15c,
0x10170310972291c629317111622a13f2080a31110f80002f72b622814d0951802d313806510e0090310970002b62b010402d17e2a507f02a13f20811622a00028b14d09507117711b0572550112370771c903f0170003042f728a14d07417404615d0fb1bd0fa0f101300a08a0430a12c82ce1f629501800103f1420931d30d81db01703e0ca1c809c02805a01e037031,
0x12b00091900690a102f01f0010bd2bf01c1ae0f62b600b23a0d40030ba2bc0670fe1c917e2dd0310970002e02da2d62d42b62b02af0091900ce20f1af20e20d03e1802472062192931710d111613f0a31d422a20811111006100d06c15c0f80670ba0fe0002da2d22b60670bd1ae0f600b17e14907d0d71701081bc2741d10d408706e0571772dd19a1740ce257207256,
0x12da2d62d428a12a1240510081a01960c304c0402b601c19a2330030ba0fe0002e02da2d42d32af28b12400819817017513d1c317b0000b10b20d92df09901c2b61d123a0d40e60110570c91141901c90030ba0310972bc0670fe0002f82f72e02da2d62d42b614f07400919724229f0ae01c2bd23c00b2992de19017e0ba0fe0671c92dd0310970002e02da2d62d42b6,
0x116407f0570110e619819704202900c0310970670004003f63f42fa2f82f72da2b617514f0741970ed1a004c2c20ba2bc0fe1980670002e02da2d62d42b628a0081b90db0001932432b61a02b12372cf0101980ba2bc0fe0002e02da2d62d42d32af00819815d1bd0460f10fb00a0fa0430132ce06612a0b62a22b307c03a04c0030ba0fe0182950a119b001008010000,
0x117017513d1c317b0000b10b20d900f0990ae1761571ab0160ba1c90005ea2d62d42b32b112904e00917629f24223b0ae01c2992bd0d40ba0fe0671c92dd0310970002e02da2d62d42b60270091972291e025e18e0420002e122917509307118e16916319703e21920611615a0a30ec22a10f1110882342470bb0002fa2f72da2b614c0950741692bd01c1921d119a1b9,
0x12161bf0c40ff0ce03807b14605205725823101103e0fe2932342472060002fa2f82f72d522614e14c07414619a0c40ff0004a722500817603e2701910003dc15014e14c14814303e1431130003cf15014e14c1480fe17601c1ab1d11972331900ba0310971c92bc0670fe0002e02da2d62d42b60090ba1960ed04c2b60030ba0fe0670002e02da2d42b61281261241ab,
0x114f12b0711c80141e31050db16f0000212e404f2e32d80020030006322e02da2d62d31280501b90c113c0902be1ff00b00e0d400060e2af1dc0fe02c13c2ac24a00e00060e2b92b02af1040281970c113c0902be1ff0bd0f629700b00e0d417000a0f11cd15219a00100060e5ea2b02af28e28b02c1910ac1ae0d500b25d00e0090d400060e2b92b62af29328b190170,
0x12b82b72b32b12ae29328b10402c1d903412b1361aa22a0004d32931710091aa13f1811f40290002d717514f09307406e1d61ff2c12c000b17c2bd07c00e2b10ed04c2020df00400060e2e02da2d62d42d32b11dc12b1281041d507b0a30380e51480003f52291750930711cf0061cb1630120bb0002f728b1741701ca07815101a0ea0740762020df0040dd0002f6229,
0x109a0ab0a20120bb0002dc28b1dc1040ff0931e01382d31a21850002b72b11061040271df1ff13b0d20491ac1060732b10041320002b82b22ae28b12b0291ac01a05024c0b003e02304505401d04d0041321291602ca0d10ab0002d328b14e12b0930751de0e500c0a303a0370c00792020df1680002b017514f12b0930751db2d614e0351182a000b29e00e00900060e,
0x10331c41a82340002f92f62b128b22914612b0740511f40e802b0342af0881cb1ee1e021731b26631a0591d50490780731510582220df1c41a822127512f0f72d800401200060e2dc2da2b12ae28b1d81d612b1040ff0291e010f0340290300002d71750920511ee0e803402b0881ca1cb0120002f728b1740921ed05c00a09521419c19a0010700201cb16301b0d115e,
0x11290d103b1600ab1ed0441c40a71041b704c1960782e41f71cb01200028b17412c12a1281230511dc0251f503206c23402b1732a40e80d10341ed0060050881b70782e41f71cb0120bb0002d428b17412c12a1280920511ed1f72440003f528b1270511f701a0740780572e40cd0b503303a0002f92f62d422912c12a1280740511f503e09c0280540710761c80570cd,
0x12b02062641ed09407a00a05305c2dd03d1f127602409519a00700113303801a02706a19f07002006c1161ca2ca1c00a312b1290d10e503b16009a0ab1cb0120006322db2d62d52d328b1740931460e708703e2d91090b01390d805e0004a73012fe2f722021e1500750091ed0872d925c0d805709205e03d1f127621619a09103301a02707002011606c1ca2ca12b1dc,
0x10005ea28b17417012b05102c0ac03e07909c05408117a0260572a307428c2340de0004a72f92f62b028b1771dc19a0ae01c00028b1290511b703202022b0071e923e0040120bb00063317416e16c19f02b2130e80341462171be03a31c1050a00141dc07804c2e41961b70881f71cb01200028b17412c12a12805114619117e0e621114607503c07d1e4062011184057,
0x100400060e3012fe2f82b12ae29328d28b22915014a14612b10407105118702703d06705728806e02e0002fe2f72d22932290740d50260bc03e0600230540da0720761c82230570d51e40ac13301f1be0a131d06918f02f1870bd13c0350f60cf00b1910d415107801a1dc0390831001f423413511f08e22b0250de28c0821c70321ca00100e00719a0060051cb0120bb,
0x10c00ed03a04c03802711e07d0620440d707509118f0920110571872b10c31460401b700e0090030042ca21920600060e3012fe2f82f72d329328d28b22917410407405118703a0c003818707b00060e3012fe2f82ae29328d28b22915014a14612b1040710511870e60fe03c0003cf2ae15014c18f1ac1d911e04400b0911df0fc0ed15004c2110270c903d00e0092b1,
0x10441ee0a707c0142a20b50a003a00c1be03014600004a02d19a0ce0ad07725701703608705e05010a18f0e604d06e0112ca0211a11b00020030040310d00120003aa2f72d32ae12a06f0e608400a02406904309d02f04b0d712907d1600380341480880010171ac0003f522917514d09806f0091be0e500c0340331110cd0a30002f922917509806f1ac1ac00b1d91df,
0x12a80be0002a91f100c1cf0571ed02d2ca0211a11b00020030160040310d00e610a05005e08701a0e802c0120003aa2f72d32ae28b22917512a1a103a1e90002d417512c12a1280511f10341cf0880003f52291750980711cf03e0541090b00e713904d0002f728b22622222021e1500751ed01b09a0441ee0a707c0142a20b50a00003ad17512c12a1280511e901b09a,
0x12f71741701551a01ee2db09a01b0440c615b08400a01304308a2ce12a0a01f103a1f500c1cf2c805729501800125c19b0080c41c90101a12680e802c2ca0030040310d00e610a05005e08701a0003aa2f72d32ae22917512a1a100f0ad0e904704a2a80002a90210020160040310d00003aa2d32ae28a12a0501f503410f1d60290b11a91701310fd00f0360ad04704a,
0x111f06b29419b2371c900129500801000028a17116301419318b04f1042210da1c414a06003316111d0cd0570cb0830250de0320050061b211f06b15a2371c90030040070080100ab0d11550120bb00028a22917417012a07005115e31e0ec0320341fc0820120bb00017417009809215a1552c71a61b02371c90100002f728a17415503410f0a215a15e1551630bb000,
0x11560ea03e0fb16a10008e23409c0810250262a328c17a0570740de01a22b03200600506b15a0ab1631730d11550bb0120002d328a17412a15d1d30fa1420930003d73d33d128a14d0fb04615d0fb1bd0fa0f100a01304308a2ce0a119b1c90012c829501800801000029328f28d28a0fa2e415609f0030040070080100003ab28a12a15600a0432c52ce21f06a070135,
0x10b71c213008d1c10b900005b0003b22dc2db2b92952041fa05004e1bd24b1e214e0d211810600060e2b829502c0291a61510782cf2d82b10040070080100002d228a12b15e2212752d815d1e503e0fb09c14a16a0811661610260572a307401a22b17300400700801028c0250cb1b210008e2340de03200600506b15a0ab0d11551630bb0120002d328a17415d1f515e,
0x112d0b713008d0002cc25905119404e1c90020030162a90040070080100003002db2d72d52b929228a22914f12a06f05015f2df09900063220212905012d12004600a10105c12d15f19b1c900101829500801000029428c28a0051010a60c60001962cc2591bd05119404e1a61c90020030162a90040070080100003002db2d529528a22914f12a06f05002c0291d300f,
0x108415b00a01304308a2ce15f1d300b22e0960790ca03e0fb13306009c02803316a1e41a511d0810cd19b1c900100e0072c82950180080100003002ff2fb2f928a22915014612a06f05002c15f1412a014f09b24b14e0d211810615f0660131010a119b1c90011d300b00e0070080100003002db2d72d52b128c28a22914f12a06f05002c02615f18900f0b910d19622d,
0x102c1a20f50000a80a612d0c615b0020006322dc2db2d72b629512a12605015b00f0a81c21300b908d00005b10d19622d0020030162a90006322dc2db2d72b629512a12812605015b1e20592770d60d20150c21b51381372121a200905809b00b1a600e00060e2b82b129502c1381d009b00060e10502c09b04300a2ce08410115b19b1c900100801000029428a005101,
0x10141050a716f0a600005b1960002dc2db2d612c12a12812605004e1d30141050a716f0a600005b1961d031f24b20b17225f1a309622413315b1851a200b1a600e00200300400060e2fb2dc2db2b829522914f12a12607105002c1d00001c30d90a617512d0c60020006322dc2d62b329528f1290501d02771e205f1ff2d312815900909b00b1a600e00060e38f2b8295,
0x12d52b828a22914f12a07105002c1fe01412a0a00a721b0a60001452590004842dc2d528c12c12a05004e1fc14f24b14e1410351182a000b1df00e00909b00060e2b82b72b128c02c1f900f0a81891300b908d10d00022d05b1d31961e20030162a92590020006322dc2db2d52b629228c12a0501e20000b90c50a80b612a12d0020006322db2d52b629228c1290501e2,
0x10591ff2be14f0c21b514108a0131011380790710331fe04e1c900e0582c829501809b0070080100003d82fb2f92dc2db28a22914f12a07105002c1fe1412a000b2120004602b82b110402c02a14100f2250f00ef00048528c2042021fa20200f0aa2250f00ef1fc1f91e206608a0131011d02590a119b1c90012c82950180020030162a90040070080100002fb2dc2db,
0x12fb2f92db28a24a22915012a07105002c1d308d0b70000362cc2531c90020040070080100120004b02dc2db2d52b928a24a14e12a05020b08d0000b72cc1e22021fc1c90020030162a90040070080100002dc2db2d528c28a12a05002c1e20660131e21011f91380a119b1c90010aa2022a90161fc0030020040070080100002dc2db2d52b828c28a12a05002c1e20d6,
0x12b82b729502c1a20140a00a721b0a60001452590004842dc2d512c12a12805004e2130001450410aa0550002da2d52b72b020305004e21201308a1011f91381c90072c82950180080100002b82b72b128a02c1fe0a60c60001d314515b0aa18503600b3201a21a613820b10101308a1e22590330712cd1fe1c900e2c82950180020030040070080100510120004b03d8,
0x115a0ab0d115516304815f2c60090070080100bb0120004ae28a17416b2021fc08a2120130331010711a20791fe04e03e02616b0bc0670601d305102308f07205715f1c92c829501800200301622f28c02508311f10008e0391352340de22b1c703200600506b15a0ab0d11551632a907815615e15d0040070080100bb01200028a17402c15f18500b1a21a600e00060e,
0x12af14f0741a60152720b80f72371c900900700801000039428a10017801509e0351780c81530b61960a80aa25905b0f514503305100007108f0640570560810362cd1c900200300423407815615e0bf0482c600900700801002e0120003d83002f92db2d228a24a22914e10007402d15303e0260230ea0bc07207605716b11d28c08311f0391352340de03200600506b,
0x111a15306016b0bf04815f07815615e02e22b1c715d2340390cb0250de22f0320050061b213506b15a1630ab0d11550022c60040090070081c90100120bb00028a17400414a18a1610000570640721e60561530361a60a917800200407815615e0bf0482c600900700801002e0120003053002f92f62db2d228a24a22910007402d1530571660761e50ea0003052f62bc,
0x122b0de0821c722f0321ca1fb19a1c20fd00f0b70880162a915519f0060051cb0040120bb00060e48c2d22bc2b92af1fe1fc17412a15a1461b700319f0060051cb00401200017412a05115502d19616225900026f00200319f0060051cb0040120004832dc2db2d52d22af17412a05004c15303320b0710512cd08f07205716114a18a0000641e60560361a60a92781ba,
0x10004832db2d217410104b02d0b508f0570390cd1350250de08215f05103302e1cb0040120002dd2d62d42d229322917410102d15f2e22bb2880a31290d10e51600ab1160341aa29619a1f30200320060050881cb00432113b0651280120bb0004a62d62d429317617410102d15f1aa03224022f0060051cb0040120bb0002b729324b17400915d0361a60bf0cb02e1b2,
0x119a1aa06a0201dd2e706c0f819f0060051cb0040bb0120003fb2db22817411a1b619600f12d0560e00b51c105b0f50030162a91552b119f0060051cb0040480900120002db2d217410104b02d0b519a1aa0201dd2e706c0f815f1d715a0c51830f20b52a219602d1620e20470032b119f0060051cb27811a0a91ba20408500404809027a27913b1c10f508c05b0bb012,
0x10d10680e70ab1160360341aa15d0e819a02b02015f15a0bf02e11a0560e00640000b51100880021552b119f0060051cb0651280a91ba20408500404809027a27913b0120002db2d217410102d0b50cb1a61b20360de08222f0321ca0060051cb0040120bb00060e2bc2af22620217417012a15f08203224506a0060051cb0040120bb0003fb2af29220220017402815a,
0x123413511f22b0de28c0821c70321ca0060051cb0040120bb0002da2af17417013b09c2b808117a0260572a307401a23422b0250de28c1c70321ca13b0b50060051cb0040480900120bb0002db17410102d0b52e22b02ca1160a31290d112b0e503b1600ab01f0340a10e815419a00102b0200881cb0850900651280490d31b40040b50120002db17417110102d13b2d4,
0x11b408502223800119a02007013b0b50651280480902b119f0060051cb00401200017415010102d0d32891c006f0006324cc4cb2da2b72af29829328d24d12a00916328928b0d519f00600507002219a23800102011612b23426403b2060d10ab0a30e50340e802b13b0881cb0040120002da2b72b12af29322917412a07415a2b80260230760bc07205711d039083060,
0x10741372e20a31290e51600340e819a02b0200320de0060050881cb0040120bb00017415007502d10e03b06a0341aa0e819a02b02011603201e0de0f92340060050881cb0040120bb0002da1741510d301e0f92340d311612b03b0340e802b13b0b50480900881cb00401200017410102d0b515a06c2e210e1371291600a31630e50ab0340e802b08801f0a11540490d3,
0x100702026406a11612b03b2060a30e50d10ab0340e802b0881cb00410e0d30120003d62da2af22917417102d13713d1ab09f12317b18a0210000be0b21e60002da2d42d32bc2b62b128d20305004e15421203628905d06815a15d00219f00600515507000702219a2380010200600d50d10ab06a11612b03b0340e802b0881cb0040120003d62da2b72af22917417112a,
0x102d13732226021519c0005ea2981040ff0dd02d1260151260e10003871061041000e126526c14c12d1540a90b82d317e0651631c006f06c1370021552b119f0060050d30700092dd00702219a2380010200ab0e506a03b0340e802b0881cb0040120003d62da2af17417102d13726526c14c12d1540a90b828b2d317e0651370d50021552b119f0060050700092dd19a,
0x100060e5eb1740ff02d0b319a2dd1920e13230310480d00002ae28b10002d0e115403628b0ce0ca0671490a90c807d0b809e2111a70152ac1260c705e05006206e05702a0261372040480e120611600a0a312b06a0d10532640e503b0ab02405c0341fb0222dd0092380950e819a00700107002b0200880021552b119f0060051cb0040b529310e0d30120002da174171,
0x128c2340de02722b1c713b0e10b50391350cb1b20820320200050061cb0040bb01200060e5eb17402d09e0282b811907107622405713316103322d14a08c1450eb18a05b0000640aa1e60561120360bf01a1a61dc0a92a024a0f70350021552b119f0b301c1ca13b22f28c02522b1c72340de10008e0cb1b20820320200050061cb00e2040090850a40e10b50040120bb,
0x128c0821c713b0321ca02001701c0020031552b119f0060051cb0e10b50040120bb0005eb17402d09e05707208102309c0003002f914b0740c809c03e0810260572a307428c2340de0004a72f92f617714e14c0b302303e1940260570512a307422d08c01a0b10b90640000f50d90a805615f1a61840a90c81270b809e14b0150b30090021552b119f0850a401c0171ca,
0x111602712b11a03b0341361370320b30060050881cb19a09e0040120bb00017415014a07102d0b31530330640710560280360510bf01a2b80ea08f07407613b0391a41071350e822b02528c0821c722f1ef1552b119f0060051cb0e10b500400709e01200017717415014a07102d0b319625926f03305107108f05708102803e0c801a0b30dd09e03923413522b0250de,
0x11c503e1661a60280cb0811b202528c0820321ca0570bf0b30060051cb02219a2380010a90f700900709e0850a40e10040b52340120bb00017414a07402d0a90150b80f70003941061041000f703e1580751900622b003c20611602704b0110a312b06a11a1290d10e503b1600ab0341361370881cb0e10b500719a09e0040570b323401200017417114a07402d0bf03d,
0x105626a12703621814b1a70152ac0940cc12607a2bb01d2ca00a0a31290d10530e51600ab05c0240340951fb1360700d319503210e0a50de0a920402200923819a00700109e0850a40e10b51552b108819f0060051cb0040120bb00017402d08526403b0341360320b30a90060050881cb19a09e0040120bb00017407402d0a90390c81350250820003f517714b0740b3,
0x10050060881cb0040120bb00017415107509e1d70b70c61a21960a805b0f500319f0060050850071fb19a0200881cb0040120002dc2db20317417112a12604b0a41530dc05602d0361961a726f1910030850070e50340e802b09407a00a0530241fb08805c09507000119a0202d825900219f0060051cb0040120002dc2db2d52d22af22617417114e05009e1530b10d9,
0x11600340e802b0881cb0040120003d82b81741710a41a204e0ca03e09e02801e02304503711601d0a312b1290e503b1600341fb0d80e819a00702b0200320de0060050881cb0040850120bb00017407509e0aa1382130b702d08d0dc0000a423509e2590382d80e70cc2bb2ca0d310b0f819500200319f0850071fb19a0200d10ab0a30e501d1291600340e802b0320de,
0x100107b08b0c703d11612b06a1ad0fc05203c03e04e0a426403b07e1fb19a0202342060a30e505704b12916009e0d10ab0340e802b0881cb0040120003d82ae1741710a926929a1ea1872990380d50270ce19116713819f00600529309b0070850222380d10ab09407a00a0530241fb05c09507000119a02007b0a30e508b0c703d11612b06a03b1ad0fc05704b09e129,
0x12af1741710a426e2651870380d50ce2412b028a1901910a90a41ad0c708b0fc07b03d05707e04b19f00600529309b0070850222380d10ab12916006a26409e0a30e511612b03b0340e802b09407a00a0530241fb08805c0950701cb00119a0200040120003d81741710a42bc2692b22d829a0001872990380d50270ce08700200319f00600529307009b007085022238,
0x10a906c0d515c19f00600523409e0d10ab06a11612b03b0340e802b0881cb0040120002da2d217417106c26e2651870380d50ce05d0c707d06205e0500572412da2882b00c91902111382b819119f00600529323409b00708502223812916006a26411612b03b2060a30e50d10ab0340e802b09e09407a00a0530241fb08805c0950701cb00119a0200041500a4012000,
0x102008800319f0060051cb00408523409e01200017417102002711a0b50a411612b06a03b0d10ab0340e802b0881cb00409e0120002db1741710a407518f06201105703d2340004af2fe2f72ae2930740b504a0ad2e400f0b404f10c0860412a829a00029906c00200301602219a23800102006a03b0340e802b0880a42a92d819f0060051cb0040120002da174171050,
0x11040df05003b2022122130330710791f909505c00a0e424114d00200301602505108f2a91551c800112212119a0081341a204e03e0b30260bc28c07203916e05407605711d1ca08311f1350820602e723409e19f0320050061cb0040850310d013b0200bb0120002da29317402b2c41871461b70a906c0a41160a312b06a1290d10e503b1600ab03409b0e800707002b,
0x112a1040df05003b0491ff0730352a100b2a01df00909b0a101f02b19a0010081341a204e03e0b30260bc28c07203916e05407605711d1ca08311f1350820602e723409e19f0320050061cb0040850310d013b0200bb0120002da2b117406a32421401525b21d0140a00c523600f0f00ef2132590020030160092a900813400063260e2dc2d52d229829629420212a128,
0x102b2a92d812d19f0060051cb0040120002dc2d529220217405003b03b21203307107906a3263250a101f02b02223819a0010081341a215504e1c816e03e02605101a0540bc08f07207407609b05703111d0d006013b0020851ca2e723419f28c0250b309e08311f0391350820320200050061cb0040bb0120002da17402b12d03b00063260e2dc2d52d2298296294202,
0x108207903e0540761ca0b302823428c0710570cd09e0250320200050061cb00409b08500e0120bb00060e4a817402606c1402d316505f24b1060c203500b1412a01df07904e0ca03e0930281941a508105708f23428c0250b309e08311f0391350820320200050061cb00400e00909b0850bb01200060e4b129217406a0b918900000f05b0f00ef196213259002003016,
0x10000f500200302b2d819f0060051cb00401200048a2dc29217405007000f1300e008d06400005b10d08c22d13322409629e06c07903e02801a0540710740760570cd03303b12d0020161ca28c0250b310008e08203202b00909b08505106a2e702023409e2a92d819f0060051cb0040120bb00060e29220217405003b24b0490350732a000b2b80c214104e072039135,
0x10140f20b608c1151d705b00008d00200302b2d819f0060051cb00401200048d2dc2921740500a91960b605b00008d0b70a025903306c1df00200302b00909b0852d80a807005106a2e702023409e19f0060051cb00403b0120bb00060e2b12921740500a41401652d324b05f0d20c210614100b1df09b00900e00060e2b82b72b129202c0a00140b608c0f20a70b90a6,
0x109e19f28c0250320200050061cb00402b00e0120bb00060e17405106a0ac1461b703b27c27b0e400319f0060051cb00408502001200060e1740df03b24b14e0bd0351180f60cf00b0bf0b70a90a40a807003b08500e02f06905106a14d19a27c27b0e42e702023409e19f0060051cb0040120bb00060e1740df05003b1ff16512815932718500060e2b729202c0270bf,
0x10a41960b92590000330f50710a802803603e00200322f28c0250b32d806a18402702b05108f0570700391350820322e702023409e19f0060051cb0040120bb00060e2b617414e14c12808303e0ca0281a508123428c0250b309e08311f0820320200050061cb0040bb0120002b617414c06f07000b1ae0d415107801a1dc0802231f40ac0da1461b70030851ca2e7234,
0x10060051cb0040120bb00060e5eb1741280a41961bd2590510331940cd0570720020030162e723409e02503913508203202002b2a92d819f0060051cb0040120bb0003d92b92951741280500a90330712590791d013804e08305108f0720570700020852e723409e02510008e03913508203202002b2d806a19f0060051cb0040171340080120bb00060e5eb2b6174128,
0x126f05b0f00ef19621325903307102803e0511d201a05408f0740760020030161ec1ca2e723428c0250b309e03913508203202002b00e00909b0852a92d806a19f0060051cb0040a40120bb00060e2b717414e1280710a91962591bd03305107108f05708102803e04e0a91a20a41340170080020030160852e723428c0250b309e03913508203202002b2a92d806a19f,
0x10250320200050061cb0040a909b00900e0850120bb00060e2dc2b717412806f0ac17a01a2b826f1ca2e723419f28c0b303202000500609e1cb00402b0120bb0003b22dc2af17414806f0500ac03e1c50281660810570a923428c0250b309e0cb1b20820320200050061cb02219a0042380010a40bb01200060e2b717414e1280a900b1df0730aa04900f12e0e0064000,
0x10040120bb00060e2b71741280a900a05c1220951211f91a204e1940510ac0790810852e723409e19f0250391350820320200050061cb03b00119a0a40040a90bb01200060e2b717412806f0ac0152c02c114c0490b70731d90ac08d00005b19622d25900200302b2d806a01f0a100103b19a0a40260680330cd1331e42e723409e19f09616a10008e08200b1df079081,
0x11280710580640e000000f05b0aa0f00ef19621325903307107900200301602502b2a92d801a0741ca05108f0391350820322e702023409e19f0060051cb0040120bb0002b017414f1280710500ac0aa2022130330710791f909505c00a1221211a205104e08f0720570ac0a90020030160852e723409e02503913508203202003b2a92d806a19f0060051cb00119a0a4,
0x103202002b02d12d06a19f0060051cb02219a00423800101c0580120bb00060e2b61740591c50701660570580a902223819a0010a409e0cb1b20820320200050061cb0040bb01200060e1741280580d624b05914f09505c00a1221210c21b51381410ac04e0830540720761ca0391350820320200050061cb00e05809b08503b06a00119a0a40040a90bb01200060e174,
0x123409e02d12d05806a19f0060051cb0040120bb00060e2b117403b1ff2c02c10490732b800b17a1df01a09607928e03e1c514a02816616116a0810021ca2e723419f28c0250b309e10008e0cb1b20820320200050061cb00e00909b08506a02219a00423800101c0580590bb01200060e17406f0701c507016605707401a0dc0000f50a80021ca2e723409e0cb1b2082,
0x128c0822e703202023409e01600300219f0050061cb0120bb00028b17400503e0790280710331450aa03b0000dc01a05407407605707012d02d05806a0021ca2e723419f28c0250b303202000500609e1cb0040120bb00060e17403b00a05c19c0951ff12a2c10c504903307306c00b1df00e00909b08503b00119a01c0590561620000dc00201a0740570701ca2e7020,
0x107103208c1bd22d2a911706116c03013511f08e13227d03101c13400800701600200500400060f09902b01600500020501600300500012d00300200500004f00218200400024b0252620040002490202630040002470061680040006330050050040001740041962591bd03305107108f0570810282a913403e15501701c00827d0dd13200703103b02b0391350b3025,
0x10190290a30ec22a0af10f1111990970310ff0f40081f101c00713227e03300500400300060f2d422909503b14314711b07f2bb22913f0a31c620811103900c1cf0dd01700702b00400060f22907103923b02118e1100340f40080612e404f2030322680970311f100c1cf02b0fd01c00713200500400300060f22909407103911603d12b0272db0190040002db24c229,
0x103c0dd0170070f803300060f3cf03b0ce05e0501990ff00703300060f4a721e0390fe03c01105725c10a01a2ca0d100d0ab0a20342321f008803800c0330390dd1990170ff00702b00400060f2290330fe03c01105725c05e05001a2ca0d100d0ab0a203403b27e0330dd1990170ff00702b03900400060f2d42290332880d125c14402e08b1881b90601332bb042116,
0x101903e12b02311601d2d912900d1600a227f0dd0d00310fd01713e0080f80332a91f100c05101c00713205705203901103b01600500200300400060f2f714609303103910a00060f4a70390520390572930510110d10ab03408802b03b00060f3f505103e0450280f301d0372012d90dd0d00310170070f80330d10ab1291600a30e503408802b00060f3f50750510fe,
0x100900e00700002b00e1b900d0420291d40ec10f0342db0ab0d10311f100c05126802b01c13200700500400300060f00700f32932801428228113903105705201127f0fd0f803303b2a91f100c05101c00713203901600500300400060f2f703103e09c0280370a31110340310dd01700702b0f803305705203901103b00060f2f714603100f2aa2a82420000212e4280,
0x105003b0df1a02220ae1b70050002da2d62d41291240510390490731fe1d500b11e09b22e0c30440c00ed2b117c04003a1f107c04c1ee0312db26800c0880420ec00d1d40340ab00700e0050040030004ca2dd1280980331b900d0420291d40ec10f2db0342680ab0050040004ca12809805003121311714813506b00300200400048412a12809905002b009007000107,
0x12d228a12905000305902228e19a23800101c0020002e12d228b1290500581f816d0bd2ab0f62041972b912920a01b0b211c17b10313d02402f0530690a101f0d92411c32990ba2dd24217519a24603b00d0422a700c1d40ec0af0882db03426808e16c0ab0d123400101c12d0070090050040002f62d61290740500511982c21c92bc0050020002e02da2d62d42d328a,
0x10510050040030002f607405103300c1a00882db0df0342681022221ee0300ae1b70511570ab0d10040050002f61290740510fa20512a0b61830c505b0000a60c61010130591c90581b311706114802c1b213511f06b0e803410f0290510ab0d103f01c0020040002f61290740500511da0480b61e206608a2d80992c62c82950180a11f600101c0050090002dc2db2d5,
0x108e06b0e80312a92d80330510d100700e0090160050030020040002f60740330900e10480002ae28b02d06c01310108a1c222506a2c82950180081c901000048c48b4853b22dc2db2d228a05006a1fe0480b70a80aa1da00f2a92d80ef0f02c600501600900048c48b4853b22dc2db2d228a20005006a2c42b719600d04c1d42db1ce03303426807c1ee0300ab0d1234,
0x12681732db0ab0d117f0332d80050030020040120200002f62db05002b05612d18f02b07706a05108d0640b900005b2d82261171350050020040003d63d23cf3b22db2d209905002b18f2a526f2260050003d63d23cf3b22dc2db2d228b0500510352d62a00c21df1410a009b06c0b70a80aa00f26f0e006a08d0640b91960002590f00ef2e811706114802c02b13511f,
0x103904003a08c00d00c04c1d40882db0342681ee10b03002b17f0330ab0d10050040030002f602b0960d90fe1c30d824217519a24603b05a2bb00d04213f2a70290a300c12d01c1d40ec20810f11108803103411f06102b0ab0d103c17f0330050040002f605002b15b1012da0131c903f0b605905801c19602b2001eb25932a1b311716c14822c1071b213508e06b226,
0x111e1cf0442c405112901b1a80ed2b116009a1960341f70881c400c03302d03004c2ca04002b0070040050030002da2d328b0510331db1de0040002d32b028b12b0930750511e004417d11e1402a00d61590351ff2c104907300b1df09b0c30c00ed2b11f103a04c02d00700e0090050040030003aa2da2d428b0510331b002b0004ca0311bf1330ee20c2c318f0c31e9,
0x111103409a01b04411e1fe0580ed2b10301c90040050003b328a15012b05105802a05706809203e0911742192472062c402b0050003043012fe2fa2f82dc2b728a15012b07405916514024b2d314e05f0351181060cf00b0bf0660131011a211e04401b09a03408800c03a0c00300a119b1c900100801009b2b100700900e0040050002b72b028a12b0510582e01a2057,
0x10050040002dc2da2d22af12b0090640d82d902b0003012fe2af1500750090592c013c0070002b72b32af1dc02c02905800c0881a00341ee09a01b0440c61010130660b60590580a100119b0081c90100332ca03008c04c00402b0002da2d305103309a01b1ee04407c0f22a219608c0040030003b312a1280510592cd04e03701d05912922911613f0a320a1c622a208,
0x125a0490350732a000b0c214109b00700e0002b82b62b12ae28b02c02603900a05c1220e409512114d1f91a20a011e04406419a00108005800b22e15115e2b117c0c01e903907c03a02900c10f08807806711003308c04c06100700e0050040030002da05103302a05706809203e13a0912192472062c405912920a01b06713f20811622a2bb0a311100c08811006102b,
0x10a21c900402b0002f82b028a12b09307505c07718f0003cf2ae28a15005818f1be0110571cf00c2c403a0510c003919a2ca0c304000d0a22db03326803000402b0050005ea28b12b05104c0320572c426b13f18102907c17c29e0392e013812916011612b0192ca0c304000d0a22230da11e04401b09a2db03326803009b2b100500700400902b0002b128b12b051039,
0x100804c0c311612b0192ca04000d0a22db03326803002b00500400012b0510390352a024b2d114f08a0130c21011411380c00582c82951c904c01803f11e04401b09a2db03326803009b2b100e0070050040005ea12b05104c1cf0572c405c0a30e500c1a803a0110580c30402ca00d0a22db03326803000400502b0003ac28a12b0510582cd03701d1db1291602ca00d,
0x107505105803e07902802304503701d0511291602ca0a30e500c1f102d04000d0a20392db03326803001700400302b0005eb2b028b0510510ce08705005208b0570b518f0e61a104c17e2b029311612b0192ca04000d0a22db0332680300391920800170ff0f400802b0040005eb2b028b07405105100b1ae0d400e0070002b62af1dc02c04c0270b52c40510390f4010,
0x120d04c03606528a2b02192930582d314c0b20510f40ff01708019200811612b0190ef1020140a704401b09a04f0da0a30e500c1f102d04000d0a20392db03326803000402b0070250120090030005eb28b05105104e13803e06c0280230452d903701d12916011612b0192ca0a30e500c1f102d04000d0a20392db03326803001713400805100702b0040030005eb28b,
0x100e00900400302b0002b128b05105800a04305308402f02421109d07d04b03c05705407b28a14905820621912916011612b0192ca0a30e500c1f100119a0510b20ef10201402d04000d0a20a704401b09a2db26803004f0da03303902b0040030002b128b07405105807d0570380c90ce1141af20e20d0362930070250120002f82d52b122620212a0740580ce1a120e,
0x11f102d04000d0a20392db03326803000900700402b00300028b14f05106103e0790280003d12b015014c14a14605c03e0790280230450d803701d1291602ca00d0a202b0040002f82b00930750090590352d62a00c20a01df1410ca04e03e0280230452e20590d801e03701d05812916011612b0192ca0a30e500c1f102d04000d0a20392db0332680302dd19a051007,
0x11f102d04000d0a20392db03326803006100500702501202b00400300028b1490510640150352830cf04c19717e16705d03614c0561240090070250120004b14ae2b02af1fd14e12a1251040560150352830cf1ae17e19706815806204b14c0570561cf1a10270ce20f1af20e20d12916011612b0191241020140a704401b09a04f0da2dd29305905819a0510a30e500c,
0x126803003902b00700400300028b0510510a101f06907502f02a23f05707e04b12916000103e0642ca21911612b01906120605905819a0510a30e500c1f102d04000d0a20392db03326803000400302b0003d828b05106a32b0ce03608705605e0fc03d0521cf05701123015003c12916011612b0192ca1020140a704401b09a04f0da2dd29305905819a0510a30e500c,
0x11862d306506806205f0270890ce15820f03e2cf0c405e0500771130e606e0112ca04000d0a20390a119b1c900100801005115029321901d12916011612b2db26803001903300902b0040003d906f0510580e605719102a17e0940752ae07a01f00a0a105308402409d06a03e0640612062190590582dd19a0010510a30e500c1f102d11612b0192ca04000d0a22db033,
0x10c60520ce07509d25707725606408b02a03d03205705829301d12916011612b01904401b09a2db03326803003905100400e00900302b0003d905105828201403e24804f0da2ca00d0a20a704401b09a03915021906108b03d11612b01903205705801d1291602db03326803000500300402b0003d914c0510640ce20f1af20d29300022822214f0740610131010661d8,
0x12ca00d0a20a704401b09a03905104502304b0581291602db03326803006400702b00400300500022807405104401505f18612824a0890650c12cf05d0871670ce0520fc03d25705701e09306601310107e0772072561f211612b0192522c60a119b1c900100801005104b0581291602db03326803000900e02b00400022814d0510640a307b0e514900c2dc1f108705d,
0x12db01903326803002b00400005100812a1f103a00c0e50a308a03701305c1011fe1a20ca04e03e0480262d901e04406412916011612b0192ca00d0a22db0332680300391c92c62c829501800801005104502305800400300702b00900022805100832c0b705608716728a0ce0a30c40e522705200c10203c1f101403e2480611ad08b0fc03d05729304f0da11612b019,
0x11b112c03000802b0040120200060003d828a22914c0750392db0600a205d00d0ca0e71f503e2d903902601e0450232682d01b112c15600403000802b0120200060003d82fe28a22914c0750390a22db00d0f92ca00402b0003d724c1510392a90050300080001fb0332d800500800012b0302d90ee0570c40321a101a00804b0580510390402ca11612900d12b1600a2,
0x103c11605206722a0572db03406e0a206302e00d06f23402b0040310002d222914c07402e03e0280e70372bb05d0a300c0670601110882db0340a200d03a0392682d01b112c0450230040060200120003d822914c0750390872b81ed0b005e05010a01a2ca04502304d02b0003d82d328b22907503a0b003e0500ea01a1f52ca00d0a203422a11603915604502304d2d0,
0x100402b0003d822914c0390410000550eb0ba11219a03b12d01c00c1b91cf18e0321d605704b12901b16009a03a04e2680e802c02e0390020080050040003d822914f14c03a20a01b1290eb04b24205729d24102a11219a00106812d01c03b1691b904211613f02900c0ec22a20810f0882db0342680e802c04e00400800502b0003d82d314f14c09207403a06802a0fe,
0x103b0b22dc0be05500c04100f1cf0320e90470660572a804a0130a10110001f51011f60772431561c903f0010172680e802c00e00900403301603000800502b0020002d329428a22914d07403a02410305311c0a100001f0412410550ba19a00112d01c03b1b902901b18e18109a00c0341cf03220805713f01124703c03e03a2680e802c02e234039045023002008005,
0x102c02223801f0a11081520f100a12212100119a03a07e0170390080050040300030003d82da2d32290de0740441b90420290ec10f0080050040002da2d31280950400ba0420290ec10f03416000c1291be04b05703b0e802c19a03a07e0170390040003d83d32da2d32b622907403b0290ba18118e13f00c03407f1cf17719a0170040003d32da2b628b22914d098071,
0x102b0040310003d822907402523f1290a320a11103409a01b11c1032e402100004f04120905503606805d03b09310814d15202f0e41cd06904406004819a03a2680e802c01707e0390040300030020080070250120003d82d322907402504b1290571600322db0040003d82db24c22907404802123b00c2e418e1cf04f05720304b26712901b16009a03404024103b0e8,
0x120e00022814f0740201d90a01fe09b09604e0a503e05c2d901202801e05a03712c04d0450230f80060672db0a311113f20811622a0340a200d06306f00702b0040310003d82d207501a0fb0540003d73d33d13ce14d0120340ec0a204200d14a2d001a32d1b117623712c0ee0d802503f0170390120200060040003d822900622a11603413a0a204806300d06f025039,
0x112f19728411200f19d1e71e314901407d04f0d720302f1031e121c22706911c0eb2740a124201b1bc01f29f20a2a507512908706204b06e0572dd05d17719a0ce00117425707e20725601703e02024729301a22904211613f0290a300c0671c60ec22a20810f1110882db0340a206300d06f0450230f800600900703301600303000800500402b0310003d82d201a061,
0x10030300020040003d83d32fe28d28b14d07402509f19602105b0030300002db2d312804b03a11c00010332e12d0f80020080050002dd29422822714d12903918c26518d2992420ba0050080002da2d62d42d32b629828f28d00903628512d0402db0341600571290c923f0f82680e802c01a07e0ce2572560062932070d70050080040003d82f828d14d0740250b82ab,
0x10750360003d83d32fe14d07400902503418016005d12906204b05702a0e802c01a0ce25725600629320702b0040003d83d72fe14d0740361d10d40d90ad00f04a1b609f0141041310b11250be2a800003a0390362bc02918105d13f03d07f05704b00c12901b0e516009a0341110a30250e802c01a07e0ce25725600629320714202219a238001017007033016005008,
0x102c1160330160300080050020040002ff2d329428a22714d07101308916705f0fc2d318612906516005d03403d1c60572cf2290111f51740771562a50180750360e802c01a0ce25725600629320700902b0300080040003d82fe14d07401800a0f112025404601325010129519b19a02514207e03f0010180170003d83d32fe14d07401806902f0a102501f1c9001017,
0x107401304a0ad2e400f04f10c0860412a80002991900362670300030330160080050020070002dd2da2d32b929829429328b12800903a00f05504704104a2a80000212e404f2030330160300080050020030002da2d32b720012803600a1cd0f10003670e00dc02505518400f0bc0e904709304104a2a80660000130a12431011f61561c903f00101701912b03422a0e8,
0x12281811fd0000343300212080572e413f01128024732f03c24803e0130200450230f80060e802c01a00303000400200802b0050003d80740130000b118a1a91fa0361840bc09303a1b902918113f07f10815202512212102219a0131670fc05704b03901912901b12b16009a03422a1160182380ce00125707e2072560170060e802c01a2930020080050040003d814d,
0x109304d01524b14e0491180730070002b82ae28b0fe02c02903a00b1061a30d217200e0002b82b30ff02c03900a05308400036c0e00dc00a2e409f0300030003ab1280250590a31380e512100c1220be02513115217019a0011a90fd00f0ad0471f504a2a801a0a504e0ea04d01300700403301603000802b0050004863d83aa14f09304d01801433310533216f331029,
0x10132a800001a0330160050300040080020003d814c12804a0150402db0342680e802c0040002d31280920180db0421e825e01422921d1bb0151e514b24f1a300b03a0391e128621c02400a09605a13f07a1810940293340b101b01809a04e09b0a502219a1f52380010fd00f0ad0ea04d01304704a0252a801a00400303000700900e01600500803302b0003d814f128,
0x104122a2081112db03402619a15604a0ad0ea04e0a524812d01c0150000230f80062680e802c01a04d01300403000500800202b0003d814c04a01512500c13d0e502f0a304305900a13802410328601b09a00101c11212d0040070050080002b812909307504d02c00902600f21033529b01900c12b0e51160a301e0370b002602803e01501804704a0250450230f8006,
0x11351170a60c609d2072561f212d00101c00500402b00600800014d12904d01517401d22912925e1600340ec0420db1932371c903f01c1351170a60c609d02b00600400028a14d12904d0151500060001490132cf1f525115605401500604d01301a03000802b0003d80061790252b80212992430450230f800601a04d01300500802b0003d804b00617105511613f0a3,
0x100600022920314f09809306e04d0090260a106901f02f23b2b200c18e0320e50570a30112060fe03e0002ca2680e802c01d12916000800503000300402b0130060020002d322914e14c14a1240e009304a00902324802024900500022815014c12907401a0ce2851be05702a11612b00c2db01912508613d0b407502f01f0430a100a05325723402404d19a054015268,
0x10110230fe02601a01d12916012d00101519a01c1232ca0e802c0dc02d00003000300402b01300600800200500028b12909304a02311606212b0270190410550681d10280d418f01102600400702b00028b22920315014f14c09809304d00902613f1bc1811b80290b11640d90040002b322920314f09306f04d0280ba05500c04118e1cf0321d605726801d129160004,
0x101a01d1291600342cf0e81f502c2ca12d0151560ec0420db1932371c902303f01c00002b0040130060300080020050002d312904a01518606519e0b405508604112d0090050080002da2b212904d02d0260ba05504202900c0410ec10f0882db0340232680e802c0dc19a02d01c12d00000400800200500028b12904a0230690a102f01f2b20b400c0861cf019057264,
0x11b318d18c02219a23800101c01501302b00600400500028b1290232d524119001f0a105302410311211c0eb29901b00d09a0a212d1b21b318d18c02219a23800101c01500400500700800028b1290930230340a206300d06f0150ec0420db1932371c902300003f01c00403100200800012904a0150be0380b22c906d06806211612b0270190260280fe1ac01105718e,
0x111613f0a300c1c60ec22a2081110880340a206319300d06f2372431c902301503f12d01c01302b00403100500800012901502e01a1742291c62bb0a311100c0880340a200d06306f24302301502b00403100800500012907401a05702a09206809103e01a21920601d12920a01b11c10309d02400a0e301f2410ba2bb1160290a300c22a10f1110882db0340232681b2,
0x101a00800200503002b0040004842d32b622914f06f02306d1d10b20280180000210d41a100701a02b0300040080020150004842d32b622920314f06f02309803e05a2bb0e710913f0a300c05d08b2081110880600670342db06306f01816012901d01300403101500600022914c07501c0250150003ab01a03e1e501209809c1bb01e05a03704d01a2841e72bb229042,
0x11cc0fd00700900048a4833f52b02af28b2010260bd0f604c0e225d1900e920200f0aa11407d03800c0be0230681580fe0621ac01111605712b0320270192341a10182680e802c2a804704a00002102e01c00900703301600400601302b01a0080020050300150002db22914c0250a106901f02f19019a0011310e90fd00f0231a12a804704a000021158007033016006,
0x10a31cf0e503800c2341a10180e802c2a804704a00002102e01c02503301601501302b00401a0080020050300002d522914c0260281d100f0360260d41a12a804704a04102500002111407d0380a30e50180fe0110571cf00c0e802c02e23401c00703301601501302b00400800201a0050300002d528b22914c0260bd13c02f0350690f60cf2040a12dd0e201f19a001,
0x10080020002d42d32290232ac1262041910b200f13109402f07a04300a0240222dd19a09d2380010170070090330160060004842af28b1fe1fc14d0220690a102f01f19a0011311cc0e90fd0360230fe01105718e0db18b0be29b02604102504704a00001802102e23401c00800201a00503303000402b01301500022914c01c02806d00f0360e90261140fe07d011057,
0x12db11622a03406306f0a200d01c02b0060040310002d228b14d01f0f801c00015102311613a22a2db0340a206300d06f02301c02b00403100022901c19a0771be0110571cf00c02301d1291600e801802c01701c00402b0060150002d322902318b0db29b18e0320570110770220be01c1a12680e802c2a804704a00002101d12916001801503003300500402b00601a,
0x10040310002d212704b00e1ff2c12c004907300b22e0960a505c2b803e09809c05a03701102501f0672db0a311113f2082291c603406306f0a200d00700e0230130040310002d228b00b14311b02005701102502301301c02b00030414c0740110200fe04d01c02301302b0003cf14c02507506201f05d0a10ce05305725702404d19a00117705409d2072561f2017067,
0x10141e122711c0eb01b05c20a09809c12905a03701d01100c0880a311113f2080420ec2291c603406306f0a200d2371c901000b00e01f0330160030150300040230060310002d214c00e2b529c2db00c08802910f0420ec03406306f0a200d0300080150050020040310002d204a01f2871e72031e804f0672db0420ec03406306f0a200d2371c901000b015008030005,
0x129301b00021f01d01d00601000007501b0470120001ff01812901000030001004a00b01a0000004820122a800500b0080300000001fd00816000e0004d401000000800200d00004c00001801500b00009200e02101a00b00004b00d01201e05a03717407700e00b22911613f0a31c622a2081110340a206300d06f02b0040310002d200b00f28719d0b21e717b1e3104,
0x110813107f00f0570ad0e602201717401122913f25e1810420290db2bc18b0050be03301800801601b01200b03002b01a00e0040000020002d400202f04313100a00f0240ad19a02217422900125e09d01704203e0db2642811e801901429b0be10412503301800801601202b01b00e00600402301301e00000501c00301503000d0002d412400502001c01b00014f01e,
0x10021e30000001230010db0000010003b90000420040010002e100125e00e0010004010012290010004d800100101101b00030400120419719114916707d0920e60570c90d709402f07a04300a0242dd0ce00119a25709d20725601717400601d01c01b01a02b03000b01000200700900030414d0010a30020002f90020e500e0020004cd00200c0040020003f4002170,
0x10140300010150030000020000001e800000012700018b000000125]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem ref0 : ¬ PEqualNP.Library.LRAT.FormulaSat F0 :=
  PEqualNP.Library.LRAT.check_sound F0 kk0
    (xp (PEqualNP.Library.LRAT.unpack 12 pw0) (PEqualNP.Library.LRAT.loadF F0 kk0 .nil) 0 false 0 0)
    (by decide +kernel)

theorem lo3 : ∀ t : ℕ, HasCircuitSize 3 g3 t → 6 ≤ t := fun t h => by
  have := PEqualNP.Library.LRAT.LinkN.size_of_unsat2 3 5 g3 (List.range 8) (by decide) ref0 t h
  omega

theorem lo2 : ∀ t : ℕ, HasCircuitSize 4 g2 t → 7 ≤ t := by
  intro t h
  have := size_ge_add_one_of_restrict g2 ⟨2, by omega⟩ false ⟨fun k : Fin 3 => (1 : ℕ).testBit k.val, by decide +kernel⟩ ⟨fun k : Fin 3 => (0 : ℕ).testBit k.val, fun k : Fin 3 => (1 : ℕ).testBit k.val, by decide +kernel⟩ 6 (by rw [e2]; exact lo3) t h
  omega

theorem lo1 : ∀ t : ℕ, HasCircuitSize 5 g1 t → 8 ≤ t := by
  intro t h
  have := size_ge_add_one_of_restrict g1 ⟨2, by omega⟩ false ⟨fun k : Fin 4 => (1 : ℕ).testBit k.val, by decide +kernel⟩ ⟨fun k : Fin 4 => (0 : ℕ).testBit k.val, fun k : Fin 4 => (1 : ℕ).testBit k.val, by decide +kernel⟩ 7 (by rw [e1]; exact lo2) t h
  omega

theorem lo0 : ∀ t : ℕ, HasCircuitSize 6 g0 t → 9 ≤ t := by
  intro t h
  have := size_ge_add_one_of_restrict g0 ⟨0, by omega⟩ true ⟨fun k : Fin 5 => (1 : ℕ).testBit k.val, by decide +kernel⟩ ⟨fun k : Fin 5 => (0 : ℕ).testBit k.val, fun k : Fin 5 => (1 : ℕ).testBit k.val, by decide +kernel⟩ 8 (by rw [e0]; exact lo1) t h
  omega

def witness : Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 13]⟩], 14⟩

theorem upper : HasCircuitSize 6 g0 9 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩

end GE

end PEqualNP.Outside.V_meta_126158__k9

theorem PEqualNP.Outside.V_meta_126158__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189018426343175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189018426343175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126158__k9.GE.upper, PEqualNP.Outside.V_meta_126158__k9.GE.lo0⟩
