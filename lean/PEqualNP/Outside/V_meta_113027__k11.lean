import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113027__k11
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit

lemma Live.preserves {m T k t : ℕ} {S : Finset ℕ} (trace : Live R m T k t S)
    (P : ℕ → Prop) (binary : ∀ d a b, P a → P b → P (op d a b)) :
    (∀ a, 0 < t → P a → P (a ^^^ m)) → (∀ a ∈ S, P a) → P T := by
  induction trace with
  | stop => intro _ initial; exact initial _ (by simp)
  | @un k t a U _ ih =>
    intro unary initial
    refine ih (fun b _ hb => unary b (by omega) hb) ?_
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact unary a (by omega) (initial a (by simp))
    · exact initial b (by simp [hb])
  | @bi k t d a b U _ _ _ ih =>
    intro unary initial
    refine ih unary ?_
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact binary d a b (initial a (by simp)) (initial b (by simp))
    · exact initial c (by simp [hc])

def mask : ℕ := 2 ^ 128 - 1

def raw (j : Fin 7) : ℕ := ([0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000] : List ℕ).getD j.val 0

def wires : List ℕ := List.ofFn raw

def stock : Finset ℕ := Finset.univ.image raw

def functionOf (T : ℕ) (x : Fin 7 → Bool) : Bool := T.testBit (tableIndex x)

set_option maxRecDepth 100000 in
lemma rawAt : ∀ (r : Fin 128) (j : Fin 7), (raw j).testBit r.val = r.val.testBit j.val := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma rowAddress : ∀ r : Fin 128, tableIndex (fun j : Fin 7 => r.val.testBit j.val) = r.val := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma maskAt : ∀ r : Fin 128, mask.testBit r.val = true := by decide +kernel

lemma rawFits : ∀ j : Fin 7, raw j &&& mask = raw j := by decide

lemma stockCard : stock.card = 7 := by decide

lemma projectPacked (c : Circuit) (fit : FanInTwo c) {T : ℕ}
    (fits : T &&& mask = T)
    (correct : ∀ x : Fin 7 → Bool, c.eval (List.ofFn x) = functionOf T x) :
    Sol Z0 mask T c.size (C mask (stock : Set ℕ)) := by
  obtain ⟨gates, out⟩ := c
  have inputFits : ∀ w ∈ wires, w &&& mask = w := by
    intro w hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact rawFits j
  have inputIn : ∀ w ∈ wires, w ∈ C mask (stock : Set ℕ) := by
    intro w hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact Or.inl (Finset.mem_image_of_mem raw (Finset.mem_univ j))
  have outFits := getD_mem (S := {w | w &&& mask = w}) (ex_sub mask (gs := gates) inputFits) (by simp) out
  have packed : (ex mask gates wires).getD out 0 = T := by
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases inside : r < 128
    · let row : Fin 128 := ⟨r, inside⟩
      let input : Fin 7 → Bool := fun j => r.testBit j.val
      have args : wires.map (fun w => w.testBit r) = List.ofFn input := by
        rw [wires, List.map_ofFn]
        congr 1
        funext j
        exact rawAt row j
      rw [← getD_map, ex_bit mask (maskAt row) gates wires fit, args]
      have actual := correct input
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn input)).getD out false = T.testBit (tableIndex input) at actual
      rw [show tableIndex input = r from rowAddress row] at actual
      exact actual
    · have hlt : mask < 2 ^ 128 := by decide
      have outside : mask.testBit r = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      have e := congrArg (fun w : ℕ => w.testBit r) (show (ex mask gates wires).getD out 0 &&& mask = _ from outFits)
      have a := congrArg (fun w : ℕ => w.testBit r) fits
      simp only [Nat.testBit_and, outside, Bool.and_false] at e a
      exact e.symm.trans a
  exact ex_sol mask gates wires (C mask (stock : Set ℕ)) inputIn
    (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl)) fit ⟨out,packed⟩

lemma allInputsIn {T k t : ℕ} {S : Finset ℕ} (trace : Live Z0 mask T k t S)
    (available : (S : Set ℕ) ⊆ C mask (stock : Set ℕ))
    (sensitive : ∀ j : Fin 7, ∃ r s : Fin 128,
        T.testBit r.val ≠ T.testBit s.val ∧
        ∀ i : Fin 7, i ≠ j → (raw i).testBit r.val = (raw i).testBit s.val) : stock ⊆ S := by
  intro w hw
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
  by_contra missing
  obtain ⟨r,s,witness,agree⟩ := sensitive j
  apply witness
  refine trace.preserves (fun a => a.testBit r.val = a.testBit s.val) ?_ ?_ ?_
  · intro d a b ha hb
    simp only [op_bit, ha, hb]
  · intro a _ ha
    simp only [Nat.testBit_xor, maskAt, ha]
  · intro a ha
    rcases available ha with fromInput | constant
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp fromInput
      exact agree i (fun equal => missing (equal ▸ ha))
    · simp at constant
      rcases constant with rfl | rfl
      · simp
      · rw [maskAt r, maskAt s]

lemma requiresNot {T k t : ℕ} {S : Finset ℕ} (trace : Live Z0 mask T k t S)
    (available : (S : Set ℕ) ⊆ C mask (stock : Set ℕ))
    (decrease : ∃ r s : Fin 128, T.testBit r.val = true ∧ T.testBit s.val = false ∧
        ∀ i : Fin 7, (raw i).testBit r.val = true → (raw i).testBit s.val = true) : 0 < t := by
  by_contra noNot
  obtain ⟨r,s,earlier,later,ordered⟩ := decrease
  have contrary : T.testBit r.val = true → T.testBit s.val = true := by
    refine trace.preserves (fun a => a.testBit r.val = true → a.testBit s.val = true) ?_ ?_ ?_
    · intro d a b ha hb
      cases d <;> simp only [op_bit, Bool.cond_false, Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true] <;> tauto
    · intro a positive _
      exact (noNot positive).elim
    · intro a ha
      rcases available ha with fromInput | constant
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp fromInput
        exact ordered i
      · simp at constant
        rcases constant with rfl | rfl
        · simp
        · rw [maskAt r, maskAt s]
          exact id
  rw [contrary earlier] at later
  contradiction

def samples (rows : Fin 8 → Fin 128) (w : ℕ) : BitVec 8 :=
  BitVec.ofBoolListLE [w.testBit (rows 0).val, w.testBit (rows 1).val,
    w.testBit (rows 2).val, w.testBit (rows 3).val, w.testBit (rows 4).val,
    w.testBit (rows 5).val, w.testBit (rows 6).val, w.testBit (rows 7).val]

lemma samples_bit (rows : Fin 8 → Fin 128) (w i : ℕ) (hi : i < 8) :
    (samples rows w).getLsbD i = w.testBit (rows ⟨i,hi⟩).val := by
  interval_cases i <;> simp only [samples, BitVec.getLsbD_ofBoolListLE] <;> rfl

def sampleOp (d : Bool) (a b : BitVec 8) : BitVec 8 := bif d then a ||| b else a &&& b

lemma samples_op (rows : Fin 8 → Fin 128) (d : Bool) (a b : ℕ) :
    samples rows (op d a b) = sampleOp d (samples rows a) (samples rows b) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  cases d <;> simp only [sampleOp, Bool.cond_true, Bool.cond_false, BitVec.getLsbD_and,
    BitVec.getLsbD_or, samples_bit _ _ _ hi, op_bit]

lemma samples_not {slice : ℕ} (rows : Fin 8 → Fin 128) (a : ℕ)
    (seen : ∀ e, slice.testBit (rows e).val = true) :
    samples rows (a ^^^ slice) = ~~~(samples rows a) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_not, samples_bit _ _ _ hi, Nat.testBit_xor, seen,
    decide_eq_true hi, Bool.true_and, Bool.xor_true]

def disjointLabel (a b : BitVec 2) : Prop := a &&& b = 0

instance labelDisjointDecidable (a b : BitVec 2) : Decidable (disjointLabel a b) :=
  inferInstanceAs (Decidable (a &&& b = 0))

lemma disjointLabel_symm (a b : BitVec 2) : disjointLabel a b → disjointLabel b a := by
  simp [disjointLabel, BitVec.and_comm]

lemma disjointLabel_join : ∀ a b c : BitVec 2,
    disjointLabel a c → disjointLabel b c → disjointLabel (a ||| b) c := by decide +kernel

def labels : List (BitVec 2) := [0,1,2,3]

lemma mem_labels : ∀ a : BitVec 2, a ∈ labels := by decide +kernel

def words (tag : BitVec 2) : List (BitVec 8) :=
  ([[0x0, 0xf, 0xf0, 0xff],
    [0x0, 0x5, 0xa, 0xf, 0x50, 0x55, 0x5f, 0xa0, 0xaa, 0xaf, 0xf0, 0xf5, 0xfa, 0xff],
    [0x0, 0x3, 0xc, 0xf, 0x30, 0x33, 0x3f, 0xc0, 0xcc, 0xcf, 0xf0, 0xf3, 0xfc, 0xff],
    [0x0, 0x1, 0x2, 0x3, 0x4, 0x5, 0x7, 0x8, 0xa, 0xb, 0xc, 0xd, 0xe, 0xf,
     0x10, 0x11, 0x13, 0x15, 0x1f, 0x20, 0x22, 0x23, 0x2a, 0x2f, 0x30, 0x31,
     0x32, 0x33, 0x35, 0x37, 0x3a, 0x3b, 0x3f, 0x40, 0x44, 0x45, 0x4c, 0x4f,
     0x50, 0x51, 0x53, 0x54, 0x55, 0x57, 0x5c, 0x5d, 0x5f, 0x70, 0x73, 0x75,
     0x77, 0x7f, 0x80, 0x88, 0x8a, 0x8c, 0x8f, 0xa0, 0xa2, 0xa3, 0xa8, 0xaa,
     0xab, 0xac, 0xae, 0xaf, 0xb0, 0xb3, 0xba, 0xbb, 0xbf, 0xc0, 0xc4, 0xc5,
     0xc8, 0xca, 0xcc, 0xcd, 0xce, 0xcf, 0xd0, 0xd5, 0xdc, 0xdd, 0xdf, 0xe0,
     0xea, 0xec, 0xee, 0xef, 0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf7, 0xf8,
     0xfa, 0xfb, 0xfc, 0xfd, 0xfe, 0xff]] : List (List (BitVec 8))).getD tag.toNat []

set_option maxRecDepth 100000 in
lemma words_not {p : BitVec 2} {w : BitVec 8} (h : w ∈ words p) : ~~~w ∈ words p := by
  have certificate : labels.all (fun a => (words a).all (fun x => (words a).contains (~~~x))) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp certificate p (mem_labels p)) w h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
lemma words_op (d : Bool) {p q : BitVec 2} {w z : BitVec 8}
    (apart : disjointLabel p q) (hw : w ∈ words p) (hz : z ∈ words q) :
    sampleOp d w z ∈ words (p ||| q) := by
  have certificate : labels.all (fun a => labels.all (fun b =>
      if disjointLabel a b then
        (words a).all (fun x => (words b).all (fun y =>
          (words (a ||| b)).contains (x &&& y) && (words (a ||| b)).contains (x ||| y)))
      else true)) = true := by decide +kernel
  have check := List.all_eq_true.mp (List.all_eq_true.mp certificate p (mem_labels p)) q (mem_labels q)
  rw [ite_eq_left apart] at check
  have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp check w hw) z hz)
  cases d
  · exact List.contains_iff_mem.mp both.1
  · exact List.contains_iff_mem.mp both.2

lemma words_exclude : ∀ a : BitVec 2, (0x17 : BitVec 8) ∉ words a := by decide +kernel

abbrev Respects (pivot word : BitVec 8) : Prop :=
  ∀ i j : Fin 8, i.val / 4 = j.val / 4 →
    pivot.getLsbD i.val = pivot.getLsbD j.val → word.getLsbD i.val = word.getLsbD j.val

lemma respects_self (word : BitVec 8) : Respects word word := by
  intro i j context h
  exact h

lemma respects_zeroLabel {pivot word : BitVec 8} (h : word ∈ words 0) : Respects pivot word := by
  have constant : (words 0).all (fun w => decide (∀ i j : Fin 8,
      i.val / 4 = j.val / 4 → w.getLsbD i.val = w.getLsbD j.val)) = true := by decide +kernel
  have same := of_decide_eq_true (List.all_eq_true.mp constant word h)
  intro i j context _
  exact same i j context

set_option maxRecDepth 100000 in
lemma respects_excludes {pivot : BitVec 8} (h : pivot ∈ words 3) : ¬ Respects pivot 0x17 := by
  have certificate : (words 3).all (fun w => decide (¬ Respects w 0x17)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp certificate pivot h)

lemma respects_op (d : Bool) {pivot a b : BitVec 8} (ha : Respects pivot a) (hb : Respects pivot b) :
    Respects pivot (sampleOp d a b) := by
  intro i j context matchBits
  cases d <;> simp only [sampleOp, Bool.cond_true, Bool.cond_false,
    BitVec.getLsbD_and, BitVec.getLsbD_or, ha i j context matchBits, hb i j context matchBits]

lemma respects_not {pivot word : BitVec 8} (h : Respects pivot word) : Respects pivot (~~~word) := by
  intro i j context matchBits
  simp only [BitVec.getLsbD_not, decide_eq_true i.isLt, decide_eq_true j.isLt,
    Bool.true_and, h i j context matchBits]

lemma Live.respects {slice T k t : ℕ} {S : Finset ℕ} (trace : Live Z0 slice T k t S)
    (rows : Fin 8 → Fin 128) (pivot : BitVec 8)
    (seen : ∀ e, slice.testBit (rows e).val = true)
    (initial : ∀ a ∈ S, Respects pivot (samples rows a)) : Respects pivot (samples rows T) := by
  refine trace.preserves (fun a => Respects pivot (samples rows a)) ?_ ?_ initial
  · intro d a b ha hb
    rw [samples_op]
    exact respects_op d ha hb
  · intro a _ ha
    rw [samples_not _ _ seen]
    exact respects_not ha

lemma samples_zero (rows : Fin 8 → Fin 128) : samples rows 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [samples_bit _ _ _ hi]
  simp

lemma samples_mask {slice : ℕ} (rows : Fin 8 → Fin 128)
    (seen : ∀ e, slice.testBit (rows e).val = true) : samples rows slice = 255 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [samples_bit _ _ _ hi, seen]
  have ones : ∀ j : Fin 8, (255 : BitVec 8).getLsbD j.val = true := by decide
  exact (ones ⟨i, hi⟩).symm

abbrev Vertices := Finset (Fin 7)
abbrev PairRows := Fin 7 → Fin 7 → Fin 8 → Fin 128

def projection (i j : Fin 7) (tag : Vertices) : BitVec 2 :=
  (if i ∈ tag then 1 else 0) ||| (if j ∈ tag then 2 else 0)

lemma projection_zero {i j : Fin 7} {tag : Vertices} (hi : i ∉ tag) (hj : j ∉ tag) :
    projection i j tag = 0 := by simp [projection,hi,hj]

lemma projection_full {i j : Fin 7} {tag : Vertices} (hi : i ∈ tag) (hj : j ∈ tag) :
    projection i j tag = 3 := by simp [projection,hi,hj]

lemma projection_union (i j : Fin 7) (a b : Vertices) :
    projection i j (a ∪ b) = projection i j a ||| projection i j b := by
  by_cases ia : i ∈ a <;> by_cases ib : i ∈ b <;> by_cases ja : j ∈ a <;> by_cases jb : j ∈ b <;>
    simp [projection,Finset.mem_union,ia,ib,ja,jb]

lemma projection_apart {i j : Fin 7} {a b : Vertices} (hi : i ∈ a → i ∉ b) (hj : j ∈ a → j ∉ b) :
    disjointLabel (projection i j a) (projection i j b) := by
  by_cases ia : i ∈ a <;> by_cases ib : i ∈ b <;> by_cases ja : j ∈ a <;> by_cases jb : j ∈ b <;>
    simp_all [projection,disjointLabel]

def CliqueStock (rows : PairRows) (V : Vertices) (S : Finset ℕ) (label : ℕ → Vertices) : Prop :=
  (∀ w ∈ S, ∀ i ∈ V, ∀ j ∈ V, i < j → samples (rows i j) w ∈ words (projection i j (label w))) ∧
  (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i ∈ V, i ∈ label a → i ∉ label b)

def Conflicts (rows : PairRows) (V : Vertices) (T : ℕ) : Prop :=
  ∀ i ∈ V, ∀ j ∈ V, i < j → samples (rows i j) T = 0x17 ∨ samples (rows i j) T = 0xe8

lemma excludes_conflict {w : BitVec 8} (bad : w = 0x17 ∨ w = 0xe8) (p : BitVec 2) : w ∉ words p := by
  rcases bad with rfl | rfl
  · exact words_exclude p
  · intro good
    have negated := words_not good
    rw [show ~~~(0xe8 : BitVec 8) = 0x17 by decide] at negated
    exact words_exclude p negated

lemma respects_excludes_conflict {pivot w : BitVec 8} (good : pivot ∈ words 3)
    (bad : w = 0x17 ∨ w = 0xe8) : ¬ Respects pivot w := by
  rcases bad with rfl | rfl
  · exact respects_excludes good
  · intro possible
    have negated := respects_not possible
    rw [show ~~~(0xe8 : BitVec 8) = 0x17 by decide] at negated
    exact respects_excludes good negated

lemma Conflicts.restrict {rows : PairRows} {V W : Vertices} {T : ℕ}
    (h : Conflicts rows V T) (part : W ⊆ V) : Conflicts rows W T := by
  intro i hi j hj order
  exact h i (part hi) j (part hj) order

lemma CliqueStock.restrict {rows : PairRows} {V W : Vertices} {S U : Finset ℕ} {label : ℕ → Vertices}
    (h : CliqueStock rows V S label) (vertices : W ⊆ V) (wires : U ⊆ S) : CliqueStock rows W U label :=
  ⟨fun w hw i hi j hj => h.1 w (wires hw) i (vertices hi) j (vertices hj),
    fun a ha b hb different i hi => h.2 a (wires ha) b (wires hb) different i (vertices hi)⟩

lemma CliqueStock.replace {rows : PairRows} {V : Vertices} {U : Finset ℕ} {label : ℕ → Vertices} {w : ℕ}
    (h : CliqueStock rows V U label) (p : Vertices) (fresh : w ∉ U)
    (result : ∀ i ∈ V, ∀ j ∈ V, i < j → samples (rows i j) w ∈ words (projection i j p))
    (apart : ∀ a ∈ U, ∀ i ∈ V, i ∈ p → i ∉ label a) :
    CliqueStock rows V (insert w U) (Function.update label w p) := by
  constructor
  · intro a ha i hi j hj order
    rcases Finset.mem_insert.mp ha with eq | member
    · subst a
      simpa using result i hi j hj order
    · have distinct : a ≠ w := fun eq => fresh (eq ▸ member)
      simpa [Function.update_of_ne distinct] using h.1 a member i hi j hj order
  · intro a ha b hb ne i hi
    rcases Finset.mem_insert.mp ha with haEq | haU <;> rcases Finset.mem_insert.mp hb with hbEq | hbU
    · exact (ne (haEq.trans hbEq.symm)).elim
    · subst a
      simpa [Function.update_of_ne ne.symm] using apart b hbU i hi
    · subst b
      simp only [Function.update_of_ne ne, Function.update_self]
      intro inA inNew
      exact apart a haU i hi inNew inA
    · have first : a ≠ w := fun eq => fresh (eq ▸ haU)
      have second : b ≠ w := fun eq => fresh (eq ▸ hbU)
      simpa [Function.update_of_ne first, Function.update_of_ne second] using h.2 a haU b hbU ne i hi

lemma CliqueStock.incompatible {slice : ℕ} {rows : PairRows} {V : Vertices} {S : Finset ℕ} {label : ℕ → Vertices}
    (h : CliqueStock rows V S label) {w : ℕ} (hw : w ∈ S) {i j : Fin 7} (hi : i ∈ V) (hj : j ∈ V)
    (order : i < j) (wi : i ∈ label w) (wj : j ∈ label w) {T k t : ℕ}
    (seen : ∀ i j e, slice.testBit (rows i j e).val = true)
    (trace : Live Z0 slice T k t S) (conflict : Conflicts rows V T) : False := by
  let pivot := samples (rows i j) w
  have output := trace.respects (rows i j) pivot (seen i j) (by
    intro a ha
    by_cases same : w = a
    · subst a
      exact respects_self _
    · have good := h.1 a ha i hi j hj order
      rw [projection_zero (h.2 w hw a ha same i hi wi) (h.2 w hw a ha same j hj wj)] at good
      exact respects_zeroLabel good)
  have good := h.1 w hw i hi j hj order
  rw [projection_full wi wj] at good
  exact respects_excludes_conflict good (conflict i hi j hj order) output

lemma CliqueStock.reuse_removes_at_most_one {slice : ℕ} {rows : PairRows} {V : Vertices} {S : Finset ℕ} {label : ℕ → Vertices}
    (h : CliqueStock rows V S label) {w : ℕ} (hw : w ∈ S) {T k t : ℕ}
    (seen : ∀ i j e, slice.testBit (rows i j e).val = true)
    (trace : Live Z0 slice T k t S) (conflict : Conflicts rows V T) : (label w ∩ V).card ≤ 1 := by
  by_contra tooMany
  obtain ⟨i, hi, j, hj, different⟩ := Finset.one_lt_card.mp (show 1 < (label w ∩ V).card by omega)
  have ia := Finset.mem_inter.mp hi
  have ja := Finset.mem_inter.mp hj
  rcases lt_or_gt_of_ne different with ij | ji
  · exact h.incompatible hw ia.2 ja.2 ij ia.1 ja.1 seen trace conflict
  · exact h.incompatible hw ja.2 ia.2 ji ja.1 ia.1 seen trace conflict

lemma CliqueStock.prune {slice : ℕ} {rows : PairRows} {V : Vertices} {S : Finset ℕ} {label : ℕ → Vertices}
    (h : CliqueStock rows V S label) {a : ℕ} (ha : a ∈ S) (U : Finset ℕ) {T k t : ℕ}
    (seen : ∀ i j e, slice.testBit (rows i j e).val = true)
    (trace : Live Z0 slice T k t S) (conflict : Conflicts rows V T) :
    ∃ W ⊆ V, V.card ≤ W.card + (if a ∈ U then 1 else 0) ∧ (∀ i ∈ W, a ∈ U → i ∉ label a) := by
  by_cases reused : a ∈ U
  · refine ⟨V \ label a, Finset.sdiff_subset, ?_, ?_⟩
    · rw [ite_eq_left reused, Finset.card_sdiff]
      have small := h.reuse_removes_at_most_one ha seen trace conflict
      omega
    · intro i hi _
      exact (Finset.mem_sdiff.mp hi).2
  · exact ⟨V, Finset.Subset.refl V, by simp [reused], fun _ _ falseClaim => (reused falseClaim).elim⟩

lemma CliqueStock.operand_disjoint {rows : PairRows} {V W : Vertices} {S U : Finset ℕ} {label : ℕ → Vertices}
    (h : CliqueStock rows V S label) (vertices : W ⊆ V) (wires : U ⊆ S) {a : ℕ} (ha : a ∈ S)
    (forgotten : ∀ i ∈ W, a ∈ U → i ∉ label a) : ∀ w ∈ U, ∀ i ∈ W, i ∈ label a → i ∉ label w := by
  intro w hw i hi aHas
  by_cases distinct : a = w
  · subst w
    exact forgotten i hi hw
  · exact h.2 a ha w (wires hw) distinct i (vertices hi) aHas

lemma insert_loss (a : ℕ) (U : Finset ℕ) :
    (insert a U).card + (if a ∈ U then 1 else 0) = U.card + 1 := by
  by_cases reused : a ∈ U
  · simp [reused]
  · simp [reused,Finset.card_insert_of_notMem]

lemma clique_excludes_trace {slice : ℕ} {rows : PairRows} {V : Vertices} {T k t : ℕ} {S : Finset ℕ}
    (minimal : Min Z0 slice T k t S) (budget : k + 3 ≤ S.card + t + V.card)
    (initial : ∃ label, CliqueStock rows V S label) (conflict : Conflicts rows V T)
    (seen : ∀ i j e, slice.testBit (rows i j e).val = true) : False := by
  obtain ⟨trace, minimal⟩ := minimal
  induction trace generalizing V with
  | stop =>
    obtain ⟨label, before⟩ := initial
    have many : 1 < V.card := by
      simp at budget
      omega
    obtain ⟨i, hi, j, hj, diff⟩ := Finset.one_lt_card.mp many
    rcases lt_or_gt_of_ne diff with ij | ji
    · have good := before.1 T (by simp) i hi j hj ij
      exact excludes_conflict (conflict i hi j hj ij) _ good
    · have good := before.1 T (by simp) j hj i hi ji
      exact excludes_conflict (conflict j hj i hi ji) _ good
  | @un k t a U rest ih =>
    let out := a ^^^ slice
    have hu : Un slice a (insert a U) (insert out U) := ⟨U,rfl,rfl⟩
    have next := hu.min rest minimal
    have fresh : out ∉ U := fun h => hu.fresh rest minimal (sub_C _ _ (Finset.mem_insert_of_mem h))
    obtain ⟨label, before⟩ := initial
    have included : U ⊆ insert a U := Finset.subset_insert _ _
    obtain ⟨W, sub, count, forgotten⟩ := before.prune (show a ∈ insert a U from by simp) U seen (hu.live rest) conflict
    have remaining : k + 3 ≤ (insert out U).card + t + W.card := by
      rw [Finset.card_insert_of_notMem fresh]
      have countBefore := insert_loss a U
      omega
    have restStock := before.restrict sub included
    have after := restStock.replace (label a) fresh (by
      intro i hi j hj order
      change samples (rows i j) (a ^^^ slice) ∈ words (projection i j (label a))
      rw [samples_not _ _ (seen i j)]
      exact words_not (before.1 a (by simp) i (sub hi) j (sub hj) order))
      (before.operand_disjoint sub included (by simp) forgotten)
    exact ih remaining ⟨_,after⟩ (conflict.restrict sub) next.2

  | @bi k t d a b U different allow rest ih =>
    let out := op d a b
    have hu : Bi Z0 d a b (insert a (insert b U)) (insert out U) := ⟨different,U,rfl,rfl,allow⟩
    have next := hu.min rest minimal
    have fresh : out ∉ U := fun h => hu.fresh rest minimal
      (sub_C _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
    obtain ⟨label, before⟩ := initial
    have included : U ⊆ insert a (insert b U) := fun w hw => by simp [hw]
    have trace := hu.live rest
    have ha : a ∈ insert a (insert b U) := by simp
    have hb : b ∈ insert a (insert b U) := by simp
    obtain ⟨V1, sub1, count1, droppedA⟩ := before.prune ha U seen trace conflict
    have before1 := before.restrict sub1 (Finset.Subset.refl _)
    obtain ⟨W, sub2, count2, droppedB⟩ := before1.prune hb U seen trace (conflict.restrict sub1)
    have sub : W ⊆ V := sub2.trans sub1
    have remaining : k + 3 ≤ (insert out U).card + t + W.card := by
      rw [Finset.card_insert_of_notMem fresh]
      have lossA := insert_loss a (insert b U)
      have lossB := insert_loss b U
      have same : a ∈ insert b U ↔ a ∈ U := by simp [Finset.mem_insert,different]
      simp only [same] at lossA
      omega
    have apartA := before.operand_disjoint sub included ha (fun i hi => droppedA i (sub2 hi))
    have apartB := before.operand_disjoint sub included hb droppedB
    have restStock := before.restrict sub included
    have after := restStock.replace (label a ∪ label b) fresh (by
      intro i hi j hj order
      change samples (rows i j) (op d a b) ∈ words (projection i j (label a ∪ label b))
      rw [samples_op, projection_union]
      have differentLabels := projection_apart (before.2 a ha b hb different i (sub hi))
        (before.2 a ha b hb different j (sub hj))
      exact words_op d differentLabels (before.1 a ha i (sub hi) j (sub hj) order)
        (before.1 b hb i (sub hi) j (sub hj) order)) (by
      intro w hw i hi membership
      rcases Finset.mem_union.mp membership with aHas | bHas
      · exact apartA w hw i hi aHas
      · exact apartB w hw i hi bHas)
    exact ih remaining ⟨_,after⟩ (conflict.restrict sub) next.2

lemma CliqueStock.withConstants {slice : ℕ} {stock : Finset ℕ} {rows : PairRows} {V : Vertices} {label : ℕ → Vertices}
    (initial : CliqueStock rows V stock label)
    (seen : ∀ i j e, slice.testBit (rows i j e).val = true) :
    ∃ extended, CliqueStock rows V (insert 0 (insert slice stock)) extended := by
  let extended (a : ℕ) := if a ∈ stock then label a else ∅
  refine ⟨extended, ?_, ?_⟩
  · intro a ha i hi j hj order
    by_cases input : a ∈ stock
    · simpa [extended, input] using initial.1 a input i hi j hj order
    · have constant : a = 0 ∨ a = slice := by
        rcases Finset.mem_insert.mp ha with eq | rest
        · exact Or.inl eq
        · exact Or.inr ((Finset.mem_insert.mp rest).resolve_right input)
      rw [show extended a = ∅ by simp [extended, input],
        projection_zero (Finset.notMem_empty _) (Finset.notMem_empty _)]
      rcases constant with rfl | rfl
      · rw [samples_zero]
        decide
      · rw [samples_mask _ (seen i j)]
        decide
  · intro a _ b _ apart i hi
    by_cases first : a ∈ stock <;> by_cases second : b ∈ stock
    · simpa [extended, first, second] using initial.2 a first b second apart i hi
    · simp [extended, first, second]
    · simp [extended, first, second]
    · simp [extended, first, second]

def projected (cut : ℕ) (S : Set ℕ) : Set ℕ := C cut ((fun w => w &&& cut) '' S)

lemma projected_mem {cut w : ℕ} {S : Set ℕ} (h : w ∈ S) : w &&& cut ∈ projected cut S :=
  Or.inl ⟨w, h, rfl⟩

lemma projected_insert (cut w : ℕ) (S : Set ℕ) :
    projected cut (insert w S) ⊆ insert (w &&& cut) (projected cut S) := by
  rintro x (⟨u, hu, rfl⟩ | hx)
  rcases Set.mem_insert_iff.mp hu with rfl | hu
  · exact Or.inl rfl
  · exact Or.inr (projected_mem hu)
  · exact Or.inr (Or.inr hx)

lemma mask_op (d : Bool) (a b cut : ℕ) : (op d a b) &&& cut = op d (a &&& cut) (b &&& cut) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : cut.testBit i <;>
    simp [op, Nat.testBit_and, Nat.testBit_or, ha, hb, hc]

lemma mask_absorb (cut a : ℕ) : cut &&& (a &&& cut) = a &&& cut ∧ cut ||| (a &&& cut) = cut := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    cases ha : a.testBit i <;> cases hc : cut.testBit i <;> simp [ha, hc]

def fixedAt (cut w : ℕ) : Prop := w &&& cut = 0 ∨ w &&& cut = cut

lemma fixedAt_mem {cut w : ℕ} {S : Set ℕ} (h : fixedAt cut w) : w &&& cut ∈ projected cut S := by
  rcases h with h | h <;> rw [h] <;> exact Or.inr (by simp)

lemma fixedNot {m cut a : ℕ} (hc : cut &&& m = cut) (h : fixedAt cut a) : fixedAt cut (a ^^^ m) := by
  rw [fixedAt, and_neg hc]
  rcases h with h | h <;> simp [h]

lemma couldSkipNot {m cut a : ℕ} {S : Set ℕ} (hc : cut &&& m = cut) (h : fixedAt cut a) :
    (a ^^^ m) &&& cut ∈ projected cut S := fixedAt_mem (fixedNot hc h)

lemma couldSkipBin {cut a b : ℕ} {S : Set ℕ} (d : Bool) (ha : a ∈ S) (hb : b ∈ S)
    (hf : fixedAt cut a ∨ fixedAt cut b) : (op d a b) &&& cut ∈ projected cut S := by
  rw [mask_op]
  have ma := projected_mem (cut := cut) ha
  have mb := projected_mem (cut := cut) hb
  have zero : 0 ∈ projected cut S := Or.inr (by simp)
  have full : cut ∈ projected cut S := Or.inr (by simp)
  have ca := mask_absorb cut a
  have cb := mask_absorb cut b
  rcases hf with (hf | hf) | (hf | hf) <;> cases d
  · simpa [op, hf] using zero
  · simpa [op, hf] using mb
  · simpa [op, hf, cb.1] using mb
  · simpa [op, hf, cb.2] using full
  · simpa [op, hf] using zero
  · simpa [op, hf] using ma
  · rwa [op, Bool.cond_false, hf, Nat.and_comm (a &&& cut) cut, ca.1]
  · rwa [op, Bool.cond_true, hf, Nat.or_comm (a &&& cut) cut, ca.2]

lemma projected_skip {cut w : ℕ} {S : Set ℕ} (h : w &&& cut ∈ projected cut S) :
    projected cut (insert w S) ⊆ projected cut S := by
  intro x hx
  rcases projected_insert cut w S hx with rfl | hx
  · exact h
  · exact hx

lemma Sol.project {m cut T q : ℕ} {S : Set ℕ} (h : Sol Z0 m T q S) (hc : cut &&& m = cut) :
    Sol Z0 cut (T &&& cut) q (projected cut S) := by
  induction h with
  | done found => exact .done (projected_mem found)
  | @un q S a ha _ ih =>
    exact .un (projected_mem ha) (ih.mono le_rfl (by simpa only [and_neg hc] using projected_insert cut (a ^^^ m) S))
  | @bi q S d a b ha hb _ _ ih =>
    exact .bi (projected_mem ha) (projected_mem hb) (al0 d _ _)
      (ih.mono le_rfl (by simpa only [mask_op] using projected_insert cut (op d a b) S))

def agreesAt (r s a : ℕ) : Prop := a.testBit r = a.testBit s

lemma agreesNot {m r s a : ℕ} (hm : agreesAt r s m) (ha : agreesAt r s a) : agreesAt r s (a ^^^ m) := by
  unfold agreesAt at *
  simp [ha, hm]

lemma agreesBin {r s a b : ℕ} (d : Bool) (ha : agreesAt r s a) (hb : agreesAt r s b) :
    agreesAt r s (op d a b) := by
  unfold agreesAt at *
  simp [op_bit, ha, hb]

lemma Sol.projectAfterFirst {m cut T q r s : ℕ} {S : Set ℕ} (h : Sol Z0 m T q S)
    (hc : cut &&& m = cut) (hm : agreesAt r s m) (ht : ¬ agreesAt r s T)
    (hfixed : ¬ fixedAt cut T) (hs : ∀ w ∈ S, agreesAt r s w ∨ fixedAt cut w) :
    ∃ q', q' + 1 ≤ q ∧ Sol Z0 cut (T &&& cut) q' (projected cut S) := by
  induction h with
  | done found => exact False.elim ((hs T found).elim ht hfixed)
  | @un n U a ha rest ih =>
    by_cases same : agreesAt r s a
    · have hnew : ∀ w ∈ insert (a ^^^ m) U, agreesAt r s w ∨ fixedAt cut w := by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact Or.inl (agreesNot hm same)
        · exact hs w hw
      obtain ⟨k, hk, rest'⟩ := ih hnew
      exact ⟨k+1, by omega, .un (projected_mem ha)
        (rest'.mono le_rfl (by simpa only [and_neg hc] using projected_insert cut (a ^^^ m) U))⟩
    · have ready := couldSkipNot (S := U) hc ((hs a ha).resolve_left same)
      exact ⟨n, le_rfl, (rest.project hc).mono le_rfl (projected_skip ready)⟩
  | @bi n U d a b ha hb _ rest ih =>
    by_cases both : agreesAt r s a ∧ agreesAt r s b
    · have hnew : ∀ w ∈ insert (op d a b) U, agreesAt r s w ∨ fixedAt cut w := by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact Or.inl (agreesBin d both.1 both.2)
        · exact hs w hw
      obtain ⟨k,hk,rest'⟩ := ih hnew
      exact ⟨k+1, by omega, .bi (projected_mem ha) (projected_mem hb) (al0 d _ _)
        (rest'.mono le_rfl (by simpa only [mask_op] using projected_insert cut (op d a b) U))⟩
    · have fixed : fixedAt cut a ∨ fixedAt cut b := by
        rcases hs a ha with sameA | fixedA
        · exact Or.inr ((hs b hb).resolve_left (fun sameB => both ⟨sameA, sameB⟩))
        · exact Or.inl fixedA
      exact ⟨n, le_rfl, (rest.project hc).mono le_rfl (projected_skip (couldSkipBin d ha hb fixed))⟩

lemma fixedAtFirstBin {cut a b : ℕ} (d : Bool)
    (absorbs : a &&& cut = (bif d then cut else 0) ∨ b &&& cut = (bif d then cut else 0)) :
    fixedAt cut (op d a b) := by
  rw [fixedAt, mask_op]
  have ca := mask_absorb cut a
  have cb := mask_absorb cut b
  rcases absorbs with ha | hb <;> cases d
  · exact Or.inl (by simp [op, ha])
  · exact Or.inr (by simpa [op, ha] using cb.2)
  · exact Or.inl (by simp [op, hb])
  · exact Or.inr (by simpa [op, hb, Nat.or_comm (a &&& cut) cut] using ca.2)

lemma Sol.projectTwo {m T q r s pivot : ℕ} {S : Set ℕ} (h : Sol Z0 m T q S)
    (cut : Bool → ℕ) (sub : ∀ b, cut b &&& m = cut b)
    (lo : pivot &&& cut false = 0) (hi : pivot &&& cut true = cut true)
    (hm : agreesAt r s m) (ht : ¬ agreesAt r s T) (notFixed : ∀ b, ¬ fixedAt (cut b) T)
    (hs : ∀ w ∈ S, agreesAt r s w ∨ w = pivot) :
    ∃ b q', q' + 2 ≤ q ∧ Sol Z0 (cut b) (T &&& cut b) q' (projected (cut b) S) := by
  have pivotFixed : ∀ b, fixedAt (cut b) pivot := fun b => by
    cases b
    · exact Or.inl lo
    · exact Or.inr hi
  induction h with
  | done found =>
    rcases hs T found with same | rfl
    · exact False.elim (ht same)
    · exact False.elim (notFixed false (pivotFixed false))
  | @un n U a ha rest ih =>
    by_cases same : agreesAt r s a
    · have allowed : ∀ w ∈ insert (a ^^^ m) U, agreesAt r s w ∨ w = pivot := by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact Or.inl (agreesNot hm same)
        · exact hs w hw
      obtain ⟨b,k,hk,rest'⟩ := ih allowed
      exact ⟨b,k+1,by omega,.un (projected_mem ha)
        (rest'.mono le_rfl (by simpa only [and_neg (sub b)] using projected_insert (cut b) (a ^^^ m) U))⟩
    · have fixed : fixedAt (cut false) (a ^^^ m) := by
        rw [(hs a ha).resolve_left same]
        exact fixedNot (sub false) (pivotFixed false)
      have allowed : ∀ w ∈ insert (a ^^^ m) U, agreesAt r s w ∨ fixedAt (cut false) w := by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact Or.inr fixed
        · exact (hs w hw).imp_right (fun (e : w = pivot) => by simpa only [e] using pivotFixed false)
      obtain ⟨k,hk,rest'⟩ := rest.projectAfterFirst (sub false) hm ht (notFixed false) allowed
      exact ⟨false,k,by omega,rest'.mono le_rfl (projected_skip (fixedAt_mem fixed))⟩
  | @bi n U d a b ha hb _ rest ih =>
    by_cases same : agreesAt r s a ∧ agreesAt r s b
    · have allowed : ∀ w ∈ insert (op d a b) U, agreesAt r s w ∨ w = pivot := by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact Or.inl (agreesBin d same.1 same.2)
        · exact hs w hw
      obtain ⟨v,k,hk,rest'⟩ := ih allowed
      exact ⟨v,k+1,by omega,.bi (projected_mem ha) (projected_mem hb) (al0 d _ _)
        (rest'.mono le_rfl (by simpa only [mask_op] using projected_insert (cut v) (op d a b) U))⟩
    · have chosen : a = pivot ∨ b = pivot := by
        rcases hs a ha with h | h
        · exact Or.inr ((hs b hb).resolve_left (fun e => same ⟨h,e⟩))
        · exact Or.inl h
      have pick : pivot &&& cut d = (bif d then cut d else 0) := by cases d <;> assumption
      have fixed : fixedAt (cut d) (op d a b) := fixedAtFirstBin d (chosen.imp
        (fun e => by simpa only [e] using pick) (fun e => by simpa only [e] using pick))
      have allowed : ∀ w ∈ insert (op d a b) U, agreesAt r s w ∨ fixedAt (cut d) w := by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact Or.inr fixed
        · exact (hs w hw).imp_right (fun (e : w = pivot) => by simpa only [e] using pivotFixed d)
      obtain ⟨k,hk,rest'⟩ := rest.projectAfterFirst (sub d) hm ht (notFixed d) allowed
      exact ⟨d,k,by omega,rest'.mono le_rfl (projected_skip (fixedAt_mem fixed))⟩

def wordStock (m : ℕ) (axes : Finset (Fin 7)) : Finset ℕ := axes.image fun i => raw i &&& m

def axisStock (m : ℕ) (axes : Finset (Fin 7)) : Set ℕ := C m (wordStock m axes : Set ℕ)

lemma rootStock : axisStock mask Finset.univ = C mask (stock : Set ℕ) := by
  simp [axisStock, wordStock, stock, rawFits]

lemma axisStockCompare {m r s : ℕ} {axes : Finset (Fin 7)} (pivot : Fin 7)
    (hm : agreesAt r s m)
    (known : ∀ i ∈ axes, agreesAt r s (raw i &&& m) ∨ raw i &&& m = raw pivot &&& m) :
    ∀ w ∈ axisStock m axes, agreesAt r s w ∨ w = raw pivot &&& m := by
  intro w hw
  rcases hw with input | constant
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp input
    exact known i hi
  · have h : w = 0 ∨ w = m := by simpa using constant
    rcases h with rfl | rfl
    · exact Or.inl (by simp [agreesAt])
    · exact Or.inl hm

lemma projectAxisStock (m cut : ℕ) (axes : Finset (Fin 7)) (p : Fin 7)
    (hc : cut &&& m = cut) (hp : fixedAt cut (raw p)) :
    projected cut (axisStock m axes) ⊆ axisStock cut (axes.erase p) := by
  rintro w (⟨w', hw', rfl⟩ | hc')
  · rcases hw' with input | constant
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp input
      have assoc : (raw i &&& m) &&& cut = raw i &&& cut := by
        rw [Nat.and_assoc, Nat.and_comm m cut, hc]
      change ((raw i &&& m) &&& cut) ∈ axisStock cut (axes.erase p)
      rw [assoc]
      by_cases eq : i = p
      · subst i
        exact Or.inr (by simpa [fixedAt] using hp)
      · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨eq, hi⟩))
    · have h : w' = 0 ∨ w' = m := by simpa using constant
      apply Or.inr
      change (w' &&& cut) ∈ ({0, cut} : Set ℕ)
      rcases h with zero | full
      · rw [zero, Nat.zero_and]
        simp
      · rw [full, Nat.and_comm m cut, hc]
        simp
  · exact Or.inr hc'

lemma projectedCliqueLowerActive (slice T : ℕ) (inputs required : Finset ℕ)
    (sensitive : ∀ w ∈ required, ∃ r s : Fin 128,
        T.testBit r.val ≠ T.testBit s.val ∧ slice.testBit r.val = true ∧ slice.testBit s.val = true ∧
        ∀ other ∈ inputs, other ≠ w → other.testBit r.val = other.testBit s.val)
    (rows : PairRows) (V : Vertices) (initial : ∃ label, CliqueStock rows V inputs label)
    (conflict : Conflicts rows V T) (seen : ∀ i j e, slice.testBit (rows i j e).val = true)
    (bound : ℕ) (solution : Sol Z0 slice T bound (C slice (inputs : Set ℕ))) : V.card + required.card - 2 ≤ bound := by
  classical
  let available := C slice (inputs : Set ℕ)
  have possible : ∃ n, Sol Z0 slice T n available := ⟨bound, solution⟩
  have least := Nat.find_min' possible solution
  obtain ⟨k, below, t, S, fromInput, trace⟩ := (Nat.find_spec possible).live
  have minimum : Min Z0 slice T k t S := by
    refine ⟨trace, fun n smaller shorter => Nat.find_min possible (by omega) (shorter.mono le_rfl ?_)⟩
    rintro a (ha | hm)
    · exact fromInput ha
    · exact Or.inr hm
  have serves : required ⊆ S := by
    intro w hw
    by_contra missing
    obtain ⟨r,s,different,bitR,bitS,agree⟩ := sensitive w hw
    apply different
    refine trace.preserves (fun a => a.testBit r.val = a.testBit s.val) ?_ ?_ ?_
    · intro d a b ha hb
      simp only [op_bit, ha, hb]
    · intro a _ ha
      simp only [Nat.testBit_xor, bitR, bitS, ha]
    · intro a ha
      rcases fromInput ha with input | constant
      · exact agree a input (fun e => missing (e ▸ ha))
      · have constant' : a = 0 ∨ a = slice := by simpa using constant
        rcases constant' with rfl | rfl
        · simp
        · rw [bitR, bitS]
  have support := Finset.card_le_card serves
  by_contra impossible
  have budget : k + 3 ≤ S.card + t + V.card := by omega
  have included : S ⊆ insert 0 (insert slice inputs) := by
    intro a ha
    rcases fromInput ha with input | constant
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem input)
    · have constant' : a = 0 ∨ a = slice := by simpa using constant
      rcases constant' with rfl | rfl <;> simp
  obtain ⟨label, tagged⟩ := initial
  obtain ⟨extended, allInputs⟩ := tagged.withConstants seen
  exact clique_excludes_trace minimum budget ⟨extended, allInputs.restrict (Finset.Subset.refl _) included⟩ conflict seen

def table : ℕ := 340282366524794019410669833180961308672

namespace RootNN
def slice : ℕ := 0x11111111111111111111111111111111
def axes : Finset (Fin 7) := ([2, 3, 4, 5, 6] : List (Fin 7)).toFinset

def required : Finset (Fin 7) := ([2, 3, 4, 5, 6] : List (Fin 7)).toFinset
def selected : Vertices := ([2, 4, 5, 6] : List (Fin 7)).toFinset
def label (w : ℕ) : Vertices := axes.filter fun i => raw i &&& slice = w

def rows (i j : Fin 7) (e : Fin 8) : Fin 128 :=
  let entries : List ((Fin 7 × Fin 7) × List (Fin 128)) := [((2, 4), [64, 68, 80, 84, 96, 100, 112, 116]),
    ((2, 5), [64, 68, 96, 100, 80, 84, 112, 116]),
    ((2, 6), [32, 36, 96, 100, 48, 52, 112, 116]),
    ((4, 5), [64, 80, 96, 112, 68, 84, 100, 116]),
    ((4, 6), [32, 48, 96, 112, 44, 60, 108, 124]),
    ((5, 6), [16, 48, 80, 112, 28, 60, 92, 124])]
  (((entries.find? (fun entry => entry.1 == (i,j))).map Prod.snd).getD []).getD e.val 0

def low (i : Fin 7) : Fin 128 := ([0, 0, 48, 48, 36, 20, 8] : List (Fin 128)).getD i.val 0
def high (i : Fin 7) : Fin 128 := ([0, 0, 52, 56, 52, 52, 72] : List (Fin 128)).getD i.val 0

set_option maxRecDepth 100000 in
lemma requiredChanges : ∀ w ∈ wordStock slice required, ∃ r s : Fin 128,
    (table &&& slice).testBit r.val ≠ (table &&& slice).testBit s.val ∧
    slice.testBit r.val = true ∧ slice.testBit s.val = true ∧
    ∀ other ∈ wordStock slice axes, other ≠ w → other.testBit r.val = other.testBit s.val := by
  have check : ∀ (i : Fin 7), i ∈ required →
      (table &&& slice).testBit (low i).val ≠ (table &&& slice).testBit (high i).val ∧
      slice.testBit (low i).val = true ∧ slice.testBit (high i).val = true ∧
      ∀ j ∈ axes, j ≠ i → (raw j &&& slice).testBit (low i).val = (raw j &&& slice).testBit (high i).val := by
    decide +kernel
  intro w hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨changes, onLow, onHigh, rest⟩ := check i hi
  refine ⟨low i, high i, changes, onLow, onHigh, ?_⟩
  intro other ho different
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ho
  exact rest j hj (fun eq => different (by rw [eq]))

set_option maxRecDepth 100000 in
lemma inputsTagged : ∃ f, CliqueStock rows selected (wordStock slice axes) f := by
  have check : ∀ (i j w : Fin 7), w ∈ axes → i ∈ selected → j ∈ selected → i < j →
      samples (rows i j) (raw w &&& slice) ∈ words (projection i j (label (raw w &&& slice))) := by
    decide +kernel
  refine ⟨label, ?_, ?_⟩
  · intro w hw i hi j hj order
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    exact check i j k hk hi hj order
  · intro a _ b _ different i _ ina inb
    exact different ((Finset.mem_filter.mp ina).2.symm.trans (Finset.mem_filter.mp inb).2)

set_option maxRecDepth 100000 in
lemma lower (bound : ℕ) (h : Sol Z0 slice (table &&& slice) bound (axisStock slice axes)) : 7 ≤ bound := by
  have conflict : Conflicts rows selected (table &&& slice) := by unfold Conflicts; decide +kernel
  have seen : ∀ i j e, slice.testBit (rows i j e).val = true := by decide +kernel
  have hsize : selected.card + (wordStock slice required).card - 2 = 7 := by decide
  have result := projectedCliqueLowerActive slice (table &&& slice) (wordStock slice axes)
    (wordStock slice required) requiredChanges rows selected inputsTagged conflict seen bound h
  simpa only [hsize] using result
end RootNN

namespace RootNY
def slice : ℕ := 0x44444444444444444444444444444444
def axes : Finset (Fin 7) := ([2, 3, 4, 5, 6] : List (Fin 7)).toFinset

def required : Finset (Fin 7) := ([2, 3, 4, 5, 6] : List (Fin 7)).toFinset
def selected : Vertices := ([3, 4, 5, 6] : List (Fin 7)).toFinset
def label (w : ℕ) : Vertices := axes.filter fun i => raw i &&& slice = w

def rows (i j : Fin 7) (e : Fin 8) : Fin 128 :=
  let entries : List ((Fin 7 × Fin 7) × List (Fin 128)) := [((3, 4), [34, 42, 50, 58, 98, 106, 114, 122]),
    ((3, 5), [18, 26, 50, 58, 70, 78, 102, 110]),
    ((3, 6), [34, 42, 98, 106, 50, 58, 114, 122]),
    ((4, 5), [14, 30, 46, 62, 70, 86, 102, 118]),
    ((4, 6), [34, 50, 98, 114, 46, 62, 110, 126]),
    ((5, 6), [6, 38, 70, 102, 30, 62, 94, 126])]
  (((entries.find? (fun entry => entry.1 == (i,j))).map Prod.snd).getD []).getD e.val 2

def low (i : Fin 7) : Fin 128 := ([2, 2, 50, 50, 38, 22, 10] : List (Fin 128)).getD i.val 2
def high (i : Fin 7) : Fin 128 := ([2, 2, 54, 58, 54, 54, 74] : List (Fin 128)).getD i.val 2

set_option maxRecDepth 100000 in
lemma requiredChanges : ∀ w ∈ wordStock slice required, ∃ r s : Fin 128,
    (table &&& slice).testBit r.val ≠ (table &&& slice).testBit s.val ∧
    slice.testBit r.val = true ∧ slice.testBit s.val = true ∧
    ∀ other ∈ wordStock slice axes, other ≠ w → other.testBit r.val = other.testBit s.val := by
  have check : ∀ (i : Fin 7), i ∈ required →
      (table &&& slice).testBit (low i).val ≠ (table &&& slice).testBit (high i).val ∧
      slice.testBit (low i).val = true ∧ slice.testBit (high i).val = true ∧
      ∀ j ∈ axes, j ≠ i → (raw j &&& slice).testBit (low i).val = (raw j &&& slice).testBit (high i).val := by
    decide +kernel
  intro w hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨changes, onLow, onHigh, rest⟩ := check i hi
  refine ⟨low i, high i, changes, onLow, onHigh, ?_⟩
  intro other ho different
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ho
  exact rest j hj (fun eq => different (by rw [eq]))

set_option maxRecDepth 100000 in
lemma inputsTagged : ∃ f, CliqueStock rows selected (wordStock slice axes) f := by
  have check : ∀ (i j w : Fin 7), w ∈ axes → i ∈ selected → j ∈ selected → i < j →
      samples (rows i j) (raw w &&& slice) ∈ words (projection i j (label (raw w &&& slice))) := by
    decide +kernel
  refine ⟨label, ?_, ?_⟩
  · intro w hw i hi j hj order
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    exact check i j k hk hi hj order
  · intro a _ b _ different i _ ina inb
    exact different ((Finset.mem_filter.mp ina).2.symm.trans (Finset.mem_filter.mp inb).2)

set_option maxRecDepth 100000 in
lemma lower (bound : ℕ) (h : Sol Z0 slice (table &&& slice) bound (axisStock slice axes)) : 7 ≤ bound := by
  have conflict : Conflicts rows selected (table &&& slice) := by unfold Conflicts; decide +kernel
  have seen : ∀ i j e, slice.testBit (rows i j e).val = true := by decide +kernel
  have hsize : selected.card + (wordStock slice required).card - 2 = 7 := by decide
  have result := projectedCliqueLowerActive slice (table &&& slice) (wordStock slice axes)
    (wordStock slice required) requiredChanges rows selected inputsTagged conflict seen bound h
  simpa only [hsize] using result
end RootNY

namespace RootN
def slice : ℕ := 0x55555555555555555555555555555555
def axes : Finset (Fin 7) := ([1, 2, 3, 4, 5, 6] : List (Fin 7)).toFinset

def pivot : Fin 7 := 1
lemma agree : agreesAt 80 82 slice := by unfold agreesAt; decide
lemma changeBit : ¬ agreesAt 80 82 (table &&& slice) := by unfold agreesAt; decide
lemma compareInputs : ∀ w ∈ axisStock slice axes, agreesAt 80 82 w ∨ w = raw pivot &&& slice :=
  axisStockCompare pivot agree (by unfold agreesAt; decide +kernel)

lemma lower (bound : ℕ) (h : Sol Z0 slice (table &&& slice) bound (axisStock slice axes)) : 9 ≤ bound := by
  let cut := fun b : Bool => bif b then RootNY.slice else RootNN.slice
  obtain ⟨b, count, saves, solution⟩ := h.projectTwo
    (pivot := raw pivot &&& slice) cut (by decide) (by decide) (by decide)
    agree changeBit (by unfold fixedAt; decide) compareInputs
  cases b
  · change Sol Z0 RootNN.slice ((table &&& slice) &&& RootNN.slice) count
      (projected RootNN.slice (axisStock slice axes)) at solution
    have subset : RootNN.slice &&& slice = RootNN.slice := by decide
    have commute : slice &&& RootNN.slice = RootNN.slice := by rw [Nat.and_comm, subset]
    have stockEq : axes.erase pivot = RootNN.axes := by decide
    have translated := solution.mono le_rfl
      (projectAxisStock slice RootNN.slice axes pivot subset (by unfold fixedAt; decide))
    rw [stockEq] at translated
    have childFloor := RootNN.lower count (by simpa only [Nat.and_assoc, commute] using translated)
    omega
  · change Sol Z0 RootNY.slice ((table &&& slice) &&& RootNY.slice) count
      (projected RootNY.slice (axisStock slice axes)) at solution
    have subset : RootNY.slice &&& slice = RootNY.slice := by decide
    have commute : slice &&& RootNY.slice = RootNY.slice := by rw [Nat.and_comm, subset]
    have stockEq : axes.erase pivot = RootNY.axes := by decide
    have translated := solution.mono le_rfl
      (projectAxisStock slice RootNY.slice axes pivot subset (by unfold fixedAt; decide))
    rw [stockEq] at translated
    have childFloor := RootNY.lower count (by simpa only [Nat.and_assoc, commute] using translated)
    omega
end RootN

namespace RootYN
def slice : ℕ := 0x22222222222222222222222222222222
def axes : Finset (Fin 7) := ([2, 3, 4, 5, 6] : List (Fin 7)).toFinset

def required : Finset (Fin 7) := ([2, 3, 4, 5, 6] : List (Fin 7)).toFinset
def selected : Vertices := ([3, 4, 5, 6] : List (Fin 7)).toFinset
def label (w : ℕ) : Vertices := axes.filter fun i => raw i &&& slice = w

def rows (i j : Fin 7) (e : Fin 8) : Fin 128 :=
  let entries : List ((Fin 7 × Fin 7) × List (Fin 128)) := [((3, 4), [33, 41, 49, 57, 69, 77, 85, 93]),
    ((3, 5), [17, 25, 49, 57, 81, 89, 113, 121]),
    ((3, 6), [17, 25, 81, 89, 49, 57, 113, 121]),
    ((4, 5), [13, 29, 45, 61, 69, 85, 101, 117]),
    ((4, 6), [5, 21, 69, 85, 45, 61, 109, 125]),
    ((5, 6), [17, 49, 81, 113, 29, 61, 93, 125])]
  (((entries.find? (fun entry => entry.1 == (i,j))).map Prod.snd).getD []).getD e.val 1

def low (i : Fin 7) : Fin 128 := ([1, 1, 49, 49, 37, 21, 9] : List (Fin 128)).getD i.val 1
def high (i : Fin 7) : Fin 128 := ([1, 1, 53, 57, 53, 53, 73] : List (Fin 128)).getD i.val 1

set_option maxRecDepth 100000 in
lemma requiredChanges : ∀ w ∈ wordStock slice required, ∃ r s : Fin 128,
    (table &&& slice).testBit r.val ≠ (table &&& slice).testBit s.val ∧
    slice.testBit r.val = true ∧ slice.testBit s.val = true ∧
    ∀ other ∈ wordStock slice axes, other ≠ w → other.testBit r.val = other.testBit s.val := by
  have check : ∀ (i : Fin 7), i ∈ required →
      (table &&& slice).testBit (low i).val ≠ (table &&& slice).testBit (high i).val ∧
      slice.testBit (low i).val = true ∧ slice.testBit (high i).val = true ∧
      ∀ j ∈ axes, j ≠ i → (raw j &&& slice).testBit (low i).val = (raw j &&& slice).testBit (high i).val := by
    decide +kernel
  intro w hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨changes, onLow, onHigh, rest⟩ := check i hi
  refine ⟨low i, high i, changes, onLow, onHigh, ?_⟩
  intro other ho different
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ho
  exact rest j hj (fun eq => different (by rw [eq]))

set_option maxRecDepth 100000 in
lemma inputsTagged : ∃ f, CliqueStock rows selected (wordStock slice axes) f := by
  have check : ∀ (i j w : Fin 7), w ∈ axes → i ∈ selected → j ∈ selected → i < j →
      samples (rows i j) (raw w &&& slice) ∈ words (projection i j (label (raw w &&& slice))) := by
    decide +kernel
  refine ⟨label, ?_, ?_⟩
  · intro w hw i hi j hj order
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    exact check i j k hk hi hj order
  · intro a _ b _ different i _ ina inb
    exact different ((Finset.mem_filter.mp ina).2.symm.trans (Finset.mem_filter.mp inb).2)

set_option maxRecDepth 100000 in
lemma lower (bound : ℕ) (h : Sol Z0 slice (table &&& slice) bound (axisStock slice axes)) : 7 ≤ bound := by
  have conflict : Conflicts rows selected (table &&& slice) := by unfold Conflicts; decide +kernel
  have seen : ∀ i j e, slice.testBit (rows i j e).val = true := by decide +kernel
  have hsize : selected.card + (wordStock slice required).card - 2 = 7 := by decide
  have result := projectedCliqueLowerActive slice (table &&& slice) (wordStock slice axes)
    (wordStock slice required) requiredChanges rows selected inputsTagged conflict seen bound h
  simpa only [hsize] using result
end RootYN

namespace RootYY
def slice : ℕ := 0x88888888888888888888888888888888
def axes : Finset (Fin 7) := ([2, 3, 4, 5, 6] : List (Fin 7)).toFinset

def required : Finset (Fin 7) := ([2, 3, 4, 5, 6] : List (Fin 7)).toFinset
def selected : Vertices := ([3, 4, 5, 6] : List (Fin 7)).toFinset
def label (w : ℕ) : Vertices := axes.filter fun i => raw i &&& slice = w

def rows (i j : Fin 7) (e : Fin 8) : Fin 128 :=
  let entries : List ((Fin 7 × Fin 7) × List (Fin 128)) := [((3, 4), [35, 43, 51, 59, 71, 79, 87, 95]),
    ((3, 5), [19, 27, 51, 59, 71, 79, 103, 111]),
    ((3, 6), [7, 15, 71, 79, 51, 59, 115, 123]),
    ((4, 5), [15, 31, 47, 63, 71, 87, 103, 119]),
    ((4, 6), [7, 23, 71, 87, 47, 63, 111, 127]),
    ((5, 6), [7, 39, 71, 103, 31, 63, 95, 127])]
  (((entries.find? (fun entry => entry.1 == (i,j))).map Prod.snd).getD []).getD e.val 3

def low (i : Fin 7) : Fin 128 := ([3, 3, 51, 51, 39, 23, 11] : List (Fin 128)).getD i.val 3
def high (i : Fin 7) : Fin 128 := ([3, 3, 55, 59, 55, 55, 75] : List (Fin 128)).getD i.val 3

set_option maxRecDepth 100000 in
lemma requiredChanges : ∀ w ∈ wordStock slice required, ∃ r s : Fin 128,
    (table &&& slice).testBit r.val ≠ (table &&& slice).testBit s.val ∧
    slice.testBit r.val = true ∧ slice.testBit s.val = true ∧
    ∀ other ∈ wordStock slice axes, other ≠ w → other.testBit r.val = other.testBit s.val := by
  have check : ∀ (i : Fin 7), i ∈ required →
      (table &&& slice).testBit (low i).val ≠ (table &&& slice).testBit (high i).val ∧
      slice.testBit (low i).val = true ∧ slice.testBit (high i).val = true ∧
      ∀ j ∈ axes, j ≠ i → (raw j &&& slice).testBit (low i).val = (raw j &&& slice).testBit (high i).val := by
    decide +kernel
  intro w hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨changes, onLow, onHigh, rest⟩ := check i hi
  refine ⟨low i, high i, changes, onLow, onHigh, ?_⟩
  intro other ho different
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ho
  exact rest j hj (fun eq => different (by rw [eq]))

set_option maxRecDepth 100000 in
lemma inputsTagged : ∃ f, CliqueStock rows selected (wordStock slice axes) f := by
  have check : ∀ (i j w : Fin 7), w ∈ axes → i ∈ selected → j ∈ selected → i < j →
      samples (rows i j) (raw w &&& slice) ∈ words (projection i j (label (raw w &&& slice))) := by
    decide +kernel
  refine ⟨label, ?_, ?_⟩
  · intro w hw i hi j hj order
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    exact check i j k hk hi hj order
  · intro a _ b _ different i _ ina inb
    exact different ((Finset.mem_filter.mp ina).2.symm.trans (Finset.mem_filter.mp inb).2)

set_option maxRecDepth 100000 in
lemma lower (bound : ℕ) (h : Sol Z0 slice (table &&& slice) bound (axisStock slice axes)) : 7 ≤ bound := by
  have conflict : Conflicts rows selected (table &&& slice) := by unfold Conflicts; decide +kernel
  have seen : ∀ i j e, slice.testBit (rows i j e).val = true := by decide +kernel
  have hsize : selected.card + (wordStock slice required).card - 2 = 7 := by decide
  have result := projectedCliqueLowerActive slice (table &&& slice) (wordStock slice axes)
    (wordStock slice required) requiredChanges rows selected inputsTagged conflict seen bound h
  simpa only [hsize] using result
end RootYY

namespace RootY
def slice : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def axes : Finset (Fin 7) := ([1, 2, 3, 4, 5, 6] : List (Fin 7)).toFinset

def pivot : Fin 7 := 1
lemma agree : agreesAt 81 83 slice := by unfold agreesAt; decide
lemma changeBit : ¬ agreesAt 81 83 (table &&& slice) := by unfold agreesAt; decide
lemma compareInputs : ∀ w ∈ axisStock slice axes, agreesAt 81 83 w ∨ w = raw pivot &&& slice :=
  axisStockCompare pivot agree (by unfold agreesAt; decide +kernel)

lemma lower (bound : ℕ) (h : Sol Z0 slice (table &&& slice) bound (axisStock slice axes)) : 9 ≤ bound := by
  let cut := fun b : Bool => bif b then RootYY.slice else RootYN.slice
  obtain ⟨b, count, saves, solution⟩ := h.projectTwo
    (pivot := raw pivot &&& slice) cut (by decide) (by decide) (by decide)
    agree changeBit (by unfold fixedAt; decide) compareInputs
  cases b
  · change Sol Z0 RootYN.slice ((table &&& slice) &&& RootYN.slice) count
      (projected RootYN.slice (axisStock slice axes)) at solution
    have subset : RootYN.slice &&& slice = RootYN.slice := by decide
    have commute : slice &&& RootYN.slice = RootYN.slice := by rw [Nat.and_comm, subset]
    have stockEq : axes.erase pivot = RootYN.axes := by decide
    have translated := solution.mono le_rfl
      (projectAxisStock slice RootYN.slice axes pivot subset (by unfold fixedAt; decide))
    rw [stockEq] at translated
    have childFloor := RootYN.lower count (by simpa only [Nat.and_assoc, commute] using translated)
    omega
  · change Sol Z0 RootYY.slice ((table &&& slice) &&& RootYY.slice) count
      (projected RootYY.slice (axisStock slice axes)) at solution
    have subset : RootYY.slice &&& slice = RootYY.slice := by decide
    have commute : slice &&& RootYY.slice = RootYY.slice := by rw [Nat.and_comm, subset]
    have stockEq : axes.erase pivot = RootYY.axes := by decide
    have translated := solution.mono le_rfl
      (projectAxisStock slice RootYY.slice axes pivot subset (by unfold fixedAt; decide))
    rw [stockEq] at translated
    have childFloor := RootYY.lower count (by simpa only [Nat.and_assoc, commute] using translated)
    omega
end RootY

namespace Root
def slice : ℕ := mask
def axes : Finset (Fin 7) := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).toFinset

def pivot : Fin 7 := 0
lemma agree : agreesAt 96 97 slice := by unfold agreesAt; decide
lemma changeBit : ¬ agreesAt 96 97 (table &&& slice) := by unfold agreesAt; decide
lemma compareInputs : ∀ w ∈ axisStock slice axes, agreesAt 96 97 w ∨ w = raw pivot &&& slice :=
  axisStockCompare pivot agree (by unfold agreesAt; decide +kernel)

lemma lower (bound : ℕ) (h : Sol Z0 slice (table &&& slice) bound (axisStock slice axes)) : 11 ≤ bound := by
  let cut := fun b : Bool => bif b then RootY.slice else RootN.slice
  obtain ⟨b, count, saves, solution⟩ := h.projectTwo
    (pivot := raw pivot &&& slice) cut (by decide) (by decide) (by decide)
    agree changeBit (by unfold fixedAt; decide) compareInputs
  cases b
  · change Sol Z0 RootN.slice ((table &&& slice) &&& RootN.slice) count
      (projected RootN.slice (axisStock slice axes)) at solution
    have subset : RootN.slice &&& slice = RootN.slice := by decide
    have commute : slice &&& RootN.slice = RootN.slice := by rw [Nat.and_comm, subset]
    have stockEq : axes.erase pivot = RootN.axes := by decide
    have translated := solution.mono le_rfl
      (projectAxisStock slice RootN.slice axes pivot subset (by unfold fixedAt; decide))
    rw [stockEq] at translated
    have childFloor := RootN.lower count (by simpa only [Nat.and_assoc, commute] using translated)
    omega
  · change Sol Z0 RootY.slice ((table &&& slice) &&& RootY.slice) count
      (projected RootY.slice (axisStock slice axes)) at solution
    have subset : RootY.slice &&& slice = RootY.slice := by decide
    have commute : slice &&& RootY.slice = RootY.slice := by rw [Nat.and_comm, subset]
    have stockEq : axes.erase pivot = RootY.axes := by decide
    have translated := solution.mono le_rfl
      (projectAxisStock slice RootY.slice axes pivot subset (by unfold fixedAt; decide))
    rw [stockEq] at translated
    have childFloor := RootY.lower count (by simpa only [Nat.and_assoc, commute] using translated)
    omega
end Root

lemma lower (n : ℕ) (h : HasCircuitSize 7 (functionOf table) n) : 11 ≤ n := by
  obtain ⟨D, fit, hsize, correct⟩ := h
  have original := projectPacked D fit (T := table) (by decide) correct
  have target : table &&& mask = table := by decide
  have axes : Root.axes = Finset.univ := by decide
  have root : Sol Z0 Root.slice (table &&& Root.slice) D.size (axisStock Root.slice Root.axes) := by
    simp only [Root.slice, target, axes, rootStock]
    exact original
  have result := Root.lower D.size root
  omega

def witness : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [8, 16]⟩], 17⟩
set_option maxRecDepth 100000 in
lemma upper : HasCircuitSize 7 (functionOf table) 11 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_113027__k11

open PEqualNP.Outside.V_meta_113027__k11 in
theorem PEqualNP.Outside.V_meta_113027__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524794019410669833180961308672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366524794019410669833180961308672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := ⟨upper, lower⟩
