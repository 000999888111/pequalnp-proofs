import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95552__k8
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

lemma samples_not (rows : Fin 8 → Fin 128) (a : ℕ) :
    samples rows (a ^^^ mask) = ~~~(samples rows a) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [BitVec.getLsbD_not, samples_bit _ _ _ hi, Nat.testBit_xor, maskAt,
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

def Frontier (rows : Fin 8 → Fin 128) (S : Finset ℕ) : Prop :=
  ∃ label : ℕ → BitVec 2,
    (∀ w ∈ S, samples rows w ∈ words (label w)) ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → disjointLabel (label a) (label b))

lemma frontier_replace {rows : Fin 8 → Fin 128} {U : Finset ℕ} {w : ℕ}
    (label : ℕ → BitVec 2) (p : BitVec 2) (fresh : w ∉ U)
    (good : ∀ a ∈ U, samples rows a ∈ words (label a))
    (independent : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → disjointLabel (label a) (label b))
    (result : samples rows w ∈ words p)
    (apart : ∀ a ∈ U, disjointLabel p (label a)) : Frontier rows (insert w U) := by
  refine ⟨Function.update label w p, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simpa using result
    · have distinct : a ≠ w := fun e => fresh (e ▸ ha)
      simpa [Function.update_of_ne distinct] using good a ha
  · intro a ha b hb ne
    rcases Finset.mem_insert.mp ha with haEq | haU <;> rcases Finset.mem_insert.mp hb with hbEq | hbU
    · exact (ne (haEq.trans hbEq.symm)).elim
    · subst a
      simpa [Function.update_of_ne ne.symm] using apart b hbU
    · subst b
      simpa [Function.update_of_ne ne] using disjointLabel_symm p (label a) (apart a haU)
    · have first : a ≠ w := fun e => fresh (e ▸ haU)
      have second : b ≠ w := fun e => fresh (e ▸ hbU)
      simpa [Function.update_of_ne first, Function.update_of_ne second] using independent a haU b hbU ne

lemma frontier_saturated {rows : Fin 8 → Fin 128} {T k t : ℕ} {S : Finset ℕ}
    (minimal : Min Z0 mask T k t S) (tight : S.card + t = k + 1)
    (initial : Frontier rows S) : ∃ p : BitVec 2, samples rows T ∈ words p := by
  obtain ⟨trace, minimal⟩ := minimal
  induction trace with
  | stop =>
    obtain ⟨label, good, _⟩ := initial
    exact ⟨label T, good T (by simp)⟩
  | @un k t a U rest ih =>
    let out := a ^^^ mask
    have hu : Un mask a (insert a U) (insert out U) := ⟨U, rfl, rfl⟩
    have next := hu.min rest minimal
    have fresh : out ∉ U := fun h => hu.fresh rest minimal (sub_C _ _ (Finset.mem_insert_of_mem h))
    have count := next.size.1
    rw [Finset.card_insert_of_notMem fresh] at count
    have unused : a ∉ U := by
      intro ha
      rw [Finset.card_insert_of_mem ha] at tight
      omega
    have equallyTight : (insert out U).card + t = k + 1 := by
      rw [Finset.card_insert_of_notMem unused] at tight
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨label, good, apart⟩ := initial
    have nextFront : Frontier rows (insert out U) := by
      refine frontier_replace label (label a) fresh (fun w hw => good w (by simp [hw]))
        (fun w hw z hz => apart w (by simp [hw]) z (by simp [hz])) ?_ ?_
      · rw [show out = a ^^^ mask from rfl, samples_not]
        exact words_not (good a (by simp))
      · intro w hw
        exact apart a (by simp) w (by simp [hw]) (fun eq => unused (eq ▸ hw))
    exact ih equallyTight nextFront next.2
  | @bi k t d a b U different allow rest ih =>
    let out := op d a b
    have hu : Bi Z0 d a b (insert a (insert b U)) (insert out U) := ⟨different,U,rfl,rfl,allow⟩
    have next := hu.min rest minimal
    have fresh : out ∉ U := fun h => hu.fresh rest minimal
      (sub_C _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
    have count := next.size.1
    rw [Finset.card_insert_of_notMem fresh] at count
    have unusedA : a ∉ insert b U := by
      intro ha
      rw [Finset.card_insert_of_mem ha] at tight
      have bound := Finset.card_insert_le b U
      omega
    have unusedB : b ∉ U := by
      intro hb
      rw [Finset.card_insert_of_notMem unusedA, Finset.card_insert_of_mem hb] at tight
      omega
    have equallyTight : (insert out U).card + t = k + 1 := by
      rw [Finset.card_insert_of_notMem unusedA, Finset.card_insert_of_notMem unusedB] at tight
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨label, good, apart⟩ := initial
    have nextFront : Frontier rows (insert out U) := by
      refine frontier_replace label (label a ||| label b) fresh (fun w hw => good w (by simp [hw]))
        (fun w hw z hz => apart w (by simp [hw]) z (by simp [hz])) ?_ ?_
      · rw [show out = op d a b from rfl, samples_op]
        exact words_op d (apart a (by simp) b (by simp) different) (good a (by simp)) (good b (by simp))
      · intro w hw
        apply disjointLabel_join
        · exact apart a (by simp) w (by simp [hw]) (fun eq => unusedA (by simp [eq, hw]))
        · exact apart b (by simp) w (by simp [hw]) (fun eq => unusedB (eq ▸ hw))
    exact ih equallyTight nextFront next.2

lemma conflictLower (T : ℕ) (fits : T &&& mask = T)
    (sensitive : ∀ j : Fin 7, ∃ r s : Fin 128,
        T.testBit r.val ≠ T.testBit s.val ∧
        ∀ i : Fin 7, i ≠ j → (raw i).testBit r.val = (raw i).testBit s.val)
    (decrease : ∃ r s : Fin 128, T.testBit r.val = true ∧ T.testBit s.val = false ∧
        ∀ i : Fin 7, (raw i).testBit r.val = true → (raw i).testBit s.val = true)
    (rows : Fin 8 → Fin 128) (initial : Frontier rows stock)
    (conflict : samples rows T = 0x17) (bound : ℕ) (h : HasCircuitSize 7 (functionOf T) bound) :
    8 ≤ bound := by
  classical
  obtain ⟨c, fit, upper, correct⟩ := h
  let avail := C mask (stock : Set ℕ)
  let has : ∃ q, Sol Z0 mask T q avail := ⟨c.size,projectPacked c fit fits correct⟩
  have least := Nat.find_min' has (projectPacked c fit fits correct)
  obtain ⟨k, hk, t, S, available, trace⟩ := (Nat.find_spec has).live
  have minimum : Min Z0 mask T k t S := by
    refine ⟨trace, fun q hq hqSol => Nat.find_min has (by omega) (hqSol.mono le_rfl ?_)⟩
    rintro a (ha | hm)
    · exact available ha
    · exact Or.inr hm
  have contains := allInputsIn trace available sensitive
  have support := Finset.card_le_card contains
  have notCount := requiresNot trace available decrease
  have count := minimum.size.1
  rw [stockCard] at support
  by_contra impossible
  have saturated : S.card + t = k + 1 := by omega
  have full : S = stock := (Finset.eq_of_subset_of_card_le contains (by rw [stockCard]; omega)).symm
  have initialS : Frontier rows S := by
    rw [full]
    exact initial
  obtain ⟨label, output⟩ := frontier_saturated minimum saturated initialS
  rw [conflict] at output
  exact words_exclude label output

def table : ℕ := 4439481555160101930554795460883068791

def lowRow (j : Fin 7) : Fin 128 := ([2, 1, 10, 6, 5, 5, 10] : List (Fin 128)).getD j.val 0
def highRow (j : Fin 7) : Fin 128 := ([3, 3, 14, 14, 21, 37, 74] : List (Fin 128)).getD j.val 0

lemma sensitive : ∀ j : Fin 7, ∃ r s : Fin 128,
    table.testBit r.val ≠ table.testBit s.val ∧
    ∀ i : Fin 7, i ≠ j → (raw i).testBit r.val = (raw i).testBit s.val := by
  have rows : ∀ j : Fin 7, table.testBit (lowRow j).val ≠ table.testBit (highRow j).val ∧
      ∀ i : Fin 7, i ≠ j → (raw i).testBit (lowRow j).val = (raw i).testBit (highRow j).val := by
    decide +kernel
  intro j
  exact ⟨lowRow j, highRow j, rows j⟩

lemma decrease : ∃ r s : Fin 128, table.testBit r.val = true ∧ table.testBit s.val = false ∧
    ∀ i : Fin 7, (raw i).testBit r.val = true → (raw i).testBit s.val = true := by
  exact ⟨0,127,by decide +kernel⟩

def rows (j : Fin 8) : Fin 128 := ([112, 113, 116, 117, 58, 59, 62, 63] : List (Fin 128)).getD j.val 0

def rawLabel (w : ℕ) : BitVec 2 := if w = raw 0 then 1 else if w = raw 2 then 2 else 0

lemma initialFrontier : Frontier rows stock := by
  have good : ∀ i : Fin 7, samples rows (raw i) ∈ words (rawLabel (raw i)) := by decide +kernel
  have apart : ∀ i j : Fin 7, raw i ≠ raw j → disjointLabel (rawLabel (raw i)) (rawLabel (raw j)) := by
    decide +kernel
  refine ⟨rawLabel, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact good i
  · intro w hw z hz different
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact apart i j different

def witness : Circuit := ⟨[
  ⟨.or, [4, 5]⟩,
  ⟨.and, [2, 7]⟩,
  ⟨.or, [1, 8]⟩,
  ⟨.or, [6, 2]⟩,
  ⟨.and, [3, 10]⟩,
  ⟨.or, [0, 11]⟩,
  ⟨.and, [9, 12]⟩,
  ⟨.not, [13]⟩], 14⟩

set_option maxRecDepth 100000 in
lemma upper : HasCircuitSize 7 (functionOf table) 8 :=
  ⟨witness, by simp [FanInTwo, witness], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_95552__k8

theorem PEqualNP.Outside.V_meta_95552__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481555160101930554795460883068791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439481555160101930554795460883068791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) := by
  open PEqualNP.Outside.V_meta_95552__k8 in
  exact ⟨upper, conflictLower table (by decide) sensitive decrease rows initialFrontier (by decide)⟩
