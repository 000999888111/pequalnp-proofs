import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119171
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

def mask : ℕ := 2 ^ 256 - 1

def raw (j : Fin 8) : ℕ := ([0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000] : List ℕ).getD j.val 0

def wires : List ℕ := List.ofFn raw

def stock : Finset ℕ := Finset.univ.image raw

def functionOf (T : ℕ) (x : Fin 8 → Bool) : Bool := T.testBit (tableIndex x)

set_option maxRecDepth 100000 in
lemma rawAt : ∀ (r : Fin 256) (j : Fin 8), (raw j).testBit r.val = r.val.testBit j.val := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma rowAddress : ∀ r : Fin 256, tableIndex (fun j : Fin 8 => r.val.testBit j.val) = r.val := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma maskAt : ∀ r : Fin 256, mask.testBit r.val = true := by decide +kernel

lemma rawFits : ∀ j : Fin 8, raw j &&& mask = raw j := by decide

lemma stockCard : stock.card = 8 := by decide

lemma projectPacked (c : Circuit) (fit : FanInTwo c) {T : ℕ}
    (fits : T &&& mask = T)
    (correct : ∀ x : Fin 8 → Bool, c.eval (List.ofFn x) = functionOf T x) :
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
    by_cases inside : r < 256
    · let row : Fin 256 := ⟨r, inside⟩
      let input : Fin 8 → Bool := fun j => r.testBit j.val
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
    · have hlt : mask < 2 ^ 256 := by decide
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
    (sensitive : ∀ j : Fin 8, ∃ r s : Fin 256,
        T.testBit r.val ≠ T.testBit s.val ∧
        ∀ i : Fin 8, i ≠ j → (raw i).testBit r.val = (raw i).testBit s.val) : stock ⊆ S := by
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

def samples (rows : Fin 8 → Fin 256) (w : ℕ) : BitVec 8 :=
  BitVec.ofBoolListLE [w.testBit (rows 0).val, w.testBit (rows 1).val,
    w.testBit (rows 2).val, w.testBit (rows 3).val, w.testBit (rows 4).val,
    w.testBit (rows 5).val, w.testBit (rows 6).val, w.testBit (rows 7).val]

lemma samples_bit (rows : Fin 8 → Fin 256) (w i : ℕ) (hi : i < 8) :
    (samples rows w).getLsbD i = w.testBit (rows ⟨i,hi⟩).val := by
  interval_cases i <;> simp only [samples, BitVec.getLsbD_ofBoolListLE] <;> rfl

def sampleOp (d : Bool) (a b : BitVec 8) : BitVec 8 := bif d then a ||| b else a &&& b

lemma samples_op (rows : Fin 8 → Fin 256) (d : Bool) (a b : ℕ) :
    samples rows (op d a b) = sampleOp d (samples rows a) (samples rows b) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  cases d <;> simp only [sampleOp, Bool.cond_true, Bool.cond_false, BitVec.getLsbD_and,
    BitVec.getLsbD_or, samples_bit _ _ _ hi, op_bit]

lemma samples_not {slice : ℕ} (rows : Fin 8 → Fin 256) (a : ℕ)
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
    (rows : Fin 8 → Fin 256) (pivot : BitVec 8)
    (seen : ∀ e, slice.testBit (rows e).val = true)
    (initial : ∀ a ∈ S, Respects pivot (samples rows a)) : Respects pivot (samples rows T) := by
  refine trace.preserves (fun a => Respects pivot (samples rows a)) ?_ ?_ initial
  · intro d a b ha hb
    rw [samples_op]
    exact respects_op d ha hb
  · intro a _ ha
    rw [samples_not _ _ seen]
    exact respects_not ha

lemma samples_zero (rows : Fin 8 → Fin 256) : samples rows 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [samples_bit _ _ _ hi]
  simp

lemma samples_mask {slice : ℕ} (rows : Fin 8 → Fin 256)
    (seen : ∀ e, slice.testBit (rows e).val = true) : samples rows slice = 255 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [samples_bit _ _ _ hi, seen]
  have ones : ∀ j : Fin 8, (255 : BitVec 8).getLsbD j.val = true := by decide
  exact (ones ⟨i, hi⟩).symm

abbrev Vertices := Finset (Fin 8)
abbrev PairRows := Fin 8 → Fin 8 → Fin 8 → Fin 256

def projection (i j : Fin 8) (tag : Vertices) : BitVec 2 :=
  (if i ∈ tag then 1 else 0) ||| (if j ∈ tag then 2 else 0)

lemma projection_zero {i j : Fin 8} {tag : Vertices} (hi : i ∉ tag) (hj : j ∉ tag) :
    projection i j tag = 0 := by simp [projection,hi,hj]

lemma projection_full {i j : Fin 8} {tag : Vertices} (hi : i ∈ tag) (hj : j ∈ tag) :
    projection i j tag = 3 := by simp [projection,hi,hj]

lemma projection_union (i j : Fin 8) (a b : Vertices) :
    projection i j (a ∪ b) = projection i j a ||| projection i j b := by
  by_cases ia : i ∈ a <;> by_cases ib : i ∈ b <;> by_cases ja : j ∈ a <;> by_cases jb : j ∈ b <;>
    simp [projection,Finset.mem_union,ia,ib,ja,jb]

lemma projection_apart {i j : Fin 8} {a b : Vertices} (hi : i ∈ a → i ∉ b) (hj : j ∈ a → j ∉ b) :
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
    (h : CliqueStock rows V S label) {w : ℕ} (hw : w ∈ S) {i j : Fin 8} (hi : i ∈ V) (hj : j ∈ V)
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

lemma constant_operand (d : Bool) {m a b : ℕ} (bf : b &&& m = b)
    (ac : a = 0 ∨ a = m) : op d a b = 0 ∨ op d a b = m ∨ op d a b = b := by
  rcases ac with az | am
  · rw [az]
    cases d <;> simp [op]
  · rw [am]
    cases d
    · right; right
      simpa [op, Nat.and_comm] using bf
    · right; left
      change m ||| b = m
      apply Nat.eq_of_testBit_eq
      intro i
      have bit := congrArg (fun v : ℕ => v.testBit i) bf
      simp only [Nat.testBit_and] at bit
      simp only [Nat.testBit_or]
      cases hm : m.testBit i <;> cases hb : b.testBit i <;> simp_all

lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]

lemma realizePure {m T k t : ℕ} {S : Finset ℕ} (trace : Live Z0 m T k t S)
    (nonzero : T ≠ 0) (notAll : T ≠ m) :
    (∀ q < k, ¬ Sol Z0 m T q (C m S)) → t = 0 → ∀ ws : List ℕ,
    (∀ w ∈ ws, w &&& m = w) →
    (∀ a ∈ S, a = 0 ∨ a = m ∨ a ∈ ws) →
    ∃ D : Circuit, Monotone2 D ∧ D.size = k ∧ (ex m D.gates ws).getD D.output 0 = T := by
  induction trace with
  | stop =>
    intro _ _ ws _ available
    have hT := ((available T (by simp)).resolve_left nonzero).resolve_left notAll
    let output := ws.idxOf T
    have valid : output < ws.length := List.idxOf_lt_length_of_mem hT
    refine ⟨⟨[],output⟩, by simp [Monotone2], rfl, ?_⟩
    change ws.getD output 0 = T
    simpa only [List.getD_eq_getElem _ _ valid] using List.getElem_idxOf valid
  | un => intro _ impossible; omega
  | @bi k t d a b U different legal remaining ih =>
    intro minimum noNot ws fits available
    have step : Bi Z0 d a b (insert a (insert b U)) (insert (op d a b) U) :=
      ⟨different, U, rfl, rfl, legal⟩
    have fresh := step.fresh remaining minimum
    have member (w : ℕ) (h : w ∈ insert a (insert b U)) : w ∈ C m (↑(insert a (insert b U)) : Set ℕ) :=
      sub_C _ _ h
    have fitted (w : ℕ) (can : w = 0 ∨ w = m ∨ w ∈ ws) : w &&& m = w := by
      rcases can with rfl | rfl | hw
      · simp
      · simp
      · exact fits _ hw
    have aCan := available a (by simp)
    have bCan := available b (by simp)
    have noConst (w : ℕ) (hw : w = 0 ∨ w = m) : w ∈ C m (↑(insert a (insert b U)) : Set ℕ) :=
      Or.inr (by simpa using hw)
    have reject (w : ℕ) (hw : w ∈ insert a (insert b U))
        (shapes : op d a b = 0 ∨ op d a b = m ∨ op d a b = w) : False := by
      apply fresh
      rcases shapes with e | e | e <;> rw [e]
      · exact noConst 0 (Or.inl rfl)
      · exact noConst m (Or.inr rfl)
      · exact member w hw
    have ha : a ∈ ws := by
      by_contra missing
      have ac : a = 0 ∨ a = m := aCan.imp_right (fun h => h.resolve_right missing)
      exact reject b (by simp) (constant_operand d (fitted b bCan) ac)
    have hb : b ∈ ws := by
      by_contra missing
      have bc : b = 0 ∨ b = m := bCan.imp_right (fun h => h.resolve_right missing)
      have result := constant_operand d (fits a ha) bc
      rw [op_comm d b a] at result
      exact reject a (by simp) result
    let left := ws.idxOf a
    let right := ws.idxOf b
    have leftOK : left < ws.length := List.idxOf_lt_length_of_mem ha
    have rightOK : right < ws.length := List.idxOf_lt_length_of_mem hb
    let gate : Gate := ⟨if d then .or else .and,[left,right]⟩
    have leftValue : ws.getD left 0 = a := by
      simpa only [List.getD_eq_getElem _ _ leftOK] using List.getElem_idxOf leftOK
    have rightValue : ws.getD right 0 = b := by
      simpa only [List.getD_eq_getElem _ _ rightOK] using List.getElem_idxOf rightOK
    have value : gv m ws gate = op d a b := by
      cases d
      · change ws.getD left 0 &&& ws.getD right 0 = a &&& b
        rw [leftValue,rightValue]
      · change ws.getD left 0 ||| ws.getD right 0 = a ||| b
        rw [leftValue,rightValue]
    have nextFits : ∀ w ∈ ws ++ [op d a b], w &&& m = w := by
      rw [← value]
      intro w hw
      exact ex_sub m (gs := [gate]) fits w hw
    have carry : ∀ x ∈ insert (op d a b) U, x = 0 ∨ x = m ∨ x ∈ ws ++ [op d a b] := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      · exact (available x (by simp [hx])).imp_right (Or.imp_right (List.mem_append_left _))
    obtain ⟨D,mono,size,correct⟩ := ih (step.min remaining minimum).2 noNot (ws ++ [op d a b]) nextFits carry
    refine ⟨⟨gate :: D.gates,D.output⟩, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | rest
      · cases d <;> simp [gate]
      · exact mono g rest
    · simpa only [Circuit.size,List.length_cons] using congrArg Nat.succ size
    · change (ex m D.gates (ws ++ [gv m ws gate])).getD D.output 0 = T
      rw [value]
      exact correct

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma encodeRows : ∀ x : Fin 8 → Bool, tableIndex x < 256 ∧
    ∀ i : Fin 8, (tableIndex x).testBit i.val = x i := by decide +kernel

lemma monoFit {D : Circuit} (mono : Monotone2 D) : FanInTwo D := by
  intro g hg
  obtain ⟨ops,inputs⟩ := mono g hg
  refine ⟨?_,inputs⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ops ⊢
  exact ops.elim Or.inl (fun h => Or.inr (Or.inl h))

lemma fromPure {T k : ℕ} {S : Finset ℕ} (minimum : Min Z0 mask T k 0 S)
    (available : (S : Set ℕ) ⊆ C mask (stock : Set ℕ)) (nonzero : T ≠ 0) (notAll : T ≠ mask) :
    ∃ D : Circuit, Monotone2 D ∧ D.size = k ∧ ∀ x : Fin 8 → Bool, D.eval (List.ofFn x) = functionOf T x := by
  have fits : ∀ w ∈ wires, w &&& mask = w := by
    intro w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact rawFits j
  have stockIn : ∀ w ∈ S, w = 0 ∨ w = mask ∨ w ∈ wires := by
    intro w hw
    rcases available hw with input | constant
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp input
      exact Or.inr (Or.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))
    · have h : w = 0 ∨ w = mask := by simpa using constant
      exact h.imp_right Or.inl
  obtain ⟨D,mono,size,packed⟩ := realizePure minimum.1 nonzero notAll minimum.2 rfl wires fits stockIn
  refine ⟨D,mono,size,?_⟩
  intro x
  obtain ⟨valid,atBit⟩ := encodeRows x
  let row : Fin 256 := ⟨tableIndex x,valid⟩
  have args : wires.map (fun w => w.testBit (tableIndex x)) = List.ofFn x := by
    rw [wires,List.map_ofFn]
    congr 1
    funext j
    exact (rawAt row j).trans (atBit j)
  change (D.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    (List.ofFn x)).getD D.output false = T.testBit (tableIndex x)
  rw [← args, ← ex_bit mask (maskAt row) D.gates wires (monoFit mono), getD_map, packed]

def targetWord : ℕ := 115792089237316195423570985008687907852929697106343537669708049892209045990912

def edges : List ℕ := [0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7]

def spec (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edges.length / 2,
    (List.ofFn x).getD (edges.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edges.getD (2 * i + 1) 0) false = true)

def rows (i j : Fin 8) (e : Fin 8) : Fin 256 :=
  let cases : List ((Fin 8 × Fin 8) × List (Fin 256)) := [((0, 3), [0, 1, 8, 9, 32, 33, 40, 41]), ((0, 5), [0, 1, 32, 33, 8, 9, 40, 41]), ((0, 7), [0, 1, 128, 129, 8, 9, 136, 137]), ((3, 5), [0, 8, 32, 40, 1, 9, 33, 41]), ((3, 7), [0, 8, 128, 136, 1, 9, 129, 137]), ((5, 7), [0, 32, 128, 160, 1, 33, 129, 161])]
  (((cases.find? (fun row => row.1 == (i,j))).map Prod.snd).getD []).getD e.val 0

def lo (i : Fin 8) : Fin 256 := ([8, 8, 32, 1, 1, 1, 1, 1] : List (Fin 256)).getD i.val 0
def hi (i : Fin 8) : Fin 256 := ([9, 10, 36, 9, 17, 33, 65, 129] : List (Fin 256)).getD i.val 0

set_option maxRecDepth 100000 in
lemma sensitive : ∀ j : Fin 8, ∃ r s : Fin 256,
    targetWord.testBit r.val ≠ targetWord.testBit s.val ∧
    ∀ i : Fin 8, i ≠ j → (raw i).testBit r.val = (raw i).testBit s.val := by
  have finite : ∀ j : Fin 8, targetWord.testBit (lo j).val ≠ targetWord.testBit (hi j).val ∧
      ∀ i : Fin 8, i ≠ j → (raw i).testBit (lo j).val = (raw i).testBit (hi j).val := by decide +kernel
  intro j
  exact ⟨lo j,hi j,finite j⟩

def picked : Vertices := {0,3,5,7}

def inputLabel (w : ℕ) : Vertices := Finset.univ.filter (fun i : Fin 8 => raw i = w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma inputTagged : ∃ label, CliqueStock rows picked stock label := by
  have good : ∀ w i j : Fin 8, i ∈ picked → j ∈ picked → i < j →
      samples (rows i j) (raw w) ∈ words (projection i j (inputLabel (raw w))) := by decide +kernel
  have apart : ∀ a b i : Fin 8, raw a ≠ raw b → i ∈ inputLabel (raw a) →
      i ∉ inputLabel (raw b) := by decide +kernel
  refine ⟨inputLabel, ?_, ?_⟩
  · intro w hw i hi j hj order
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    exact good a i j hi hj order
  · intro a ha b hb distinct i _
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hb
    exact apart x y i distinct

lemma isConflict : Conflicts rows picked targetWord := by unfold Conflicts; decide +kernel

def monotoneCircuit : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [14, 12]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [16, 17]⟩], 18⟩

lemma witnessPure : Monotone2 monotoneCircuit := by
  intro g hg
  simp only [monotoneCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma targetCorrect : ∀ x, functionOf targetWord x = spec x := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma witnessCorrect : ∀ x : Fin 8 → Bool, monotoneCircuit.eval (List.ofFn x) = functionOf targetWord x := by
  decide +kernel

lemma replacement (D : Circuit) (fit : FanInTwo D)
    (correct : ∀ x : Fin 8 → Bool, D.eval (List.ofFn x) = functionOf targetWord x) :
    ∃ E : Circuit, Monotone2 E ∧ E.size ≤ D.size ∧
      ∀ x : Fin 8 → Bool, E.eval (List.ofFn x) = functionOf targetWord x := by
  classical
  let available := C mask (stock : Set ℕ)
  have solution : Sol Z0 mask targetWord D.size available := projectPacked D fit (by decide) correct
  have possible : ∃ n, Sol Z0 mask targetWord n available := ⟨D.size, solution⟩
  have least := Nat.find_min' possible solution
  obtain ⟨k, below, t, S, fromInput, trace⟩ := (Nat.find_spec possible).live
  by_cases enough : 11 ≤ k
  · exact ⟨monotoneCircuit,witnessPure,by change 11 ≤ D.size; omega,witnessCorrect⟩
  have minimum : Min Z0 mask targetWord k t S := by
    refine ⟨trace, fun n smaller shorter => Nat.find_min possible (by omega) (shorter.mono le_rfl ?_)⟩
    rintro a (ha | hm)
    · exact fromInput ha
    · exact Or.inr hm
  have noNot : t = 0 := by
    by_contra positive
    have support := Finset.card_le_card (allInputsIn trace fromInput sensitive)
    rw [stockCard] at support
    have countPicked : picked.card = 4 := by decide
    have budget : k + 3 ≤ S.card + t + picked.card := by omega
    have included : S ⊆ insert 0 (insert mask stock) := by
      intro a ha
      rcases fromInput ha with input | constant
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem input)
      · have h : a = 0 ∨ a = mask := by simpa using constant
        rcases h with rfl | rfl <;> simp
    have seen : ∀ i j e, mask.testBit (rows i j e).val = true := fun _ _ _ => maskAt _
    obtain ⟨label, tagged⟩ := inputTagged
    obtain ⟨extended, allInputs⟩ := tagged.withConstants seen
    exact clique_excludes_trace minimum budget
      ⟨extended, allInputs.restrict (Finset.Subset.refl _) included⟩ isConflict seen
  subst t
  obtain ⟨E, mono, size, calculates⟩ := fromPure minimum fromInput (by decide) (by decide)
  exact ⟨E,mono,by omega,calculates⟩

end PEqualNP.Outside.L_meta_119171

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_119171 in
theorem PEqualNP.Outside.L_meta_119171 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates output legal _ calculates
  let D : Circuit := ⟨gates, output⟩
  have fit : FanInTwo D := by
    intro g use
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using legal g use
  have correctness : ∀ x : Fin 8 → Bool, D.eval (List.ofFn x) = functionOf targetWord x := by
    intro x
    exact (calculates x).trans (targetCorrect x).symm
  obtain ⟨E, mono, size, computes⟩ := replacement D fit correctness
  refine ⟨E.gates,E.output,?_,size,?_⟩
  · intro g use
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using mono g use
  · intro x
    exact (computes x).trans (targetCorrect x)
