import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2933_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

-- List indexing helpers

theorem getD_flatten_idx {α : Type*} (d : α) :
    ∀ (L : List (List α)) (k r : Nat) (hk : k < L.length), r < (L[k]).length →
      L.flatten.getD (((L.take k).map List.length).sum + r) d = (L[k]).getD r d
  | [], _, _, hk, _ => by simp at hk
  | a :: as, 0, r, _, hr => by
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
      List.flatten_cons, List.getElem_cons_zero] at hr ⊢
    rw [List.getD_append _ _ _ _ hr]
  | a :: as, k + 1, r, hk, hr => by
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
      List.getElem_cons_succ, Nat.add_assoc] at hr ⊢
    rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact getD_flatten_idx d as k r (by simpa using hk) hr

theorem length_flatten_eq_sum_map {α : Type*} (L : List (List α)) :
    L.flatten.length = (L.map List.length).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih]

theorem sum_map_finRange {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map f).sum = Finset.univ.sum f := by
  have h1 : (Finset.univ : Finset (Fin n)).val = (List.finRange n : Multiset (Fin n)) := by
    ext x
    simp [List.count_finRange]
  rw [Finset.sum, h1]
  simp

theorem sum_take_lt_sum_of_pos {n : Nat} (m : Fin n → Nat) (v : Fin n) (i : Fin (m v)) :
    (((List.finRange n).take v.val).map m).sum + i.val < ((List.finRange n).map m).sum := by
  have hv : v.val < (List.finRange n).length := by simp
  have hsplit := List.take_append_drop v.val (List.finRange n)
  have hdrop : (List.finRange n).drop v.val = v :: (List.finRange n).drop (v.val + 1) := by
    rw [List.drop_eq_getElem_cons hv]
    simp
  have hlen : ((List.finRange n).map m).sum =
      (((List.finRange n).take v.val).map m).sum + m v +
      (((List.finRange n).drop (v.val + 1)).map m).sum := by
    conv_lhs => rw [← hsplit, hdrop]
    simp [List.map_append, List.sum_append, Nat.add_assoc]
  have hi := i.isLt
  omega

def off {n : Nat} (m : Fin n → Nat) (v : Fin n) : Nat :=
  (((List.finRange n).take v.val).map m).sum

def inWire {n : Nat} (m : Fin n → Nat) (v : Fin n) (i : Fin (m v)) (c : Fin 3) : Nat :=
  3 * (off m v + i.val) + c.val

theorem inWire_lt {n : Nat} (m : Fin n → Nat) (v : Fin n) (i : Fin (m v)) (c : Fin 3) :
    inWire m v i c < 3 * Finset.univ.sum m := by
  have h1 := sum_take_lt_sum_of_pos m v i
  rw [sum_map_finRange] at h1
  unfold inWire off
  have hc := c.isLt
  omega

theorem inner_flatten_length {k : Nat} (f : Fin k → Fin 3 → Bool) :
    (List.ofFn (fun i : Fin k => List.ofFn (f i))).flatten.length = 3 * k := by
  rw [length_flatten_eq_sum_map, List.map_ofFn]
  have h : (List.length ∘ fun i : Fin k => List.ofFn (f i)) = fun _ => 3 := by
    funext i; simp
  rw [h, List.ofFn_const, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

theorem sum_map_mul {α : Type*} (c : Nat) (L : List α) (f : α → Nat) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [ih, Nat.mul_add]

theorem bits_length {n : Nat} (m : Fin n → Nat) (A : (v : Fin n) → Fin (m v) → Fin 3 → Bool) :
    ((List.ofFn (fun v : Fin n =>
      (List.ofFn (fun i : Fin (m v) => List.ofFn (A v i))).flatten)).flatten ++ [false, true]).length =
    3 * Finset.univ.sum m + 2 := by
  rw [List.length_append, length_flatten_eq_sum_map, List.map_ofFn]
  have hfun : (List.length ∘ fun v : Fin n =>
      (List.ofFn (fun i : Fin (m v) => List.ofFn (A v i))).flatten) = fun v => 3 * m v := by
    funext v; exact inner_flatten_length (A v)
  rw [hfun, List.ofFn_eq_map, sum_map_mul, sum_map_finRange]
  simp

theorem bits_getD_inWire {n : Nat} (m : Fin n → Nat)
    (A : (v : Fin n) → Fin (m v) → Fin 3 → Bool)
    (v : Fin n) (i : Fin (m v)) (c : Fin 3) :
    ((List.ofFn (fun v : Fin n =>
      (List.ofFn (fun i : Fin (m v) => List.ofFn (A v i))).flatten)).flatten ++ [false, true]).getD
      (inWire m v i c) false = A v i c := by
  let outer := List.ofFn (fun u : Fin n =>
    (List.ofFn (fun j : Fin (m u) => List.ofFn (A u j))).flatten)
  have houter_len : outer.flatten.length = 3 * Finset.univ.sum m := by
    have h := bits_length m A
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    exact Nat.add_right_cancel h
  have hlt : inWire m v i c < outer.flatten.length := by
    rw [houter_len]; exact inWire_lt m v i c
  rw [List.getD_append _ _ _ _ hlt]
  let inner := List.ofFn (fun j : Fin (m v) => List.ofFn (A v j))
  have hv_lt : v.val < outer.length := by simp [outer]
  have houter_v : outer[v.val] = inner.flatten := by simp [outer, inner]
  have hinner_len : inner.flatten.length = 3 * m v := inner_flatten_length (A v)
  have htake_outer : ((outer.take v.val).map List.length).sum = 3 * off m v := by
    have hlen_map : outer.map List.length = (List.finRange n).map (fun u => 3 * m u) := by
      simp only [outer, List.map_ofFn]
      have h1 : (List.length ∘ fun u : Fin n =>
          (List.ofFn (fun j : Fin (m u) => List.ofFn (A u j))).flatten) = fun u => 3 * m u := by
        funext u; exact inner_flatten_length (A u)
      rw [h1, List.ofFn_eq_map]
    rw [List.map_take, hlen_map, ← List.map_take, sum_map_mul]
    rfl
  have hr_outer : 3 * i.val + c.val < (outer[v.val]).length := by
    rw [houter_v, hinner_len]
    have hi := i.isLt; have hc := c.isLt; omega
  have heq_idx : inWire m v i c = ((outer.take v.val).map List.length).sum + (3 * i.val + c.val) := by
    rw [htake_outer]; unfold inWire; omega
  rw [heq_idx, getD_flatten_idx false outer v.val (3 * i.val + c.val) hv_lt hr_outer, houter_v]
  have hi_lt : i.val < inner.length := by simp [inner]
  have hinner_i : inner[i.val] = List.ofFn (A v i) := by simp [inner]
  have htake_inner : ((inner.take i.val).map List.length).sum = 3 * i.val := by
    have hlen_map : inner.map List.length = List.replicate (m v) 3 := by
      simp only [inner, List.map_ofFn]
      have h1 : (List.length ∘ fun j : Fin (m v) => List.ofFn (A v j)) = fun _ => 3 := by
        funext j; simp
      rw [h1, List.ofFn_const]
    rw [List.map_take, hlen_map, List.take_replicate, Nat.min_eq_left (Nat.le_of_lt i.isLt),
      List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hr_inner : c.val < (inner[i.val]).length := by
    rw [hinner_i]; simp [c.isLt]
  rw [← htake_inner, getD_flatten_idx false inner i.val c.val hi_lt hr_inner, hinner_i]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [c.isLt])]
  fin_cases c <;> rfl

-- Monotone circuit builder

def evalGates (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem evalGates_length (gs : List Gate) (x : List Bool) :
    (evalGates gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalGates]
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih, List.length_append, List.length_singleton]
    omega

theorem evalGates_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    evalGates (gs₁ ++ gs₂) x = evalGates gs₂ (evalGates gs₁ x) := by
  simp [evalGates, List.foldl_append]

theorem evalGates_prefix (gs₁ gs₂ : List Gate) (x : List Bool) (w : Nat)
    (hw : w < x.length + gs₁.length) :
    (evalGates (gs₁ ++ gs₂) x).getD w false = (evalGates gs₁ x).getD w false := by
  rw [evalGates_append]
  have hlen : w < (evalGates gs₁ x).length := by rw [evalGates_length]; exact hw
  generalize evalGates gs₁ x = y at hlen ⊢
  induction gs₂ generalizing y with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons] at ih ⊢
    have hlen' : w < (y ++ [g.op.eval (g.inputs.map fun i => y.getD i false)]).length := by
      simp; omega
    rw [ih _ hlen', List.getD_append _ _ _ _ hlen]

theorem evalGates_snoc_or (gs : List Gate) (x : List Bool) (a b : Nat) :
    (evalGates (gs ++ [⟨GateOp.or, [a, b]⟩]) x).getD (x.length + gs.length) false =
      ((evalGates gs x).getD a false || (evalGates gs x).getD b false) := by
  rw [evalGates_append]
  have hlen : (evalGates gs x).length = x.length + gs.length := evalGates_length gs x
  rw [← hlen]
  generalize evalGates gs x = y
  simp only [evalGates, List.foldl_cons, List.foldl_nil]
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp [GateOp.eval]

theorem evalGates_snoc_and (gs : List Gate) (x : List Bool) (a b : Nat) :
    (evalGates (gs ++ [⟨GateOp.and, [a, b]⟩]) x).getD (x.length + gs.length) false =
      ((evalGates gs x).getD a false && (evalGates gs x).getD b false) := by
  rw [evalGates_append]
  have hlen : (evalGates gs x).length = x.length + gs.length := evalGates_length gs x
  rw [← hlen]
  generalize evalGates gs x = y
  simp only [evalGates, List.foldl_cons, List.foldl_nil]
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp [GateOp.eval]

def ValidGates (nIn : Nat) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < nIn + j)

theorem validGates_nil (nIn : Nat) : ValidGates nIn [] :=
  ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

theorem validGates_snoc {nIn : Nat} {gs : List Gate} (hv : ValidGates nIn gs)
    {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or) {a b : Nat}
    (ha : a < nIn + gs.length) (hb : b < nIn + gs.length) :
    ValidGates nIn (gs ++ [⟨op, [a, b]⟩]) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hv.1 g h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact ⟨hop, by simp⟩
  · intro j hj i hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [List.getD_append _ _ _ _ hlt] at hi
      exact hv.2 j hlt i hi
    · have hj_eq : j = gs.length := by omega
      subst hj_eq
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      simp only [Nat.sub_self, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega

-- Binary AND reduction over a list of wires

def andChainAux (nIn : Nat) (gs : List Gate) (acc : Nat) : List Nat → List Gate × Nat
  | [] => (gs, acc)
  | w :: ws =>
    let newW := nIn + gs.length
    andChainAux nIn (gs ++ [⟨GateOp.and, [acc, w]⟩]) newW ws

theorem andChainAux_spec (nIn : Nat) :
    ∀ (ws : List Nat) (gs : List Gate) (acc : Nat),
      ValidGates nIn gs →
      acc < nIn + gs.length →
      (∀ w ∈ ws, w < nIn + gs.length) →
      let res := andChainAux nIn gs acc ws
      (∃ extra : List Gate, res.1 = gs ++ extra ∧ extra.length = ws.length) ∧
      ValidGates nIn res.1 ∧
      res.2 < nIn + res.1.length ∧
      ∀ (x : List Bool), x.length = nIn →
        (evalGates res.1 x).getD res.2 false =
          ((evalGates gs x).getD acc false &&
           (ws.map (fun w => (evalGates gs x).getD w false)).all id)
  | [], gs, acc, hv, hacc, _ => by
    refine ⟨⟨[], by simp [andChainAux], rfl⟩, hv, hacc, fun x _ => by simp [andChainAux]⟩
  | w :: ws, gs, acc, hv, hacc, hws => by
    have hw : w < nIn + gs.length := hws w List.mem_cons_self
    let gs1 := gs ++ [⟨GateOp.and, [acc, w]⟩]
    let acc1 := nIn + gs.length
    have hv1 : ValidGates nIn gs1 := validGates_snoc hv (Or.inl rfl) hacc hw
    have hacc1 : acc1 < nIn + gs1.length := by simp [gs1, acc1]
    have hws1 : ∀ u ∈ ws, u < nIn + gs1.length := fun u hu => by
      have := hws u (List.mem_cons_of_mem _ hu)
      simp only [gs1, List.length_append, List.length_singleton]; omega
    have ih := andChainAux_spec nIn ws gs1 acc1 hv1 hacc1 hws1
    obtain ⟨⟨extra1, heq1, hlen1⟩, hv2, hres2, heval2⟩ := ih
    refine ⟨⟨⟨GateOp.and, [acc, w]⟩ :: extra1, ?_, ?_⟩, hv2, hres2, ?_⟩
    · change (andChainAux nIn gs1 acc1 ws).1 = gs ++ (⟨GateOp.and, [acc, w]⟩ :: extra1)
      rw [heq1]
      simp [gs1, List.append_assoc]
    · simp [hlen1]
    · intro x hx
      have h2 := heval2 x hx
      change (evalGates (andChainAux nIn gs1 acc1 ws).1 x).getD
        (andChainAux nIn gs1 acc1 ws).2 false = _
      rw [h2]
      have hacc_eval : (evalGates gs1 x).getD acc1 false =
          ((evalGates gs x).getD acc false && (evalGates gs x).getD w false) := by
        simpa [gs1, acc1, hx] using evalGates_snoc_and gs x acc w
      have hmap_eq : ws.map (fun u => (evalGates gs1 x).getD u false) =
          ws.map (fun u => (evalGates gs x).getD u false) := by
        apply List.map_congr_left
        intro u hu
        have hu' : u < x.length + gs.length := by rw [hx]; exact hws u (List.mem_cons_of_mem _ hu)
        exact evalGates_prefix gs [⟨GateOp.and, [acc, w]⟩] x u hu'
      rw [hacc_eval, hmap_eq]
      simp [Bool.and_assoc]

-- Palette encoding on Fin 3 (7 nonempty subsets)

def inPal : Fin 7 → Fin 3 → Bool
  | ⟨0, _⟩, d => decide (d.val = 0)
  | ⟨1, _⟩, d => decide (d.val = 1)
  | ⟨2, _⟩, d => decide (d.val = 2)
  | ⟨3, _⟩, d => decide (d.val = 0 ∨ d.val = 1)
  | ⟨4, _⟩, d => decide (d.val = 1 ∨ d.val = 2)
  | ⟨5, _⟩, d => decide (d.val = 2 ∨ d.val = 0)
  | ⟨6, _⟩, _ => true

def palIdx : Fin 3 → Fin 3 → Fin 7
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨6, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨5, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨6, by decide⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨6, by decide⟩

-- Build 4 OR gates for one site and return its 7 palette wires

def addSiteGates (nIn : Nat) (gs : List Gate) (w0 w1 w2 : Nat) : List Gate × (Fin 7 → Nat) :=
  let b := nIn + gs.length
  let g01 : Gate := ⟨GateOp.or, [w0, w1]⟩
  let g12 : Gate := ⟨GateOp.or, [w1, w2]⟩
  let g20 : Gate := ⟨GateOp.or, [w2, w0]⟩
  let g012 : Gate := ⟨GateOp.or, [b, w2]⟩
  let gs' := gs ++ [g01, g12, g20, g012]
  let wires : Fin 7 → Nat := fun p =>
    if p.val = 0 then w0
    else if p.val = 1 then w1
    else if p.val = 2 then w2
    else if p.val = 3 then b
    else if p.val = 4 then b + 1
    else if p.val = 5 then b + 2
    else b + 3
  (gs', wires)

def pick3 (w0 w1 w2 : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => w0
  | ⟨1, _⟩ => w1
  | ⟨2, _⟩ => w2

theorem addSiteGates_spec (nIn : Nat) (gs : List Gate) (w0 w1 w2 : Nat)
    (hv : ValidGates nIn gs)
    (h0 : w0 < nIn + gs.length) (h1 : w1 < nIn + gs.length) (h2 : w2 < nIn + gs.length) :
    let res := addSiteGates nIn gs w0 w1 w2
    (∃ extra : List Gate, res.1 = gs ++ extra ∧ extra.length = 4) ∧
    ValidGates nIn res.1 ∧
    (∀ p : Fin 7, res.2 p < nIn + res.1.length) ∧
    ∀ (x : List Bool), x.length = nIn →
      ∀ (p : Fin 7),
        ((evalGates res.1 x).getD (res.2 p) false = true) ↔
          ∃ d : Fin 3, inPal p d = true ∧ (evalGates gs x).getD (pick3 w0 w1 w2 d) false = true := by
  let b := nIn + gs.length
  let g01 : Gate := ⟨GateOp.or, [w0, w1]⟩
  let g12 : Gate := ⟨GateOp.or, [w1, w2]⟩
  let g20 : Gate := ⟨GateOp.or, [w2, w0]⟩
  let g012 : Gate := ⟨GateOp.or, [b, w2]⟩
  have hv1 : ValidGates nIn (gs ++ [g01]) := validGates_snoc hv (Or.inr rfl) h0 h1
  have hv2 : ValidGates nIn ((gs ++ [g01]) ++ [g12]) :=
    validGates_snoc hv1 (Or.inr rfl) (by simp; omega) (by simp; omega)
  have hv3 : ValidGates nIn (((gs ++ [g01]) ++ [g12]) ++ [g20]) :=
    validGates_snoc hv2 (Or.inr rfl) (by simp; omega) (by simp; omega)
  have hv4 : ValidGates nIn ((((gs ++ [g01]) ++ [g12]) ++ [g20]) ++ [g012]) :=
    validGates_snoc hv3 (Or.inr rfl) (by simp [b]) (by simp; omega)
  have hgs_eq : gs ++ [g01, g12, g20, g012] = (((gs ++ [g01]) ++ [g12]) ++ [g20]) ++ [g012] := by
    simp [List.append_assoc]
  refine ⟨⟨[g01, g12, g20, g012], rfl, rfl⟩, by change ValidGates nIn (gs ++ [g01, g12, g20, g012]); rw [hgs_eq]; exact hv4, ?_, ?_⟩
  · intro p
    fin_cases p <;> (simp [addSiteGates]; try omega)
  · intro x hx p
    let gs' := gs ++ [g01, g12, g20, g012]
    have ew0 : (evalGates gs' x).getD w0 false = (evalGates gs x).getD w0 false :=
      evalGates_prefix gs _ x w0 (by rw [hx]; exact h0)
    have ew1 : (evalGates gs' x).getD w1 false = (evalGates gs x).getD w1 false :=
      evalGates_prefix gs _ x w1 (by rw [hx]; exact h1)
    have ew2 : (evalGates gs' x).getD w2 false = (evalGates gs x).getD w2 false :=
      evalGates_prefix gs _ x w2 (by rw [hx]; exact h2)
    have eb0 : (evalGates gs' x).getD b false =
        ((evalGates gs x).getD w0 false || (evalGates gs x).getD w1 false) := by
      have ha : gs' = (gs ++ [g01]) ++ [g12, g20, g012] := by simp [gs']
      rw [ha, evalGates_prefix (gs ++ [g01]) [g12, g20, g012] x b (by simp [b, hx])]
      simpa [b, hx, g01] using evalGates_snoc_or gs x w0 w1
    have eb1 : (evalGates gs' x).getD (b + 1) false =
        ((evalGates gs x).getD w1 false || (evalGates gs x).getD w2 false) := by
      have ha : gs' = ((gs ++ [g01]) ++ [g12]) ++ [g20, g012] := by simp [gs']
      rw [ha, evalGates_prefix ((gs ++ [g01]) ++ [g12]) [g20, g012] x (b + 1)
        (by simp [b, hx]; omega)]
      have hidx : b + 1 = x.length + (gs ++ [g01]).length := by simp [b, hx]; omega
      rw [hidx, evalGates_snoc_or (gs ++ [g01]) x w1 w2]
      rw [evalGates_prefix gs [g01] x w1 (by rw [hx]; exact h1),
        evalGates_prefix gs [g01] x w2 (by rw [hx]; exact h2)]
    have eb2 : (evalGates gs' x).getD (b + 2) false =
        ((evalGates gs x).getD w2 false || (evalGates gs x).getD w0 false) := by
      have ha : gs' = (((gs ++ [g01]) ++ [g12]) ++ [g20]) ++ [g012] := by simp [gs']
      rw [ha, evalGates_prefix (((gs ++ [g01]) ++ [g12]) ++ [g20]) [g012] x (b + 2)
        (by simp [b, hx]; omega)]
      have hidx : b + 2 = x.length + ((gs ++ [g01]) ++ [g12]).length := by simp [b, hx]; omega
      rw [hidx, evalGates_snoc_or ((gs ++ [g01]) ++ [g12]) x w2 w0]
      have hp1 : (gs ++ [g01]) ++ [g12] = gs ++ [g01, g12] := by simp
      rw [hp1, evalGates_prefix gs [g01, g12] x w2 (by rw [hx]; exact h2),
        evalGates_prefix gs [g01, g12] x w0 (by rw [hx]; exact h0)]
    have eb3 : (evalGates gs' x).getD (b + 3) false =
        (((evalGates gs x).getD w0 false || (evalGates gs x).getD w1 false) ||
          (evalGates gs x).getD w2 false) := by
      have ha : gs' = (((gs ++ [g01]) ++ [g12]) ++ [g20]) ++ [g012] := by simp [gs']
      rw [ha]
      have hidx : b + 3 = x.length + (((gs ++ [g01]) ++ [g12]) ++ [g20]).length := by
        simp [b, hx]; omega
      rw [hidx, evalGates_snoc_or (((gs ++ [g01]) ++ [g12]) ++ [g20]) x b w2]
      have hpb : (evalGates (((gs ++ [g01]) ++ [g12]) ++ [g20]) x).getD b false =
          ((evalGates gs x).getD w0 false || (evalGates gs x).getD w1 false) := by
        have h1' : (((gs ++ [g01]) ++ [g12]) ++ [g20]) = (gs ++ [g01]) ++ [g12, g20] := by simp
        rw [h1', evalGates_prefix (gs ++ [g01]) [g12, g20] x b (by simp [b, hx])]
        simpa [b, hx, g01] using evalGates_snoc_or gs x w0 w1
      have hpw2 : (evalGates (((gs ++ [g01]) ++ [g12]) ++ [g20]) x).getD w2 false =
          (evalGates gs x).getD w2 false := by
        have h1' : (((gs ++ [g01]) ++ [g12]) ++ [g20]) = gs ++ [g01, g12, g20] := by simp
        rw [h1']
        exact evalGates_prefix gs [g01, g12, g20] x w2 (by rw [hx]; exact h2)
      rw [hpb, hpw2]
    fin_cases p
    · change (evalGates gs' x).getD w0 false = true ↔ _
      rw [ew0]
      constructor
      · intro h; exact ⟨⟨0, by decide⟩, rfl, h⟩
      · rintro ⟨d, hd, hval⟩
        fin_cases d
        · exact hval
        · simp [inPal] at hd
        · simp [inPal] at hd
    · change (evalGates gs' x).getD w1 false = true ↔ _
      rw [ew1]
      constructor
      · intro h; exact ⟨⟨1, by decide⟩, rfl, h⟩
      · rintro ⟨d, hd, hval⟩
        fin_cases d
        · simp [inPal] at hd
        · exact hval
        · simp [inPal] at hd
    · change (evalGates gs' x).getD w2 false = true ↔ _
      rw [ew2]
      constructor
      · intro h; exact ⟨⟨2, by decide⟩, rfl, h⟩
      · rintro ⟨d, hd, hval⟩
        fin_cases d
        · simp [inPal] at hd
        · simp [inPal] at hd
        · exact hval
    · change (evalGates gs' x).getD b false = true ↔ _
      rw [eb0, Bool.or_eq_true]
      constructor
      · rintro (h | h)
        · exact ⟨⟨0, by decide⟩, rfl, h⟩
        · exact ⟨⟨1, by decide⟩, rfl, h⟩
      · rintro ⟨d, hd, hval⟩
        fin_cases d
        · exact Or.inl hval
        · exact Or.inr hval
        · simp [inPal] at hd
    · change (evalGates gs' x).getD (b + 1) false = true ↔ _
      rw [eb1, Bool.or_eq_true]
      constructor
      · rintro (h | h)
        · exact ⟨⟨1, by decide⟩, rfl, h⟩
        · exact ⟨⟨2, by decide⟩, rfl, h⟩
      · rintro ⟨d, hd, hval⟩
        fin_cases d
        · simp [inPal] at hd
        · exact Or.inl hval
        · exact Or.inr hval
    · change (evalGates gs' x).getD (b + 2) false = true ↔ _
      rw [eb2, Bool.or_eq_true]
      constructor
      · rintro (h | h)
        · exact ⟨⟨2, by decide⟩, rfl, h⟩
        · exact ⟨⟨0, by decide⟩, rfl, h⟩
      · rintro ⟨d, hd, hval⟩
        fin_cases d
        · exact Or.inr hval
        · simp [inPal] at hd
        · exact Or.inl hval
    · change (evalGates gs' x).getD (b + 3) false = true ↔ _
      rw [eb3, Bool.or_eq_true, Bool.or_eq_true]
      constructor
      · rintro ((h | h) | h)
        · exact ⟨⟨0, by decide⟩, rfl, h⟩
        · exact ⟨⟨1, by decide⟩, rfl, h⟩
        · exact ⟨⟨2, by decide⟩, rfl, h⟩
      · rintro ⟨d, _, hval⟩
        fin_cases d
        · exact Or.inl (Or.inl hval)
        · exact Or.inl (Or.inr hval)
        · exact Or.inr hval

-- Build all 4*k site gates for a group

def addSitesLoop (nIn base : Nat) (gs : List Gate) :
    (k : Nat) → List Gate × (Fin k → Fin 7 → Nat)
  | 0 => (gs, fun i => Fin.elim0 i)
  | k + 1 =>
    let r1 := addSitesLoop nIn base gs k
    let r2 := addSiteGates nIn r1.1 (base + 3 * k) (base + 3 * k + 1) (base + 3 * k + 2)
    (r2.1, fun i => if h : i.val < k then r1.2 ⟨i.val, h⟩ else r2.2)

theorem addSitesLoop_spec (nIn base : Nat) (gs : List Gate) (hv : ValidGates nIn gs) :
    ∀ (k : Nat), base + 3 * k ≤ nIn →
      let res := addSitesLoop nIn base gs k
      (∃ extra : List Gate, res.1 = gs ++ extra ∧ extra.length = 4 * k) ∧
      ValidGates nIn res.1 ∧
      (∀ i p, res.2 i p < nIn + res.1.length) ∧
      ∀ (x : List Bool), x.length = nIn →
        ∀ (i : Fin k) (p : Fin 7),
          ((evalGates res.1 x).getD (res.2 i p) false = true) ↔
            ∃ d : Fin 3, inPal p d = true ∧ x.getD (base + 3 * i.val + d.val) false = true
  | 0, _ => ⟨⟨[], by simp [addSitesLoop], rfl⟩, hv, fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
  | k + 1, hbk => by
    have ih := addSitesLoop_spec nIn base gs hv k (by omega)
    obtain ⟨⟨ex1, heq1, hlen1⟩, hv1, hlt1, heval1⟩ := ih
    let r1 := addSitesLoop nIn base gs k
    have hw0 : base + 3 * k < nIn + r1.1.length := by omega
    have hw1 : base + 3 * k + 1 < nIn + r1.1.length := by omega
    have hw2 : base + 3 * k + 2 < nIn + r1.1.length := by omega
    have hs := addSiteGates_spec nIn r1.1 (base + 3 * k) (base + 3 * k + 1) (base + 3 * k + 2)
      hv1 hw0 hw1 hw2
    obtain ⟨⟨ex2, heq2, hlen2⟩, hv2, hlt2, heval2⟩ := hs
    let r2 := addSiteGates nIn r1.1 (base + 3 * k) (base + 3 * k + 1) (base + 3 * k + 2)
    refine ⟨⟨ex1 ++ ex2, ?_, ?_⟩, hv2, ?_, ?_⟩
    · change r2.1 = gs ++ (ex1 ++ ex2)
      rw [heq2, heq1, List.append_assoc]
    · simp [hlen1, hlen2]; omega
    · intro i p
      simp only [addSitesLoop]
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        have hlt_i : r1.2 ⟨i.val, hi⟩ p < nIn + r1.1.length := hlt1 ⟨i.val, hi⟩ p
        change r1.2 ⟨i.val, hi⟩ p < nIn + r2.1.length
        rw [heq2]; simp; omega
      · simp only [hi, ↓reduceDIte]
        exact hlt2 p
    · intro x hx i p
      simp only [addSitesLoop]
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        have hlt_i : r1.2 ⟨i.val, hi⟩ p < x.length + r1.1.length := by
          rw [hx]; exact hlt1 ⟨i.val, hi⟩ p
        have hpref : (evalGates r2.1 x).getD (r1.2 ⟨i.val, hi⟩ p) false =
            (evalGates r1.1 x).getD (r1.2 ⟨i.val, hi⟩ p) false := by
          rw [heq2]; exact evalGates_prefix r1.1 ex2 x _ hlt_i
        change (evalGates r2.1 x).getD (r1.2 ⟨i.val, hi⟩ p) false = true ↔ _
        rw [hpref]
        exact heval1 x hx ⟨i.val, hi⟩ p
      · simp only [hi, ↓reduceDIte]
        have hik : i.val = k := by omega
        change (evalGates r2.1 x).getD (r2.2 p) false = true ↔ _
        rw [heval2 x hx p]
        have hpre : ∀ w < nIn, (evalGates r1.1 x).getD w false = x.getD w false := fun w hw => by
          simpa [evalGates] using evalGates_prefix [] r1.1 x w (by simp [hx, hw])
        have hpick : ∀ d : Fin 3, pick3 (base + 3 * k) (base + 3 * k + 1) (base + 3 * k + 2) d =
            base + 3 * i.val + d.val := fun d => by
          fin_cases d <;> simp [pick3, hik]
        constructor <;> (rintro ⟨d, hd, hval⟩; refine ⟨d, hd, ?_⟩)
        · rw [hpick d] at hval
          rw [hpre _ (by have := d.isLt; omega)] at hval
          exact hval
        · rw [hpick d, hpre _ (by have := d.isLt; omega)]
          exact hval

-- Add 7 AND reductions for one group

def addAnd7 (nIn : Nat) (gs : List Gate) (k : Nat) (hk : 0 < k) (sw : Fin k → Fin 7 → Nat) :
    List Gate × (Fin 7 → Nat) :=
  let reduceOne (gs0 : List Gate) (p : Fin 7) : List Gate × Nat :=
    let ws := (List.finRange k).map (fun i => sw i p)
    andChainAux nIn gs0 (sw ⟨0, hk⟩ p) ws.tail
  let r0 := reduceOne gs ⟨0, by decide⟩
  let r1 := reduceOne r0.1 ⟨1, by decide⟩
  let r2 := reduceOne r1.1 ⟨2, by decide⟩
  let r3 := reduceOne r2.1 ⟨3, by decide⟩
  let r4 := reduceOne r3.1 ⟨4, by decide⟩
  let r5 := reduceOne r4.1 ⟨5, by decide⟩
  let r6 := reduceOne r5.1 ⟨6, by decide⟩
  let out : Fin 7 → Nat := fun p =>
    if p.val = 0 then r0.2
    else if p.val = 1 then r1.2
    else if p.val = 2 then r2.2
    else if p.val = 3 then r3.2
    else if p.val = 4 then r4.2
    else if p.val = 5 then r5.2
    else r6.2
  (r6.1, out)

theorem finRange_cons_tail (k : Nat) (hk : 0 < k) :
    ⟨0, hk⟩ :: (List.finRange k).tail = List.finRange k := by
  cases k with
  | zero => omega
  | succ k' => simp [List.finRange_succ]

theorem addAnd7_spec (nIn : Nat) (gs : List Gate) (k : Nat) (hk : 0 < k)
    (sw : Fin k → Fin 7 → Nat)
    (hv : ValidGates nIn gs)
    (hsw : ∀ i p, sw i p < nIn + gs.length) :
    let res := addAnd7 nIn gs k hk sw
    (∃ extra : List Gate, res.1 = gs ++ extra ∧ extra.length = 7 * (k - 1)) ∧
    ValidGates nIn res.1 ∧
    (∀ p : Fin 7, res.2 p < nIn + res.1.length) ∧
    ∀ (x : List Bool), x.length = nIn →
      ∀ (p : Fin 7),
        (((evalGates res.1 x).getD (res.2 p) false = true) ↔
          ∀ i : Fin k, (evalGates gs x).getD (sw i p) false = true) := by
  have step_spec : ∀ (gs0 : List Gate) (ex0 : List Gate), gs0 = gs ++ ex0 →
      ValidGates nIn gs0 → ∀ (p : Fin 7),
        let ws := ((List.finRange k).map (fun i => sw i p)).tail
        let r := andChainAux nIn gs0 (sw ⟨0, hk⟩ p) ws
        (∃ extra : List Gate, r.1 = gs0 ++ extra ∧ extra.length = k - 1) ∧
        ValidGates nIn r.1 ∧
        r.2 < nIn + r.1.length ∧
        ∀ (x : List Bool), x.length = nIn →
          (((evalGates r.1 x).getD r.2 false = true) ↔
            ∀ i : Fin k, (evalGates gs x).getD (sw i p) false = true) := by
    intro gs0 ex0 hgs0 hv0 p
    have hacc : sw ⟨0, hk⟩ p < nIn + gs0.length := by
      have := hsw ⟨0, hk⟩ p; simp [hgs0]; omega
    have hws_lt : ∀ w ∈ ((List.finRange k).map (fun i => sw i p)).tail, w < nIn + gs0.length := by
      intro w hw
      have hmem := List.mem_of_mem_tail hw
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
      have := hsw i p; simp [hgs0]; omega
    have hsp := andChainAux_spec nIn _ gs0 (sw ⟨0, hk⟩ p) hv0 hacc hws_lt
    obtain ⟨⟨extra, heq, hlen⟩, hv', hr', heval⟩ := hsp
    have hlen' : extra.length = k - 1 := by simp [hlen]
    refine ⟨⟨extra, heq, hlen'⟩, hv', hr', ?_⟩
    intro x hx
    rw [heval x hx]
    have hhead : (evalGates gs0 x).getD (sw ⟨0, hk⟩ p) false =
        (evalGates gs x).getD (sw ⟨0, hk⟩ p) false := by
      rw [hgs0]; exact evalGates_prefix gs ex0 x _ (by rw [hx]; exact hsw ⟨0, hk⟩ p)
    have htail_map : (((List.finRange k).map (fun i => sw i p)).tail.map
        (fun w => (evalGates gs0 x).getD w false)) =
        ((List.finRange k).tail.map (fun i => (evalGates gs x).getD (sw i p) false)) := by
      rw [← List.map_tail, List.map_map]
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp]
      rw [hgs0]
      exact evalGates_prefix gs ex0 x _ (by rw [hx]; exact hsw i p)
    rw [hhead, htail_map]
    have hcomb : ((evalGates gs x).getD (sw ⟨0, hk⟩ p) false &&
        ((List.finRange k).tail.map (fun i => (evalGates gs x).getD (sw i p) false)).all id) =
        ((List.finRange k).map (fun i => (evalGates gs x).getD (sw i p) false)).all id := by
      conv_rhs => rw [← finRange_cons_tail k hk]
      simp
    rw [hcomb]
    simp [List.all_eq_true]
  let r0 := andChainAux nIn gs (sw ⟨0, hk⟩ ⟨0, by decide⟩)
    (((List.finRange k).map (fun i => sw i ⟨0, by decide⟩)).tail)
  have s0 := step_spec gs [] (by simp) hv ⟨0, by decide⟩
  obtain ⟨⟨e0, he0, hl0⟩, hv0, hr0, ev0⟩ := s0
  let r1 := andChainAux nIn r0.1 (sw ⟨0, hk⟩ ⟨1, by decide⟩)
    (((List.finRange k).map (fun i => sw i ⟨1, by decide⟩)).tail)
  have s1 := step_spec r0.1 e0 he0 hv0 ⟨1, by decide⟩
  obtain ⟨⟨e1, he1, hl1⟩, hv1, hr1, ev1⟩ := s1
  let r2 := andChainAux nIn r1.1 (sw ⟨0, hk⟩ ⟨2, by decide⟩)
    (((List.finRange k).map (fun i => sw i ⟨2, by decide⟩)).tail)
  have s2 := step_spec r1.1 (e0 ++ e1) (by rw [he1, he0, List.append_assoc]) hv1 ⟨2, by decide⟩
  obtain ⟨⟨e2, he2, hl2⟩, hv2, hr2, ev2⟩ := s2
  let r3 := andChainAux nIn r2.1 (sw ⟨0, hk⟩ ⟨3, by decide⟩)
    (((List.finRange k).map (fun i => sw i ⟨3, by decide⟩)).tail)
  have s3 := step_spec r2.1 (e0 ++ e1 ++ e2)
    (by rw [he2, he1, he0]; simp [List.append_assoc]) hv2 ⟨3, by decide⟩
  obtain ⟨⟨e3, he3, hl3⟩, hv3, hr3, ev3⟩ := s3
  let r4 := andChainAux nIn r3.1 (sw ⟨0, hk⟩ ⟨4, by decide⟩)
    (((List.finRange k).map (fun i => sw i ⟨4, by decide⟩)).tail)
  have s4 := step_spec r3.1 (e0 ++ e1 ++ e2 ++ e3)
    (by rw [he3, he2, he1, he0]; simp [List.append_assoc]) hv3 ⟨4, by decide⟩
  obtain ⟨⟨e4, he4, hl4⟩, hv4, hr4, ev4⟩ := s4
  let r5 := andChainAux nIn r4.1 (sw ⟨0, hk⟩ ⟨5, by decide⟩)
    (((List.finRange k).map (fun i => sw i ⟨5, by decide⟩)).tail)
  have s5 := step_spec r4.1 (e0 ++ e1 ++ e2 ++ e3 ++ e4)
    (by rw [he4, he3, he2, he1, he0]; simp [List.append_assoc]) hv4 ⟨5, by decide⟩
  obtain ⟨⟨e5, he5, hl5⟩, hv5, hr5, ev5⟩ := s5
  let r6 := andChainAux nIn r5.1 (sw ⟨0, hk⟩ ⟨6, by decide⟩)
    (((List.finRange k).map (fun i => sw i ⟨6, by decide⟩)).tail)
  have s6 := step_spec r5.1 (e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5)
    (by rw [he5, he4, he3, he2, he1, he0]; simp [List.append_assoc]) hv5 ⟨6, by decide⟩
  obtain ⟨⟨e6, he6, hl6⟩, hv6, hr6, ev6⟩ := s6
  have hlen_r6_r0 : r0.1.length ≤ r6.1.length := by
    rw [he6, he5, he4, he3, he2, he1]; simp
  have hlen_r6_r1 : r1.1.length ≤ r6.1.length := by
    rw [he6, he5, he4, he3, he2]; simp
  have hlen_r6_r2 : r2.1.length ≤ r6.1.length := by
    rw [he6, he5, he4, he3]; simp
  have hlen_r6_r3 : r3.1.length ≤ r6.1.length := by
    rw [he6, he5, he4]; simp
  have hlen_r6_r4 : r4.1.length ≤ r6.1.length := by
    rw [he6, he5]; simp
  have hlen_r6_r5 : r5.1.length ≤ r6.1.length := by
    rw [he6]; simp
  refine ⟨⟨e0 ++ e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6, ?_, ?_⟩, hv6, ?_, ?_⟩
  · change r6.1 = _
    rw [he6, he5, he4, he3, he2, he1, he0]
    simp [List.append_assoc]
  · simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6]; omega
  · intro p
    fin_cases p
    · change r0.2 < nIn + r6.1.length; exact Nat.lt_of_lt_of_le hr0 (Nat.add_le_add_left hlen_r6_r0 nIn)
    · change r1.2 < nIn + r6.1.length; exact Nat.lt_of_lt_of_le hr1 (Nat.add_le_add_left hlen_r6_r1 nIn)
    · change r2.2 < nIn + r6.1.length; exact Nat.lt_of_lt_of_le hr2 (Nat.add_le_add_left hlen_r6_r2 nIn)
    · change r3.2 < nIn + r6.1.length; exact Nat.lt_of_lt_of_le hr3 (Nat.add_le_add_left hlen_r6_r3 nIn)
    · change r4.2 < nIn + r6.1.length; exact Nat.lt_of_lt_of_le hr4 (Nat.add_le_add_left hlen_r6_r4 nIn)
    · change r5.2 < nIn + r6.1.length; exact Nat.lt_of_lt_of_le hr5 (Nat.add_le_add_left hlen_r6_r5 nIn)
    · change r6.2 < nIn + r6.1.length; exact hr6
  · intro x hx p
    fin_cases p
    · change (evalGates r6.1 x).getD r0.2 false = true ↔ _
      have h1 : r6.1 = r0.1 ++ (e1 ++ e2 ++ e3 ++ e4 ++ e5 ++ e6) := by
        rw [he6, he5, he4, he3, he2, he1]; simp [List.append_assoc]
      rw [h1, evalGates_prefix r0.1 _ x r0.2 (by rw [hx]; exact hr0)]
      exact ev0 x hx
    · change (evalGates r6.1 x).getD r1.2 false = true ↔ _
      have h1 : r6.1 = r1.1 ++ (e2 ++ e3 ++ e4 ++ e5 ++ e6) := by
        rw [he6, he5, he4, he3, he2]; simp [List.append_assoc]
      rw [h1, evalGates_prefix r1.1 _ x r1.2 (by rw [hx]; exact hr1)]
      exact ev1 x hx
    · change (evalGates r6.1 x).getD r2.2 false = true ↔ _
      have h1 : r6.1 = r2.1 ++ (e3 ++ e4 ++ e5 ++ e6) := by
        rw [he6, he5, he4, he3]; simp [List.append_assoc]
      rw [h1, evalGates_prefix r2.1 _ x r2.2 (by rw [hx]; exact hr2)]
      exact ev2 x hx
    · change (evalGates r6.1 x).getD r3.2 false = true ↔ _
      have h1 : r6.1 = r3.1 ++ (e4 ++ e5 ++ e6) := by
        rw [he6, he5, he4]; simp [List.append_assoc]
      rw [h1, evalGates_prefix r3.1 _ x r3.2 (by rw [hx]; exact hr3)]
      exact ev3 x hx
    · change (evalGates r6.1 x).getD r4.2 false = true ↔ _
      have h1 : r6.1 = r4.1 ++ (e5 ++ e6) := by
        rw [he6, he5]; simp [List.append_assoc]
      rw [h1, evalGates_prefix r4.1 _ x r4.2 (by rw [hx]; exact hr4)]
      exact ev4 x hx
    · change (evalGates r6.1 x).getD r5.2 false = true ↔ _
      have h1 : r6.1 = r5.1 ++ e6 := he6
      rw [h1, evalGates_prefix r5.1 _ x r5.2 (by rw [hx]; exact hr5)]
      exact ev5 x hx
    · change (evalGates r6.1 x).getD r6.2 false = true ↔ _
      exact ev6 x hx

-- Build all groups 0 .. t-1

def buildGroups {n : Nat} (m : Fin n → Nat) (hm : ∀ v, 0 < m v) (nIn : Nat) :
    (t : Nat) → t ≤ n → List Gate × (Fin t → Fin 7 → Nat)
  | 0, _ => ([], fun v => Fin.elim0 v)
  | t + 1, ht =>
    let rprev := buildGroups m hm nIn t (Nat.le_of_lt ht)
    let v : Fin n := ⟨t, ht⟩
    let base := 3 * off m v
    let rs := addSitesLoop nIn base rprev.1 (m v)
    let ra := addAnd7 nIn rs.1 (m v) (hm v) rs.2
    (ra.1, fun u => if h : u.val < t then rprev.2 ⟨u.val, h⟩ else ra.2)

theorem off_succ_le_sites {n : Nat} (m : Fin n → Nat) (t : Nat) (ht : t < n) :
    off m ⟨t, ht⟩ + m ⟨t, ht⟩ = (((List.finRange n).take (t + 1)).map m).sum := by
  unfold off
  have h1 : (List.finRange n).take (t + 1) = (List.finRange n).take t ++ [⟨t, ht⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [ht])]
    simp
  rw [h1, List.map_append, List.sum_append]
  simp

theorem sum_take_le_univ {n : Nat} (m : Fin n → Nat) (t : Nat) :
    (((List.finRange n).take t).map m).sum ≤ Finset.univ.sum m := by
  rw [← sum_map_finRange]
  have h := List.take_append_drop t (List.finRange n)
  conv_rhs => rw [← h, List.map_append, List.sum_append]
  omega

theorem buildGroups_spec {n : Nat} (m : Fin n → Nat) (hm : ∀ v, 0 < m v)
    (nIn : Nat) (hnIn : 3 * Finset.univ.sum m ≤ nIn) :
    ∀ (t : Nat) (ht : t ≤ n),
      let res := buildGroups m hm nIn t ht
      res.1.length + 7 * t = 11 * (((List.finRange n).take t).map m).sum ∧
      ValidGates nIn res.1 ∧
      (∀ u p, res.2 u p < nIn + res.1.length) ∧
      ∀ (x : List Bool), x.length = nIn →
        ∀ (u : Fin t) (p : Fin 7),
          (((evalGates res.1 x).getD (res.2 u p) false = true) ↔
            ∀ i : Fin (m ⟨u.val, lt_of_lt_of_le u.isLt ht⟩),
              ∃ d : Fin 3, inPal p d = true ∧
                x.getD (inWire m ⟨u.val, lt_of_lt_of_le u.isLt ht⟩ i d) false = true)
  | 0, _ => ⟨by simp [buildGroups], validGates_nil nIn, fun u => Fin.elim0 u, fun _ _ u => Fin.elim0 u⟩
  | t + 1, ht => by
    have ih := buildGroups_spec m hm nIn hnIn t (Nat.le_of_lt ht)
    obtain ⟨hlen0, hv0, hlt0, heval0⟩ := ih
    let rprev := buildGroups m hm nIn t (Nat.le_of_lt ht)
    let v : Fin n := ⟨t, ht⟩
    let base := 3 * off m v
    have hbase : base + 3 * m v ≤ nIn := by
      have h1 := off_succ_le_sites m t ht
      have h2 := sum_take_le_univ m (t + 1)
      simp only [base, v] at *
      omega
    have hs := addSitesLoop_spec nIn base rprev.1 hv0 (m v) hbase
    obtain ⟨⟨exS, heqS, hlenS⟩, hvS, hltS, hevalS⟩ := hs
    let rs := addSitesLoop nIn base rprev.1 (m v)
    have ha := addAnd7_spec nIn rs.1 (m v) (hm v) rs.2 hvS hltS
    obtain ⟨⟨exA, heqA, hlenA⟩, hvA, hltA, hevalA⟩ := ha
    let ra := addAnd7 nIn rs.1 (m v) (hm v) rs.2
    have hlen_ra : ra.1.length = rprev.1.length + 4 * m v + 7 * (m v - 1) := by
      rw [heqA, heqS]; simp [hlenS, hlenA]; omega
    refine ⟨?_, hvA, ?_, ?_⟩
    · have hmv : 0 < m v := hm v
      have htake := off_succ_le_sites m t ht
      unfold off at htake
      dsimp only at htake
      change ra.1.length + 7 * (t + 1) = 11 * (((List.finRange n).take (t + 1)).map m).sum
      have hlen0' : rprev.1.length + 7 * t = 11 * (((List.finRange n).take t).map m).sum := hlen0
      dsimp only [v] at hlen_ra hmv
      rw [← htake, hlen_ra]
      omega
    · intro u p
      simp only [buildGroups]
      by_cases hu : u.val < t
      · simp only [hu, ↓reduceDIte]
        have hlt_u : rprev.2 ⟨u.val, hu⟩ p < nIn + rprev.1.length := hlt0 ⟨u.val, hu⟩ p
        change rprev.2 ⟨u.val, hu⟩ p < nIn + ra.1.length
        omega
      · simp only [hu, ↓reduceDIte]
        exact hltA p
    · intro x hx u p
      simp only [buildGroups]
      by_cases hu : u.val < t
      · simp only [hu, ↓reduceDIte]
        have hlt_u : rprev.2 ⟨u.val, hu⟩ p < x.length + rprev.1.length := by
          rw [hx]; exact hlt0 ⟨u.val, hu⟩ p
        have hpref : (evalGates ra.1 x).getD (rprev.2 ⟨u.val, hu⟩ p) false =
            (evalGates rprev.1 x).getD (rprev.2 ⟨u.val, hu⟩ p) false := by
          have h1 : ra.1 = rprev.1 ++ (exS ++ exA) := by
            rw [heqA, heqS, List.append_assoc]
          rw [h1]
          exact evalGates_prefix rprev.1 (exS ++ exA) x _ hlt_u
        change (evalGates ra.1 x).getD (rprev.2 ⟨u.val, hu⟩ p) false = true ↔ _
        rw [hpref]
        exact heval0 x hx ⟨u.val, hu⟩ p
      · simp only [hu, ↓reduceDIte]
        have hut : u.val = t := by omega
        have heq_v : (⟨u.val, lt_of_lt_of_le u.isLt ht⟩ : Fin n) = v := Fin.ext hut
        rw [heq_v]
        change (evalGates ra.1 x).getD (ra.2 p) false = true ↔ _
        rw [hevalA x hx p]
        constructor
        · intro hall i
          have hi := (hevalS x hx i p).mp (hall i)
          simpa [inWire, base, Nat.mul_add] using hi
        · intro hall i
          apply (hevalS x hx i p).mpr
          simpa [inWire, base, Nat.mul_add] using hall i

-- Finite Fin 3 palette lemmas (decidable over 8 and 27 functions!)

theorem palette_forward_finite (P : Fin 3 → Bool) :
    (∃ c : Fin 3, P c = true) →
    ∃ y : Fin 3 → Fin 3,
      (∀ j, P (y j) = true) ∧
      (∀ c, P c = true → y c = c) ∧
      (∀ j d, P d = true → inPal (palIdx j (y j)) d = true) := by
  revert P; decide

theorem exists_slot_subset_image (y : Fin 3 → Fin 3) :
    ∃ j : Fin 3, ∀ d : Fin 3, inPal (palIdx j (y j)) d = true → ∃ k : Fin 3, y k = d := by
  revert y; decide

theorem main_core (n : Nat) (m : Fin n → Nat) (hm : ∀ v, 0 < m v) :
    let V := Fin n
    let Q := Fin 3
    let sites := Finset.univ.sum m
    let inputs := 3 * sites + 2
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : V → Q → Q → Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size + 7 * n ≤ 11 * sites ∧ C.output < inputs + C.size ∧
      (∀ v j c, out v j c < inputs + C.size) ∧
      ∀ (A : (v : V) → Fin (m v) → Q → Bool)
        (R : V → V → Q → Q → Prop) (pin : (v : V) → Fin (m v) → Option Q),
        let bits := (List.ofFn (fun v : V =>
          (List.ofFn (fun i : Fin (m v) => List.ofFn (A v i))).flatten)).flatten ++ [false,true]
        let B := fun v j c => (C.wires bits).getD (out v j c) false
        let ok := fun (t : V → Nat) (L : (v : V) → Fin (t v) → Q → Bool)
          (x : (v : V) → Fin (t v) → Q) =>
            (∀ v i, L v i (x v i) = true) ∧
            ∀ v w, v ≠ w → ∀ i j, R v w (x v i) (x w j)
        (∃ x, ok m A x ∧ ∀ v i c, pin v i = some c → x v i = c) ↔
          (∀ v i c, pin v i = some c → A v i c = true) ∧
          ∃ y, ok (fun _ => 3) B y ∧ ∀ v i c, pin v i = some c → y v c = c := by
  intro V Q sites inputs
  have hspec := buildGroups_spec m hm inputs (by omega) n le_rfl
  let built := buildGroups m hm inputs n le_rfl
  obtain ⟨hlen_eq, hv, hlt, heval⟩ := hspec
  have htake_all : ((List.finRange n).take n).map m = (List.finRange n).map m := by
    rw [List.take_of_length_le (by simp)]
  rw [htake_all, sum_map_finRange] at hlen_eq
  have hlen_built : built.1.length + 7 * n = 11 * sites := hlen_eq
  let C : Circuit := ⟨built.1, 0⟩
  let out : V → Q → Q → Nat := fun v j c => built.2 v (palIdx j c)
  refine ⟨C, out, hv.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj i hi
    exact hv.2 j hj i hi
  · change built.1.length + 7 * n ≤ 11 * sites
    omega
  · change 0 < inputs + built.1.length
    omega
  · intro v j c
    exact hlt v (palIdx j c)
  · intro A R pin bits B ok
    have hbits_len : bits.length = inputs := bits_length m A
    have hB_iff : ∀ v j c, B v j c = true ↔
        ∀ i : Fin (m v), ∃ d : Fin 3, inPal (palIdx j c) d = true ∧ A v i d = true := by
      intro v j c
      change (evalGates built.1 bits).getD (built.2 v (palIdx j c)) false = true ↔ _
      rw [heval bits hbits_len v (palIdx j c)]
      constructor
      · intro h i
        obtain ⟨d, hd, hbit⟩ := h i
        rw [bits_getD_inWire m A v i d] at hbit
        exact ⟨d, hd, hbit⟩
      · intro h i
        obtain ⟨d, hd, hbit⟩ := h i
        refine ⟨d, hd, ?_⟩
        rw [bits_getD_inWire m A v i d]
        exact hbit
    constructor
    · rintro ⟨x, ⟨hxL, hxR⟩, hxpin⟩
      refine ⟨fun v i c hpin => ?_, ?_⟩
      · rw [← hxpin v i c hpin]; exact hxL v i
      · have hex_v : ∀ v : V, ∃ yv : Q → Q,
            (∀ j, ∃ i : Fin (m v), x v i = yv j) ∧
            (∀ i : Fin (m v), yv (x v i) = x v i) ∧
            (∀ j, B v j (yv j) = true) := by
          intro v
          classical
          let P : Q → Bool := fun d => decide (∃ i : Fin (m v), x v i = d)
          have hP_ne : ∃ d, P d = true := ⟨x v ⟨0, hm v⟩, by simp [P]⟩
          obtain ⟨yv, hyP, hyfix, hypal⟩ := palette_forward_finite P hP_ne
          refine ⟨yv, ?_, ?_, ?_⟩
          · intro j
            have h := hyP j
            simp only [P, decide_eq_true_eq] at h
            exact h
          · intro i
            exact hyfix (x v i) (by simp [P])
          · intro j
            apply (hB_iff v j (yv j)).mpr
            intro i
            exact ⟨x v i, hypal j (x v i) (by simp [P]), hxL v i⟩
        classical
        let y : (v : V) → Fin 3 → Q := fun v => Classical.choose (hex_v v)
        have hy_spec : ∀ v, (∀ j, ∃ i : Fin (m v), x v i = y v j) ∧
            (∀ i : Fin (m v), y v (x v i) = x v i) ∧
            (∀ j, B v j (y v j) = true) := fun v => Classical.choose_spec (hex_v v)
        refine ⟨y, ⟨fun v j => (hy_spec v).2.2 j, ?_⟩, ?_⟩
        · intro v w hvw j₁ j₂
          obtain ⟨i₁, hi₁⟩ := (hy_spec v).1 j₁
          obtain ⟨i₂, hi₂⟩ := (hy_spec w).1 j₂
          rw [← hi₁, ← hi₂]
          exact hxR v w hvw i₁ i₂
        · intro v i c hpin
          have h1 := hxpin v i c hpin
          rw [← h1]
          exact (hy_spec v).2.1 i
    · rintro ⟨hpinA, y, ⟨hyB, hyR⟩, hypin⟩
      have hex_vi : ∀ v i, ∃ c : Q, (∃ j : Q, y v j = c) ∧ A v i c = true ∧
          (∀ c0, pin v i = some c0 → c = c0) := by
        intro v i
        cases hp : pin v i with
        | some c0 =>
          refine ⟨c0, ⟨c0, hypin v i c0 hp⟩, hpinA v i c0 hp, fun c1 hc1 => ?_⟩
          exact Option.some.inj hc1
        | none =>
          obtain ⟨j, hj⟩ := exists_slot_subset_image (y v)
          obtain ⟨d, hd, hdA⟩ := (hB_iff v j (y v j)).mp (hyB v j) i
          exact ⟨d, hj d hd, hdA, fun _ hc1 => by cases hc1⟩
      classical
      let x : (v : V) → Fin (m v) → Q := fun v i => Classical.choose (hex_vi v i)
      have hx_spec : ∀ v i, (∃ j : Q, y v j = x v i) ∧ A v i (x v i) = true ∧
          (∀ c0, pin v i = some c0 → x v i = c0) := fun v i => Classical.choose_spec (hex_vi v i)
      refine ⟨x, ⟨fun v i => (hx_spec v i).2.1, ?_⟩, fun v i c hpin => (hx_spec v i).2.2 c hpin⟩
      intro v w hvw i₁ i₂
      obtain ⟨j₁, hj₁⟩ := (hx_spec v i₁).1
      obtain ⟨j₂, hj₂⟩ := (hx_spec w i₂).1
      rw [← hj₁, ← hj₂]
      exact hyR v w hvw j₁ j₂

theorem main_theorem :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n : Nat) (m : Fin n → Nat), (∀ v, 0 < m v) →
      let V := Fin n
      let Q := Fin 3
      let sites := Finset.univ.sum m
      let inputs := 3*sites+2
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : V → Q → Q → Nat),
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
        C.size+7*n ≤ 11*sites ∧ C.output < inputs+C.size ∧
        (∀ v j c, out v j c < inputs+C.size) ∧
        ∀ (A : (v : V) → Fin (m v) → Q → Bool)
          (R : V → V → Q → Q → Prop) (pin : (v : V) → Fin (m v) → Option Q),
          let bits := (List.ofFn (fun v : V =>
            (List.ofFn (fun i : Fin (m v) => List.ofFn (A v i))).flatten)).flatten ++ [false,true]
          let B := fun v j c => (C.wires bits).getD (out v j c) false
          let ok := fun (t : V → Nat) (L : (v : V) → Fin (t v) → Q → Bool)
            (x : (v : V) → Fin (t v) → Q) =>
              (∀ v i, L v i (x v i) = true) ∧
              ∀ v w, v ≠ w → ∀ i j, R v w (x v i) (x w j)
          (∃ x, ok m A x ∧ ∀ v i c, pin v i = some c → x v i = c) ↔
            (∀ v i c, pin v i = some c → A v i c = true) ∧
            ∃ y, ok (fun _ => 3) B y ∧ ∀ v i c, pin v i = some c → y v c = c := by
  intro n m hm
  exact main_core n m hm

end PEqualNP.Outside.L_lib_2933_aux

theorem PEqualNP.Outside.L_lib_2933 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (m : Fin n → Nat), (∀ v, 0 < m v) →
  let V := Fin n
  let Q := Fin 3
  let sites := Finset.univ.sum m
  let inputs := 3*sites+2
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : V → Q → Q → Nat),
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.size+7*n ≤ 11*sites ∧ C.output < inputs+C.size ∧
    (∀ v j c, out v j c < inputs+C.size) ∧
    ∀ (A : (v : V) → Fin (m v) → Q → Bool)
      (R : V → V → Q → Q → Prop) (pin : (v : V) → Fin (m v) → Option Q),
      let bits := (List.ofFn (fun v : V =>
        (List.ofFn (fun i : Fin (m v) => List.ofFn (A v i))).flatten)).flatten ++ [false,true]
      let B := fun v j c => (C.wires bits).getD (out v j c) false
      let ok := fun (t : V → Nat) (L : (v : V) → Fin (t v) → Q → Bool)
        (x : (v : V) → Fin (t v) → Q) =>
          (∀ v i, L v i (x v i) = true) ∧
          ∀ v w, v ≠ w → ∀ i j, R v w (x v i) (x w j)
      (∃ x, ok m A x ∧ ∀ v i c, pin v i = some c → x v i = c) ↔
        (∀ v i c, pin v i = some c → A v i c = true) ∧
        ∃ y, ok (fun _ => 3) B y ∧ ∀ v i c, pin v i = some c → y v c = c :=
  PEqualNP.Outside.L_lib_2933_aux.main_theorem
