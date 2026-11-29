import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_668.Compile

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

private def runGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl runGate w

private theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (runGate w g) := rfl

private theorem run_len (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => rw [run_cons, ih]; simp [runGate]; omega

private theorem run_keep (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons, ih (runGate w g) (by simp [runGate]; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem run_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length)
    (before : ∀ i ∈ gs[j].inputs, i < w.length + j) :
    (run gs w).getD (w.length + j) false =
      gs[j].op.eval (gs[j].inputs.map (fun i => (run gs w).getD i false)) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero] at before ⊢
      rw [run_cons, run_keep gs (runGate w g) w.length (by simp [runGate])]
      have next : (runGate w g).getD w.length false =
          g.op.eval (g.inputs.map (fun i => w.getD i false)) := by
        simp [runGate]
      rw [next]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [run_keep gs (runGate w g) i (by have := before i hi; simp [runGate]; omega)]
      exact (List.getD_append _ _ _ _ (before i hi)).symm
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [run_cons, show w.length + (j+1) = (runGate w g).length + j by simp [runGate]; omega]
      exact ih (runGate w g) j (by simp at hj; omega) (by
        intro i hi
        have h := before i (by simpa only [List.getElem_cons_succ] using hi)
        simp [runGate]; omega)

noncomputable def layout {V : Type*} [Fintype V] (level : V → ℕ) :
    {e : V ≃ Fin (Fintype.card V) // ∀ x y, level x < level y → (e x).val < (e y).val} := by
  classical
  let d := Fintype.card V
  let slot := Fintype.equivFin V
  let key (v : V) := level v * d + (slot v).val
  have smaller {a b : V} (lt : level a < level b) : key a < key b := by
    have h₁ : key a < (level a + 1) * d := by
      dsimp only [key]
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left (slot a).isLt _
    have h₂ : (level a + 1) * d ≤ level b * d := Nat.mul_le_mul_right _ lt
    exact h₁.trans_le (h₂.trans (Nat.le_add_right _ _))
  have inj : Function.Injective key := by
    intro a b equal
    have levels : level a = level b := by
      rcases lt_trichotomy (level a) (level b) with h | h | h
      · exact False.elim ((ne_of_lt (smaller h)) equal)
      · exact h
      · exact False.elim ((ne_of_gt (smaller h)) equal)
    apply slot.injective
    apply Fin.ext
    dsimp only [key] at equal
    rw [levels] at equal
    exact Nat.add_left_cancel equal
  let s := (Finset.univ : Finset V).map ⟨key, inj⟩
  let toS : V ≃ s := Equiv.ofBijective
    (fun v => ⟨key v, Finset.mem_map.2 ⟨v, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ eq => inj (congrArg Subtype.val eq), fun v => by
      obtain ⟨u, _, hu⟩ := Finset.mem_map.1 v.property
      exact ⟨u, Subtype.ext hu⟩⟩
  let sorted : Fin d ≃o s := s.orderIsoOfFin (by simp [s, d])
  let e := toS.trans sorted.symm.toEquiv
  refine ⟨e, fun a b h => ?_⟩
  change e a < e b
  apply sorted.lt_iff_lt.mp
  change sorted (sorted.symm (toS a)) < sorted (sorted.symm (toS b))
  rw [sorted.apply_symm_apply, sorted.apply_symm_apply]
  change key a < key b
  exact smaller h

variable {M : ℕ} {V : Type*} [Fintype V]

def address (e : V ≃ Fin (Fintype.card V)) : Fin M ⊕ V → ℕ :=
  Sum.elim Fin.val (fun v => M + (e v).val)

def gates (e : V ≃ Fin (Fintype.card V)) (op : V → GateOp)
    (src : V → List (Fin M ⊕ V)) : List Gate :=
  List.ofFn (fun j => ⟨op (e.symm j), (src (e.symm j)).map (address e)⟩)

def net (e : V ≃ Fin (Fintype.card V)) (op : V → GateOp)
    (src : V → List (Fin M ⊕ V)) (out : V) : Circuit := ⟨gates e op src, M + (e out).val⟩

@[simp] theorem size (e : V ≃ Fin (Fintype.card V)) (op : V → GateOp)
    (src : V → List (Fin M ⊕ V)) (out : V) : (net e op src out).size = Fintype.card V := by
  simp [net, Circuit.size, gates]

theorem output_lt (e : V ≃ Fin (Fintype.card V)) (op : V → GateOp)
    (src : V → List (Fin M ⊕ V)) (out : V) : (net e op src out).output < M + (net e op src out).size := by
  simp [net, gates, Circuit.size]

private theorem gate_eq (e : V ≃ Fin (Fintype.card V)) (op : V → GateOp)
    (src : V → List (Fin M ⊕ V)) (j : Fin (Fintype.card V)) (hj : j.val < (gates e op src).length) :
    (gates e op src)[j.val] = ⟨op (e.symm j), (src (e.symm j)).map (address e)⟩ := by
  simp [gates]

private theorem address_lt (e : V ≃ Fin (Fintype.card V)) (src : V → List (Fin M ⊕ V))
    (earlier : ∀ a b, Sum.inr a ∈ src b → (e a).val < (e b).val)
    (v : V) (i : ℕ) (hi : i ∈ (src v).map (address e)) : i < M + (e v).val := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
  cases x with
  | inl j => exact j.isLt.trans_le (Nat.le_add_right _ _)
  | inr p => exact Nat.add_lt_add_left (earlier p v hx) _

theorem readsBack (e : V ≃ Fin (Fintype.card V)) (op : V → GateOp)
    (src : V → List (Fin M ⊕ V)) (out : V)
    (earlier : ∀ a b, Sum.inr a ∈ src b → (e a).val < (e b).val) : ReadsBack M (net e op src out) := by
  intro j hj i hi
  change j < (gates e op src).length at hj
  let v := e.symm ⟨j, by simpa [gates] using hj⟩
  have h : (e v).val = j := by simp [v]
  change i ∈ ((gates e op src).getD j _).inputs at hi
  rw [List.getD_eq_getElem _ _ hj, gate_eq e op src ⟨j, by simpa [gates] using hj⟩ hj] at hi
  rw [← h]
  exact address_lt e src earlier v i hi

theorem realizes (e : V ≃ Fin (Fintype.card V)) (op : V → GateOp)
    (src : V → List (Fin M ⊕ V)) (out : V)
    (earlier : ∀ a b, Sum.inr a ∈ src b → (e a).val < (e b).val)
    (w : List Bool) (hw : w.length = M) (model : V → Bool)
    (rule : ∀ v, model v = (op v).eval ((src v).map (Sum.elim (fun i : Fin M => w.getD i.val false) model)))
    (v : V) : ((net e op src out).wires w).getD (M + (e v).val) false = model v := by
  let gs := gates e op src
  have inductionStep (t : ℕ) : ∀ v : V, (e v).val = t →
      (run gs w).getD (M + (e v).val) false = model v := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro v hv
      have hj : (e v).val < gs.length := by simp [gs, gates]
      have g : gs[(e v).val] = ⟨op v, (src v).map (address e)⟩ := by
        simpa only [Equiv.symm_apply_apply] using gate_eq e op src (e v) hj
      have before : ∀ i ∈ gs[(e v).val].inputs, i < w.length + (e v).val := by
        intro i hi
        rw [g] at hi
        rw [hw]
        exact address_lt e src earlier v i hi
      rw [← hw, run_gate gs w _ hj before, g, rule v]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro p hp
      cases p with
      | inl i => exact run_keep gs w i.val (by rw [hw]; exact i.isLt)
      | inr p =>
        have lt : (e p).val < t := hv ▸ earlier p v hp
        exact ih _ lt p rfl
  exact inductionStep _ v rfl

end PEqualNP.Outside.L_pcx_668.Compile

namespace PEqualNP.Outside.L_pcx_668.Counts

open Finset
open scoped BigOperators

abbrev Choice (n k : ℕ) := {s : Finset (Fin n) // s.card ≤ k}
abbrev Prefix (n k : ℕ) := Σ t : Fin (n+1), {s : Choice n k // ∀ v ∈ s.val, v.val < t.val}

def budget (n : ℕ) : ℕ :=
  let k := n/3
  (∑ i ∈ range (k-1), n.choose (i+1)) +
    (if n % 3 = 0 then (n-1).choose (k-1)
     else if n % 3 = 1 then (n-1).choose k else n.choose k)

theorem choice_card (n k : ℕ) : Fintype.card (Choice n k) = ∑ i ∈ range (k+1), n.choose i := by
  rw [Fintype.card_subtype]
  let all : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset
  have eq : all = univ := by ext s; simp [all]
  have grouped := sum_card_fiberwise_eq_card_filter all (range (k+1)) Finset.card
  simp only [mem_range, Nat.lt_succ_iff] at grouped
  rw [← eq, ← grouped]
  refine sum_congr rfl fun j hj => ?_
  change (filter (fun s => s.card = j) all).card = n.choose j
  simp only [all, ← powersetCard_eq_filter, card_powersetCard, card_univ, Fintype.card_fin]

private def mark {n k : ℕ} (p : Prefix n k) : Choice (n+1) (k+1) :=
  ⟨insert p.1 (p.2.val.val.map Fin.castSuccEmb), by
    exact (card_insert_le _ _).trans (by simpa using Nat.succ_le_succ p.2.val.property)⟩

private theorem mark_max {n k : ℕ} (p : Prefix n k) (v : Fin (n+1))
    (hv : v ∈ (mark p).val) : v.val ≤ p.1.val := by
  change v ∈ insert p.1 (p.2.val.val.map Fin.castSuccEmb) at hv
  rcases mem_insert.1 hv with rfl | hm
  · rfl
  · obtain ⟨u, hu, rfl⟩ := mem_map.1 hm
    exact (p.2.property u hu).le

private theorem mark_injective {n k : ℕ} : Function.Injective (@mark n k) := by
  intro p q hpq
  have hset := congrArg Subtype.val hpq
  have hp : p.1 ∈ (mark q).val := hset ▸ mem_insert_self _ _
  have hq : q.1 ∈ (mark p).val := hset.symm ▸ mem_insert_self _ _
  have levels : p.1 = q.1 := Fin.ext (le_antisymm (mark_max q _ hp) (mark_max p _ hq))
  rcases p with ⟨i,p⟩
  rcases q with ⟨j,q⟩
  dsimp only at levels
  subst j
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  apply map_injective Fin.castSuccEmb
  have absent (u : {s : Choice n k // ∀ v ∈ s.val, v.val < i.val}) :
      i ∉ u.val.val.map Fin.castSuccEmb := by
    intro h
    obtain ⟨v, hv, vi⟩ := mem_map.1 h
    have lower := u.property v hv
    have same : v.val = i.val := congrArg Fin.val vi
    omega
  have erase := congrArg (fun f : Finset (Fin (n+1)) => f.erase i) hset
  change (insert i (p.val.val.map Fin.castSuccEmb)).erase i =
    (insert i (q.val.val.map Fin.castSuccEmb)).erase i at erase
  simpa only [erase_insert (absent p), erase_insert (absent q)] using erase

theorem prefix_le (n k : ℕ) : Fintype.card (Prefix n k) ≤ Fintype.card (Choice (n+1) (k+1)) :=
  Fintype.card_le_of_injective mark mark_injective

private theorem ratio (n k : ℕ) (hk : k ≤ n) (hnt : n < 3*(k+1)) :
    n.choose (k+1) ≤ 3 * n.choose k := by
  apply Nat.le_of_mul_le_mul_right (c := k+1) ?_ (by omega)
  rw [Nat.choose_succ_right_eq]
  calc
    n.choose k * (n-k) ≤ n.choose k * (3*(k+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = (3*n.choose k)*(k+1) := by ring

theorem prefix_small (n k : ℕ) (hk : k ≤ n) (hnt : n < 3*(k+1)) :
    Fintype.card (Prefix n k) ≤ 5 * Fintype.card (Choice n k) := by
  refine (prefix_le n k).trans ?_
  rw [choice_card, choice_card, sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, sum_add_distrib]
  have shift : (∑ i ∈ range (k+1), n.choose i.succ) + 1 =
      (∑ i ∈ range (k+1), n.choose i) + n.choose (k+1) := by
    rw [← show (∑ i ∈ range (k+1+1), n.choose i) =
      (∑ i ∈ range (k+1), n.choose i.succ) + 1 from by
        rw [sum_range_succ', Nat.choose_zero_right], sum_range_succ]
  have ht : n.choose k ≤ ∑ i ∈ range (k+1), n.choose i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_self k))
  have step := ratio n k hk hnt
  omega

private theorem choose_factor {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n) :
    n.choose k * k = (n-1).choose (k-1) * n := by
  have h := Nat.choose_succ_right_eq (n-1) (k-1)
  rw [show k-1+1=k by omega, show n-1-(k-1)=n-k by omega] at h
  have pascal := Nat.choose_succ_succ (n-1) (k-1)
  rw [show (n-1).succ=n by omega, show (k-1).succ=k by omega] at pascal
  calc
    n.choose k * k = ((n-1).choose (k-1) + (n-1).choose k) * k := by rw [pascal]
    _ = (n-1).choose (k-1) * k + (n-1).choose k * k := Nat.add_mul _ _ _
    _ = (n-1).choose (k-1) * (k+(n-k)) := by rw [h, Nat.mul_add]
    _ = _ := by rw [show k+(n-k)=n by omega]

theorem choice_budget (n : ℕ) (hn : 6 ≤ n) :
    Fintype.card (Choice n (n/3)) ≤ 3*(budget n+1) := by
  let k := n/3
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkn : k ≤ n := by dsimp [k]; omega
  have tri : 3*k ≤ n := by dsimp [k]; omega
  have top : n.choose k ≤ 3*(if n%3=0 then (n-1).choose (k-1)
      else if n%3=1 then (n-1).choose k else n.choose k) := by
    split_ifs with h₀ h₁
    · have h := choose_factor (by omega : 0 < n) (by omega : 0 < k) hkn
      have three : n = 3*k := by dsimp [k]; omega
      apply Nat.le_of_mul_le_mul_right (c := k) ?_ (by omega)
      rw [h]
      exact le_of_eq (by
        calc
          (n-1).choose (k-1)*n = (n-1).choose (k-1)*(3*k) :=
            congrArg (fun z => (n-1).choose (k-1)*z) three
          _ = _ := by ring)
    · have h := Nat.choose_mul_succ_eq (n-1) k
      rw [show n-1+1=n by omega] at h
      apply Nat.le_of_mul_le_mul_right (c := n) ?_ (by omega)
      rw [Nat.mul_assoc, h]
      calc
        n.choose k * n ≤ n.choose k * (3*(n-k)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    · omega
  rw [choice_card]
  change (∑ i ∈ range (k+1), n.choose i) ≤ 3*((∑ i ∈ range (k-1), n.choose (i+1)) + _ + 1)
  have layers : (∑ i ∈ range (k+1), n.choose i) =
      (∑ i ∈ range (k-1), n.choose (i+1)) + 1 + n.choose k := by
    rw [sum_range_succ]
    have inner := sum_range_succ' (fun i => n.choose i) (k-1)
    rw [show k-1+1=k by omega, Nat.choose_zero_right] at inner
    rw [inner]
  rw [layers]
  change _ ≤ 3*((∑ i ∈ range (k-1), n.choose (i+1)) +
    (if n%3=0 then (n-1).choose (k-1) else if n%3=1 then (n-1).choose k else n.choose k) + 1)
  omega

end PEqualNP.Outside.L_pcx_668.Counts

namespace PEqualNP.Outside.L_pcx_668.Program

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_pcx_668.Counts
open Finset

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Pin (n : ℕ) := Fin n × Bool
abbrev ECount (n : ℕ) := Fintype.card (Edge n)
abbrev DCount (n k : ℕ) := Fintype.card (Choice n k)
abbrev FInput (n : ℕ) := Fin (ECount n + 2)
abbrev Node (n k : ℕ) :=
  (Prefix n k × Fin 4 × Pin n × Pin n) ⊕
    ((Choice n k × Fin (n+ECount n+1)) ⊕ ((Fin (k+1) × Fin (DCount n k+1)) ⊕ Unit))
abbrev Ref (n k : ℕ) := FInput n ⊕ Node n k

abbrev matrix {n k : ℕ} (p : Prefix n k) (r : Fin 4) (a b : Pin n) : Node n k := .inl (p,r,a,b)
abbrev fail {n k : ℕ} (s : Choice n k) (j : Fin (n+ECount n+1)) : Node n k := .inr (.inl (s,j))
abbrev reject {n k : ℕ} (j : Fin (k+1)) (i : Fin (DCount n k+1)) : Node n k := .inr (.inr (.inl (j,i)))
abbrev accept (n k : ℕ) : Node n k := .inr (.inr (.inr ()))

def numeral (n : ℕ) (bit : Bool) : FInput n :=
  if bit then ⟨ECount n + 1, by omega⟩ else ⟨ECount n, by omega⟩

def edgePin {n : ℕ} (port : Edge n ≃ Fin (ECount n)) (a b : Fin n) : FInput n :=
  if h : a < b then (port ⟨(a,b),h⟩).castAdd 2
  else if h : b < a then (port ⟨(b,a),h⟩).castAdd 2 else numeral n false

def initialPin {n : ℕ} (port : Edge n ≃ Fin (ECount n)) (a b : Pin n) : FInput n :=
  if a=b then numeral n true else if a.2=b.2 then numeral n false else edgePin port a.1 b.1

def newest {n k : ℕ} (p : Prefix n k) (h : 0 < p.1.val) : Fin n :=
  ⟨p.1.val-1, by have := p.1.isLt; omega⟩

def parent {n k : ℕ} (p : Prefix n k) (h : 0 < p.1.val) : Prefix n k :=
  ⟨⟨p.1.val-1, by have := p.1.isLt; omega⟩,
    ⟨⟨p.2.val.val.erase (newest p h), (card_erase_le).trans p.2.val.property⟩, by
      intro v hv
      obtain ⟨neq, member⟩ := mem_erase.1 hv
      have before := p.2.property v member
      have diff : v.val ≠ p.1.val-1 := fun eq => neq (Fin.ext eq)
      change v.val < p.1.val-1
      omega⟩⟩

def final {n k : ℕ} (s : Choice n k) : Prefix n k := ⟨Fin.last n, ⟨s, fun v _ => v.isLt⟩⟩

def treeStep {n k : ℕ} (port : Edge n ≃ Fin (ECount n))
    (p : Prefix n k) (r : Fin 4) (a b : Pin n) : GateOp × List (Ref n k) :=
  if hp : 0 < p.1.val then
    let u := newest p hp
    let prev (s t : Pin n) : Ref n k := .inr (matrix (parent p hp) 3 s t)
    if u ∈ p.2.val.val then (.or, [prev a b, prev a b])
    else if r=0 then (.and, [prev a (u,false), prev (u,false) b])
    else if r=1 then (.or, [prev a b, .inr (matrix p 0 a b)])
    else if r=2 then (.and, [.inr (matrix p 1 a (u,true)), .inr (matrix p 1 (u,true) b)])
    else (.or, [.inr (matrix p 1 a b), .inr (matrix p 2 a b)])
  else (.or, [.inl (initialPin port a b), .inl (initialPin port a b)])

def badWire {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) (s : Choice n k)
    (i : Fin (n+ECount n)) : Ref n k :=
  if hv : i.val < n then
    let v : Fin n := ⟨i.val, hv⟩
    if v ∈ s.val then .inl (numeral n false) else .inr (matrix (final s) 3 (v,false) (v,true))
  else
    let w : Fin (ECount n) := ⟨i.val-n, by have := i.isLt; omega⟩
    let e := port.symm w
    if e.val.1 ∈ s.val ∧ e.val.2 ∈ s.val then .inl (w.castAdd 2) else .inl (numeral n false)

noncomputable def choiceOrder (n k : ℕ) : Choice n k ≃ Fin (DCount n k) := Fintype.equivFin _

noncomputable def gate {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) : Node n k → GateOp × List (Ref n k)
  | .inl (p,r,a,b) => treeStep port p r a b
  | .inr (.inl (s,j)) => (.or, Fin.cases [.inl (numeral n false)]
      (fun i => [.inr (fail s i.castSucc), badWire port s i]) j)
  | .inr (.inr (.inl (j,i))) => (.and, Fin.cases [.inl (numeral n true)] (fun p =>
      let s := (choiceOrder n k).symm p
      [.inr (reject j p.castSucc), if s.val.card ≤ j.val then .inr (fail s (Fin.last _)) else .inl (numeral n true)]) i)
  | .inr (.inr (.inr _)) => (.not, [.inr (reject (Fin.last k) (Fin.last _))])

def level {n k : ℕ} : Node n k → ℕ
  | .inl (p,r,_,_) => 4*p.1.val+r.val
  | .inr (.inl (_,j)) => 4*(n+1)+j.val
  | .inr (.inr (.inl (_,j))) => 4*(n+1)+(n+ECount n+1)+j.val
  | .inr (.inr (.inr _)) => 4*(n+1)+(n+ECount n+1)+(DCount n k+1)

private theorem parent_lt {n k : ℕ} (p : Prefix n k) (h : 0 < p.1.val) (r : Fin 4) :
    4*(parent p h).1.val+3 < 4*p.1.val+r.val := by
  change 4*(p.1.val-1)+3 < _
  omega

private theorem earlier_matrix {n k : ℕ} (port : Edge n ≃ Fin (ECount n))
    (p : Prefix n k) (r : Fin 4) (x y : Pin n) (a : Node n k)
    (h : Sum.inr a ∈ (treeStep port p r x y).2) : level a < level (matrix p r x y) := by
  unfold treeStep at h
  split at h
  · rename_i hd
    dsimp only at h
    split at h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, Sum.inr.injEq] at h
      rcases h with h | h <;> subst a <;> exact parent_lt p hd r
    · split at h
      · simp only [List.mem_cons, List.mem_nil_iff, or_false, Sum.inr.injEq] at h
        rcases h with h | h <;> subst a <;> exact parent_lt p hd r
      · split at h
        · rename_i h0 h1
          simp only [List.mem_cons, List.mem_nil_iff, or_false, Sum.inr.injEq] at h
          rcases h with h | h
          · subst a; exact parent_lt p hd r
          · subst a; subst r; simp [level]
        · split at h
          · rename_i h0 h1 h2
            simp only [List.mem_cons, List.mem_nil_iff, or_false, Sum.inr.injEq] at h
            rcases h with h | h <;> subst a <;> subst r <;> simp [level]
          · rename_i h0 h1 h2
            have hr : r.val = 3 := by
              have l : r.val < 4 := r.isLt
              have e₀ : r.val ≠ 0 := fun e => h0 (Fin.ext e)
              have e₁ : r.val ≠ 1 := fun e => h1 (Fin.ext e)
              have e₂ : r.val ≠ 2 := fun e => h2 (Fin.ext e)
              omega
            simp only [List.mem_cons, List.mem_nil_iff, or_false, Sum.inr.injEq] at h
            rcases h with h | h <;> subst a <;> simp [level, hr]
  · simp at h

theorem earlier {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) (a b : Node n k)
    (h : Sum.inr a ∈ (gate port b).2) : level a < level b := by
  rcases b with ⟨p,r,x,y⟩ | (⟨s,j⟩ | (⟨b,i⟩ | z))
  · exact earlier_matrix port p r x y a h
  · refine Fin.cases ?_ (fun j => ?_) j h
    · simp [gate]
    · intro h
      simp only [gate, Fin.cases_succ, List.mem_cons, List.mem_nil_iff, or_false, Sum.inr.injEq] at h
      rcases h with h | h
      · subst a; simp [level]
      · unfold badWire at h
        split at h
        · dsimp only at h
          split at h
          · simp at h
          · injection h with eq
            subst a
            simp [level, final]
            omega
        · dsimp only at h
          split at h <;> simp at h
  · refine Fin.cases ?_ (fun i => ?_) i h
    · simp [gate]
    · intro h
      simp only [gate, Fin.cases_succ, List.mem_cons, List.mem_nil_iff, or_false, Sum.inr.injEq] at h
      rcases h with h | h
      · subst a; simp [level]
      · split at h
        · injection h with eq
          subst a
          simp [level]
          omega
        · simp at h
  · simp only [gate, List.mem_singleton, Sum.inr.injEq] at h
    subst a
    simp [level]

theorem node_card (n k : ℕ) : Fintype.card (Node n k) =
    Fintype.card (Prefix n k) * (4*((n*2)*(n*2))) +
      (DCount n k * (n+ECount n+1) + ((k+1)*(DCount n k+1)+1)) := by
  simp [Node, Pin, Fintype.card_sum, Fintype.card_prod]

end PEqualNP.Outside.L_pcx_668.Program

namespace PEqualNP.Outside.L_pcx_668.Semantics
namespace ParityGraph

variable {α : Type*} {E0 E1 : α → α → Prop}

def edge (E0 E1 : α → α → Prop) (x y : α × Bool) : Prop :=
  (E0 x.1 y.1 ∧ x.2 = y.2) ∨ (E1 x.1 y.1 ∧ x.2 ≠ y.2)

def reach (E0 E1 : α → α → Prop) : (α × Bool) → (α × Bool) → Prop :=
  Relation.ReflTransGen (edge E0 E1)

def Sat (E0 E1 : α → α → Prop) (f : α → Bool) : Prop :=
  (∀ u v, E0 u v → f u = f v) ∧ (∀ u v, E1 u v → f u ≠ f v)

def Consistent (E0 E1 : α → α → Prop) : Prop :=
  ∀ v, ¬ reach E0 E1 (v,false) (v,true)

private theorem bne_false (a b : Bool) : (a != b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem bne_true (a b : Bool) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem change_both (a b : Bool) : ((!a) ≠ (!b)) ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem different_from_opp (i : Bool) : i ≠ !i := by
  cases i <;> decide

private theorem bne_commute (a b i j : Bool) :
    ((a != i) = (b != j)) ↔ (a != b) = (i != j) := by
  cases a <;> cases b <;> cases i <;> cases j <;> decide

theorem edge_symm (sym0 : Std.Symm E0) (sym1 : Std.Symm E1) :
    Std.Symm (edge E0 E1) := by
  constructor
  intro x y h
  rcases h with ⟨he,hs⟩ | ⟨he,hs⟩
  · exact Or.inl ⟨sym0.symm _ _ he,hs.symm⟩
  · exact Or.inr ⟨sym1.symm _ _ he,Ne.symm hs⟩

theorem reach_symm (sym0 : Std.Symm E0) (sym1 : Std.Symm E1) :
    Std.Symm (reach E0 E1) := by
  constructor
  intro x y h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.head ((edge_symm sym0 sym1).symm _ _ e) ih

theorem edge_flip {x y : α × Bool} (h : edge E0 E1 x y) :
    edge E0 E1 (x.1,!x.2) (y.1,!y.2) := by
  rcases h with ⟨he,hs⟩ | ⟨he,hs⟩
  · exact Or.inl ⟨he,congrArg Bool.not hs⟩
  · exact Or.inr ⟨he,(change_both _ _).2 hs⟩

theorem reach_flip {x y : α × Bool} (h : reach E0 E1 x y) :
    reach E0 E1 (x.1,!x.2) (y.1,!y.2) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.tail ih (edge_flip e)

theorem sat_reach {f : α → Bool} (hf : Sat E0 E1 f) {x y : α × Bool}
    (h : reach E0 E1 x y) : (f x.1 != f y.1) = (x.2 != y.2) := by
  apply (bne_commute _ _ _ _).1
  induction h with
  | refl => rfl
  | @tail z w _ step ih =>
    apply ih.trans
    apply (bne_commute _ _ _ _).2
    rcases step with ⟨h0,sign⟩ | ⟨h1,sign⟩
    · exact ((bne_false _ _).2 (hf.1 _ _ h0)).trans ((bne_false _ _).2 sign).symm
    · exact ((bne_true _ _).2 (hf.2 _ _ h1)).trans ((bne_true _ _).2 sign).symm

def component (E0 E1 : α → α → Prop) (u : α) : Set α :=
  {v | ∃ b, reach E0 E1 (u,false) (v,b)}

private theorem comp_refl (u : α) : u ∈ component E0 E1 u :=
  ⟨false,Relation.ReflTransGen.refl⟩

private theorem comp_of_reach {u v : α} {i j : Bool}
    (h : reach E0 E1 (u,i) (v,j)) : v ∈ component E0 E1 u := by
  cases i
  · exact ⟨j,h⟩
  · exact ⟨!j,reach_flip h⟩

private theorem comp_symm (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    {u v : α} (h : v ∈ component E0 E1 u) : u ∈ component E0 E1 v := by
  obtain ⟨j,hj⟩ := h
  exact comp_of_reach ((reach_symm sym0 sym1).symm _ _ hj)

private theorem comp_trans {u v w : α} (hu : v ∈ component E0 E1 u)
    (hv : w ∈ component E0 E1 v) : w ∈ component E0 E1 u := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  cases i
  · exact ⟨j,Relation.ReflTransGen.trans hi hj⟩
  · exact ⟨!j,Relation.ReflTransGen.trans hi (reach_flip hj)⟩

private theorem comp_eq (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    {u v : α} (h : v ∈ component E0 E1 u) : component E0 E1 u = component E0 E1 v :=
  Set.ext fun _ => ⟨comp_trans (comp_symm sym0 sym1 h),comp_trans h⟩

private noncomputable def choosePoint (s : Set α) (hs : s.Nonempty) : α :=
  Classical.choose hs

private theorem choosePoint_eq {s t : Set α} (hs : s.Nonempty) (ht : t.Nonempty)
    (e : s = t) : choosePoint s hs = choosePoint t ht := by
  subst t
  rfl

private noncomputable def root (E0 E1 : α → α → Prop) (u : α) : α :=
  choosePoint (component E0 E1 u) ⟨u,comp_refl u⟩

private theorem root_mem (u : α) : root E0 E1 u ∈ component E0 E1 u :=
  Classical.choose_spec (show (component E0 E1 u).Nonempty from ⟨u,comp_refl u⟩)

private theorem root_eq (sym0 : Std.Symm E0) (sym1 : Std.Symm E1) {u v : α}
    (h : v ∈ component E0 E1 u) : root E0 E1 u = root E0 E1 v :=
  choosePoint_eq _ _ (comp_eq sym0 sym1 h)

private noncomputable def labeling (E0 E1 : α → α → Prop) (u : α) : Bool := by
  classical
  exact decide (reach E0 E1 (root E0 E1 u,false) (u,true))

private theorem sign_unique (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    (consistent : Consistent E0 E1) {r u : α} {i j : Bool}
    (hi : reach E0 E1 (r,false) (u,i)) (hj : reach E0 E1 (r,false) (u,j)) : i = j := by
  cases i <;> cases j
  · rfl
  · exact (consistent u (Relation.ReflTransGen.trans ((reach_symm sym0 sym1).symm _ _ hi) hj)).elim
  · exact (consistent u (Relation.ReflTransGen.trans ((reach_symm sym0 sym1).symm _ _ hj) hi)).elim
  · rfl

private theorem label_eq (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    (consistent : Consistent E0 E1) {u : α} {i : Bool}
    (hi : reach E0 E1 (root E0 E1 u,false) (u,i)) : labeling E0 E1 u = i := by
  classical
  unfold labeling
  cases i
  · have hn : ¬ reach E0 E1 (root E0 E1 u,false) (u,true) :=
      fun ht => Bool.false_ne_true (sign_unique sym0 sym1 consistent hi ht)
    simp [hn]
  · simp [hi]

private theorem root_reaches_label (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    (consistent : Consistent E0 E1) (u : α) :
    reach E0 E1 (root E0 E1 u,false) (u,labeling E0 E1 u) := by
  obtain ⟨i,hi⟩ := comp_symm sym0 sym1 (root_mem (E0 := E0) (E1 := E1) u)
  rw [label_eq sym0 sym1 consistent hi]
  exact hi

private theorem label_follows (sym0 : Std.Symm E0) (sym1 : Std.Symm E1)
    (consistent : Consistent E0 E1) {u v : α} {i j : Bool}
    (h : reach E0 E1 (u,i) (v,j)) (hui : labeling E0 E1 u = i) :
    labeling E0 E1 v = j := by
  have hr := root_reaches_label sym0 sym1 consistent u
  rw [hui,root_eq sym0 sym1 (comp_of_reach h)] at hr
  exact label_eq sym0 sym1 consistent (Relation.ReflTransGen.trans hr h)

theorem sat_iff (sym0 : Std.Symm E0) (sym1 : Std.Symm E1) :
    (∃ f, Sat E0 E1 f) ↔ Consistent E0 E1 := by
  constructor
  · rintro ⟨f,hf⟩ v hv
    have impossible := sat_reach hf hv
    simp at impossible
  · intro consistent
    refine ⟨labeling E0 E1, ?_, ?_⟩
    · intro u v h
      exact (label_follows sym0 sym1 consistent (Relation.ReflTransGen.single (Or.inl ⟨h,rfl⟩)) rfl).symm
    · intro u v hc
      let i := labeling E0 E1 u
      have step : edge E0 E1 (u,i) (v,!i) := Or.inr ⟨hc,different_from_opp i⟩
      rw [label_follows sym0 sym1 consistent (Relation.ReflTransGen.single step) rfl]
      exact different_from_opp i


end ParityGraph
end PEqualNP.Outside.L_pcx_668.Semantics

namespace PEqualNP.Outside.L_pcx_668.Semantics

open Finset

inductive Reach {V : Type*} (R : V → V → Prop) (A : Finset V) : V → V → Prop where
  | refl (x : V) : Reach R A x x
  | edge {x y : V} : R x y → Reach R A x y
  | concat {x y z : V} : y ∈ A → Reach R A x y → Reach R A y z → Reach R A x z

theorem Reach.mono {V : Type*} {R : V → V → Prop} {A B : Finset V} {x y : V}
    (h : Reach R A x y) (le : A ⊆ B) : Reach R B x y := by
  induction h with
  | refl x => exact .refl x
  | edge e => exact .edge e
  | concat hy _ _ left right => exact .concat (le hy) left right

theorem reach_empty {V : Type*} {R : V → V → Prop} {x y : V} :
    Reach R ∅ x y ↔ x = y ∨ R x y := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | edge e => exact Or.inr e
    | concat hy => exact (notMem_empty _ hy).elim
  · rintro (rfl | e)
    · exact .refl x
    · exact .edge e

theorem reach_insert {V : Type*} [DecidableEq V] {R : V → V → Prop}
    {A : Finset V} {x y p : V} : Reach R (insert p A) x y ↔
      Reach R A x y ∨ (Reach R A x p ∧ Reach R A p y) := by
  constructor
  · intro h
    induction h with
    | refl x => exact Or.inl (.refl x)
    | edge e => exact Or.inl (.edge e)
    | @concat x z y hz _ _ left right =>
      rcases mem_insert.mp hz with rfl | old
      · exact Or.inr ⟨left.elim id And.left, right.elim id And.right⟩
      · rcases left with l | ⟨lp,pl⟩
        · rcases right with r | ⟨rp,pr⟩
          · exact Or.inl (.concat old l r)
          · exact Or.inr ⟨.concat old l rp,pr⟩
        · rcases right with r | ⟨_,pr⟩
          · exact Or.inr ⟨lp,.concat old pl r⟩
          · exact Or.inr ⟨lp,pr⟩
  · have add : A ⊆ insert p A := fun _ => mem_insert_of_mem
    rintro (h | ⟨l,r⟩)
    · exact h.mono add
    · exact .concat (mem_insert_self _ _) (l.mono add) (r.mono add)

theorem reach_step {V : Type*} [DecidableEq V] {R : V → V → Prop}
    {A : Finset V} {p : V} (f : V → V → Bool)
    (spec : ∀ x y, f x y = true ↔ Reach R A x y) (x y : V) :
    (f x y || (f x p && f p y)) = true ↔ Reach R (insert p A) x y := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, spec, reach_insert]

private theorem Reach.to_restricted {V : Type*} {R : V → V → Prop} {A : Finset V}
    {x y : V} (h : Reach R A x y) (hx : x ∈ A) (hy : y ∈ A) :
    Relation.ReflTransGen (fun a b => R a b ∧ a ∈ A ∧ b ∈ A) x y := by
  induction h with
  | refl => exact .refl
  | edge e => exact .single ⟨e,hx,hy⟩
  | concat hz _ _ left right => exact (left hx hz).trans (right hz hy)

private theorem of_restricted {V : Type*} {R : V → V → Prop} {A : Finset V} {x y : V}
    (h : Relation.ReflTransGen (fun a b => R a b ∧ a ∈ A ∧ b ∈ A) x y) :
    Reach R A x y := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact .concat e.2.1 ih (.edge e.1)

private theorem map_reach {V : Type*} {R T : V → V → Prop} {x y : V}
    (map : ∀ a b, R a b → T a b) (h : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen T x y := by
  induction h with
  | refl => exact .refl
  | tail _ next ih => exact ih.tail (map _ _ next)

variable {n : ℕ}

def Lift (G : SimpleGraph (Fin n)) (a b : Fin n × Bool) : Prop :=
  G.Adj a.1 b.1 ∧ a.2 ≠ b.2

def liveCopies (S : Finset (Fin n)) : Finset (Fin n × Bool) :=
  univ.filter (fun a => a.1 ∉ S)

@[simp] theorem mem_liveCopies {S : Finset (Fin n)} {a : Fin n × Bool} :
    a ∈ liveCopies S ↔ a.1 ∉ S := by simp [liveCopies]

def GoodDelete (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) ∧
  ∀ u ∉ S, ¬ Reach (Lift G) (liveCopies S) (u,false) (u,true)

def Proper (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

def colorClass (c : Fin n → Fin 3) (i : Fin 3) : Finset (Fin n) :=
  univ.filter (fun u => c u = i)

@[simp] theorem mem_colorClass {c : Fin n → Fin 3} {i : Fin 3} {u : Fin n} :
    u ∈ colorClass c i ↔ c u = i := by simp [colorClass]

private def Remain (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u v : Fin n) : Prop :=
  G.Adj u v ∧ u ∉ S ∧ v ∉ S

private def Zero (_ _ : Fin n) : Prop := False

private theorem restricted_lift (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (a b : Fin n × Bool) : (Lift G a b ∧ a ∈ liveCopies S ∧ b ∈ liveCopies S) ↔
      ParityGraph.edge Zero (Remain G S) a b := by
  simp only [Lift,mem_liveCopies,ParityGraph.edge,Zero,false_and,false_or,Remain]
  tauto

private theorem live_iff (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    {a b : Fin n × Bool} (ha : a.1 ∉ S) (hb : b.1 ∉ S) :
    Reach (Lift G) (liveCopies S) a b ↔ ParityGraph.reach Zero (Remain G S) a b := by
  constructor
  · intro h
    exact map_reach (fun x y => (restricted_lift G S x y).mp)
      (h.to_restricted (mem_liveCopies.mpr ha) (mem_liveCopies.mpr hb))
  · intro h
    exact of_restricted (map_reach (fun x y => (restricted_lift G S x y).mpr) h)

private theorem unmarked_iff_labels (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∀ u ∉ S, ¬ Reach (Lift G) (liveCopies S) (u,false) (u,true)) ↔
      ∃ c : Fin n → Bool, ∀ u v, Remain G S u v → c u ≠ c v := by
  have zeroSym : Std.Symm (@Zero n) := ⟨fun _ _ h => h.elim⟩
  have remainsSym : Std.Symm (Remain G S) := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  have consistent : (∀ u ∉ S, ¬ Reach (Lift G) (liveCopies S) (u,false) (u,true)) ↔
      ParityGraph.Consistent Zero (Remain G S) := by
    constructor
    · intro af u path
      by_cases hu : u ∈ S
      · rcases path.cases_head with eq | ⟨p,first,_⟩
        · exact Bool.false_ne_true (congrArg Prod.snd eq)
        · exact (restricted_lift G S _ _).mpr first |>.2.1 |> mem_liveCopies.mp |>.elim hu
      · exact af u hu ((live_iff G S (a := (u,false)) (b := (u,true)) hu hu).mpr path)
    · intro h u hu path
      exact h u ((live_iff G S (a := (u,false)) (b := (u,true)) hu hu).mp path)
  rw [consistent, ← ParityGraph.sat_iff zeroSym remainsSym]
  exact exists_congr (fun c => ⟨And.right,fun h => ⟨fun _ _ no => no.elim,h⟩⟩)

private def colorBit (b : Bool) : Fin 3 := if b then 1 else 0

private theorem colorBit_inj : Function.Injective colorBit := by decide

private theorem colorBit_ne (b : Bool) : colorBit b ≠ 2 := by cases b <;> decide

private theorem bool_color_ne {a b : Fin 3} (ha : a ≠ 2) (hb : b ≠ 2) (hne : a ≠ b) :
    decide (a = (1 : Fin 3)) ≠ decide (b = (1 : Fin 3)) := by
  fin_cases a <;> fin_cases b <;> simp_all

theorem goodDelete_iff (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    GoodDelete G S ↔ ∃ c : Fin n → Fin 3, Proper G c ∧ colorClass c 2 = S := by
  classical
  constructor
  · rintro ⟨independent,nocycle⟩
    obtain ⟨f,hf⟩ := (unmarked_iff_labels G S).mp nocycle
    let c (u : Fin n) : Fin 3 := if u ∈ S then 2 else colorBit (f u)
    refine ⟨c, ?_, ?_⟩
    · intro u v e
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · exact (independent u hu v hv e).elim
      · simpa only [c,ite_eq_left hu,ite_eq_right hv,ne_comm] using colorBit_ne (f v)
      · simpa only [c,ite_eq_right hu,ite_eq_left hv] using colorBit_ne (f u)
      · simpa only [c,ite_eq_right hu,ite_eq_right hv] using fun same => hf u v ⟨e,hu,hv⟩ (colorBit_inj same)
    · ext u
      rw [mem_colorClass]
      by_cases hu : u ∈ S <;> simp [c,hu,colorBit_ne]
  · rintro ⟨c,proper,rfl⟩
    refine ⟨?_, (unmarked_iff_labels G (colorClass c 2)).mpr ?_⟩
    · intro u hu v hv e
      exact proper u v e ((mem_colorClass.mp hu).trans (mem_colorClass.mp hv).symm)
    · refine ⟨fun u => decide (c u = (1 : Fin 3)), ?_⟩
      intro u v h
      exact bool_color_ne (fun e => h.2.1 (mem_colorClass.mpr e))
        (fun e => h.2.2 (mem_colorClass.mpr e)) (proper u v h.1)

theorem goodDelete_atMost (G : SimpleGraph (Fin n)) (j : ℕ) :
    (∃ S : Finset (Fin n), S.card ≤ j ∧ GoodDelete G S) ↔
      ∃ c : Fin n → Fin 3, Proper G c ∧ (colorClass c 2).card ≤ j := by
  constructor
  · rintro ⟨S,s,good⟩
    obtain ⟨c,proper,eq⟩ := (goodDelete_iff G S).mp good
    exact ⟨c,proper,eq.symm ▸ s⟩
  · rintro ⟨c,proper,small⟩
    exact ⟨colorClass c 2, small, (goodDelete_iff G _).mpr ⟨c,proper,rfl⟩⟩

theorem proper_iff_bounded (G : SimpleGraph (Fin n)) :
    (∃ c : Fin n → Fin 3, Proper G c) ↔
      ∃ c : Fin n → Fin 3, Proper G c ∧ (colorClass c 2).card ≤ n/3 := by
  constructor
  · rintro ⟨c,hc⟩
    have count : n = ∑ i : Fin 3, (colorClass c i).card := by
      simpa only [card_univ,Fintype.card_fin,colorClass] using
        (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)))
          (t := (univ : Finset (Fin 3))) (f := c) (fun _ _ => mem_univ _))
    have small : ∃ i : Fin 3, (colorClass c i).card ≤ n/3 := by
      by_contra absent
      have over (i : Fin 3) : n/3 < (colorClass c i).card :=
        Nat.lt_of_not_ge (fun h => absent ⟨i,h⟩)
      rw [Fin.sum_univ_three] at count
      have i0 := over 0
      have i1 := over 1
      have i2 := over 2
      omega
    obtain ⟨i,hi⟩ := small
    let swap := Equiv.swap i (2 : Fin 3)
    refine ⟨swap ∘ c, fun u v e eq => hc u v e (swap.injective eq), ?_⟩
    have eq : colorClass (swap ∘ c) 2 = colorClass c i := by
      ext u
      simp only [mem_colorClass, Function.comp_apply]
      rw [← show swap i = 2 by simp [swap], swap.apply_eq_iff_eq]
    rwa [eq]
  · rintro ⟨c,hc,_⟩
    exact ⟨c,hc⟩

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def InputGraph {M : ℕ} (port : Edge n ≃ Fin M) (x : Fin M → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ e : Edge n, x (port e) = true ∧ (e.val = (u,v) ∨ e.val = (v,u))
  symm := ⟨fun _ _ ⟨e,h,ends⟩ => ⟨e,h,ends.symm⟩⟩
  loopless := ⟨fun u h => by
    obtain ⟨e,_,ends⟩ := h
    have same : e.val = (u,u) := ends.elim id id
    have contra := e.prop
    rw [same] at contra
    exact (lt_irrefl _) contra⟩

theorem input_edge {M : ℕ} (port : Edge n ≃ Fin M) (x : Fin M → Bool)
    {u v : Fin n} (lt : u < v) :
    (InputGraph port x).Adj u v ↔ x (port ⟨(u,v),lt⟩) = true := by
  constructor
  · rintro ⟨e,h,forward | backward⟩
    · simpa only [show e = ⟨(u,v),lt⟩ from Subtype.ext forward] using h
    · have contra := e.prop
      rw [backward] at contra
      exact (lt_asymm lt contra).elim
  · intro h
    exact ⟨⟨(u,v),lt⟩,h,Or.inl rfl⟩

theorem proper_input {M : ℕ} (port : Edge n ≃ Fin M) (x : Fin M → Bool) (c : Fin n → Fin 3) :
    Proper (InputGraph port x) c ↔ ∀ e : Edge n, x (port e) = true → c e.val.1 ≠ c e.val.2 := by
  constructor
  · intro proper e on
    exact proper _ _ ((input_edge port x e.prop).mpr on)
  · intro proper u v h
    obtain ⟨e,on,r | r⟩ := h
    · simpa only [r] using proper e on
    · simpa only [r,ne_comm] using proper e on

end PEqualNP.Outside.L_pcx_668.Semantics

namespace PEqualNP.Outside.L_pcx_668.Semantics

open Finset

variable {n M : ℕ}

def edgeBit (port : Edge n ≃ Fin M) (x : Fin M → Bool) (u v : Fin n) : Bool :=
  if uv : u < v then x (port ⟨(u,v),uv⟩)
  else if vu : v < u then x (port ⟨(v,u),vu⟩)
  else false

theorem edgeBit_iff (port : Edge n ≃ Fin M) (x : Fin M → Bool) (u v : Fin n) :
    edgeBit port x u v = true ↔ (InputGraph port x).Adj u v := by
  unfold edgeBit
  split_ifs with uv vu
  · exact (input_edge port x uv).symm
  · exact (input_edge port x vu).symm.trans ((InputGraph port x).adj_comm v u)
  · have eq : u = v := le_antisymm (le_of_not_gt vu) (le_of_not_gt uv)
    subst v
    simp

theorem baseReach_bit (port : Edge n ≃ Fin M) (x : Fin M → Bool) (a b : Fin n × Bool) :
    (decide (a = b) || (edgeBit port x a.1 b.1 && (a.2 != b.2))) = true ↔
      Reach (Lift (InputGraph port x)) ∅ a b := by
  simp [reach_empty,Lift,edgeBit_iff]

theorem badDelete_iff (port : Edge n ≃ Fin M) (x : Fin M → Bool) (S : Finset (Fin n)) :
    ((∃ e : Edge n, e.val.1 ∈ S ∧ e.val.2 ∈ S ∧ x (port e) = true) ∨
      (∃ u ∉ S, Reach (Lift (InputGraph port x)) (liveCopies S) (u,false) (u,true))) ↔
      ¬ GoodDelete (InputGraph port x) S := by
  constructor
  · rintro (⟨e,h₁,h₂,on⟩ | ⟨u,hu,path⟩) good
    · exact good.1 e.val.1 h₁ e.val.2 h₂ ((input_edge port x e.prop).2 on)
    · exact good.2 u hu path
  · intro negative
    by_contra absent
    apply negative
    constructor
    · rintro u hu v hv ⟨e,on,ends⟩
      apply absent
      left
      rcases ends with hvu | huv
      · exact ⟨e,by rw [hvu]; exact hu,by rw [hvu]; exact hv,on⟩
      · exact ⟨e,by rw [huv]; exact hv,by rw [huv]; exact hu,on⟩
    · intro u hu path
      exact absent (Or.inr ⟨u,hu,path⟩)

theorem refusal_iff {k j : ℕ} (hj : j ≤ k) (port : Edge n ≃ Fin M) (x : Fin M → Bool)
    (bad : {S : Finset (Fin n) // S.card ≤ k} → Bool)
    (test : ∀ S, bad S = true ↔ ¬ GoodDelete (InputGraph port x) S.val) :
    (∀ S, S.val.card ≤ j → bad S = true) ↔
      ¬ ∃ c : Fin n → Fin 3, (∀ e : Edge n, x (port e) = true → c e.val.1 ≠ c e.val.2) ∧
        (colorClass c 2).card ≤ j := by
  have color : (∃ S : Finset (Fin n), S.card ≤ j ∧ GoodDelete (InputGraph port x) S) ↔
      ∃ c : Fin n → Fin 3, (∀ e : Edge n, x (port e) = true → c e.val.1 ≠ c e.val.2) ∧
        (colorClass c 2).card ≤ j :=
    (goodDelete_atMost _ _).trans (exists_congr fun c => and_congr_left' (proper_input _ _ c))
  rw [← color]
  constructor
  · rintro reject ⟨S,small,fits⟩
    exact (test ⟨S,small.trans hj⟩).mp (reject ⟨S,small.trans hj⟩ small) fits
  · intro no S small
    exact (test S).mpr (fun fits => no ⟨S.val,small,fits⟩)

theorem input_proper_iff_bounded (port : Edge n ≃ Fin M) (x : Fin M → Bool) :
    (∃ c : Fin n → Fin 3, ∀ e : Edge n, x (port e) = true → c e.val.1 ≠ c e.val.2) ↔
      ∃ c : Fin n → Fin 3, (∀ e : Edge n, x (port e) = true → c e.val.1 ≠ c e.val.2) ∧
        (colorClass c 2).card ≤ n/3 :=
  (exists_congr fun c => (proper_input port x c).symm).trans
    ((proper_iff_bounded (InputGraph port x)).trans
      (exists_congr fun c => and_congr_left' (proper_input port x c)))

end PEqualNP.Outside.L_pcx_668.Semantics

namespace PEqualNP.Outside.L_pcx_668.Program

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_pcx_668.Counts
open Finset

variable {n k : ℕ}

def inputWord (x : Fin (ECount n) → Bool) : List Bool := List.ofFn x ++ [false,true]

@[simp] theorem inputWord_len (x : Fin (ECount n) → Bool) : (inputWord x).length = ECount n+2 := by
  simp [inputWord]

private def readValue (x : Fin (ECount n) → Bool) (i : FInput n) : Bool :=
  (inputWord x).getD i.val false

@[simp] private theorem read_data (x : Fin (ECount n) → Bool) (i : Fin (ECount n)) :
    readValue x (i.castAdd 2) = x i := by
  simp [readValue,inputWord,List.getElem?_append,i.isLt]

@[simp] private theorem read_numeral (x : Fin (ECount n) → Bool) (b : Bool) :
    readValue x (numeral n b) = b := by
  cases b <;> simp [readValue,inputWord,numeral]

private theorem read_edge (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (a b : Fin n) : readValue x (edgePin port a b) = Semantics.edgeBit port x a b := by
  unfold edgePin Semantics.edgeBit
  split_ifs <;> simp

def allowed (p : Prefix n k) : Finset (Pin n) :=
  univ.filter fun a => a.1.val < p.1.val ∧ a.1 ∉ p.2.val.val

@[simp] theorem mem_allowed (p : Prefix n k) (a : Pin n) :
    a ∈ allowed p ↔ a.1.val < p.1.val ∧ a.1 ∉ p.2.val.val := by simp [allowed]

private theorem allowed_zero (p : Prefix n k) (hp : ¬ 0 < p.1.val) : allowed p = ∅ := by
  ext a
  simp [show p.1.val = 0 by omega]

private theorem allowed_delete (p : Prefix n k) (h : 0 < p.1.val)
    (deleted : newest p h ∈ p.2.val.val) : allowed p = allowed (parent p h) := by
  ext ⟨v,b⟩
  simp only [mem_allowed]
  change (v.val < p.1.val ∧ v ∉ p.2.val.val) ↔
    (v.val < p.1.val-1 ∧ v ∉ p.2.val.val.erase (newest p h))
  by_cases same : v = newest p h
  · subst v
    have remain : ¬ (newest p h).val < p.1.val-1 := by simp [newest]
    simp [deleted,remain]
  · have nv : v.val ≠ p.1.val-1 := fun eq => same (Fin.ext eq)
    have levels : v.val < p.1.val ↔ v.val < p.1.val-1 := by omega
    have still : v ∈ p.2.val.val.erase (newest p h) ↔ v ∈ p.2.val.val :=
      ⟨fun hv => (mem_erase.mp hv).2,fun hv => mem_erase.mpr ⟨same,hv⟩⟩
    rw [levels,still]

private theorem allowed_insert (p : Prefix n k) (h : 0 < p.1.val)
    (live : newest p h ∉ p.2.val.val) :
    allowed p = insert (newest p h,true) (insert (newest p h,false) (allowed (parent p h))) := by
  ext ⟨v,b⟩
  simp only [mem_insert, mem_allowed, Prod.mk.injEq]
  change (v.val < p.1.val ∧ v ∉ p.2.val.val) ↔
    ((v = newest p h ∧ b=true) ∨ (v = newest p h ∧ b=false) ∨
      (v.val < p.1.val-1 ∧ v ∉ p.2.val.val.erase (newest p h)))
  by_cases same : v = newest p h
  · subst v
    have just : (newest p h).val < p.1.val := by dsimp [newest]; omega
    cases b <;> simp [just,live]
  · have nv : v.val ≠ p.1.val-1 := fun eq => same (Fin.ext eq)
    simp only [same,false_and,false_or]
    have levels : v.val < p.1.val ↔ v.val < p.1.val-1 := by omega
    have still : v ∈ p.2.val.val.erase (newest p h) ↔ v ∈ p.2.val.val :=
      ⟨fun hv => (mem_erase.mp hv).2,fun hv => mem_erase.mpr ⟨same,hv⟩⟩
    rw [levels,still]

private theorem allowed_final (s : Choice n k) : allowed (final s) = Semantics.liveCopies s.val := by
  ext a
  simp [final, a.1.isLt]

private theorem bool_eq {a b : Bool} (h : (a = true ↔ b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

private noncomputable def reachBit (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (A : Finset (Pin n)) (a b : Pin n) : Bool := by
  classical
  exact decide (Semantics.Reach (Semantics.Lift (Semantics.InputGraph port x)) A a b)

@[simp] private theorem reachBit_true (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (A : Finset (Pin n)) (a b : Pin n) :
    reachBit port x A a b = true ↔ Semantics.Reach (Semantics.Lift (Semantics.InputGraph port x)) A a b := by
  simp [reachBit]

private theorem reachBit_insert (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (A : Finset (Pin n)) (p a b : Pin n) :
    reachBit port x (insert p A) a b =
      (reachBit port x A a b || (reachBit port x A a p && reachBit port x A p b)) := by
  apply bool_eq
  simp only [reachBit_true,Semantics.reach_insert,Bool.or_eq_true,Bool.and_eq_true]

private theorem initial_rule (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (a b : Pin n) : readValue x (initialPin port a b) = reachBit port x ∅ a b := by
  apply bool_eq
  rw [reachBit_true,Semantics.reach_empty]
  unfold initialPin
  split_ifs with eq parity
  · simp [eq]
  · simp [eq,parity,Semantics.Lift]
  · simp [eq,parity,Semantics.Lift,read_edge,Semantics.edgeBit_iff]

private noncomputable def matrixValue (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (p : Prefix n k) (r : Fin 4) (a b : Pin n) : Bool :=
  if hp : 0 < p.1.val then
    let u := newest p hp
    let prior := allowed (parent p hp)
    let even := insert (u,false) prior
    if u ∈ p.2.val.val then reachBit port x (allowed p) a b
    else if r=0 then reachBit port x prior a (u,false) && reachBit port x prior (u,false) b
    else if r=1 then reachBit port x even a b
    else if r=2 then reachBit port x even a (u,true) && reachBit port x even (u,true) b
    else reachBit port x (allowed p) a b
  else reachBit port x (allowed p) a b

@[simp] private theorem matrixFinal (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (p : Prefix n k) (a b : Pin n) : matrixValue port x p 3 a b = reachBit port x (allowed p) a b := by
  unfold matrixValue
  split <;> simp

private noncomputable def scanAny {L : ℕ} (f : Fin L → Bool) (t : ℕ) : Bool := by
  classical
  exact decide (∃ i, i.val < t ∧ f i = true)

private noncomputable def scanAll {L : ℕ} (f : Fin L → Bool) (t : ℕ) : Bool := by
  classical
  exact decide (∀ i, i.val < t → f i = true)

@[simp] private theorem scanAny_zero {L : ℕ} (f : Fin L → Bool) : scanAny f 0 = false := by
  simp [scanAny]

@[simp] private theorem scanAll_zero {L : ℕ} (f : Fin L → Bool) : scanAll f 0 = true := by
  simp [scanAll]

private theorem scanAny_succ {L : ℕ} (f : Fin L → Bool) (p : Fin L) :
    scanAny f (p.val+1) = (scanAny f p.val || f p) := by
  apply bool_eq
  simp only [scanAny,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨i,hi,yes⟩
    by_cases eq : i = p
    · exact Or.inr (eq ▸ yes)
    · exact Or.inl ⟨i,by have ne := fun h => eq (Fin.ext h); omega,yes⟩
  · rintro (⟨i,hi,yes⟩ | yes)
    · exact ⟨i,by omega,yes⟩
    · exact ⟨p,by omega,yes⟩

private theorem scanAll_succ {L : ℕ} (f : Fin L → Bool) (p : Fin L) :
    scanAll f (p.val+1) = (scanAll f p.val && f p) := by
  apply bool_eq
  simp only [scanAll,decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega),h p (by omega)⟩
  · rintro ⟨prev,last⟩ i hi
    by_cases eq : i = p
    · exact eq.symm ▸ last
    · exact prev i (by have ne := fun h => eq (Fin.ext h); omega)

private noncomputable def badRef (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool) :
    Ref n k → Bool
  | .inl i => readValue x i
  | .inr (.inl (p,r,a,b)) => matrixValue port x p r a b
  | .inr (.inr _) => false

private noncomputable def badItem (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (s : Choice n k) (i : Fin (n+ECount n)) : Bool :=
  badRef port x (badWire port s i)

private noncomputable def rejectItem (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (j : Fin (k+1)) (i : Fin (DCount n k)) : Bool :=
  let s := (choiceOrder n k).symm i
  if s.val.card ≤ j.val then scanAny (badItem port x s) (n+ECount n) else true

noncomputable def model (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool) :
    Node n k → Bool
  | .inl (p,r,a,b) => matrixValue port x p r a b
  | .inr (.inl (s,i)) => scanAny (badItem port x s) i.val
  | .inr (.inr (.inl (j,i))) => scanAll (rejectItem port x j) i.val
  | .inr (.inr (.inr _)) => !(scanAll (rejectItem port x (Fin.last k)) (DCount n k))

private theorem badRef_eq (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (s : Choice n k) (i : Fin (n+ECount n)) :
    badItem port x s i = Sum.elim (readValue x) (model port x) (badWire port s i) := by
  unfold badItem badWire
  split <;> dsimp only <;> split <;> rfl

private theorem matrixRule (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (p : Prefix n k) (r : Fin 4) (a b : Pin n) :
    model port x (matrix p r a b) = (treeStep port p r a b).1.eval
      ((treeStep port p r a b).2.map (Sum.elim (readValue x) (model port x))) := by
  by_cases hp : 0 < p.1.val
  · by_cases skip : newest p hp ∈ p.2.val.val
    · simp [treeStep,model,matrixValue,hp,skip,allowed_delete p hp skip,GateOp.eval]
    · fin_cases r
      · simp [treeStep,model,matrixValue,hp,skip,GateOp.eval]
      · simp [treeStep,model,matrixValue,hp,skip,GateOp.eval,reachBit_insert]
      · simp [treeStep,model,matrixValue,hp,skip,GateOp.eval]
      · simp [treeStep,model,matrixValue,hp,skip,GateOp.eval,allowed_insert p hp skip,
          reachBit_insert]
  · simp [treeStep,model,matrixValue,hp,GateOp.eval,allowed_zero p hp,initial_rule]

theorem model_rule (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (v : Node n k) : model port x v = (gate port v).1.eval
      ((gate port v).2.map (Sum.elim (fun i : FInput n => (inputWord x).getD i.val false) (model port x))) := by
  change model port x v = (gate port v).1.eval
    ((gate port v).2.map (Sum.elim (readValue x) (model port x)))
  rcases v with ⟨p,r,a,b⟩ | (⟨s,j⟩ | (⟨j,i⟩ | z))
  · exact matrixRule port x p r a b
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp [gate,model,GateOp.eval]
    · simp [gate,model,GateOp.eval,scanAny_succ,badRef_eq]
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [gate,model,GateOp.eval]
    · by_cases included : ((choiceOrder n k).symm i).val.card ≤ j.val
      · simp [gate,model,GateOp.eval,scanAll_succ,rejectItem,included]
      · simp [gate,model,GateOp.eval,scanAll_succ,rejectItem,included]
  · cases z
    simp [gate,model,GateOp.eval]

private theorem badItem_vertex (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (s : Choice n k) (i : Fin (n+ECount n)) (hi : i.val<n) :
    let u : Fin n := ⟨i.val,hi⟩
    badItem port x s i = if u ∈ s.val then false else
      reachBit port x (Semantics.liveCopies s.val) (u,false) (u,true) := by
  simp only [badItem,badWire,dite_eq_left hi]
  split <;> simp [badRef,allowed_final]

private theorem badItem_edge (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (s : Choice n k) (i : Fin (n+ECount n)) (hi : ¬i.val<n) :
    let w : Fin (ECount n) := ⟨i.val-n,by have := i.isLt; omega⟩
    let e := port.symm w
    badItem port x s i = if e.val.1 ∈ s.val ∧ e.val.2 ∈ s.val then x w else false := by
  simp only [badItem,badWire,dite_eq_right hi]
  split
  · exact read_data x ⟨i.val-n,by have := i.isLt; omega⟩
  · simp [badRef]

private theorem fail_iff (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (s : Choice n k) : model port x (fail s (Fin.last _)) = true ↔
      ¬ Semantics.GoodDelete (Semantics.InputGraph port x) s.val := by
  change scanAny (badItem port x s) (n+ECount n) = true ↔ _
  rw [← Semantics.badDelete_iff]
  simp only [scanAny,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,yes⟩
    by_cases hi : i.val<n
    · let u : Fin n := ⟨i.val,hi⟩
      rw [badItem_vertex port x s i hi] at yes
      change (if u ∈ s.val then false else
        reachBit port x (Semantics.liveCopies s.val) (u,false) (u,true)) = true at yes
      by_cases hu : u ∈ s.val
      · simp [hu] at yes
      · exact Or.inr ⟨u,hu,(reachBit_true _ _ _ _ _).mp (by simpa only [ite_eq_right hu] using yes)⟩
    · let w : Fin (ECount n) := ⟨i.val-n,by have := i.isLt; omega⟩
      let e := port.symm w
      rw [badItem_edge port x s i hi] at yes
      change (if e.val.1 ∈ s.val ∧ e.val.2 ∈ s.val then x w else false) = true at yes
      by_cases inside : e.val.1 ∈ s.val ∧ e.val.2 ∈ s.val
      · exact Or.inl ⟨e,inside.1,inside.2,by simpa [e,inside] using yes⟩
      · simp [inside] at yes
  · rintro (⟨e,h₁,h₂,on⟩ | ⟨u,hu,path⟩)
    · let i : Fin (n+ECount n) := ⟨n+(port e).val, Nat.add_lt_add_left (port e).isLt _⟩
      have hi : ¬i.val<n := by dsimp [i]; omega
      refine ⟨i,i.isLt,?_⟩
      rw [badItem_edge port x s i hi]
      have eq : (⟨i.val-n,by have := i.isLt; omega⟩ : Fin (ECount n)) = port e := by
        apply Fin.ext
        dsimp [i]
        omega
      rw [eq, Equiv.symm_apply_apply]
      simp [h₁,h₂,on]
    · let i : Fin (n+ECount n) := ⟨u.val, u.isLt.trans_le (Nat.le_add_right _ _)⟩
      have hi : i.val<n := u.isLt
      refine ⟨i,i.isLt,?_⟩
      rw [badItem_vertex port x s i hi]
      change (if u ∈ s.val then false else
        reachBit port x (Semantics.liveCopies s.val) (u,false) (u,true)) = true
      rw [ite_eq_right hu,reachBit_true]
      exact path

private theorem reject_all (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool)
    (j : Fin (k+1)) : model port x (reject j (Fin.last _)) = true ↔
      ∀ s : Choice n k, s.val.card ≤ j.val → model port x (fail s (Fin.last _)) = true := by
  change scanAll (rejectItem port x j) (DCount n k) = true ↔ _
  simp only [scanAll,decide_eq_true_eq]
  constructor
  · intro all s hs
    have yes := all (choiceOrder n k s) (choiceOrder n k s).isLt
    simpa [model,rejectItem,hs] using yes
  · intro all i _
    unfold rejectItem
    dsimp only
    split
    · rename_i hs
      exact all _ hs
    · rfl

theorem reject_iff (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool) (j : Fin (k+1)) :
    model port x (reject j (Fin.last _)) = true ↔
      ¬ ∃ c : Fin n → Fin 3, (∀ e : Edge n, x (port e) = true → c e.val.1 ≠ c e.val.2) ∧
        (Semantics.colorClass c 2).card ≤ j.val :=
  (reject_all port x j).trans (Semantics.refusal_iff (Nat.le_of_lt_succ j.isLt) port x
    (fun s => model port x (fail s (Fin.last _))) (fail_iff port x))

theorem accept_iff (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool) :
    model port x (accept n (n/3)) = true ↔
      ∃ c : Fin n → Fin 3, ∀ e : Edge n, x (port e) = true → c e.val.1 ≠ c e.val.2 := by
  classical
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> simp
  change (!model port x (reject (Fin.last (n/3)) (Fin.last _))) = true ↔ _
  rw [neg, reject_iff]
  simpa only [Fin.val_last,not_not] using (Semantics.input_proper_iff_bounded port x).symm

end PEqualNP.Outside.L_pcx_668.Program

namespace PEqualNP.Outside.L_pcx_668.CircuitBuild

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.L_pcx_668.Counts PEqualNP.Outside.L_pcx_668.Program

noncomputable def schedule (n k : ℕ) := (Compile.layout (@level n k)).val

noncomputable def circuit {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) : Circuit :=
  Compile.net (schedule n k) (fun a => (gate port a).1) (fun a => (gate port a).2) (accept n k)

theorem circuit_size {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) :
    (circuit (k := k) port).size = Fintype.card (Node n k) := by simp [circuit]

private theorem ordered {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) (a b : Node n k)
    (h : Sum.inr a ∈ (gate port b).2) : (schedule n k a).val < (schedule n k b).val :=
  (Compile.layout (@level n k)).property _ _ (earlier port a b h)

theorem readback {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) :
    ReadsBack (ECount n + 2) (circuit (k := k) port) :=
  Compile.readsBack _ _ _ _ (ordered port)

theorem output_bound {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) :
    (circuit (k := k) port).output < ECount n + 2 + (circuit (k := k) port).size :=
  Compile.output_lt _ _ _ _

theorem realizes {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) (word : List Bool)
    (len : word.length = ECount n + 2) (model : Node n k → Bool)
    (rule : ∀ v, model v = (gate port v).1.eval
      ((gate port v).2.map (Sum.elim (fun i : FInput n => word.getD i.val false) model)))
    (v : Node n k) : ((circuit (k := k) port).wires word).getD
        (ECount n + 2 + (schedule n k v).val) false = model v :=
  Compile.realizes _ _ _ _ (ordered port) word len model rule v

noncomputable def refusal {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) (j : Fin (k+1)) :
    Fin (ECount n+2+(circuit (k := k) port).size) :=
  ⟨ECount n + 2 + (schedule n k (reject j (Fin.last _))).val,
    by rw [circuit_size]; exact Nat.add_lt_add_left (schedule n k _).isLt _⟩

private theorem gate_info {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) (a : Node n k) :
    let g := gate port a
    ((g.1 = .and ∨ g.1 = .or ∨ g.1 = .not) ∧ g.2.length ≤ 2) ∧
      (g.1 = .not ↔ a = accept n k) := by
  rcases a with ⟨p,r,a,b⟩ | (⟨s,j⟩ | (⟨j,i⟩ | z))
  · simp only [gate]
    unfold treeStep
    split <;> rename_i h
    · dsimp only
      split
      · simp [accept]
      · split
        · simp [accept]
        · split
          · simp [accept]
          · split <;> simp [accept]
    · simp [accept]
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [gate, accept]
  · refine Fin.cases ?_ (fun i => ?_) i <;> simp [gate, accept]
  · simp [gate, accept]

theorem legal {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) :
    ∀ g ∈ (circuit (k := k) port).gates,
      (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  change g ∈ List.ofFn _ at hg
  obtain ⟨j, hj⟩ := List.mem_ofFn.1 hg
  rw [← hj]
  simpa only [List.length_map] using (gate_info port ((schedule n k).symm j)).1

theorem one_not {n k : ℕ} (port : Edge n ≃ Fin (ECount n)) :
    ((circuit (k := k) port).gates.filter (fun g => @decide (g.op = .not) (Classical.propDecidable _))).length ≤ 1 := by
  classical
  let U := Fintype.card (Node n k)
  let r := schedule n k
  let g (i : Fin U) : Gate := ⟨(gate port (r.symm i)).1,
    (gate port (r.symm i)).2.map (Compile.address r)⟩
  change ((List.ofFn g).filter (fun g => decide (g.op = .not))).length ≤ 1
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  let keep := (List.finRange U).filter (fun i => decide ((g i).op = .not))
  change keep.length ≤ 1
  have nodup : keep.Nodup := List.Nodup.filter _ (List.nodup_finRange U)
  rw [← List.toFinset_card_of_nodup nodup]
  have sub : keep.toFinset ⊆ {r (accept n k)} := by
    intro i hi
    have yes := (List.mem_filter.1 (List.mem_toFinset.1 hi)).2
    change decide ((gate port (r.symm i)).1 = .not) = true at yes
    have e := (gate_info port (r.symm i)).2.1 (of_decide_eq_true yes)
    exact Finset.mem_singleton.2 (by rw [← e, Equiv.apply_symm_apply])
  simpa using Finset.card_le_card sub

theorem budget_bound {n : ℕ} (hn : 6 ≤ n) (port : Edge n ≃ Fin (ECount n)) :
    (circuit (k := n/3) port).size ≤ 1024*(n+1)^2*(Counts.budget n+1) := by
  let k := n/3
  let Q := Counts.budget n+1
  have kLe : k ≤ n := by dsimp [k]; omega
  have density : n < 3*(k+1) := by dsimp [k]; omega
  have qPos : 1 ≤ Q := by simp [Q]
  have dLe : DCount n k ≤ 3*Q := choice_budget n hn
  have pLe : Fintype.card (Prefix n k) ≤ 15*Q :=
    (prefix_small n k kLe density).trans (by
      simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_left 5 dLe)
  have eLe : ECount n ≤ n*n := by
    simpa using Fintype.card_le_of_injective (Subtype.val : Edge n → Fin n × Fin n) Subtype.val_injective
  have unitLe : 1 ≤ (n+1)^2 := Nat.succ_le_of_lt (by positivity)
  have sqTimes : 1 ≤ (n+1)^2 * Q := by simpa using Nat.mul_le_mul unitLe qPos
  have a : 4*((n*2)*(n*2)) ≤ 16*(n+1)^2 := by nlinarith
  have b : n+ECount n+1 ≤ (n+1)^2 := by nlinarith
  have c : k+1 ≤ (n+1)^2 := by nlinarith
  have d : DCount n k+1 ≤ 4*Q := by omega
  rw [circuit_size, node_card]
  change Fintype.card (Prefix n k) * (4*((n*2)*(n*2))) +
    (DCount n k * (n+ECount n+1) + ((k+1)*(DCount n k+1)+1)) ≤ 1024*(n+1)^2*Q
  calc
    _ ≤ (15*Q)*(16*(n+1)^2) + (3*Q)*((n+1)^2) + ((n+1)^2)*(4*Q) + (n+1)^2*Q := by
      have ma := Nat.mul_le_mul pLe a
      have mb := Nat.mul_le_mul dLe b
      have mc := Nat.mul_le_mul c d
      omega
    _ = 248*((n+1)^2*Q) := by ring
    _ ≤ 1024*(n+1)^2*Q := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

end PEqualNP.Outside.L_pcx_668.CircuitBuild

namespace PEqualNP.Outside.L_pcx_668.Finish

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_pcx_668.Program PEqualNP.Outside.L_pcx_668.CircuitBuild

structure ModelProof (n : ℕ) (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool) where
  value : Node n (n/3) → Bool
  step : ∀ v, value v = (gate port v).1.eval ((gate port v).2.map
    (Sum.elim (fun i : FInput n => (List.ofFn x ++ [false,true]).getD i.val false) value))
  accept_spec : value (accept n (n/3)) = true ↔
    ∃ c : Fin n → Fin 3, ∀ e : Edge n, x (port e) = true → c e.val.1 ≠ c e.val.2
  reject_spec : ∀ j : Fin (n/3+1), value (reject j (Fin.last _)) = true ↔
    ¬ ∃ c : Fin n → Fin 3, (∀ e : Edge n, x (port e) = true → c e.val.1 ≠ c e.val.2) ∧
      (Semantics.colorClass c 2).card ≤ j.val

noncomputable def Statement : Prop := (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : ℕ, 6 ≤ n →
  let k := n/3
  let E := {p : Fin n × Fin n // p.1 < p.2}
  let M := Fintype.card E
  let W := ((Finset.range (k-1)).sum (fun i => n.choose (i+1))) +
    (if n % 3 = 0 then (n-1).choose (k-1)
     else if n % 3 = 1 then (n-1).choose k else n.choose k)
  ∀ port : E ≃ Fin M, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (M+2) C ∧
    C.output < M+2+C.size ∧
    (∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧
      g.inputs.length ≤ 2) ∧
    (C.gates.filter (fun g => g.op = .not)).length ≤ 1 ∧
    C.size ≤ 1024*(n+1)^2*(W+1) ∧
    ∃ refusals : Fin (k+1) → Fin (M+2+C.size), ∀ x : Fin M → Bool,
      let word := List.ofFn x ++ [false,true]
      let proper := fun c : Fin n → Fin 3 =>
        ∀ e : E, x (port e) = true → c e.val.1 ≠ c e.val.2
      (C.eval word = true ↔ ∃ c, proper c) ∧
      ∀ j, ((C.wires word).getD (refusals j).val false = true ↔
        ¬ ∃ c, proper c ∧ (Finset.univ.filter (fun v => c v = 2)).card ≤ j.val))

noncomputable abbrev postedEdges (n : ℕ) : ℕ :=
  letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  Fintype.card (Edge n)

private theorem postedEdges_eq (n : ℕ) : postedEdges n = ECount n :=
  @Fintype.card_congr (Edge n) (Edge n)
    (@Subtype.fintype (Fin n × Fin n) (fun p => p.1 < p.2)
      (fun p => Classical.propDecidable (p.1 < p.2)) inferInstance)
    inferInstance (Equiv.refl (Edge n))

noncomputable abbrev postedBudget (n : ℕ) : ℕ :=
  letI : ∀ q : Prop, Decidable q := Classical.propDecidable
  let k := n/3
  (Finset.range (k-1)).sum (fun i => n.choose (i+1)) +
    (if n % 3 = 0 then (n-1).choose (k-1)
     else if n % 3 = 1 then (n-1).choose k else n.choose k)

private theorem postedBudget_eq (n : ℕ) : postedBudget n = Counts.budget n := by
  by_cases h0 : n%3=0 <;> by_cases h1 : n%3=1 <;> simp [postedBudget, Counts.budget, h0,h1]

theorem conclude (models : ∀ (n : ℕ) (port : Edge n ≃ Fin (ECount n)) (x : Fin (ECount n) → Bool),
    ModelProof n port x) : Statement := by
  unfold Statement
  dsimp only
  intro n hn
  have eEq := postedEdges_eq n
  have bEq := postedBudget_eq n
  unfold postedEdges at eEq
  unfold postedBudget at bEq
  dsimp only at eEq bEq
  rw [eEq, bEq]
  intro port
  let k := n/3
  let C := circuit (n := n) (k := k) port
  refine ⟨C, readback port, output_bound port, legal port, one_not port, budget_bound hn port,
    fun j => refusal port j, ?_⟩
  intro x
  dsimp only
  let P := models n port x
  let word := List.ofFn x ++ [false,true]
  have wordLen : word.length = ECount n+2 := by simp [word]
  have read (v : Node n k) : (C.wires word).getD (ECount n+2+(schedule n k v).val) false = P.value v :=
    realizes port word wordLen P.value P.step v
  constructor
  · change ((C.wires word).getD (ECount n+2+(schedule n k (accept n k)).val) false = true) ↔ _
    rw [read]
    exact P.accept_spec
  · intro j
    change ((C.wires word).getD (ECount n+2+(schedule n k (reject j (Fin.last _))).val) false = true) ↔ _
    rw [read]
    have same (c : Fin n → Fin 3) :
        @Finset.filter (Fin n) (fun v => c v = 2)
          (fun v => Classical.propDecidable (c v = 2)) Finset.univ = Semantics.colorClass c 2 := by
      ext v
      simp only [Finset.mem_filter, Semantics.mem_colorClass, Finset.mem_univ, true_and]
    simpa only [same] using P.reject_spec j

end PEqualNP.Outside.L_pcx_668.Finish

open PEqualNP.Outside.L_pcx_668.Program in
theorem PEqualNP.Outside.L_pcx_668 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : ℕ, 6 ≤ n →
  let k := n/3
  let E := {p : Fin n × Fin n // p.1 < p.2}
  let M := Fintype.card E
  let W := ((Finset.range (k-1)).sum (fun i => n.choose (i+1))) +
    (if n % 3 = 0 then (n-1).choose (k-1)
     else if n % 3 = 1 then (n-1).choose k else n.choose k)
  ∀ port : E ≃ Fin M, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (M+2) C ∧
    C.output < M+2+C.size ∧
    (∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧
      g.inputs.length ≤ 2) ∧
    (C.gates.filter (fun g => g.op = .not)).length ≤ 1 ∧
    C.size ≤ 1024*(n+1)^2*(W+1) ∧
    ∃ refusals : Fin (k+1) → Fin (M+2+C.size), ∀ x : Fin M → Bool,
      let word := List.ofFn x ++ [false,true]
      let proper := fun c : Fin n → Fin 3 =>
        ∀ e : E, x (port e) = true → c e.val.1 ≠ c e.val.2
      (C.eval word = true ↔ ∃ c, proper c) ∧
      ∀ j, ((C.wires word).getD (refusals j).val false = true ↔
        ¬ ∃ c, proper c ∧ (Finset.univ.filter (fun v => c v = 2)).card ≤ j.val)) := by
  exact PEqualNP.Outside.L_pcx_668.Finish.conclude (fun _ port x =>
    ⟨model port x, model_rule port x, accept_iff port x, reject_iff port x⟩)
