import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1463_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive SForm (k : Nat) where
  | const (b : Bool)
  | lit (j : Fin k) (pol : Bool)
  | and (l r : SForm k)
  | or (l r : SForm k)

def SForm.eval {k : Nat} (Y : Finset (Fin k)) : SForm k → Bool
  | .const b => b
  | .lit j pol => if pol then decide (j ∈ Y) else !decide (j ∈ Y)
  | .and l r => l.eval Y && r.eval Y
  | .or l r => l.eval Y || r.eval Y

def SForm.neg {k : Nat} : SForm k → SForm k
  | .const b => .const (!b)
  | .lit j pol => .lit j (!pol)
  | .and l r => .or l.neg r.neg
  | .or l r => .and l.neg r.neg

def SForm.posCount {k : Nat} (J : Finset (Fin k)) : SForm k → Nat
  | .const _ => 0
  | .lit j pol => if pol = true ∧ j ∈ J then 1 else 0
  | .and l r => l.posCount J + r.posCount J
  | .or l r => l.posCount J + r.posCount J

def SForm.negCount {k : Nat} (J : Finset (Fin k)) : SForm k → Nat
  | .const _ => 0
  | .lit j pol => if pol = false ∧ j ∈ J then 1 else 0
  | .and l r => l.negCount J + r.negCount J
  | .or l r => l.negCount J + r.negCount J

def SForm.posVars {k : Nat} : SForm k → Finset (Fin k)
  | .const _ => ∅
  | .lit j pol => if pol then {j} else ∅
  | .and l r => l.posVars ∪ r.posVars
  | .or l r => l.posVars ∪ r.posVars

def SForm.negVars {k : Nat} : SForm k → Finset (Fin k)
  | .const _ => ∅
  | .lit j pol => if pol then ∅ else {j}
  | .and l r => l.negVars ∪ r.negVars
  | .or l r => l.negVars ∪ r.negVars

def SForm.andConf {k : Nat} : SForm k → Finset (Fin k)
  | .const _ => ∅
  | .lit _ _ => ∅
  | .and l r => l.andConf ∪ r.andConf ∪ ((l.posVars ∩ r.negVars) ∪ (l.negVars ∩ r.posVars))
  | .or l r => l.andConf ∪ r.andConf

def SForm.orConf {k : Nat} : SForm k → Finset (Fin k)
  | .const _ => ∅
  | .lit _ _ => ∅
  | .and l r => l.orConf ∪ r.orConf
  | .or l r => l.orConf ∪ r.orConf ∪ ((l.posVars ∩ r.negVars) ∪ (l.negVars ∩ r.posVars))

def SForm.markTuple {k : Nat} (F : SForm k) :
    (Finset (Fin k) × Finset (Fin k)) × (Finset (Fin k) × Finset (Fin k)) :=
  ((F.posVars, F.negVars), (F.andConf, F.orConf))

lemma SForm.eval_neg {k : Nat} (Y : Finset (Fin k)) (F : SForm k) :
    F.neg.eval Y = !(F.eval Y) := by
  induction F with
  | const b => rfl
  | lit j pol => cases pol <;> simp [SForm.neg, SForm.eval]
  | and l r ihl ihr => simp [SForm.neg, SForm.eval, ihl, ihr]
  | or l r ihl ihr => simp [SForm.neg, SForm.eval, ihl, ihr]

lemma SForm.posCount_neg {k : Nat} (J : Finset (Fin k)) (F : SForm k) :
    F.neg.posCount J = F.negCount J := by
  induction F with
  | const b => rfl
  | lit j pol => cases pol <;> simp [SForm.neg, SForm.posCount, SForm.negCount]
  | and l r ihl ihr => simp [SForm.neg, SForm.posCount, SForm.negCount, ihl, ihr]
  | or l r ihl ihr => simp [SForm.neg, SForm.posCount, SForm.negCount, ihl, ihr]

lemma SForm.negCount_neg {k : Nat} (J : Finset (Fin k)) (F : SForm k) :
    F.neg.negCount J = F.posCount J := by
  induction F with
  | const b => rfl
  | lit j pol => cases pol <;> simp [SForm.neg, SForm.posCount, SForm.negCount]
  | and l r ihl ihr => simp [SForm.neg, SForm.posCount, SForm.negCount, ihl, ihr]
  | or l r ihl ihr => simp [SForm.neg, SForm.posCount, SForm.negCount, ihl, ihr]

lemma SForm.posVars_neg {k : Nat} (F : SForm k) : F.neg.posVars = F.negVars := by
  induction F with
  | const _ => rfl
  | lit j pol => cases pol <;> rfl
  | and l r ihl ihr => simp [SForm.neg, SForm.posVars, SForm.negVars, ihl, ihr]
  | or l r ihl ihr => simp [SForm.neg, SForm.posVars, SForm.negVars, ihl, ihr]

lemma SForm.negVars_neg {k : Nat} (F : SForm k) : F.neg.negVars = F.posVars := by
  induction F with
  | const _ => rfl
  | lit j pol => cases pol <;> rfl
  | and l r ihl ihr => simp [SForm.neg, SForm.posVars, SForm.negVars, ihl, ihr]
  | or l r ihl ihr => simp [SForm.neg, SForm.posVars, SForm.negVars, ihl, ihr]

lemma SForm.andConf_neg {k : Nat} (F : SForm k) : F.neg.andConf = F.orConf := by
  induction F with
  | const _ => rfl
  | lit _ _ => rfl
  | and l r ihl ihr => simp [SForm.neg, SForm.andConf, SForm.orConf, ihl, ihr]
  | or l r ihl ihr =>
    simp only [SForm.neg, SForm.andConf, SForm.orConf, ihl, ihr, SForm.posVars_neg, SForm.negVars_neg]
    ext x; simp; tauto

lemma SForm.orConf_neg {k : Nat} (F : SForm k) : F.neg.orConf = F.andConf := by
  induction F with
  | const _ => rfl
  | lit _ _ => rfl
  | and l r ihl ihr =>
    simp only [SForm.neg, SForm.andConf, SForm.orConf, ihl, ihr, SForm.posVars_neg, SForm.negVars_neg]
    ext x; simp; tauto
  | or l r ihl ihr => simp [SForm.neg, SForm.andConf, SForm.orConf, ihl, ihr]

lemma SForm.andConf_sub_posVars {k : Nat} (F : SForm k) : F.andConf ⊆ F.posVars := by
  induction F with
  | const _ => exact Finset.Subset.rfl
  | lit _ _ => exact Finset.empty_subset _
  | and l r ihl ihr =>
    intro x hx
    simp only [SForm.andConf, SForm.posVars, Finset.mem_union, Finset.mem_inter] at hx ⊢
    rcases hx with (h | h) | (⟨h, _⟩ | ⟨_, h⟩)
    · exact Or.inl (ihl h)
    · exact Or.inr (ihr h)
    · exact Or.inl h
    · exact Or.inr h
  | or l r ihl ihr =>
    intro x hx
    simp only [SForm.andConf, SForm.posVars, Finset.mem_union] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (ihl h)
    · exact Or.inr (ihr h)

lemma SForm.orConf_sub_posVars {k : Nat} (F : SForm k) : F.orConf ⊆ F.posVars := by
  induction F with
  | const _ => exact Finset.Subset.rfl
  | lit _ _ => exact Finset.empty_subset _
  | and l r ihl ihr =>
    intro x hx
    simp only [SForm.orConf, SForm.posVars, Finset.mem_union] at hx ⊢
    rcases hx with h | h
    · exact Or.inl (ihl h)
    · exact Or.inr (ihr h)
  | or l r ihl ihr =>
    intro x hx
    simp only [SForm.orConf, SForm.posVars, Finset.mem_union, Finset.mem_inter] at hx ⊢
    rcases hx with (h | h) | (⟨h, _⟩ | ⟨_, h⟩)
    · exact Or.inl (ihl h)
    · exact Or.inr (ihr h)
    · exact Or.inl h
    · exact Or.inr h

lemma SForm.posCount_add_disjoint {k : Nat} {A B : Finset (Fin k)} (hAB : Disjoint A B) (F : SForm k) :
    F.posCount (A ∪ B) = F.posCount A + F.posCount B := by
  induction F with
  | const _ => rfl
  | lit j pol =>
    cases pol with
    | false => simp [SForm.posCount]
    | true =>
      by_cases hA : j ∈ A
      · have hB : j ∉ B := Finset.disjoint_left.mp hAB hA
        simp [SForm.posCount, hA, hB]
      · by_cases hB : j ∈ B <;> simp [SForm.posCount, hA, hB]
  | and l r ihl ihr => simp only [SForm.posCount, ihl, ihr]; omega
  | or l r ihl ihr => simp only [SForm.posCount, ihl, ihr]; omega

lemma SForm.posCount_ge_card_inter_posVars {k : Nat} (K : Finset (Fin k)) (F : SForm k) :
    (K ∩ F.posVars).card ≤ F.posCount K := by
  induction F with
  | const _ => simp [SForm.posVars, SForm.posCount]
  | lit j pol =>
    cases pol with
    | false => simp [SForm.posVars, SForm.posCount]
    | true =>
      by_cases hj : j ∈ K
      · have heq : K ∩ {j} = {j} := by ext x; simp [hj]
        simp [SForm.posVars, SForm.posCount, heq, hj]
      · have heq : K ∩ {j} = ∅ := by ext x; simp; intro h1 h2; subst h2; exact hj h1
        simp [SForm.posVars, SForm.posCount, heq, hj]
  | and l r ihl ihr =>
    simp only [SForm.posVars, SForm.posCount, Finset.inter_union_distrib_left]
    calc (K ∩ l.posVars ∪ K ∩ r.posVars).card
        ≤ (K ∩ l.posVars).card + (K ∩ r.posVars).card := Finset.card_union_le _ _
      _ ≤ l.posCount K + r.posCount K := Nat.add_le_add ihl ihr
  | or l r ihl ihr =>
    simp only [SForm.posVars, SForm.posCount, Finset.inter_union_distrib_left]
    calc (K ∩ l.posVars ∪ K ∩ r.posVars).card
        ≤ (K ∩ l.posVars).card + (K ∩ r.posVars).card := Finset.card_union_le _ _
      _ ≤ l.posCount K + r.posCount K := Nat.add_le_add ihl ihr

def stepForm {k : Nat} (fs : List (SForm k)) (g : Gate) : SForm k :=
  match g.op, g.inputs with
  | .not, [] => .const true
  | .not, a :: _ => (fs.getD a (.const false)).neg
  | .and, [] => .const true
  | .and, [a] => fs.getD a (.const false)
  | .and, a :: b :: _ => .and (fs.getD a (.const false)) (fs.getD b (.const false))
  | .or, [] => .const false
  | .or, [a] => fs.getD a (.const false)
  | .or, a :: b :: _ => .or (fs.getD a (.const false)) (fs.getD b (.const false))
  | _, _ => .const false

lemma getD_append_singleton {α : Type*} (l : List α) (x d : α) (i : Nat) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  simp only [List.getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hnone : ([x] : List α)[i - l.length]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [hnone]; rfl

lemma mark_singleton_and {α : Type*} [DecidableEq α] (a b c d : Finset α) :
    ((a, b), (c, d)) = ((a ∪ ∅, b ∪ ∅), ((c ∪ ∅) ∪ ((a ∩ ∅) ∪ (b ∩ ∅)), d ∪ ∅)) := by
  simp

lemma mark_singleton_or {α : Type*} [DecidableEq α] (a b c d : Finset α) :
    ((a, b), (c, d)) = ((a ∪ ∅, b ∪ ∅), (c ∪ ∅, (d ∪ ∅) ∪ ((a ∩ ∅) ∪ (b ∩ ∅)))) := by
  simp

lemma unfold_circuit {k : Nat} (D : Circuit) (hfit : FanInTwo D) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∃ F : SForm k,
      (∀ Y : Finset (Fin k),
        F.eval Y = (D.wires (List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true])).getD D.output false) ∧
      (∀ J : Finset (Fin k),
        (F.posCount J, F.negCount J) =
          ((D.gates.foldl (fun (zs : List (Nat × Nat)) g =>
            let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
              let z := zs.getD j (0, 0)
              (acc.1 + z.1, acc.2 + z.2)) (0, 0)
            let h := (g.inputs.head?.map (fun j => zs.getD j (0, 0))).getD (0, 0)
            zs ++ [if g.op = GateOp.not then (h.2, h.1) else ab])
            (List.ofFn (fun j : Fin k => ((if j ∈ J then 1 else 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)])).getD D.output (0, 0))) ∧
      F.markTuple =
        (let V := Finset (Fin k)
         let Z : (V × V) × (V × V) := ((∅, ∅), (∅, ∅))
         let xs := List.ofFn (fun j : Fin k => ((({j}, ∅), (∅, ∅)) : (V × V) × (V × V))) ++ [Z, Z]
         let ws := D.gates.foldl (fun (ts : List ((V × V) × (V × V))) g =>
           let a := (g.inputs.head?.map (fun j => ts.getD j Z)).getD Z
           let b := (g.inputs[1]?.map (fun j => ts.getD j Z)).getD Z
           let cross := (a.1.1 ∩ b.1.2) ∪ (a.1.2 ∩ b.1.1)
           let u := a.2.1 ∪ b.2.1
           let v := a.2.2 ∪ b.2.2
           ts ++ [if g.op = GateOp.not then ((a.1.2, a.1.1), (a.2.2, a.2.1))
             else ((a.1.1 ∪ b.1.1, a.1.2 ∪ b.1.2),
               if g.op = GateOp.and then (u ∪ cross, v) else (u, v ∪ cross))]) xs
         ws.getD D.output Z) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let V := Finset (Fin k)
  let Z : (V × V) × (V × V) := ((∅, ∅), (∅, ∅))
  let stepW : List Bool → Gate → List Bool := fun w g =>
    w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
  let stepC : List (Nat × Nat) → Gate → List (Nat × Nat) := fun zs g =>
    let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
      let z := zs.getD j (0, 0)
      (acc.1 + z.1, acc.2 + z.2)) (0, 0)
    let h := (g.inputs.head?.map (fun j => zs.getD j (0, 0))).getD (0, 0)
    zs ++ [if g.op = GateOp.not then (h.2, h.1) else ab]
  let stepM : List ((V × V) × (V × V)) → Gate → List ((V × V) × (V × V)) := fun ts g =>
    let a := (g.inputs.head?.map (fun j => ts.getD j Z)).getD Z
    let b := (g.inputs[1]?.map (fun j => ts.getD j Z)).getD Z
    let cross := (a.1.1 ∩ b.1.2) ∪ (a.1.2 ∩ b.1.1)
    let u := a.2.1 ∪ b.2.1
    let v := a.2.2 ∪ b.2.2
    ts ++ [if g.op = GateOp.not then ((a.1.2, a.1.1), (a.2.2, a.2.1))
      else ((a.1.1 ∪ b.1.1, a.1.2 ∪ b.1.2),
        if g.op = GateOp.and then (u ∪ cross, v) else (u, v ∪ cross))]
  let stepF : List (SForm k) → Gate → List (SForm k) := fun fs g =>
    fs ++ [stepForm fs g]
  have hgen : ∀ (gs : List Gate) (fs : List (SForm k))
      (zs : Finset (Fin k) → List (Nat × Nat))
      (ws : Finset (Fin k) → List Bool)
      (ts : List ((V × V) × (V × V))),
      (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ J, fs.length = (zs J).length) →
      (∀ Y, fs.length = (ws Y).length) →
      fs.length = ts.length →
      (∀ Y i, (fs.getD i (.const false)).eval Y = (ws Y).getD i false) →
      (∀ J i, (fs.getD i (.const false)).posCount J = ((zs J).getD i (0, 0)).1 ∧
              (fs.getD i (.const false)).negCount J = ((zs J).getD i (0, 0)).2) →
      (∀ i, (fs.getD i (.const false)).markTuple = ts.getD i Z) →
      let fs' := gs.foldl stepF fs
      let ts' := gs.foldl stepM ts
      (∀ Y i, (fs'.getD i (.const false)).eval Y = (gs.foldl stepW (ws Y)).getD i false) ∧
      (∀ J i, (fs'.getD i (.const false)).posCount J = ((gs.foldl stepC (zs J)).getD i (0, 0)).1 ∧
              (fs'.getD i (.const false)).negCount J = ((gs.foldl stepC (zs J)).getD i (0, 0)).2) ∧
      (∀ i, (fs'.getD i (.const false)).markTuple = ts'.getD i Z) := by
    intro gs
    induction gs with
    | nil =>
      intro fs zs ws ts _ _ _ _ hev hcnt hmk
      exact ⟨hev, hcnt, hmk⟩
    | cons g rest ih =>
      intro fs zs ws ts hgs hlenZ hlenW hlenT hev hcnt hmk
      simp only [List.foldl_cons]
      have hg := hgs g (by simp)
      have hrest : ∀ g' ∈ rest, (g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not) ∧ g'.inputs.length ≤ 2 :=
        fun g' hg' => hgs g' (by simp [hg'])
      have hstep_ev : ∀ Y, (stepForm fs g).eval Y = g.op.eval (g.inputs.map fun i => (ws Y).getD i false) := by
        intro Y
        rcases hg.1 with hop | hop | hop
        · rcases hin : g.inputs with _ | ⟨a, _ | ⟨b, c⟩⟩
          · simp [stepForm, hop, hin, GateOp.eval, SForm.eval]
          · simp only [stepForm, hop, hin, GateOp.eval, List.map_cons, List.map_nil,
              List.all_cons, List.all_nil, id_eq, Bool.and_true]
            exact hev Y a
          · cases c with
            | nil =>
              simp only [stepForm, hop, hin, GateOp.eval, SForm.eval, List.map_cons, List.map_nil,
                List.all_cons, List.all_nil, id_eq, Bool.and_true]
              rw [hev Y a, hev Y b]
            | cons d e =>
              have hlen := hg.2
              rw [hin] at hlen
              simp at hlen
        · rcases hin : g.inputs with _ | ⟨a, _ | ⟨b, c⟩⟩
          · simp [stepForm, hop, hin, GateOp.eval, SForm.eval]
          · simp only [stepForm, hop, hin, GateOp.eval, List.map_cons, List.map_nil,
              List.any_cons, List.any_nil, id_eq, Bool.or_false]
            exact hev Y a
          · cases c with
            | nil =>
              simp only [stepForm, hop, hin, GateOp.eval, SForm.eval, List.map_cons, List.map_nil,
                List.any_cons, List.any_nil, id_eq, Bool.or_false]
              rw [hev Y a, hev Y b]
            | cons d e =>
              have hlen := hg.2
              rw [hin] at hlen
              simp at hlen
        · rcases hin : g.inputs with _ | ⟨a, t⟩
          · simp [stepForm, hop, hin, GateOp.eval, SForm.eval]
          · simp only [stepForm, hop, hin, GateOp.eval, SForm.eval_neg, List.map_cons, List.headD_cons]
            rw [hev Y a]
      have hstep_cnt : ∀ J,
          (stepForm fs g).posCount J =
            (if g.op = GateOp.not then
              ((g.inputs.head?.map (fun j => (zs J).getD j (0, 0))).getD (0, 0)).2
            else
              (g.inputs.foldl (fun (acc : Nat × Nat) j =>
                let z := (zs J).getD j (0, 0); (acc.1 + z.1, acc.2 + z.2)) (0, 0)).1) ∧
          (stepForm fs g).negCount J =
            (if g.op = GateOp.not then
              ((g.inputs.head?.map (fun j => (zs J).getD j (0, 0))).getD (0, 0)).1
            else
              (g.inputs.foldl (fun (acc : Nat × Nat) j =>
                let z := (zs J).getD j (0, 0); (acc.1 + z.1, acc.2 + z.2)) (0, 0)).2) := by
        intro J
        rcases hg.1 with hop | hop | hop
        · rcases hin : g.inputs with _ | ⟨a, _ | ⟨b, c⟩⟩
          · simp [stepForm, hop, hin, SForm.posCount, SForm.negCount]
          · simp only [stepForm, hop, hin, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil,
              Nat.zero_add]
            exact hcnt J a
          · cases c with
            | nil =>
              simp only [stepForm, hop, hin, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil,
                Nat.zero_add, SForm.posCount, SForm.negCount]
              exact ⟨by rw [(hcnt J a).1, (hcnt J b).1], by rw [(hcnt J a).2, (hcnt J b).2]⟩
            | cons d e =>
              have hlen := hg.2; rw [hin] at hlen; simp at hlen
        · rcases hin : g.inputs with _ | ⟨a, _ | ⟨b, c⟩⟩
          · simp [stepForm, hop, hin, SForm.posCount, SForm.negCount]
          · simp only [stepForm, hop, hin, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil,
              Nat.zero_add]
            exact hcnt J a
          · cases c with
            | nil =>
              simp only [stepForm, hop, hin, reduceCtorEq, ↓reduceIte, List.foldl_cons, List.foldl_nil,
                Nat.zero_add, SForm.posCount, SForm.negCount]
              exact ⟨by rw [(hcnt J a).1, (hcnt J b).1], by rw [(hcnt J a).2, (hcnt J b).2]⟩
            | cons d e =>
              have hlen := hg.2; rw [hin] at hlen; simp at hlen
        · rcases hin : g.inputs with _ | ⟨a, t⟩
          · simp [stepForm, hop, hin, SForm.posCount, SForm.negCount]
          · simp only [stepForm, hop, hin, ↓reduceIte, SForm.posCount_neg, SForm.negCount_neg,
              List.head?_cons, Option.map_some, Option.getD_some]
            exact ⟨(hcnt J a).2, (hcnt J a).1⟩
      have hstep_mk : (stepForm fs g).markTuple =
          (let a := (g.inputs.head?.map (fun j => ts.getD j Z)).getD Z
           let b := (g.inputs[1]?.map (fun j => ts.getD j Z)).getD Z
           let cross := (a.1.1 ∩ b.1.2) ∪ (a.1.2 ∩ b.1.1)
           let u := a.2.1 ∪ b.2.1
           let v := a.2.2 ∪ b.2.2
           if g.op = GateOp.not then ((a.1.2, a.1.1), (a.2.2, a.2.1))
           else ((a.1.1 ∪ b.1.1, a.1.2 ∪ b.1.2),
             if g.op = GateOp.and then (u ∪ cross, v) else (u, v ∪ cross))) := by
        rcases hg.1 with hop | hop | hop
        · rcases hin : g.inputs with _ | ⟨a, _ | ⟨b, c⟩⟩
          · simp [stepForm, hop, hin, SForm.markTuple, SForm.posVars, SForm.negVars,
              SForm.andConf, SForm.orConf, Z]
          · simp only [stepForm, hop, hin, eq_self, reduceCtorEq, ↓reduceIte, List.head?_cons,
              Option.map_some, Option.getD_some, List.getElem?_cons_succ, List.getElem?_nil,
              Option.map_none, Option.getD_none]
            rw [← hmk a]
            exact mark_singleton_and _ _ _ _
          · cases c with
            | nil =>
              simp only [stepForm, hop, hin, reduceCtorEq, ↓reduceIte, List.head?_cons,
                Option.map_some, Option.getD_some, List.getElem?_cons_succ, List.getElem?_cons_zero]
              rw [← hmk a, ← hmk b]
              simp only [SForm.markTuple, SForm.posVars, SForm.negVars, SForm.andConf, SForm.orConf]
              convert rfl
            | cons d e =>
              have hlen := hg.2; rw [hin] at hlen; simp at hlen
        · rcases hin : g.inputs with _ | ⟨a, _ | ⟨b, c⟩⟩
          · simp [stepForm, hop, hin, SForm.markTuple, SForm.posVars, SForm.negVars,
              SForm.andConf, SForm.orConf, Z]
          · simp only [stepForm, hop, hin, reduceCtorEq, ↓reduceIte, List.head?_cons,
              Option.map_some, Option.getD_some, List.getElem?_cons_succ, List.getElem?_nil,
              Option.map_none, Option.getD_none]
            rw [← hmk a]
            exact mark_singleton_or _ _ _ _
          · cases c with
            | nil =>
              simp only [stepForm, hop, hin, reduceCtorEq, ↓reduceIte, List.head?_cons,
                Option.map_some, Option.getD_some, List.getElem?_cons_succ, List.getElem?_cons_zero]
              rw [← hmk a, ← hmk b]
              simp only [SForm.markTuple, SForm.posVars, SForm.negVars, SForm.andConf, SForm.orConf]
              convert rfl
            | cons d e =>
              have hlen := hg.2; rw [hin] at hlen; simp at hlen
        · rcases hin : g.inputs with _ | ⟨a, t⟩
          · simp [stepForm, hop, hin, SForm.markTuple, SForm.posVars, SForm.negVars,
              SForm.andConf, SForm.orConf, Z]
          · simp only [stepForm, hop, hin, ↓reduceIte, List.head?_cons,
              Option.map_some, Option.getD_some]
            rw [← hmk a]
            simp [SForm.markTuple, SForm.posVars_neg, SForm.negVars_neg,
              SForm.andConf_neg, SForm.orConf_neg]
      apply ih (stepF fs g) (fun J => stepC (zs J) g) (fun Y => stepW (ws Y) g) (stepM ts g) hrest
      · intro J; simp [stepF, stepC, hlenZ J]
      · intro Y; simp [stepF, stepW, hlenW Y]
      · simp [stepF, stepM, hlenT]
      · intro Y i
        simp only [stepF, stepW, getD_append_singleton, hlenW Y]
        by_cases h1 : i < (ws Y).length
        · rw [if_pos h1, if_pos h1]; exact hev Y i
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : i = (ws Y).length
          · rw [if_pos h2, if_pos h2]; exact hstep_ev Y
          · rw [if_neg h2, if_neg h2]; rfl
      · intro J i
        simp only [stepF, stepC, getD_append_singleton, hlenZ J]
        by_cases h1 : i < (zs J).length
        · rw [if_pos h1, if_pos h1]; exact hcnt J i
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : i = (zs J).length
          · rw [if_pos h2, if_pos h2]
            by_cases hnot : g.op = GateOp.not
            · rw [if_pos hnot]
              have hc := hstep_cnt J
              rw [if_pos hnot, if_pos hnot] at hc
              exact hc
            · rw [if_neg hnot]
              have hc := hstep_cnt J
              rw [if_neg hnot, if_neg hnot] at hc
              exact hc
          · rw [if_neg h2, if_neg h2]; exact ⟨rfl, rfl⟩
      · intro i
        simp only [stepF, stepM, getD_append_singleton, hlenT]
        by_cases h1 : i < ts.length
        · rw [if_pos h1, if_pos h1]; exact hmk i
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : i = ts.length
          · rw [if_pos h2, if_pos h2]; exact hstep_mk
          · rw [if_neg h2, if_neg h2]; rfl
  let fs0 : List (SForm k) := List.ofFn (fun j : Fin k => SForm.lit j true) ++ [.const false, .const true]
  let zs0 : Finset (Fin k) → List (Nat × Nat) := fun J =>
    List.ofFn (fun j : Fin k => ((if j ∈ J then 1 else 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)]
  let ws0 : Finset (Fin k) → List Bool := fun Y =>
    List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true]
  let ts0 : List ((V × V) × (V × V)) :=
    List.ofFn (fun j : Fin k => ((({j}, ∅), (∅, ∅)) : (V × V) × (V × V))) ++ [Z, Z]
  have hgs : ∀ g ∈ D.gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have h := hfit g hg
    exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h.1, h.2⟩
  have hbase := hgen D.gates fs0 zs0 ws0 ts0 hgs
    (fun J => by simp [fs0, zs0])
    (fun Y => by simp [fs0, ws0])
    (by simp [fs0, ts0])
    (fun Y i => by
      simp only [fs0, ws0, List.getD, List.getElem?_append, List.length_ofFn]
      by_cases h1 : i < k
      · rw [if_pos h1, if_pos h1]; simp [h1, SForm.eval]
      · rw [if_neg h1, if_neg h1]
        rcases i - k with _ | _ | m
        · rfl
        · rfl
        · have hf1 : ([SForm.const false, SForm.const true] : List (SForm k))[m + 2]? = none :=
            List.getElem?_eq_none (Nat.le_add_left 2 m)
          have hf2 : ([false, true] : List Bool)[m + 2]? = none :=
            List.getElem?_eq_none (Nat.le_add_left 2 m)
          rw [hf1, hf2]; rfl)
    (fun J i => by
      simp only [fs0, zs0, List.getD, List.getElem?_append, List.length_ofFn]
      by_cases h1 : i < k
      · rw [if_pos h1, if_pos h1]; simp [h1, SForm.posCount, SForm.negCount]
      · rw [if_neg h1, if_neg h1]
        rcases i - k with _ | _ | m
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · have hf1 : ([SForm.const false, SForm.const true] : List (SForm k))[m + 2]? = none :=
            List.getElem?_eq_none (Nat.le_add_left 2 m)
          have hf2 : ([(0, 0), (0, 0)] : List (Nat × Nat))[m + 2]? = none :=
            List.getElem?_eq_none (Nat.le_add_left 2 m)
          rw [hf1, hf2]; exact ⟨rfl, rfl⟩)
    (fun i => by
      simp only [fs0, ts0, List.getD, List.getElem?_append, List.length_ofFn]
      by_cases h1 : i < k
      · rw [if_pos h1, if_pos h1]
        simp [h1, SForm.markTuple, SForm.posVars, SForm.negVars, SForm.andConf, SForm.orConf]
      · rw [if_neg h1, if_neg h1]
        rcases i - k with _ | _ | m
        · rfl
        · rfl
        · have hf1 : ([SForm.const false, SForm.const true] : List (SForm k))[m + 2]? = none :=
            List.getElem?_eq_none (Nat.le_add_left 2 m)
          have hf2 : ([Z, Z] : List ((V × V) × (V × V)))[m + 2]? = none :=
            List.getElem?_eq_none (Nat.le_add_left 2 m)
          rw [hf1, hf2]; rfl)
  refine ⟨(D.gates.foldl stepF fs0).getD D.output (.const false), ?_, ?_, ?_⟩
  · intro Y; exact hbase.1 Y D.output
  · intro J; exact Prod.ext (hbase.2.1 J D.output).1 (hbase.2.1 J D.output).2
  · exact hbase.2.2 D.output

lemma SForm.eval_mono_vars {k : Nat} (F : SForm k) {Y1 Y2 : Finset (Fin k)}
    (hpos : ∀ j ∈ F.posVars, j ∈ Y1 → j ∈ Y2)
    (hneg : ∀ j ∈ F.negVars, j ∈ Y2 → j ∈ Y1) :
    F.eval Y1 = true → F.eval Y2 = true := by
  induction F with
  | const b => exact id
  | lit j pol =>
    cases pol with
    | true =>
      simp only [SForm.eval, ↓reduceIte, decide_eq_true_eq]
      exact hpos j (by simp [SForm.posVars])
    | false =>
      simp only [SForm.eval, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
        decide_eq_false_iff_not]
      intro h1 h2
      exact h1 (hneg j (by simp [SForm.negVars]) h2)
  | and l r ihl ihr =>
    simp only [SForm.eval, Bool.and_eq_true]
    intro ⟨hl, hr⟩
    refine ⟨ihl (fun j hj => hpos j (by simp [SForm.posVars, hj]))
                (fun j hj => hneg j (by simp [SForm.negVars, hj])) hl,
            ihr (fun j hj => hpos j (by simp [SForm.posVars, hj]))
                (fun j hj => hneg j (by simp [SForm.negVars, hj])) hr⟩
  | or l r ihl ihr =>
    simp only [SForm.eval, Bool.or_eq_true]
    intro h
    rcases h with hl | hr
    · exact Or.inl (ihl (fun j hj => hpos j (by simp [SForm.posVars, hj]))
                        (fun j hj => hneg j (by simp [SForm.negVars, hj])) hl)
    · exact Or.inr (ihr (fun j hj => hpos j (by simp [SForm.posVars, hj]))
                        (fun j hj => hneg j (by simp [SForm.negVars, hj])) hr)

def SForm.repNeg {k : Nat} (J : Finset (Fin k)) (c : Bool) : SForm k → SForm k
  | .const b => .const b
  | .lit j pol => if pol = false ∧ j ∈ J then .const c else .lit j pol
  | .and l r => .and (l.repNeg J c) (r.repNeg J c)
  | .or l r => .or (l.repNeg J c) (r.repNeg J c)

lemma SForm.posCount_repNeg {k : Nat} (J : Finset (Fin k)) (c : Bool) (F : SForm k) :
    (F.repNeg J c).posCount J = F.posCount J := by
  induction F with
  | const _ => rfl
  | lit j pol =>
    cases pol with
    | true => simp [SForm.repNeg, SForm.posCount]
    | false =>
      simp only [SForm.repNeg, true_and, SForm.posCount, Bool.false_eq_true, false_and, ↓reduceIte]
      split_ifs <;> simp [SForm.posCount]
  | and l r ihl ihr => simp [SForm.repNeg, SForm.posCount, ihl, ihr]
  | or l r ihl ihr => simp [SForm.repNeg, SForm.posCount, ihl, ihr]

lemma SForm.negVars_repNeg_disjoint {k : Nat} (J : Finset (Fin k)) (c : Bool) (F : SForm k) :
    Disjoint (F.repNeg J c).negVars J := by
  induction F with
  | const _ => simp [SForm.repNeg, SForm.negVars]
  | lit j pol =>
    cases pol with
    | true => simp [SForm.repNeg, SForm.negVars]
    | false =>
      by_cases hj : j ∈ J
      · simp [SForm.repNeg, SForm.negVars, hj]
      · simp [SForm.repNeg, SForm.negVars, hj]
  | and l r ihl ihr =>
    simp only [SForm.repNeg, SForm.negVars]
    exact Finset.disjoint_union_left.mpr ⟨ihl, ihr⟩
  | or l r ihl ihr =>
    simp only [SForm.repNeg, SForm.negVars]
    exact Finset.disjoint_union_left.mpr ⟨ihl, ihr⟩

lemma SForm.eval_imp_repTrue {k : Nat} (J : Finset (Fin k)) (F : SForm k) (Y : Finset (Fin k)) :
    F.eval Y = true → (F.repNeg J true).eval Y = true := by
  induction F with
  | const _ => exact id
  | lit j pol =>
    cases pol with
    | true => simp [SForm.repNeg]
    | false =>
      by_cases hj : j ∈ J
      · simp [SForm.repNeg, hj, SForm.eval]
      · simp [SForm.repNeg, hj]
  | and l r ihl ihr =>
    simp only [SForm.repNeg, SForm.eval, Bool.and_eq_true]
    exact fun ⟨h1, h2⟩ => ⟨ihl h1, ihr h2⟩
  | or l r ihl ihr =>
    simp only [SForm.repNeg, SForm.eval, Bool.or_eq_true]
    exact fun h => h.elim (fun h1 => Or.inl (ihl h1)) (fun h2 => Or.inr (ihr h2))

lemma SForm.eval_false_imp_repFalse {k : Nat} (J : Finset (Fin k)) (F : SForm k) (Y : Finset (Fin k)) :
    F.eval Y = false → (F.repNeg J false).eval Y = false := by
  induction F with
  | const _ => exact id
  | lit j pol =>
    cases pol with
    | true => simp [SForm.repNeg]
    | false =>
      by_cases hj : j ∈ J
      · simp [SForm.repNeg, hj, SForm.eval]
      · simp [SForm.repNeg, hj]
  | and l r ihl ihr =>
    simp only [SForm.repNeg, SForm.eval, Bool.and_eq_false_iff]
    exact fun h => h.elim (fun h1 => Or.inl (ihl h1)) (fun h2 => Or.inr (ihr h2))
  | or l r ihl ihr =>
    simp only [SForm.repNeg, SForm.eval, Bool.or_eq_false_iff]
    exact fun ⟨h1, h2⟩ => ⟨ihl h1, ihr h2⟩

lemma SForm.repTrue_exists_sub {k : Nat} (J U : Finset (Fin k)) (hUJ : Disjoint U J) (F : SForm k)
    (hconf : Disjoint J F.andConf) :
    ∀ S ⊆ J, (F.repNeg J true).eval (U ∪ S) = true → ∃ S' ⊆ S, F.eval (U ∪ S') = true := by
  induction F with
  | const b =>
    intro S _ h; exact ⟨S, Finset.Subset.rfl, h⟩
  | lit j pol =>
    intro S _ h
    cases pol with
    | true => exact ⟨S, Finset.Subset.rfl, by simpa [SForm.repNeg] using h⟩
    | false =>
      by_cases hj : j ∈ J
      · refine ⟨∅, Finset.empty_subset _, ?_⟩
        have hjU : j ∉ U := Finset.disjoint_right.mp hUJ hj
        simp [SForm.eval, hjU]
      · exact ⟨S, Finset.Subset.rfl, by simpa [SForm.repNeg, hj] using h⟩
  | and l r ihl ihr =>
    intro S hSJ h
    simp only [SForm.repNeg, SForm.eval, Bool.and_eq_true] at h
    have hcl : Disjoint J l.andConf :=
      Finset.disjoint_of_subset_right (by intro x hx; simp [SForm.andConf, hx]) hconf
    have hcr : Disjoint J r.andConf :=
      Finset.disjoint_of_subset_right (by intro x hx; simp [SForm.andConf, hx]) hconf
    obtain ⟨S1, hS1S, h1⟩ := ihl hcl S hSJ h.1
    obtain ⟨S2, hS2S, h2⟩ := ihr hcr S hSJ h.2
    let S' := (S1 ∩ l.posVars) ∪ (S2 ∩ r.posVars)
    refine ⟨S', Finset.union_subset
      (Finset.Subset.trans Finset.inter_subset_left hS1S)
      (Finset.Subset.trans Finset.inter_subset_left hS2S), ?_⟩
    simp only [SForm.eval, Bool.and_eq_true]
    refine ⟨SForm.eval_mono_vars l ?_ ?_ h1, SForm.eval_mono_vars r ?_ ?_ h2⟩
    · intro j hj hmem
      simp only [Finset.mem_union] at hmem ⊢
      rcases hmem with hU | hS1
      · exact Or.inl hU
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hS1, hj⟩))
    · intro j hj hmem
      simp only [Finset.mem_union] at hmem ⊢
      rcases hmem with hU | hS'
      · exact Or.inl hU
      · rcases Finset.mem_union.mp hS' with hA | hB
        · exact Or.inr (Finset.mem_inter.mp hA).1
        · exfalso
          have hB' := Finset.mem_inter.mp hB
          have hjJ : j ∈ J := hSJ (hS2S hB'.1)
          have hjC : j ∈ (SForm.and l r).andConf := by
            simp [SForm.andConf, hj, hB'.2]
          exact Finset.disjoint_left.mp hconf hjJ hjC
    · intro j hj hmem
      simp only [Finset.mem_union] at hmem ⊢
      rcases hmem with hU | hS2
      · exact Or.inl hU
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hS2, hj⟩))
    · intro j hj hmem
      simp only [Finset.mem_union] at hmem ⊢
      rcases hmem with hU | hS'
      · exact Or.inl hU
      · rcases Finset.mem_union.mp hS' with hA | hB
        · exfalso
          have hA' := Finset.mem_inter.mp hA
          have hjJ : j ∈ J := hSJ (hS1S hA'.1)
          have hjC : j ∈ (SForm.and l r).andConf := by
            simp [SForm.andConf, hj, hA'.2]
          exact Finset.disjoint_left.mp hconf hjJ hjC
        · exact Or.inr (Finset.mem_inter.mp hB).1
  | or l r ihl ihr =>
    intro S hSJ h
    simp only [SForm.repNeg, SForm.eval, Bool.or_eq_true] at h
    have hcl : Disjoint J l.andConf :=
      Finset.disjoint_of_subset_right (by intro x hx; simp [SForm.andConf, hx]) hconf
    have hcr : Disjoint J r.andConf :=
      Finset.disjoint_of_subset_right (by intro x hx; simp [SForm.andConf, hx]) hconf
    rcases h with hl | hr
    · obtain ⟨S1, hS1S, h1⟩ := ihl hcl S hSJ hl
      exact ⟨S1, hS1S, by simp [SForm.eval, h1]⟩
    · obtain ⟨S2, hS2S, h2⟩ := ihr hcr S hSJ hr
      exact ⟨S2, hS2S, by simp [SForm.eval, h2]⟩

lemma SForm.repFalse_exists_sup {k : Nat} (J U : Finset (Fin k)) (F : SForm k)
    (hconf : Disjoint J F.orConf) :
    ∀ S ⊆ J, (F.repNeg J false).eval (U ∪ S) = false → ∃ S', S ⊆ S' ∧ S' ⊆ J ∧ F.eval (U ∪ S') = false := by
  induction F with
  | const b =>
    intro S hSJ h; exact ⟨S, Finset.Subset.rfl, hSJ, h⟩
  | lit j pol =>
    intro S hSJ h
    cases pol with
    | true => exact ⟨S, Finset.Subset.rfl, hSJ, by simpa [SForm.repNeg] using h⟩
    | false =>
      by_cases hj : j ∈ J
      · refine ⟨J, hSJ, Finset.Subset.rfl, ?_⟩
        simp [SForm.eval, hj]
      · exact ⟨S, Finset.Subset.rfl, hSJ, by simpa [SForm.repNeg, hj] using h⟩
  | and l r ihl ihr =>
    intro S hSJ h
    simp only [SForm.repNeg, SForm.eval, Bool.and_eq_false_iff] at h
    have hcl : Disjoint J l.orConf :=
      Finset.disjoint_of_subset_right (by intro x hx; simp [SForm.orConf, hx]) hconf
    have hcr : Disjoint J r.orConf :=
      Finset.disjoint_of_subset_right (by intro x hx; simp [SForm.orConf, hx]) hconf
    rcases h with hl | hr
    · obtain ⟨S1, hSS1, hS1J, h1⟩ := ihl hcl S hSJ hl
      exact ⟨S1, hSS1, hS1J, by simp [SForm.eval, h1]⟩
    · obtain ⟨S2, hSS2, hS2J, h2⟩ := ihr hcr S hSJ hr
      exact ⟨S2, hSS2, hS2J, by simp [SForm.eval, h2]⟩
  | or l r ihl ihr =>
    intro S hSJ h
    simp only [SForm.repNeg, SForm.eval, Bool.or_eq_false_iff] at h
    have hcl : Disjoint J l.orConf :=
      Finset.disjoint_of_subset_right (by intro x hx; simp [SForm.orConf, hx]) hconf
    have hcr : Disjoint J r.orConf :=
      Finset.disjoint_of_subset_right (by intro x hx; simp [SForm.orConf, hx]) hconf
    obtain ⟨S1, hSS1, hS1J, h1⟩ := ihl hcl S hSJ h.1
    obtain ⟨S2, hSS2, hS2J, h2⟩ := ihr hcr S hSJ h.2
    let S' := S ∪ (S1 ∩ l.negVars) ∪ (S2 ∩ r.negVars)
    have hSS' : S ⊆ S' := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have hS'J : S' ⊆ J := Finset.union_subset
      (Finset.union_subset hSJ (Finset.Subset.trans Finset.inter_subset_left hS1J))
      (Finset.Subset.trans Finset.inter_subset_left hS2J)
    refine ⟨S', hSS', hS'J, ?_⟩
    simp only [SForm.eval, Bool.or_eq_false_iff]
    constructor
    · cases hlv : l.eval (U ∪ S') with
      | false => rfl
      | true =>
        exfalso
        have hlt : l.eval (U ∪ S1) = true := SForm.eval_mono_vars l ?_ ?_ hlv
        · rw [h1] at hlt; exact absurd hlt (by decide)
        · intro j hj hmem
          simp only [Finset.mem_union] at hmem ⊢
          rcases hmem with hU | hS'
          · exact Or.inl hU
          · rcases Finset.mem_union.mp hS' with hA | hB
            · rcases Finset.mem_union.mp hA with hS | h1n
              · exact Or.inr (hSS1 hS)
              · exact Or.inr (Finset.mem_inter.mp h1n).1
            · exfalso
              have hB' := Finset.mem_inter.mp hB
              have hjJ : j ∈ J := hS2J hB'.1
              have hjC : j ∈ (SForm.or l r).orConf := by
                simp [SForm.orConf, hj, hB'.2]
              exact Finset.disjoint_left.mp hconf hjJ hjC
        · intro j hj hmem
          simp only [Finset.mem_union] at hmem ⊢
          rcases hmem with hU | hS1
          · exact Or.inl hU
          · exact Or.inr (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hS1, hj⟩)))
    · cases hrv : r.eval (U ∪ S') with
      | false => rfl
      | true =>
        exfalso
        have hrt : r.eval (U ∪ S2) = true := SForm.eval_mono_vars r ?_ ?_ hrv
        · rw [h2] at hrt; exact absurd hrt (by decide)
        · intro j hj hmem
          simp only [Finset.mem_union] at hmem ⊢
          rcases hmem with hU | hS'
          · exact Or.inl hU
          · rcases Finset.mem_union.mp hS' with hA | hB
            · rcases Finset.mem_union.mp hA with hS | h1n
              · exact Or.inr (hSS2 hS)
              · exfalso
                have h1n' := Finset.mem_inter.mp h1n
                have hjJ : j ∈ J := hS1J h1n'.1
                have hjC : j ∈ (SForm.or l r).orConf := by
                  simp [SForm.orConf, hj, h1n'.2]
                exact Finset.disjoint_left.mp hconf hjJ hjC
            · exact Or.inr (Finset.mem_inter.mp hB).1
        · intro j hj hmem
          simp only [Finset.mem_union] at hmem ⊢
          rcases hmem with hU | hS2
          · exact Or.inl hU
          · exact Or.inr (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hS2, hj⟩))

lemma mono_eval_sub {k : Nat} (J U : Finset (Fin k)) (M : SForm k) (hmono : Disjoint M.negVars J)
    {S1 S2 : Finset (Fin k)} (hS12 : S1 ⊆ S2) (hS2J : S2 ⊆ J) :
    M.eval (U ∪ S1) = true → M.eval (U ∪ S2) = true := by
  apply SForm.eval_mono_vars M
  · intro j _ hmem
    exact Finset.union_subset_union_right hS12 hmem
  · intro j hj hmem
    simp only [Finset.mem_union] at hmem ⊢
    rcases hmem with hU | hS2
    · exact Or.inl hU
    · exact absurd (hS2J hS2) (Finset.disjoint_left.mp hmono hj)

lemma mono_pq_bound {k : Nat} (J U : Finset (Fin k)) (hUJ : Disjoint U J) (M : SForm k) :
    Disjoint M.negVars J →
    ∀ p q : Nat,
      (∀ S ⊆ J, S.card < p → M.eval (U ∪ S) = false) →
      (∀ R ⊆ J, R.card < q → M.eval (U ∪ (J \ R)) = true) →
      p * q ≤ M.posCount J := by
  classical
  induction M with
  | const b =>
    intro _ p q hp hq
    cases b with
    | false =>
      cases q with
      | zero => simp
      | succ q' =>
        have h := hq ∅ (Finset.empty_subset _) (by simp)
        simp [SForm.eval] at h
    | true =>
      cases p with
      | zero => simp
      | succ p' =>
        have h := hp ∅ (Finset.empty_subset _) (by simp)
        simp [SForm.eval] at h
  | lit j pol =>
    intro hmono p q hp hq
    by_cases hjJ : j ∈ J
    · cases pol with
      | false =>
        exfalso
        exact Finset.disjoint_left.mp hmono (by simp [SForm.negVars]) hjJ
      | true =>
        have hp1 : p ≤ 1 := by
          by_contra hgt
          have h := hp {j} (Finset.singleton_subset_iff.mpr hjJ) (by simp; omega)
          simp [SForm.eval] at h
        have hq1 : q ≤ 1 := by
          by_contra hgt
          have hjU : j ∉ U := Finset.disjoint_right.mp hUJ hjJ
          have h := hq {j} (Finset.singleton_subset_iff.mpr hjJ) (by simp; omega)
          simp [SForm.eval, hjU] at h
        simp only [SForm.posCount, hjJ, and_self, ↓reduceIte]
        nlinarith
    · have heq : ∀ S ⊆ J, (SForm.lit j pol).eval (U ∪ S) = (SForm.lit j pol).eval U := by
        intro S hSJ
        have hjS : j ∉ S := fun h => hjJ (hSJ h)
        cases pol <;> simp [SForm.eval, hjS]
      cases hv : (SForm.lit j pol).eval U with
      | false =>
        cases q with
        | zero => simp
        | succ q' =>
          have h := hq ∅ (Finset.empty_subset _) (by simp)
          rw [heq (J \ ∅) Finset.sdiff_subset, hv] at h
          exact absurd h (by decide)
      | true =>
        cases p with
        | zero => simp
        | succ p' =>
          have h := hp ∅ (Finset.empty_subset _) (by simp)
          rw [heq ∅ (Finset.empty_subset _), hv] at h
          exact absurd h (by decide)
  | and l r ihl ihr =>
    intro hmono p q hp hq
    have hml : Disjoint l.negVars J :=
      Finset.disjoint_of_subset_left (by intro x hx; simp [SForm.negVars, hx]) hmono
    have hmr : Disjoint r.negVars J :=
      Finset.disjoint_of_subset_left (by intro x hx; simp [SForm.negVars, hx]) hmono
    have hql : ∀ R ⊆ J, R.card < q → l.eval (U ∪ (J \ R)) = true := by
      intro R hRJ hRc
      have h := hq R hRJ hRc
      simp [SForm.eval] at h; exact h.1
    have hqr : ∀ R ⊆ J, R.card < q → r.eval (U ∪ (J \ R)) = true := by
      intro R hRJ hRc
      have h := hq R hRJ hRc
      simp [SForm.eval] at h; exact h.2
    let Ll := (J.powerset.filter (fun S => l.eval (U ∪ S) = true)).image Finset.card
    let Lr := (J.powerset.filter (fun S => r.eval (U ∪ S) = true)).image Finset.card
    by_cases hle : Ll.Nonempty
    · by_cases hre : Lr.Nonempty
      · let p1 := Ll.min' hle
        let p2 := Lr.min' hre
        have hp1m : p1 ∈ Ll := Finset.min'_mem Ll hle
        have hp2m : p2 ∈ Lr := Finset.min'_mem Lr hre
        obtain ⟨S1, hS1f, hS1c⟩ := Finset.mem_image.mp hp1m
        obtain ⟨S2, hS2f, hS2c⟩ := Finset.mem_image.mp hp2m
        have hS1p := Finset.mem_filter.mp hS1f
        have hS2p := Finset.mem_filter.mp hS2f
        have hS1J : S1 ⊆ J := Finset.mem_powerset.mp hS1p.1
        have hS2J : S2 ⊆ J := Finset.mem_powerset.mp hS2p.1
        have hp_le : p ≤ p1 + p2 := by
          by_contra hgt
          have hcard : (S1 ∪ S2).card < p := by
            have := Finset.card_union_le S1 S2
            omega
          have hfalse := hp (S1 ∪ S2) (Finset.union_subset hS1J hS2J) hcard
          have h1t : l.eval (U ∪ (S1 ∪ S2)) = true :=
            mono_eval_sub J U l hml Finset.subset_union_left (Finset.union_subset hS1J hS2J) hS1p.2
          have h2t : r.eval (U ∪ (S1 ∪ S2)) = true :=
            mono_eval_sub J U r hmr Finset.subset_union_right (Finset.union_subset hS1J hS2J) hS2p.2
          simp [SForm.eval, h1t, h2t] at hfalse
        have hpl : ∀ S ⊆ J, S.card < p1 → l.eval (U ∪ S) = false := by
          intro S hSJ hSc
          cases hv : l.eval (U ∪ S) with
          | false => rfl
          | true =>
            exfalso
            have hmem : S.card ∈ Ll :=
              Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSJ, hv⟩, rfl⟩
            have hmin := Finset.min'_le Ll S.card hmem
            omega
        have hpr : ∀ S ⊆ J, S.card < p2 → r.eval (U ∪ S) = false := by
          intro S hSJ hSc
          cases hv : r.eval (U ∪ S) with
          | false => rfl
          | true =>
            exfalso
            have hmem : S.card ∈ Lr :=
              Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSJ, hv⟩, rfl⟩
            have hmin := Finset.min'_le Lr S.card hmem
            omega
        have hb1 := ihl hml p1 q hpl hql
        have hb2 := ihr hmr p2 q hpr hqr
        simp only [SForm.posCount]
        calc p * q ≤ (p1 + p2) * q := Nat.mul_le_mul_right q hp_le
          _ = p1 * q + p2 * q := Nat.add_mul p1 p2 q
          _ ≤ l.posCount J + r.posCount J := Nat.add_le_add hb1 hb2
      · cases q with
        | zero => simp
        | succ q' =>
          exfalso
          have ht := hqr ∅ (Finset.empty_subset _) (by simp)
          have hmem : (J \ ∅).card ∈ Lr :=
            Finset.mem_image.mpr ⟨J \ ∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ht⟩, rfl⟩
          exact hre ⟨_, hmem⟩
    · cases q with
      | zero => simp
      | succ q' =>
        exfalso
        have ht := hql ∅ (Finset.empty_subset _) (by simp)
        have hmem : (J \ ∅).card ∈ Ll :=
          Finset.mem_image.mpr ⟨J \ ∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ht⟩, rfl⟩
        exact hle ⟨_, hmem⟩
  | or l r ihl ihr =>
    intro hmono p q hp hq
    have hml : Disjoint l.negVars J :=
      Finset.disjoint_of_subset_left (by intro x hx; simp [SForm.negVars, hx]) hmono
    have hmr : Disjoint r.negVars J :=
      Finset.disjoint_of_subset_left (by intro x hx; simp [SForm.negVars, hx]) hmono
    have hpl : ∀ S ⊆ J, S.card < p → l.eval (U ∪ S) = false := by
      intro S hSJ hSc
      have h := hp S hSJ hSc
      simp [SForm.eval] at h; exact h.1
    have hpr : ∀ S ⊆ J, S.card < p → r.eval (U ∪ S) = false := by
      intro S hSJ hSc
      have h := hp S hSJ hSc
      simp [SForm.eval] at h; exact h.2
    let Rl := (J.powerset.filter (fun R => l.eval (U ∪ (J \ R)) = false)).image Finset.card
    let Rr := (J.powerset.filter (fun R => r.eval (U ∪ (J \ R)) = false)).image Finset.card
    by_cases hle : Rl.Nonempty
    · by_cases hre : Rr.Nonempty
      · let q1 := Rl.min' hle
        let q2 := Rr.min' hre
        have hq1m : q1 ∈ Rl := Finset.min'_mem Rl hle
        have hq2m : q2 ∈ Rr := Finset.min'_mem Rr hre
        obtain ⟨R1, hR1f, hR1c⟩ := Finset.mem_image.mp hq1m
        obtain ⟨R2, hR2f, hR2c⟩ := Finset.mem_image.mp hq2m
        have hR1p := Finset.mem_filter.mp hR1f
        have hR2p := Finset.mem_filter.mp hR2f
        have hR1J : R1 ⊆ J := Finset.mem_powerset.mp hR1p.1
        have hR2J : R2 ⊆ J := Finset.mem_powerset.mp hR2p.1
        have hq_le : q ≤ q1 + q2 := by
          by_contra hgt
          have hcard : (R1 ∪ R2).card < q := by
            have := Finset.card_union_le R1 R2
            omega
          have htrue := hq (R1 ∪ R2) (Finset.union_subset hR1J hR2J) hcard
          simp only [SForm.eval, Bool.or_eq_true] at htrue
          rcases htrue with h1t | h2t
          · have h1' := mono_eval_sub J U l hml
              (Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left)
              Finset.sdiff_subset h1t
            rw [hR1p.2] at h1'; exact absurd h1' (by decide)
          · have h2' := mono_eval_sub J U r hmr
              (Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_right)
              Finset.sdiff_subset h2t
            rw [hR2p.2] at h2'; exact absurd h2' (by decide)
        have hql : ∀ R ⊆ J, R.card < q1 → l.eval (U ∪ (J \ R)) = true := by
          intro R hRJ hRc
          cases hv : l.eval (U ∪ (J \ R)) with
          | true => rfl
          | false =>
            exfalso
            have hmem : R.card ∈ Rl :=
              Finset.mem_image.mpr ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRJ, hv⟩, rfl⟩
            have hmin := Finset.min'_le Rl R.card hmem
            omega
        have hqr : ∀ R ⊆ J, R.card < q2 → r.eval (U ∪ (J \ R)) = true := by
          intro R hRJ hRc
          cases hv : r.eval (U ∪ (J \ R)) with
          | true => rfl
          | false =>
            exfalso
            have hmem : R.card ∈ Rr :=
              Finset.mem_image.mpr ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRJ, hv⟩, rfl⟩
            have hmin := Finset.min'_le Rr R.card hmem
            omega
        have hb1 := ihl hml p q1 hpl hql
        have hb2 := ihr hmr p q2 hpr hqr
        simp only [SForm.posCount]
        calc p * q ≤ p * (q1 + q2) := Nat.mul_le_mul_left p hq_le
          _ = p * q1 + p * q2 := Nat.mul_add p q1 q2
          _ ≤ l.posCount J + r.posCount J := Nat.add_le_add hb1 hb2
      · cases p with
        | zero => simp
        | succ p' =>
          exfalso
          have hf := hpr ∅ (Finset.empty_subset _) (by simp)
          have heq : J \ J = ∅ := Finset.sdiff_self J
          have hmem : J.card ∈ Rr :=
            Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by rwa [heq]⟩, rfl⟩
          exact hre ⟨_, hmem⟩
    · cases p with
      | zero => simp
      | succ p' =>
        exfalso
        have hf := hpl ∅ (Finset.empty_subset _) (by simp)
        have heq : J \ J = ∅ := Finset.sdiff_self J
        have hmem : J.card ∈ Rl :=
          Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by rwa [heq]⟩, rfl⟩
        exact hle ⟨_, hmem⟩


lemma SForm.negCount_ge_card_inter_negVars {k : Nat} (K : Finset (Fin k)) (F : SForm k) :
    (K ∩ F.negVars).card ≤ F.negCount K := by
  have h := SForm.posCount_ge_card_inter_posVars K F.neg
  rwa [SForm.posVars_neg, SForm.posCount_neg] at h

lemma SForm.andConf_sub_negVars {k : Nat} (F : SForm k) : F.andConf ⊆ F.negVars := by
  have h := SForm.orConf_sub_posVars F.neg
  rwa [SForm.orConf_neg, SForm.posVars_neg] at h

lemma SForm.orConf_sub_negVars {k : Nat} (F : SForm k) : F.orConf ⊆ F.negVars := by
  have h := SForm.andConf_sub_posVars F.neg
  rwa [SForm.andConf_neg, SForm.posVars_neg] at h

lemma SForm.negCount_add_disjoint {k : Nat} {A B : Finset (Fin k)} (hAB : Disjoint A B) (F : SForm k) :
    F.negCount (A ∪ B) = F.negCount A + F.negCount B := by
  have h := SForm.posCount_add_disjoint hAB F.neg
  rwa [SForm.posCount_neg, SForm.posCount_neg, SForm.posCount_neg] at h

lemma SForm.posCount_eq_zero_of_disjoint {k : Nat} (K : Finset (Fin k)) (F : SForm k)
    (h : Disjoint K F.posVars) : F.posCount K = 0 := by
  induction F with
  | const _ => rfl
  | lit j pol =>
    cases pol with
    | false => simp [SForm.posCount]
    | true =>
      have : j ∉ K := by
        intro hj
        exact Finset.disjoint_left.mp h hj (by simp [SForm.posVars])
      simp [SForm.posCount, this]
  | and l r ihl ihr =>
    simp only [SForm.posVars, Finset.disjoint_union_right] at h
    simp [SForm.posCount, ihl h.1, ihr h.2]
  | or l r ihl ihr =>
    simp only [SForm.posVars, Finset.disjoint_union_right] at h
    simp [SForm.posCount, ihl h.1, ihr h.2]

lemma SForm.posCount_single_pos {k : Nat} (F : SForm k) (j : Fin k) :
    0 < F.posCount {j} ↔ j ∈ F.posVars := by
  constructor
  · intro h
    by_contra hj
    have := SForm.posCount_eq_zero_of_disjoint {j} F (by simpa using hj)
    omega
  · intro hj
    have h := SForm.posCount_ge_card_inter_posVars {j} F
    have : ({j} : Finset (Fin k)) ∩ F.posVars = {j} := by ext x; simp; intro hx; subst hx; exact hj
    rw [this, Finset.card_singleton] at h
    omega

lemma SForm.negCount_single_pos {k : Nat} (F : SForm k) (j : Fin k) :
    0 < F.negCount {j} ↔ j ∈ F.negVars := by
  have h := SForm.posCount_single_pos F.neg j
  rwa [SForm.posCount_neg, SForm.posVars_neg] at h

lemma SForm.posCount_split {k : Nat} (F : SForm k) {J : Finset (Fin k)} {j : Fin k} (hj : j ∈ J) :
    F.posCount J = F.posCount {j} + F.posCount (J \ {j}) := by
  have h := SForm.posCount_add_disjoint (A := {j}) (B := J \ {j}) Finset.disjoint_sdiff F
  rw [← h, Finset.union_sdiff_of_subset (by simpa using hj)]

lemma SForm.negCount_split {k : Nat} (F : SForm k) {J : Finset (Fin k)} {j : Fin k} (hj : j ∈ J) :
    F.negCount J = F.negCount {j} + F.negCount (J \ {j}) := by
  have h := SForm.negCount_add_disjoint (A := {j}) (B := J \ {j}) Finset.disjoint_sdiff F
  rw [← h, Finset.union_sdiff_of_subset (by simpa using hj)]

lemma SForm.posCount_sum {k : Nat} (F : SForm k) (J : Finset (Fin k)) :
    F.posCount J = ∑ j ∈ J, F.posCount {j} := by
  induction J using Finset.induction_on with
  | empty => simp [SForm.posCount_eq_zero_of_disjoint]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, Finset.insert_eq]
    exact SForm.posCount_add_disjoint (by simpa using ha) F

lemma SForm.posCount_mono {k : Nat} (F : SForm k) {J K : Finset (Fin k)} (h : J ⊆ K) :
    F.posCount J ≤ F.posCount K := by
  have e := SForm.posCount_add_disjoint (A := J) (B := K \ J) Finset.disjoint_sdiff F
  rw [Finset.union_sdiff_of_subset h] at e
  omega

lemma SForm.negCount_mono {k : Nat} (F : SForm k) {J K : Finset (Fin k)} (h : J ⊆ K) :
    F.negCount J ≤ F.negCount K := by
  have e := SForm.negCount_add_disjoint (A := J) (B := K \ J) Finset.disjoint_sdiff F
  rw [Finset.union_sdiff_of_subset h] at e
  omega

lemma SForm.eval_congr_vars {k : Nat} (F : SForm k) {Y1 Y2 : Finset (Fin k)}
    (h : ∀ j, j ∈ F.posVars ∨ j ∈ F.negVars → (j ∈ Y1 ↔ j ∈ Y2)) :
    F.eval Y1 = F.eval Y2 := by
  have h12 := SForm.eval_mono_vars F (Y1 := Y1) (Y2 := Y2)
    (fun j hj hm => (h j (Or.inl hj)).mp hm) (fun j hj hm => (h j (Or.inr hj)).mpr hm)
  have h21 := SForm.eval_mono_vars F (Y1 := Y2) (Y2 := Y1)
    (fun j hj hm => (h j (Or.inl hj)).mpr hm) (fun j hj hm => (h j (Or.inr hj)).mp hm)
  cases h1 : F.eval Y1 <;> cases h2 : F.eval Y2
  · rfl
  · rw [h21 h2] at h1; exact absurd h1 (by decide)
  · rw [h12 h1] at h2; exact absurd h2 (by decide)
  · rfl

lemma SForm.conf_unique {k : Nat} (m : Fin k) (F : SForm k) :
    F.posCount {m} ≤ 1 → F.negCount {m} ≤ 1 → m ∈ F.andConf → m ∉ F.orConf := by
  induction F with
  | const _ => intro _ _ h; simp [SForm.andConf] at h
  | lit _ _ => intro _ _ h; simp [SForm.andConf] at h
  | and l r ihl ihr =>
    intro hp hn ha ho
    simp only [SForm.posCount] at hp
    simp only [SForm.negCount] at hn
    simp only [SForm.andConf, SForm.orConf, Finset.mem_union, Finset.mem_inter] at ha ho
    have lp := SForm.posCount_single_pos l m
    have ln := SForm.negCount_single_pos l m
    have rp := SForm.posCount_single_pos r m
    have rn := SForm.negCount_single_pos r m
    have lap := SForm.andConf_sub_posVars l
    have lan := SForm.andConf_sub_negVars l
    have rap := SForm.andConf_sub_posVars r
    have ran := SForm.andConf_sub_negVars r
    have lop := SForm.orConf_sub_posVars l
    have lon := SForm.orConf_sub_negVars l
    have rop := SForm.orConf_sub_posVars r
    have ron := SForm.orConf_sub_negVars r
    rcases ha with (h | h) | (h | h)
    · rcases ho with h' | h'
      · exact ihl (by omega) (by omega) h h'
      · have a1 := lp.mpr (lap h); have a2 := rp.mpr (rop h'); omega
    · rcases ho with h' | h'
      · have a1 := rp.mpr (rap h); have a2 := lp.mpr (lop h'); omega
      · exact ihr (by omega) (by omega) h h'
    · rcases ho with h' | h'
      · have a1 := rn.mpr h.2; have a2 := ln.mpr (lon h'); omega
      · have a1 := lp.mpr h.1; have a2 := rp.mpr (rop h'); omega
    · rcases ho with h' | h'
      · have a1 := rp.mpr h.2; have a2 := lp.mpr (lop h'); omega
      · have a1 := ln.mpr h.1; have a2 := rn.mpr (ron h'); omega
  | or l r ihl ihr =>
    intro hp hn ha ho
    simp only [SForm.posCount] at hp
    simp only [SForm.negCount] at hn
    simp only [SForm.andConf, SForm.orConf, Finset.mem_union, Finset.mem_inter] at ha ho
    have lp := SForm.posCount_single_pos l m
    have ln := SForm.negCount_single_pos l m
    have rp := SForm.posCount_single_pos r m
    have rn := SForm.negCount_single_pos r m
    have lap := SForm.andConf_sub_posVars l
    have lan := SForm.andConf_sub_negVars l
    have rap := SForm.andConf_sub_posVars r
    have ran := SForm.andConf_sub_negVars r
    have lop := SForm.orConf_sub_posVars l
    have rop := SForm.orConf_sub_posVars r
    rcases ha with h | h
    · have a1 := lp.mpr (lap h); have a2 := ln.mpr (lan h)
      rcases ho with (h' | h') | (h' | h')
      · exact ihl (by omega) (by omega) h h'
      · have a3 := rp.mpr (rop h'); omega
      · have a3 := rn.mpr h'.2; omega
      · have a3 := rp.mpr h'.2; omega
    · have a1 := rp.mpr (rap h); have a2 := rn.mpr (ran h)
      rcases ho with (h' | h') | (h' | h')
      · have a3 := lp.mpr (lop h'); omega
      · exact ihr (by omega) (by omega) h h'
      · have a3 := lp.mpr h'.1; omega
      · have a3 := ln.mpr h'.1; omega

lemma pin_bound {k : Nat} (F : SForm k) (A B H : Finset (Fin k)) (p q : Nat) (hAB : A ⊆ B)
    (hH_eq : H = B \ A)
    (hprot : ∀ Y, A ⊆ Y → Y ⊆ B → (((Y \ A).card < p → F.eval Y = false) ∧ ((B \ Y).card < q → F.eval Y = true)))
    (T : Finset (Fin k)) (hT_eq : T = F.andConf ∨ T = F.orConf)
    (K : Finset (Fin k)) (z : Nat)
    (hHTK : H ∩ T ⊆ K) (hKH : K ⊆ H) (hzK : z ≤ K.card) (hzp : z < p) (hKzq : K.card - z < q) :
    (p - z) * (q - (K.card - z)) ≤ F.posCount (H \ K) := by
  obtain ⟨Z, hZK, hZc⟩ := Finset.exists_subset_card_eq hzK
  let J := H \ K
  let U := A ∪ Z
  have hHA : Disjoint A H := by rw [hH_eq]; exact Finset.disjoint_sdiff
  have hAJ : Disjoint A J := Finset.disjoint_of_subset_right Finset.sdiff_subset hHA
  have hZJ : Disjoint Z J := Finset.disjoint_of_subset_left hZK Finset.sdiff_disjoint.symm
  have hUJ : Disjoint U J := Finset.disjoint_union_left.mpr ⟨hAJ, hZJ⟩
  have hAZ : Disjoint A Z := Finset.disjoint_of_subset_right (Finset.Subset.trans hZK hKH) hHA
  have hJT : Disjoint J T := by
    rw [Finset.disjoint_left]
    intro j hjJ hjT
    have hjH : j ∈ H := (Finset.mem_sdiff.mp hjJ).1
    have hjK : j ∉ K := (Finset.mem_sdiff.mp hjJ).2
    exact hjK (hHTK (by convert Finset.mem_inter.mpr ⟨hjH, hjT⟩))
  have hY_sub : ∀ S ⊆ J, A ⊆ U ∪ S ∧ U ∪ S ⊆ B := by
    intro S hSJ
    refine ⟨Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left,
            Finset.union_subset (Finset.union_subset hAB ?_) ?_⟩
    · have : Z ⊆ B \ A := by rw [← hH_eq]; exact Finset.Subset.trans hZK hKH
      exact Finset.Subset.trans this Finset.sdiff_subset
    · have : S ⊆ B \ A := by rw [← hH_eq]; exact Finset.Subset.trans hSJ Finset.sdiff_subset
      exact Finset.Subset.trans this Finset.sdiff_subset
  have hF_false : ∀ S ⊆ J, S.card < p - z → F.eval (U ∪ S) = false := by
    intro S hSJ hSc
    have hsub := hY_sub S hSJ
    have hAS : Disjoint A S := Finset.disjoint_of_subset_right hSJ hAJ
    have hZS : Disjoint Z S := Finset.disjoint_of_subset_right hSJ hZJ
    have hcard : ((U ∪ S) \ A).card < p := by
      have heq : (U ∪ S) \ A = Z ∪ S := by
        calc (U ∪ S) \ A = (A ∪ (Z ∪ S)) \ A := by rw [Finset.union_assoc]
          _ = Z ∪ S := Finset.union_sdiff_cancel_left (Finset.disjoint_union_right.mpr ⟨hAZ, hAS⟩)
      rw [heq, Finset.card_union_of_disjoint hZS, hZc]
      omega
    exact (hprot (U ∪ S) hsub.1 hsub.2).1 (by convert hcard)
  have hF_true : ∀ R ⊆ J, R.card < q - (K.card - z) → F.eval (U ∪ (J \ R)) = true := by
    intro R hRJ hRc
    have hsub := hY_sub (J \ R) Finset.sdiff_subset
    have hcard : (B \ (U ∪ (J \ R))).card < q := by
      have hdisj1 : Disjoint (K \ Z) R :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right hRJ Finset.sdiff_disjoint.symm)
      have heq : B \ (U ∪ (J \ R)) = (K \ Z) ∪ R := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, U, J]
        constructor
        · intro ⟨hxB, hxnot⟩
          push_neg at hxnot
          have hxH : x ∈ H := by rw [hH_eq]; exact Finset.mem_sdiff.mpr ⟨hxB, hxnot.1.1⟩
          by_cases hxK : x ∈ K
          · exact Or.inl ⟨hxK, hxnot.1.2⟩
          · by_cases hxR : x ∈ R
            · exact Or.inr hxR
            · exfalso; tauto
        · intro hx
          rcases hx with ⟨hxK, hxZ⟩ | hxR
          · have hxH : x ∈ H := hKH hxK
            rw [hH_eq] at hxH
            have hxBA := Finset.mem_sdiff.mp hxH
            refine ⟨hxBA.1, ?_⟩
            intro hm
            rcases hm with (hA | hZ) | hJR
            · exact hxBA.2 hA
            · exact hxZ hZ
            · exact hJR.1.2 hxK
          · have hxJ : x ∈ H \ K := hRJ hxR
            have hxH : x ∈ H := (Finset.mem_sdiff.mp hxJ).1
            have hxK : x ∉ K := (Finset.mem_sdiff.mp hxJ).2
            rw [hH_eq] at hxH
            have hxBA := Finset.mem_sdiff.mp hxH
            refine ⟨hxBA.1, ?_⟩
            intro hm
            rcases hm with (hA | hZ) | hJR
            · exact hxBA.2 hA
            · exact hxK (hZK hZ)
            · exact hJR.2 hxR
      rw [heq, Finset.card_union_of_disjoint hdisj1,
          Finset.card_sdiff, Finset.inter_eq_left.mpr hZK, hZc]
      omega
    exact (hprot (U ∪ (J \ R)) hsub.1 hsub.2).2 (by convert hcard)
  rcases hT_eq with rfl | rfl
  · let M := F.repNeg J true
    have hMp : ∀ S ⊆ J, S.card < p - z → M.eval (U ∪ S) = false := by
      intro S hSJ hSc
      cases hv : M.eval (U ∪ S) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨S', hS'S, hS't⟩ := SForm.repTrue_exists_sub J U hUJ F hJT S hSJ hv
        have hS'f := hF_false S' (Finset.Subset.trans hS'S hSJ) (lt_of_le_of_lt (Finset.card_le_card hS'S) hSc)
        rw [hS'f] at hS't; exact absurd hS't (by decide)
    have hMq : ∀ R ⊆ J, R.card < q - (K.card - z) → M.eval (U ∪ (J \ R)) = true := fun R hRJ hRc =>
      SForm.eval_imp_repTrue J F _ (hF_true R hRJ hRc)
    have hb := mono_pq_bound J U hUJ M
      (SForm.negVars_repNeg_disjoint J true F)
      (p - z) (q - (K.card - z)) hMp hMq
    rwa [SForm.posCount_repNeg] at hb
  · let M := F.repNeg J false
    have hMp : ∀ S ⊆ J, S.card < p - z → M.eval (U ∪ S) = false := fun S hSJ hSc =>
      SForm.eval_false_imp_repFalse J F _ (hF_false S hSJ hSc)
    have hMq : ∀ R ⊆ J, R.card < q - (K.card - z) → M.eval (U ∪ (J \ R)) = true := by
      intro R hRJ hRc
      cases hv : M.eval (U ∪ (J \ R)) with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨S', hSS', hS'J, hS'f⟩ :=
          SForm.repFalse_exists_sup J U F hJT (J \ R) Finset.sdiff_subset hv
        let R' := J \ S'
        have hR'R : R' ⊆ R := by
          intro x hx
          have hx' := Finset.mem_sdiff.mp hx
          by_contra hxR
          exact hx'.2 (hSS' (Finset.mem_sdiff.mpr ⟨hx'.1, hxR⟩))
        have hJR' : J \ R' = S' := Finset.sdiff_sdiff_eq_self hS'J
        have hR't := hF_true R' Finset.sdiff_subset (lt_of_le_of_lt (Finset.card_le_card hR'R) hRc)
        rw [hJR', hS'f] at hR't; exact absurd hR't (by decide)
    have hb := mono_pq_bound J U hUJ M
      (SForm.negVars_repNeg_disjoint J false F)
      (p - z) (q - (K.card - z)) hMp hMq
    rwa [SForm.posCount_repNeg] at hb

lemma tight_zero {k : Nat} (J : Finset (Fin k)) (M : SForm k) (h : M.posCount J = 0) :
    (∀ j ∈ J, M.posCount {j} ≤ 1) ∧ (∀ j ∈ J, j ∉ M.posVars) := by
  constructor
  · intro j hj
    have := SForm.posCount_mono M (Finset.singleton_subset_iff.mpr hj)
    omega
  · intro j hj hjv
    have h1 := (SForm.posCount_single_pos M j).mpr hjv
    have := SForm.posCount_mono M (Finset.singleton_subset_iff.mpr hj)
    omega

lemma mono_tight {k : Nat} (J U : Finset (Fin k)) (hUJ : Disjoint U J) (M : SForm k) :
    Disjoint M.negVars J →
    ∀ p q : Nat,
      (∀ S ⊆ J, S.card < p → M.eval (U ∪ S) = false) →
      (∀ R ⊆ J, R.card < q → M.eval (U ∪ (J \ R)) = true) →
      M.posCount J ≤ p * q →
      (∀ j ∈ J, M.posCount {j} ≤ 1) ∧
      (∀ j ∈ J, j ∈ M.posVars →
        (∃ S ⊆ J, j ∈ S ∧ S.card ≤ p ∧ M.eval (U ∪ S) = true) ∧
        (∃ R ⊆ J, j ∈ R ∧ R.card ≤ q ∧ M.eval (U ∪ (J \ R)) = false)) := by
  classical
  induction M with
  | const b =>
    intro _ p q _ _ _
    have h0 := tight_zero J (SForm.const b) rfl
    exact ⟨h0.1, fun j hj hjv => absurd hjv (h0.2 j hj)⟩
  | lit j pol =>
    intro hmono p q hp hq hP
    by_cases hjJ : j ∈ J
    · cases pol with
      | false =>
        exfalso
        exact Finset.disjoint_left.mp hmono (by simp [SForm.negVars]) hjJ
      | true =>
        have hjU : j ∉ U := Finset.disjoint_right.mp hUJ hjJ
        have hp1 : p ≤ 1 := by
          by_contra hgt
          have h := hp {j} (Finset.singleton_subset_iff.mpr hjJ) (by simp; omega)
          simp [SForm.eval] at h
        have hq1 : q ≤ 1 := by
          by_contra hgt
          have h := hq {j} (Finset.singleton_subset_iff.mpr hjJ) (by simp; omega)
          simp [SForm.eval, hjU] at h
        simp only [SForm.posCount, hjJ, and_self, ↓reduceIte] at hP
        have hp1' : p = 1 := by
          rcases Nat.lt_or_ge p 1 with h | h
          · have : p = 0 := by omega
            subst this; simp at hP
          · omega
        have hq1' : q = 1 := by
          rcases Nat.lt_or_ge q 1 with h | h
          · have : q = 0 := by omega
            subst this; simp at hP
          · omega
        subst hp1' hq1'
        refine ⟨?_, ?_⟩
        · intro i _
          simp only [SForm.posCount]
          split_ifs <;> omega
        · intro i hi hiv
          have hij : i = j := by simpa [SForm.posVars] using hiv
          subst hij
          refine ⟨⟨{i}, Finset.singleton_subset_iff.mpr hi, by simp, by simp, by simp [SForm.eval]⟩,
            ⟨{i}, Finset.singleton_subset_iff.mpr hi, by simp, by simp, by simp [SForm.eval, hjU]⟩⟩
    · have h0 : (SForm.lit j pol).posCount J = 0 := by simp [SForm.posCount, hjJ]
      have h1 := tight_zero J (SForm.lit j pol) h0
      exact ⟨h1.1, fun i hi hiv => absurd hiv (h1.2 i hi)⟩
  | and l r ihl ihr =>
    intro hmono p q hp hq hP
    have hml : Disjoint l.negVars J :=
      Finset.disjoint_of_subset_left (by intro x hx; simp [SForm.negVars, hx]) hmono
    have hmr : Disjoint r.negVars J :=
      Finset.disjoint_of_subset_left (by intro x hx; simp [SForm.negVars, hx]) hmono
    by_cases hz : p = 0 ∨ q = 0
    · have h0 : (SForm.and l r).posCount J = 0 := by
        rcases hz with h | h <;> simp [h] at hP <;> exact hP
      have h1 := tight_zero J (SForm.and l r) h0
      exact ⟨h1.1, fun i hi hiv => absurd hiv (h1.2 i hi)⟩
    push_neg at hz
    obtain ⟨hp0, hq0⟩ := hz
    have hql : ∀ R ⊆ J, R.card < q → l.eval (U ∪ (J \ R)) = true := by
      intro R hRJ hRc
      have h := hq R hRJ hRc
      simp [SForm.eval] at h; exact h.1
    have hqr : ∀ R ⊆ J, R.card < q → r.eval (U ∪ (J \ R)) = true := by
      intro R hRJ hRc
      have h := hq R hRJ hRc
      simp [SForm.eval] at h; exact h.2
    let Ll := (J.powerset.filter (fun S => l.eval (U ∪ S) = true)).image Finset.card
    let Lr := (J.powerset.filter (fun S => r.eval (U ∪ S) = true)).image Finset.card
    have hle : Ll.Nonempty := by
      have ht := hql ∅ (Finset.empty_subset _) (by simp; omega)
      exact ⟨_, Finset.mem_image.mpr ⟨J \ ∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ht⟩, rfl⟩⟩
    have hre : Lr.Nonempty := by
      have ht := hqr ∅ (Finset.empty_subset _) (by simp; omega)
      exact ⟨_, Finset.mem_image.mpr ⟨J \ ∅, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ht⟩, rfl⟩⟩
    let p1 := Ll.min' hle
    let p2 := Lr.min' hre
    have hp1m : p1 ∈ Ll := Finset.min'_mem Ll hle
    have hp2m : p2 ∈ Lr := Finset.min'_mem Lr hre
    obtain ⟨S1, hS1f, hS1c⟩ := Finset.mem_image.mp hp1m
    obtain ⟨S2, hS2f, hS2c⟩ := Finset.mem_image.mp hp2m
    have hS1p := Finset.mem_filter.mp hS1f
    have hS2p := Finset.mem_filter.mp hS2f
    have hS1J : S1 ⊆ J := Finset.mem_powerset.mp hS1p.1
    have hS2J : S2 ⊆ J := Finset.mem_powerset.mp hS2p.1
    have hpl : ∀ S ⊆ J, S.card < p1 → l.eval (U ∪ S) = false := by
      intro S hSJ hSc
      cases hv : l.eval (U ∪ S) with
      | false => rfl
      | true =>
        exfalso
        have hmem : S.card ∈ Ll :=
          Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSJ, hv⟩, rfl⟩
        have hmin := Finset.min'_le Ll S.card hmem
        omega
    have hpr : ∀ S ⊆ J, S.card < p2 → r.eval (U ∪ S) = false := by
      intro S hSJ hSc
      cases hv : r.eval (U ∪ S) with
      | false => rfl
      | true =>
        exfalso
        have hmem : S.card ∈ Lr :=
          Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSJ, hv⟩, rfl⟩
        have hmin := Finset.min'_le Lr S.card hmem
        omega
    have hb1 := mono_pq_bound J U hUJ l hml p1 q hpl hql
    have hb2 := mono_pq_bound J U hUJ r hmr p2 q hpr hqr
    simp only [SForm.posCount] at hP
    have hsum : (p1 + p2) * q ≤ p * q := by rw [Nat.add_mul]; omega
    have hp12 : p1 + p2 ≤ p := Nat.le_of_mul_le_mul_right hsum (by omega)
    have hp_le : p ≤ p1 + p2 := by
      by_contra hgt
      have hcard : (S1 ∪ S2).card < p := by
        have := Finset.card_union_le S1 S2
        omega
      have hfalse := hp (S1 ∪ S2) (Finset.union_subset hS1J hS2J) hcard
      have h1t : l.eval (U ∪ (S1 ∪ S2)) = true :=
        mono_eval_sub J U l hml Finset.subset_union_left (Finset.union_subset hS1J hS2J) hS1p.2
      have h2t : r.eval (U ∪ (S1 ∪ S2)) = true :=
        mono_eval_sub J U r hmr Finset.subset_union_right (Finset.union_subset hS1J hS2J) hS2p.2
      simp [SForm.eval, h1t, h2t] at hfalse
    have hpeq : p = p1 + p2 := by omega
    have e1 : l.posCount J ≤ p1 * q := by
      have : p * q = p1 * q + p2 * q := by rw [hpeq, Nat.add_mul]
      omega
    have e2 : r.posCount J ≤ p2 * q := by
      have : p * q = p1 * q + p2 * q := by rw [hpeq, Nat.add_mul]
      omega
    obtain ⟨hl1, hl2⟩ := ihl hml p1 q hpl hql e1
    obtain ⟨hr1, hr2⟩ := ihr hmr p2 q hpr hqr e2
    refine ⟨?_, ?_⟩
    · intro j hj
      simp only [SForm.posCount]
      by_contra hgt
      have a1 := hl1 j hj
      have a2 := hr1 j hj
      have hjl : j ∈ l.posVars := (SForm.posCount_single_pos l j).mp (by omega)
      have hjr : j ∈ r.posVars := (SForm.posCount_single_pos r j).mp (by omega)
      obtain ⟨T1, hT1J, hjT1, hT1c, hT1e⟩ := (hl2 j hj hjl).1
      obtain ⟨T2, hT2J, hjT2, hT2c, hT2e⟩ := (hr2 j hj hjr).1
      have hinter : 0 < (T1 ∩ T2).card := Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨hjT1, hjT2⟩⟩
      have hcu := Finset.card_union_add_card_inter T1 T2
      have hfalse := hp (T1 ∪ T2) (Finset.union_subset hT1J hT2J) (by omega)
      have h1t : l.eval (U ∪ (T1 ∪ T2)) = true :=
        mono_eval_sub J U l hml Finset.subset_union_left (Finset.union_subset hT1J hT2J) hT1e
      have h2t : r.eval (U ∪ (T1 ∪ T2)) = true :=
        mono_eval_sub J U r hmr Finset.subset_union_right (Finset.union_subset hT1J hT2J) hT2e
      simp [SForm.eval, h1t, h2t] at hfalse
    · intro j hj hjv
      simp only [SForm.posVars, Finset.mem_union] at hjv
      rcases hjv with hjl | hjr
      · obtain ⟨T1, hT1J, hjT1, hT1c, hT1e⟩ := (hl2 j hj hjl).1
        obtain ⟨R1, hR1J, hjR1, hR1c, hR1e⟩ := (hl2 j hj hjl).2
        refine ⟨⟨T1 ∪ S2, Finset.union_subset hT1J hS2J, Finset.mem_union_left _ hjT1, ?_, ?_⟩,
          ⟨R1, hR1J, hjR1, hR1c, by simp [SForm.eval, hR1e]⟩⟩
        · have := Finset.card_union_le T1 S2
          omega
        · have h1t : l.eval (U ∪ (T1 ∪ S2)) = true :=
            mono_eval_sub J U l hml Finset.subset_union_left (Finset.union_subset hT1J hS2J) hT1e
          have h2t : r.eval (U ∪ (T1 ∪ S2)) = true :=
            mono_eval_sub J U r hmr Finset.subset_union_right (Finset.union_subset hT1J hS2J) hS2p.2
          simp [SForm.eval, h1t, h2t]
      · obtain ⟨T2, hT2J, hjT2, hT2c, hT2e⟩ := (hr2 j hj hjr).1
        obtain ⟨R2, hR2J, hjR2, hR2c, hR2e⟩ := (hr2 j hj hjr).2
        refine ⟨⟨S1 ∪ T2, Finset.union_subset hS1J hT2J, Finset.mem_union_right _ hjT2, ?_, ?_⟩,
          ⟨R2, hR2J, hjR2, hR2c, by simp [SForm.eval, hR2e]⟩⟩
        · have := Finset.card_union_le S1 T2
          omega
        · have h1t : l.eval (U ∪ (S1 ∪ T2)) = true :=
            mono_eval_sub J U l hml Finset.subset_union_left (Finset.union_subset hS1J hT2J) hS1p.2
          have h2t : r.eval (U ∪ (S1 ∪ T2)) = true :=
            mono_eval_sub J U r hmr Finset.subset_union_right (Finset.union_subset hS1J hT2J) hT2e
          simp [SForm.eval, h1t, h2t]
  | or l r ihl ihr =>
    intro hmono p q hp hq hP
    have hml : Disjoint l.negVars J :=
      Finset.disjoint_of_subset_left (by intro x hx; simp [SForm.negVars, hx]) hmono
    have hmr : Disjoint r.negVars J :=
      Finset.disjoint_of_subset_left (by intro x hx; simp [SForm.negVars, hx]) hmono
    by_cases hz : p = 0 ∨ q = 0
    · have h0 : (SForm.or l r).posCount J = 0 := by
        rcases hz with h | h <;> simp [h] at hP <;> exact hP
      have h1 := tight_zero J (SForm.or l r) h0
      exact ⟨h1.1, fun i hi hiv => absurd hiv (h1.2 i hi)⟩
    push_neg at hz
    obtain ⟨hp0, hq0⟩ := hz
    have hpl : ∀ S ⊆ J, S.card < p → l.eval (U ∪ S) = false := by
      intro S hSJ hSc
      have h := hp S hSJ hSc
      simp [SForm.eval] at h; exact h.1
    have hpr : ∀ S ⊆ J, S.card < p → r.eval (U ∪ S) = false := by
      intro S hSJ hSc
      have h := hp S hSJ hSc
      simp [SForm.eval] at h; exact h.2
    let Rl := (J.powerset.filter (fun R => l.eval (U ∪ (J \ R)) = false)).image Finset.card
    let Rr := (J.powerset.filter (fun R => r.eval (U ∪ (J \ R)) = false)).image Finset.card
    have hle : Rl.Nonempty := by
      have hf := hpl ∅ (Finset.empty_subset _) (by simp; omega)
      have heq : J \ J = ∅ := Finset.sdiff_self J
      exact ⟨_, Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by rwa [heq]⟩, rfl⟩⟩
    have hre : Rr.Nonempty := by
      have hf := hpr ∅ (Finset.empty_subset _) (by simp; omega)
      have heq : J \ J = ∅ := Finset.sdiff_self J
      exact ⟨_, Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by rwa [heq]⟩, rfl⟩⟩
    let q1 := Rl.min' hle
    let q2 := Rr.min' hre
    have hq1m : q1 ∈ Rl := Finset.min'_mem Rl hle
    have hq2m : q2 ∈ Rr := Finset.min'_mem Rr hre
    obtain ⟨R1, hR1f, hR1c⟩ := Finset.mem_image.mp hq1m
    obtain ⟨R2, hR2f, hR2c⟩ := Finset.mem_image.mp hq2m
    have hR1p := Finset.mem_filter.mp hR1f
    have hR2p := Finset.mem_filter.mp hR2f
    have hR1J : R1 ⊆ J := Finset.mem_powerset.mp hR1p.1
    have hR2J : R2 ⊆ J := Finset.mem_powerset.mp hR2p.1
    have hql : ∀ R ⊆ J, R.card < q1 → l.eval (U ∪ (J \ R)) = true := by
      intro R hRJ hRc
      cases hv : l.eval (U ∪ (J \ R)) with
      | true => rfl
      | false =>
        exfalso
        have hmem : R.card ∈ Rl :=
          Finset.mem_image.mpr ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRJ, hv⟩, rfl⟩
        have hmin := Finset.min'_le Rl R.card hmem
        omega
    have hqr : ∀ R ⊆ J, R.card < q2 → r.eval (U ∪ (J \ R)) = true := by
      intro R hRJ hRc
      cases hv : r.eval (U ∪ (J \ R)) with
      | true => rfl
      | false =>
        exfalso
        have hmem : R.card ∈ Rr :=
          Finset.mem_image.mpr ⟨R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRJ, hv⟩, rfl⟩
        have hmin := Finset.min'_le Rr R.card hmem
        omega
    have hlf : ∀ R R' : Finset (Fin k), R ⊆ R' → R' ⊆ J → l.eval (U ∪ (J \ R)) = false →
        l.eval (U ∪ (J \ R')) = false := by
      intro R R' hRR' _ hf
      cases hv : l.eval (U ∪ (J \ R')) with
      | false => rfl
      | true =>
        have := mono_eval_sub J U l hml (Finset.sdiff_subset_sdiff Finset.Subset.rfl hRR')
          Finset.sdiff_subset hv
        rw [hf] at this; exact absurd this (by decide)
    have hrf : ∀ R R' : Finset (Fin k), R ⊆ R' → R' ⊆ J → r.eval (U ∪ (J \ R)) = false →
        r.eval (U ∪ (J \ R')) = false := by
      intro R R' hRR' _ hf
      cases hv : r.eval (U ∪ (J \ R')) with
      | false => rfl
      | true =>
        have := mono_eval_sub J U r hmr (Finset.sdiff_subset_sdiff Finset.Subset.rfl hRR')
          Finset.sdiff_subset hv
        rw [hf] at this; exact absurd this (by decide)
    have hb1 := mono_pq_bound J U hUJ l hml p q1 hpl hql
    have hb2 := mono_pq_bound J U hUJ r hmr p q2 hpr hqr
    simp only [SForm.posCount] at hP
    have hsum : p * (q1 + q2) ≤ p * q := by rw [Nat.mul_add]; omega
    have hq12 : q1 + q2 ≤ q := Nat.le_of_mul_le_mul_left hsum (by omega)
    have hq_le : q ≤ q1 + q2 := by
      by_contra hgt
      have hcard : (R1 ∪ R2).card < q := by
        have := Finset.card_union_le R1 R2
        omega
      have htrue := hq (R1 ∪ R2) (Finset.union_subset hR1J hR2J) hcard
      have h1 := hlf R1 (R1 ∪ R2) Finset.subset_union_left (Finset.union_subset hR1J hR2J) hR1p.2
      have h2 := hrf R2 (R1 ∪ R2) Finset.subset_union_right (Finset.union_subset hR1J hR2J) hR2p.2
      simp [SForm.eval, h1, h2] at htrue
    have hqeq : q = q1 + q2 := by omega
    have e1 : l.posCount J ≤ p * q1 := by
      have : p * q = p * q1 + p * q2 := by rw [hqeq, Nat.mul_add]
      omega
    have e2 : r.posCount J ≤ p * q2 := by
      have : p * q = p * q1 + p * q2 := by rw [hqeq, Nat.mul_add]
      omega
    obtain ⟨hl1, hl2⟩ := ihl hml p q1 hpl hql e1
    obtain ⟨hr1, hr2⟩ := ihr hmr p q2 hpr hqr e2
    refine ⟨?_, ?_⟩
    · intro j hj
      simp only [SForm.posCount]
      by_contra hgt
      have a1 := hl1 j hj
      have a2 := hr1 j hj
      have hjl : j ∈ l.posVars := (SForm.posCount_single_pos l j).mp (by omega)
      have hjr : j ∈ r.posVars := (SForm.posCount_single_pos r j).mp (by omega)
      obtain ⟨T1, hT1J, hjT1, hT1c, hT1e⟩ := (hl2 j hj hjl).2
      obtain ⟨T2, hT2J, hjT2, hT2c, hT2e⟩ := (hr2 j hj hjr).2
      have hinter : 0 < (T1 ∩ T2).card := Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨hjT1, hjT2⟩⟩
      have hcu := Finset.card_union_add_card_inter T1 T2
      have htrue := hq (T1 ∪ T2) (Finset.union_subset hT1J hT2J) (by omega)
      have h1 := hlf T1 (T1 ∪ T2) Finset.subset_union_left (Finset.union_subset hT1J hT2J) hT1e
      have h2 := hrf T2 (T1 ∪ T2) Finset.subset_union_right (Finset.union_subset hT1J hT2J) hT2e
      simp [SForm.eval, h1, h2] at htrue
    · intro j hj hjv
      simp only [SForm.posVars, Finset.mem_union] at hjv
      rcases hjv with hjl | hjr
      · obtain ⟨T1, hT1J, hjT1, hT1c, hT1e⟩ := (hl2 j hj hjl).1
        obtain ⟨Q1, hQ1J, hjQ1, hQ1c, hQ1e⟩ := (hl2 j hj hjl).2
        refine ⟨⟨T1, hT1J, hjT1, hT1c, by simp [SForm.eval, hT1e]⟩,
          ⟨Q1 ∪ R2, Finset.union_subset hQ1J hR2J, Finset.mem_union_left _ hjQ1, ?_, ?_⟩⟩
        · have := Finset.card_union_le Q1 R2
          omega
        · have h1 := hlf Q1 (Q1 ∪ R2) Finset.subset_union_left (Finset.union_subset hQ1J hR2J) hQ1e
          have h2 := hrf R2 (Q1 ∪ R2) Finset.subset_union_right (Finset.union_subset hQ1J hR2J) hR2p.2
          simp [SForm.eval, h1, h2]
      · obtain ⟨T2, hT2J, hjT2, hT2c, hT2e⟩ := (hr2 j hj hjr).1
        obtain ⟨Q2, hQ2J, hjQ2, hQ2c, hQ2e⟩ := (hr2 j hj hjr).2
        refine ⟨⟨T2, hT2J, hjT2, hT2c, by simp [SForm.eval, hT2e]⟩,
          ⟨R1 ∪ Q2, Finset.union_subset hR1J hQ2J, Finset.mem_union_right _ hjQ2, ?_, ?_⟩⟩
        · have := Finset.card_union_le R1 Q2
          omega
        · have h1 := hlf R1 (R1 ∪ Q2) Finset.subset_union_left (Finset.union_subset hR1J hQ2J) hR1p.2
          have h2 := hrf Q2 (R1 ∪ Q2) Finset.subset_union_right (Finset.union_subset hR1J hQ2J) hQ2e
          simp [SForm.eval, h1, h2]

lemma core2 {k : Nat} (F : SForm k) (A B : Finset (Fin k)) (q : Nat) (hq : 0 < q) (hAB : A ⊆ B)
    (hprot : ∀ Y, A ⊆ Y → Y ⊆ B →
      (((Y \ A).card < 2 → F.eval Y = false) ∧ ((B \ Y).card < q → F.eval Y = true))) :
    2 * q ≤ F.posCount (B \ A) + F.negCount (B \ A) ∧
    (F.posCount (B \ A) + F.negCount (B \ A) ≤ 2 * q →
      F.posCount (B \ A) = 2 * q ∧ F.negCount (B \ A) = 0 ∧
      (∀ j ∈ B \ A, F.posCount {j} ≤ 1) ∧
      ((B \ A).filter (fun j => F.posCount {j} = 1 ∧ F.negCount {j} = 0)).card = 2 * q) := by
  set H := B \ A with hH
  suffices key : F.posCount H + F.negCount H ≤ 2 * q →
      F.posCount H = 2 * q ∧ F.negCount H = 0 ∧
      (∀ j ∈ H, F.posCount {j} ≤ 1) ∧
      (H.filter (fun j => F.posCount {j} = 1 ∧ F.negCount {j} = 0)).card = 2 * q by
    refine ⟨?_, key⟩
    by_contra hlt
    push_neg at hlt
    have := (key hlt.le).1
    omega
  intro hL
  have hHA : Disjoint A H := by rw [hH]; exact Finset.disjoint_sdiff
  have hHB : H ⊆ B := Finset.sdiff_subset
  set V := H ∩ (F.posVars ∪ F.negVars) with hVdef
  set Mx := H ∩ (F.posVars ∩ F.negVars) with hMxdef
  have hVH : V ⊆ H := Finset.inter_subset_left
  have hMH : Mx ⊆ H := Finset.inter_subset_left
  have hV : q + 1 ≤ V.card := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨S', hS'V, hS'1, hS'q⟩ : ∃ S' ⊆ V, S'.card < 2 ∧ (V \ S').card < q := by
      rcases V.eq_empty_or_nonempty with he | ⟨v, hv⟩
      · exact ⟨∅, Finset.empty_subset _, by simp, by rw [he]; simp; omega⟩
      · refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
        have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hv)
        simp at this
        omega
    have hS'H : S' ⊆ H := Finset.Subset.trans hS'V hVH
    have hAS : Disjoint A S' := Finset.disjoint_of_subset_right hS'H hHA
    have e1 : F.eval (A ∪ S') = false := by
      refine (hprot (A ∪ S') Finset.subset_union_left
        (Finset.union_subset hAB (Finset.Subset.trans hS'H hHB))).1 ?_
      rw [Finset.union_sdiff_cancel_left hAS]; exact hS'1
    have hVS'B : V \ S' ⊆ B := Finset.Subset.trans Finset.sdiff_subset (Finset.Subset.trans hVH hHB)
    have e2 : F.eval (B \ (V \ S')) = true := by
      refine (hprot (B \ (V \ S')) ?_ Finset.sdiff_subset).2 ?_
      · intro x hx
        refine Finset.mem_sdiff.mpr ⟨hAB hx, fun h => ?_⟩
        exact Finset.disjoint_left.mp hHA hx (hVH (Finset.mem_sdiff.mp h).1)
      · rw [Finset.sdiff_sdiff_eq_self hVS'B]; exact hS'q
    have heq : F.eval (A ∪ S') = F.eval (B \ (V \ S')) := by
      apply SForm.eval_congr_vars
      intro j hj
      constructor
      · intro h
        rcases Finset.mem_union.mp h with hA | hS
        · refine Finset.mem_sdiff.mpr ⟨hAB hA, fun h' => ?_⟩
          exact Finset.disjoint_left.mp hHA hA (hVH (Finset.mem_sdiff.mp h').1)
        · refine Finset.mem_sdiff.mpr ⟨hHB (hS'H hS), fun h' => (Finset.mem_sdiff.mp h').2 hS⟩
      · intro h
        obtain ⟨hB, hn⟩ := Finset.mem_sdiff.mp h
        by_cases hjA : j ∈ A
        · exact Finset.mem_union_left _ hjA
        · have hjH : j ∈ H := by rw [hH]; exact Finset.mem_sdiff.mpr ⟨hB, hjA⟩
          have hjV : j ∈ V := Finset.mem_inter.mpr ⟨hjH, Finset.mem_union.mpr hj⟩
          refine Finset.mem_union_right _ ?_
          by_contra hc
          exact hn (Finset.mem_sdiff.mpr ⟨hjV, hc⟩)
    rw [e1, e2] at heq
    exact absurd heq (by decide)
  have hP1 := SForm.posCount_ge_card_inter_posVars H F
  have hN1 := SForm.negCount_ge_card_inter_negVars H F
  have hcu := Finset.card_union_add_card_inter (H ∩ F.posVars) (H ∩ F.negVars)
  have hU : (H ∩ F.posVars) ∪ (H ∩ F.negVars) = V := (Finset.inter_union_distrib_left _ _ _).symm
  have hI : (H ∩ F.posVars) ∩ (H ∩ F.negVars) = Mx := by
    ext x; simp only [Finset.mem_inter, hMxdef]; tauto
  rw [hU, hI] at hcu
  have hr : Mx.card < q := by omega
  have hb := pin_bound F A B H 2 q hAB hH hprot F.andConf (Or.inl rfl) Mx 0
    (by
      intro x hx
      obtain ⟨hxH, hxT⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨hxH, Finset.mem_inter.mpr
        ⟨SForm.andConf_sub_posVars F hxT, SForm.andConf_sub_negVars F hxT⟩⟩)
    hMH (Nat.zero_le _) (by norm_num) (by omega)
  simp only [Nat.sub_zero] at hb
  have sP : F.posCount H = F.posCount (H \ Mx) + F.posCount Mx := by
    have h := SForm.posCount_add_disjoint (A := H \ Mx) (B := Mx) Finset.sdiff_disjoint F
    rwa [Finset.sdiff_union_of_subset hMH] at h
  have sN : F.negCount H = F.negCount (H \ Mx) + F.negCount Mx := by
    have h := SForm.negCount_add_disjoint (A := H \ Mx) (B := Mx) Finset.sdiff_disjoint F
    rwa [Finset.sdiff_union_of_subset hMH] at h
  have hMpos : Mx ⊆ F.posVars := fun x hx => (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1
  have hMneg : Mx ⊆ F.negVars := fun x hx => (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2
  have pM : Mx.card ≤ F.posCount Mx := by
    have h := SForm.posCount_ge_card_inter_posVars Mx F
    rwa [Finset.inter_eq_left.mpr hMpos] at h
  have nM : Mx.card ≤ F.negCount Mx := by
    have h := SForm.negCount_ge_card_inter_negVars Mx F
    rwa [Finset.inter_eq_left.mpr hMneg] at h
  have hr0 : Mx = ∅ := by
    by_contra hne
    obtain ⟨m, hm⟩ := Finset.nonempty_of_ne_empty hne
    have hmMs : ({m} : Finset (Fin k)) ⊆ Mx := Finset.singleton_subset_iff.mpr hm
    have hcm := Finset.card_sdiff_add_card_eq_card hmMs
    simp only [Finset.card_singleton] at hcm
    have hmP : F.posCount {m} ≤ 1 := by
      have s := SForm.posCount_split F hm
      have h := SForm.posCount_ge_card_inter_posVars (Mx \ {m}) F
      rw [Finset.inter_eq_left.mpr (Finset.Subset.trans Finset.sdiff_subset hMpos)] at h
      omega
    have hmN : F.negCount {m} ≤ 1 := by
      have s := SForm.negCount_split F hm
      have h := SForm.negCount_ge_card_inter_negVars (Mx \ {m}) F
      rw [Finset.inter_eq_left.mpr (Finset.Subset.trans Finset.sdiff_subset hMneg)] at h
      omega
    obtain ⟨T, hT, hmT, hTsub⟩ : ∃ T : Finset (Fin k), (T = F.andConf ∨ T = F.orConf) ∧ m ∉ T ∧
        T ⊆ F.posVars ∩ F.negVars := by
      by_cases hma : m ∈ F.andConf
      · refine ⟨F.orConf, Or.inr rfl, SForm.conf_unique m F hmP hmN hma, ?_⟩
        intro x hx
        exact Finset.mem_inter.mpr ⟨SForm.orConf_sub_posVars F hx, SForm.orConf_sub_negVars F hx⟩
      · refine ⟨F.andConf, Or.inl rfl, hma, ?_⟩
        intro x hx
        exact Finset.mem_inter.mpr ⟨SForm.andConf_sub_posVars F hx, SForm.andConf_sub_negVars F hx⟩
    have hKH : Mx \ {m} ⊆ H := Finset.Subset.trans Finset.sdiff_subset hMH
    have hb2 := pin_bound F A B H 2 q hAB hH hprot T hT (Mx \ {m}) 0
      (by
        intro x hx
        obtain ⟨hxH, hxT⟩ := Finset.mem_inter.mp hx
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxH, hTsub hxT⟩, ?_⟩
        intro hxm
        rw [Finset.mem_singleton] at hxm
        subst hxm
        exact hmT hxT)
      hKH (Nat.zero_le _) (by norm_num) (by omega)
    simp only [Nat.sub_zero] at hb2
    have hmHK : m ∈ H \ (Mx \ {m}) := by
      refine Finset.mem_sdiff.mpr ⟨hMH hm, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self m)
    have s2 := SForm.posCount_split F hmHK
    have hset : (H \ (Mx \ {m})) \ ({m} : Finset (Fin k)) = H \ Mx := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hxH, hxn⟩, hxm⟩
        exact ⟨hxH, fun hxM => hxn ⟨hxM, hxm⟩⟩
      · rintro ⟨hxH, hxM⟩
        refine ⟨⟨hxH, fun h => hxM h.1⟩, ?_⟩
        rintro rfl
        exact hxM hm
    rw [hset] at s2
    omega
  have hMc : Mx.card = 0 := by rw [hr0]; rfl
  have hPH : F.posCount H = 2 * q := by omega
  have hNH : F.negCount H = 0 := by omega
  have hdis : Disjoint F.negVars H := by
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
    exact Finset.card_eq_zero.mp (by omega)
  have hS : ∀ S ⊆ H, S.card < 2 → F.eval (A ∪ S) = false := by
    intro S hSH hSc
    have hAS : Disjoint A S := Finset.disjoint_of_subset_right hSH hHA
    refine (hprot (A ∪ S) Finset.subset_union_left
      (Finset.union_subset hAB (Finset.Subset.trans hSH hHB))).1 ?_
    rw [Finset.union_sdiff_cancel_left hAS]; exact hSc
  have hR : ∀ R ⊆ H, R.card < q → F.eval (A ∪ (H \ R)) = true := by
    intro R hRH hRc
    refine (hprot (A ∪ (H \ R)) Finset.subset_union_left
      (Finset.union_subset hAB (Finset.Subset.trans Finset.sdiff_subset hHB))).2 ?_
    have : B \ (A ∪ (H \ R)) = R := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, hH]
      constructor
      · rintro ⟨hxB, hxn⟩
        by_contra hxR
        exact hxn (by
          by_cases hxA : x ∈ A
          · exact Or.inl hxA
          · exact Or.inr ⟨⟨hxB, hxA⟩, hxR⟩)
      · intro hxR
        have hx := hRH hxR
        rw [hH] at hx
        obtain ⟨hxB, hxA⟩ := Finset.mem_sdiff.mp hx
        refine ⟨hxB, ?_⟩
        rintro (h | h)
        · exact hxA h
        · exact h.2 hxR
    rw [this]; exact hRc
  have ht := mono_tight H A hHA F hdis 2 q hS hR (by omega)
  refine ⟨hPH, hNH, ht.1, ?_⟩
  have hN0 : ∀ j ∈ H, F.negCount {j} = 0 := by
    intro j hj
    have := SForm.negCount_mono F (Finset.singleton_subset_iff.mpr hj)
    omega
  rw [Finset.card_filter, ← hPH, SForm.posCount_sum F H]
  apply Finset.sum_congr rfl
  intro j hj
  have h1 := ht.1 j hj
  have h2 := hN0 j hj
  by_cases hj1 : F.posCount {j} = 1
  · simp [hj1, h2]
  · have : F.posCount {j} = 0 := by omega
    simp [this]

def SForm.dual {k : Nat} : SForm k → SForm k
  | .const b => .const (!b)
  | .lit j pol => .lit j pol
  | .and l r => .or l.dual r.dual
  | .or l r => .and l.dual r.dual

lemma SForm.eval_dual {k : Nat} (Y : Finset (Fin k)) (F : SForm k) :
    F.dual.eval Y = !(F.eval (Finset.univ \ Y)) := by
  induction F with
  | const b => simp [SForm.dual, SForm.eval]
  | lit j pol => cases pol <;> simp [SForm.dual, SForm.eval]
  | and l r ihl ihr => simp [SForm.dual, SForm.eval, ihl, ihr]
  | or l r ihl ihr => simp [SForm.dual, SForm.eval, ihl, ihr]

lemma SForm.posCount_dual {k : Nat} (J : Finset (Fin k)) (F : SForm k) :
    F.dual.posCount J = F.posCount J := by
  induction F with
  | const b => rfl
  | lit j pol => rfl
  | and l r ihl ihr => simp [SForm.dual, SForm.posCount, ihl, ihr]
  | or l r ihl ihr => simp [SForm.dual, SForm.posCount, ihl, ihr]

lemma SForm.negCount_dual {k : Nat} (J : Finset (Fin k)) (F : SForm k) :
    F.dual.negCount J = F.negCount J := by
  induction F with
  | const b => rfl
  | lit j pol => rfl
  | and l r ihl ihr => simp [SForm.dual, SForm.negCount, ihl, ihr]
  | or l r ihl ihr => simp [SForm.dual, SForm.negCount, ihl, ihr]

lemma core_both {k : Nat} (F : SForm k) (A B : Finset (Fin k)) (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (hpq : p = 2 ∨ q = 2) (hAB : A ⊆ B)
    (hprot : ∀ Y, A ⊆ Y → Y ⊆ B →
      (((Y \ A).card < p → F.eval Y = false) ∧ ((B \ Y).card < q → F.eval Y = true))) :
    p * q ≤ F.posCount (B \ A) + F.negCount (B \ A) ∧
    (F.posCount (B \ A) + F.negCount (B \ A) ≤ p * q →
      F.posCount (B \ A) = p * q ∧ F.negCount (B \ A) = 0 ∧
      (∀ j ∈ B \ A, F.posCount {j} ≤ 1) ∧
      ((B \ A).filter (fun j => F.posCount {j} = 1 ∧ F.negCount {j} = 0)).card = p * q) := by
  rcases hpq with rfl | rfl
  · exact core2 F A B q hq hAB hprot
  · let A' := Finset.univ \ B
    let B' := Finset.univ \ A
    have hAB' : A' ⊆ B' := Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hAB
    have hH' : B' \ A' = B \ A := by
      ext x; simp [A', B']; tauto
    have hprot' : ∀ Y, A' ⊆ Y → Y ⊆ B' →
        (((Y \ A').card < 2 → F.dual.eval Y = false) ∧ ((B' \ Y).card < p → F.dual.eval Y = true)) := by
      intro Y h1 h2
      have hA : A ⊆ Finset.univ \ Y := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hxY
        have := h2 hxY
        simp [B', hx] at this
      have hB : Finset.univ \ Y ⊆ B := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
        by_contra hxB
        exact hx (h1 (by simp [A', hxB]))
      have e1 : Y \ A' = B \ (Finset.univ \ Y) := by
        ext x; simp [A']; tauto
      have e2 : B' \ Y = (Finset.univ \ Y) \ A := by
        ext x; simp [B']; tauto
      have hpr := hprot (Finset.univ \ Y) hA hB
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · rw [e1] at hc
        rw [SForm.eval_dual, hpr.2 hc]; rfl
      · rw [e2] at hc
        rw [SForm.eval_dual, hpr.1 hc]; rfl
    have hc := core2 F.dual A' B' p hp hAB' hprot'
    rw [hH'] at hc
    simp only [SForm.posCount_dual, SForm.negCount_dual] at hc
    rw [Nat.mul_comm p 2]
    exact hc


lemma stepT_delay_occ {k : Nat} (gs : List Gate)
    (hfit : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let stepT : List Nat → Gate → List Nat := fun ts g =>
      let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
      ts ++ [if g.op = GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
        else mx + (if g.op = GateOp.and then 1 else 1)]
    let stepO : List (Nat × Nat) → Gate → List (Nat × Nat) := fun zs g =>
      let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
        let z := zs.getD j (0, 0)
        (acc.1 + z.1, acc.2 + z.2)) (0, 0)
      let h := (g.inputs.head?.map (fun j => zs.getD j (0, 0))).getD (0, 0)
      zs ++ [if g.op = GateOp.not then (h.2, h.1) else ab]
    ∀ (zs : List (Nat × Nat)) (ts : List Nat),
      zs.length = ts.length →
      (∀ i, (zs.getD i (0, 0)).1 + (zs.getD i (0, 0)).2 ≤ 2 ^ (ts.getD i 0)) →
      let zs' := gs.foldl stepO zs
      let ts' := gs.foldl stepT ts
      zs'.length = ts'.length ∧
      ∀ i, (zs'.getD i (0, 0)).1 + (zs'.getD i (0, 0)).2 ≤ 2 ^ (ts'.getD i 0) := by
  intro stepT stepO
  induction gs with
  | nil =>
    intro zs ts hlen hinv
    exact ⟨hlen, hinv⟩
  | cons g rest ih =>
    intro zs ts hlen hinv
    have hg := hfit g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ rest, (g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hfit g' (List.mem_cons_of_mem _ hg')
    apply ih hrest (stepO zs g) (stepT ts g)
    · simp [stepO, stepT, hlen]
    · intro i
      simp only [stepO, stepT]
      rw [getD_append_singleton, getD_append_singleton, hlen]
      by_cases hlt : i < ts.length
      · simp only [hlt, ↓reduceIte]; exact hinv i
      · by_cases heq : i = ts.length
        · subst heq
          simp only [lt_irrefl, ↓reduceIte]
          rcases hg with ⟨hop, hlenin⟩
          rcases hop with hop | hop | hop
          · simp only [hop, reduceCtorEq, ↓reduceIte]
            rcases hin : g.inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
            · simp [hin]
            · simp only [hin, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.zero_max]
              have ha := hinv a
              have hpow : 2 ^ (ts.getD a 0) ≤ 2 ^ (ts.getD a 0 + 1) :=
                Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
              exact le_trans ha hpow
            · simp only [hin, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.zero_max]
              have ha := hinv a
              have hb := hinv b
              have hm1 : 2 ^ (ts.getD a 0) ≤ 2 ^ (max (ts.getD a 0) (ts.getD b 0)) :=
                Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
              have hm2 : 2 ^ (ts.getD b 0) ≤ 2 ^ (max (ts.getD a 0) (ts.getD b 0)) :=
                Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
              rw [Nat.pow_succ]
              omega
            · simp [hin] at hlenin
          · simp only [hop, reduceCtorEq, ↓reduceIte]
            rcases hin : g.inputs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
            · simp [hin]
            · simp only [hin, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.zero_max]
              have ha := hinv a
              have hpow : 2 ^ (ts.getD a 0) ≤ 2 ^ (ts.getD a 0 + 1) :=
                Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
              exact le_trans ha hpow
            · simp only [hin, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.zero_max]
              have ha := hinv a
              have hb := hinv b
              have hm1 : 2 ^ (ts.getD a 0) ≤ 2 ^ (max (ts.getD a 0) (ts.getD b 0)) :=
                Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
              have hm2 : 2 ^ (ts.getD b 0) ≤ 2 ^ (max (ts.getD a 0) (ts.getD b 0)) :=
                Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
              rw [Nat.pow_succ]
              omega
            · simp [hin] at hlenin
          · simp only [hop, ↓reduceIte]
            rcases hin : g.inputs with _ | ⟨a, _⟩
            · simp [hin]
            · simp only [hin, List.head?_cons, Option.map_some, Option.getD_some]
              have ha := hinv a
              omega
        · simp [hlt, heq]

lemma delay_occ_bound {k : Nat} (D : Circuit) (hfit : FanInTwo D) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let delay := (D.gates.foldl (fun (ts : List Nat) g =>
      let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
      ts ++ [if g.op = GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
        else mx + (if g.op = GateOp.and then 1 else 1)]) (List.replicate (k + 2) 0)).getD D.output 0
    let m := (D.gates.foldl (fun (zs : List (Nat × Nat)) g =>
      let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
        let z := zs.getD j (0, 0)
        (acc.1 + z.1, acc.2 + z.2)) (0, 0)
      let h := (g.inputs.head?.map (fun j => zs.getD j (0, 0))).getD (0, 0)
      zs ++ [if g.op = GateOp.not then (h.2, h.1) else ab])
      (List.ofFn (fun j : Fin k => ((if j ∈ (Finset.univ : Finset (Fin k)) then 1 else 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)])).getD D.output (0, 0)
    m.1 + m.2 ≤ 2 ^ delay := by
  have hbase := stepT_delay_occ (k := k) D.gates hfit
    (List.ofFn (fun j : Fin k => ((@ite _ (j ∈ (Finset.univ : Finset (Fin k))) (Classical.propDecidable _) 1 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)])
    (List.replicate (k + 2) 0)
    (by simp)
    (fun i => by
      have ht : (List.replicate (k + 2) 0).getD i 0 = 0 := by
        simp only [List.getD, List.getElem?_replicate]
        split_ifs <;> rfl
      rw [ht, pow_zero]
      simp only [List.getD, List.getElem?_append, List.length_ofFn]
      by_cases h1 : i < k
      · rw [if_pos h1]; simp [h1]
      · rw [if_neg h1]
        rcases i - k with _ | _ | m
        · simp
        · simp
        · have hf : ([(0, 0), (0, 0)] : List (Nat × Nat))[m + 2]? = none :=
            List.getElem?_eq_none (Nat.le_add_left 2 m)
          rw [hf]; simp)
  exact hbase.2 D.output

lemma exists_minimal_poset {n : Nat} (R : Fin n → Fin n → Prop)
    (hrefl : ∀ i, R i i)
    (htrans : ∀ i j h, R i j → R j h → R i h)
    (hanti : ∀ i j, R i j → R j i → i = j)
    (B : Finset (Fin n)) (hB : B.Nonempty) :
    ∃ x ∈ B, ∀ y ∈ B, R y x → y = x := by
  classical
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | _ m ih =>
    obtain ⟨a, ha⟩ := hB
    by_cases hmin : ∀ y ∈ B, R y a → y = a
    · exact ⟨a, ha, hmin⟩
    · push_neg at hmin
      obtain ⟨b, hb, hba, hbne⟩ := hmin
      let B' := B.filter (fun y => R y b)
      have hB'sub : B' ⊆ B := Finset.filter_subset _ _
      have ha_not : a ∉ B' := by
        intro ha'
        have hab : R a b := (Finset.mem_filter.mp ha').2
        exact hbne (hanti b a hba hab)
      have hlt : B'.card < m := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hB'sub, fun heq => ha_not (heq ▸ ha)⟩)
      have hbB' : b ∈ B' := Finset.mem_filter.mpr ⟨hb, hrefl b⟩
      obtain ⟨x, hxB', hxmin⟩ := ih B'.card hlt B' ⟨b, hbB'⟩ rfl
      have hxB : x ∈ B := (Finset.mem_filter.mp hxB').1
      have hxb : R x b := (Finset.mem_filter.mp hxB').2
      refine ⟨x, hxB, fun y hyB hyx => ?_⟩
      have hyB' : y ∈ B' := Finset.mem_filter.mpr ⟨hyB, htrans y x b hyx hxb⟩
      exact hxmin y hyB' hyx

def OkGates (k : Nat) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∧
  (∀ j, (hj : j < gs.length) → ∀ x ∈ gs[j].inputs, x < k + 2 + j)

lemma okGates_nil (k : Nat) : OkGates k [] := by
  refine ⟨fun g hg => by simp at hg, fun j hj => by simp at hj⟩

lemma okGates_append_one {k : Nat} {gs : List Gate} (hok : OkGates k gs)
    {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or)
    {a b : Nat} (ha : a < k + 2 + gs.length) (hb : b < k + 2 + gs.length) :
    OkGates k (gs ++ [⟨op, [a, b]⟩]) := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hok.1 g h1
    · simp only [List.mem_singleton] at h2
      subst h2
      exact ⟨hop, rfl⟩
  · intro j hj x hx
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [List.getElem_append_left hlt] at hx
      exact hok.2 j hlt x hx
    · have heq : j = gs.length := by omega
      subst heq
      rw [List.getElem_append_right (le_refl _)] at hx
      simp only [Nat.sub_self, List.getElem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb

lemma okGates_valid {k : Nat} {gs : List Gate} {out : Nat}
    (hok : OkGates k gs) (hout : out < k + 2 + gs.length) :
    FanInTwo ⟨gs, out⟩ ∧ NestedCover.ReadsBack (k + 2) ⟨gs, out⟩ ∧ out < k + 2 + (Circuit.mk gs out).size := by
  refine ⟨?_, ?_, hout⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := hok.1 g hg
    exact ⟨h1.elim Or.inl (fun h => Or.inr (Or.inl h)), by omega⟩
  · intro j hj x hx
    unfold NestedCover.gateAt at hx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hx
    exact hok.2 j hj x hx

lemma foldl_snoc_prefix {α β : Type*} (f : List α → β → α) (l : List β) (v : List α) :
    v <+: l.foldl (fun w g => w ++ [f w g]) v := by
  induction l generalizing v with
  | nil => exact List.prefix_refl v
  | cons g gs ih =>
    exact List.IsPrefix.trans (List.prefix_append v [f v g]) (ih (v ++ [f v g]))

lemma foldl_snoc_length {α β : Type*} (f : List α → β → α) (l : List β) (v : List α) :
    (l.foldl (fun w g => w ++ [f w g]) v).length = v.length + l.length := by
  induction l generalizing v with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

lemma getD_of_prefix {α : Type*} {v v' : List α} (h : v <+: v') {w : Nat} (hw : w < v.length) (d : α) :
    v'.getD w d = v.getD w d := by
  obtain ⟨t, rfl⟩ := h
  simp only [List.getD, List.getElem?_append_left hw]

noncomputable def wVal {k : Nat} (Y : Finset (Fin k)) (gs : List Gate) (w : Nat) : Bool :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((Circuit.mk gs 0).wires (List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false, true])).getD w false

noncomputable def tVal (k : Nat) (gs : List Gate) (w : Nat) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (gs.foldl (fun (ts : List Nat) g =>
    let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
    ts ++ [if g.op = GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
      else mx + (if g.op = GateOp.and then 1 else 1)]) (List.replicate (k + 2) 0)).getD w 0

noncomputable def oVal (k : Nat) (gs : List Gate) (w : Nat) : Nat × Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (gs.foldl (fun (zs : List (Nat × Nat)) g =>
    let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
      let z := zs.getD j (0, 0)
      (acc.1 + z.1, acc.2 + z.2)) (0, 0)
    let h := (g.inputs.head?.map (fun j => zs.getD j (0, 0))).getD (0, 0)
    zs ++ [if g.op = GateOp.not then (h.2, h.1) else ab])
    (List.ofFn (fun j : Fin k => ((if j ∈ (Finset.univ : Finset (Fin k)) then 1 else 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)])).getD w (0, 0)

lemma wVal_prefix {k : Nat} (Y : Finset (Fin k)) {gs gs' : List Gate}
    (hp : gs <+: gs') {w : Nat} (hw : w < k + 2 + gs.length) :
    wVal Y gs' w = wVal Y gs w := by
  obtain ⟨extra, rfl⟩ := hp
  unfold wVal Circuit.wires
  simp only [List.foldl_append]
  have hlen : (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))])
      (List.ofFn (fun j : Fin k => @decide (j ∈ Y) (Classical.propDecidable _)) ++ [false, true])).length = k + 2 + gs.length := by
    rw [foldl_snoc_length]; simp
  exact getD_of_prefix (foldl_snoc_prefix _ extra _) (by rw [hlen]; exact hw) false

lemma tVal_prefix {k : Nat} {gs gs' : List Gate}
    (hp : gs <+: gs') {w : Nat} (hw : w < k + 2 + gs.length) :
    tVal k gs' w = tVal k gs w := by
  obtain ⟨extra, rfl⟩ := hp
  unfold tVal
  simp only [List.foldl_append]
  have hlen : (gs.foldl (fun (ts : List Nat) g =>
    let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
    ts ++ [@ite _ (g.op = GateOp.not) (Classical.propDecidable _) ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
      (mx + @ite _ (g.op = GateOp.and) (Classical.propDecidable _) 1 1)]) (List.replicate (k + 2) 0)).length = k + 2 + gs.length := by
    rw [foldl_snoc_length]; simp
  exact getD_of_prefix (foldl_snoc_prefix _ extra _) (by rw [hlen]; exact hw) 0

lemma oVal_prefix {k : Nat} {gs gs' : List Gate}
    (hp : gs <+: gs') {w : Nat} (hw : w < k + 2 + gs.length) :
    oVal k gs' w = oVal k gs w := by
  obtain ⟨extra, rfl⟩ := hp
  unfold oVal
  simp only [List.foldl_append]
  have hlen : (gs.foldl (fun (zs : List (Nat × Nat)) g =>
    let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
      let z := zs.getD j (0, 0)
      (acc.1 + z.1, acc.2 + z.2)) (0, 0)
    let h := (g.inputs.head?.map (fun j => zs.getD j (0, 0))).getD (0, 0)
    zs ++ [@ite _ (g.op = GateOp.not) (Classical.propDecidable _) (h.2, h.1) ab])
    (List.ofFn (fun j : Fin k => ((@ite _ (j ∈ (Finset.univ : Finset (Fin k))) (Classical.propDecidable _) 1 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)])).length = k + 2 + gs.length := by
    rw [foldl_snoc_length]; simp
  exact getD_of_prefix (foldl_snoc_prefix _ extra _) (by rw [hlen]; exact hw) (0, 0)

lemma wVal_append_and {k : Nat} (Y : Finset (Fin k)) (gs : List Gate) (a b : Nat) :
    wVal Y (gs ++ [⟨GateOp.and, [a, b]⟩]) (k + 2 + gs.length) = (wVal Y gs a && wVal Y gs b) := by
  unfold wVal Circuit.wires
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))])
      (List.ofFn (fun j : Fin k => @decide (j ∈ Y) (Classical.propDecidable _)) ++ [false, true])).length = k + 2 + gs.length := by
    rw [foldl_snoc_length]; simp
  rw [getD_append_singleton, hlen]
  simp [GateOp.eval]

lemma wVal_append_or {k : Nat} (Y : Finset (Fin k)) (gs : List Gate) (a b : Nat) :
    wVal Y (gs ++ [⟨GateOp.or, [a, b]⟩]) (k + 2 + gs.length) = (wVal Y gs a || wVal Y gs b) := by
  unfold wVal Circuit.wires
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))])
      (List.ofFn (fun j : Fin k => @decide (j ∈ Y) (Classical.propDecidable _)) ++ [false, true])).length = k + 2 + gs.length := by
    rw [foldl_snoc_length]; simp
  rw [getD_append_singleton, hlen]
  simp [GateOp.eval]

lemma tVal_append_bin {k : Nat} (gs : List Gate) {op : GateOp}
    (hop : op = GateOp.and ∨ op = GateOp.or) (a b : Nat) :
    tVal k (gs ++ [⟨op, [a, b]⟩]) (k + 2 + gs.length) = max (tVal k gs a) (tVal k gs b) + 1 := by
  unfold tVal
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun (ts : List Nat) g =>
    let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
    ts ++ [@ite _ (g.op = GateOp.not) (Classical.propDecidable _) ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
      (mx + @ite _ (g.op = GateOp.and) (Classical.propDecidable _) 1 1)]) (List.replicate (k + 2) 0)).length = k + 2 + gs.length := by
    rw [foldl_snoc_length]; simp
  rw [getD_append_singleton, hlen]
  rcases hop with rfl | rfl <;> simp

lemma oVal_append_bin {k : Nat} (gs : List Gate) {op : GateOp}
    (hop : op = GateOp.and ∨ op = GateOp.or) (a b : Nat) :
    oVal k (gs ++ [⟨op, [a, b]⟩]) (k + 2 + gs.length) =
      ((oVal k gs a).1 + (oVal k gs b).1, (oVal k gs a).2 + (oVal k gs b).2) := by
  unfold oVal
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun (zs : List (Nat × Nat)) g =>
    let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
      let z := zs.getD j (0, 0)
      (acc.1 + z.1, acc.2 + z.2)) (0, 0)
    let h := (g.inputs.head?.map (fun j => zs.getD j (0, 0))).getD (0, 0)
    zs ++ [@ite _ (g.op = GateOp.not) (Classical.propDecidable _) (h.2, h.1) ab])
    (List.ofFn (fun j : Fin k => ((@ite _ (j ∈ (Finset.univ : Finset (Fin k))) (Classical.propDecidable _) 1 0, 0) : Nat × Nat)) ++ [(0, 0), (0, 0)])).length = k + 2 + gs.length := by
    rw [foldl_snoc_length]; simp
  rw [getD_append_singleton, hlen]
  rcases hop with rfl | rfl <;> simp

lemma wVal_nil_input {k : Nat} (Y : Finset (Fin k)) (j : Fin k) :
    wVal Y [] j.val = @decide (j ∈ Y) (Classical.propDecidable _) := by
  unfold wVal Circuit.wires
  simp only [List.foldl_nil, List.getD]
  rw [List.getElem?_append_left (by simp)]
  simp [j.isLt]

lemma wVal_nil_false {k : Nat} (Y : Finset (Fin k)) : wVal Y [] k = false := by
  unfold wVal Circuit.wires
  simp [List.getD, List.getElem?_append_right]

lemma wVal_nil_true {k : Nat} (Y : Finset (Fin k)) : wVal Y [] (k + 1) = true := by
  unfold wVal Circuit.wires
  simp [List.getD, List.getElem?_append_right]

lemma tVal_nil (k : Nat) (w : Nat) : tVal k [] w = 0 := by
  unfold tVal
  simp only [List.foldl_nil, List.getD, List.getElem?_replicate]
  split_ifs <;> rfl

lemma oVal_nil_input {k : Nat} (j : Fin k) : oVal k [] j.val = (1, 0) := by
  unfold oVal
  simp only [List.foldl_nil, List.getD]
  rw [List.getElem?_append_left (by simp)]
  simp [j.isLt]

def bt (k : Nat) (op : GateOp) : Nat → List Gate → List Nat → List Gate × Nat
  | 0, gs, ws => (gs, ws.headD k)
  | d + 1, gs, ws =>
    if ws.length ≤ 1 then (gs, ws.headD k)
    else
      let m := ws.length / 2
      let (gs1, l) := bt k op d gs (ws.take m)
      let (gs2, r) := bt k op d gs1 (ws.drop m)
      (gs2 ++ [⟨op, [l, r]⟩], k + 2 + gs2.length)

open scoped Classical in
lemma bt_spec (k : Nat) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) :
    ∀ (d : Nat) (gs : List Gate) (ws : List Nat),
      OkGates k gs →
      ws ≠ [] →
      ws.length ≤ 2 ^ d →
      (∀ w ∈ ws, w < k + 2 + gs.length) →
      let res := bt k op d gs ws
      gs <+: res.1 ∧
      OkGates k res.1 ∧
      res.2 < k + 2 + res.1.length ∧
      (∀ Y : Finset (Fin k),
        wVal Y res.1 res.2 =
          if op = GateOp.and then ws.all (wVal Y gs) else ws.any (wVal Y gs)) ∧
      (∀ base : Nat, (∀ w ∈ ws, tVal k gs w ≤ base) → tVal k res.1 res.2 ≤ base + d) ∧
      (oVal k res.1 res.2).1 + (oVal k res.1 res.2).2 =
        (ws.map (fun w => (oVal k gs w).1 + (oVal k gs w).2)).sum := by
  intro d
  induction d with
  | zero =>
    intro gs ws hok hne hlen hwb
    rcases ws with _ | ⟨w, _ | _⟩
    · exact absurd rfl hne
    · refine ⟨List.prefix_refl _, hok, hwb w (List.mem_cons_self ..), ?_, ?_, ?_⟩
      · intro Y; rcases hop with rfl | rfl <;> simp [bt]
      · intro base hb; simpa [bt] using hb w (List.mem_cons_self ..)
      · simp [bt]
    · simp at hlen
  | succ d ih =>
    intro gs ws hok hne hlen hwb
    by_cases hle1 : ws.length ≤ 1
    · rcases ws with _ | ⟨w, _ | _⟩
      · exact absurd rfl hne
      · refine ⟨by simp [bt], by simpa [bt] using hok, by simpa [bt] using hwb w (List.mem_cons_self ..), ?_, ?_, ?_⟩
        · intro Y; rcases hop with rfl | rfl <;> simp [bt]
        · intro base hb
          have h1 := hb w (List.mem_cons_self ..)
          simp only [bt, List.length_singleton, le_refl, ↓reduceIte, List.headD_cons]
          omega
        · simp [bt]
      · simp at hle1
    · have hge2 : 2 ≤ ws.length := by omega
      let m := ws.length / 2
      have hm_eq : m = ws.length / 2 := rfl
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < ws.length := by omega
      have htake_ne : ws.take m ≠ [] := by
        intro h; have hl := congrArg List.length h; rw [List.length_take] at hl; simp only [List.length_nil] at hl; omega
      have hdrop_ne : ws.drop m ≠ [] := by
        intro h; have hl := congrArg List.length h; rw [List.length_drop] at hl; simp only [List.length_nil] at hl; omega
      have htake_len : (ws.take m).length ≤ 2 ^ d := by
        rw [List.length_take]; rw [Nat.pow_succ] at hlen; omega
      have hdrop_len : (ws.drop m).length ≤ 2 ^ d := by
        rw [List.length_drop]; rw [Nat.pow_succ] at hlen; omega
      have htake_wb : ∀ w ∈ ws.take m, w < k + 2 + gs.length :=
        fun w hw => hwb w (List.mem_of_mem_take hw)
      have hdrop_wb0 : ∀ w ∈ ws.drop m, w < k + 2 + gs.length :=
        fun w hw => hwb w (List.mem_of_mem_drop hw)
      have h1 := ih gs (ws.take m) hok htake_ne htake_len htake_wb
      set res1 := bt k op d gs (ws.take m) with hres1
      have hlen_le1 : gs.length ≤ res1.1.length := h1.1.length_le
      have hdrop_wb : ∀ w ∈ ws.drop m, w < k + 2 + res1.1.length :=
        fun w hw => lt_of_lt_of_le (hdrop_wb0 w hw) (by omega)
      have h2 := ih res1.1 (ws.drop m) h1.2.1 hdrop_ne hdrop_len hdrop_wb
      set res2 := bt k op d res1.1 (ws.drop m) with hres2
      have hlen_le2 : res1.1.length ≤ res2.1.length := h2.1.length_le
      have hl_lt : res1.2 < k + 2 + res2.1.length := lt_of_lt_of_le h1.2.2.1 (by omega)
      have hr_lt : res2.2 < k + 2 + res2.1.length := h2.2.2.1
      have hres_eq : bt k op (d + 1) gs ws = (res2.1 ++ [⟨op, [res1.2, res2.2]⟩], k + 2 + res2.1.length) := by
        simp only [bt, hle1, ↓reduceIte, m, ← hres1, ← hres2]
      rw [hres_eq]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact List.IsPrefix.trans h1.1 (List.IsPrefix.trans h2.1 (List.prefix_append _ _))
      · exact okGates_append_one h2.2.1 hop hl_lt hr_lt
      · simp
      · intro Y
        have hvl : wVal Y res2.1 res1.2 = wVal Y res1.1 res1.2 :=
          wVal_prefix Y h2.1 h1.2.2.1
        have hdrop_eq : ∀ w ∈ ws.drop m, wVal Y res1.1 w = wVal Y gs w :=
          fun w hw => wVal_prefix Y h1.1 (hdrop_wb0 w hw)
        have hsplit : ws = ws.take m ++ ws.drop m := (List.take_append_drop m ws).symm
        rcases hop with rfl | rfl
        · rw [wVal_append_and, hvl, h1.2.2.2.1 Y, h2.2.2.2.1 Y]
          simp only [↓reduceIte]
          have hall2 : (ws.drop m).all (wVal Y res1.1) = (ws.drop m).all (wVal Y gs) := by
            rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
            exact ⟨fun h x hx => by rw [← hdrop_eq x hx]; exact h x hx,
                   fun h x hx => by rw [hdrop_eq x hx]; exact h x hx⟩
          rw [hall2, ← List.all_append, ← hsplit]
        · rw [wVal_append_or, hvl, h1.2.2.2.1 Y, h2.2.2.2.1 Y]
          simp only [reduceCtorEq, ↓reduceIte]
          have hany2 : (ws.drop m).any (wVal Y res1.1) = (ws.drop m).any (wVal Y gs) := by
            rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
            exact ⟨fun ⟨x, hx, hv⟩ => ⟨x, hx, by rwa [← hdrop_eq x hx]⟩,
                   fun ⟨x, hx, hv⟩ => ⟨x, hx, by rwa [hdrop_eq x hx]⟩⟩
          rw [hany2, ← List.any_append, ← hsplit]
      · intro base hb
        rw [tVal_append_bin res2.1 hop res1.2 res2.2]
        have htl : tVal k res2.1 res1.2 = tVal k res1.1 res1.2 :=
          tVal_prefix h2.1 h1.2.2.1
        rw [htl]
        have ht1 := h1.2.2.2.2.1 base (fun w hw => hb w (List.mem_of_mem_take hw))
        have ht2 := h2.2.2.2.2.1 base (fun w hw => by
          rw [tVal_prefix h1.1 (hdrop_wb0 w hw)]
          exact hb w (List.mem_of_mem_drop hw))
        omega
      · rw [oVal_append_bin res2.1 hop res1.2 res2.2]
        have hol : oVal k res2.1 res1.2 = oVal k res1.1 res1.2 :=
          oVal_prefix h2.1 h1.2.2.1
        rw [hol]
        have ho1 := h1.2.2.2.2.2
        have ho2 := h2.2.2.2.2.2
        have hmap2 : (ws.drop m).map (fun w => (oVal k res1.1 w).1 + (oVal k res1.1 w).2) =
            (ws.drop m).map (fun w => (oVal k gs w).1 + (oVal k gs w).2) := by
          apply List.map_congr_left
          intro w hw
          rw [oVal_prefix h1.1 (hdrop_wb0 w hw)]
        rw [hmap2] at ho2
        have hsplit : ws = ws.take m ++ ws.drop m := (List.take_append_drop m ws).symm
        conv_rhs => rw [hsplit, List.map_append, List.sum_append]
        omega

def buildGroups (k p : Nat) (base : Nat) : Nat → List Gate → List Gate × List Nat
  | 0, gs => (gs, [])
  | r + 1, gs =>
    let (gs1, outs) := buildGroups k p base r gs
    let grp := List.ofFn (fun t : Fin p => base + r * p + t.val)
    let (gs2, w) := bt k GateOp.and (Nat.clog 2 p) gs1 grp
    (gs2, outs ++ [w])

lemma buildGroups_spec (k p base : Nat) (hp : 0 < p) :
    ∀ (r : Nat) (gs : List Gate),
      OkGates k gs →
      base + r * p ≤ k →
      let res := buildGroups k p base r gs
      gs <+: res.1 ∧
      OkGates k res.1 ∧
      res.2.length = r ∧
      (∀ w ∈ res.2, w < k + 2 + res.1.length) ∧
      (∀ Y : Finset (Fin k), ∀ idx : Fin r,
        wVal Y res.1 (res.2.getD idx.val 0) =
          (List.ofFn (fun t : Fin p => base + idx.val * p + t.val)).all (wVal Y [])) ∧
      (∀ w ∈ res.2, tVal k res.1 w ≤ Nat.clog 2 p) ∧
      (res.2.map (fun w => (oVal k res.1 w).1 + (oVal k res.1 w).2)).sum = r * p := by
  intro r
  induction r with
  | zero =>
    intro gs hok _
    refine ⟨List.prefix_refl _, hok, rfl, fun _ h => by simp [buildGroups] at h, fun _ idx => idx.elim0,
      fun _ h => by simp [buildGroups] at h, by simp [buildGroups]⟩
  | succ r ih =>
    intro gs hok hbound
    have hbound1 : base + r * p ≤ k := by
      have : r * p ≤ (r + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ r)
      omega
    have h1 := ih gs hok hbound1
    set res1 := buildGroups k p base r gs with hres1
    let grp := List.ofFn (fun t : Fin p => base + r * p + t.val)
    have hgrp_ne : grp ≠ [] := by
      intro h; have := congrArg List.length h; simp [grp] at this; omega
    have hgrp_len : grp.length ≤ 2 ^ (Nat.clog 2 p) := by
      simp only [grp, List.length_ofFn]
      exact Nat.le_pow_clog (by norm_num) p
    have hgrp_lt : ∀ w ∈ grp, w < k := by
      intro w hw
      simp only [grp, List.mem_ofFn] at hw
      obtain ⟨t, rfl⟩ := hw
      have hmul : (r + 1) * p = r * p + p := Nat.succ_mul r p
      omega
    have hgrp_wb : ∀ w ∈ grp, w < k + 2 + res1.1.length :=
      fun w hw => lt_of_lt_of_le (hgrp_lt w hw) (by omega)
    have h2 := bt_spec k GateOp.and (Or.inl rfl) (Nat.clog 2 p) res1.1 grp h1.2.1 hgrp_ne hgrp_len hgrp_wb
    set res2 := bt k GateOp.and (Nat.clog 2 p) res1.1 grp with hres2
    have hres_eq : buildGroups k p base (r + 1) gs = (res2.1, res1.2 ++ [res2.2]) := by
      simp only [buildGroups, ← hres1, grp, ← hres2]
    rw [hres_eq]
    dsimp only
    refine ⟨List.IsPrefix.trans h1.1 h2.1, h2.2.1, by simp [h1.2.2.1], ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with hmem | hmem
      · exact lt_of_lt_of_le (h1.2.2.2.1 w hmem) (by have := h2.1.length_le; omega)
      · simp only [List.mem_singleton] at hmem; subst hmem; exact h2.2.2.1
    · intro Y idx
      rw [getD_append_singleton, h1.2.2.1]
      by_cases hlt : idx.val < r
      · rw [if_pos hlt]
        have hwlt : res1.2.getD idx.val 0 < k + 2 + res1.1.length := by
          have hmem : res1.2.getD idx.val 0 ∈ res1.2 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [h1.2.2.1]; exact hlt), Option.getD_some]
            exact List.getElem_mem _
          exact h1.2.2.2.1 _ hmem
        rw [wVal_prefix Y h2.1 hwlt]
        exact h1.2.2.2.2.1 Y ⟨idx.val, hlt⟩
      · have heq : idx.val = r := by omega
        rw [if_neg hlt, if_pos heq]
        rw [h2.2.2.2.1 Y]
        simp only [↓reduceIte, heq]
        rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
        constructor
        · intro h w hw
          have hw' : w < k := hgrp_lt w hw
          have hpref : ([] : List Gate) <+: res1.1 := List.nil_prefix
          rw [← wVal_prefix Y hpref (by simp; omega)]
          exact h w hw
        · intro h w hw
          have hw' : w < k := hgrp_lt w hw
          have hpref : ([] : List Gate) <+: res1.1 := List.nil_prefix
          rw [wVal_prefix Y hpref (by simp; omega)]
          exact h w hw
    · intro w hw
      rcases List.mem_append.mp hw with hmem | hmem
      · rw [tVal_prefix h2.1 (h1.2.2.2.1 w hmem)]
        exact h1.2.2.2.2.2.1 w hmem
      · simp only [List.mem_singleton] at hmem; subst hmem
        have htb := h2.2.2.2.2.1 0 (fun w' hw' => by
          have hlt' := hgrp_lt w' hw'
          rw [tVal_prefix (List.nil_prefix : ([] : List Gate) <+: res1.1) (by simp; omega), tVal_nil])
        simpa using htb
    · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hmap1 : res1.2.map (fun w => (oVal k res2.1 w).1 + (oVal k res2.1 w).2) =
          res1.2.map (fun w => (oVal k res1.1 w).1 + (oVal k res1.1 w).2) := by
        apply List.map_congr_left
        intro w hw
        rw [oVal_prefix h2.1 (h1.2.2.2.1 w hw)]
      rw [hmap1, h1.2.2.2.2.2.2, h2.2.2.2.2.2]
      have hmap_grp : grp.map (fun w => (oVal k res1.1 w).1 + (oVal k res1.1 w).2) = List.replicate p 1 := by
        apply List.ext_getElem
        · simp [grp]
        · intro t ht1 ht2
          simp only [List.getElem_map, List.getElem_replicate, grp, List.getElem_ofFn]
          have hlt' : base + r * p + t < k := by
            have hmul : (r + 1) * p = r * p + p := Nat.succ_mul r p
            simp only [List.length_map, grp, List.length_ofFn] at ht1
            omega
          rw [oVal_prefix (List.nil_prefix : ([] : List Gate) <+: res1.1) (by simp; omega)]
          have h0 := oVal_nil_input (k := k) ⟨base + r * p + t, hlt'⟩
          dsimp only at h0
          rw [h0]
          rfl
      rw [hmap_grp, List.sum_replicate, smul_eq_mul, mul_one, Nat.succ_mul]

lemma buildBlockS_exists (k p q base : Nat) (hp : 0 < p) (hq : 0 < q) (hbound : base + p * q ≤ k) :
    ∃ D : Circuit,
      (FanInTwo D ∧ NestedCover.ReadsBack (k + 2) D ∧ D.output < k + 2 + D.size) ∧
      tVal k D.gates D.output ≤ Nat.clog 2 p + Nat.clog 2 q ∧
      (oVal k D.gates D.output).1 + (oVal k D.gates D.output).2 ≤ p * q ∧
      ∀ Y : Finset (Fin k),
        wVal Y D.gates D.output = true ↔
          ∃ r : Fin q, ∀ t : Fin p,
            ∃ h : base + r.val * p + t.val < k, (⟨base + r.val * p + t.val, h⟩ : Fin k) ∈ Y := by
  classical
  have hbound' : base + q * p ≤ k := by rwa [Nat.mul_comm]
  have hG := buildGroups_spec k p base hp q [] (okGates_nil k) hbound'
  set resG := buildGroups k p base q [] with hresG
  have hne : resG.2 ≠ [] := by
    intro h; have := congrArg List.length h; rw [hG.2.2.1] at this; simp at this; omega
  have hlen : resG.2.length ≤ 2 ^ (Nat.clog 2 q) := by
    rw [hG.2.2.1]; exact Nat.le_pow_clog (by norm_num) q
  have hOR := bt_spec k GateOp.or (Or.inr rfl) (Nat.clog 2 q) resG.1 resG.2 hG.2.1 hne hlen hG.2.2.2.1
  set res := bt k GateOp.or (Nat.clog 2 q) resG.1 resG.2 with hres
  refine ⟨⟨res.1, res.2⟩, okGates_valid hOR.2.1 hOR.2.2.1, ?_, ?_, ?_⟩
  · exact hOR.2.2.2.2.1 (Nat.clog 2 p) hG.2.2.2.2.2.1
  · rw [hOR.2.2.2.2.2, hG.2.2.2.2.2.2, Nat.mul_comm]
  · intro Y
    rw [hOR.2.2.2.1 Y]
    simp only [reduceCtorEq, ↓reduceIte, List.any_eq_true]
    constructor
    · rintro ⟨w, hw, hval⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
      have hidxq : idx < q := by rwa [hG.2.2.1] at hidx
      have hget : resG.2.getD idx 0 = resG.2[idx] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      have hall := hG.2.2.2.2.1 Y ⟨idx, hidxq⟩
      rw [hget, hval] at hall
      have hall' : (List.ofFn (fun t : Fin p => base + idx * p + t.val)).all (wVal Y []) = true := hall.symm
      rw [List.all_eq_true] at hall'
      refine ⟨⟨idx, hidxq⟩, fun t => ?_⟩
      have hlt : base + idx * p + t.val < k := by
        have h1 : idx * p + p ≤ q * p := by
          have : (idx + 1) * p ≤ q * p := Nat.mul_le_mul_right p hidxq
          rwa [Nat.succ_mul] at this
        omega
      refine ⟨hlt, ?_⟩
      have hwt := hall' (base + idx * p + t.val) (List.mem_ofFn.mpr ⟨t, rfl⟩)
      have h0 := wVal_nil_input (k := k) Y ⟨base + idx * p + t.val, hlt⟩
      dsimp only at h0
      rw [h0] at hwt
      exact @of_decide_eq_true _ (Classical.propDecidable _) hwt
    · rintro ⟨r, hr⟩
      have hidx : r.val < resG.2.length := by rw [hG.2.2.1]; exact r.isLt
      refine ⟨resG.2[r.val], List.getElem_mem hidx, ?_⟩
      have hget : resG.2.getD r.val 0 = resG.2[r.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      rw [← hget, hG.2.2.2.2.1 Y r, List.all_eq_true]
      intro w hw
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hw
      obtain ⟨hlt, hmem⟩ := hr t
      have h0 := wVal_nil_input (k := k) Y ⟨base + r.val * p + t.val, hlt⟩
      dsimp only at h0
      rw [h0]
      exact @decide_eq_true _ (Classical.propDecidable _) hmem

def threshRow (k x : Nat) : List Gate → Nat → List Nat → List Gate × List Nat
  | gs, _, [] => (gs, [])
  | gs, prev, cur :: rest =>
    let wAnd := k + 2 + gs.length
    let gs1 := gs ++ [⟨GateOp.and, [prev, x]⟩]
    let wOr := k + 2 + gs1.length
    let gs2 := gs1 ++ [⟨GateOp.or, [cur, wAnd]⟩]
    let (gs3, tail) := threshRow k x gs2 cur rest
    (gs3, wOr :: tail)

lemma threshRow_spec (k x : Nat) (hx : x < k) :
    ∀ (rest : List Nat) (gs : List Gate) (prev : Nat),
      OkGates k gs →
      prev < k + 2 + gs.length →
      (∀ w ∈ rest, w < k + 2 + gs.length) →
      let res := threshRow k x gs prev rest
      gs <+: res.1 ∧
      OkGates k res.1 ∧
      res.2.length = rest.length ∧
      (∀ w ∈ res.2, w < k + 2 + res.1.length) ∧
      (∀ Y : Finset (Fin k), ∀ r : Nat, r < rest.length →
        wVal Y res.1 (res.2.getD r 0) =
          (wVal Y gs (rest.getD r 0) || (wVal Y gs ((prev :: rest).getD r 0) && wVal Y [] x))) := by
  intro rest
  induction rest with
  | nil =>
    intro gs prev hok _ _
    refine ⟨List.prefix_refl _, hok, rfl, fun _ h => by simp [threshRow] at h, fun _ _ hr => by simp at hr⟩
  | cons cur tail ih =>
    intro gs prev hok hprev hwb
    have hcur : cur < k + 2 + gs.length := hwb cur (List.mem_cons_self ..)
    have htail : ∀ w ∈ tail, w < k + 2 + gs.length := fun w hw => hwb w (List.mem_cons_of_mem _ hw)
    let wAnd := k + 2 + gs.length
    let gs1 := gs ++ [⟨GateOp.and, [prev, x]⟩]
    have hok1 : OkGates k gs1 := okGates_append_one hok (Or.inl rfl) hprev (by omega)
    let wOr := k + 2 + gs1.length
    let gs2 := gs1 ++ [⟨GateOp.or, [cur, wAnd]⟩]
    have hok2 : OkGates k gs2 := okGates_append_one hok1 (Or.inr rfl)
      (by simp [gs1]; omega) (by simp [gs1, wAnd])
    have hp12 : gs <+: gs2 := List.IsPrefix.trans (List.prefix_append _ _) (List.prefix_append _ _)
    have hcur2 : cur < k + 2 + gs2.length := by simp [gs2, gs1]; omega
    have htail2 : ∀ w ∈ tail, w < k + 2 + gs2.length :=
      fun w hw => lt_of_lt_of_le (htail w hw) (by simp [gs2, gs1])
    have hih := ih gs2 cur hok2 hcur2 htail2
    set res3 := threshRow k x gs2 cur tail with hres3
    have hres_eq : threshRow k x gs prev (cur :: tail) = (res3.1, wOr :: res3.2) := by
      simp only [threshRow, wAnd, gs1, wOr, gs2, ← hres3]
    rw [hres_eq]
    dsimp only
    refine ⟨List.IsPrefix.trans hp12 hih.1, hih.2.1, by simp [hih.2.2.1], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · have := hih.1.length_le
        have : wOr < k + 2 + gs2.length := by simp [wOr, gs2]
        omega
      · exact hih.2.2.2.1 w hmem
    · intro Y r hr
      cases r with
      | zero =>
        simp only [List.getD_cons_zero]
        have hwOr_lt : wOr < k + 2 + gs2.length := by simp [wOr, gs2]
        rw [wVal_prefix Y hih.1 hwOr_lt]
        have h1 : wVal Y gs2 wOr = (wVal Y gs1 cur || wVal Y gs1 wAnd) :=
          wVal_append_or Y gs1 cur wAnd
        rw [h1]
        have h2 : wVal Y gs1 cur = wVal Y gs cur := wVal_prefix Y (List.prefix_append _ _) hcur
        have h3 : wVal Y gs1 wAnd = (wVal Y gs prev && wVal Y gs x) :=
          wVal_append_and Y gs prev x
        have h4 : wVal Y gs x = wVal Y [] x :=
          wVal_prefix Y List.nil_prefix (by simp; omega)
        rw [h2, h3, h4]
      | succ r' =>
        simp only [List.getD_cons_succ]
        have hr' : r' < tail.length := by simp at hr; omega
        rw [hih.2.2.2.2 Y r' hr']
        have hw1 : tail.getD r' 0 < k + 2 + gs.length := by
          apply htail
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
          exact List.getElem_mem hr'
        have hw2 : (cur :: tail).getD r' 0 < k + 2 + gs.length := by
          apply hwb
          have hlt' : r' < (cur :: tail).length := by simp; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
          exact List.getElem_mem hlt'
        rw [wVal_prefix Y hp12 hw1, wVal_prefix Y hp12 hw2]

def buildThresh (k p base : Nat) : Nat → List Gate × List Nat
  | 0 => ([], List.replicate p k)
  | t + 1 =>
    let (gs, rest) := buildThresh k p base t
    threshRow k (base + t) gs (k + 1) rest

open scoped Classical in
lemma buildThresh_spec (k p base : Nat) :
    ∀ (t : Nat), base + t ≤ k →
      let res := buildThresh k p base t
      OkGates k res.1 ∧
      res.2.length = p ∧
      (∀ w ∈ res.2, w < k + 2 + res.1.length) ∧
      ∀ Y : Finset (Fin k),
        let cnt := ((Finset.range t).filter (fun s => ∃ h : base + s < k, (⟨base + s, h⟩ : Fin k) ∈ Y)).card
        ∀ r : Nat, r < p →
          wVal Y res.1 (res.2.getD r 0) = decide (r + 1 ≤ cnt) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨okGates_nil k, by simp [buildThresh], ?_, ?_⟩
    · intro w hw
      simp only [buildThresh, List.mem_replicate] at hw
      omega
    · intro Y cnt r hr
      have hcnt : cnt = 0 := by simp [cnt]
      rw [hcnt]
      have hget : (List.replicate p k).getD r 0 = k := by
        simp [List.getD, List.getElem?_replicate, hr]
      simp only [buildThresh, hget, wVal_nil_false]
      simp
  | succ t ih =>
    intro hbound
    have h1 := ih (by omega)
    set res1 := buildThresh k p base t with hres1
    have hxlt : base + t < k := by omega
    have hrow := threshRow_spec k (base + t) hxlt res1.2 res1.1 (k + 1) h1.1 (by omega) h1.2.2.1
    set res2 := threshRow k (base + t) res1.1 (k + 1) res1.2 with hres2
    have hres_eq : buildThresh k p base (t + 1) = res2 := by
      simp only [buildThresh, ← hres1, ← hres2]
    rw [hres_eq]
    refine ⟨hrow.2.1, by rw [hrow.2.2.1, h1.2.1], hrow.2.2.2.1, ?_⟩
    intro Y cnt r hr
    have hr' : r < res1.2.length := by rw [h1.2.1]; exact hr
    rw [hrow.2.2.2.2 Y r hr']
    set cnt1 := ((Finset.range t).filter (fun s => ∃ h : base + s < k, (⟨base + s, h⟩ : Fin k) ∈ Y)).card with hcnt1
    have hcur : wVal Y res1.1 (res1.2.getD r 0) = decide (r + 1 ≤ cnt1) := h1.2.2.2 Y r hr
    have hprev : wVal Y res1.1 (((k + 1) :: res1.2).getD r 0) = decide (r ≤ cnt1) := by
      cases r with
      | zero =>
        simp only [List.getD_cons_zero, Nat.zero_le, decide_true]
        rw [wVal_prefix Y List.nil_prefix (by simp), wVal_nil_true]
      | succ r' =>
        simp only [List.getD_cons_succ]
        exact h1.2.2.2 Y r' (by omega)
    have hxin : wVal Y [] (base + t) = decide ((⟨base + t, hxlt⟩ : Fin k) ∈ Y) := by
      have h0 := wVal_nil_input (k := k) Y ⟨base + t, hxlt⟩
      dsimp only at h0
      rw [h0]
      exact decide_eq_decide.mpr Iff.rfl
    have hcnt_eq : cnt = cnt1 + if (⟨base + t, hxlt⟩ : Fin k) ∈ Y then 1 else 0 := by
      have hrng : Finset.range (t + 1) = insert t (Finset.range t) := Finset.range_add_one
      have hnot : t ∉ Finset.range t := by simp
      simp only [cnt, hrng, Finset.filter_insert]
      by_cases hm : (⟨base + t, hxlt⟩ : Fin k) ∈ Y
      · have hex : ∃ h : base + t < k, (⟨base + t, h⟩ : Fin k) ∈ Y := ⟨hxlt, hm⟩
        rw [if_pos hex, if_pos hm, Finset.card_insert_of_notMem (fun hc => hnot (Finset.mem_filter.mp hc).1)]
      · have hnex : ¬ (∃ h : base + t < k, (⟨base + t, h⟩ : Fin k) ∈ Y) := by
          rintro ⟨_, h⟩; exact hm h
        rw [if_neg hnex, if_neg hm, Nat.add_zero]
    rw [hcur, hprev, hxin, hcnt_eq]
    by_cases hm : (⟨base + t, hxlt⟩ : Fin k) ∈ Y
    · simp only [hm, decide_true, Bool.and_true, ↓reduceIte]
      by_cases hle : r ≤ cnt1
      · have h1' : r + 1 ≤ cnt1 + 1 := by omega
        simp [hle, h1']
      · have h1' : ¬ (r + 1 ≤ cnt1) := by omega
        have h2' : ¬ (r + 1 ≤ cnt1 + 1) := by omega
        simp [hle, h1', h2']
    · simp [hm]

lemma buildBlockNonS_exists (k p q base : Nat) (hp : 0 < p) (hq : 0 < q) (hbound : base + (p + q - 1) ≤ k) :
    ∃ D : Circuit,
      (FanInTwo D ∧ NestedCover.ReadsBack (k + 2) D ∧ D.output < k + 2 + D.size) ∧
      ∀ Y : Finset (Fin k),
        let B := Finset.univ.filter (fun x : Fin k => base ≤ x.val ∧ x.val < base + (p + q - 1))
        ((Y ∩ B).card < p → wVal Y D.gates D.output = false) ∧
        ((B \ Y).card < q → wVal Y D.gates D.output = true) := by
  classical
  let m := p + q - 1
  have hT := buildThresh_spec k p base m hbound
  set res := buildThresh k p base m with hres
  have hp1 : p - 1 < res.2.length := by rw [hT.2.1]; omega
  have hout_lt : res.2.getD (p - 1) 0 < k + 2 + res.1.length := by
    apply hT.2.2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1, Option.getD_some]
    exact List.getElem_mem hp1
  refine ⟨⟨res.1, res.2.getD (p - 1) 0⟩, okGates_valid hT.1 hout_lt, ?_⟩
  intro Y B
  have hval := hT.2.2.2 Y (p - 1) (by omega)
  have hp_eq : p - 1 + 1 = p := by omega
  rw [hp_eq] at hval
  have hcnt_eq : ((Finset.range m).filter (fun s => ∃ h : base + s < k, (⟨base + s, h⟩ : Fin k) ∈ Y)).card =
      (Y ∩ B).card := by
    apply Finset.card_bij (fun s hs => ⟨base + s, by
      have hs1 := (Finset.mem_filter.mp hs).1
      rw [Finset.mem_range] at hs1; omega⟩)
    · intro s hs
      obtain ⟨hs1, ⟨h', hm⟩⟩ := Finset.mem_filter.mp hs
      rw [Finset.mem_range] at hs1
      refine Finset.mem_inter.mpr ⟨hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
    · intro s1 _ s2 _ heq
      have := congrArg Fin.val heq
      dsimp at this; omega
    · intro x hx
      obtain ⟨hxY, hxB⟩ := Finset.mem_inter.mp hx
      have hxb := (Finset.mem_filter.mp hxB).2
      refine ⟨x.val - base, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, ?_⟩⟩, ?_⟩
      · convert hxY; omega
      · ext; simp; omega
  have hBcard : B.card = m := by
    have hbij : (Finset.range m).card = B.card := by
      apply Finset.card_bij (fun s hs => ⟨base + s, by rw [Finset.mem_range] at hs; omega⟩)
      · intro s hs
        rw [Finset.mem_range] at hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro s1 _ s2 _ heq
        have := congrArg Fin.val heq; dsimp at this; omega
      · intro x hx
        have hxb := (Finset.mem_filter.mp hx).2
        refine ⟨x.val - base, Finset.mem_range.mpr (by omega), ?_⟩
        ext; simp; omega
    rw [← hbij, Finset.card_range]
  have hpart : (Y ∩ B).card + (B \ Y).card = B.card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  constructor
  · intro hlt
    rw [hval]
    have hcnt2 : ((Finset.range m).filter (fun s => ∃ h : base + s < k, (⟨base + s, h⟩ : Fin k) ∈ Y)).card = (Y ∩ B).card := by
      convert hcnt_eq
    rw [hcnt2]
    exact decide_eq_false (by omega)
  · intro hlt
    rw [hval]
    have hcnt2 : ((Finset.range m).filter (fun s => ∃ h : base + s < k, (⟨base + s, h⟩ : Fin k) ∈ Y)).card = (Y ∩ B).card := by
      convert hcnt_eq
    rw [hcnt2]
    exact decide_eq_true (by omega)

end PEqualNP.Outside.L_lib_1463_aux

theorem PEqualNP.Outside.L_lib_1463 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let valid := fun (k : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (k+2) D ∧ D.output < k+2+D.size
let run := fun {k : Nat} (D : PEqualNP.CircuitLowerBounds.Circuit) (Y : Finset (Fin k)) =>
  ((D.wires (List.ofFn (fun j : Fin k => decide (j ∈ Y)) ++ [false,true])).getD D.output false)
let delay := fun (k c e : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) =>
  let times := D.gates.foldl (fun (ts : List Nat) g =>
    let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
    ts ++ [if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
      else mx+(if g.op=PEqualNP.CircuitLowerBounds.GateOp.and then c else e)]) (List.replicate (k+2) 0)
  times.getD D.output 0
let occ := fun {k : Nat} (J : Finset (Fin k)) (D : PEqualNP.CircuitLowerBounds.Circuit) =>
  let xs := List.ofFn (fun j : Fin k => ((if j ∈ J then 1 else 0, 0) : Nat × Nat)) ++ [(0,0),(0,0)]
  let ws := D.gates.foldl (fun (zs : List (Nat × Nat)) g =>
    let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
      let z := zs.getD j (0,0)
      (acc.1+z.1,acc.2+z.2)) (0,0)
    let h := (g.inputs.head?.map (fun j => zs.getD j (0,0))).getD (0,0)
    zs ++ [if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then (h.2,h.1) else ab]) xs
  ws.getD D.output (0,0)
∀ (n k : Nat) (R : Fin n → Fin n → Prop) (S T : Finset (Fin n)) (p q : Fin n → Nat),
  (∀ i, R i i) → (∀ i j h, R i j → R j h → R i h) → (∀ i j, R i j → R j i → i=j) →
  T ⊆ S → (∀ i, 0<p i ∧ 0<q i) → (∀ i ∈ S, p i=2 ∨ q i=2) →
  (∀ i ∈ T, ∃ u v : Nat, p i=2^u ∧ q i=2^v) →
  let ideal := fun (A : Finset (Fin n)) => ∀ i j, j ∈ A → R i j → i ∈ A
  let mono := fun (g : Finset (Fin n) → Finset (Fin k)) => ∀ A B, ideal A → ideal B → A ⊆ B → g A ⊆ g B
  let recovers := fun (g : Finset (Fin n) → Finset (Fin k)) (D : Fin n → PEqualNP.CircuitLowerBounds.Circuit) =>
    (∀ i, valid k (D i)) ∧ ∀ A, ideal A → ∀ Y i, (Y \ g A).card < p i → (g A \ Y).card < q i →
      run (D i) Y=decide (i ∈ A)
  let limit := fun (D : Fin n → PEqualNP.CircuitLowerBounds.Circuit) => ∀ i ∈ S, if i ∈ T then
    delay k 1 1 (D i) ≤ Nat.clog 2 (p i)+Nat.clog 2 (q i)
    else let m := occ (Finset.univ : Finset (Fin k)) (D i)
         m.1+m.2 ≤ p i*q i
  let cost := fun i => if i ∈ S then p i*q i else p i+q i-1
  (∀ g D, mono g → recovers g D → limit D →
    ∃ W : Fin n → Finset (Fin k), (∀ i ∈ S, (W i).card=p i*q i ∧
      ∀ j ∈ W i, ∀ A, ideal A → (j ∈ g A ↔ i ∈ A)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i≠j → Disjoint (W i) (W j)) ∧
  ((∃ g D, mono g ∧ recovers g D ∧ limit D) ↔ Finset.univ.sum cost ≤ k) := by
  intro valid run delay occ n k R S T p q hrefl htrans hanti hTS hpq_pos hS2 hT2 ideal mono recovers limit cost
  classical
  have hpart1 : ∀ g D, mono g → recovers g D → limit D →
      ∃ W : Fin n → Finset (Fin k),
        (∀ i ∈ S, (W i).card = p i * q i ∧
          ∀ j ∈ W i, ∀ A, ideal A → (j ∈ g A ↔ i ∈ A)) ∧
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (W i) (W j) := by
    intro g D hmono hrec hlim
    have hocc_all : ∀ i ∈ S, (occ (Finset.univ : Finset (Fin k)) (D i)).1 +
        (occ (Finset.univ : Finset (Fin k)) (D i)).2 ≤ p i * q i := by
      intro i hiS
      have hli := hlim i hiS
      by_cases hiT : i ∈ T
      · rw [if_pos hiT] at hli
        obtain ⟨u, v, hpu, hqv⟩ := hT2 i hiT
        have hcu : Nat.clog 2 (p i) ≤ u := by
          rw [hpu]; exact Nat.clog_le_of_le_pow (le_refl _)
        have hcv : Nat.clog 2 (q i) ≤ v := by
          rw [hqv]; exact Nat.clog_le_of_le_pow (le_refl _)
        have hdb := PEqualNP.Outside.L_lib_1463_aux.delay_occ_bound (k := k) (D i) (hrec.1 i).1
        have hdel : delay k 1 1 (D i) ≤ u + v := by omega
        have hpow : 2 ^ delay k 1 1 (D i) ≤ 2 ^ (u + v) :=
          Nat.pow_le_pow_right (by norm_num) hdel
        have hprod : 2 ^ (u + v) = p i * q i := by rw [pow_add, hpu, hqv]
        have hdb' : (occ (Finset.univ : Finset (Fin k)) (D i)).1 +
            (occ (Finset.univ : Finset (Fin k)) (D i)).2 ≤ 2 ^ delay k 1 1 (D i) := hdb
        omega
      · rw [if_neg hiT] at hli
        exact hli
    have hex_i : ∀ i ∈ S, ∃ Wi : Finset (Fin k), Wi.card = p i * q i ∧
        ∀ j ∈ Wi, ∀ A, ideal A → (j ∈ g A ↔ i ∈ A) := by
      intro i hiS
      obtain ⟨F, hFeval, hFcnt, _⟩ :=
        PEqualNP.Outside.L_lib_1463_aux.unfold_circuit (k := k) (D i) (hrec.1 i).1
      have hFu : F.posCount Finset.univ + F.negCount Finset.univ ≤ p i * q i := by
        have h1 := hFcnt Finset.univ
        have h2 := hocc_all i hiS
        have h1a : F.posCount Finset.univ = (occ Finset.univ (D i)).1 := congrArg Prod.fst h1
        have h1b : F.negCount Finset.univ = (occ Finset.univ (D i)).2 := congrArg Prod.snd h1
        omega
      have hedge : ∀ A0 A1 : Finset (Fin n), ideal A0 → ideal A1 → A0 ⊆ A1 → i ∉ A0 → i ∈ A1 →
          let H := g A1 \ g A0
          F.posCount H = p i * q i ∧ F.negCount H = 0 ∧
          (∀ j ∈ H, F.posCount {j} ≤ 1) ∧
          (H.filter (fun j => F.posCount {j} = 1 ∧ F.negCount {j} = 0)).card = p i * q i := by
        intro A0 A1 hA0 hA1 hA01 hi0 hi1 H
        have hg01 : g A0 ⊆ g A1 := hmono A0 A1 hA0 hA1 hA01
        have hprot : ∀ Y, g A0 ⊆ Y → Y ⊆ g A1 →
            (((Y \ g A0).card < p i → F.eval Y = false) ∧ ((g A1 \ Y).card < q i → F.eval Y = true)) := by
          intro Y h1 h2
          refine ⟨fun hc => ?_, fun hc => ?_⟩
          · have h0 : (g A0 \ Y).card = 0 := by
              rw [Finset.sdiff_eq_empty_iff_subset.mpr h1]; simp
            have h0' : (@sdiff (Finset (Fin k)) (@Finset.instSDiff (Fin k) (fun a b => Classical.propDecidable (a = b))) (g A0) Y).card < q i := by
              have he : (@sdiff (Finset (Fin k)) (@Finset.instSDiff (Fin k) (fun a b => Classical.propDecidable (a = b))) (g A0) Y).card = 0 := by convert h0
              rw [he]; exact (hpq_pos i).2
            have hr := hrec.2 A0 hA0 Y i (by convert hc) h0'
            dsimp only [run] at hr
            rw [hFeval, hr]
            exact @decide_eq_false (i ∈ A0) (Classical.propDecidable _) hi0
          · have h0 : (Y \ g A1).card = 0 := by
              rw [Finset.sdiff_eq_empty_iff_subset.mpr h2]; simp
            have h0' : (@sdiff (Finset (Fin k)) (@Finset.instSDiff (Fin k) (fun a b => Classical.propDecidable (a = b))) Y (g A1)).card < p i := by
              have he : (@sdiff (Finset (Fin k)) (@Finset.instSDiff (Fin k) (fun a b => Classical.propDecidable (a = b))) Y (g A1)).card = 0 := by convert h0
              rw [he]; exact (hpq_pos i).1
            have hr := hrec.2 A1 hA1 Y i h0' (by convert hc)
            dsimp only [run] at hr
            rw [hFeval, hr]
            exact @decide_eq_true (i ∈ A1) (Classical.propDecidable _) hi1
        have hcb := PEqualNP.Outside.L_lib_1463_aux.core_both F (g A0) (g A1) (p i) (q i)
          (hpq_pos i).1 (hpq_pos i).2 (hS2 i hiS) hg01 hprot
        have hle : F.posCount (g A1 \ g A0) + F.negCount (g A1 \ g A0) ≤ p i * q i := by
          have hp1 := PEqualNP.Outside.L_lib_1463_aux.SForm.posCount_mono F (Finset.subset_univ (g A1 \ g A0))
          have hn1 := PEqualNP.Outside.L_lib_1463_aux.SForm.negCount_mono F (Finset.subset_univ (g A1 \ g A0))
          omega
        exact hcb.2 hle
      let Wi : Finset (Fin k) := Finset.univ.filter (fun j => F.posCount {j} = 1)
      have hW_sub : ∀ A0 A1 : Finset (Fin n), ideal A0 → ideal A1 → A0 ⊆ A1 → i ∉ A0 → i ∈ A1 →
          Wi ⊆ g A1 \ g A0 ∧ Wi.card = p i * q i := by
        intro A0 A1 hA0 hA1 hA01 hi0 hi1
        obtain ⟨hPH, hNH, hle1, hfc⟩ := hedge A0 A1 hA0 hA1 hA01 hi0 hi1
        set H := g A1 \ g A0
        have hsplit : F.posCount Finset.univ = F.posCount (Finset.univ \ H) + F.posCount H := by
          have hu : (Finset.univ \ H) ∪ H = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ H)
          conv_lhs => rw [← hu]
          exact PEqualNP.Outside.L_lib_1463_aux.SForm.posCount_add_disjoint Finset.sdiff_disjoint F
        have hout0 : F.posCount (Finset.univ \ H) = 0 := by omega
        have hsub : Wi ⊆ H := by
          intro j hj
          have hj1 : F.posCount {j} = 1 := (Finset.mem_filter.mp hj).2
          by_contra hjH
          have hjout : ({j} : Finset (Fin k)) ⊆ Finset.univ \ H :=
            Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjH⟩)
          have hle0 := PEqualNP.Outside.L_lib_1463_aux.SForm.posCount_mono F hjout
          omega
        have heq : Wi = H.filter (fun j => F.posCount {j} = 1 ∧ F.negCount {j} = 0) := by
          ext j
          simp only [Wi, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hj1
            have hjH : j ∈ H := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩)
            have hjN : F.negCount {j} = 0 := by
              have := PEqualNP.Outside.L_lib_1463_aux.SForm.negCount_mono F (Finset.singleton_subset_iff.mpr hjH)
              omega
            exact ⟨hjH, hj1, hjN⟩
          · intro ⟨_, hj1, _⟩
            exact hj1
        refine ⟨hsub, ?_⟩
        rw [heq]; convert hfc
      let Li : Finset (Fin n) := Finset.univ.filter (fun x => R x i)
      let Li0 : Finset (Fin n) := Li \ {i}
      let Ui : Finset (Fin n) := Finset.univ.filter (fun x => ¬ R i x)
      have hLi_ideal : ideal Li := by
        intro a b hb hab
        have hbi : R b i := (Finset.mem_filter.mp hb).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, htrans a b i hab hbi⟩
      have hLi0_ideal : ideal Li0 := by
        intro a b hb hab
        have hb' := Finset.mem_sdiff.mp hb
        have hbi : R b i := (Finset.mem_filter.mp hb'.1).2
        have hne : b ≠ i := by simpa using hb'.2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, htrans a b i hab hbi⟩, ?_⟩
        simp only [Finset.mem_singleton]
        rintro rfl
        exact hne (hanti b a hbi hab)
      have hUi_ideal : ideal Ui := by
        intro a b hb hab
        have hnb : ¬ R i b := (Finset.mem_filter.mp hb).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun hia => hnb (htrans i a b hia hab)⟩
      have huniv_ideal : ideal Finset.univ := fun _ _ _ _ => Finset.mem_univ _
      have hiLi : i ∈ Li := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrefl i⟩
      have hiLi0 : i ∉ Li0 := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self i)
      have hiUi : i ∉ Ui := fun h => (Finset.mem_filter.mp h).2 (hrefl i)
      have hpair1 := hW_sub Li0 Li hLi0_ideal hLi_ideal Finset.sdiff_subset hiLi0 hiLi
      have hpair2 := hW_sub Ui Finset.univ hUi_ideal huniv_ideal (Finset.subset_univ _) hiUi (Finset.mem_univ i)
      refine ⟨Wi, hpair1.2, fun j hj A hA => ?_⟩
      constructor
      · intro hjA
        by_contra hiA
        have hAU : A ⊆ Ui := by
          intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun hix => hiA (hA i x hx hix)⟩
        have hgAU : g A ⊆ g Ui := hmono A Ui hA hUi_ideal hAU
        have hjU : j ∈ g Ui := hgAU hjA
        exact (Finset.mem_sdiff.mp (hpair2.1 hj)).2 hjU
      · intro hiA
        have hLA : Li ⊆ A := by
          intro x hx
          exact hA x i hiA (Finset.mem_filter.mp hx).2
        have hgLA : g Li ⊆ g A := hmono Li A hLi_ideal hA hLA
        exact hgLA (Finset.mem_sdiff.mp (hpair1.1 hj)).1
    choose Wfun hWfun using hex_i
    refine ⟨fun i => if h : i ∈ S then Wfun i h else ∅, ?_, ?_⟩
    · intro i hiS
      simp only [dif_pos hiS]
      exact hWfun i hiS
    · intro i hiS j hjS hij
      simp only [dif_pos hiS, dif_pos hjS]
      rw [Finset.disjoint_left]
      intro x hxi hxj
      by_cases hji : R j i
      · have hnij : ¬ R i j := fun hijR => hij (hanti i j hijR hji)
        let Lj : Finset (Fin n) := Finset.univ.filter (fun y => R y j)
        have hLj : ideal Lj := fun a b hb hab =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, htrans a b j hab (Finset.mem_filter.mp hb).2⟩
        have hjLj : j ∈ Lj := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrefl j⟩
        have hiLj : i ∉ Lj := fun h => hnij (Finset.mem_filter.mp h).2
        have hx1 : x ∈ g Lj := ((hWfun j hjS).2 x hxj Lj hLj).mpr hjLj
        have hx2 : x ∉ g Lj := fun h => hiLj (((hWfun i hiS).2 x hxi Lj hLj).mp h)
        exact hx2 hx1
      · let Li : Finset (Fin n) := Finset.univ.filter (fun y => R y i)
        have hLi : ideal Li := fun a b hb hab =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, htrans a b i hab (Finset.mem_filter.mp hb).2⟩
        have hiLi : i ∈ Li := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hrefl i⟩
        have hjLi : j ∉ Li := fun h => hji (Finset.mem_filter.mp h).2
        have hx1 : x ∈ g Li := ((hWfun i hiS).2 x hxi Li hLi).mpr hiLi
        have hx2 : x ∉ g Li := fun h => hjLi (((hWfun j hjS).2 x hxj Li hLi).mp h)
        exact hx2 hx1
  refine ⟨hpart1, ?_⟩
  constructor
  · rintro ⟨g, D, hmono, hrec, hlim⟩
    obtain ⟨W, hWS, _⟩ := hpart1 g D hmono hrec hlim
    have hstep_cost : ∀ A A' : Finset (Fin n), ∀ i : Fin n,
        ideal A → ideal A' → A ⊆ A' → i ∉ A → i ∈ A' →
        cost i ≤ (g A' \ g A).card := by
      intro A A' i hA hA' hAA' hiA hiA'
      by_cases hiS : i ∈ S
      · have hcost : cost i = p i * q i := by simp [cost, hiS]
        rw [hcost, ← (hWS i hiS).1]
        apply Finset.card_le_card
        intro j hj
        refine Finset.mem_sdiff.mpr ⟨((hWS i hiS).2 j hj A' hA').mpr hiA', ?_⟩
        intro hjA
        exact hiA (((hWS i hiS).2 j hj A hA).mp hjA)
      · have hcost : cost i = p i + q i - 1 := by simp [cost, hiS]
        rw [hcost]
        by_contra hlt
        push_neg at hlt
        have hgAA' : g A ⊆ g A' := hmono A A' hA hA' hAA'
        let H := g A' \ g A
        let t := min H.card (p i - 1)
        obtain ⟨E, hEH, hEc⟩ := Finset.exists_subset_card_eq (Nat.min_le_left H.card (p i - 1))
        let Y := g A ∪ E
        have hdisj : Disjoint (g A) E := Finset.disjoint_of_subset_right hEH Finset.disjoint_sdiff
        have hYA : Y \ g A = E := Finset.union_sdiff_cancel_left hdisj
        have hAY : g A \ Y = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
        have hYsub : Y ⊆ g A' := Finset.union_subset hgAA' (Finset.Subset.trans hEH Finset.sdiff_subset)
        have hYA' : Y \ g A' = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hYsub
        have hA'Y : g A' \ Y = H \ E := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union, Y, H]
          tauto
        have h1 : (Y \ g A).card < p i := by
          rw [hYA, hEc]
          have := (hpq_pos i).1
          have : t ≤ p i - 1 := Nat.min_le_right _ _
          omega
        have h2 : (g A \ Y).card < q i := by
          rw [hAY]; simp; exact (hpq_pos i).2
        have h3 : (Y \ g A').card < p i := by
          rw [hYA']; simp; exact (hpq_pos i).1
        have h4 : (g A' \ Y).card < q i := by
          rw [hA'Y]
          have hs := Finset.card_sdiff_add_card_eq_card hEH
          have hp0 := (hpq_pos i).1
          have hq0 := (hpq_pos i).2
          have hHcard : H.card < p i + q i - 1 := hlt
          omega
        have hr1 := hrec.2 A hA Y i (by convert h1) (by convert h2)
        have hr2 := hrec.2 A' hA' Y i (by convert h3) (by convert h4)
        have hd1 : @decide (i ∈ A) (Classical.propDecidable _) = false := @decide_eq_false _ (Classical.propDecidable _) hiA
        have hd2 : @decide (i ∈ A') (Classical.propDecidable _) = true := @decide_eq_true _ (Classical.propDecidable _) hiA'
        rw [hd1] at hr1
        rw [hd2] at hr2
        rw [hr1] at hr2
        exact absurd hr2 (by decide)
    have hchain : ∀ m : Nat, ∀ A : Finset (Fin n), ideal A →
        (Finset.univ \ A).card = m →
        (Finset.univ \ A).sum cost ≤ (g Finset.univ \ g A).card := by
      intro m
      induction m with
      | zero =>
        intro A _ hcard
        have hempty : Finset.univ \ A = ∅ := Finset.card_eq_zero.mp hcard
        rw [hempty]; simp
      | succ m ih =>
        intro A hA hcard
        set B := Finset.univ \ A with hBdef
        have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hiB, himin⟩ :=
          PEqualNP.Outside.L_lib_1463_aux.exists_minimal_poset R hrefl htrans hanti B hBne
        have hiA : i ∉ A := (Finset.mem_sdiff.mp hiB).2
        let A' := insert i A
        have hA' : ideal A' := by
          intro a b hb hab
          rcases Finset.mem_insert.mp hb with hbi | hbA
          · subst hbi
            by_cases haA : a ∈ A
            · exact Finset.mem_insert_of_mem haA
            · have haB : a ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haA⟩
              rw [himin a haB hab]
              exact Finset.mem_insert_self b A
          · exact Finset.mem_insert_of_mem (hA a b hbA hab)
        have hB' : Finset.univ \ A' = B \ {i} := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, B, A']
          tauto
        have hcard' : (Finset.univ \ A').card = m := by
          rw [hB']
          have hsub : ({i} : Finset (Fin n)) ⊆ B := Finset.singleton_subset_iff.mpr hiB
          have hs := Finset.card_sdiff_add_card_eq_card hsub
          simp only [Finset.card_singleton] at hs
          omega
        have hih := ih A' hA' hcard'
        have hstep := hstep_cost A A' i hA hA' (Finset.subset_insert i A) hiA (Finset.mem_insert_self i A)
        have hsum : B.sum cost = cost i + (Finset.univ \ A').sum cost := by
          rw [hB']
          have h1 := Finset.add_sum_erase B cost hiB
          have heq : B.erase i = B \ {i} := by ext x; simp [and_comm]
          rw [heq] at h1
          exact h1.symm
        have hsub1 : g A ⊆ g A' := hmono A A' hA hA' (Finset.subset_insert i A)
        have hsub2 : g A' ⊆ g Finset.univ := hmono A' Finset.univ hA' (fun _ _ _ _ => Finset.mem_univ _) (Finset.subset_univ _)
        have hunion : (g Finset.univ \ g A') ∪ (g A' \ g A) = g Finset.univ \ g A := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, fun hxA => h2 (hsub1 hxA)⟩
            · exact ⟨hsub2 h1, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases hx : x ∈ g A'
            · exact Or.inr ⟨hx, h2⟩
            · exact Or.inl ⟨h1, hx⟩
        have hdisj : Disjoint (g Finset.univ \ g A') (g A' \ g A) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
        have hcard_add : (g Finset.univ \ g A).card = (g Finset.univ \ g A').card + (g A' \ g A).card := by
          rw [← hunion, Finset.card_union_of_disjoint hdisj]
        rw [hsum, hcard_add]
        omega
    have hempty_ideal : ideal ∅ := fun _ _ h => (Finset.notMem_empty _ h).elim
    have hres := hchain (Finset.univ \ (∅ : Finset (Fin n))).card ∅ hempty_ideal rfl
    have heq1 : (Finset.univ \ (∅ : Finset (Fin n))) = Finset.univ := by simp
    rw [heq1] at hres
    have hle_k : (g Finset.univ \ g ∅).card ≤ k := by
      calc (g Finset.univ \ g ∅).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = k := by simp
    exact le_trans hres hle_k
  · intro hsum_le
    let off : Fin n → Nat := fun i => (Finset.univ.filter (fun j : Fin n => j.val < i.val)).sum cost
    have hoff_bound : ∀ i : Fin n, off i + cost i ≤ k := by
      intro i
      let P := Finset.univ.filter (fun j : Fin n => j.val < i.val)
      have hi_not : i ∉ P := by simp [P]
      have h1 : (insert i P).sum cost = cost i + off i := Finset.sum_insert hi_not
      have h2 : (insert i P).sum cost ≤ Finset.univ.sum cost :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    have hoff_step : ∀ i j : Fin n, i.val < j.val → off i + cost i ≤ off j := by
      intro i j hij
      let Pi := Finset.univ.filter (fun x : Fin n => x.val < i.val)
      let Pj := Finset.univ.filter (fun x : Fin n => x.val < j.val)
      have hi_not : i ∉ Pi := by simp [Pi]
      have hsub : insert i Pi ⊆ Pj := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
        · have hxlt : x.val < i.val := (Finset.mem_filter.mp hx').2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hxlt hij⟩
      have h1 : (insert i Pi).sum cost = cost i + off i := Finset.sum_insert hi_not
      have h2 : (insert i Pi).sum cost ≤ Pj.sum cost :=
        Finset.sum_le_sum_of_subset hsub
      change off i + cost i ≤ Pj.sum cost
      omega
    let blk : Fin n → Finset (Fin k) := fun i =>
      Finset.univ.filter (fun x : Fin k => off i ≤ x.val ∧ x.val < off i + cost i)
    have hblk_disj : ∀ i j : Fin n, i ≠ j → Disjoint (blk i) (blk j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have h1 := (Finset.mem_filter.mp hxi).2
      have h2 := (Finset.mem_filter.mp hxj).2
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · have := hoff_step i j hlt; omega
      · exact hij (Fin.ext heq)
      · have := hoff_step j i hgt; omega
    let g : Finset (Fin n) → Finset (Fin k) := fun A => A.biUnion blk
    have hg_mono : mono g := fun A B _ _ hAB => Finset.biUnion_subset_biUnion_of_subset_left blk hAB
    have hD_ex : ∀ i : Fin n, ∃ Di : PEqualNP.CircuitLowerBounds.Circuit,
        valid k Di ∧
        (∀ A, ideal A → ∀ Y, (Y \ g A).card < p i → (g A \ Y).card < q i →
          run Di Y = decide (i ∈ A)) ∧
        (i ∈ S → if i ∈ T then delay k 1 1 Di ≤ Nat.clog 2 (p i) + Nat.clog 2 (q i)
          else let m := occ (Finset.univ : Finset (Fin k)) Di; m.1 + m.2 ≤ p i * q i) := by
      intro i
      by_cases hiS : i ∈ S
      · have hcost : cost i = p i * q i := by simp [cost, hiS]
        have hbd : off i + p i * q i ≤ k := by rw [← hcost]; exact hoff_bound i
        obtain ⟨Di, hval, hdel, hocc, hsem⟩ :=
          PEqualNP.Outside.L_lib_1463_aux.buildBlockS_exists k (p i) (q i) (off i) (hpq_pos i).1 (hpq_pos i).2 hbd
        refine ⟨Di, hval, ?_, ?_⟩
        · intro A _ Y hpY hqY
          have hrun_eq : run Di Y = PEqualNP.Outside.L_lib_1463_aux.wVal Y Di.gates Di.output := rfl
          rw [hrun_eq]
          by_cases hiA : i ∈ A
          · rw [decide_eq_true hiA]
            rw [hsem Y]
            by_contra hnot
            push_neg at hnot
            have hpick : ∀ r : Fin (q i), ∃ t : Fin (p i),
                ∃ h : off i + r.val * p i + t.val < k, (⟨off i + r.val * p i + t.val, h⟩ : Fin k) ∉ Y := by
              intro r
              obtain ⟨t, ht⟩ := hnot r
              have hlt : off i + r.val * p i + t.val < k := by
                have h1 : (r.val + 1) * p i ≤ q i * p i := Nat.mul_le_mul_right (p i) r.isLt
                rw [Nat.succ_mul] at h1
                have h2 : q i * p i = p i * q i := Nat.mul_comm _ _
                omega
              exact ⟨t, hlt, fun hm => ht hlt hm⟩
            choose tf htf_lt htf_not using hpick
            let fn : Fin (q i) → Fin k := fun r => ⟨off i + r.val * p i + (tf r).val, htf_lt r⟩
            have hfn_inj : Function.Injective fn := by
              intro r1 r2 heq
              have hv : off i + r1.val * p i + (tf r1).val = off i + r2.val * p i + (tf r2).val :=
                congrArg Fin.val heq
              have h1 : r1.val * p i + (tf r1).val = r2.val * p i + (tf r2).val := by omega
              have hdiv1 : (r1.val * p i + (tf r1).val) / p i = r1.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (hpq_pos i).1, Nat.div_eq_of_lt (tf r1).isLt, Nat.zero_add]
              have hdiv2 : (r2.val * p i + (tf r2).val) / p i = r2.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (hpq_pos i).1, Nat.div_eq_of_lt (tf r2).isLt, Nat.zero_add]
              exact Fin.ext (by rw [← hdiv1, h1, hdiv2])
            have hsub : (Finset.univ : Finset (Fin (q i))).image fn ⊆ g A \ Y := by
              intro x hx
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiA, ?_⟩, htf_not r⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
              · dsimp [fn]; omega
              · dsimp [fn]
                have h1 : (r.val + 1) * p i ≤ q i * p i := Nat.mul_le_mul_right (p i) r.isLt
                rw [Nat.succ_mul] at h1
                have h2 : q i * p i = p i * q i := Nat.mul_comm _ _
                omega
            have hcard : q i ≤ (g A \ Y).card := by
              calc q i = (Finset.univ : Finset (Fin (q i))).card := by simp
                _ = ((Finset.univ : Finset (Fin (q i))).image fn).card := (Finset.card_image_of_injective _ hfn_inj).symm
                _ ≤ (g A \ Y).card := Finset.card_le_card hsub
            omega
          · rw [decide_eq_false hiA]
            cases hv : PEqualNP.Outside.L_lib_1463_aux.wVal Y Di.gates Di.output with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨r, hr⟩ := (hsem Y).mp hv
              choose hlt hmem using hr
              let fn : Fin (p i) → Fin k := fun t => ⟨off i + r.val * p i + t.val, hlt t⟩
              have hfn_inj : Function.Injective fn := by
                intro t1 t2 heq
                have hv' := congrArg Fin.val heq
                dsimp [fn] at hv'
                exact Fin.ext (by omega)
              have hsub : (Finset.univ : Finset (Fin (p i))).image fn ⊆ Y \ g A := by
                intro x hx
                obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
                refine Finset.mem_sdiff.mpr ⟨hmem t, ?_⟩
                intro hmemg
                obtain ⟨j, hjA, hxblk⟩ := Finset.mem_biUnion.mp hmemg
                have hij : i ≠ j := fun heq => hiA (heq ▸ hjA)
                have hxblki : fn t ∈ blk i := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
                  · dsimp [fn]; omega
                  · dsimp [fn]
                    have h1 : (r.val + 1) * p i ≤ q i * p i := Nat.mul_le_mul_right (p i) r.isLt
                    rw [Nat.succ_mul] at h1
                    have h2 : q i * p i = p i * q i := Nat.mul_comm _ _
                    omega
                exact Finset.disjoint_left.mp (hblk_disj i j hij) hxblki hxblk
              have hcard : p i ≤ (Y \ g A).card := by
                calc p i = (Finset.univ : Finset (Fin (p i))).card := by simp
                  _ = ((Finset.univ : Finset (Fin (p i))).image fn).card := (Finset.card_image_of_injective _ hfn_inj).symm
                  _ ≤ (Y \ g A).card := Finset.card_le_card hsub
              omega
        · intro _
          split_ifs
          · exact hdel
          · exact hocc
      · have hcost : cost i = p i + q i - 1 := by simp [cost, hiS]
        have hbd : off i + (p i + q i - 1) ≤ k := by rw [← hcost]; exact hoff_bound i
        obtain ⟨Di, hval, hsem⟩ :=
          PEqualNP.Outside.L_lib_1463_aux.buildBlockNonS_exists k (p i) (q i) (off i) (hpq_pos i).1 (hpq_pos i).2 hbd
        refine ⟨Di, hval, ?_, fun h => absurd h hiS⟩
        intro A _ Y hpY hqY
        have hrun_eq : run Di Y = PEqualNP.Outside.L_lib_1463_aux.wVal Y Di.gates Di.output := rfl
        rw [hrun_eq]
        have hblk_eq : blk i = Finset.univ.filter (fun x : Fin k => off i ≤ x.val ∧ x.val < off i + (p i + q i - 1)) := by
          ext x; simp [blk, hcost]
        by_cases hiA : i ∈ A
        · rw [decide_eq_true hiA]
          apply (hsem Y).2
          have hsub : Finset.univ.filter (fun x : Fin k => off i ≤ x.val ∧ x.val < off i + (p i + q i - 1)) \ Y ⊆ g A \ Y := by
            rw [← hblk_eq]
            apply Finset.sdiff_subset_sdiff
            · intro x hx; exact Finset.mem_biUnion.mpr ⟨i, hiA, hx⟩
            · exact Finset.Subset.rfl
          exact lt_of_le_of_lt (Finset.card_le_card hsub) (by convert hqY)
        · rw [decide_eq_false hiA]
          apply (hsem Y).1
          have hsub : Y ∩ Finset.univ.filter (fun x : Fin k => off i ≤ x.val ∧ x.val < off i + (p i + q i - 1)) ⊆ Y \ g A := by
            rw [← hblk_eq]
            intro x hx
            obtain ⟨hxY, hxbi⟩ := Finset.mem_inter.mp hx
            refine Finset.mem_sdiff.mpr ⟨hxY, ?_⟩
            intro hxg
            obtain ⟨j, hjA, hxbj⟩ := Finset.mem_biUnion.mp hxg
            have hij : i ≠ j := fun heq => hiA (heq ▸ hjA)
            exact Finset.disjoint_left.mp (hblk_disj i j hij) hxbi hxbj
          exact lt_of_le_of_lt (Finset.card_le_card hsub) (by convert hpY)
    choose D hD using hD_ex
    exact ⟨g, D, hg_mono,
      ⟨fun i => (hD i).1, fun A hA Y i hpY hqY => by
        convert (hD i).2.1 A hA Y (by convert hpY) (by convert hqY)⟩,
      fun i hiS => by convert (hD i).2.2 hiS⟩
