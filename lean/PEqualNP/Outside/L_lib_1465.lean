import Mathlib
import PEqualNP.Defs

-- getD_append_singleton is adapted from L_lib_1452 (pequalnp-proofs, Apache-2.0).

namespace PEqualNP.Outside.L_lib_1465_aux

open PEqualNP.CircuitLowerBounds

inductive Fm (k : Nat) where
  | cst (b : Bool)
  | lit (j : Fin k) (pol : Bool)
  | and (l r : Fm k)
  | or (l r : Fm k)

namespace Fm
variable {k : Nat}

def ev (pv nv : Fin k → Bool) : Fm k → Bool
  | cst b => b
  | lit j pol => if pol then pv j else nv j
  | and l r => ev pv nv l && ev pv nv r
  | or l r => ev pv nv l || ev pv nv r

def neg : Fm k → Fm k
  | cst b => cst (!b)
  | lit j pol => lit j (!pol)
  | and l r => or (neg l) (neg r)
  | or l r => and (neg l) (neg r)

def cnt (J : Finset (Fin k)) : Fm k → Nat × Nat
  | cst _ => (0, 0)
  | lit j pol => if j ∈ J then (if pol then (1, 0) else (0, 1)) else (0, 0)
  | and l r => ((cnt J l).1 + (cnt J r).1, (cnt J l).2 + (cnt J r).2)
  | or l r => ((cnt J l).1 + (cnt J r).1, (cnt J l).2 + (cnt J r).2)

def dp : Fm k → Nat
  | cst _ => 0
  | lit _ _ => 0
  | and l r => max (dp l) (dp r) + 1
  | or l r => max (dp l) (dp r) + 1

lemma ev_neg (pv nv : Fin k → Bool) (h : ∀ j, nv j = !pv j) (F : Fm k) :
    ev pv nv (neg F) = !(ev pv nv F) := by
  induction F with
  | cst b => rfl
  | lit j pol => cases pol <;> simp [neg, ev, h]
  | and l r ihl ihr => simp [neg, ev, ihl, ihr]
  | or l r ihl ihr => simp [neg, ev, ihl, ihr]

lemma cnt_neg (J : Finset (Fin k)) (F : Fm k) :
    cnt J (neg F) = ((cnt J F).2, (cnt J F).1) := by
  induction F with
  | cst b => rfl
  | lit j pol => cases pol <;> by_cases hj : j ∈ J <;> simp [neg, cnt, hj]
  | and l r ihl ihr => simp [neg, cnt, ihl, ihr]
  | or l r ihl ihr => simp [neg, cnt, ihl, ihr]

lemma dp_neg (F : Fm k) : dp (neg F) = dp F := by
  induction F with
  | cst b => rfl
  | lit j pol => rfl
  | and l r ihl ihr => simp [neg, dp, ihl, ihr]
  | or l r ihl ihr => simp [neg, dp, ihl, ihr]

lemma cnt_empty (F : Fm k) : cnt ∅ F = (0, 0) := by
  induction F with
  | cst b => rfl
  | lit j pol => simp [cnt]
  | and l r ihl ihr => simp [cnt, ihl, ihr]
  | or l r ihl ihr => simp [cnt, ihl, ihr]

lemma ev_mono (F : Fm k) (pv1 nv1 pv2 nv2 : Fin k → Bool)
    (hp : ∀ j, 0 < (cnt {j} F).1 → pv1 j = true → pv2 j = true)
    (hn : ∀ j, 0 < (cnt {j} F).2 → nv1 j = true → nv2 j = true) :
    ev pv1 nv1 F = true → ev pv2 nv2 F = true := by
  induction F with
  | cst b => exact id
  | lit j pol =>
    cases pol
    · simpa [ev] using hn j (by simp [cnt])
    · simpa [ev] using hp j (by simp [cnt])
  | and l r ihl ihr =>
    simp only [ev, Bool.and_eq_true]
    intro ⟨h1, h2⟩
    exact ⟨ihl (fun j h => hp j (by simp [cnt]; omega)) (fun j h => hn j (by simp [cnt]; omega)) h1,
      ihr (fun j h => hp j (by simp [cnt]; omega)) (fun j h => hn j (by simp [cnt]; omega)) h2⟩
  | or l r ihl ihr =>
    simp only [ev, Bool.or_eq_true]
    rintro (h1 | h2)
    · exact Or.inl (ihl (fun j h => hp j (by simp [cnt]; omega)) (fun j h => hn j (by simp [cnt]; omega)) h1)
    · exact Or.inr (ihr (fun j h => hp j (by simp [cnt]; omega)) (fun j h => hn j (by simp [cnt]; omega)) h2)

lemma ev_indep (F : Fm k) (M : Finset (Fin k)) (pv1 nv1 pv2 nv2 : Fin k → Bool)
    (hp : (cnt M F).1 = 0 ∨ ∀ j ∈ M, pv1 j = pv2 j)
    (hn : (cnt M F).2 = 0 ∨ ∀ j ∈ M, nv1 j = nv2 j)
    (hp' : ∀ j ∉ M, pv1 j = pv2 j) (hn' : ∀ j ∉ M, nv1 j = nv2 j) :
    ev pv1 nv1 F = ev pv2 nv2 F := by
  induction F with
  | cst b => rfl
  | lit j pol =>
    by_cases hj : j ∈ M
    · cases pol
      · rcases hn with h | h
        · simp [cnt, hj] at h
        · simp [ev, h j hj]
      · rcases hp with h | h
        · simp [cnt, hj] at h
        · simp [ev, h j hj]
    · cases pol <;> simp [ev, hp' j hj, hn' j hj]
  | and l r ihl ihr =>
    simp only [cnt] at hp hn
    simp only [ev]
    rw [ihl (by rcases hp with h | h <;> [left; right] <;> first | omega | exact h)
        (by rcases hn with h | h <;> [left; right] <;> first | omega | exact h),
      ihr (by rcases hp with h | h <;> [left; right] <;> first | omega | exact h)
        (by rcases hn with h | h <;> [left; right] <;> first | omega | exact h)]
  | or l r ihl ihr =>
    simp only [cnt] at hp hn
    simp only [ev]
    rw [ihl (by rcases hp with h | h <;> [left; right] <;> first | omega | exact h)
        (by rcases hn with h | h <;> [left; right] <;> first | omega | exact h),
      ihr (by rcases hp with h | h <;> [left; right] <;> first | omega | exact h)
        (by rcases hn with h | h <;> [left; right] <;> first | omega | exact h)]

end Fm


def sweep {α : Type} (st : List α → Gate → α) (init : List α) (gs : List Gate) : List α :=
  gs.foldl (fun ts g => ts ++ [st ts g]) init

lemma sweep_cons {α : Type} (st : List α → Gate → α) (init : List α) (g : Gate) (gs : List Gate) :
    sweep st init (g :: gs) = sweep st (init ++ [st init g]) gs := rfl

lemma sweep_append {α : Type} (st : List α → Gate → α) (init : List α) (g1 g2 : List Gate) :
    sweep st init (g1 ++ g2) = sweep st (sweep st init g1) g2 := List.foldl_append

lemma getD_append_singleton {α : Type*} (l : List α) (x d : α) (i : Nat) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  simp only [List.getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hnone : ([x] : List α)[i - l.length]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [hnone]; rfl

lemma getD_big {α : Type*} (l : List α) (d : α) (i : Nat) (h : l.length ≤ i) : l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none h]

lemma sweep_length {α : Type} (st : List α → Gate → α) (gs : List Gate) :
    ∀ init : List α, (sweep st init gs).length = init.length + gs.length := by
  induction gs with
  | nil => intro init; rfl
  | cons g t ih => intro init; rw [sweep_cons, ih]; simp; omega

lemma sweep_prefix {α : Type} (st : List α → Gate → α) (d : α) (gs : List Gate) :
    ∀ init : List α, ∀ i, i < init.length → (sweep st init gs).getD i d = init.getD i d := by
  induction gs with
  | nil => intro _ _ _; rfl
  | cons g t ih =>
    intro init i hi
    rw [sweep_cons, ih _ _ (by simp; omega), getD_append_singleton, if_pos hi]

lemma sweep_rel {α β : Type} (R : α → β → Prop) (st1 : List α → Gate → α)
    (st2 : List β → Gate → β) (d1 : α) (d2 : β) (P : Gate → Prop)
    (hst : ∀ g ts us, P g → (∀ i, R (ts.getD i d1) (us.getD i d2)) → R (st1 ts g) (st2 us g))
    (gs : List Gate) (hP : ∀ g ∈ gs, P g) :
    ∀ a b, a.length = b.length → (∀ i, R (a.getD i d1) (b.getD i d2)) →
      ∀ i, R ((sweep st1 a gs).getD i d1) ((sweep st2 b gs).getD i d2) := by
  induction gs with
  | nil => intro a b _ h; exact h
  | cons g t ih =>
    intro a b hl h
    rw [sweep_cons, sweep_cons]
    apply ih (fun g' hg' => hP g' (List.mem_cons_of_mem _ hg')) _ _ (by simp [hl])
    intro i
    rw [getD_append_singleton, getD_append_singleton, hl]
    split_ifs with h1 h2
    · exact h i
    · exact hst g a b (hP g (by simp)) h
    · have := h (a.length + b.length)
      rwa [getD_big _ _ _ (by omega), getD_big _ _ _ (by omega)] at this

lemma getD_ofFn2 {α : Type*} {k : Nat} (f : Fin k → α) (u v d : α) (i : Nat) :
    (List.ofFn f ++ [u, v]).getD i d =
      if h : i < k then f ⟨i, h⟩ else if i = k then u else if i = k + 1 then v else d := by
  by_cases h : i < k
  · rw [dif_pos h, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (l₁ := List.ofFn f) (by simpa using h)]
    simp [h]
  · rw [dif_neg h, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (l₁ := List.ofFn f) (by simp; omega)]
    simp only [List.length_ofFn]
    split_ifs with h1 h2
    · subst h1; simp
    · subst h2; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl

def stF {k : Nat} (fs : List (Fm k)) (g : Gate) : Fm k :=
  match g.op, g.inputs with
  | .and, [] => .cst true
  | .and, [a] => fs.getD a (.cst false)
  | .and, [a, b] => .and (fs.getD a (.cst false)) (fs.getD b (.cst false))
  | .or, [] => .cst false
  | .or, [a] => fs.getD a (.cst false)
  | .or, [a, b] => .or (fs.getD a (.cst false)) (fs.getD b (.cst false))
  | .not, [] => .cst true
  | .not, a :: _ => (fs.getD a (.cst false)).neg
  | _, _ => .cst false

def initF (k : Nat) : List (Fm k) := List.ofFn (fun j => Fm.lit j true) ++ [.cst false, .cst true]

def toF (k : Nat) (D : Circuit) : Fm k := (sweep stF (initF k) D.gates).getD D.output (.cst false)

lemma gate_cases (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ op ins, g = ⟨op, ins⟩ ∧ (op = .and ∨ op = .or ∨ op = .not) ∧
      (ins = [] ∨ (∃ a, ins = [a]) ∨ ∃ a b, ins = [a, b]) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hl⟩ := hg
  refine ⟨op, ins, rfl, by simpa using hop, ?_⟩
  rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp
  · simp
  · simp
  · simp at hl

lemma unfold_wires (k : Nat) (D : Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (x : Fin k → Bool) :
    (D.wires (List.ofFn x ++ [false, true])).getD D.output false =
      (toF k D).ev x (fun j => !x j) := by
  have := sweep_rel (fun (F : Fm k) (b : Bool) => F.ev x (fun j => !x j) = b) stF
    (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) (.cst false) false _ ?_ D.gates hD
    (initF k) (List.ofFn x ++ [false, true]) (by simp [initF]) ?_ D.output
  · exact this.symm
  · intro g ts us hg h
    simp only [List.getD_eq_getElem?_getD] at h
    obtain ⟨op, ins, rfl, hop, hins⟩ := gate_cases g hg
    rcases hop with rfl | rfl | rfl <;> rcases hins with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ <;>
      simp [stF, GateOp.eval, Fm.ev, ← h, Fm.ev_neg _ _ (fun _ => rfl)]
  · intro i
    simp only [initF, getD_ofFn2]
    split_ifs <;> simp [Fm.ev]

lemma unfold_occ (k : Nat) (D : Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (J : Finset (Fin k)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (let xs := List.ofFn (fun j : Fin k => ((if j ∈ J then 1 else 0, 0) : Nat × Nat)) ++ [(0,0),(0,0)]
    let ws := D.gates.foldl (fun (zs : List (Nat × Nat)) g =>
      let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
        let z := zs.getD j (0,0)
        (acc.1+z.1,acc.2+z.2)) (0,0)
      let h := (g.inputs.head?.map (fun j => zs.getD j (0,0))).getD (0,0)
      zs ++ [if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then (h.2,h.1) else ab]) xs
    ws.getD D.output (0,0)) = (toF k D).cnt J := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have := sweep_rel (fun (F : Fm k) (c : Nat × Nat) => F.cnt J = c) stF
    (fun zs g =>
      let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
        let z := zs.getD j (0,0)
        (acc.1+z.1,acc.2+z.2)) (0,0)
      let h := (g.inputs.head?.map (fun j => zs.getD j (0,0))).getD (0,0)
      if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then (h.2,h.1) else ab) (.cst false) (0, 0) _ ?_
    D.gates hD
    (initF k) (List.ofFn (fun j : Fin k => ((if j ∈ J then 1 else 0, 0) : Nat × Nat)) ++ [(0,0),(0,0)])
    (by simp [initF]) ?_ D.output
  · exact this.symm
  · intro g ts us hg h
    simp only [List.getD_eq_getElem?_getD] at h
    obtain ⟨op, ins, rfl, hop, hins⟩ := gate_cases g hg
    rcases hop with rfl | rfl | rfl <;> rcases hins with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ <;>
      simp [stF, Fm.cnt, ← h, Fm.cnt_neg]
  · intro i
    simp only [initF, getD_ofFn2]
    split_ifs <;> simp_all [Fm.cnt] <;> first | assumption | (exfalso; assumption)

lemma unfold_delay (k : Nat) (D : Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (toF k D).dp ≤ (let times := D.gates.foldl (fun (ts : List Nat) g =>
      let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
      ts ++ [if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
        else mx+(if g.op=PEqualNP.CircuitLowerBounds.GateOp.and then 1 else 1)]) (List.replicate (k+2) 0)
      times.getD D.output 0) := by
  classical
  exact sweep_rel (fun (F : Fm k) (t : Nat) => F.dp ≤ t) stF
    (fun ts g =>
      let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
      if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
        else mx+(if g.op=PEqualNP.CircuitLowerBounds.GateOp.and then 1 else 1)) (.cst false) 0 _
    (by
      intro g ts us hg h
      simp only [List.getD_eq_getElem?_getD] at h
      obtain ⟨op, ins, rfl, hop, hins⟩ := gate_cases g hg
      rcases hop with rfl | rfl | rfl <;> rcases hins with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ <;>
        simp [stF, Fm.dp, Fm.dp_neg] <;> first | (have := h a; omega) | (have := h a; have := h b; omega) | omega)
    D.gates hD (initF k) (List.replicate (k+2) 0) (by simp [initF])
    (by
      intro i
      simp only [initF, getD_ofFn2]
      split_ifs <;> simp [Fm.dp]) D.output

namespace Fm
variable {k : Nat}

lemma ev_mono' (F : Fm k) (pv1 nv1 pv2 nv2 : Fin k → Bool)
    (hp : ∀ j, pv1 j = true → pv2 j = true) (hn : ∀ j, nv1 j = true → nv2 j = true) :
    ev pv1 nv1 F = true → ev pv2 nv2 F = true :=
  ev_mono F pv1 nv1 pv2 nv2 (fun j _ => hp j) (fun j _ => hn j)

def rs (J U M : Finset (Fin k)) (c : Bool) : Fm k → Fm k
  | cst b => cst b
  | lit j pol => if j ∈ J then (if pol then lit j true else cst (if j ∈ M then c else true))
      else cst (if pol then decide (j ∈ U) else !decide (j ∈ U))
  | and l r => and (rs J U M c l) (rs J U M c r)
  | or l r => or (rs J U M c l) (rs J U M c r)

lemma ev_rs (J U M : Finset (Fin k)) (c : Bool) (pv nv : Fin k → Bool) (F : Fm k) :
    ev pv nv (rs J U M c F) = ev (fun j => if j ∈ J then pv j else decide (j ∈ U))
      (fun j => if j ∈ J then (if j ∈ M then c else true) else !decide (j ∈ U)) F := by
  induction F with
  | cst b => rfl
  | lit j pol => by_cases hj : j ∈ J <;> cases pol <;> simp [rs, ev, hj]
  | and l r ihl ihr => simp [rs, ev, ihl, ihr]
  | or l r ihl ihr => simp [rs, ev, ihl, ihr]

lemma cnt_rs (J U M : Finset (Fin k)) (c : Bool) (X : Finset (Fin k)) (F : Fm k) :
    cnt X (rs J U M c F) = ((cnt (X ∩ J) F).1, 0) := by
  induction F with
  | cst b => rfl
  | lit j pol =>
    by_cases hj : j ∈ J <;> by_cases hx : j ∈ X <;> cases pol <;> simp [rs, cnt, hj, hx]
  | and l r ihl ihr => simp [rs, cnt, ihl, ihr]
  | or l r ihl ihr => simp [rs, cnt, ihl, ihr]

lemma dp_rs (J U M : Finset (Fin k)) (c : Bool) (F : Fm k) : dp (rs J U M c F) = dp F := by
  induction F with
  | cst b => rfl
  | lit j pol => by_cases hj : j ∈ J <;> cases pol <;> simp [rs, dp, hj]
  | and l r ihl ihr => simp [rs, dp, ihl, ihr]
  | or l r ihl ihr => simp [rs, dp, ihl, ihr]

def upd (M : Finset (Fin k)) (x : Bool) (f : Fin k → Bool) : Fin k → Bool :=
  fun j => if j ∈ M then x else f j

lemma indepX (M : Finset (Fin k)) (F : Fm k) (h : (cnt M F).1 = 0) (pv nv : Fin k → Bool)
    (x x' y : Bool) : ev (upd M x pv) (upd M y nv) F = ev (upd M x' pv) (upd M y nv) F :=
  ev_indep F M _ _ _ _ (Or.inl h) (Or.inr (fun _ _ => rfl))
    (fun j hj => by simp [upd, hj]) (fun _ _ => rfl)

lemma indepY (M : Finset (Fin k)) (F : Fm k) (h : (cnt M F).2 = 0) (pv nv : Fin k → Bool)
    (x y y' : Bool) : ev (upd M x pv) (upd M y nv) F = ev (upd M x pv) (upd M y' nv) F :=
  ev_indep F M _ _ _ _ (Or.inr (fun _ _ => rfl)) (Or.inl h)
    (fun _ _ => rfl) (fun j hj => by simp [upd, hj])

def LeftP (M : Finset (Fin k)) (F : Fm k) : Prop :=
  ∀ pv nv, ev (upd M true pv) (upd M true nv) F = true →
    ev (upd M true pv) (upd M false nv) F = true ∨ ev (upd M false pv) (upd M true nv) F = true

def RightP (M : Finset (Fin k)) (F : Fm k) : Prop :=
  ∀ pv nv, ev (upd M true pv) (upd M false nv) F = true →
    ev (upd M false pv) (upd M true nv) F = true → ev (upd M false pv) (upd M false nv) F = true

lemma lca (M : Finset (Fin k)) (F : Fm k) (h1 : (cnt M F).1 ≤ 1) (h2 : (cnt M F).2 ≤ 1) :
    LeftP M F ∨ RightP M F := by
  induction F with
  | cst b => left; intro pv nv h; exact Or.inl h
  | lit j pol =>
    left; intro pv nv h
    by_cases hj : j ∈ M <;> cases pol <;> simp_all [ev, upd]
  | and l r ihl ihr =>
    simp only [cnt] at h1 h2
    by_cases hl0 : (cnt M l).1 = 0 ∧ (cnt M l).2 = 0
    · have e : ∀ pv nv x y, ev (upd M x pv) (upd M y nv) l = ev (upd M false pv) (upd M false nv) l :=
        fun pv nv x y => (indepX M l hl0.1 pv nv x false y).trans (indepY M l hl0.2 pv nv false y false)
      rcases ihr (by omega) (by omega) with H | H
      · left; intro pv nv; simp only [ev, e pv nv]; have := H pv nv
        cases ev (upd M false pv) (upd M false nv) l <;> simp_all
      · right; intro pv nv; simp only [ev, e pv nv]; have := H pv nv
        cases ev (upd M false pv) (upd M false nv) l <;> simp_all
    by_cases hr0 : (cnt M r).1 = 0 ∧ (cnt M r).2 = 0
    · have e : ∀ pv nv x y, ev (upd M x pv) (upd M y nv) r = ev (upd M false pv) (upd M false nv) r :=
        fun pv nv x y => (indepX M r hr0.1 pv nv x false y).trans (indepY M r hr0.2 pv nv false y false)
      rcases ihl (by omega) (by omega) with H | H
      · left; intro pv nv; simp only [ev, e pv nv]; have := H pv nv
        cases ev (upd M false pv) (upd M false nv) r <;> simp_all
      · right; intro pv nv; simp only [ev, e pv nv]; have := H pv nv
        cases ev (upd M false pv) (upd M false nv) r <;> simp_all
    right; intro pv nv
    rcases (by omega : ((cnt M l).2 = 0 ∧ (cnt M r).1 = 0) ∨ ((cnt M l).1 = 0 ∧ (cnt M r).2 = 0))
      with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [ev]
      rw [indepY M l ha pv nv false true false, indepX M r hb pv nv true false false]
      generalize ev (upd M true pv) (upd M false nv) l = a
      generalize ev (upd M false pv) (upd M false nv) l = b
      generalize ev (upd M false pv) (upd M true nv) r = c
      generalize ev (upd M false pv) (upd M false nv) r = d
      revert a b c d; decide
    · simp only [ev]
      rw [indepX M l ha pv nv true false false, indepY M r hb pv nv false true false]
      generalize ev (upd M false pv) (upd M true nv) l = a
      generalize ev (upd M false pv) (upd M false nv) l = b
      generalize ev (upd M true pv) (upd M false nv) r = c
      generalize ev (upd M false pv) (upd M false nv) r = d
      revert a b c d; decide
  | or l r ihl ihr =>
    simp only [cnt] at h1 h2
    by_cases hl0 : (cnt M l).1 = 0 ∧ (cnt M l).2 = 0
    · have e : ∀ pv nv x y, ev (upd M x pv) (upd M y nv) l = ev (upd M false pv) (upd M false nv) l :=
        fun pv nv x y => (indepX M l hl0.1 pv nv x false y).trans (indepY M l hl0.2 pv nv false y false)
      rcases ihr (by omega) (by omega) with H | H
      · left; intro pv nv; simp only [ev, e pv nv]; have := H pv nv
        cases ev (upd M false pv) (upd M false nv) l <;> simp_all
      · right; intro pv nv; simp only [ev, e pv nv]; have := H pv nv
        cases ev (upd M false pv) (upd M false nv) l <;> simp_all
    by_cases hr0 : (cnt M r).1 = 0 ∧ (cnt M r).2 = 0
    · have e : ∀ pv nv x y, ev (upd M x pv) (upd M y nv) r = ev (upd M false pv) (upd M false nv) r :=
        fun pv nv x y => (indepX M r hr0.1 pv nv x false y).trans (indepY M r hr0.2 pv nv false y false)
      rcases ihl (by omega) (by omega) with H | H
      · left; intro pv nv; simp only [ev, e pv nv]; have := H pv nv
        cases ev (upd M false pv) (upd M false nv) r <;> simp_all
      · right; intro pv nv; simp only [ev, e pv nv]; have := H pv nv
        cases ev (upd M false pv) (upd M false nv) r <;> simp_all
    left; intro pv nv
    rcases (by omega : ((cnt M l).2 = 0 ∧ (cnt M r).1 = 0) ∨ ((cnt M l).1 = 0 ∧ (cnt M r).2 = 0))
      with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [ev]
      rw [indepY M l ha pv nv true true false, indepX M r hb pv nv true false true,
        indepY M l ha pv nv false true false, indepX M r hb pv nv true false false]
      generalize ev (upd M true pv) (upd M false nv) l = a
      generalize ev (upd M false pv) (upd M false nv) l = b
      generalize ev (upd M false pv) (upd M true nv) r = c
      generalize ev (upd M false pv) (upd M false nv) r = d
      revert a b c d; decide
    · simp only [ev]
      rw [indepX M l ha pv nv true false true, indepY M r hb pv nv true true false,
        indepX M l ha pv nv true false false, indepY M r hb pv nv false true false]
      generalize ev (upd M false pv) (upd M true nv) l = a
      generalize ev (upd M false pv) (upd M false nv) l = b
      generalize ev (upd M true pv) (upd M false nv) r = c
      generalize ev (upd M false pv) (upd M false nv) r = d
      revert a b c d; decide

def evS (S : Finset (Fin k)) (F : Fm k) : Bool := ev (fun j => decide (j ∈ S)) (fun _ => true) F

def Zm (J : Finset (Fin k)) (F : Fm k) (a : Nat) : Prop :=
  ∀ S ⊆ J, S.card < a → evS S F = false

def Om (J : Finset (Fin k)) (F : Fm k) (b : Nat) : Prop :=
  ∀ S ⊆ J, J.card - S.card < b → evS S F = true

lemma evS_mono (F : Fm k) {S T : Finset (Fin k)} (h : S ⊆ T) : evS S F = true → evS T F = true :=
  ev_mono' F _ _ _ _ (fun j hj => by simp at hj ⊢; exact h hj) (fun _ hj => hj)

lemma khr (J : Finset (Fin k)) (F : Fm k) : ∀ a b, Zm J F a → Om J F b → a * b ≤ (cnt J F).1 := by
  classical
  induction F with
  | cst bb =>
    intro a b ha hb
    rcases Nat.eq_zero_or_pos a with h | h
    · simp [h]
    rcases Nat.eq_zero_or_pos b with h' | h'
    · simp [h']
    have e1 := ha ∅ (by simp) (by simpa using h)
    have e2 := hb J le_rfl (by simpa using h')
    simp [evS, ev] at e1 e2; simp_all
  | lit j pol =>
    intro a b ha hb
    rcases Nat.eq_zero_or_pos a with h | h
    · simp [h]
    rcases Nat.eq_zero_or_pos b with h' | h'
    · simp [h']
    have e1 := ha ∅ (by simp) (by simpa using h)
    have e2 := hb J le_rfl (by simpa using h')
    cases pol
    · simp [evS, ev] at e1
    · simp only [evS, ev, if_true, decide_eq_true_eq] at e2
      have ha2 : a ≤ 1 := by
        by_contra hc
        have := ha {j} (by simpa using e2) (by simp; omega)
        simp [evS, ev] at this
      have hb2 : b ≤ 1 := by
        by_contra hc
        have := hb (J.erase j) (Finset.erase_subset _ _)
          (by rw [Finset.card_erase_of_mem e2]; have := Finset.card_pos.mpr ⟨j, e2⟩; omega)
        simp [evS, ev] at this
      simp [cnt, e2]
      interval_cases a <;> interval_cases b <;> simp
  | and l r ihl ihr =>
    intro a b ha hb
    rcases Nat.eq_zero_or_pos b with h' | h'
    · simp [h']
    have hbl : Om J l b := fun S hS hc => by
      have := hb S hS hc; simp only [evS, ev, Bool.and_eq_true] at this; exact this.1
    have hbr : Om J r b := fun S hS hc => by
      have := hb S hS hc; simp only [evS, ev, Bool.and_eq_true] at this; exact this.2
    have wit : ∀ X : Fm k, Om J X b → ∃ aX, Zm J X aX ∧ ∃ S ⊆ J, S.card < aX + 1 ∧ evS S X = true := by
      intro X hX
      refine ⟨Nat.findGreatest (fun a' => Zm J X a') J.card,
        Nat.findGreatest_spec (m := 0) (Nat.zero_le _) (fun S _ hc => by omega), ?_⟩
      have hn : ¬ Zm J X (Nat.findGreatest (fun a' => Zm J X a') J.card + 1) := by
        by_cases hle : Nat.findGreatest (fun a' => Zm J X a') J.card + 1 ≤ J.card
        · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle
        · intro hz
          have h1 := hz J le_rfl (by omega)
          have h2 := hX J le_rfl (by simp; omega)
          simp_all
      unfold Zm at hn; push_neg at hn
      obtain ⟨S, hS, hc, he⟩ := hn
      exact ⟨S, hS, hc, by simpa using he⟩
    obtain ⟨al, hal, Sl, hSl, hcl, hel⟩ := wit l hbl
    obtain ⟨ar, har, Sr, hSr, hcr, her⟩ := wit r hbr
    have hF : evS (Sl ∪ Sr) (Fm.and l r) = true := by
      simp only [evS, ev, Bool.and_eq_true]
      exact ⟨evS_mono l Finset.subset_union_left hel, evS_mono r Finset.subset_union_right her⟩
    have hcard : a ≤ (Sl ∪ Sr).card := by
      by_contra hc
      have := ha (Sl ∪ Sr) (Finset.union_subset hSl hSr) (by omega)
      simp_all
    have := Finset.card_union_le Sl Sr
    have i1 := ihl al b hal hbl
    have i2 := ihr ar b har hbr
    simp only [cnt]
    have : a * b ≤ (al + ar) * b := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  | or l r ihl ihr =>
    intro a b ha hb
    rcases Nat.eq_zero_or_pos a with h | h
    · simp [h]
    have hal : Zm J l a := fun S hS hc => by
      have := ha S hS hc; simp only [evS, ev, Bool.or_eq_false_iff] at this; exact this.1
    have har : Zm J r a := fun S hS hc => by
      have := ha S hS hc; simp only [evS, ev, Bool.or_eq_false_iff] at this; exact this.2
    have wit : ∀ X : Fm k, Zm J X a → ∃ bX, Om J X bX ∧ ∃ S ⊆ J, J.card - S.card < bX + 1 ∧
        evS S X = false := by
      intro X hX
      refine ⟨Nat.findGreatest (fun b' => Om J X b') J.card,
        Nat.findGreatest_spec (m := 0) (Nat.zero_le _) (fun S _ hc => by omega), ?_⟩
      have hn : ¬ Om J X (Nat.findGreatest (fun b' => Om J X b') J.card + 1) := by
        by_cases hle : Nat.findGreatest (fun b' => Om J X b') J.card + 1 ≤ J.card
        · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle
        · intro hz
          have h1 := hz ∅ (by simp) (by simp; omega)
          have h2 := hX ∅ (by simp) (by simp; omega)
          simp_all
      unfold Om at hn; push_neg at hn
      obtain ⟨S, hS, hc, he⟩ := hn
      exact ⟨S, hS, hc, by simpa using he⟩
    obtain ⟨bl, hbl, Sl, hSl, hcl, hel⟩ := wit l hal
    obtain ⟨br, hbr, Sr, hSr, hcr, her⟩ := wit r har
    have hF : evS (Sl ∩ Sr) (Fm.or l r) = false := by
      simp only [evS, ev, Bool.or_eq_false_iff]
      have a1 : evS (Sl ∩ Sr) l = false := by
        cases h : evS (Sl ∩ Sr) l
        · rfl
        · have := evS_mono l Finset.inter_subset_left h; rw [hel] at this; exact absurd this (by simp)
      have a2 : evS (Sl ∩ Sr) r = false := by
        cases h : evS (Sl ∩ Sr) r
        · rfl
        · have := evS_mono r Finset.inter_subset_right h; rw [her] at this; exact absurd this (by simp)
      unfold evS at a1 a2
      exact ⟨a1, a2⟩
    have hcard : b ≤ J.card - (Sl ∩ Sr).card := by
      by_contra hc
      have := hb (Sl ∩ Sr) (Finset.inter_subset_left.trans hSl) (by omega)
      simp_all
    have h1 := Finset.card_union_add_card_inter Sl Sr
    have h2 := Finset.card_le_card (Finset.union_subset hSl hSr)
    have i1 := ihl a bl hal hbl
    have i2 := ihr a br har hbr
    simp only [cnt]
    have : a * b ≤ a * (bl + br) := Nat.mul_le_mul_left _ (by omega)
    nlinarith

end Fm

def comp (k : Nat) : Fm k → Nat → List Gate × Nat
  | .cst b, _ => ([], if b then k + 1 else k)
  | .lit j pol, _ => ([], if pol then j.val else k + 1)
  | .and l r, n =>
      ((comp k l n).1 ++ (comp k r (n + (comp k l n).1.length)).1 ++
        [⟨.and, [(comp k l n).2, (comp k r (n + (comp k l n).1.length)).2]⟩],
        n + (comp k l n).1.length + (comp k r (n + (comp k l n).1.length)).1.length)
  | .or l r, n =>
      ((comp k l n).1 ++ (comp k r (n + (comp k l n).1.length)).1 ++
        [⟨.or, [(comp k l n).2, (comp k r (n + (comp k l n).1.length)).2]⟩],
        n + (comp k l n).1.length + (comp k r (n + (comp k l n).1.length)).1.length)

lemma comp_out {k : Nat} (F : Fm k) : ∀ n, k + 2 ≤ n → (comp k F n).2 < n + (comp k F n).1.length := by
  induction F with
  | cst b => intro n hn; simp only [comp]; split_ifs <;> simp <;> omega
  | lit j pol => intro n hn; simp only [comp]; split_ifs <;> simp <;> omega
  | and l r _ _ => intro n hn; simp only [comp, List.length_append, List.length_singleton]; omega
  | or l r _ _ => intro n hn; simp only [comp, List.length_append, List.length_singleton]; omega

lemma comp_ops {k : Nat} (F : Fm k) : ∀ n, ∀ g ∈ (comp k F n).1,
    (g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2 := by
  induction F with
  | cst b => intro n g hg; simp [comp] at hg
  | lit j pol => intro n g hg; simp [comp] at hg
  | and l r ihl ihr =>
    intro n g hg
    simp only [comp, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | rfl
    · exact ihl _ g hg
    · exact ihr _ g hg
    · simp
  | or l r ihl ihr =>
    intro n g hg
    simp only [comp, List.mem_append, List.mem_singleton] at hg
    rcases hg with (hg | hg) | rfl
    · exact ihl _ g hg
    · exact ihr _ g hg
    · simp

lemma getD_app {α : Type*} (l l' : List α) (d : α) (i : Nat) :
    (l ++ l').getD i d = if i < l.length then l.getD i d else l'.getD (i - l.length) d := by
  split_ifs with h
  · simp [List.getD, List.getElem?_append_left h]
  · simp [List.getD, List.getElem?_append_right (by omega : l.length ≤ i)]

lemma comp_reads {k : Nat} (F : Fm k) : ∀ n, k + 2 ≤ n → ∀ j < (comp k F n).1.length,
    ∀ i ∈ ((comp k F n).1.getD j ⟨GateOp.or, []⟩).inputs, i < n + j := by
  induction F with
  | cst b => intro n _ j hj; simp [comp] at hj
  | lit j pol => intro n _ j' hj; simp [comp] at hj
  | and l r ihl ihr =>
    intro n hn j hj i hi
    have ol := comp_out l n hn
    have orr := comp_out r (n + (comp k l n).1.length) (by omega)
    simp only [comp, List.length_append, List.length_singleton] at hj hi
    rw [getD_app, getD_app] at hi
    split_ifs at hi with h1 h2
    · exact ihl n hn j h2 i hi
    · have := ihr _ (by omega) (j - (comp k l n).1.length) (by simp at h1; omega) i hi
      simp at h1; omega
    · simp at h1
      have hj' : j - ((comp k l n).1 ++ (comp k r (n + (comp k l n).1.length)).1).length = 0 := by
        simp only [List.length_append]; omega
      rw [hj'] at hi
      simp at hi
      omega
  | or l r ihl ihr =>
    intro n hn j hj i hi
    have ol := comp_out l n hn
    have orr := comp_out r (n + (comp k l n).1.length) (by omega)
    simp only [comp, List.length_append, List.length_singleton] at hj hi
    rw [getD_app, getD_app] at hi
    split_ifs at hi with h1 h2
    · exact ihl n hn j h2 i hi
    · have := ihr _ (by omega) (j - (comp k l n).1.length) (by simp at h1; omega) i hi
      simp at h1; omega
    · simp at h1
      have hj' : j - ((comp k l n).1 ++ (comp k r (n + (comp k l n).1.length)).1).length = 0 := by
        simp only [List.length_append]; omega
      rw [hj'] at hi
      simp at hi
      omega

lemma comp_sem {k : Nat} {α : Type} (st : List α → Gate → α) (d : α) (sem : Fm k → α)
    (fA fO : α → α → α) (init : List α)
    (hA : ∀ ts a b, st ts ⟨.and, [a, b]⟩ = fA (ts.getD a d) (ts.getD b d))
    (hO : ∀ ts a b, st ts ⟨.or, [a, b]⟩ = fO (ts.getD a d) (ts.getD b d))
    (hcst : ∀ b, init.getD (if b then k + 1 else k) d = sem (.cst b))
    (hlit : ∀ j pol, init.getD (if pol then j.val else k + 1) d = sem (.lit j pol))
    (hsA : ∀ l r, sem (.and l r) = fA (sem l) (sem r))
    (hsO : ∀ l r, sem (.or l r) = fO (sem l) (sem r)) (F : Fm k) :
    ∀ n ts, ts.length = n → k + 2 ≤ n → (∀ i < k + 2, ts.getD i d = init.getD i d) →
      (sweep st ts (comp k F n).1).getD (comp k F n).2 d = sem F := by
  induction F with
  | cst b =>
    intro n ts _ hn hts
    simp only [comp]
    rw [← hcst]; exact hts _ (by split_ifs <;> omega)
  | lit j pol =>
    intro n ts _ hn hts
    simp only [comp]
    rw [← hlit]; exact hts _ (by split_ifs <;> omega)
  | and l r ihl ihr =>
    intro n ts hl hn hts
    have ol := comp_out l n hn
    have orr := comp_out r (n + (comp k l n).1.length) (by omega)
    have hl1 := sweep_length st (comp k l n).1 ts
    have hl2 := sweep_length st (comp k r (n + (comp k l n).1.length)).1 (sweep st ts (comp k l n).1)
    have hp1 : ∀ i < k + 2, (sweep st ts (comp k l n).1).getD i d = init.getD i d := fun i hi => by
      rw [sweep_prefix _ _ _ _ _ (by omega)]; exact hts i hi
    have er := ihr (n + (comp k l n).1.length) _ (by omega) (by omega) hp1
    have el := ihl n ts hl hn hts
    simp only [comp]
    rw [sweep_append, sweep_append]
    show (_ ++ [_]).getD _ d = _
    rw [getD_append_singleton, if_neg (by omega), if_pos (by omega), hA,
      sweep_prefix _ _ _ _ _ (by omega), el, er, hsA]
  | or l r ihl ihr =>
    intro n ts hl hn hts
    have ol := comp_out l n hn
    have orr := comp_out r (n + (comp k l n).1.length) (by omega)
    have hl1 := sweep_length st (comp k l n).1 ts
    have hl2 := sweep_length st (comp k r (n + (comp k l n).1.length)).1 (sweep st ts (comp k l n).1)
    have hp1 : ∀ i < k + 2, (sweep st ts (comp k l n).1).getD i d = init.getD i d := fun i hi => by
      rw [sweep_prefix _ _ _ _ _ (by omega)]; exact hts i hi
    have er := ihr (n + (comp k l n).1.length) _ (by omega) (by omega) hp1
    have el := ihl n ts hl hn hts
    simp only [comp]
    rw [sweep_append, sweep_append]
    show (_ ++ [_]).getD _ d = _
    rw [getD_append_singleton, if_neg (by omega), if_pos (by omega), hO,
      sweep_prefix _ _ _ _ _ (by omega), el, er, hsO]

def mkE {k : Nat} (F : Fm k) : Circuit := ⟨(comp k F (k + 2)).1, (comp k F (k + 2)).2⟩

lemma E_valid {k : Nat} (F : Fm k) :
    PEqualNP.MetaComplexity.FanInTwo (mkE F) ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (k+2) (mkE F) ∧ (mkE F).output < k+2+(mkE F).size := by
  refine ⟨fun g hg => ?_, fun j hj i hi => comp_reads F (k + 2) le_rfl j hj i hi,
    comp_out F (k + 2) le_rfl⟩
  obtain ⟨h1, h2⟩ := comp_ops F (k + 2) g hg
  refine ⟨?_, by omega⟩
  rcases h1 with h | h <;> simp [h]

lemma E_not {k : Nat} (F : Fm k) : PEqualNP.NotBracket.notCount (mkE F) = 0 := by
  unfold PEqualNP.NotBracket.notCount
  simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
  intro g hg
  rcases (comp_ops F (k + 2) g hg).1 with h | h <;> simp [h]

lemma E_wires {k : Nat} (F : Fm k) (x : Fin k → Bool) :
    ((mkE F).wires (List.ofFn x ++ [false, true])).getD (mkE F).output false =
      F.ev x (fun _ => true) :=
  comp_sem (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) false
    (fun F => F.ev x (fun _ => true)) (· && ·) (· || ·) (List.ofFn x ++ [false, true])
    (by intros; simp [GateOp.eval]) (by intros; simp [GateOp.eval])
    (by intro b; rw [getD_ofFn2]; cases b <;> simp [Fm.ev])
    (by intro j pol; rw [getD_ofFn2]; cases pol <;> simp [Fm.ev])
    (fun _ _ => rfl) (fun _ _ => rfl) F (k + 2) _ (by simp) le_rfl (fun _ _ => rfl)

lemma E_occ {k : Nat} (F : Fm k) (J : Finset (Fin k)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (let xs := List.ofFn (fun j : Fin k => ((if j ∈ J then 1 else 0, 0) : Nat × Nat)) ++ [(0,0),(0,0)]
    let ws := (mkE F).gates.foldl (fun (zs : List (Nat × Nat)) g =>
      let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
        let z := zs.getD j (0,0)
        (acc.1+z.1,acc.2+z.2)) (0,0)
      let h := (g.inputs.head?.map (fun j => zs.getD j (0,0))).getD (0,0)
      zs ++ [if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then (h.2,h.1) else ab]) xs
    ws.getD (mkE F).output (0,0)) = ((F.cnt J).1, 0) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  exact comp_sem (fun zs g =>
      let ab := g.inputs.foldl (fun (acc : Nat × Nat) j =>
        let z := zs.getD j (0,0)
        (acc.1+z.1,acc.2+z.2)) (0,0)
      let h := (g.inputs.head?.map (fun j => zs.getD j (0,0))).getD (0,0)
      if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then (h.2,h.1) else ab) (0, 0)
    (fun F => ((F.cnt J).1, 0)) (fun a b => (a.1 + b.1, a.2 + b.2)) (fun a b => (a.1 + b.1, a.2 + b.2))
    (List.ofFn (fun j : Fin k => ((if j ∈ J then 1 else 0, 0) : Nat × Nat)) ++ [(0,0),(0,0)])
    (by intros; simp) (by intros; simp)
    (by intro b; rw [getD_ofFn2]; cases b <;> simp [Fm.cnt])
    (by intro j pol; rw [getD_ofFn2]; by_cases hj : j ∈ J <;> cases pol <;> simp [Fm.cnt, hj])
    (fun _ _ => by simp [Fm.cnt]) (fun _ _ => by simp [Fm.cnt]) F (k + 2) _ (by simp) le_rfl
    (fun _ _ => rfl)

lemma E_delay {k : Nat} (F : Fm k) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    F.dp = (let times := (mkE F).gates.foldl (fun (ts : List Nat) g =>
      let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
      ts ++ [if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
        else mx+(if g.op=PEqualNP.CircuitLowerBounds.GateOp.and then 1 else 1)]) (List.replicate (k+2) 0)
      times.getD (mkE F).output 0) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hrep : ∀ i, (List.replicate (k+2) 0).getD i 0 = 0 := fun i => by
    by_cases h : i < k + 2
    · simp [List.getD, h]
    · simp [List.getD, List.getElem?_eq_none (by simpa using h : (List.replicate (k+2) 0).length ≤ i)]
  exact comp_sem (fun ts g =>
      let mx := g.inputs.foldl (fun v j => max v (ts.getD j 0)) 0
      if g.op=PEqualNP.CircuitLowerBounds.GateOp.not then ((g.inputs.head?.map (fun j => ts.getD j 0)).getD 0)
        else mx+(if g.op=PEqualNP.CircuitLowerBounds.GateOp.and then 1 else 1)) 0
    Fm.dp (fun a b => max a b + 1) (fun a b => max a b + 1) (List.replicate (k+2) 0)
    (by intros; simp) (by intros; simp)
    (by intro b; rw [hrep]; rfl) (by intro j pol; rw [hrep]; rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) F (k + 2) _ (by simp) le_rfl (fun _ _ => rfl) |>.symm

open Fm in
lemma core {k : Nat} (F : Fm k) (J U M : Finset (Fin k)) (p q : Nat) (R : Finset (Fin k) → Bool)
    (hR : ∀ Y, R Y = F.ev (fun j => decide (j ∈ Y)) (fun j => !decide (j ∈ Y)))
    (hUJ : ∀ j ∈ U, j ∉ J) (hMJ : M ⊆ J) (hM1 : M.card ≤ 1)
    (hmix : ∀ j ∈ J, 0 < (F.cnt {j}).1 → 0 < (F.cnt {j}).2 → j ∈ M)
    (hc1 : (F.cnt M).1 ≤ 1) (hc2 : (F.cnt M).2 ≤ 1)
    (hz : ∀ S ⊆ J, S.card < p → R (U ∪ S) = false)
    (ho : ∀ S ⊆ J, J.card - S.card < q → R (U ∪ S) = true) :
    ∃ c, Zm J (rs J U M c F) p ∧ Om J (rs J U M c F) q := by
  have hdis : ∀ S : Finset (Fin k), ¬ M ⊆ S → ∀ j ∈ M, j ∉ S := by
    intro S h j hj hjS
    apply h
    intro i hi
    rw [Finset.card_le_one.mp hM1 i hi j hj]; exact hjS
  -- zero side, for both constants
  have zero : ∀ c : Bool, (c = true → LeftP M F) → (c = false → RightP M F) →
      Zm J (rs J U M c F) p := by
    intro c hcL hcR S hS hcard
    rw [Bool.eq_false_iff]; intro ht
    unfold evS at ht; rw [ev_rs] at ht
    set S1 := (S \ M).filter (fun j => 0 < (F.cnt {j}).1) with hS1
    have hS1S : S1 ⊆ S := fun j hj => by simp [hS1] at hj; exact hj.1.1
    have hS1M : ∀ j ∈ S1, j ∉ M := fun j hj => by simp [hS1] at hj; exact hj.1.2
    have hS1J : S1 ⊆ J := hS1S.trans hS
    have hY1 : R (U ∪ S1) = false := hz S1 hS1J (lt_of_le_of_lt (Finset.card_le_card hS1S) hcard)
    rw [hR] at hY1
    -- transfer from the restricted evaluation to the M-parametrised one
    have tr : ∀ x : Bool, (M ⊆ S → x = true) →
        ev (upd M x (fun j => decide (j ∈ U ∪ S1))) (upd M c (fun j => !decide (j ∈ U ∪ S1))) F = true := by
      intro x hx
      refine ev_mono F _ _ _ _ (fun j hp h => ?_) (fun j hn h => ?_) ht
      · by_cases hjM : j ∈ M
        · simp only [upd, hjM, if_true]
          by_cases hMS : M ⊆ S
          · exact hx hMS
          · exact absurd (by simpa [hMJ hjM] using h) (hdis S hMS j hjM)
        · simp only [upd, hjM, if_false]
          by_cases hjJ : j ∈ J
          · simp only [hjJ, if_true, decide_eq_true_eq] at h
            simp [hS1, h, hjM, hp]
          · simp only [hjJ, if_false, decide_eq_true_eq] at h
            simp [h]
      · by_cases hjM : j ∈ M
        · simp only [upd, hjM, if_true]; simpa [hMJ hjM, hjM] using h
        · simp only [upd, hjM, if_false]
          have hnU : ∀ j, j ∈ J → j ∉ U := fun j hj hU => hUJ j hU hj
          by_cases hjJ : j ∈ J
          · have : j ∉ S1 := fun hj1 => hjM (hmix j hjJ (by simp [hS1] at hj1; exact hj1.2) hn)
            simp [this, hnU j hjJ]
          · have : j ∉ S1 := fun hj1 => hjJ (hS1J hj1)
            simp only [hjJ, if_false] at h
            simpa [this] using h
    have A0 : ∀ c', ev (upd M false (fun j => decide (j ∈ U ∪ S1))) (upd M c' (fun j => !decide (j ∈ U ∪ S1))) F = true → False := by
      intro c' h
      have := ev_mono' F _ _ (fun j => decide (j ∈ U ∪ S1)) (fun j => !decide (j ∈ U ∪ S1))
        (fun j hj => by
          by_cases hjM : j ∈ M
          · simp [upd, hjM] at hj
          · simpa [upd, hjM] using hj)
        (fun j hj => by
          by_cases hjM : j ∈ M
          · have h1 : j ∉ U := fun hU => hUJ j hU (hMJ hjM)
            have h2 : j ∉ S1 := fun h' => hS1M j h' hjM
            simp [h1, h2]
          · simpa [upd, hjM] using hj) h
      simp_all
    have A1 : M ⊆ S → ev (upd M true (fun j => decide (j ∈ U ∪ S1))) (upd M false (fun j => !decide (j ∈ U ∪ S1))) F = true → False := by
      intro hMS h
      have hz2 := hz (S1 ∪ M) (Finset.union_subset hS1J hMJ) (by
        refine lt_of_le_of_lt (Finset.card_le_card (Finset.union_subset hS1S hMS)) hcard)
      rw [hR] at hz2
      have := ev_mono' F _ _ (fun j => decide (j ∈ U ∪ (S1 ∪ M))) (fun j => !decide (j ∈ U ∪ (S1 ∪ M)))
        (fun j hj => by
          by_cases hjM : j ∈ M
          · simp [hjM]
          · simpa [upd, hjM] using hj)
        (fun j hj => by
          by_cases hjM : j ∈ M
          · simp [upd, hjM] at hj
          · simpa [upd, hjM] using hj) h
      simp_all
    by_cases hMS : M ⊆ S
    · cases c
      · exact A1 hMS (tr true (fun _ => rfl))
      · rcases hcL rfl _ _ (tr true (fun _ => rfl)) with h | h
        · exact A1 hMS h
        · exact A0 true h
    · exact A0 c (tr false (fun h => absurd h hMS))
  have one : ∀ c : Bool, (c = false → RightP M F) → Om J (rs J U M c F) q := by
    intro c hcR S hS hcard
    unfold evS; rw [ev_rs]
    have hY := ho S hS hcard
    rw [hR] at hY
    have hnU : ∀ j, j ∈ J → j ∉ U := fun j hj hU => hUJ j hU hj
    have fin : ∀ x y : Bool, (y = true → c = true) → (x = true → ∀ j ∈ M, j ∈ S) →
        ev (upd M x (fun j => decide (j ∈ U ∪ S))) (upd M y (fun j => !decide (j ∈ U ∪ S))) F = true →
        ev (fun j => if j ∈ J then decide (j ∈ S) else decide (j ∈ U))
          (fun j => if j ∈ J then (if j ∈ M then c else true) else !decide (j ∈ U)) F = true := by
      intro x y hy hx h
      refine ev_mono' F _ _ _ _ (fun j hj => ?_) (fun j hj => ?_) h
      · by_cases hjM : j ∈ M
        · simp only [upd, hjM, if_true] at hj
          simp [hMJ hjM, hx hj j hjM]
        · by_cases hjJ : j ∈ J
          · simp [upd, hjM, hjJ, hnU j hjJ] at hj ⊢; exact hj
          · have : j ∉ S := fun h' => hjJ (hS h')
            simp [upd, hjM, hjJ, this] at hj ⊢; exact hj
      · by_cases hjM : j ∈ M
        · simp only [upd, hjM, if_true] at hj
          simp [hMJ hjM, hjM, hy hj]
        · by_cases hjJ : j ∈ J
          · simp [hjJ, hjM]
          · have : j ∉ S := fun h' => hjJ (hS h')
            simp [upd, hjM, hjJ, this] at hj ⊢; exact hj
    by_cases hMS : M ⊆ S
    · refine fin true false (fun h => by simp at h) (fun _ j hj => hMS hj) ?_
      refine ev_mono' F _ _ _ _ (fun j hj => ?_) (fun j hj => ?_) hY
      · by_cases hjM : j ∈ M
        · simp [upd, hjM]
        · simpa [upd, hjM] using hj
      · by_cases hjM : j ∈ M
        · simp [upd, hjM, hMS hjM] at hj
        · simpa [upd, hjM] using hj
    · cases c
      · have H := hcR rfl (fun j => decide (j ∈ U ∪ S)) (fun j => !decide (j ∈ U ∪ S))
        have hM' := hdis S hMS
        have hY2 := ho (S ∪ M) (Finset.union_subset hS hMJ) (by
          have := Finset.card_le_card (Finset.subset_union_left (s₁ := S) (s₂ := M)); omega)
        rw [hR] at hY2
        refine fin false false (fun h => by simp at h) (fun h => by simp at h) (H ?_ ?_)
        · refine ev_mono' F _ _ _ _ (fun j hj => ?_) (fun j hj => ?_) hY2
          · by_cases hjM : j ∈ M
            · simp [upd, hjM]
            · simpa [upd, hjM] using hj
          · by_cases hjM : j ∈ M
            · simp [upd, hjM] at hj
            · simpa [upd, hjM] using hj
        · refine ev_mono' F _ _ _ _ (fun j hj => ?_) (fun j hj => ?_) hY
          · by_cases hjM : j ∈ M
            · simp [upd, hjM, hM' j hjM, hnU j (hMJ hjM)] at hj
            · simpa [upd, hjM] using hj
          · by_cases hjM : j ∈ M
            · simp [upd, hjM]
            · simpa [upd, hjM] using hj
      · refine fin false true (fun _ => rfl) (fun h => by simp at h) ?_
        refine ev_mono' F _ _ _ _ (fun j hj => ?_) (fun j hj => ?_) hY
        · by_cases hjM : j ∈ M
          · simp [upd, hjM, hdis S hMS j hjM, hnU j (hMJ hjM)] at hj
          · simpa [upd, hjM] using hj
        · by_cases hjM : j ∈ M
          · simp [upd, hjM]
          · simpa [upd, hjM] using hj
  rcases lca M F hc1 hc2 with H | H
  · exact ⟨true, zero true (fun _ => H) (fun h => by simp at h), one true (fun h => by simp at h)⟩
  · exact ⟨false, zero false (fun h => by simp at h) (fun _ => H), one false (fun _ => H)⟩

end PEqualNP.Outside.L_lib_1465_aux

open PEqualNP.Outside.L_lib_1465_aux in
theorem PEqualNP.Outside.L_lib_1465 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
let protects := fun {k : Nat} (D : PEqualNP.CircuitLowerBounds.Circuit) (A B : Finset (Fin k)) (p q : Nat) =>
  ∀ Y, A ⊆ Y → Y ⊆ B → (((Y \ A).card < p → run D Y=false) ∧ ((B \ Y).card < q → run D Y=true))
∀ (k p q : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) (A B K : Finset (Fin k)) (z : Nat),
  valid k D → A ⊆ B → K ⊆ B \ A → z ≤ K.card → z<p → K.card-z<q → protects D A B p q →
  let J := (B \ A) \ K
  let mixed := J.filter (fun j => 0 < (occ {j} D).1 ∧ 0 < (occ {j} D).2)
  mixed.card ≤ 1 → (∀ j ∈ mixed, occ {j} D=(1,1)) →
  (p-z)*(q-(K.card-z)) ≤ (occ J D).1 ∧
  ∃ E : PEqualNP.CircuitLowerBounds.Circuit, valid k E ∧ PEqualNP.NotBracket.notCount E=0 ∧
    delay k 1 1 E ≤ delay k 1 1 D ∧ (occ (Finset.univ : Finset (Fin k)) E).1 ≤ (occ J D).1 ∧
    (∀ j ∉ J, occ {j} E=(0,0)) ∧ protects E ∅ J (p-z) (q-(K.card-z)) := by
  intro valid run delay occ protects k p q D A B K z hval hAB hKBA hzK hzp hKq hprot J mixed hmix1 hmix2
  obtain ⟨Z, hZK, hZc⟩ := Finset.exists_subset_card_eq hzK
  have hJ : ∀ x, x ∈ J ↔ x ∈ B ∧ x ∉ A ∧ x ∉ K := fun x => by
    simp only [J, Finset.mem_sdiff]; tauto
  have hKs : ∀ x, x ∈ K → x ∈ B ∧ x ∉ A := fun x hx => by
    have := hKBA hx; simpa using this
  have hUJ : ∀ j ∈ A ∪ Z, j ∉ J := fun j hj hjJ => by
    rw [hJ] at hjJ
    rcases Finset.mem_union.mp hj with h | h
    · exact hjJ.2.1 h
    · exact hjJ.2.2 (hZK h)
  have hocc : ∀ X, occ X D = (toF k D).cnt X := fun X => unfold_occ k D hval.1 X
  have hR : ∀ Y, run D Y = (toF k D).ev (fun j => decide (j ∈ Y)) (fun j => !decide (j ∈ Y)) := by
    intro Y
    refine (unfold_wires k D hval.1 _).trans ?_
    congr 1 <;> funext j <;> by_cases h : j ∈ Y <;> simp [h]
  have hMJ : mixed ⊆ J := by
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    exact Finset.filter_subset _ _
  have hmixF : ∀ j ∈ J, 0 < ((toF k D).cnt {j}).1 → 0 < ((toF k D).cnt {j}).2 → j ∈ mixed := by
    intro j hj h1 h2
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    refine Finset.mem_filter.mpr ⟨hj, ?_⟩
    rw [hocc]; exact ⟨h1, h2⟩
  have hcM : ((toF k D).cnt mixed).1 ≤ 1 ∧ ((toF k D).cnt mixed).2 ≤ 1 := by
    rcases Finset.eq_empty_or_nonempty mixed with h | ⟨m, hm⟩
    · rw [h, Fm.cnt_empty]; simp
    · have : mixed = {m} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hm, fun j hj => Finset.card_le_one.mp hmix1 j hj m hm⟩
      have h2 := hmix2 m hm
      rw [hocc, ← this] at h2
      rw [h2]; simp
  obtain ⟨c, hZm, hOm⟩ := core (toF k D) J (A ∪ Z) mixed (p - z) (q - (K.card - z)) (run D) hR hUJ hMJ
    hmix1 hmixF hcM.1 hcM.2
    (by
      intro S hS hc
      refine (hprot _ ?_ ?_).1 ?_
      · intro x hx; simp [hx]
      · intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact hAB h
          · exact (hKs x (hZK h)).1
        · exact ((hJ x).mp (hS h)).1
      · refine lt_of_le_of_lt (Finset.card_le_card (?_ : _ ⊆ Z ∪ S)) ?_
        · intro x hx; simp at hx; simp; tauto
        · have := Finset.card_union_le Z S
          omega)
    (by
      intro S hS hc
      have hSc := Finset.card_le_card hS
      refine (hprot _ ?_ ?_).2 ?_
      · intro x hx; simp [hx]
      · intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact hAB h
          · exact (hKs x (hZK h)).1
        · exact ((hJ x).mp (hS h)).1
      · refine lt_of_le_of_lt (Finset.card_le_card (?_ : _ ⊆ (K \ Z) ∪ (J \ S))) ?_
        · intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hx
          simp only [Finset.mem_union, Finset.mem_sdiff, hJ]
          by_cases hxK : x ∈ K <;> tauto
        · have := Finset.card_union_le (K \ Z) (J \ S)
          have e1 : (K \ Z).card = K.card - Z.card := Finset.card_sdiff_of_subset hZK
          have e2 : (J \ S).card = J.card - S.card := Finset.card_sdiff_of_subset hS
          have := Finset.card_le_card hZK
          omega)
  set F' := Fm.rs J (A ∪ Z) mixed c (toF k D) with hF'
  have hcnt' : ∀ X, F'.cnt X = (((toF k D).cnt (X ∩ J)).1, 0) := fun X => Fm.cnt_rs _ _ _ _ _ _
  refine ⟨?_, mkE F', E_valid F', E_not F', ?_, ?_, ?_, ?_⟩
  · have := Fm.khr J F' _ _ hZm hOm
    rw [hcnt', Finset.inter_self] at this
    rw [hocc]; exact this
  · have h1 : delay k 1 1 (mkE F') = F'.dp := (E_delay F').symm
    have h2 : (toF k D).dp ≤ delay k 1 1 D := unfold_delay k D hval.1
    rw [h1, hF', Fm.dp_rs]; exact h2
  · have h1 : occ (Finset.univ : Finset (Fin k)) (mkE F') = ((F'.cnt Finset.univ).1, 0) := E_occ F' _
    rw [h1, hcnt', Finset.univ_inter, hocc]
  · intro j hj
    have h1 : occ {j} (mkE F') = ((F'.cnt {j}).1, 0) := E_occ F' _
    have : ({j} : Finset (Fin k)) ∩ J = ∅ := by
      ext x; simp; rintro rfl; exact hj
    rw [h1, hcnt', this, Fm.cnt_empty]
  · intro Y _ hYJ
    have hrunE : run (mkE F') Y = Fm.evS Y F' := by
      refine (E_wires F' _).trans ?_
      unfold Fm.evS
      congr 1; funext j; by_cases h : j ∈ Y <;> simp [h]
    rw [hrunE]
    refine ⟨fun hc => hZm Y hYJ (by simpa using hc), fun hc => hOm Y hYJ ?_⟩
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    rw [Finset.card_sdiff_of_subset hYJ] at hc; exact hc

