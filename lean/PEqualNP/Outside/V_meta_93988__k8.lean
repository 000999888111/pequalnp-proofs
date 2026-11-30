import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_93988__k8_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (67741112597043745354710825505623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [1, 9]⟩,
    ⟨.and, [7, 10]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [13]⟩], 14⟩

theorem witness_fan : FanInTwo witness := by
  simp [FanInTwo, witness]

theorem witness_size : witness.size ≤ 8 := by decide

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper : HasCircuitSize 7 target 8 :=
  ⟨witness, witness_fan, witness_size, witness_eval⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem getD_append_le {w₁ w₂ : List Bool} {b₁ b₂ : Bool}
    (hlen : w₁.length = w₂.length)
    (hw : ∀ i, w₁.getD i false = true → w₂.getD i false = true)
    (hb : b₁ = true → b₂ = true) :
    ∀ i, (w₁ ++ [b₁]).getD i false = true → (w₂ ++ [b₂]).getD i false = true := by
  intro i hi
  by_cases hlt : i < w₁.length
  · have hlt2 : i < w₂.length := hlen ▸ hlt
    rw [List.getD_append _ _ _ _ hlt] at hi
    rw [List.getD_append _ _ _ _ hlt2]
    exact hw i hi
  · by_cases heq : i = w₁.length
    · subst heq
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hi
      rw [hlen]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      exact hb hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      cases hi

private theorem mono_op (op : GateOp) (hop : op = .and ∨ op = .or) (ins : List ℕ)
    (w₁ w₂ : List Bool) (hw : ∀ i, w₁.getD i false = true → w₂.getD i false = true) :
    op.eval (ins.map fun i => w₁.getD i false) = true →
      op.eval (ins.map fun i => w₂.getD i false) = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    intro h b ⟨i, hi, hb⟩
    rw [← hb]
    exact hw i (h (w₁.getD i false) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨b, ⟨i, hi, rfl⟩, hb⟩
    exact ⟨w₂.getD i false, ⟨i, hi, rfl⟩, hw i hb⟩

private theorem mono_foldl (gs : List Gate)
    (hmono : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) :
    ∀ w₁ w₂ : List Bool, w₁.length = w₂.length →
      (∀ i, w₁.getD i false = true → w₂.getD i false = true) →
      ∀ i, (gs.foldl step w₁).getD i false = true →
        (gs.foldl step w₂).getD i false = true := by
  induction gs with
  | nil => intro w₁ w₂ _ hw i hi; exact hw i hi
  | cons g gs ih =>
    intro w₁ w₂ hlen hw i hi
    simp only [List.foldl_cons] at hi ⊢
    apply ih (fun g' hg' => hmono g' (List.mem_cons_of_mem _ hg')) (step w₁ g) (step w₂ g)
    · simp [step, hlen]
    · exact getD_append_le hlen hw (mono_op g.op (hmono g (by simp)) g.inputs w₁ w₂ hw)
    · exact hi

theorem has_not_gate (C : Circuit) (hF : FanInTwo C)
    (he : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ g ∈ C.gates, g.op = .not := by
  by_contra hno
  push Not at hno
  have hmono : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    rcases (hF g hg).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hno g hg h).elim
  have h0 : target (fun _ => false) = true := by decide +kernel
  have h1 : target (fun _ => true) = false := by decide +kernel
  have hev0 : C.eval (List.ofFn (fun _ : Fin 7 => false)) = true := by rw [he]; exact h0
  have hev1 : C.eval (List.ofFn (fun _ : Fin 7 => true)) = false := by rw [he]; exact h1
  have hle := mono_foldl C.gates hmono
    (List.ofFn (fun _ : Fin 7 => false)) (List.ofFn (fun _ : Fin 7 => true))
    (by simp) (by
      intro i hi
      by_cases h : i < 7
      · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_ofFn] at hi
        cases hi
      · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
        cases hi) C.output hev0
  change C.eval (List.ofFn (fun _ : Fin 7 => true)) = true at hle
  rw [hev1] at hle
  cases hle

def Cst (f : F) : Prop := ∃ b, f = fun _ => b

def Av (s : Set F) (f : F) : Prop := Cst f ∨ ∃ u ∈ s, f = u ∨ f = fun x => !u x

def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 7) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 7) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 7) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

inductive Prog : Set F → F → ℕ → Prop where
  | done {s f} (h : Av s f) : Prog s f 0
  | gate {s f a b k} (t : Bool) (ha : Av s a) (hb : Av s b)
      (tail : Prog (insert (comb t a b) s) f k) : Prog s f (k + 1)

theorem av_mem {s : Set F} {f} (h : f ∈ s) : Av s f := Or.inr ⟨f, h, Or.inl rfl⟩

theorem av_ins {s : Set F} {f} (g) (h : Av s f) : Av (insert g s) f := by
  rcases h with h | ⟨u, hu, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, Set.mem_insert_of_mem _ hu, h⟩

theorem av_not {s : Set F} {f} (h : Av s f) : Av s (fun x => !f x) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨_, hu, Or.inr rfl⟩
  · exact Or.inr ⟨u, hu, Or.inl (by funext x; simp)⟩

theorem av_rs {s t : Set F} {i c} (hs : ∀ u ∈ s, Av t (rs i c u)) {f} (h : Av s f) :
    Av t (rs i c f) := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact hs _ hu
  · exact av_not (hs _ hu)

theorem av_cheap {s : Set F} (t) {a b : F} (ha : Av s a) (hb : Av s b) (h : Cst a ∨ Cst b) :
    Av s (comb t a b) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e (fun _ => e) b = b by funext x; cases e <;> simp [comb]]
      exact hb
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩
  · by_cases h : e = t
    · subst h
      rw [show comb e a (fun _ => e) = a by funext x; cases e <;> simp [comb]]
      exact ha
    · exact Or.inl ⟨e, by funext x; cases t <;> cases e <;> simp_all [comb]⟩

theorem smp_av {s : Set F} {i c} (hs : ∀ u ∈ s, Smp i c u) {f} (h : Av s f) : Smp i c f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨b, h⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!b, by funext x; exact congrArg not (congrFun h x)⟩

theorem restrict {i : Fin 7} {c : Bool} {s : Set F} {f k} (p : Prog s f k) :
    ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) →
    ∃ j ≤ k, Prog t (rs i c f) j ∧ (j = k → (∀ u ∈ s, Smp i c u) → Smp i c f) := by
  induction p with
  | done h => exact fun t hs => ⟨0, le_rfl, .done (av_rs hs h), fun _ h' => smp_av h' h⟩
  | @gate s f a b k tag ha hb tail ih =>
    intro t hs
    have pa := av_rs hs ha
    have pb := av_rs hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j, hj, q, _⟩ := ih t (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_cheap tag pa pb hc
        · exact hs _ hu)
      exact ⟨j, by omega, q, fun he => by omega⟩
    · obtain ⟨j, hj, q, act⟩ := ih (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (hs _ hu))
      refine ⟨j + 1, by omega, .gate tag pa pb q, fun he ss => act (by omega) ?_⟩
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · have sa := (smp_av ss ha).resolve_right (fun h => hc (.inl h))
        have sb := (smp_av ss hb).resolve_right (fun h => hc (.inr h))
        exact Or.inl fun x e => by simp only [comb, sa x e, sb x e]
      · exact ss _ hu

theorem strict {i : Fin 7} {c : Bool} {s : Set F} {f k} (p : Prog s f k) (t : Set F)
    (hs : ∀ u ∈ s, Av t (rs i c u)) (hi : ∀ u ∈ s, Smp i c u) (hf : ¬ Smp i c f) :
    ∃ j, j + 1 ≤ k ∧ Prog t (rs i c f) j := by
  obtain ⟨j, hj, q, h⟩ := restrict p t hs
  exact ⟨j, lt_of_le_of_ne hj (fun he => hf (h he hi)), q⟩

def stock : Set F := Set.range fun (i : Fin 7) (x : X) => x i

theorem stock_smp (i c) : ∀ u ∈ stock, Smp i c u := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inr ⟨c, by funext x; simp [rs]⟩
  · exact Or.inl fun x b => by simp [Function.update_of_ne h]

theorem stock_rs (i c) : ∀ u ∈ stock, Av stock (rs i c u) := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inl ⟨c, by funext x; simp [rs]⟩
  · exact Or.inr ⟨_, ⟨j, rfl⟩, Or.inl (by funext x; simp [rs, Function.update_of_ne h])⟩

def Low (n : ℕ) (f : F) : Prop := ∀ k, Prog stock f k → n ≤ k

theorem one {n f} (i c) (h : ¬ Smp i c f) (t : Low n (rs i c f)) : Low (n + 1) f := by
  intro k p
  obtain ⟨j, hj, q⟩ := strict p stock (stock_rs i c) (stock_smp i c) h
  have := t j q
  omega

def pt (n : ℕ) : X := fun i => n.testBit i

theorem good_at {i c f} (a b d : ℕ)
    (h : (f (Function.update (pt a) i true) != f (pt a)) &&
        (rs i c f (pt b) != rs i c f (pt d)) = true) : ¬ Smp i c f := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨ha, hb⟩ := h
  rintro (hi | ⟨v, e⟩)
  · exact ha (hi _ _)
  · rw [e] at hb
    simp at hb

def rd (w : List F) (i : ℕ) : F := fun x => (w.map fun f => f x).getD i false

def gv (w : List F) (g : Gate) : F := fun x => g.op.eval (g.inputs.map fun i => rd w i x)

theorem rd_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (i : ℕ) : Av s (rd w i) := by
  by_cases h : i < w.length
  · have e : rd w i = w[i] := by funext x; simp [rd, h]
    rw [e]
    exact hw _ (List.getElem_mem h)
  · exact Or.inl ⟨false, by funext x; simp [rd, Nat.le_of_not_lt h]⟩

theorem gv_av {s : Set F} {w : List F} (hw : ∀ u ∈ w, Av s u) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hl : g.inputs.length ≤ 2) :
    Av s (gv w g) ∨ (g.op ≠ .not ∧ ∃ t a b, Av s a ∧ Av s b ∧ gv w g = comb t a b) := by
  obtain ⟨op, args⟩ := g
  simp only at hop hl
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨k, r⟩⟩⟩
  · left
    exact Or.inl ⟨op.eval [], by funext x; simp [gv]⟩
  · left
    rcases hop with rfl | rfl | rfl
    · rw [show gv w ⟨.and, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.or, [i]⟩ = rd w i by funext x; simp [gv, GateOp.eval]]
      exact rd_av hw i
    · rw [show gv w ⟨.not, [i]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr ⟨by simp, true, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · exact Or.inr ⟨by simp, false, _, _, rd_av hw i, rd_av hw j,
        by funext x; simp [gv, GateOp.eval, comb]⟩
    · left
      rw [show gv w ⟨.not, [i, j]⟩ = fun x => !rd w i x by funext x; simp [gv, GateOp.eval]]
      exact av_not (rd_av hw i)
  · simp at hl

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

theorem toProg (gs : List Gate)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (o : ℕ) :
    ∀ (w : List F) (s : Set F), (∀ u ∈ w, Av s u) →
    ∃ k ≤ (gs.filter fun g => !isNot g).length,
      Prog s (rd (gs.foldl (fun w g => w ++ [gv w g]) w) o) k := by
  induction gs with
  | nil => exact fun w s hw => ⟨0, le_rfl, .done (rd_av hw o)⟩
  | cons g gs ih =>
    intro w s hw
    have hg' := hg g (by simp)
    have ih := ih fun v hv => hg v (by simp [hv])
    have hlen : (gs.filter fun g => !isNot g).length ≤
        ((g :: gs).filter fun g => !isNot g).length := by
      rw [List.filter_cons]
      split <;> simp
    rcases gv_av hw g hg'.1 hg'.2 with h | ⟨hn, t, a, b, ha, hb, e⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) s (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact hw _ h'
        · rw [List.mem_singleton.mp h']
          exact h)
      exact ⟨k, hk.trans hlen, p⟩
    · obtain ⟨k, hk, p⟩ := ih (w ++ [gv w g]) (insert (comb t a b) s) (by
        intro u hu
        rcases List.mem_append.mp hu with h' | h'
        · exact av_ins _ (hw _ h')
        · rw [List.mem_singleton.mp h', e]
          exact av_mem (Set.mem_insert _ _))
      refine ⟨k + 1, ?_, .gate t ha hb p⟩
      have : isNot g = false := by
        rcases hg'.1 with h | h | h
        · simp [isNot, h]
        · simp [isNot, h]
        · exact absurd h hn
      simp [this]
      simpa using hk

theorem fold_eval (gs : List Gate) (x : X) : ∀ w : List F,
    (gs.foldl (fun w g => w ++ [gv w g]) w).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun f => f x) := by
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil]
    rfl

abbrev W16 := BitVec 16

def proj16 (f : F) : W16 :=
  (BitVec.ofBoolListLE
    (List.ofFn fun m : Fin 16 => f (fun i : Fin 7 => if i.val < 4 then m.val.testBit i.val else false))).cast
    List.length_ofFn

theorem proj16_getLsbD (f : F) (m : ℕ) :
    (proj16 f).getLsbD m =
      if m < 16 then f (fun i : Fin 7 => if i.val < 4 then m.testBit i.val else false) else false := by
  simp only [proj16, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hm : m < 16 <;> simp [hm]

def norm16 (w : W16) : W16 := if w[0] then ~~~w else w

theorem norm16_not (w : W16) : norm16 (~~~w) = norm16 w := by
  unfold norm16
  cases hw : w[0] <;> simp [hw]

theorem norm16_const (b : Bool) : norm16 (proj16 (fun _ => b)) = 0 := by
  cases b <;> decide

def ops16 (a b : W16) : List W16 :=
  [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a]

theorem ops16_zero_bit (a b z : W16) (ha : a[0] = false) (hb : b[0] = false) (hz : z ∈ ops16 a b) :
    z[0] = false := by
  simp only [ops16, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp [ha, hb]

theorem proj16_not (f : F) : proj16 (fun x => !f x) = ~~~(proj16 f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_not, proj16_getLsbD, proj16_getLsbD]
  by_cases hm : m < 16 <;> simp [hm]

theorem proj16_and (a b : F) : proj16 (comb true a b) = proj16 a &&& proj16 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_and, proj16_getLsbD, proj16_getLsbD, proj16_getLsbD]
  by_cases hm : m < 16 <;> simp [hm, comb]

theorem proj16_or (a b : F) : proj16 (comb false a b) = proj16 a ||| proj16 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_or, proj16_getLsbD, proj16_getLsbD, proj16_getLsbD]
  by_cases hm : m < 16 <;> simp [hm, comb]

def Holds16 (S : List W16) (w : W16) : Prop :=
  norm16 w = 0 ∨ norm16 w ∈ S

theorem norm16_zero : norm16 0 = 0 := by decide
theorem norm16_allOnes : norm16 (BitVec.allOnes 16) = 0 := by decide

theorem holds16_comb (S : List W16) (hS0 : ∀ u ∈ S, u[0] = false)
    (t : Bool) (a b : F) (ha : Holds16 S (proj16 a)) (hb : Holds16 S (proj16 b)) :
    Holds16 S (proj16 (comb t a b)) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ ops16 u v, Holds16 (z :: S) (proj16 (comb t a b)) := by
  have h16 : ∀ (x y : W16) (hx : norm16 x = 0 ∨ norm16 x ∈ S) (hy : norm16 y = 0 ∨ norm16 y ∈ S),
      (norm16 (if t then x &&& y else x ||| y) = 0 ∨ norm16 (if t then x &&& y else x ||| y) ∈ S) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ ops16 u v,
        norm16 (if t then x &&& y else x ||| y) = 0 ∨
        norm16 (if t then x &&& y else x ||| y) ∈ z :: S := by
    intro x y hx hy
    have hz_all : ∀ u : W16, norm16 u = 0 → u = 0 ∨ u = ~~~0 := by
      intro u hu
      unfold norm16 at hu
      cases h : u[0]
      · simp [h] at hu; exact Or.inl hu
      · simp [h] at hu
        have := congrArg (~~~ ·) hu
        simpa using Or.inr this
    rcases hx with hx0 | hxm
    · rcases hz_all x hx0 with rfl | rfl
      · left
        cases t
        · simp only [Bool.false_eq_true, ite_false]
          rw [show (0 : W16) ||| y = y from BitVec.zero_or]; exact hy
        · left; simp only [ite_true]
          rw [show (0 : W16) &&& y = 0 from BitVec.zero_and]; exact norm16_zero
      · left
        cases t
        · left
          change norm16 (BitVec.allOnes 16 ||| y) = 0
          rw [BitVec.allOnes_or]; exact norm16_allOnes
        · change norm16 (BitVec.allOnes 16 &&& y) = 0 ∨ norm16 (BitVec.allOnes 16 &&& y) ∈ S
          rw [BitVec.allOnes_and]; exact hy
    rcases hy with hy0 | hym
    · rcases hz_all y hy0 with rfl | rfl
      · left
        cases t
        · simp only [Bool.false_eq_true, ite_false]
          rw [show x ||| (0 : W16) = x from BitVec.or_zero]; exact Or.inr hxm
        · left; simp only [ite_true]
          rw [show x &&& (0 : W16) = 0 from BitVec.and_zero]; exact norm16_zero
      · left
        cases t
        · left
          change norm16 (x ||| BitVec.allOnes 16) = 0
          rw [BitVec.or_allOnes]; exact norm16_allOnes
        · change norm16 (x &&& BitVec.allOnes 16) = 0 ∨ norm16 (x &&& BitVec.allOnes 16) ∈ S
          rw [BitVec.and_allOnes]; exact Or.inr hxm
    have ex : x = norm16 x ∨ x = ~~~(norm16 x) := by
      unfold norm16; cases h : x[0] <;> simp
    have ey : y = norm16 y ∨ y = ~~~(norm16 y) := by
      unfold norm16; cases h : y[0] <;> simp
    generalize hu_eq : norm16 x = u at hxm ex
    generalize hv_eq : norm16 y = v at hym ey
    have hu0 : u[0] = false := hS0 u hxm
    have hv0 : v[0] = false := hS0 v hym
    by_cases huv : u = v
    · left
      subst huv
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> rw [hxu, hyv] <;> cases t <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.and_self, BitVec.or_self,
          BitVec.and_not_self, BitVec.not_and_self, BitVec.or_not_self, BitVec.not_or_self,
          norm16_not, norm16_zero, norm16_allOnes]
      all_goals first
        | exact Or.inl trivial
        | exact Or.inr (by simpa [norm16, hu0] using hxm)
    · right
      refine ⟨u, hxm, v, hym, huv, ?_⟩
      have n_of (z : W16) (hz : z ∈ ops16 u v) : norm16 z = z := by
        unfold norm16; simp [ops16_zero_bit u v z hu0 hv0 hz]
      have step_ok (z : W16) (hz : z ∈ ops16 u v)
          (heq : norm16 (if t then x &&& y else x ||| y) = z) :
          ∃ z ∈ ops16 u v, norm16 (if t then x &&& y else x ||| y) = 0 ∨
            norm16 (if t then x &&& y else x ||| y) ∈ z :: S :=
        ⟨z, hz, Or.inr (by simp [heq])⟩
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> cases t
      · exact step_ok (u ||| v) (by simp [ops16]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; exact n_of _ (by simp [ops16]))
      · exact step_ok (u &&& v) (by simp [ops16]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [ops16]))
      · exact step_ok (v &&& ~~~u) (by simp [ops16]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show u ||| ~~~v = ~~~(v &&& ~~~u) by
            rw [BitVec.not_and, BitVec.not_not, BitVec.or_comm], norm16_not]
          exact n_of _ (by simp [ops16]))
      · exact step_ok (u &&& ~~~v) (by simp [ops16]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [ops16]))
      · exact step_ok (u &&& ~~~v) (by simp [ops16]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| v = ~~~(u &&& ~~~v) by
            rw [BitVec.not_and, BitVec.not_not], norm16_not]
          exact n_of _ (by simp [ops16]))
      · exact step_ok (v &&& ~~~u) (by simp [ops16]) (by
          rw [hxu, hyv]; simp only [ite_true]; rw [BitVec.and_comm]; exact n_of _ (by simp [ops16]))
      · exact step_ok (u &&& v) (by simp [ops16]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| ~~~v = ~~~(u &&& v) from BitVec.not_and.symm, norm16_not]
          exact n_of _ (by simp [ops16]))
      · exact step_ok (u ||| v) (by simp [ops16]) (by
          rw [hxu, hyv]; simp only [ite_true]
          rw [show ~~~u &&& ~~~v = ~~~(u ||| v) from BitVec.not_or.symm, norm16_not]
          exact n_of _ (by simp [ops16]))
  have hc : proj16 (comb t a b) = if t then proj16 a &&& proj16 b else proj16 a ||| proj16 b := by
    cases t
    · exact proj16_or a b
    · exact proj16_and a b
  rw [hc]
  exact h16 (proj16 a) (proj16 b) ha hb

inductive Reach16 (goal : W16) : ℕ → List W16 → Prop where
  | done {k S} (h : goal ∈ S) : Reach16 goal k S
  | step {k S u v z} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) (hz : z ∈ ops16 u v)
      (tail : Reach16 goal k (z :: S)) : Reach16 goal (k + 1) S

theorem reach_succ {goal : W16} {k : ℕ} {S : List W16} (r : Reach16 goal k S) :
    Reach16 goal (k + 1) S := by
  induction r with
  | done h => exact .done h
  | step hu hv hne hz _ ih => exact .step hu hv hne hz ih

theorem reach_pad {goal : W16} {a b : ℕ} {S : List W16} (hab : a ≤ b) (r : Reach16 goal a S) :
    Reach16 goal b S := by
  induction hab with
  | refl => exact r
  | step _ ih => exact reach_succ ih

theorem holds16_of_av {s : Set F} {S : List W16} (hS : ∀ g ∈ s, Holds16 S (proj16 g))
    {f : F} (hf : Av s f) : Holds16 S (proj16 f) := by
  rcases hf with ⟨c, rfl⟩ | ⟨u, hu, heq⟩
  · exact Or.inl (norm16_const c)
  · rcases heq with h | h
    · rw [h]; exact hS u hu
    · rw [h, proj16_not]; simpa [Holds16, norm16_not] using hS u hu

theorem prog_to_reach16 {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) :
    ∀ S : List W16, (∀ u ∈ S, u[0] = false) → (∀ g ∈ s, Holds16 S (proj16 g)) →
      norm16 (proj16 f) ≠ 0 → Reach16 (norm16 (proj16 f)) k S := by
  induction p with
  | @done s f h =>
    intro S _ hS hnz
    exact .done ((holds16_of_av hS h).resolve_left hnz)
  | @gate s f a b k tag ha hb tail ih =>
    intro S hS0 hS hnz
    have hha := holds16_of_av hS ha
    have hhb := holds16_of_av hS hb
    rcases holds16_comb S hS0 tag a b hha hhb with h0 | ⟨u, hu, v, hv, hne, z, hz, h1⟩
    · refine reach_succ (ih S hS0 ?_ hnz)
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact h0
      · exact hS g hg
    · refine .step hu hv hne hz (ih (z :: S) ?_ ?_ hnz)
      · intro w hw
        rcases List.mem_cons.mp hw with h | hw
        · rw [h]; exact ops16_zero_bit u v z (hS0 u hu) (hS0 v hv) hz
        · exact hS0 w hw
      · intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact h1
        · rcases hS g hg with h0' | hm'
          · exact Or.inl h0'
          · exact Or.inr (List.mem_cons_of_mem z hm')

def vars16 : List W16 := [0xaaaa#16, 0xcccc#16, 0xf0f0#16, 0xff00#16]

def anyPair (S : List W16) (P : W16 → W16 → Bool) : Bool :=
  match S with
  | [] => false
  | a :: rest => rest.any (fun b => P a b) || anyPair rest P

theorem anyPair_false {S : List W16} {P : W16 → W16 → Bool}
    (hsym : ∀ a b, P a b = P b a) (h : anyPair S P = false) :
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → P a b = false := by
  induction S with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    simp only [anyPair, Bool.or_eq_false_iff, List.any_eq_false] at h
    intro a ha b hb hab
    rcases List.mem_cons.mp ha with hax | hax <;> rcases List.mem_cons.mp hb with hbx | hbx
    · exact (hab (hax.trans hbx.symm)).elim
    · rw [hax]; exact Bool.eq_false_iff.mpr (h.1 b hbx)
    · rw [hbx, hsym]; exact Bool.eq_false_iff.mpr (h.1 a hax)
    · exact ih h.2 a hax b hbx hab

def opsHave (goal a b : W16) : Bool :=
  (ops16 a b).any (fun z => z == goal)

theorem or4_swap (p q r s : Bool) : (p || (q || (r || s))) = (p || (q || (s || r))) := by
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

theorem opsHave_symm (goal a b : W16) : opsHave goal a b = opsHave goal b a := by
  simp only [opsHave, ops16, List.any_cons, List.any_nil, Bool.or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  exact or4_swap _ _ _ _

def can1 (goal : W16) (S : List W16) : Bool :=
  S.contains goal || anyPair S (opsHave goal)

def can2 (goal : W16) (S : List W16) : Bool :=
  can1 goal S ||
    anyPair S (fun a b =>
      (ops16 a b).any (fun z =>
        if z == 0 || S.contains z then false else S.any (fun w => opsHave goal z w)))

def can3 (goal : W16) (S : List W16) : Bool :=
  can2 goal S ||
    anyPair S (fun a b =>
      (ops16 a b).any (fun z =>
        if z == 0 || S.contains z then false else can2 goal (z :: S)))

theorem reach1_sound {goal : W16} {S : List W16} (h : can1 goal S = false) :
    ¬ Reach16 goal 1 S := by
  simp only [can1, Bool.or_eq_false_iff] at h
  intro r
  cases r with
  | done hm => simp [hm] at h
  | step hu hv hne hz tail =>
    cases tail with
    | done hm =>
      rcases List.mem_cons.mp hm with rfl | hm
      · have hp := anyPair_false (opsHave_symm goal) h.2 _ hu _ hv hne
        simp only [opsHave, List.any_eq_false, beq_iff_eq] at hp
        exact hp _ hz rfl
      · simp [hm] at h

theorem reach_mono {goal : W16} {k : ℕ} {S T : List W16} (hsub : ∀ x ∈ S, x ∈ T)
    (r : Reach16 goal k S) : Reach16 goal k T := by
  induction r generalizing T with
  | done h => exact .done (hsub _ h)
  | step hu hv hne hz _ ih =>
    refine .step (hsub _ hu) (hsub _ hv) hne hz (ih ?_)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub _ hx)

theorem ops16_zero_left {b z : W16} (hz : z ∈ ops16 0 b) : z = 0 ∨ z = b := by
  simp only [ops16, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · left; exact BitVec.zero_and
  · right; exact BitVec.zero_or
  · left; exact BitVec.zero_and
  · right; exact BitVec.and_allOnes

theorem ops16_zero_right {a z : W16} (hz : z ∈ ops16 a 0) : z = 0 ∨ z = a := by
  simp only [ops16, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · left; exact BitVec.and_zero
  · right; exact BitVec.or_zero
  · right; exact BitVec.and_allOnes
  · left; exact BitVec.zero_and

theorem reach_drop_zero {goal : W16} (hgnz : goal ≠ 0) {k : ℕ} {S : List W16}
    (r : Reach16 goal k (0 :: S)) : Reach16 goal k S := by
  induction k generalizing S with
  | zero =>
    cases r with
    | done hm =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (hgnz rfl).elim
      · exact .done hm
  | succ k ih =>
    cases r with
    | done hm =>
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (hgnz rfl).elim
      · exact .done hm
    | @step _ _ u v z hu hv hne hz tail =>
      rcases List.mem_cons.mp hu with rfl | hu
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact (hne rfl).elim
        · rcases ops16_zero_left hz with hze | hze
          · rw [hze] at tail
            have hsub : ∀ x ∈ (0 :: 0 :: S), x ∈ (0 :: S) := by simp
            exact reach_succ (ih (reach_mono hsub tail))
          · rw [hze] at tail
            have hsub : ∀ x ∈ (v :: 0 :: S), x ∈ (0 :: S) := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact List.mem_cons_of_mem _ hv
              · exact hx
            exact reach_succ (ih (reach_mono hsub tail))
      · rcases List.mem_cons.mp hv with rfl | hv
        · rcases ops16_zero_right hz with hze | hze
          · rw [hze] at tail
            have hsub : ∀ x ∈ (0 :: 0 :: S), x ∈ (0 :: S) := by simp
            exact reach_succ (ih (reach_mono hsub tail))
          · rw [hze] at tail
            have hsub : ∀ x ∈ (u :: 0 :: S), x ∈ (0 :: S) := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact List.mem_cons_of_mem _ hu
              · exact hx
            exact reach_succ (ih (reach_mono hsub tail))
        · have hsub : ∀ x ∈ (z :: 0 :: S), x ∈ (0 :: z :: S) := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
          exact .step hu hv hne hz (ih (reach_mono hsub tail))

theorem reach2_sound {goal : W16} (hgnz : goal ≠ 0) {S : List W16} (h : can2 goal S = false) :
    ¬ Reach16 goal 2 S := by
  simp only [can2, Bool.or_eq_false_iff] at h
  have hsym : ∀ a b : W16,
      ((ops16 a b).any fun z => if z == 0 || S.contains z then false else S.any fun w => opsHave goal z w) =
      ((ops16 b a).any fun z => if z == 0 || S.contains z then false else S.any fun w => opsHave goal z w) := by
    intro a b
    simp only [ops16, List.any_cons, List.any_nil, Bool.or_false]
    rw [BitVec.and_comm a b, BitVec.or_comm a b]
    exact or4_swap _ _ _ _
  intro r
  cases r with
  | done hm => exact reach1_sound h.1 (.done hm)
  | @step _ _ u v z hu hv hne hz tail =>
    by_cases hz0 : z = 0
    · subst hz0
      exact reach1_sound h.1 (reach_drop_zero hgnz tail)
    · by_cases hzm : z ∈ S
      · have hsub : ∀ x ∈ (z :: S), x ∈ S := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hzm; exact hx
        exact reach1_sound h.1 (reach_mono hsub tail)
      · cases tail with
        | done hm =>
          rcases List.mem_cons.mp hm with rfl | hm
          · exact reach1_sound h.1 (.step hu hv hne hz (.done List.mem_cons_self))
          · exact reach1_sound h.1 (.done hm)
        | @step _ _ u2 v2 z2 hu2 hv2 hne2 hz2 tail2 =>
          cases tail2 with
          | done hm2 =>
            rcases List.mem_cons.mp hm2 with rfl | hm2
            · rcases List.mem_cons.mp hu2 with hu2z | hu2
              · rcases List.mem_cons.mp hv2 with hv2z | hv2
                · exact (hne2 (hu2z.trans hv2z.symm)).elim
                · have hp := anyPair_false hsym h.2 u hu v hv hne
                  simp only [List.any_eq_false] at hp
                  have hzp := hp z hz
                  have hz0' : (z == 0) = false := beq_false_of_ne hz0
                  have hzm' : S.contains z = false := by simpa using hzm
                  have hcond : (z == 0 || S.contains z) = false := by rw [hz0', hzm']; rfl
                  rw [hcond] at hzp
                  simp only [Bool.false_eq_true, ite_false] at hzp
                  have hzp' := List.any_eq_false.mp (Bool.eq_false_iff.mpr hzp)
                  have hw := Bool.eq_false_iff.mpr (hzp' v2 hv2)
                  simp only [opsHave, List.any_eq_false, beq_iff_eq] at hw
                  rw [hu2z] at hz2
                  exact hw goal hz2 rfl
              · rcases List.mem_cons.mp hv2 with hv2z | hv2
                · have hp := anyPair_false hsym h.2 u hu v hv hne
                  simp only [List.any_eq_false] at hp
                  have hzp := hp z hz
                  have hz0' : (z == 0) = false := beq_false_of_ne hz0
                  have hzm' : S.contains z = false := by simpa using hzm
                  have hcond : (z == 0 || S.contains z) = false := by rw [hz0', hzm']; rfl
                  rw [hcond] at hzp
                  simp only [Bool.false_eq_true, ite_false] at hzp
                  have hzp' := List.any_eq_false.mp (Bool.eq_false_iff.mpr hzp)
                  have hw := Bool.eq_false_iff.mpr (hzp' u2 hu2)
                  rw [opsHave_symm] at hw
                  simp only [opsHave, List.any_eq_false, beq_iff_eq] at hw
                  rw [hv2z] at hz2
                  exact hw goal hz2 rfl
                · exact reach1_sound h.1 (.step hu2 hv2 hne2 hz2 (.done List.mem_cons_self))
            · rcases List.mem_cons.mp hm2 with rfl | hm2
              · exact reach1_sound h.1 (.step hu hv hne hz (.done List.mem_cons_self))
              · exact reach1_sound h.1 (.done hm2)

theorem reach3_sound {goal : W16} (hgnz : goal ≠ 0) {S : List W16} (h : can3 goal S = false) :
    ¬ Reach16 goal 3 S := by
  simp only [can3, Bool.or_eq_false_iff] at h
  have hsym : ∀ a b : W16,
      ((ops16 a b).any fun z => if z == 0 || S.contains z then false else can2 goal (z :: S)) =
      ((ops16 b a).any fun z => if z == 0 || S.contains z then false else can2 goal (z :: S)) := by
    intro a b
    simp only [ops16, List.any_cons, List.any_nil, Bool.or_false]
    rw [BitVec.and_comm a b, BitVec.or_comm a b]
    exact or4_swap _ _ _ _
  intro r
  cases r with
  | done hm => exact reach2_sound hgnz h.1 (.done hm)
  | @step _ _ u v z hu hv hne hz tail =>
    by_cases hz0 : z = 0
    · subst hz0
      exact reach2_sound hgnz h.1 (reach_drop_zero hgnz tail)
    · by_cases hzm : z ∈ S
      · have hsub : ∀ x ∈ (z :: S), x ∈ S := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact hzm; exact hx
        exact reach2_sound hgnz h.1 (reach_mono hsub tail)
      · have hp := anyPair_false hsym h.2 u hu v hv hne
        simp only [List.any_eq_false] at hp
        have hzp := hp z hz
        have hz0' : (z == 0) = false := beq_false_of_ne hz0
        have hzm' : S.contains z = false := by simpa using hzm
        have hcond : (z == 0 || S.contains z) = false := by rw [hz0', hzm']; rfl
        rw [hcond] at hzp
        simp only [Bool.false_eq_true, ite_false] at hzp
        exact reach2_sound hgnz (Bool.eq_false_iff.mpr hzp) tail

def f1 : F := rs 4 true target
def f2 : F := rs 5 false f1
def f3 : F := rs 6 false f2

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f3_norm : norm16 (proj16 f3) = 0xeca8#16 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem no_p4_3 : can3 0xeca8#16 vars16 = false := by decide +kernel

theorem low4_f3 : Low 4 f3 := by
  intro k p
  by_contra hlt
  have hk : k ≤ 3 := by omega
  have r : Reach16 (norm16 (proj16 f3)) k vars16 := by
    apply prog_to_reach16 p vars16
    · intro u hu
      simp only [vars16, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> decide
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
      · exact Or.inl (by decide)
    · rw [f3_norm]; decide
  rw [f3_norm] at r
  exact reach3_sound (by decide) no_p4_3 (reach_pad hk r)

theorem nsmp1 : ¬ Smp 4 true target :=
  good_at (i := 4) (c := true) (f := target) 32 0 32 (by decide +kernel)

theorem nsmp2 : ¬ Smp 5 false f1 :=
  good_at (i := 5) (c := false) (f := f1) 0 0 3 (by decide +kernel)

theorem nsmp3 : ¬ Smp 6 false f2 :=
  good_at (i := 6) (c := false) (f := f2) 12 0 3 (by decide +kernel)

theorem low7_target : Low 7 target :=
  one 4 true nsmp1 (one 5 false nsmp2 (one 6 false nsmp3 low4_f3))

theorem filter_lt_of_exists (gs : List Gate) (h : ∃ g ∈ gs, g.op = .not) :
    (gs.filter fun g => !isNot g).length < gs.length := by
  induction gs with
  | nil => simp at h
  | cons a rest ih =>
    rcases h with ⟨g, hg, hnot⟩
    by_cases ha : a.op = .not
    · have hna : (!isNot a) = false := by simp [isNot, ha]
      simp only [List.filter_cons, hna, Bool.false_eq_true, ite_false, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have hne : g ≠ a := fun e => ha (e ▸ hnot)
      have lt := ih ⟨g, (List.mem_cons.mp hg).resolve_left hne, hnot⟩
      have hna : (!isNot a) = true := by
        cases a with | mk op ins => cases op <;> simp_all [isNot]
      simpa [List.filter_cons, hna] using Nat.succ_lt_succ lt

theorem lower : ∀ t : ℕ, HasCircuitSize 7 target t → 8 ≤ t := by
  intro t ⟨⟨gs, o⟩, hF, hsize, hev⟩
  have hnot := has_not_gate ⟨gs, o⟩ hF hev
  have hlt := filter_lt_of_exists gs hnot
  have hlegal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    exact ⟨by simpa using (hF g hg).1, (hF g hg).2⟩
  obtain ⟨k, hk, p⟩ := toProg gs hlegal o
    (List.ofFn fun (i : Fin 7) (x : X) => x i) stock (by
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g])
      (List.ofFn fun (i : Fin 7) (x : X) => x i)) o = target := by
    funext x
    rw [← hev x, rd, fold_eval, List.map_ofFn]
    rfl
  rw [e] at p
  have h7 := low7_target k p
  change gs.length ≤ t at hsize
  omega

end PEqualNP.Outside.V_meta_93988__k8_aux

theorem PEqualNP.Outside.V_meta_93988__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (67741112597043745354710825505623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (67741112597043745354710825505623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_93988__k8_aux.upper, PEqualNP.Outside.V_meta_93988__k8_aux.lower⟩
